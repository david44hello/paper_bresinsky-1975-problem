#!/usr/bin/env python3
"""Exact rational (fractions.Fraction) Farkas dual verifier for Theorem 8.3
(universal impossibility of disjoint (2, 3) Betti partitions in embedding dimension 5).

Author: Dave Goel

Checks exhaustive 27-cell symmetry coverage and certifies every infeasible LP leaf
across all 9 subfamilies with an exact rational Farkas vector y >= 0 satisfying
y^T A >= 0 and y^T b_shift < 0 (zero floating-point trust).
"""
import importlib.util
import os
import time
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog

LAWS_SCRIPT = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "verify_disj23_laws_and_search.py"
)
SPEC = importlib.util.spec_from_file_location("disj23_laws", LAWS_SCRIPT)
d5v = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(d5v)


def exact_farkas_check(A_int, b_int, n_p, dual_y_float):
    """Given integer A x <= b (with x[:n_p] >= 1, x[n_p:] >= 0) and a candidate dual vector y >= 0
    (from HiGHS infeasibility or Phase-I LP), prove UNSAT in 100% EXACT fractions.Fraction arithmetic!
    We need y >= 0 such that:
      (1) c = y^T A satisfies c[j] >= 0 for all j >= n_p (or we use Slack: any c[j] < 0 invalid!)
          Wait: exact Farkas for A x <= b, x[:n_p] >= 1, x[n_p:] >= 0:
          Let x_p = 1 + z_p (z_p >= 0). Then A z <= b - A[:, :n_p] @ 1 =: b_shift, z >= 0.
          System A z <= b_shift, z >= 0 is INFEASIBLE iff exists y >= 0 with y^T A >= 0 AND y^T b_shift < 0!
    """
    m_rows, m_cols = A_int.shape
    b_shift = b_int.astype(np.int64) - A_int[:, :n_p].astype(np.int64).sum(axis=1)

    def try_y(y_vec):
        y_q = [Fraction(max(0.0, float(v))).limit_denominator(10**6) for v in y_vec]
        if all(v == 0 for v in y_q):
            return False
        lhs = [Fraction(0)] * m_cols
        rhs = Fraction(0)
        for i, yi in enumerate(y_q):
            if yi == 0:
                continue
            rhs += yi * int(b_shift[i])
            row = A_int[i]
            for j in range(m_cols):
                if row[j] != 0:
                    lhs[j] += yi * int(row[j])
        return rhs < 0 and all(v >= 0 for v in lhs)

    if dual_y_float is not None and try_y(dual_y_float):
        return True

    # Fallback: solve explicit Farkas LP: min y^T b_shift s.t. y^T A >= 0, sum(y) == 1, y >= 0
    c_f = b_shift.astype(np.float64)
    A_ub_f = -A_int.T.astype(np.float64)
    b_ub_f = np.zeros(m_cols, dtype=np.float64)
    A_eq_f = np.ones((1, m_rows), dtype=np.float64)
    b_eq_f = np.array([1.0], dtype=np.float64)
    res_f = linprog(c_f, A_ub=A_ub_f, b_ub=b_ub_f, A_eq=A_eq_f, b_eq=b_eq_f,
                    bounds=[(0.0, None)] * m_rows, method="highs")
    assert res_f.status == 0 and res_f.fun < -1e-7, f"Farkas LP failed: status={res_f.status}, fun={res_f.fun}"
    if try_y(res_f.x):
        return True
    # Exact rational high-precision denominator fallback
    y_q = [Fraction(max(0.0, float(v))).limit_denominator(10**9) for v in res_f.x]
    lhs = [sum(y_q[i] * int(A_int[i, j]) for i in range(m_rows) if y_q[i] != 0) for j in range(m_cols)]
    rhs = sum(y_q[i] * int(b_shift[i]) for i in range(m_rows) if y_q[i] != 0)
    assert rhs < 0 and all(v >= 0 for v in lhs), f"Exact Farkas check failed: rhs={rhs}, min_lhs={min(lhs)}"
    return True


def verify_18_cell_coverage():
    rels = ["<", "=", ">"]
    a4rels = ["<=", ">"]
    canon = {
        (">", ">", "<="), ("=", ">", "<="), ("=", ">", ">"),
        ("=", "=", "<="), ("<", ">", "<="), ("<", ">", ">"),
        ("<", "<", "<="), ("<", "=", "<="), ("<", "=", ">"),
    }
    def swap_tau(r1, r3, r4):
        # Swap b1 <-> b2 and (g0,g1) <-> (g2,g3): (a1 vs c1) <-> (c3 vs a3); a4 <= c4 <-> c4 <= a4
        # Note: if a4 == c4 it is in <= on both sides; strict < and > swap!
        return (r3, r1, ">" if r4 == "<=" else "<=")
    # Check ALL 27 fine cells of (a1 vs c1) x (c3 vs a3) x (a4 vs c4) in {<, =, >}^3!
    fine_covered = 0
    for r1 in rels:
        for r3 in rels:
            for r4_fine in rels:
                r4_c = "<=" if r4_fine in ("<", "=") else ">"
                r4_swap_fine = {">": "<", "<": ">", "=": "="}[r4_fine]
                r4_swap_c = "<=" if r4_swap_fine in ("<", "=") else ">"
                ok = ((r1, r3, r4_c) in canon) or ((r3, r1, r4_swap_c) in canon)
                assert ok, f"Uncovered cell: {(r1, r3, r4_fine)}"
                fine_covered += 1
    assert fine_covered == 27
    print("[PASS] Exhaustive 27/27 fine cells of (a1 vs c1) x (c3 vs a3) x (a4 vs c4) covered modulo tau!")


def run_exact_farkas_Q():
    t0 = time.time()
    verify_18_cell_coverage()

    # Extract the 9 subfamilies via AST from the bundled laws script
    import ast
    with open(LAWS_SCRIPT) as f:
        src = f.read()
    tree = ast.parse(src)
    cases = None
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id == "cases":
                    cases = ast.literal_eval(node.value)
    assert cases is not None and len(cases) == 9

    total_exact_leaves = 0
    for c in cases:
        t1 = time.time()
        use_r12_red = (c["name"] == "D1_ee")
        ctx = d5v.build_sympy_subfamily(c["rel_a1"], c["rel_c3"], c["rel_a4"], use_r12_support_red=use_r12_red)
        compiled = [d5v.verify_and_compile_law(ctx, ln) for ln in c["core_laws"]]

        all_syms = ctx["all_syms"]; vmap = ctx["vmap"]; n_p = len(ctx["p_syms"]); m = len(all_syms)
        bounds = [(1.0, None)] * n_p + [(0.0, None)] * (m - n_p)

        def to_row(expr):
            e = sp.expand(expr)
            const = int(e.as_coeff_Add()[0])
            row = np.zeros(m, dtype=np.int32)
            for term in sp.Add.make_args(e):
                cn, sym = term.as_coeff_Mul()
                if sym == 1:
                    continue
                row[vmap[sym]] += int(cn)
            return row, int(-1 - const)

        u_init = []
        for sym, lst in ctx["sym_ubs"].items():
            for ub_e in lst:
                u_init.append(to_row(sym - ub_e - 1))
        cl_int = []
        for conds in compiled:
            if len(conds) == 1:
                u_init.append(to_row(conds[0]))
            else:
                cl_int.append([to_row(e) for e in conds])

        lit_rows = []; lit_rhs = []; cl_of_lit = []; cl_slices = []
        for ci, cl in enumerate(cl_int):
            st = len(lit_rows)
            for r, rhs in cl:
                lit_rows.append(r); lit_rhs.append(rhs); cl_of_lit.append(ci)
            cl_slices.append((st, len(lit_rows)))
        L_R = np.array(lit_rows, dtype=np.int32); L_B = np.array(lit_rhs, dtype=np.int32)
        L_Rf = L_R.astype(np.float64); L_Bf = L_B.astype(np.float64)
        n_cl = len(cl_int); n_lit = len(lit_rows)

        def propagate(units_new, fmask, smask):
            fm = fmask.copy(); sm = smask.copy(); added = []; q = list(units_new)
            while q:
                ru, rhsu = q.pop()
                S = L_R + ru; nonneg = np.all(S >= 0, axis=1)
                if np.any(nonneg):
                    idxs = np.nonzero(nonneg)[0]; mins = S[idxs, :n_p].sum(axis=1, dtype=np.int64)
                    for li in idxs[mins > (L_B[idxs].astype(np.int64) + int(rhsu))]:
                        if not fm[li]:
                            fm[li] = True; ci = cl_of_lit[li]
                            if sm[ci]:
                                continue
                            st, en = cl_slices[ci]; alive = [j for j in range(st, en) if not fm[j]]
                            if len(alive) == 0:
                                return False, fm, sm, added
                            if len(alive) == 1:
                                j = alive[0]; sm[ci] = True; un = (L_R[j], int(L_B[j])); added.append(un); q.append(un)
            return True, fm, sm, added

        ok0, fm0, sm0, add0 = propagate(u_init, np.zeros(n_lit, dtype=bool), np.zeros(n_cl, dtype=bool))
        assert ok0
        ubase = u_init + add0
        A0_int = np.array([r for r, _ in ubase], dtype=np.int32)
        b0_int = np.array([rhs for _, rhs in ubase], dtype=np.int32)
        leaves = [0]; nodes = [0]

        def dfs(Al_i, bl_i, fm, sm):
            nodes[0] += 1
            A_i = np.vstack([A0_int] + Al_i) if Al_i else A0_int
            b_i = np.concatenate([b0_int] + bl_i) if bl_i else b0_int
            res = linprog(np.zeros(m), A_ub=A_i.astype(np.float64), b_ub=b_i.astype(np.float64),
                          bounds=bounds, method="highs")
            if res.status == 2:
                # 100% EXACT RATIONAL FARKAS VERIFICATION!
                assert exact_farkas_check(A_i, b_i, n_p, None)
                leaves[0] += 1
                return "UNSAT"
            assert res.status == 0
            x = res.x; vals = L_Rf @ x - L_Bf
            best_ci = -1; best_key = (999, -1.0); best_alive = None
            for ci in range(n_cl):
                if sm[ci]:
                    continue
                st, en = cl_slices[ci]; alive = []; min_v = 1e18; sat = False
                for j in range(st, en):
                    if fm[j]:
                        continue
                    v = vals[j]
                    if v <= 1e-6:
                        sat = True; break
                    alive.append(j)
                    if v < min_v:
                        min_v = v
                if sat:
                    continue
                if not alive:
                    return "UNSAT"
                key = (len(alive), -min_v)
                if key < best_key:
                    best_key = key; best_ci = ci; best_alive = alive
            assert best_ci != -1, "UNEXPECTED SAT!"
            for j in best_alive:
                un = (L_R[j], int(L_B[j]))
                ok, fm2, sm2, added = propagate([un], fm, sm)
                if not ok:
                    continue
                nr = [un[0].reshape(1, -1)] + [r.reshape(1, -1) for r, _ in added]
                nb = [np.array([un[1]], dtype=np.int32)] + [np.array([rhs], dtype=np.int32) for _, rhs in added]
                assert dfs(Al_i + nr, bl_i + nb, fm2, sm2) == "UNSAT"
            return "UNSAT"

        assert dfs([], [], fm0, sm0) == "UNSAT"
        total_exact_leaves += leaves[0]
        print(f"  [EXACT-FARKAS PASS] {c['name']:10s} | nodes={nodes[0]:4d} | exact Q-Farkas leaves={leaves[0]:4d} ({time.time()-t1:.2f}s)")

    print(f"\nALL 9/9 SUBFAMILIES CERTIFIED IN 100% EXACT RATIONAL ARITHMETIC ({total_exact_leaves} Q-Farkas leaves, 0 float trust) in {time.time()-t0:.2f}s!")


if __name__ == "__main__":
    run_exact_farkas_Q()
