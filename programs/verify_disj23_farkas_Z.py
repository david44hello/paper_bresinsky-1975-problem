#!/usr/bin/env python3
"""Exact arbitrary-precision integer Farkas dual verifier for Theorem 8.3
(universal impossibility of disjoint (2, 3) Betti partitions in embedding dimension 5).

Author: Dave Goel

Re-runs all 9 unbounded subfamilies and verifies an exact integer Farkas certificate
(y >= 0, y^T A >= 0, y^T (b - A[:, :n_p]*1) < 0 in Python arbitrary-precision int,
zero floating-point trust) at every infeasible leaf of the proof tree.
"""
import importlib.util
import math
import os
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

LAWS_SCRIPT = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "verify_disj23_laws_and_search.py"
)


def load_module():
    spec = importlib.util.spec_from_file_location("disj23_laws", LAWS_SCRIPT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def verify_exact_integer_farkas(A_int, b_int, n_p):
    """Given integer inequalities A_int @ x <= b_int with x[:n_p] >= 1, x[n_p:] >= 0,
    find and verify an EXACT arbitrary-precision integer Farkas vector y >= 0 such that:
      (y^T A_int)[j] >= 0 for ALL j, AND y^T (b_int - A_int[:, :n_p].sum(axis=1)) < 0.
    Uses floating-point LP ONLY as an untrusted oracle to suggest y, then checks in EXACT Python int!
    """
    k_rows, m = A_int.shape
    b_shift = b_int.astype(np.int64) - A_int[:, :n_p].astype(np.int64).sum(axis=1)

    # First try fast 1-row or 2-row exact check
    for i in range(k_rows):
        if b_shift[i] < 0 and np.all(A_int[i] >= 0):
            return True

    # Solve Farkas dual LP: min b_shift^T y s.t. (-A^T) y <= 0, sum(y) == 1, y >= 0
    res = linprog(
        b_shift.astype(np.float64),
        A_ub=-A_int.T.astype(np.float64),
        b_ub=np.zeros(m, dtype=np.float64),
        A_eq=np.ones((1, k_rows), dtype=np.float64),
        b_eq=np.array([1.0]),
        bounds=[(0.0, None)] * k_rows,
        method="highs",
    )
    if res.status != 0 or res.fun >= -1e-9:
        return False

    y_flt = res.x
    # Try progressive rational rounding denominators to get exact integer y
    for max_den in (12, 60, 1000, 100000, 10**9):
        fracs = [
            Fraction(float(v)).limit_denominator(max_den) if v > 1e-12 else Fraction(0)
            for v in y_flt
        ]
        lcm = 1
        for f in fracs:
            if f.denominator != 1:
                lcm = (lcm * f.denominator) // math.gcd(lcm, f.denominator)
        y_int = [int(f * lcm) for f in fracs]
        if any(yi < 0 for yi in y_int):
            continue
        # EXACT Python arbitrary-precision integer verification!
        nz = [(i, yi) for i, yi in enumerate(y_int) if yi > 0]
        if not nz:
            continue
        lhs = [0] * m
        rhs = 0
        for i, yi in nz:
            rhs += yi * int(b_shift[i])
            row = A_int[i]
            for j in range(m):
                v = int(row[j])
                if v:
                    lhs[j] += yi * v
        if rhs < 0 and all(val >= 0 for val in lhs):
            return True
    return False


def certify_unsat_exact_farkas(ctx, compiled_clauses, use_pure_lp_if_possible=True):
    all_syms = ctx["all_syms"]
    vmap = ctx["vmap"]
    n_p = len(ctx["p_syms"])
    m = len(all_syms)
    bounds = [(1.0, None)] * n_p + [(0.0, None)] * (m - n_p)

    import sympy as sp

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
    for conds in compiled_clauses:
        if len(conds) == 0:
            return "0-VAR", 0, 0
        elif len(conds) == 1:
            u_init.append(to_row(conds[0]))
        else:
            cl_int.append([to_row(e) for e in conds])

    if use_pure_lp_if_possible:
        A0_i = np.array([r for r, _ in u_init], dtype=np.int32) if u_init else np.zeros((0, m), dtype=np.int32)
        b0_i = np.array([rhs for _, rhs in u_init], dtype=np.int32) if u_init else np.zeros(0, dtype=np.int32)
        A0_f = A0_i.astype(np.float64)
        b0_f = b0_i.astype(np.float64)
        sub_p = [[(r.astype(np.float64), float(rhs), r, rhs) for r, rhs in cl] for cl in cl_int]
        pnodes = [0]
        leaves = [0]

        def pure_dfs(Al_f, bl_f, Al_i, bl_i):
            pnodes[0] += 1
            if pnodes[0] > 2500:
                return "LIMIT"
            A_f = np.vstack([A0_f] + Al_f) if Al_f else A0_f
            b_f = np.concatenate([b0_f] + bl_f) if bl_f else b0_f
            res = linprog(np.zeros(m), A_ub=A_f, b_ub=b_f, bounds=bounds, method="highs")
            if res.status == 2:
                A_i = np.vstack([A0_i] + Al_i) if Al_i else A0_i
                b_i = np.concatenate([b0_i] + bl_i) if bl_i else b0_i
                assert verify_exact_integer_farkas(A_i, b_i, n_p), "EXACT FARKAS FAILED ON PURE-LP LEAF!"
                leaves[0] += 1
                return "UNSAT"
            if res.status != 0:
                return "LIMIT"
            x = res.x
            best = None
            bk = (999, -1.0)
            for cl in sub_p:
                if len(cl) > bk[0]:
                    continue
                vals = [float(np.dot(rf, x) - rhsf) for rf, rhsf, _, _ in cl]
                mn = min(vals)
                if mn <= 1e-6:
                    continue
                k = (len(cl), -mn)
                if k < bk:
                    bk = k
                    best = cl
            if best is None:
                return "SAT"
            for rf, rhsf, ri, rhsi in best:
                out = pure_dfs(
                    Al_f + [rf.reshape(1, -1)],
                    bl_f + [np.array([rhsf])],
                    Al_i + [ri.reshape(1, -1)],
                    bl_i + [np.array([rhsi], dtype=np.int32)],
                )
                if out != "UNSAT":
                    return out
            return "UNSAT"

        pst = pure_dfs([], [], [], [])
        if pst == "UNSAT":
            return "PURE-LP+EXACT-FARKAS", pnodes[0], leaves[0]

    # Exact integer UP + LP + EXACT INTEGER FARKAS on every leaf:
    lit_rows, lit_rhs, cl_of_lit, cl_slices = [], [], [], []
    for ci, cl in enumerate(cl_int):
        st = len(lit_rows)
        for r, rhs in cl:
            lit_rows.append(r)
            lit_rhs.append(rhs)
            cl_of_lit.append(ci)
        cl_slices.append((st, len(lit_rows)))
    L_R = np.array(lit_rows, dtype=np.int32)
    L_B = np.array(lit_rhs, dtype=np.int32)
    L_Rf = L_R.astype(np.float64)
    L_Bf = L_B.astype(np.float64)
    n_cl = len(cl_int)
    n_lit = len(lit_rows)

    def propagate(units_new, fmask, smask):
        fm = fmask.copy()
        sm = smask.copy()
        added = []
        q = list(units_new)
        while q:
            ru, rhsu = q.pop()
            S = L_R + ru
            nonneg = np.all(S >= 0, axis=1)
            if np.any(nonneg):
                idxs = np.nonzero(nonneg)[0]
                mins = S[idxs, :n_p].sum(axis=1, dtype=np.int64)
                for li in idxs[mins > (L_B[idxs].astype(np.int64) + int(rhsu))]:
                    if not fm[li]:
                        fm[li] = True
                        ci = cl_of_lit[li]
                        if sm[ci]:
                            continue
                        st, en = cl_slices[ci]
                        alive = [j for j in range(st, en) if not fm[j]]
                        if len(alive) == 0:
                            return False, fm, sm, added
                        if len(alive) == 1:
                            j = alive[0]
                            sm[ci] = True
                            un = (L_R[j], int(L_B[j]))
                            added.append(un)
                            q.append(un)
        return True, fm, sm, added

    ok0, fm0, sm0, add0 = propagate(u_init, np.zeros(n_lit, dtype=bool), np.zeros(n_cl, dtype=bool))
    if not ok0:
        return "EXACT-UP-ROOT", 1, 1
    ubase = u_init + add0
    A0_i = np.array([r for r, _ in ubase], dtype=np.int32)
    b0_i = np.array([rhs for _, rhs in ubase], dtype=np.int32)
    A0_f = A0_i.astype(np.float64)
    b0_f = b0_i.astype(np.float64)
    nodes = [0]
    leaves = [0]

    def dfs(Al_f, bl_f, Al_i, bl_i, fm, sm):
        nodes[0] += 1
        if nodes[0] > 6000:
            return "LIMIT"
        A_f = np.vstack([A0_f] + Al_f) if Al_f else A0_f
        b_f = np.concatenate([b0_f] + bl_f) if bl_f else b0_f
        res = linprog(np.zeros(m), A_ub=A_f, b_ub=b_f, bounds=bounds, method="highs")
        if res.status == 2:
            A_i = np.vstack([A0_i] + Al_i) if Al_i else A0_i
            b_i = np.concatenate([b0_i] + bl_i) if bl_i else b0_i
            assert verify_exact_integer_farkas(A_i, b_i, n_p), "EXACT FARKAS FAILED ON UP+LP LEAF!"
            leaves[0] += 1
            return "UNSAT"
        if res.status != 0:
            return "LIMIT"
        x = res.x
        vals = L_Rf @ x - L_Bf
        best_ci = -1
        best_key = (999, -1.0)
        best_alive = None
        for ci in range(n_cl):
            if sm[ci]:
                continue
            st, en = cl_slices[ci]
            alive = []
            min_v = 1e18
            sat = False
            for j in range(st, en):
                if fm[j]:
                    continue
                v = vals[j]
                if v <= 1e-6:
                    sat = True
                    break
                alive.append(j)
                if v < min_v:
                    min_v = v
            if sat:
                continue
            if not alive:
                return "UNSAT"
            key = (len(alive), -min_v)
            if key < best_key:
                best_key = key
                best_ci = ci
                best_alive = alive
        if best_ci == -1:
            return "SAT"
        for j in best_alive:
            un = (L_R[j], int(L_B[j]))
            ok, fm2, sm2, added = propagate([un], fm, sm)
            if not ok:
                leaves[0] += 1
                continue
            nr_f = [un[0].astype(np.float64).reshape(1, -1)] + [r.astype(np.float64).reshape(1, -1) for r, _ in added]
            nb_f = [np.array([float(un[1])])] + [np.array([float(rhs)]) for _, rhs in added]
            nr_i = [un[0].reshape(1, -1)] + [r.reshape(1, -1) for r, _ in added]
            nb_i = [np.array([un[1]], dtype=np.int32)] + [np.array([rhs], dtype=np.int32) for _, rhs in added]
            out = dfs(Al_f + nr_f, bl_f + nb_f, Al_i + nr_i, bl_i + nb_i, fm2, sm2)
            if out != "UNSAT":
                return out
        return "UNSAT"

    assert dfs([], [], [], [], fm0, sm0) == "UNSAT"
    return "UP+LP+EXACT-FARKAS", nodes[0], leaves[0]


def main():
    t0 = time.time()
    mod = load_module()
    # Extract the 9 subfamilies from the bundled laws script via AST
    import ast
    with open(LAWS_SCRIPT) as f:
        tree = ast.parse(f.read())
    cases = None
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign):
            for t in node.targets:
                if isinstance(t, ast.Name) and t.id == "cases":
                    cases = ast.literal_eval(node.value)
                    break
    assert cases is not None and len(cases) == 9

    print("=== EXACT INTEGER FARKAS CERTIFICATION (ZERO FLOAT TRUST) ===")
    tot_leaves = 0
    tot_laws = 0
    for c in cases:
        t1 = time.time()
        use_r12_red = (c["name"] == "D1_ee")
        ctx = mod.build_sympy_subfamily(c["rel_a1"], c["rel_c3"], c["rel_a4"], use_r12_support_red=use_r12_red)
        compiled = [mod.verify_and_compile_law(ctx, ln) for ln in c["core_laws"]]
        tot_laws += len(compiled)
        mode, nd, lf = certify_unsat_exact_farkas(ctx, compiled)
        tot_leaves += lf
        print(f"  [PASS] {c['name']:10s} | {len(compiled):3d}/{len(compiled):3d} SymPy | {mode:20s} | {nd:4d} nd, {lf:4d} EXACT-INT leaves ({time.time()-t1:.2f}s)")
    print(f"\n=== ALL 9/9 SUBFAMILIES ({tot_laws} LAWS, {tot_leaves} UNSAT LEAVES) CERTIFIED BY EXACT INTEGER FARKAS IN {time.time()-t0:.2f}s! ===")


if __name__ == "__main__":
    main()
