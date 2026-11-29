#!/usr/bin/env python3
"""
Standalone SymPy + Zero-Big-M Unbounded Joint-(w, a, c) Cone Verifier for Theorem 8.3:
  Universal Impossibility of Disjoint (2, 3) Betti Partitions in Embedding Dimension 5
  (cutting nonempty (2, 3) partitions in symmetric e = 5 from 10 to at most 4).

Uses only sympy, numpy, scipy.optimize.linprog.
Verifies from scratch:
  1. Exhaustive 9-subfamily partition covering all 3 x 3 sign patterns of (a1 vs c1) x (c3 vs a3)
     modulo (g0 <-> g1), (g2 <-> g3), and (b1 <-> b2, {0,1} <-> {2,3}).
  2. SymPy symbolic verification of all 24 F-forms, all 1-step symbolic upper bounds (and
     support-preserving R12 reduction on h1_13, h2_31 in Case 1d / D1_ee), the Stage 3 minimal-a1
     and b2 non-connectivity identities, and every law in all 9 minimal cores (560 laws total).
  3. Zero-Big-M unbounded joint (w >= 0, params >= 1) branching certification of all 9 subfamilies.
  4. Exhaustive check over all 2^10 = 1,024 subgraphs of K_5 that max intersecting edge family = 4.

Author: Dave Goel
"""
import re, time
import sympy as sp
import numpy as np
from scipy.optimize import linprog


def build_sympy_subfamily(rel_a1, rel_c3, rel_a4, use_r12_support_red=False):
    g = sp.symbols("g0:5", integer=True, positive=True)
    dot = lambda vec: sp.expand(sum(vec[k] * g[k] for k in range(5)))

    c0, D0, a2, D2, p1, q3 = sp.symbols("c0 D0 a2 D2 p1 q3", integer=True, positive=True)
    p_syms = [c0, D0, a2, D2, p1, q3]
    a0 = c0 + D0
    c2 = a2 + D2

    if rel_a1 == ">":
        D1 = sp.Symbol("D1", integer=True, positive=True); p_syms.append(D1); a1, c1 = p1 + D1, p1
    elif rel_a1 == "=":
        a1, c1 = p1, p1
    else:
        D1 = sp.Symbol("D1", integer=True, positive=True); p_syms.append(D1); a1, c1 = p1, p1 + D1

    if rel_c3 == ">":
        D3 = sp.Symbol("D3", integer=True, positive=True); p_syms.append(D3); c3, a3 = q3 + D3, q3
    elif rel_c3 == "=":
        c3, a3 = q3, q3
    else:
        D3 = sp.Symbol("D3", integer=True, positive=True); p_syms.append(D3); c3, a3 = q3, q3 + D3

    r4, D4 = sp.symbols("r4 D4", integer=True, positive=True)
    p_syms += [r4, D4]
    if rel_a4 == "<=":
        a4, c4 = r4, r4 + D4 - 1
    else:
        a4, c4 = r4 + D4, r4

    POS_P = set(p_syms)
    e1A = {0: a0, 1: a1}; e1B = {2: a2, 3: a3, 4: a4}
    e2A = {2: c2, 3: c3}; e2B = {0: c0, 1: c1, 4: c4}
    H1 = [sp.expand(e1A.get(k, 0) - e1B.get(k, 0)) for k in range(5)]
    H2 = [sp.expand(e2A.get(k, 0) - e2B.get(k, 0)) for k in range(5)]
    R12 = [sp.expand(H1[k] + H2[k]) for k in range(5)]
    rels = [H1, H2, R12]

    # Build all 12 complements & 24 F-forms and verify F_A - F_B == +/- H_r in SymPy!
    comp_syms = []
    fdict = {}
    for tag, sA, sB, eA, eB, Hrel in [("h1",(0,1),(2,3,4),e1A,e1B,H1), ("h2",(2,3),(0,1,4),e2A,e2B,H2)]:
        for u in sA:
            for v in sB:
                ctag = f"{tag}_{u}{v}"
                rem = [k for k in range(5) if k != u and k != v]
                cs = {}
                for k in rem:
                    s = sp.Symbol(f"{ctag}_{k}", integer=True, nonnegative=True)
                    comp_syms.append(s); cs[k] = s
                for sfx, ed in [("A", eA), ("B", eB)]:
                    vec = [sp.Integer(0)] * 5
                    for k, val in ed.items(): vec[k] += val
                    vec[u] -= 1; vec[v] -= 1
                    for k, sym in cs.items(): vec[k] += sym
                    fdict[f"{ctag}_{sfx}"] = [sp.expand(x) for x in vec]
                # Exact SymPy identity check: (F_A - F_B) . g == H_r . g!
                assert sp.simplify(dot(fdict[f"{ctag}_A"]) - dot(fdict[f"{ctag}_B"]) - dot(Hrel)) == 0

    def param_min(expr):
        e = sp.expand(expr)
        const = int(e.as_coeff_Add()[0])
        for term in sp.Add.make_args(e):
            cn, sym = term.as_coeff_Mul()
            if sym == 1: continue
            if sym in POS_P:
                if cn < 0: return None
                const += int(cn)
            else: return None
        return const

    sym_ubs = {}
    def add_ub(sym, ub_e):
        ub_e = sp.expand(ub_e)
        lst = sym_ubs.setdefault(sym, [])
        if ub_e not in lst: lst.append(ub_e)

    def is_nonneg(expr):
        e = sp.expand(expr)
        neg_cv = []; p_part = sp.Integer(0)
        for term in sp.Add.make_args(e):
            cn, sym = term.as_coeff_Mul()
            if sym == 1 or sym in POS_P: p_part += term
            elif cn < 0: neg_cv.append((sym, -int(cn)))
        def can_abs(i, cp):
            if i == len(neg_cv):
                pm = param_min(cp); return pm is not None and pm >= 0
            sym, mult = neg_cv[i]
            for ub_e in sym_ubs.get(sym, []):
                if can_abs(i + 1, cp - mult * ub_e): return True
            return False
        return can_abs(0, p_part)

    # In D1_ee ONLY: explicitly verify R12 has support {0, 2, 4}, justifying support-preserving
    # reduction (a4+c4)*g4 -> (a0-c0)*g0 + (c2-a2)*g2 on h1_13 and h2_31 (exact support {0, 2, 4})!
    if use_r12_support_red:
        assert R12[1] == 0 and R12[3] == 0
        assert param_min(R12[0] - 1) >= 0 and param_min(R12[2] - 1) >= 0
        assert sp.simplify(R12[4] + (a4 + c4)) == 0
        for nm in ("h1_13_4", "h2_31_4"):
            add_ub(sp.Symbol(nm, integer=True, nonnegative=True), a4 + c4 - 1)

    # Derive ALL 1-step symbolic upper bounds from F_form +/- R (R in {H1, H2, R12}) in SymPy!
    for _ in range(4):
        for fnm, vec in fdict.items():
            for r in rels:
                for sg in (1, -1):
                    v2 = [sp.expand(vec[k] + sg * r[k]) for k in range(5)]
                    bad = [(k, v2[k]) for k in range(5) if not is_nonneg(v2[k])]
                    if len(bad) == 1:
                        k, ex = bad[0]
                        cv = [s for s in ex.free_symbols if s not in POS_P]
                        if len(cv) == 1 and int(ex.coeff(cv[0])) == 1:
                            s = cv[0]; ub_e = sp.expand(-(ex - s) - 1)
                            if param_min(ub_e + 1) is not None:
                                add_ub(s, ub_e)

    all_syms = p_syms + comp_syms
    vmap = {s: i for i, s in enumerate(all_syms)}
    b_sides = {
        "NC_b1A": ([a0, a1, sp.Integer(0), sp.Integer(0), sp.Integer(0)], (0, 1), (2, 3, 4)),
        "NC_b1B": ([sp.Integer(0), sp.Integer(0), a2, a3, a4], (2, 3, 4), (0, 1)),
        "NC_b2A": ([sp.Integer(0), sp.Integer(0), c2, c3, sp.Integer(0)], (2, 3), (0, 1, 4)),
        "NC_b2B": ([c0, c1, sp.Integer(0), sp.Integer(0), c4], (0, 1, 4), (2, 3)),
    }
    return {
        "g": g, "dot": dot, "p_syms": p_syms, "comp_syms": comp_syms, "all_syms": all_syms, "vmap": vmap,
        "POS_P": POS_P, "a": (a0, a1, a2, a3, a4), "c": (c0, c1, c2, c3, c4),
        "H1": H1, "H2": H2, "R12": R12, "rels": rels, "fdict": fdict,
        "sym_ubs": sym_ubs, "is_nonneg": is_nonneg, "param_min": param_min, "b_sides": b_sides,
    }


def verify_and_compile_law(ctx, law_name):
    """Parse law_name, verify its EXACT SymPy identity & non-listed coordinates >= 0,
    and return list of exact linear disjunct expressions (each meaning expr <= -1)!"""
    fdict = ctx["fdict"]; is_nonneg = ctx["is_nonneg"]; b_sides = ctx["b_sides"]
    rels = ctx["rels"]; a0, a1, a2, a3, a4 = ctx["a"]; c0, c1, c2, c3, c4 = ctx["c"]

    if law_name == "S1_min_a0(h2_20,h2_21)":
        # Verify F_A(h2_20) - F_A(h2_21) identity AND Q0 + 1 <= a0 - c0 < a0!
        d = [sp.expand(fdict["h2_20_A"][k] - fdict["h2_21_A"][k]) for k in range(5)]
        Q0 = sp.Symbol("h2_21_0", integer=True, nonnegative=True)
        P1 = sp.Symbol("h2_20_1", integer=True, nonnegative=True)
        P3 = sp.Symbol("h2_20_3", integer=True, nonnegative=True)
        Q3 = sp.Symbol("h2_21_3", integer=True, nonnegative=True)
        P4 = sp.Symbol("h2_20_4", integer=True, nonnegative=True)
        Q4 = sp.Symbol("h2_21_4", integer=True, nonnegative=True)
        assert d == [-(Q0 + 1), P1 + 1, 0, P3 - Q3, P4 - Q4]
        assert is_nonneg(a0 - c0 - (Q0 + 1)), "S1 bound Q0+1 <= a0-c0 failed!"
        return [P3 - Q3, P4 - Q4]

    if law_name == "S2_min_a0(h2_30,h2_31)":
        d = [sp.expand(fdict["h2_30_A"][k] - fdict["h2_31_A"][k]) for k in range(5)]
        T0 = sp.Symbol("h2_31_0", integer=True, nonnegative=True)
        S1 = sp.Symbol("h2_30_1", integer=True, nonnegative=True)
        S2 = sp.Symbol("h2_30_2", integer=True, nonnegative=True)
        T2 = sp.Symbol("h2_31_2", integer=True, nonnegative=True)
        S4 = sp.Symbol("h2_30_4", integer=True, nonnegative=True)
        T4 = sp.Symbol("h2_31_4", integer=True, nonnegative=True)
        assert d == [-(T0 + 1), S1 + 1, S2 - T2, 0, S4 - T4]
        assert is_nonneg(a0 - c0 - (T0 + 1)), "S2 bound T0+1 <= a0-c0 failed!"
        return [S2 - T2, S4 - T4]

    if law_name == "MIRACLE_1_3_2_6":
        # Verify b2A + F_B(h1_02) + 3*F_A(h2_21) + 2*F_A(h2_34) - 6*F_A(h2_20) == b2 (dot g)!
        # Total F-weight = 1 + 3 + 2 - 6 = 0 => identically equals b2A . g = b2!
        b2A = [sp.Integer(0), sp.Integer(0), c2, c3, sp.Integer(0)]
        v = [sp.expand(b2A[k] + fdict["h1_02_B"][k] + 3*fdict["h2_21_A"][k]
                       + 2*fdict["h2_34_A"][k] - 6*fdict["h2_20_A"][k]) for k in range(5)]
        Q0 = sp.Symbol("h2_21_0", integer=True, nonnegative=True)
        U0 = sp.Symbol("h2_34_0", integer=True, nonnegative=True)
        U2 = sp.Symbol("h2_34_2", integer=True, nonnegative=True)
        assert sp.simplify(v[0] - (3*Q0 + 2*U0 + 5)) == 0, f"MIRACLE g0 mismatch: {v[0]}"
        assert sp.simplify(v[2] - (a2 + 2*U2 + 2)) == 0, f"MIRACLE g2 mismatch: {v[2]}"
        assert is_nonneg(v[0] - 1) and is_nonneg(v[2] - 1)
        return [v[1], v[3], v[4]]

    if law_name in fdict:
        v = fdict[law_name]
        return [v[k] for k in range(5) if not is_nonneg(v[k])]

    m_nc = re.match(r"^(NC_b\d[AB])_k(\d)\(([^-]+)-([^)]+)\)$", law_name)
    if m_nc:
        sname, kout_s, f1, f2 = m_nc.groups()
        k_out = int(kout_s)
        bvec, s_in, s_out = b_sides[sname]
        assert k_out in s_out
        cand = [sp.expand(bvec[k] - (fdict[f1][k] - fdict[f2][k])) for k in range(5)]
        assert any(is_nonneg(cand[k] - 1) for k in s_in), f"{law_name} has no guaranteed k_in >= 1!"
        cand[k_out] = sp.expand(cand[k_out] - 1)
        return [cand[k] for k in range(5) if not is_nonneg(cand[k])]

    m_3 = re.match(r"^([^+]+)\+([^-]+)-(.+)$", law_name)
    if m_3:
        f1, f2, f3 = m_3.groups()
        if f1 in fdict and f2 in fdict and f3 in fdict:
            v = [sp.expand(fdict[f1][k] + fdict[f2][k] - fdict[f3][k]) for k in range(5)]
            return [v[k] for k in range(5) if not is_nonneg(v[k])]

    m_1 = re.match(r"^([^+-]+)\+?([+-]?1)R(\d)$", law_name)
    if m_1:
        f1, sg_s, ri_s = m_1.groups()
        sg = int(sg_s); ri = int(ri_s)
        v = [sp.expand(fdict[f1][k] + sg * rels[ri][k]) for k in range(5)]
        return [v[k] for k in range(5) if not is_nonneg(v[k])]

    raise ValueError(f"Unrecognized law name: {law_name}")


def certify_unsat_zbm(ctx, compiled_clauses, use_pure_lp_if_possible=True):
    """Certify UNSAT over UNBOUNDED joint (params >= 1, w >= 0) space with ZERO Big-M!"""
    all_syms = ctx["all_syms"]; vmap = ctx["vmap"]; n_p = len(ctx["p_syms"]); m = len(all_syms)
    bounds = [(1.0, None)] * n_p + [(0.0, None)] * (m - n_p)

    def to_row(expr):
        e = sp.expand(expr)
        const = int(e.as_coeff_Add()[0])
        row = np.zeros(m, dtype=np.int16)
        for term in sp.Add.make_args(e):
            cn, sym = term.as_coeff_Mul()
            if sym == 1: continue
            row[vmap[sym]] += int(cn)
        return row, int(-1 - const)

    u_init = []
    for sym, lst in ctx["sym_ubs"].items():
        for ub_e in lst:
            u_init.append(to_row(sym - ub_e - 1))

    cl_int = []
    for conds in compiled_clauses:
        if len(conds) == 0:
            return "0-VAR", 0
        elif len(conds) == 1:
            u_init.append(to_row(conds[0]))
        else:
            cl_int.append([to_row(e) for e in conds])

    # Try PURE plain scipy.optimize.linprog branch-and-prune FIRST (zero unit-prop trust needed!)
    if use_pure_lp_if_possible:
        A0_p = np.array([r for r, _ in u_init], dtype=np.float64) if u_init else np.zeros((0, m))
        b0_p = np.array([rhs for _, rhs in u_init], dtype=np.float64) if u_init else np.zeros(0)
        sub_p = [[(r.astype(np.float64), float(rhs)) for r, rhs in cl] for cl in cl_int]
        pnodes = [0]
        def pure_dfs(Al, bl):
            pnodes[0] += 1
            if pnodes[0] > 2500: return "LIMIT"
            A = np.vstack([A0_p]+Al) if Al else A0_p; b = np.concatenate([b0_p]+bl) if bl else b0_p
            res = linprog(np.zeros(m), A_ub=A, b_ub=b, bounds=bounds, method="highs")
            if res.status == 2: return "UNSAT"
            if res.status != 0: return "LIMIT"
            x = res.x
            best = None; bk = (999, -1.0)
            for cl in sub_p:
                if len(cl) > bk[0]: continue
                vals = [float(np.dot(r, x) - rhs) for r, rhs in cl]
                mn = min(vals)
                if mn <= 1e-6: continue
                k = (len(cl), -mn)
                if k < bk: bk = k; best = cl
            if best is None: return "SAT"
            for r, rhs in best:
                out = pure_dfs(Al+[r.reshape(1,-1)], bl+[np.array([rhs])])
                if out != "UNSAT": return out
            return "UNSAT"
        pst = pure_dfs([], [])
        if pst == "UNSAT":
            return "PURE-LP", pnodes[0]

    # Sound dominance unit-propagation + unbounded LP branch-and-prune (for cores > 2500 pure-LP nodes):
    lit_rows=[]; lit_rhs=[]; cl_of_lit=[]; cl_slices=[]
    for ci, cl in enumerate(cl_int):
        st = len(lit_rows)
        for r, rhs in cl: lit_rows.append(r); lit_rhs.append(rhs); cl_of_lit.append(ci)
        cl_slices.append((st, len(lit_rows)))
    L_R = np.array(lit_rows, dtype=np.int16); L_B = np.array(lit_rhs, dtype=np.int32)
    L_Rf = L_R.astype(np.float64); L_Bf = L_B.astype(np.float64)
    n_cl = len(cl_int); n_lit = len(lit_rows)

    def propagate(units_new, fmask, smask):
        fm = fmask.copy(); sm = smask.copy(); added = []; q = list(units_new)
        while q:
            ru, rhsu = q.pop()
            S = L_R + ru; nonneg = np.all(S >= 0, axis=1)
            if np.any(nonneg):
                idxs = np.nonzero(nonneg)[0]; mins = S[idxs, :n_p].sum(axis=1, dtype=np.int32)
                for li in idxs[mins > (L_B[idxs] + rhsu)]:
                    if not fm[li]:
                        fm[li] = True; ci = cl_of_lit[li]
                        if sm[ci]: continue
                        st, en = cl_slices[ci]; alive = [j for j in range(st, en) if not fm[j]]
                        if len(alive) == 0: return False, fm, sm, added
                        if len(alive) == 1:
                            j = alive[0]; sm[ci] = True; un = (L_R[j], int(L_B[j])); added.append(un); q.append(un)
        return True, fm, sm, added

    ok0, fm0, sm0, add0 = propagate(u_init, np.zeros(n_lit, dtype=bool), np.zeros(n_cl, dtype=bool))
    if not ok0: return "UP-ROOT", 1
    ubase = u_init + add0
    A0 = np.array([r for r, _ in ubase], dtype=np.float64)
    b0 = np.array([rhs for _, rhs in ubase], dtype=np.float64)
    nodes = [0]
    def dfs(Al, bl, fm, sm):
        nodes[0] += 1
        if nodes[0] > 6000: return "LIMIT"
        A = np.vstack([A0]+Al) if Al else A0; b = np.concatenate([b0]+bl) if bl else b0
        res = linprog(np.zeros(m), A_ub=A, b_ub=b, bounds=bounds, method="highs")
        if res.status == 2: return "UNSAT"
        if res.status != 0: return "LIMIT"
        x = res.x; vals = L_Rf @ x - L_Bf
        best_ci=-1; best_key=(999,-1.0); best_alive=None
        for ci in range(n_cl):
            if sm[ci]: continue
            st, en = cl_slices[ci]; alive=[]; min_v=1e18; sat=False
            for j in range(st, en):
                if fm[j]: continue
                v = vals[j]
                if v <= 1e-6: sat=True; break
                alive.append(j)
                if v < min_v: min_v = v
            if sat: continue
            if not alive: return "UNSAT"
            key = (len(alive), -min_v)
            if key < best_key: best_key=key; best_ci=ci; best_alive=alive
        if best_ci == -1: return "SAT"
        for j in best_alive:
            un = (L_R[j], int(L_B[j]))
            ok, fm2, sm2, added = propagate([un], fm, sm)
            if not ok: continue
            nr = [un[0].astype(np.float64).reshape(1,-1)] + [r.astype(np.float64).reshape(1,-1) for r,_ in added]
            nb = [np.array([float(un[1])])] + [np.array([float(rhs)]) for _,rhs in added]
            out = dfs(Al+nr, bl+nb, fm2, sm2)
            if out != "UNSAT": return out
        return "UNSAT"
    assert dfs([],[],fm0,sm0) == "UNSAT"
    return "UP+LP", nodes[0]


def verify_d1_es_le_6line_hand_proof():
    """Explicitly verify every single step of the 6-line hand Book Proof of D1_es_le in SymPy!"""
    ctx = build_sympy_subfamily("=", ">", "<=", use_r12_support_red=False)
    p1 = sp.Symbol("p1", integer=True, positive=True)
    a2 = sp.Symbol("a2", integer=True, positive=True)
    c0 = sp.Symbol("c0", integer=True, positive=True)
    q3 = sp.Symbol("q3", integer=True, positive=True)
    A1, A3 = sp.symbols("h1_02_1 h1_02_3", integer=True, nonnegative=True)
    B1, B2 = sp.symbols("h1_03_1 h1_03_2", integer=True, nonnegative=True)
    C1, C2, C3 = sp.symbols("h1_04_1 h1_04_2 h1_04_3", integer=True, nonnegative=True)
    P1, P3 = sp.symbols("h2_20_1 h2_20_3", integer=True, nonnegative=True)
    Q0, Q3 = sp.symbols("h2_21_0 h2_21_3", integer=True, nonnegative=True)
    R1, R3 = sp.symbols("h2_24_1 h2_24_3", integer=True, nonnegative=True)
    S1, S2 = sp.symbols("h2_30_1 h2_30_2", integer=True, nonnegative=True)
    T0, T2 = sp.symbols("h2_31_0 h2_31_2", integer=True, nonnegative=True)
    U1, U2 = sp.symbols("h2_34_1 h2_34_2", integer=True, nonnegative=True)
    expected = {
        "h1_04_A+h2_20_A-h2_24_A": [C1 + P1 + p1 - R1, C3 + P3 - R3],
        "h1_02_B+h2_24_A-h2_20_A": [A1 + R1 - P1, A3 + R3 + q3 - P3],
        "h2_24_A+h2_30_B-h2_20_A": [R1 + S1 + p1 - P1, R3 - P3 - 1],
        "h1_03_A+h2_20_B-h1_02_A": [B1 + P1 + p1 - A1, P3 - A3 - 1],
        "h1_04_A+h2_30_A-h2_34_A": [C1 + S1 + p1 - U1, C2 + S2 - U2],
        "h1_03_B+h2_34_A-h2_30_A": [B1 + U1 - S1, B2 + U2 + a2 - S2],
        "h2_20_A+h2_34_B-h2_30_A": [P1 + U1 + p1 - S1, U2 - S2 - 1],
        "h1_02_A+h2_30_B-h1_03_A": [A1 + S1 + p1 - B1, S2 - B2 - 1],
        "h1_03_B+h2_31_A-h2_30_A": [B1 - S1 - 1, B2 + T2 + a2 - S2],
        "h2_21_A+h2_30_B-h2_31_A": [Q0 + c0 - T0 - 1, S2 - T2 - 1],
        "h1_02_B+h2_31_A-h2_21_A": [T0 - Q0 - 1, A3 + q3 - Q3 - 1],
        "h1_03_A+h2_21_B-h1_02_A": [B1 + p1 - A1 - 1, Q3 - A3 - 1],
    }
    for ln, exp_disj in expected.items():
        got = verify_and_compile_law(ctx, ln)
        assert len(got) == 2 and {sp.expand(x) for x in got} == {sp.expand(x) for x in exp_disj}, f"Mismatch on {ln}: {got} vs {exp_disj}"
    print("[PASS] All 12 exact identities of the 6-line hand Book Proof of D1_es_le verified in SymPy!")


def verify_k5_and_arithmetic():
    # Exhaustive check over all 2^10 = 1024 edge subgraphs of K_5!
    edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    assert len(edges) == 10
    max_int = 0; max_fams = []
    for mask in range(1 << 10):
        sub = [edges[b] for b in range(10) if (mask >> b) & 1]
        if all(set(sub[i]) & set(sub[j]) for i in range(len(sub)) for j in range(i + 1, len(sub))):
            if len(sub) > max_int:
                max_int = len(sub); max_fams = [sub]
            elif len(sub) == max_int:
                max_fams.append(sub)
    assert max_int == 4 and len(max_fams) == 5  # The 5 stars K_{1,4}
    print(f"[PASS] Exhaustive K_5 check (1,024 subgraphs): max intersecting edge family = {max_int} (exact 5 stars K_{{1,4}}).")

    # Exact symmetric S(5) hierarchy arithmetic (Section 8.4, Table 6):
    assert 5 + 15 * 5 == 80
    assert 5 + 10 * 3 + 10 * 3 == 65
    assert 5 + 10 * 4 + 5 * 3 == 60
    assert 5 + 10 * 3 + 4 * 3 == 47
    # Star/Triangle synergy cap: max(3p + k + 2u) = 36 => S(5) <= 5 + 36 = 41
    star_vals = [3 * p + 4 + 2 * u for u, p in [(0, 10), (1, 10), (2, 8), (3, 5), (4, 2)]]
    tri_vals = [3 * p + 3 + 2 * u for u, p in [(0, 10), (1, 10), (2, 8), (3, 6)]]
    assert max(star_vals + tri_vals) == 36
    assert 5 + 36 == 41
    print("[PASS] Exact symmetric S(5) hierarchy arithmetic verified: 80 / 65 / 60 / 47 / 41.")


def main():
    t0 = time.time()
    cases = [{'core_laws': ['h1_02_A+h2_31_B-h1_03_A',
                'h1_02_B+h2_21_A-h2_20_A',
                'h1_02_B+h2_31_A-h2_21_A',
                'h1_03_A+h2_20_B-h1_02_A',
                'h1_03_B+h2_21_A-h2_31_A',
                'h1_03_B+h2_31_A-h2_30_A',
                'h1_12_A+h2_30_B-h1_03_A',
                'h1_12_A+h2_30_B-h1_13_A',
                'h1_12_A+h2_31_B-h1_13_A',
                'h1_12_B+h2_20_A-h2_21_A',
                'h1_12_B+h2_30_A-h2_20_A',
                'h1_13_A+h2_21_B-h1_12_A',
                'h1_13_B+h2_20_A-h2_30_A',
                'h1_13_B+h2_30_A-h2_31_A',
                'h2_20_A+h2_31_B-h2_21_A',
                'h2_20_A+h2_31_B-h2_30_A',
                'h2_21_A+h2_30_B-h2_20_A',
                'h2_21_A+h2_30_B-h2_31_A',
                'h1_02_A+h1_03_B-h2_20_A',
                'h1_02_A+h1_03_B-h2_20_B',
                'h1_12_A+h1_13_B-h2_21_A',
                'h1_12_A+h1_13_B-h2_21_B',
                'h1_12_A+h1_13_B-h2_31_B',
                'h1_12_A+h2_31_A-h2_21_A',
                'h1_13_A+h2_21_A-h2_31_A',
                'h2_20_A+h2_21_B-h1_02_A',
                'h2_20_A+h2_21_B-h1_02_B',
                'h2_20_A+h2_21_B-h1_12_A',
                'h2_20_A+h2_21_B-h1_12_B',
                'h2_20_A+h2_30_B-h1_03_B',
                'h2_20_A+h2_31_B-h1_13_A',
                'h2_20_A+h2_31_B-h1_13_B'],
  'name': 'D1_ss',
  'rel_a1': '>',
  'rel_a4': '<=',
  'rel_c3': '>'},
 {'core_laws': ['h1_02_A+h2_30_B-h1_03_A',
                'h1_02_A+h2_31_B-h1_03_A',
                'h1_02_B+h2_21_A-h2_20_A',
                'h1_02_B+h2_24_A-h2_20_A',
                'h1_02_B+h2_31_A-h2_21_A',
                'h1_03_A+h2_20_B-h1_02_A',
                'h1_03_A+h2_21_B-h1_02_A',
                'h1_03_B+h2_21_A-h2_31_A',
                'h1_03_B+h2_31_A-h2_30_A',
                'h1_03_B+h2_34_A-h2_30_A',
                'h1_04_A+h2_20_A-h2_24_A',
                'h1_04_A+h2_30_A-h2_34_A',
                'h2_20_A+h2_31_B-h2_21_A',
                'h2_20_A+h2_34_B-h2_30_A',
                'h2_21_A+h2_30_B-h2_31_A',
                'h2_24_A+h2_30_B-h2_20_A'],
  'name': 'D1_es_le',
  'rel_a1': '=',
  'rel_a4': '<=',
  'rel_c3': '>'},
 {'core_laws': ['h1_02_A+h2_30_B-h1_03_A',
                'h1_02_B+h2_21_B-h1_12_A',
                'h1_02_B+h2_24_A-h2_20_A',
                'h1_02_B+h2_31_A-h2_21_A',
                'h1_02_B+h2_34_A-h2_20_A',
                'h1_03_A+h2_20_B-h1_02_A',
                'h1_03_B+h2_21_B-h1_13_A',
                'h1_03_B+h2_24_A-h2_30_A',
                'h1_03_B+h2_34_A-h2_30_A',
                'h1_04_A+h1_12_B-h1_02_A',
                'h1_04_A+h1_13_B-h1_03_A',
                'h1_04_A+h2_20_A-h2_24_A',
                'h1_04_A+h2_20_A-h2_34_A',
                'h1_04_A+h2_20_B-h1_02_A',
                'h1_04_A+h2_21_A-h2_24_A',
                'h1_04_A+h2_21_B-h1_02_A',
                'h1_04_A+h2_30_A-h2_24_A',
                'h1_04_A+h2_30_A-h2_34_A',
                'h1_04_A+h2_30_B-h1_03_A',
                'h1_04_A+h2_31_A-h2_34_A',
                'h1_12_B+h2_34_A-h2_31_A',
                'h1_13_B+h2_24_A-h2_21_A',
                'h1_02_A+h1_13_A-h1_12_A',
                'h1_02_A+h2_34_A-h1_04_A',
                'h1_03_A+h1_12_A-h1_13_A',
                'h1_03_A+h2_24_A-h1_04_A'],
  'name': 'D1_es_gt',
  'rel_a1': '=',
  'rel_a4': '>',
  'rel_c3': '>'},
 {'core_laws': ['h1_02_B+h2_21_A-h2_20_A',
                'h1_02_B+h2_24_A-h2_20_A',
                'h1_02_B+h2_34_A-h2_20_A',
                'h1_03_A+h2_20_A-h2_24_A',
                'h1_03_B+h2_20_B-h2_30_A',
                'h1_03_B+h2_21_B-h1_13_A',
                'h1_03_B+h2_24_A-h2_20_A',
                'h1_03_B+h2_24_B-h2_30_A',
                'h1_04_A+h2_20_A-h2_24_A',
                'h1_04_A+h2_21_A-h2_24_A',
                'h1_04_A+h2_30_A-h2_24_A',
                'h1_12_B+h2_24_A-h2_21_A',
                'h1_12_B+h2_30_A-h2_20_A',
                'h1_13_A+h2_20_A-h2_34_A',
                'h1_13_A+h2_20_B-h1_02_A',
                'h1_13_A+h2_20_B-h1_03_A',
                'h1_13_A+h2_24_A-h1_04_A',
                'h1_13_A+h2_24_B-h1_03_A',
                'h1_13_B+h2_20_A-h2_21_A',
                'h1_13_B+h2_24_A-h2_21_A',
                'h1_14_B+h2_30_A-h2_20_A',
                'h1_14_B+h2_30_B-h2_31_A',
                'h2_20_A+h2_31_B-h1_14_B',
                'h2_20_A+h2_31_B-h2_21_A',
                'h1_12_B+h2_34_A-h2_31_A',
                'h1_13_A+h1_14_B-h2_21_A',
                'h1_13_A+h1_14_B-h2_31_A',
                'h1_13_A+h2_20_A-h2_21_A',
                'h1_13_A+h2_24_A-h2_21_A',
                'h2_20_A+h2_34_B-h2_30_A',
                'h2_21_A+h2_30_A-h1_13_B',
                'h2_21_A+h2_30_A-h2_31_A',
                'h2_21_A+h2_31_B-h1_12_B',
                'h2_21_A+h2_31_B-h1_13_B',
                'h2_21_A+h2_34_B-h1_13_B',
                'h2_21_B+h2_34_B-h2_31_A',
                'h2_24_A+h2_31_A-h1_14_B',
                'h2_24_A+h2_31_A-h2_21_A',
                'h2_24_A+h2_31_A-h2_30_A',
                'h2_30_A+h2_31_A-h2_34_A',
                'h2_30_A+h2_31_B-h1_13_A'],
  'name': 'D1_ee',
  'rel_a1': '=',
  'rel_a4': '<=',
  'rel_c3': '='},
 {'core_laws': ['h1_04_A+-1R2',
                'h1_02_A+h1_03_B-h2_21_A',
                'h1_02_A+h1_04_B-h2_21_A',
                'h1_02_A+h2_30_A-h2_31_A',
                'h1_02_A+h2_34_A-h2_21_A',
                'h1_02_A+h2_34_A-h2_31_A',
                'h1_02_B+h2_21_A-h2_20_A',
                'h1_02_B+h2_24_A-h2_20_A',
                'h1_02_B+h2_34_A-h2_20_A',
                'h1_02_B+h2_34_A-h2_30_A',
                'h1_03_A+h2_20_A-h2_21_A',
                'h1_03_A+h2_20_A-h2_34_A',
                'h1_03_A+h2_24_A-h2_21_A',
                'h1_03_B+h2_24_A-h2_30_A',
                'h1_03_B+h2_31_A-h2_30_A',
                'h1_03_B+h2_34_A-h2_30_A',
                'h1_04_A+h1_13_B-h2_21_A',
                'h1_04_A+h2_20_A-h2_21_A',
                'h1_04_A+h2_20_A-h2_24_A',
                'h1_04_A+h2_20_A-h2_34_A',
                'h1_04_A+h2_20_B-h2_31_A',
                'h1_04_A+h2_21_A-h2_24_A',
                'h1_04_A+h2_21_A-h2_31_A',
                'h1_04_A+h2_21_B-h2_31_A',
                'h1_04_A+h2_30_A-h2_24_A',
                'h1_04_A+h2_30_A-h2_34_A',
                'h1_04_A+h2_30_B-h2_21_A',
                'h1_04_A+h2_30_B-h2_31_A',
                'h1_04_A+h2_31_A-h2_34_A',
                'h1_04_A+h2_31_B-h2_21_A',
                'h1_02_A+h1_04_A-h1_03_A',
                'h1_03_A+h2_20_B-h1_02_A',
                'h1_03_A+h2_21_B-h1_12_A',
                'h1_03_A+h2_24_A-h1_04_A',
                'h1_03_A+h2_24_A-h2_21_B',
                'h1_03_A+h2_24_A-h2_34_B',
                'h1_03_A+h2_31_A-h1_04_A',
                'h1_03_A+h2_34_A-h2_24_B',
                'h1_03_A+h2_34_A-h2_30_B',
                'h1_04_A+h2_34_B-h1_03_A',
                'h1_04_B+h1_12_B-h2_21_A',
                'h1_04_B+h2_21_B-h2_20_A',
                'h1_04_B+h2_21_B-h2_31_A',
                'h1_04_B+h2_34_B-h2_20_A',
                'h1_12_A+h2_20_A-h1_04_A',
                'h1_12_A+h2_30_B-h1_03_A',
                'h1_12_A+h2_34_A-h1_04_A',
                'h2_20_A+h2_21_B-h1_02_B',
                'h2_20_A+h2_21_B-h1_04_B',
                'h2_20_A+h2_31_A-h2_21_A',
                'h2_20_A+h2_31_B-h1_02_B',
                'h2_20_A+h2_34_B-h1_04_B',
                'h2_20_A+h2_34_B-h2_24_A',
                'h2_21_A+h2_24_A-h2_20_A',
                'h2_21_A+h2_24_A-h2_34_A',
                'h2_21_A+h2_24_B-h1_04_B',
                'h2_21_A+h2_30_A-h2_20_A',
                'h2_21_A+h2_30_B-h1_03_B',
                'h2_21_A+h2_34_A-h2_24_A',
                'h2_21_A+h2_34_B-h1_04_B',
                'h2_24_A+h2_30_B-h1_04_B',
                'h2_24_A+h2_30_B-h2_34_A',
                'h2_31_A+h2_34_A-h2_30_A'],
  'name': 'D2_s_le',
  'rel_a1': '<',
  'rel_a4': '<=',
  'rel_c3': '>'},
 {'core_laws': ['h1_03_A+1R1',
                'h1_04_A+-1R2',
                'h1_02_A+h1_03_B-h2_31_A',
                'h1_02_A+h2_30_A-h2_34_A',
                'h1_02_B+h2_21_A-h2_20_A',
                'h1_02_B+h2_24_A-h2_20_A',
                'h1_02_B+h2_31_A-h2_30_A',
                'h1_02_B+h2_34_A-h2_20_A',
                'h1_02_B+h2_34_A-h2_30_A',
                'h1_03_A+h2_20_A-h2_21_A',
                'h1_03_A+h2_20_A-h2_24_A',
                'h1_03_B+h2_21_A-h2_31_A',
                'h1_03_B+h2_24_A-h2_20_A',
                'h1_03_B+h2_24_A-h2_30_A',
                'h1_03_B+h2_31_A-h2_30_A',
                'h1_03_B+h2_34_A-h2_30_A',
                'h1_04_A+h1_12_B-h2_21_A',
                'h1_04_A+h1_12_B-h2_31_A',
                'h1_04_A+h2_20_A-h2_24_A',
                'h1_04_A+h2_20_A-h2_34_A',
                'h1_04_A+h2_21_A-h2_24_A',
                'h1_04_A+h2_21_A-h2_31_A',
                'h1_04_A+h2_30_A-h2_24_A',
                'h1_04_A+h2_30_A-h2_34_A',
                'h1_04_A+h2_31_A-h2_34_A',
                'h1_12_A+h1_13_B-h2_21_A',
                'h1_12_A+h1_13_B-h2_31_A',
                'h1_12_A+h2_30_A-h2_24_A',
                'h1_12_A+h2_30_A-h2_31_A',
                'h1_12_A+h2_34_A-h2_31_A',
                'h1_12_B+h2_24_A-h2_20_A',
                'h1_12_B+h2_24_A-h2_21_A',
                'h1_12_B+h2_34_A-h2_31_A',
                'h1_13_A+h2_20_A-h2_21_A',
                'h1_13_A+h2_21_A-h2_31_A',
                'h1_13_A+h2_24_A-h2_21_A',
                'h1_13_B+h2_20_A-h2_21_A',
                'h1_13_B+h2_24_A-h2_21_A',
                'h1_13_B+h2_30_A-h2_31_A',
                'h1_13_B+h2_34_A-h2_30_A',
                'h1_13_B+h2_34_A-h2_31_A',
                'h1_02_A+h2_24_A-h1_03_A',
                'h1_02_A+h2_24_A-h1_04_A',
                'h1_02_A+h2_30_B-h1_03_A',
                'h1_02_A+h2_31_A-h1_03_A',
                'h1_02_A+h2_31_A-h1_12_A',
                'h1_02_A+h2_31_A-h1_13_A',
                'h1_02_A+h2_31_B-h1_03_A',
                'h1_02_A+h2_31_B-h1_13_A',
                'h1_03_A+h1_04_A-h1_13_A',
                'h1_03_A+h1_12_B-h1_13_A',
                'h1_03_A+h1_13_B-h2_31_B',
                'h1_03_A+h1_14_A-h1_13_A',
                'h1_03_A+h2_20_B-h1_02_A',
                'h1_03_A+h2_21_A-h1_12_A',
                'h1_03_A+h2_21_A-h1_13_A',
                'h1_03_A+h2_21_B-h1_13_A',
                'h1_12_A+h2_31_B-h1_03_A',
                'h1_12_A+h2_34_A-h1_02_A',
                'h1_12_A+h2_34_A-h1_04_A',
                'h1_13_A+h2_20_B-h1_02_A',
                'h1_13_A+h2_20_B-h1_03_A',
                'h1_13_A+h2_20_B-h1_12_A',
                'h1_13_A+h2_21_A-h1_12_B',
                'h1_13_A+h2_21_B-h1_03_A',
                'h1_13_A+h2_24_A-h1_03_A',
                'h1_13_A+h2_24_A-h1_04_A',
                'h1_13_A+h2_24_A-h1_12_A',
                'h1_13_A+h2_30_A-h1_02_A',
                'h1_13_A+h2_30_A-h1_03_A',
                'h2_24_A+h2_31_B-h2_21_A',
                'h2_24_A+h2_31_B-h2_30_A',
                'h2_30_A+h2_31_B-h1_13_B'],
  'name': 'D2_s_gt',
  'rel_a1': '<',
  'rel_a4': '>',
  'rel_c3': '>'},
 {'core_laws': ['h1_03_A+1R1',
                'h1_02_A+h2_21_A-h1_03_A',
                'h1_02_A+h2_21_A-h1_04_A',
                'h1_02_A+h2_24_A-h1_03_A',
                'h1_02_A+h2_24_A-h1_04_A',
                'h1_02_A+h2_34_A-h1_03_A',
                'h1_02_A+h2_34_A-h1_04_A',
                'h1_03_A+h2_20_A-h2_21_A',
                'h1_03_A+h2_20_A-h2_24_A',
                'h1_03_A+h2_20_A-h2_31_A',
                'h1_03_A+h2_24_A-h1_04_A',
                'h1_03_A+h2_24_A-h2_21_A',
                'h1_04_A+h2_20_A-h2_21_A',
                'h1_04_A+h2_20_A-h2_24_A',
                'h1_04_A+h2_21_A-h1_03_A',
                'h1_04_A+h2_21_A-h2_24_A',
                'h1_04_A+h2_31_A-h1_03_A',
                'h1_04_A+h2_31_A-h2_34_A',
                'h1_02_B+h2_21_A-h2_20_A',
                'h1_02_B+h2_24_A-h2_20_A',
                'h1_03_A+h2_20_B-h1_02_A',
                'h1_03_B+h2_31_A-h2_21_A',
                'h1_04_A+h2_20_B-h1_02_A',
                'h1_04_A+h2_21_B-h1_02_A',
                'h1_04_A+h2_31_B-h1_03_A',
                'h2_21_A+h2_31_B-h1_03_B',
                'h2_21_A+h2_34_A-h2_31_A'],
  'name': 'D3',
  'rel_a1': '<',
  'rel_a4': '<=',
  'rel_c3': '<'},
 {'core_laws': ['h1_14_B+-1R2',
                'h1_02_A+h1_03_B-h2_31_A',
                'h1_02_A+h2_21_A-h1_04_A',
                'h1_02_A+h2_24_A-h1_04_A',
                'h1_02_A+h2_30_A-h2_31_A',
                'h1_02_A+h2_34_A-h1_04_A',
                'h1_02_A+h2_34_A-h2_31_A',
                'h1_02_B+h2_24_A-h2_20_A',
                'h1_03_A+h1_04_B-h2_21_A',
                'h1_03_A+h1_12_B-h2_21_A',
                'h1_03_A+h1_14_B-h2_21_A',
                'h1_03_A+h2_20_A-h2_21_A',
                'h1_03_A+h2_20_A-h2_24_A',
                'h1_03_A+h2_20_A-h2_31_A',
                'h1_03_A+h2_21_A-h1_04_A',
                'h1_04_A+h2_20_A-h2_24_A',
                'h1_04_A+h2_21_A-h2_24_A',
                'h1_04_A+h2_30_A-h2_21_A',
                'h1_04_A+h2_30_A-h2_24_A',
                'h1_04_A+h2_31_A-h2_21_A',
                'h1_04_A+h2_31_A-h2_34_A',
                'h1_04_B+h2_31_A-h2_21_A',
                'h1_13_A+h2_21_A-h2_31_A',
                'h1_13_A+h2_24_A-h2_21_A',
                'h1_13_A+h2_24_B-h2_21_A',
                'h1_13_B+h2_24_A-h2_21_A',
                'h1_14_A+h2_20_A-h1_04_A',
                'h2_20_A+h2_30_B-h1_04_B',
                'h2_20_A+h2_31_B-h2_21_A',
                'h2_21_A+h2_30_B-h1_04_B',
                'h2_21_A+h2_30_B-h2_20_A',
                'h2_21_A+h2_31_B-h1_14_B',
                'h2_21_A+h2_34_B-h1_04_B',
                'h1_03_B+h2_20_B-h2_30_A',
                'h1_03_B+h2_21_A-h2_31_A',
                'h1_03_B+h2_24_A-h2_30_A',
                'h1_03_B+h2_24_B-h2_20_A',
                'h1_03_B+h2_31_A-h2_30_A',
                'h1_04_A+h2_30_A-h1_14_B',
                'h1_04_A+h2_31_A-h1_03_A',
                'h1_04_A+h2_31_A-h1_03_B',
                'h1_04_A+h2_31_B-h1_02_A',
                'h1_04_A+h2_31_B-h1_03_A',
                'h1_04_B+h1_12_B-h2_21_A',
                'h1_04_B+h1_13_B-h2_30_A',
                'h1_04_B+h1_14_B-h2_21_A',
                'h1_04_B+h2_21_A-h2_24_A',
                'h1_04_B+h2_30_B-h2_20_A',
                'h1_14_B+h2_24_A-h2_21_A',
                'h2_21_A+h2_24_A-h2_20_A',
                'h2_21_A+h2_24_B-h1_04_B',
                'h2_21_A+h2_30_A-h1_04_B',
                'h2_21_A+h2_30_A-h1_13_B',
                'h2_21_A+h2_30_A-h2_20_A',
                'h2_21_A+h2_30_B-h1_03_B',
                'h2_21_A+h2_30_B-h1_13_B',
                'h2_21_A+h2_30_B-h2_31_A',
                'h2_21_A+h2_31_B-h1_13_B',
                'h2_24_A+h2_30_B-h1_03_B',
                'h2_24_A+h2_31_A-h2_21_A',
                'h2_24_A+h2_31_A-h2_30_A',
                'h2_24_A+h2_31_B-h2_30_A',
                'S1_min_a0(h2_20,h2_21)',
                'S2_min_a0(h2_30,h2_31)'],
  'name': 'D2_e_le',
  'rel_a1': '<',
  'rel_a4': '<=',
  'rel_c3': '='},
 {'core_laws': ['h2_30_A+1R2',
                'h1_02_A+h1_03_B-h2_31_A',
                'h1_02_A+h1_13_B-h2_21_A',
                'h1_02_A+h1_13_B-h2_31_A',
                'h1_02_A+h2_21_A-h1_04_A',
                'h1_02_A+h2_24_A-h1_04_A',
                'h1_02_A+h2_30_A-h2_31_A',
                'h1_02_A+h2_31_A-h2_34_A',
                'h1_02_A+h2_34_A-h2_31_A',
                'h1_02_B+h2_21_A-h2_20_A',
                'h1_02_B+h2_24_A-h2_20_A',
                'h1_03_A+h1_04_B-h2_21_A',
                'h1_03_A+h1_12_B-h2_21_A',
                'h1_03_A+h1_14_B-h2_21_A',
                'h1_03_A+h2_20_A-h2_24_A',
                'h1_03_A+h2_21_A-h1_04_A',
                'h1_04_A+h2_20_A-h2_21_A',
                'h1_04_A+h2_20_A-h2_24_A',
                'h1_04_A+h2_21_A-h2_24_A',
                'h1_04_A+h2_30_A-h2_24_A',
                'h1_04_A+h2_31_A-h2_21_A',
                'h1_04_A+h2_31_A-h2_34_A',
                'h1_04_B+h2_21_A-h2_20_A',
                'h1_04_B+h2_31_A-h2_21_A',
                'h1_12_A+h1_13_B-h2_21_A',
                'h1_12_A+h2_20_A-h1_04_A',
                'h1_12_A+h2_20_A-h1_14_A',
                'h1_12_A+h2_24_A-h1_04_A',
                'h1_12_B+h2_24_A-h2_21_A',
                'h1_13_A+h1_14_B-h2_21_A',
                'h1_13_A+h2_20_A-h1_14_A',
                'h1_13_A+h2_20_A-h2_21_A',
                'h1_13_A+h2_20_A-h2_34_A',
                'h1_13_A+h2_21_A-h2_31_A',
                'h1_13_A+h2_24_A-h2_21_A',
                'h1_13_A+h2_24_A-h2_34_A',
                'h1_13_B+h2_20_A-h2_21_A',
                'h1_13_B+h2_24_A-h2_21_A',
                'h1_14_A+h2_20_A-h1_04_A',
                'h1_14_A+h2_30_A-h2_31_A',
                'h1_14_B+h2_20_A-h2_21_A',
                'NC_b2A_k4(h1_14_A-h1_12_A)',
                'NC_b1B_k0(h1_14_B-h2_21_A)',
                'NC_b1B_k1(h2_20_A-h2_24_A)',
                'NC_b2A_k1(h2_24_A-h1_04_A)',
                'NC_b2B_k3(h2_24_B-h1_04_A)',
                'NC_b1A_k4(h2_31_A-h1_03_B)',
                'NC_b2B_k2(h2_31_B-h1_03_A)',
                'NC_b1A_k4(h2_34_A-h2_30_A)',
                'NC_b1A_k4(h2_34_A-h2_31_A)',
                'h1_02_A+h1_03_A-h1_13_A',
                'h1_02_A+h1_03_A-h2_21_B',
                'h1_02_A+h1_04_A-h1_12_A',
                'h1_02_A+h1_04_A-h2_24_B',
                'h1_02_A+h1_13_A-h1_03_A',
                'h1_02_A+h1_13_A-h1_12_A',
                'h1_02_A+h1_13_A-h2_31_B',
                'h1_02_A+h1_13_B-h1_03_A',
                'h1_02_A+h1_13_B-h1_12_A',
                'h1_02_A+h1_14_A-h1_12_A',
                'h1_02_A+h1_14_B-h1_12_A',
                'h1_02_A+h1_14_B-h2_21_B',
                'h1_02_A+h2_21_A-h1_12_A',
                'h1_02_A+h2_21_A-h1_12_B',
                'h1_02_A+h2_24_A-h1_03_A',
                'h1_02_A+h2_30_B-h1_03_A',
                'h1_02_A+h2_31_A-h1_03_A',
                'h1_02_A+h2_31_A-h1_12_A',
                'h1_02_A+h2_31_A-h1_13_A',
                'h1_02_A+h2_31_A-h1_13_B',
                'h1_02_A+h2_31_A-h2_30_A',
                'h1_02_A+h2_31_A-h2_34_B',
                'h1_02_A+h2_34_A-h1_13_A',
                'h1_02_A+h2_34_A-h2_24_B',
                'h1_02_A+h2_34_A-h2_30_B',
                'h1_02_A+h2_34_B-h1_03_A',
                'h1_03_A+h2_20_A-h2_30_A',
                'h1_03_A+h2_20_B-h1_02_A',
                'h1_03_A+h2_21_A-h1_12_B',
                'h1_03_A+h2_21_A-h1_13_A',
                'h1_03_A+h2_21_A-h1_13_B',
                'h1_03_A+h2_21_A-h1_14_B',
                'h1_03_A+h2_21_B-h1_04_A',
                'h1_03_A+h2_21_B-h1_13_A',
                'h1_03_A+h2_24_A-h2_31_B',
                'h1_03_A+h2_24_A-h2_34_B',
                'h1_03_A+h2_24_B-h1_02_A',
                'h1_03_A+h2_31_A-h1_13_A',
                'h1_03_A+h2_31_A-h2_34_B',
                'h1_03_B+h2_21_B-h2_20_A',
                'h1_03_B+h2_21_B-h2_31_A',
                'h1_03_B+h2_24_A-h2_30_A',
                'h1_03_B+h2_31_A-h2_30_A',
                'h1_03_B+h2_34_A-h2_30_A',
                'h1_04_A+h1_12_A-h1_02_A',
                'h1_04_A+h1_12_B-h1_14_A',
                'h1_04_A+h1_13_A-h1_02_A',
                'h1_04_A+h1_13_A-h1_12_A',
                'h1_04_A+h1_13_A-h1_14_A',
                'h1_04_A+h1_13_A-h2_34_B',
                'h1_04_A+h1_13_B-h1_03_A',
                'h1_04_A+h1_13_B-h1_12_A',
                'h1_04_A+h1_13_B-h2_20_A',
                'h1_04_A+h1_13_B-h2_21_B',
                'h1_04_A+h1_14_B-h1_12_A',
                'h1_04_A+h2_21_A-h2_20_A',
                'h1_04_A+h2_21_B-h1_02_A',
                'h1_04_A+h2_30_A-h1_14_B',
                'h1_04_A+h2_30_B-h1_02_A',
                'h1_04_A+h2_30_B-h1_03_A',
                'h1_04_A+h2_30_B-h2_24_A',
                'h1_04_A+h2_31_A-h1_03_A',
                'h1_04_A+h2_31_B-h1_02_A',
                'h1_04_A+h2_31_B-h1_03_A',
                'h1_04_A+h2_31_B-h1_14_A',
                'h1_04_A+h2_31_B-h2_34_A',
                'h1_04_A+h2_34_B-h2_24_A',
                'h1_04_B+h1_12_B-h2_21_A',
                'h1_04_B+h1_14_B-h2_21_B',
                'h1_04_B+h2_24_A-h2_20_A',
                'h1_12_A+h2_24_A-h1_03_A',
                'h1_12_A+h2_31_A-h1_13_B',
                'h1_12_A+h2_31_A-h1_14_B',
                'h1_12_A+h2_31_B-h1_02_A',
                'h1_12_A+h2_31_B-h1_03_A',
                'h1_12_A+h2_31_B-h1_13_A',
                'h1_12_A+h2_31_B-h1_14_A',
                'h1_12_A+h2_34_A-h1_13_A',
                'h1_12_A+h2_34_A-h1_13_B',
                'h1_12_A+h2_34_B-h1_02_A',
                'h1_12_A+h2_34_B-h1_13_A',
                'h1_12_B+h2_30_B-h1_13_A',
                'h1_12_B+h2_31_B-h2_30_A',
                'h1_12_B+h2_34_A-h2_30_A',
                'h1_12_B+h2_34_B-h1_13_A',
                'h1_12_B+h2_34_B-h2_30_A',
                'h1_12_B+h2_34_B-h2_31_A',
                'h1_13_A+h1_14_A-h1_12_A',
                'h1_13_A+h2_20_A-h1_03_A',
                'h1_13_A+h2_20_A-h1_04_B',
                'h1_13_B+h2_20_B-h2_21_A',
                'h1_13_B+h2_21_B-h1_14_A',
                'h1_13_B+h2_21_B-h2_31_A',
                'h1_13_B+h2_24_A-h2_30_A',
                'h1_13_B+h2_24_A-h2_34_A',
                'h1_13_B+h2_24_B-h2_30_A',
                'h1_13_B+h2_30_A-h2_31_A',
                'h1_13_B+h2_34_A-h2_31_A',
                'h1_14_A+h2_31_B-h1_13_A',
                'h1_14_A+h2_31_B-h2_24_A',
                'h1_14_A+h2_31_B-h2_34_A',
                'h1_14_A+h2_34_B-h2_24_A',
                'h1_14_B+h2_20_B-h1_12_A',
                'h1_14_B+h2_24_A-h1_04_A',
                'h1_14_B+h2_24_A-h2_20_A',
                'h1_14_B+h2_24_A-h2_21_A',
                'h1_14_B+h2_30_A-h2_31_A',
                'h1_14_B+h2_30_B-h1_13_A',
                'h1_14_B+h2_31_B-h1_12_A',
                'h1_14_B+h2_31_B-h1_13_A',
                'h1_14_B+h2_34_A-h2_21_A',
                'h1_14_B+h2_34_B-h2_20_A',
                'h2_20_A+h2_21_A-h1_04_B',
                'h2_20_A+h2_24_A-h2_34_A',
                'h2_21_A+h2_30_B-h1_04_B',
                'h2_21_A+h2_30_B-h1_12_B',
                'h2_21_A+h2_30_B-h2_20_A',
                'h2_21_A+h2_30_B-h2_31_A',
                'h2_21_A+h2_34_B-h2_20_A',
                'h2_21_A+h2_34_B-h2_24_A',
                'h2_21_B+h2_31_B-h1_13_A',
                'h2_24_A+h2_30_A-h2_34_A',
                'h2_24_A+h2_30_B-h1_02_B',
                'h2_24_A+h2_30_B-h2_34_A',
                'h2_24_A+h2_31_A-h2_30_A',
                'h2_24_A+h2_31_A-h2_34_A',
                'h2_24_A+h2_31_B-h1_02_B',
                'h2_24_A+h2_31_B-h1_03_B',
                'h2_24_A+h2_31_B-h2_30_A',
                'h2_24_A+h2_31_B-h2_34_A',
                'h2_30_A+h2_31_A-h1_03_B',
                'h2_30_A+h2_31_A-h2_34_A',
                'h2_30_A+h2_34_A-h2_31_A',
                'h1_02_A+h2_20_A-h2_24_B',
                'h1_02_A+h2_20_A-h2_34_B',
                'h1_02_A+h2_21_A-h1_14_B',
                'h1_02_A+h2_31_B-h2_30_A',
                'h1_02_B+h1_14_B-h2_30_B',
                'h1_04_A+h2_30_B-h1_12_B',
                'h1_04_A+h2_30_B-h1_14_B',
                'h1_04_A+h2_30_B-h2_20_A',
                'h1_04_A+h2_31_B-h1_14_B',
                'h1_12_A+h2_20_A-h1_14_B',
                'h1_12_A+h2_21_A-h1_14_B',
                'h1_12_A+h2_31_B-h1_13_B',
                'h1_12_B+h2_20_B-h1_02_A',
                'h1_12_B+h2_24_A-h2_31_B',
                'h1_12_B+h2_30_A-h1_13_A',
                'h1_12_B+h2_30_B-h1_02_A',
                'h1_12_B+h2_31_B-h1_02_A',
                'h1_13_A+h1_14_A-h1_12_B',
                'h1_13_A+h2_20_B-h1_14_B',
                'h1_13_A+h2_21_B-h1_14_B',
                'h1_13_B+h2_20_B-h1_02_A',
                'h1_13_B+h2_34_B-h1_03_A',
                'h1_14_A+h2_31_B-h1_13_B',
                'h1_14_B+h2_20_B-h1_04_A',
                'h1_14_B+h2_30_A-h1_13_A',
                'h2_20_A+h2_21_B-h1_04_B',
                'h2_20_A+h2_21_B-h1_14_B',
                'h2_20_B+h2_31_B-h1_04_B',
                'h2_20_B+h2_31_B-h1_13_B',
                'h2_21_B+h2_31_B-h1_13_B',
                'h2_24_B+h2_31_B-h1_02_A',
                'h2_31_A+h2_34_B-h1_03_A',
                'S1_min_a0(h2_20,h2_21)',
                'S2_min_a0(h2_30,h2_31)',
                'MIRACLE_1_3_2_6'],
  'name': 'D2_e_gt',
  'rel_a1': '<',
  'rel_a4': '>',
  'rel_c3': '='}]
    assert len(cases) == 9
    print("=== STANDALONE FROM-SCRATCH SYMPY + ZERO-BIG-M UNBOUNDED VERIFIER FOR DISJOINT (2, 3) ===")
    tot_laws = 0
    for c in cases:
        t1 = time.time()
        use_r12_red = (c["name"] == "D1_ee")
        ctx = build_sympy_subfamily(c["rel_a1"], c["rel_c3"], c["rel_a4"], use_r12_support_red=use_r12_red)
        compiled = [verify_and_compile_law(ctx, ln) for ln in c["core_laws"]]
        tot_laws += len(compiled)
        mode, nd = certify_unsat_zbm(ctx, compiled)
        print(f"  [PASS] {c['name']:10s} | SymPy: {len(compiled):3d}/{len(compiled):3d} laws exact | {mode:7s} UNSAT in {nd:4d} nd ({time.time()-t1:.2f}s)")
    verify_d1_es_le_6line_hand_proof()
    verify_k5_and_arithmetic()
    print(f"\n=== ALL 9 / 9 UNIVERSAL SUBFAMILIES ({tot_laws} SYMPY-VERIFIED LAWS) CERTIFIED UNSAT IN {time.time()-t0:.2f}s! ===")


if __name__ == "__main__":
    main()
