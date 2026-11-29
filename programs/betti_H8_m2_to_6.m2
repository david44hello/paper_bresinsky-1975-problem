-- Compute exact Betti vectors of k[H_8(m)] for m = 2..6 over F_32003 (Table 4).
-- Author: Dave Goel

canMon = (x, L, L1, c1, c2) -> (
    m := 1_(ring x#0);
    for k from 1 to L do (
        e1 := if k > L - c1 then 1 else 0;
        e2 := if k > L - c2 then 1 else 0;
        e3 := if k > L - L1 then 1 else 0;
        idx := e1 + 2*e2 + 4*e3;
        m = m * x#idx;
    );
    m
)

buildHminiIdeal = (r, kk) -> (
    ar := r*(r+1)*(2*r+3);
    Dr := 2*(r+1)^2;
    gensH := {ar, ar+r, ar+r+1, ar+2*r+1, ar+Dr, ar+Dr+r, ar+Dr+r+1, ar+Dr+2*r+1};
    R := kk[x_0..x_7, Degrees => gensH];
    xs := gens R;
    rels := {
        xs#1*xs#2 - xs#0*xs#3,
        xs#1*xs#4 - xs#0*xs#5,
        xs#2*xs#4 - xs#0*xs#6,
        xs#1*xs#6 - xs#0*xs#7,
        xs#2*xs#5 - xs#0*xs#7,
        xs#3*xs#4 - xs#0*xs#7,
        xs#3*xs#5 - xs#1*xs#7,
        xs#3*xs#6 - xs#2*xs#7,
        xs#5*xs#6 - xs#4*xs#7
    };
    for c from 0 to r do rels = append(rels, canMon(xs, r, r, c, r) - canMon(xs, r+1, 0, c, 0));
    for L1 from 0 to r+1 do for d from 0 to 1 do rels = append(rels, canMon(xs, r+1, L1, 0, r+d) - canMon(xs, r+1, L1, r+1, d));
    for L1 from r to r+1 do for c2 from 2 to r-1 do rels = append(rels, canMon(xs, r+1, L1, r+1, c2) - canMon(xs, r+2, L1-r, 0, c2));
    for L1 from 1 to r-1 do for c from 0 to 1 do rels = append(rels, canMon(xs, r+2, L1, r+1+c, r+2) - canMon(xs, r+2, L1+1, c, 0));
    for c from 0 to r+1 do rels = append(rels, canMon(xs, r+1, r+1, c, 0) - canMon(xs, r+2, 0, c, r+2));
    for c from 0 to 1 do for c2 from 1 to r-1 do rels = append(rels, canMon(xs, r+1, r+1, c, c2) - canMon(xs, r+2, 0, r+1+c, c2+2));
    rels = append(rels, canMon(xs, r+1, r+1, 1, r) - canMon(xs, r+2, 0, r+2, r+2));
    (R, ideal rels, gensH)
)

for r from 2 to 6 do (
    (R, I, gensH) := buildHminiIdeal(r, ZZ/32003);
    t0 := cpuTime();
    F := res(I);
    t1 := cpuTime();
    bvec := apply(toList(0..length F), i -> rank F_i);
    << "r=" << r << ": " << bvec << " [" << (t1 - t0) << "s]" << endl;
    if r == 3 then (
        ar := r*(r+1)*(2*r+3);
        Dr := 2*(r+1)^2;
        -- Show degrees of b_3 grouped by approximate L = floor(d / ar)
        for idx from 1 to 3 do (
            degs := sort flatten degrees F_idx;
            td := tally degs;
            Lcounts := tally apply(degs, d -> d // ar);
            << "  r=3 b_" << idx << " L-buckets (d // ar): " << Lcounts << endl;
        );
        -- Print first 20 degrees of b_3 in bucket L = r+2 and L = r+3
        d3 := sort unique flatten degrees F_3;
        << "  r=3 sample b_3 degrees (first 25): " << take(d3, 25) << endl;
    );
)
exit 0
