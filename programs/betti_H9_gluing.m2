-- Verify exact gluing Betti vectors of k[H_9(m)] for m = 2, 3 over F_32003 (Table 4),
-- where H_9(m) = 2 * H_8(m) + N * d_8(m) with d_8(m) = g_1 + g_2 = 2*a_m + 2*m + 1 (odd).
-- Author: Dave Goel

for r from 2 to 3 do (
    ar := r*(r+1)*(2*r+3);
    Dr := 2*(r+1)^2;
    g8 := {ar, ar+r, ar+r+1, ar+2*r+1, ar+Dr, ar+Dr+r, ar+Dr+r+1, ar+Dr+2*r+1};
    -- d_8(m) = g_1 + g_2 = 2*a_m + 2*m + 1 is odd (hence not in 2*H_8(m)) and 2*d_8 in 2*H_8(m).
    d8 := g8#1 + g8#2;
    g9 := append(apply(g8, g -> 2*g), d8);
    R8 := ZZ/32003[x_0..x_7, Degrees => g8];
    S := ZZ/32003[t];
    I8 := ker map(S, R8, apply(g8, g -> t^g));
    F8 := res I8;
    b8 := apply(toList(0..length F8), i -> rank F8_i);

    R9 := ZZ/32003[y_0..y_8, Degrees => g9];
    I9 := ker map(S, R9, apply(g9, g -> t^g));
    F9 := res I9;
    b9 := apply(toList(0..length F9), i -> rank F9_i);
    b9Pred := apply(toList(0..8), i -> (if i <= 7 then b8#i else 0) + (if i >= 1 then b8#(i-1) else 0));
    << "r=" << r << " H8 Betti: " << b8 << endl;
    << "r=" << r << " H9 Betti: " << b9 << endl;
    << "r=" << r << " Pred H9 : " << b9Pred << "  MATCH=" << (b9 == b9Pred) << endl;
)
exit 0
