/-
  Erdős Problem #301 — Lean 4.32.2 Exact-Rational Profile Arithmetic Certificate (V11)
  Bound: 5231575 / 6604416 ≈ 0.7921328699 < 330079 / 412776 ≈ 0.79965647 (V10+) < 4/5
  Parameters: M = 1441440, D = 288 divisors, U_end = 112 (down from 147 in V10+)

  Authorship: Externally assisted reference-prototype (Founder Rule 2026-12-16).
  Zero LLMs, zero Qwen, zero Mathlib (`Init`/`Std` only), zero `sorry`, zero `ofReduceBool`,
  zero `maxRecDepth` override, zero custom axioms.

  Scope of this Lean 4.32.2 kernel certificate:
    - Kernel-verifies c_M = 55/252 normalization over all 288 divisors of M = 1441440.
    - Kernel-verifies strict divisor ordering, M % d = 0, 0 <= ub_i <= i+1,
      and full monotonicity ub_i <= ub_(i+1) across all 288 prefixes.
    - Kernel-verifies U_end = 112 (35 below V10+'s 147).
    - Kernel-verifies exact weighted reciprocal-difference sum equals 5231575 / 6604416
      (weightedDiffScaled = 5231575, saving 49689 over V10+'s 5281264).
    - Kernel-verifies 5231575 / 6604416 < 4/5 and < 330079 / 412776 (V10+).
  Provenance note:
    - Per-prefix block bounds ub_i were computed via self-contained OR-Tools CP-SAT with
      exact `fractions.Fraction`-audited hyperedges + divisor-lattice coset decomposition
      (D(1440), D(10080), D(15840), D(18720)) + backward/forward monotone tightening
      (export receipt sha256: 3d0b18118eb5b53fbfe1b6cb88b309502994476a22bfda381b55c90f947bb6df).
    - In addition, 15 early prefixes (idx 0..13 and 16, carrying 93.89% of the reciprocal-
      difference weight measure) are directly kernel-verified inside Lean 4.32.2 via
      `erdos301_v11_farkas_prefixes.lean` using `FastFarkas.checkFarkasDualInt_sound`.
-/

namespace Erdos301V11ProfileCert

def M : Nat := 1441440

inductive ProfTree where
  | leaf (idx d nextD ub : Nat) : ProfTree
  | node (l r : ProfTree) : ProfTree

def ProfTree.count : ProfTree → Nat
  | .leaf _ _ _ _ => 1
  | .node l r => l.count + r.count

def ProfTree.recipScaled : ProfTree → Nat
  | .leaf _ d _ _ => M / d
  | .node l r => l.recipScaled + r.recipScaled

def ProfTree.weightedDiffScaled : ProfTree → Nat
  | .leaf _ d nextD ub =>
      if nextD == 0 then ub * (M / d)
      else ub * (M / d - M / nextD)
  | .node l r => l.weightedDiffScaled + r.weightedDiffScaled

def ProfTree.firstD : ProfTree → Nat
  | .leaf _ d _ _ => d
  | .node l _ => l.firstD

def ProfTree.lastD : ProfTree → Nat
  | .leaf _ d _ _ => d
  | .node _ r => r.lastD

def ProfTree.firstUb : ProfTree → Nat
  | .leaf _ _ _ ub => ub
  | .node l _ => l.firstUb

def ProfTree.lastUb : ProfTree → Nat
  | .leaf _ _ _ ub => ub
  | .node _ r => r.lastUb

def ProfTree.lastNextD : ProfTree → Nat
  | .leaf _ _ nd _ => nd
  | .node _ r => r.lastNextD

def ProfTree.valid : ProfTree → Bool
  | .leaf idx d nextD ub =>
      (0 < d) && (M % d == 0) && (ub ≤ idx + 1) && (nextD == 0 || d < nextD)
  | .node l r =>
      l.valid && r.valid && (l.lastD < r.firstD) && (l.lastNextD == r.firstD) && (l.lastUb ≤ r.firstUb)

def profileV11Tree : ProfTree :=
  (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 0 1 2 1) (ProfTree.leaf 1 2 3 2)) (ProfTree.node (ProfTree.leaf 2 3 4 3) (ProfTree.leaf 3 4 5 4))) (ProfTree.node (ProfTree.node (ProfTree.leaf 4 5 6 5) (ProfTree.leaf 5 6 7 5)) (ProfTree.node (ProfTree.leaf 6 7 8 6) (ProfTree.node (ProfTree.leaf 7 8 9 7) (ProfTree.leaf 8 9 10 8))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 9 10 11 9) (ProfTree.leaf 10 11 12 10)) (ProfTree.node (ProfTree.leaf 11 12 13 10) (ProfTree.leaf 12 13 14 11))) (ProfTree.node (ProfTree.node (ProfTree.leaf 13 14 15 12) (ProfTree.leaf 14 15 16 12)) (ProfTree.node (ProfTree.leaf 15 16 18 13) (ProfTree.node (ProfTree.leaf 16 18 20 14) (ProfTree.leaf 17 20 21 14)))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 18 21 22 15) (ProfTree.leaf 19 22 24 16)) (ProfTree.node (ProfTree.leaf 20 24 26 16) (ProfTree.leaf 21 26 28 17))) (ProfTree.node (ProfTree.node (ProfTree.leaf 22 28 30 17) (ProfTree.leaf 23 30 32 17)) (ProfTree.node (ProfTree.leaf 24 32 33 18) (ProfTree.node (ProfTree.leaf 25 33 35 19) (ProfTree.leaf 26 35 36 19))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 27 36 39 19) (ProfTree.leaf 28 39 40 20)) (ProfTree.node (ProfTree.leaf 29 40 42 20) (ProfTree.leaf 30 42 44 21))) (ProfTree.node (ProfTree.node (ProfTree.leaf 31 44 45 22) (ProfTree.leaf 32 45 48 22)) (ProfTree.node (ProfTree.leaf 33 48 52 22) (ProfTree.node (ProfTree.leaf 34 52 55 23) (ProfTree.leaf 35 55 56 23))))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 36 56 60 23) (ProfTree.leaf 37 60 63 23)) (ProfTree.node (ProfTree.leaf 38 63 65 23) (ProfTree.leaf 39 65 66 24))) (ProfTree.node (ProfTree.node (ProfTree.leaf 40 66 70 24) (ProfTree.leaf 41 70 72 24)) (ProfTree.node (ProfTree.leaf 42 72 77 25) (ProfTree.node (ProfTree.leaf 43 77 78 25) (ProfTree.leaf 44 78 80 25))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 45 80 84 26) (ProfTree.leaf 46 84 88 26)) (ProfTree.node (ProfTree.leaf 47 88 90 26) (ProfTree.leaf 48 90 91 27))) (ProfTree.node (ProfTree.node (ProfTree.leaf 49 91 96 27) (ProfTree.leaf 50 96 99 27)) (ProfTree.node (ProfTree.leaf 51 99 104 28) (ProfTree.node (ProfTree.leaf 52 104 105 28) (ProfTree.leaf 53 105 110 28)))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 54 110 112 29) (ProfTree.leaf 55 112 117 30)) (ProfTree.node (ProfTree.leaf 56 117 120 31) (ProfTree.leaf 57 120 126 31))) (ProfTree.node (ProfTree.node (ProfTree.leaf 58 126 130 31) (ProfTree.leaf 59 130 132 32)) (ProfTree.node (ProfTree.leaf 60 132 140 32) (ProfTree.node (ProfTree.leaf 61 140 143 32) (ProfTree.leaf 62 143 144 33))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 63 144 154 34) (ProfTree.leaf 64 154 156 34)) (ProfTree.node (ProfTree.leaf 65 156 160 35) (ProfTree.leaf 66 160 165 35))) (ProfTree.node (ProfTree.node (ProfTree.leaf 67 165 168 35) (ProfTree.leaf 68 168 176 36)) (ProfTree.node (ProfTree.leaf 69 176 180 36) (ProfTree.node (ProfTree.leaf 70 180 182 37) (ProfTree.leaf 71 182 195 38)))))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 72 195 198 38) (ProfTree.leaf 73 198 208 39)) (ProfTree.node (ProfTree.leaf 74 208 210 40) (ProfTree.leaf 75 210 220 41))) (ProfTree.node (ProfTree.node (ProfTree.leaf 76 220 224 41) (ProfTree.leaf 77 224 231 42)) (ProfTree.node (ProfTree.leaf 78 231 234 43) (ProfTree.node (ProfTree.leaf 79 234 240 43) (ProfTree.leaf 80 240 252 44))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 81 252 260 45) (ProfTree.leaf 82 260 264 45)) (ProfTree.node (ProfTree.leaf 83 264 273 45) (ProfTree.leaf 84 273 280 45))) (ProfTree.node (ProfTree.node (ProfTree.leaf 85 280 286 46) (ProfTree.leaf 86 286 288 46)) (ProfTree.node (ProfTree.leaf 87 288 308 46) (ProfTree.node (ProfTree.leaf 88 308 312 46) (ProfTree.leaf 89 312 315 47)))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 90 315 330 48) (ProfTree.leaf 91 330 336 49)) (ProfTree.node (ProfTree.leaf 92 336 352 49) (ProfTree.leaf 93 352 360 50))) (ProfTree.node (ProfTree.node (ProfTree.leaf 94 360 364 51) (ProfTree.leaf 95 364 385 52)) (ProfTree.node (ProfTree.leaf 96 385 390 52) (ProfTree.node (ProfTree.leaf 97 390 396 52) (ProfTree.leaf 98 396 416 53))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 99 416 420 54) (ProfTree.leaf 100 420 429 54)) (ProfTree.node (ProfTree.leaf 101 429 440 55) (ProfTree.leaf 102 440 455 55))) (ProfTree.node (ProfTree.node (ProfTree.leaf 103 455 462 55) (ProfTree.leaf 104 462 468 56)) (ProfTree.node (ProfTree.leaf 105 468 480 56) (ProfTree.node (ProfTree.leaf 106 480 495 56) (ProfTree.leaf 107 495 504 57))))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 108 504 520 58) (ProfTree.leaf 109 520 528 58)) (ProfTree.node (ProfTree.leaf 110 528 546 58) (ProfTree.leaf 111 546 560 58))) (ProfTree.node (ProfTree.node (ProfTree.leaf 112 560 572 58) (ProfTree.leaf 113 572 585 59)) (ProfTree.node (ProfTree.leaf 114 585 616 59) (ProfTree.node (ProfTree.leaf 115 616 624 60) (ProfTree.leaf 116 624 630 60))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 117 630 660 61) (ProfTree.leaf 118 660 672 61)) (ProfTree.node (ProfTree.leaf 119 672 693 61) (ProfTree.leaf 120 693 715 62))) (ProfTree.node (ProfTree.node (ProfTree.leaf 121 715 720 63) (ProfTree.leaf 122 720 728 63)) (ProfTree.node (ProfTree.leaf 123 728 770 63) (ProfTree.node (ProfTree.leaf 124 770 780 63) (ProfTree.leaf 125 780 792 63)))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 126 792 819 64) (ProfTree.leaf 127 819 840 65)) (ProfTree.node (ProfTree.leaf 128 840 858 65) (ProfTree.leaf 129 858 880 65))) (ProfTree.node (ProfTree.node (ProfTree.leaf 130 880 910 65) (ProfTree.leaf 131 910 924 65)) (ProfTree.node (ProfTree.leaf 132 924 936 65) (ProfTree.node (ProfTree.leaf 133 936 990 65) (ProfTree.leaf 134 990 1001 65))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 135 1001 1008 66) (ProfTree.leaf 136 1008 1040 67)) (ProfTree.node (ProfTree.leaf 137 1040 1056 67) (ProfTree.leaf 138 1056 1092 67))) (ProfTree.node (ProfTree.node (ProfTree.leaf 139 1092 1120 67) (ProfTree.leaf 140 1120 1144 67)) (ProfTree.node (ProfTree.leaf 141 1144 1155 68) (ProfTree.node (ProfTree.leaf 142 1155 1170 69) (ProfTree.leaf 143 1170 1232 69))))))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 144 1232 1248 69) (ProfTree.leaf 145 1248 1260 69)) (ProfTree.node (ProfTree.leaf 146 1260 1287 69) (ProfTree.leaf 147 1287 1320 70))) (ProfTree.node (ProfTree.node (ProfTree.leaf 148 1320 1365 70) (ProfTree.leaf 149 1365 1386 70)) (ProfTree.node (ProfTree.leaf 150 1386 1430 70) (ProfTree.node (ProfTree.leaf 151 1430 1440 70) (ProfTree.leaf 152 1440 1456 70))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 153 1456 1540 71) (ProfTree.leaf 154 1540 1560 72)) (ProfTree.node (ProfTree.leaf 155 1560 1584 72) (ProfTree.leaf 156 1584 1638 72))) (ProfTree.node (ProfTree.node (ProfTree.leaf 157 1638 1680 72) (ProfTree.leaf 158 1680 1716 72)) (ProfTree.node (ProfTree.leaf 159 1716 1760 72) (ProfTree.node (ProfTree.leaf 160 1760 1820 72) (ProfTree.leaf 161 1820 1848 73)))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 162 1848 1872 74) (ProfTree.leaf 163 1872 1980 74)) (ProfTree.node (ProfTree.leaf 164 1980 2002 74) (ProfTree.leaf 165 2002 2016 75))) (ProfTree.node (ProfTree.node (ProfTree.leaf 166 2016 2080 76) (ProfTree.leaf 167 2080 2145 76)) (ProfTree.node (ProfTree.leaf 168 2145 2184 76) (ProfTree.node (ProfTree.leaf 169 2184 2288 77) (ProfTree.leaf 170 2288 2310 78))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 171 2310 2340 78) (ProfTree.leaf 172 2340 2464 78)) (ProfTree.node (ProfTree.leaf 173 2464 2520 79) (ProfTree.leaf 174 2520 2574 79))) (ProfTree.node (ProfTree.node (ProfTree.leaf 175 2574 2640 79) (ProfTree.leaf 176 2640 2730 79)) (ProfTree.node (ProfTree.leaf 177 2730 2772 80) (ProfTree.node (ProfTree.leaf 178 2772 2860 81) (ProfTree.leaf 179 2860 2912 81))))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 180 2912 3003 81) (ProfTree.leaf 181 3003 3080 82)) (ProfTree.node (ProfTree.leaf 182 3080 3120 83) (ProfTree.leaf 183 3120 3168 83))) (ProfTree.node (ProfTree.node (ProfTree.leaf 184 3168 3276 83) (ProfTree.leaf 185 3276 3360 84)) (ProfTree.node (ProfTree.leaf 186 3360 3432 85) (ProfTree.node (ProfTree.leaf 187 3432 3465 85) (ProfTree.leaf 188 3465 3640 85))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 189 3640 3696 86) (ProfTree.leaf 190 3696 3744 87)) (ProfTree.node (ProfTree.leaf 191 3744 3960 87) (ProfTree.leaf 192 3960 4004 87))) (ProfTree.node (ProfTree.node (ProfTree.leaf 193 4004 4095 88) (ProfTree.leaf 194 4095 4290 88)) (ProfTree.node (ProfTree.leaf 195 4290 4368 88) (ProfTree.node (ProfTree.leaf 196 4368 4576 89) (ProfTree.leaf 197 4576 4620 90)))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 198 4620 4680 90) (ProfTree.leaf 199 4680 5005 90)) (ProfTree.node (ProfTree.leaf 200 5005 5040 90) (ProfTree.leaf 201 5040 5148 90))) (ProfTree.node (ProfTree.node (ProfTree.leaf 202 5148 5280 91) (ProfTree.leaf 203 5280 5460 91)) (ProfTree.node (ProfTree.leaf 204 5460 5544 91) (ProfTree.node (ProfTree.leaf 205 5544 5720 92) (ProfTree.leaf 206 5720 6006 92))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 207 6006 6160 92) (ProfTree.leaf 208 6160 6240 92)) (ProfTree.node (ProfTree.leaf 209 6240 6435 92) (ProfTree.leaf 210 6435 6552 92))) (ProfTree.node (ProfTree.node (ProfTree.leaf 211 6552 6864 93) (ProfTree.leaf 212 6864 6930 93)) (ProfTree.node (ProfTree.leaf 213 6930 7280 94) (ProfTree.node (ProfTree.leaf 214 7280 7392 94) (ProfTree.leaf 215 7392 7920 95)))))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 216 7920 8008 95) (ProfTree.leaf 217 8008 8190 96)) (ProfTree.node (ProfTree.leaf 218 8190 8580 96) (ProfTree.leaf 219 8580 8736 96))) (ProfTree.node (ProfTree.node (ProfTree.leaf 220 8736 9009 97) (ProfTree.leaf 221 9009 9240 98)) (ProfTree.node (ProfTree.leaf 222 9240 9360 98) (ProfTree.node (ProfTree.leaf 223 9360 10010 98) (ProfTree.leaf 224 10010 10080 98))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 225 10080 10296 98) (ProfTree.leaf 226 10296 10920 98)) (ProfTree.node (ProfTree.leaf 227 10920 11088 98) (ProfTree.leaf 228 11088 11440 98))) (ProfTree.node (ProfTree.node (ProfTree.leaf 229 11440 12012 99) (ProfTree.leaf 230 12012 12320 99)) (ProfTree.node (ProfTree.leaf 231 12320 12870 99) (ProfTree.node (ProfTree.leaf 232 12870 13104 99) (ProfTree.leaf 233 13104 13728 99)))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 234 13728 13860 99) (ProfTree.leaf 235 13860 14560 99)) (ProfTree.node (ProfTree.leaf 236 14560 15015 99) (ProfTree.leaf 237 15015 15840 100))) (ProfTree.node (ProfTree.node (ProfTree.leaf 238 15840 16016 100) (ProfTree.leaf 239 16016 16380 100)) (ProfTree.node (ProfTree.leaf 240 16380 17160 100) (ProfTree.node (ProfTree.leaf 241 17160 18018 100) (ProfTree.leaf 242 18018 18480 100))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 243 18480 18720 100) (ProfTree.leaf 244 18720 20020 100)) (ProfTree.node (ProfTree.leaf 245 20020 20592 100) (ProfTree.leaf 246 20592 21840 101))) (ProfTree.node (ProfTree.node (ProfTree.leaf 247 21840 22176 101) (ProfTree.leaf 248 22176 22880 102)) (ProfTree.node (ProfTree.leaf 249 22880 24024 102) (ProfTree.node (ProfTree.leaf 250 24024 25740 103) (ProfTree.leaf 251 25740 26208 103))))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 252 26208 27720 104) (ProfTree.leaf 253 27720 30030 104)) (ProfTree.node (ProfTree.leaf 254 30030 32032 105) (ProfTree.leaf 255 32032 32760 105))) (ProfTree.node (ProfTree.node (ProfTree.leaf 256 32760 34320 105) (ProfTree.leaf 257 34320 36036 105)) (ProfTree.node (ProfTree.leaf 258 36036 36960 106) (ProfTree.node (ProfTree.leaf 259 36960 40040 106) (ProfTree.leaf 260 40040 41184 106))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 261 41184 43680 107) (ProfTree.leaf 262 43680 45045 107)) (ProfTree.node (ProfTree.leaf 263 45045 48048 107) (ProfTree.leaf 264 48048 51480 108))) (ProfTree.node (ProfTree.node (ProfTree.leaf 265 51480 55440 108) (ProfTree.leaf 266 55440 60060 108)) (ProfTree.node (ProfTree.leaf 267 60060 65520 108) (ProfTree.node (ProfTree.leaf 268 65520 68640 108) (ProfTree.leaf 269 68640 72072 108)))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 270 72072 80080 109) (ProfTree.leaf 271 80080 90090 109)) (ProfTree.node (ProfTree.leaf 272 90090 96096 110) (ProfTree.leaf 273 96096 102960 111))) (ProfTree.node (ProfTree.node (ProfTree.leaf 274 102960 110880 111) (ProfTree.leaf 275 110880 120120 111)) (ProfTree.node (ProfTree.leaf 276 120120 131040 111) (ProfTree.node (ProfTree.leaf 277 131040 144144 111) (ProfTree.leaf 278 144144 160160 111))))) (ProfTree.node (ProfTree.node (ProfTree.node (ProfTree.leaf 279 160160 180180 111) (ProfTree.leaf 280 180180 205920 111)) (ProfTree.node (ProfTree.leaf 281 205920 240240 111) (ProfTree.leaf 282 240240 288288 111))) (ProfTree.node (ProfTree.node (ProfTree.leaf 283 288288 360360 112) (ProfTree.leaf 284 360360 480480 112)) (ProfTree.node (ProfTree.leaf 285 480480 720720 112) (ProfTree.node (ProfTree.leaf 286 720720 1441440 112) (ProfTree.leaf 287 1441440 0 112))))))))))

theorem profileV11_count : profileV11Tree.count = 288 := by decide

theorem profileV11_valid_and_monotone : profileV11Tree.valid = true := by decide

theorem profileV11_u_end : profileV11Tree.lastUb = 112 := by decide

theorem cM_normalization : 55 * profileV11Tree.recipScaled = 252 * M := by decide

theorem v11_density_exact :
    55 * profileV11Tree.weightedDiffScaled * 6604416 = 5231575 * 252 * M := by decide

theorem v11_strictly_lt_four_fifths : 5231575 * 5 < 4 * 6604416 := by decide

theorem v11_strictly_lt_v10 : 5231575 * 412776 < 330079 * 6604416 := by decide

end Erdos301V11ProfileCert

#print axioms Erdos301V11ProfileCert.profileV11_count
#print axioms Erdos301V11ProfileCert.profileV11_valid_and_monotone
#print axioms Erdos301V11ProfileCert.profileV11_u_end
#print axioms Erdos301V11ProfileCert.cM_normalization
#print axioms Erdos301V11ProfileCert.v11_density_exact
#print axioms Erdos301V11ProfileCert.v11_strictly_lt_four_fifths
#print axioms Erdos301V11ProfileCert.v11_strictly_lt_v10
