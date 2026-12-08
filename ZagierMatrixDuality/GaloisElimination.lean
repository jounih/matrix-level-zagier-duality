import GaloisField

/-!
# GaloisElimination: Complete Off-Line Galois-Pell & Weak-Nahm Elimination

Self-contained Lean 4.36.0 formalization (pure stdlib, zero `sorry`, zero `native_decide`):

1. **Exact All-`m` Two-Loop `c₁` Derivation for `M_m`**:
   - Derives the exact `K4 = ℚ(r)` coefficients `a₀, a₁, a₂, a₃` of `c₁(M_m, b)` directly
     from the 3×3 Hessian `H_Mm`, its inverse `G_Mm`, and the two-loop Wick contraction formula.
2. **`det7_all_rational_shifts` (`m = 1`, `det = 7`)**:
   - Unconditional classification for ALL `B, S, β ∈ ℚ`:
     `c₁(M₁, b) ∈ ℚ ↔ S = 1 ∧ (B = 0 ∨ B = 1/2)`, via 3-adic impossibility of `1088 S² = 3`.
3. **`all_odd_m_galois_elimination` (ALL `m ≥ 1`, including all odd `m ≥ 1`)**:
   - Reduces `S ≠ 1` to `X² - 481 Z² = 25` (`X = 1443 m - 190 > 0`), classifies every positive-`X`
     solution via Nagell's descent bound `|Z₀| ≤ 219804` and coprime factor decomposition,
     and excludes both orbits `(5, 0)` and `(18949, ±864)` modulo `(3, 13, 37)`.
4. **`all_p_weak_nahm_galois` (ALL `a, v` with `denom(v/a) = p ≥ 3`, and `N_p` for all `p ≥ 3`)**:
   - Derives `(ρ + 1)² (c₁ - c) = A₀ + A₁ ρ + A₂ ρ²` directly from the 3×3 Hessian of `D_{a,v}((2))`,
     proves `{1, ρ, ρ²}` linear independence over `ℚ(√5)` for ALL `p ≥ 3` via quadratic-extension
     companion algebra and Lucas polynomials, and eliminates `S ≠ 1` and `b_B ∉ {0, 1}`.
-/

namespace ZagierMatrixDuality

/-! ## Section 1: Exact Two-Loop `c₁` Formula for $M_m$ and Determinant-7 Theorem -/

/-- Durfee shift vector `b(B, S, β) = (B + β/4, (S - 1)/2 + β, (S - 1)/2 - β)` in `K4`. -/
def b_Mm (B S beta : Rat) : K4 × K4 × K4 :=
  (K4.ofRat (B + beta / 4), K4.ofRat ((S - 1) / 2 + beta), K4.ofRat ((S - 1) / 2 - beta))

private def k4_get (i : Fin 3) (v : K4 × K4 × K4) : K4 :=
  match i with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2

private def mat3_get (i j : Fin 3) (A : Mat3 K4) : K4 :=
  match i, j with
  | 0, 0 => A.a00 | 0, 1 => A.a01 | 0, 2 => A.a02
  | 1, 0 => A.a10 | 1, 1 => A.a11 | 1, 2 => A.a12
  | 2, 0 => A.a20 | 2, 1 => A.a21 | 2, 2 => A.a22

/-- Diagonal two-loop Euler-Maclaurin contribution `EV2` for `M_m`. -/
def EV2_Mm (m : Rat) : K4 :=
  let G := G_Mm m
  let term := fun i : Fin 3 =>
    let l0 := k4_get i L0_Mm
    let lm1 := k4_get i Lm1_Mm
    let lm2 := k4_get i Lm2_Mm
    let gii := mat3_get i i G
    K4.ofRat (-(1 / 24)) - K4.ofRat (1 / 12) * l0 +
      K4.ofRat (1 / 4) * lm1 * gii - K4.ofRat (1 / 8) * lm2 * (gii * gii)
  term 0 + term 1 + term 2

/-- Pure-`α` Wick contraction `t_{αα}` for `M_m`. -/
def t_aa_Mm (m : Rat) : K4 :=
  let G := G_Mm m
  let al := fun i : Fin 3 => K4.ofRat (1 / 6) * k4_get i Lm1_Mm
  let pair := fun i j : Fin 3 =>
    let gii := mat3_get i i G
    let gjj := mat3_get j j G
    let gij := mat3_get i j G
    al i * al j * (K4.ofRat 9 * gii * gjj * gij + K4.ofRat 6 * (gij * gij * gij))
  let row := fun i : Fin 3 => pair i 0 + pair i 1 + pair i 2
  row 0 + row 1 + row 2

/-- Linear-quadratic shift Wick contraction `t_{uu}` for `M_m`. -/
def t_uu_Mm (m B S beta : Rat) : K4 :=
  let G := G_Mm m
  let bv := b_Mm B S beta
  let u := fun i : Fin 3 => k4_get i bv + K4.ofRat (1 / 2) * k4_get i L0_Mm
  let row := fun i : Fin 3 =>
    u i * (u 0 * mat3_get i 0 G + u 1 * mat3_get i 1 G + u 2 * mat3_get i 2 G)
  row 0 + row 1 + row 2

/-- Cross Wick contraction `t_{uα}` for `M_m`. -/
def t_ua_Mm (m B S beta : Rat) : K4 :=
  let G := G_Mm m
  let bv := b_Mm B S beta
  let u := fun i : Fin 3 => k4_get i bv + K4.ofRat (1 / 2) * k4_get i L0_Mm
  let va := fun j : Fin 3 => K4.ofRat (1 / 6) * k4_get j Lm1_Mm * mat3_get j j G
  let Gva := fun i : Fin 3 =>
    mat3_get i 0 G * va 0 + mat3_get i 1 G * va 1 + mat3_get i 2 G * va 2
  K4.ofRat (-6) * (u 0 * Gva 0 + u 1 * Gva 1 + u 2 * Gva 2)

/-- Complete two-loop Wick formula `c₁(M_m, b)` in `K4 = ℚ(r)`. -/
def c1_Mm_wick (m B S beta : Rat) : K4 :=
  EV2_Mm m + K4.ofRat (1 / 2) * (t_uu_Mm m B S beta + t_ua_Mm m B S beta + t_aa_Mm m)

/-- Closed-form basis coefficients `[r⁰], [r¹], [r²], [r³]` of `c₁(M_m, b)` (eqs. (4.2)–(4.5)). -/
def a0_Mm (m B S beta : Rat) : Rat :=
  -( (2709 * m - 375) * S * S - 336 * m * S * B + 180 * S * beta -
      (2658 * m - 390) * S - 192 * m * B * B + 336 * m * B -
      60 * beta * beta - 180 * beta + 13 * m - 15 ) / (960 * m)

def a1_Mm (m B S beta : Rat) : Rat :=
  (S - 1) * ((151 * m - 20) * S - 16 * m * B + 10 * beta + 2 * m) / (40 * m)

def a2_Mm (m B S beta : Rat) : Rat :=
  -( (303 * m - 40) * S * S - 32 * m * S * B + 20 * S * beta -
      (298 * m - 40) * S - 64 * m * B * B + 64 * m * B - 20 * beta - 5 * m ) / (160 * m)

def a3_Mm (m B S beta : Rat) : Rat :=
  (S - 1) * ((189 * m - 25) * S - 24 * m * B + 10 * beta + 4 * m) / (80 * m)

private theorem rat_lin_div_mul (a b c m : Rat) (hc : c ≠ 0) (hm : m ≠ 0) :
    (a * m + b) / (c * m) = a / c + (b / c) * m⁻¹ := by
  have hcm : c * m ≠ 0 := fun h => by
    rcases Rat.mul_eq_zero.mp h with h0 | h0
    · exact hc h0
    · exact hm h0
  have h1 : (a * m + b) / (c * m) * (c * m) = (a / c + (b / c) * m⁻¹) * (c * m) := by grind
  calc (a * m + b) / (c * m)
      = ((a * m + b) / (c * m)) * (c * m) * (c * m)⁻¹ := by grind
    _ = (a / c + (b / c) * m⁻¹) * (c * m) * (c * m)⁻¹ := by rw [h1]
    _ = a / c + (b / c) * m⁻¹ := by grind

private def G_Mm_inv (m : Rat) : Mat3 K4 :=
  let im := m⁻¹
  let g00 : K4 := ⟨2 / 5, 0, 4 / 5, 0⟩
  let g01 : K4 := ⟨3 / 10, -(2 / 5), 1 / 10, -(3 / 10)⟩
  let g02 : K4 := ⟨2 / 5, -(2 / 5), 3 / 10, -(3 / 10)⟩
  let g11 : K4 := ⟨-(229 / 40) + (5 / 8) * im, 153 / 20 - (3 / 4) * im,
                    -(153 / 40) + (3 / 8) * im, 24 / 5 - (1 / 2) * im⟩
  let g12 : K4 := ⟨-(113 / 20) + (3 / 4) * im, 151 / 20 - im,
                    -(19 / 5) + (1 / 2) * im, 189 / 40 - (5 / 8) * im⟩
  let g22 : K4 := ⟨-(111 / 20) + im, 149 / 20 - (5 / 4) * im,
                    -(149 / 40) + (5 / 8) * im, 93 / 20 - (3 / 4) * im⟩
  ⟨ g00, g01, g02,
    g01, g11, g12,
    g02, g12, g22 ⟩

private theorem G_Mm_eq_inv (m : Rat) (hm : m ≠ 0) : G_Mm m = G_Mm_inv m := by
  have h40 : (40 : Rat) ≠ 0 := by grind
  have h20 : (20 : Rat) ≠ 0 := by grind
  have h10 : (10 : Rat) ≠ 0 := by grind
  dsimp only [G_Mm, G_Mm_inv]
  ext <;> simp only []
  all_goals
    try rfl
  · rw [show (25 - 229 * m) / (40 * m) = (-229 * m + 25) / (40 * m) by grind,
      rat_lin_div_mul (-229) 25 40 m h40 hm]; grind
  · rw [show (153 * m - 15) / (20 * m) = (153 * m + (-15)) / (20 * m) by grind,
      rat_lin_div_mul 153 (-15) 20 m h20 hm]; grind
  · rw [show (15 - 153 * m) / (40 * m) = (-153 * m + 15) / (40 * m) by grind,
      rat_lin_div_mul (-153) 15 40 m h40 hm]; grind
  · rw [show (48 * m - 5) / (10 * m) = (48 * m + (-5)) / (10 * m) by grind,
      rat_lin_div_mul 48 (-5) 10 m h10 hm]; grind
  · rw [show (15 - 113 * m) / (20 * m) = (-113 * m + 15) / (20 * m) by grind,
      rat_lin_div_mul (-113) 15 20 m h20 hm]; grind
  · rw [show (151 * m - 20) / (20 * m) = (151 * m + (-20)) / (20 * m) by grind,
      rat_lin_div_mul 151 (-20) 20 m h20 hm]; grind
  · rw [show (5 - 38 * m) / (10 * m) = (-38 * m + 5) / (10 * m) by grind,
      rat_lin_div_mul (-38) 5 10 m h10 hm]; grind
  · rw [show (189 * m - 25) / (40 * m) = (189 * m + (-25)) / (40 * m) by grind,
      rat_lin_div_mul 189 (-25) 40 m h40 hm]; grind
  · rw [show (15 - 113 * m) / (20 * m) = (-113 * m + 15) / (20 * m) by grind,
      rat_lin_div_mul (-113) 15 20 m h20 hm]; grind
  · rw [show (151 * m - 20) / (20 * m) = (151 * m + (-20)) / (20 * m) by grind,
      rat_lin_div_mul 151 (-20) 20 m h20 hm]; grind
  · rw [show (5 - 38 * m) / (10 * m) = (-38 * m + 5) / (10 * m) by grind,
      rat_lin_div_mul (-38) 5 10 m h10 hm]; grind
  · rw [show (189 * m - 25) / (40 * m) = (189 * m + (-25)) / (40 * m) by grind,
      rat_lin_div_mul 189 (-25) 40 m h40 hm]; grind
  · rw [show (20 - 111 * m) / (20 * m) = (-111 * m + 20) / (20 * m) by grind,
      rat_lin_div_mul (-111) 20 20 m h20 hm]; grind
  · rw [show (149 * m - 25) / (20 * m) = (149 * m + (-25)) / (20 * m) by grind,
      rat_lin_div_mul 149 (-25) 20 m h20 hm]; grind
  · rw [show (25 - 149 * m) / (40 * m) = (-149 * m + 25) / (40 * m) by grind,
      rat_lin_div_mul (-149) 25 40 m h40 hm]; grind
  · rw [show (93 * m - 15) / (20 * m) = (93 * m + (-15)) / (20 * m) by grind,
      rat_lin_div_mul 93 (-15) 20 m h20 hm]; grind

private theorem EV2_Mm_eq (m : Rat) (hm : m ≠ 0) :
    let im := m⁻¹
    EV2_Mm m =
      ⟨ 6481 / 1280 - (599 / 640) * im + (9 / 256) * (im * im),
        -(6349 / 960) + (773 / 640) * im - (3 / 64) * (im * im),
        1213 / 384 - (97 / 160) * im + (3 / 128) * (im * im),
        -(6329 / 1536) + (967 / 1280) * im - (15 / 512) * (im * im) ⟩ := by
  intro im
  have h0 :
      (let G := G_Mm_inv m; let l0 := k4_get 0 L0_Mm; let lm1 := k4_get 0 Lm1_Mm
       let lm2 := k4_get 0 Lm2_Mm; let gii := mat3_get 0 0 G
       K4.ofRat (-(1 / 24)) - K4.ofRat (1 / 12) * l0 +
         K4.ofRat (1 / 4) * lm1 * gii - K4.ofRat (1 / 8) * lm2 * (gii * gii)) =
      ⟨-(1 : Rat) / 24, 0, -(1 : Rat) / 12, 0⟩ := by
    dsimp only [k4_get, mat3_get, G_Mm_inv, L0_Mm, Lm1_Mm, Lm2_Mm, K4.ofRat]
    simp only [K4.add_def, K4.sub_def, K4.mul_def, K4.add, K4.sub, K4.mul]
    ext <;> dsimp only <;> grind
  have h1 :
      (let G := G_Mm_inv m; let l0 := k4_get 1 L0_Mm; let lm1 := k4_get 1 Lm1_Mm
       let lm2 := k4_get 1 Lm2_Mm; let gii := mat3_get 1 1 G
       K4.ofRat (-(1 / 24)) - K4.ofRat (1 / 12) * l0 +
         K4.ofRat (1 / 4) * lm1 * gii - K4.ofRat (1 / 8) * lm2 * (gii * gii)) =
      ⟨ 46009 / 7680 - (1641 / 1280) * im + (35 / 512) * (im * im),
        -(59191 / 7680) + (2099 / 1280) * im - (45 / 512) * (im * im),
        4819 / 1280 - (129 / 160) * im + (11 / 256) * (im * im),
        -(9109 / 1920) + (649 / 640) * im - (7 / 128) * (im * im) ⟩ := by
    dsimp only [k4_get, mat3_get, G_Mm_inv, L0_Mm, Lm1_Mm, Lm2_Mm, K4.ofRat]
    simp only [K4.add_def, K4.sub_def, K4.mul_def, K4.add, K4.sub, K4.mul]
    ext <;> dsimp only <;> grind
  have h2 :
      (let G := G_Mm_inv m; let l0 := k4_get 2 L0_Mm; let lm1 := k4_get 2 Lm1_Mm
       let lm2 := k4_get 2 Lm2_Mm; let gii := mat3_get 2 2 G
       K4.ofRat (-(1 / 24)) - K4.ofRat (1 / 12) * l0 +
         K4.ofRat (1 / 4) * lm1 * gii - K4.ofRat (1 / 8) * lm2 * (gii * gii)) =
      ⟨ -(6803 / 7680) + (443 / 1280) * im - (17 / 512) * (im * im),
        8399 / 7680 - (553 / 1280) * im + (21 / 512) * (im * im),
        -(669 / 1280) + (1 / 5) * im - (5 / 256) * (im * im),
        1597 / 2560 - (331 / 1280) * im + (13 / 512) * (im * im) ⟩ := by
    dsimp only [k4_get, mat3_get, G_Mm_inv, L0_Mm, Lm1_Mm, Lm2_Mm, K4.ofRat]
    simp only [K4.add_def, K4.sub_def, K4.mul_def, K4.add, K4.sub, K4.mul]
    ext <;> dsimp only <;> grind
  change _ + _ + _ = _
  dsimp only [EV2_Mm]
  rw [G_Mm_eq_inv m hm, h0, h1, h2, K4.add_def, K4.add_def]
  ext <;> dsimp only [K4.add] <;> grind

private theorem t_aa_Mm_eq (m : Rat) (hm : m ≠ 0) :
    let im := m⁻¹
    t_aa_Mm m =
      ⟨ -(43663 / 1920) + (1109 / 320) * im - (9 / 128) * (im * im),
        14029 / 480 - (1413 / 320) * im + (3 / 32) * (im * im),
        -(13421 / 960) + (177 / 80) * im - (3 / 64) * (im * im),
        69661 / 3840 - (1767 / 640) * im + (15 / 256) * (im * im) ⟩ := by
  intro im
  let pair := fun i j : Fin 3 =>
    let G := G_Mm_inv m
    let al := fun k : Fin 3 => K4.ofRat (1 / 6) * k4_get k Lm1_Mm
    let gii := mat3_get i i G
    let gjj := mat3_get j j G
    let gij := mat3_get i j G
    al i * al j * (K4.ofRat 9 * gii * gjj * gij + K4.ofRat 6 * (gij * gij * gij))
  have hsym10 : pair 1 0 = pair 0 1 := by
    dsimp only [pair, k4_get, mat3_get, G_Mm_inv, Lm1_Mm, K4.ofRat]
    simp only [K4.add_def, K4.mul_def, K4.add, K4.mul]
    ext <;> dsimp only <;> grind
  have hsym20 : pair 2 0 = pair 0 2 := by
    dsimp only [pair, k4_get, mat3_get, G_Mm_inv, Lm1_Mm, K4.ofRat]
    simp only [K4.add_def, K4.mul_def, K4.add, K4.mul]
    ext <;> dsimp only <;> grind
  have hsym21 : pair 2 1 = pair 1 2 := by
    dsimp only [pair, k4_get, mat3_get, G_Mm_inv, Lm1_Mm, K4.ofRat]
    simp only [K4.add_def, K4.mul_def, K4.add, K4.mul]
    ext <;> dsimp only <;> grind
  have h00 : pair 0 0 = ⟨2 / 15, 0, 4 / 15, 0⟩ := by
    dsimp only [pair, k4_get, mat3_get, G_Mm_inv, Lm1_Mm, K4.ofRat]
    simp only [K4.add_def, K4.mul_def, K4.add, K4.mul]
    ext <;> dsimp only <;> grind
  have h01 : pair 0 1 + pair 1 0 =
      ⟨-(89 / 120) + (3 / 40) * im, 37 / 40 - (1 / 10) * im,
        -(7 / 15) + (1 / 20) * im, 133 / 240 - (1 / 16) * im⟩ := by
    rw [hsym10]
    dsimp only [pair, k4_get, mat3_get, G_Mm_inv, Lm1_Mm, K4.ofRat]
    simp only [K4.add_def, K4.mul_def, K4.add, K4.mul]
    ext <;> dsimp only <;> grind
  have h02 : pair 0 2 + pair 2 0 =
      ⟨53 / 120 - (3 / 40) * im, -(21 / 40) + (1 / 10) * im,
        4 / 15 - (1 / 20) * im, -(17 / 48) + (1 / 16) * im⟩ := by
    rw [hsym20]
    dsimp only [pair, k4_get, mat3_get, G_Mm_inv, Lm1_Mm, K4.ofRat]
    simp only [K4.add_def, K4.mul_def, K4.add, K4.mul]
    ext <;> dsimp only <;> grind
  have h11 : pair 1 1 =
      ⟨ -(2460561 / 30720) + (50603 / 2048) * im - (5201 / 2048) * (im * im) + (535 / 6144) * (im * im * im),
        391517 / 3840 - (8043 / 256) * im + (827 / 256) * (im * im) - (85 / 768) * (im * im * im),
        -(380323 / 7680) + (15649 / 1024) * im - (803 / 512) * (im * im) + (55 / 1024) * (im * im * im),
        483803 / 7680 - (9945 / 512) * im + (1023 / 512) * (im * im) - (35 / 512) * (im * im * im) ⟩ := by
    dsimp only [pair, k4_get, mat3_get, G_Mm_inv, Lm1_Mm, K4.ofRat]
    simp only [K4.add_def, K4.mul_def, K4.add, K4.mul]
    ext <;> dsimp only <;> grind
  have h12 : pair 1 2 + pair 2 1 =
      ⟨ 1150217 / 15360 - (154311 / 5120) * im + (4089 / 1024) * (im * im) - (535 / 3072) * (im * im * im),
        -(91357 / 960) + (24529 / 640) * im - (325 / 64) * (im * im) + (85 / 384) * (im * im * im),
        177263 / 3840 - (47621 / 2560) * im + (631 / 256) * (im * im) - (55 / 512) * (im * im * im),
        -(45131 / 768) + (30301 / 1280) * im - (803 / 256) * (im * im) + (35 / 256) * (im * im * im) ⟩ := by
    rw [hsym21]
    dsimp only [pair, k4_get, mat3_get, G_Mm_inv, Lm1_Mm, K4.ofRat]
    simp only [K4.add_def, K4.mul_def, K4.add, K4.mul]
    ext <;> dsimp only <;> grind
  have h22 : pair 2 2 =
      ⟨ -(177787 / 10240) + (18219 / 2048) * im - (3121 / 2048) * (im * im) + (535 / 6144) * (im * im * im),
        84607 / 3840 - (2899 / 256) * im + (497 / 256) * (im * im) - (85 / 768) * (im * im * im),
        -(27361 / 2560) + (5665 / 1024) * im - (483 / 512) * (im * im) + (55 / 1024) * (im * im * im),
        105293 / 7680 - (3589 / 512) * im + (613 / 512) * (im * im) - (35 / 512) * (im * im * im) ⟩ := by
    dsimp only [pair, k4_get, mat3_get, G_Mm_inv, Lm1_Mm, K4.ofRat]
    simp only [K4.add_def, K4.mul_def, K4.add, K4.mul]
    ext <;> dsimp only <;> grind
  have hreorg : t_aa_Mm m = pair 0 0 + (pair 0 1 + pair 1 0) + (pair 0 2 + pair 2 0) +
      pair 1 1 + (pair 1 2 + pair 2 1) + pair 2 2 := by
    dsimp only [t_aa_Mm, pair]
    rw [G_Mm_eq_inv m hm]
    grind
  rw [hreorg, h00, h01, h02, h11, h12, h22]
  simp only [K4.add_def, K4.add]
  ext <;> dsimp only <;> grind

private theorem t_ua_Mm_Gva (m : Rat) (hm : m ≠ 0) :
    let im := m⁻¹
    let G := G_Mm m
    let va := fun j : Fin 3 => K4.ofRat (1 / 6) * k4_get j Lm1_Mm * mat3_get j j G
    let Gva := fun i : Fin 3 =>
      mat3_get i 0 G * va 0 + mat3_get i 1 G * va 1 + mat3_get i 2 G * va 2
    Gva 0 = ⟨1 / 60, 2 / 15, -(1 / 15), 1 / 10⟩ ∧
    Gva 1 = ⟨243 / 80 - (17 / 48) * im, -(463 / 120) + (11 / 24) * im,
              31 / 16 - (11 / 48) * im, -(289 / 120) + (7 / 24) * im⟩ ∧
    Gva 2 = ⟨73 / 24 - (5 / 12) * im, -(153 / 40) + (13 / 24) * im,
              461 / 240 - (13 / 48) * im, -(143 / 60) + (1 / 3) * im⟩ := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    dsimp only [k4_get, mat3_get]
    rw [G_Mm_eq_inv m hm]
    dsimp only [G_Mm_inv, Lm1_Mm, K4.ofRat]
    simp only [K4.add_def, K4.mul_def, K4.add, K4.mul]
    ext <;> dsimp only <;> grind

/-- Exact derivation of `c₁(M_m, b)` in the `ℚ`-basis `{1, r, r², r³}` directly from the 3×3 Hessian Wick formula. -/
theorem c1_Mm_wick_eq (m B S beta : Rat) (hm : m ≠ 0) :
    c1_Mm_wick m B S beta = ⟨a0_Mm m B S beta, a1_Mm m B S beta, a2_Mm m B S beta, a3_Mm m B S beta⟩ := by
  let im := m⁻¹
  have him : m * im = 1 := Rat.mul_inv_cancel m hm
  dsimp only [c1_Mm_wick]
  rw [EV2_Mm_eq m hm, t_aa_Mm_eq m hm]
  obtain ⟨hg0, hg1, hg2⟩ := t_ua_Mm_Gva m hm
  have htua : t_ua_Mm m B S beta =
      K4.ofRat (-6) *
        ((K4.ofRat (B + beta / 4) + K4.ofRat (1 / 2) * k4_get 0 L0_Mm) * ⟨1 / 60, 2 / 15, -(1 / 15), 1 / 10⟩ +
         (K4.ofRat ((S - 1) / 2 + beta) + K4.ofRat (1 / 2) * k4_get 1 L0_Mm) *
           ⟨243 / 80 - (17 / 48) * im, -(463 / 120) + (11 / 24) * im,
             31 / 16 - (11 / 48) * im, -(289 / 120) + (7 / 24) * im⟩ +
         (K4.ofRat ((S - 1) / 2 - beta) + K4.ofRat (1 / 2) * k4_get 2 L0_Mm) *
           ⟨73 / 24 - (5 / 12) * im, -(153 / 40) + (13 / 24) * im,
             461 / 240 - (13 / 48) * im, -(143 / 60) + (1 / 3) * im⟩) := by
    dsimp only [t_ua_Mm, b_Mm, k4_get] at *
    rw [hg0, hg1, hg2]
  have htuu : t_uu_Mm m B S beta =
      let G := G_Mm_inv m
      let bv := b_Mm B S beta
      let u := fun i : Fin 3 => k4_get i bv + K4.ofRat (1 / 2) * k4_get i L0_Mm
      let row := fun i : Fin 3 =>
        u i * (u 0 * mat3_get i 0 G + u 1 * mat3_get i 1 G + u 2 * mat3_get i 2 G)
      row 0 + row 1 + row 2 := by
    dsimp only [t_uu_Mm]; rw [G_Mm_eq_inv m hm]
  rw [htua, htuu]
  have ha0 : a0_Mm m B S beta =
      -(2709 * (S * S) - 336 * S * B - 2658 * S - 192 * (B * B) + 336 * B + 13) / 960 +
      (-(-375 * (S * S) + 180 * S * beta + 390 * S - 60 * (beta * beta) - 180 * beta - 15) / 960) * im := by
    dsimp only [a0_Mm, im]
    have h960 : (960 : Rat) ≠ 0 := by grind
    rw [show -((2709 * m - 375) * S * S - 336 * m * S * B + 180 * S * beta -
          (2658 * m - 390) * S - 192 * m * B * B + 336 * m * B -
          60 * beta * beta - 180 * beta + 13 * m - 15) / (960 * m) =
        (-(2709 * (S * S) - 336 * S * B - 2658 * S - 192 * (B * B) + 336 * B + 13) * m +
          (-(-375 * (S * S) + 180 * S * beta + 390 * S - 60 * (beta * beta) - 180 * beta - 15))) / (960 * m) by grind]
    exact rat_lin_div_mul _ _ 960 m h960 hm
  have ha1 : a1_Mm m B S beta =
      ((S - 1) * (151 * S - 16 * B + 2)) / 40 + ((S - 1) * (-20 * S + 10 * beta)) / 40 * im := by
    dsimp only [a1_Mm, im]
    have h40 : (40 : Rat) ≠ 0 := by grind
    rw [show (S - 1) * ((151 * m - 20) * S - 16 * m * B + 10 * beta + 2 * m) / (40 * m) =
        (((S - 1) * (151 * S - 16 * B + 2)) * m + (S - 1) * (-20 * S + 10 * beta)) / (40 * m) by grind]
    exact rat_lin_div_mul _ _ 40 m h40 hm
  have ha2 : a2_Mm m B S beta =
      -(303 * (S * S) - 32 * S * B - 298 * S - 64 * (B * B) + 64 * B - 5) / 160 +
      (-(-40 * (S * S) + 20 * S * beta + 40 * S - 20 * beta) / 160) * im := by
    dsimp only [a2_Mm, im]
    have h160 : (160 : Rat) ≠ 0 := by grind
    rw [show -((303 * m - 40) * S * S - 32 * m * S * B + 20 * S * beta -
          (298 * m - 40) * S - 64 * m * B * B + 64 * m * B - 20 * beta - 5 * m) / (160 * m) =
        (-(303 * (S * S) - 32 * S * B - 298 * S - 64 * (B * B) + 64 * B - 5) * m +
          (-(-40 * (S * S) + 20 * S * beta + 40 * S - 20 * beta))) / (160 * m) by grind]
    exact rat_lin_div_mul _ _ 160 m h160 hm
  have ha3 : a3_Mm m B S beta =
      ((S - 1) * (189 * S - 24 * B + 4)) / 80 + ((S - 1) * (-25 * S + 10 * beta)) / 80 * im := by
    dsimp only [a3_Mm, im]
    have h80 : (80 : Rat) ≠ 0 := by grind
    rw [show (S - 1) * ((189 * m - 25) * S - 24 * m * B + 10 * beta + 4 * m) / (80 * m) =
        (((S - 1) * (189 * S - 24 * B + 4)) * m + (S - 1) * (-25 * S + 10 * beta)) / (80 * m) by grind]
    exact rat_lin_div_mul _ _ 80 m h80 hm
  rw [ha0, ha1, ha2, ha3]
  dsimp only [b_Mm, k4_get, mat3_get, G_Mm_inv, L0_Mm, K4.ofRat]
  simp only [K4.add_def, K4.mul_def, K4.add, K4.mul]
  ext <;> dsimp only <;> grind

/-- Rationality criterion `c₁(M_m, b) ∈ ℚ` iff `a₁ = a₂ = a₃ = 0`. -/
theorem c1_Mm_rat_iff (m B S beta : Rat) (hm : m ≠ 0) :
    (∃ q : Rat, c1_Mm_wick m B S beta = K4.ofRat q) ↔
      a1_Mm m B S beta = 0 ∧ a2_Mm m B S beta = 0 ∧ a3_Mm m B S beta = 0 := by
  rw [c1_Mm_wick_eq m B S beta hm]
  constructor
  · rintro ⟨q, hq⟩
    have h1 := congrArg K4.c1 hq
    have h2 := congrArg K4.c2 hq
    have h3 := congrArg K4.c3 hq
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨a0_Mm m B S beta, ?_⟩
    rw [h1, h2, h3]
    rfl

/-! ### Determinant 7 (`m = 1`): Explicit Formulas & 3-Adic Impossibility of $1088 S^2 = 3$ -/

theorem det7_coefficients (B S beta : Rat) :
    a1_Mm 1 B S beta = (S - 1) * (-16 * B + 131 * S + 10 * beta + 2) / 40 ∧
    a2_Mm 1 B S beta = (64 * B * B + 32 * B * S - 64 * B - 263 * S * S - 20 * S * beta + 258 * S + 20 * beta + 5) / 160 ∧
    a3_Mm 1 B S beta = (S - 1) * (-12 * B + 82 * S + 5 * beta + 2) / 40 := by
  dsimp only [a1_Mm, a2_Mm, a3_Mm]
  refine ⟨by grind, by grind, by grind⟩

private theorem int_sq_mod3_zero {p : Int} (h : (p * p) % 3 = 0) : p % 3 = 0 := by
  have hlt : 0 ≤ p % 3 ∧ p % 3 < 3 := ⟨Int.emod_nonneg p (by omega), Int.emod_lt_of_pos p (by omega)⟩
  have hmul : ((p % 3) * (p % 3)) % 3 = 0 := by rw [← Int.mul_emod, h]
  rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h0 | h1 | h2
  · exact h0
  · rw [h1] at hmul; omega
  · rw [h2] at hmul; omega

private theorem int_1088_sq_eq_3_sq_aux :
    ∀ n : Nat, ∀ p q : Int, q.natAbs = n → 1088 * (p * p) = 3 * (q * q) → p = 0 ∧ q = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p q hnat hpq
    by_cases hq0 : q = 0
    · subst hq0
      have hp0 : p * p = 0 := by omega
      exact ⟨(Int.mul_eq_zero.mp hp0).elim id id, rfl⟩
    · have hp2_mod : (p * p) % 3 = 0 := by
        have h1 : (1088 * (p * p)) % 3 = 0 := by rw [hpq]; omega
        have h2 : ((1088 % 3) * ((p * p) % 3)) % 3 = 0 := by rw [← Int.mul_emod, h1]
        have hlt : 0 ≤ (p * p) % 3 ∧ (p * p) % 3 < 3 :=
          ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        omega
      have hp_mod : p % 3 = 0 := int_sq_mod3_zero hp2_mod
      have hp3 : p = 3 * (p / 3) := by omega
      let p1 := p / 3
      have hq_sq : q * q = 3 * (1088 * (p1 * p1)) := by
        have h1 : 3 * (3 * (1088 * (p1 * p1))) = 3 * (q * q) := by
          calc 3 * (3 * (1088 * (p1 * p1))) = 1088 * ((3 * p1) * (3 * p1)) := by grind
            _ = 1088 * (p * p) := by rw [← hp3]
            _ = 3 * (q * q) := hpq
        omega
      have hq_mod : q % 3 = 0 := int_sq_mod3_zero (by rw [hq_sq]; omega)
      have hq3 : q = 3 * (q / 3) := by omega
      let q1 := q / 3
      have hp1q1 : 1088 * (p1 * p1) = 3 * (q1 * q1) := by
        have h1 : 3 * (1088 * (p1 * p1)) = 3 * (3 * (q1 * q1)) := by
          calc 3 * (1088 * (p1 * p1)) = q * q := hq_sq.symm
            _ = (3 * q1) * (3 * q1) := by rw [← hq3]
            _ = 3 * (3 * (q1 * q1)) := by grind
        omega
      have hlt : q1.natAbs < n := by rw [← hnat]; omega
      obtain ⟨hp1_0, hq1_0⟩ := ih q1.natAbs hlt p1 q1 rfl hp1q1
      exact ⟨by dsimp only [p1] at hp1_0; omega, by dsimp only [q1] at hq1_0; omega⟩

/-- 3-adic impossibility: `1088 * S² ≠ 3` for every `S : ℚ`. -/
theorem rat_1088_sq_ne_3 (S : Rat) : 1088 * (S * S) ≠ 3 := by
  intro hS
  have hS_eq : (S.num : Rat) = S * (S.den : Rat) := by
    have hdx : (S.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp S.den_nz
    have hx : (S.num : Rat) / (S.den : Rat) = S := by
      rw [← Rat.intCast_natCast S.den, ← Rat.divInt_eq_div, Rat.num_divInt_den]
    exact (Rat.div_mul_cancel hdx).symm.trans (congrArg (· * (S.den : Rat)) hx)
  have hZ_rat : ((1088 * (S.num * S.num) : Int) : Rat) = ((3 * ((S.den : Int) * (S.den : Int)) : Int) : Rat) := by
    push_cast
    calc (1088 : Rat) * ((S.num : Rat) * (S.num : Rat))
        = 1088 * ((S * (S.den : Rat)) * (S * (S.den : Rat))) := by rw [hS_eq]
      _ = (1088 * (S * S)) * ((S.den : Rat) * (S.den : Rat)) := by grind
      _ = 3 * ((S.den : Rat) * (S.den : Rat)) := by rw [hS]
  have hZ : 1088 * (S.num * S.num) = 3 * ((S.den : Int) * (S.den : Int)) := Rat.intCast_inj.mp hZ_rat
  obtain ⟨_, hden0⟩ := int_1088_sq_eq_3_sq_aux S.den S.num (S.den : Int) rfl hZ
  have hnz : (S.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr S.den_nz
  exact hnz hden0

/-- **Theorem (`det7_all_rational_shifts`):** At `m = 1` (`det(M₁) = 7`), across ALL `B, S, β ∈ ℚ`,
`c₁(M₁, b) ∈ ℚ` iff `S = 1 ∧ (B = 0 ∨ B = 1/2)`. -/
theorem det7_all_rational_shifts (B S beta : Rat) :
    (a1_Mm 1 B S beta = 0 ∧ a2_Mm 1 B S beta = 0 ∧ a3_Mm 1 B S beta = 0) ↔
      S = 1 ∧ (B = 0 ∨ B = 1 / 2) := by
  obtain ⟨ha1, ha2, ha3⟩ := det7_coefficients B S beta
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [ha1] at h1
    rw [ha2] at h2
    rw [ha3] at h3
    by_cases hS : S = 1
    · refine ⟨hS, ?_⟩
      subst hS
      have hb : B * (2 * B - 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp hb with hB0 | hBhalf
      · exact Or.inl hB0
      · exact Or.inr (by grind)
    · exfalso
      have hlin1 : -16 * B + 131 * S + 10 * beta + 2 = 0 := by grind
      have hlin3 : -12 * B + 82 * S + 5 * beta + 2 = 0 := by grind
      have hB : B = 33 * S / 8 + 1 / 4 := by grind
      have hbeta : beta = 1 / 5 - 13 * S / 2 := by grind
      rw [hB, hbeta] at h2
      have h1088 : 1088 * (S * S) = 3 := by grind
      exact rat_1088_sq_ne_3 S h1088
  · rintro ⟨rfl, rfl | rfl⟩ <;> refine ⟨by grind, by grind, by grind⟩

/-- Exact surviving rational `c₁` values at `m = 1`: `-1/15 + β²/16` (`B = 0`) and `-1/60 + β²/16` (`B = 1/2`). -/
theorem det7_surviving_c1 (beta : Rat) :
    a0_Mm 1 0 1 beta = -(1 / 15) + beta * beta / 16 ∧
    a0_Mm 1 (1 / 2) 1 beta = -(1 / 60) + beta * beta / 16 := by
  dsimp only [a0_Mm]
  exact ⟨by grind, by grind⟩

/-! ## Section 2: All-Odd-`m` Generalized Pell Elimination (`X² - 481 Z² = 25`) -/

private def binSqrt (fuel n lo hi : Nat) : Nat :=
  match fuel with
  | 0 => lo
  | k + 1 =>
    if lo < hi then
      let mid := (lo + hi + 1) / 2
      if mid * mid ≤ n then binSqrt k n mid hi else binSqrt k n lo (mid - 1)
    else lo

private def natSqrt (n : Nat) : Nat :=
  binSqrt 10 n 0 1023

private theorem binSqrt_spec (fuel n lo hi : Nat)
    (hle : lo * lo ≤ n) (hhi : n < (hi + 1) * (hi + 1)) (hlohi : lo ≤ hi)
    (hspan : hi - lo < 2 ^ fuel) :
    binSqrt fuel n lo hi * binSqrt fuel n lo hi ≤ n ∧
    n < (binSqrt fuel n lo hi + 1) * (binSqrt fuel n lo hi + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    have heq : lo = hi := by simp [Nat.pow_zero] at hspan; omega
    subst heq
    exact ⟨hle, hhi⟩
  | succ k ih =>
    dsimp only [binSqrt]
    split
    · next hlt =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      split
      · next hm =>
        apply ih ((lo + hi + 1) / 2) hi hm hhi (by omega) (by omega)
      · next hm =>
        have hlt_sq : n < ((lo + hi + 1) / 2) * ((lo + hi + 1) / 2) := Nat.lt_of_not_ge hm
        have h1 : (lo + hi + 1) / 2 - 1 + 1 = (lo + hi + 1) / 2 := by omega
        apply ih lo ((lo + hi + 1) / 2 - 1) hle (by rw [h1]; exact hlt_sq) (by omega) (by omega)
    · next hge =>
      have heq : lo = hi := by omega
      subst heq
      exact ⟨hle, hhi⟩

private theorem natSqrt_spec {n : Nat} (hn : n < 1024 * 1024) :
    natSqrt n * natSqrt n ≤ n ∧ n < (natSqrt n + 1) * (natSqrt n + 1) :=
  binSqrt_spec 10 n 0 1023 (by omega) hn (by omega) (by decide)

private theorem eq_natSqrt_of_sq {n s : Nat} (hn : n < 1024 * 1024) (h : s * s = n) : s = natSqrt n := by
  obtain ⟨hlo, hhi⟩ := natSqrt_spec hn
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_trichotomy s (natSqrt n) with hlt | heq | hgt
  · have hs1 : s + 1 ≤ natSqrt n := hlt
    have hsq1 : (s + 1) * (s + 1) ≤ natSqrt n * natSqrt n := Nat.mul_le_mul hs1 hs1
    have hs_lt : s * s < (s + 1) * (s + 1) := by
      have hadd : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
        calc (s + 1) * (s + 1) = s * s + s + s + 1 := by grind
          _ = s * s + 2 * s + 1 := by omega
      omega
    omega
  · exact hne heq
  · have hs1 : natSqrt n + 1 ≤ s := hgt
    have hsq1 : (natSqrt n + 1) * (natSqrt n + 1) ≤ s * s := Nat.mul_le_mul hs1 hs1
    omega

private theorem natSqrt_sq_eq {n s : Nat} (hn : n < 1024 * 1024) (h : s * s = n) :
    natSqrt n * natSqrt n = n := by
  rw [← eq_natSqrt_of_sq hn h]
  exact h

private def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allLt k p

private theorem allLt_spec (n : Nat) (p : Nat → Bool) :
    allLt n p = true ↔ ∀ k : Nat, k < n → p k = true := by
  induction n with
  | zero => simp [allLt]
  | succ k ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ j hj
      by_cases heq : j = k
      · subst heq; exact hk
      · exact hlt j (by omega)
    · intro h
      exact ⟨h k (by omega), fun j hj => h j (by omega)⟩

private def allPow2 (k lo : Nat) (p : Nat → Bool) : Bool :=
  match k with
  | 0 => p lo
  | k + 1 => allPow2 k lo p && allPow2 k (lo + 2 ^ k) p

private theorem allPow2_spec (k lo : Nat) (p : Nat → Bool) :
    allPow2 k lo p = true ↔ ∀ m : Nat, lo ≤ m → m < lo + 2 ^ k → p m = true := by
  induction k generalizing lo with
  | zero =>
    simp only [allPow2, Nat.pow_zero]
    constructor
    · intro h m hm1 hm2
      have : m = lo := by omega
      subst this; exact h
    · intro h; exact h lo (Nat.le_refl lo) (by omega)
  | succ k ih =>
    simp only [allPow2, Bool.and_eq_true, ih]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    constructor
    · rintro ⟨h1, h2⟩ m hm1 hm2
      by_cases hlt : m < lo + 2 ^ k
      · exact h1 m hm1 hlt
      · exact h2 m (by omega) (by rw [hpow] at hm2; omega)
    · intro h
      exact ⟨fun m hm1 hm2 => h m hm1 (by rw [hpow]; omega),
             fun m hm1 hm2 => h m (by omega) (by rw [hpow]; omega)⟩

private theorem allPow2_lt {k : Nat} {p : Nat → Bool} (h : allPow2 k 0 p = true)
    {m : Nat} (hm : m < 2 ^ k) : p m = true :=
  (allPow2_spec k 0 p).mp h m (Nat.zero_le m) (by omega)

private theorem pos_of_mul_eq_pos {a b c : Nat} (ha : 0 < a) (h : a = b * c) : 0 < c := by
  apply Classical.byContradiction
  intro h0
  have hc0 : c = 0 := by omega
  rw [hc0, Nat.mul_zero] at h
  rw [h] at ha
  exact Nat.lt_irrefl 0 ha

private theorem pos_of_sq_eq_pos {a s : Nat} (ha : 0 < a) (h : a = s * s) : 0 < s :=
  pos_of_mul_eq_pos ha h

private theorem sq_split_self_inj {u v w s t : Nat} (hw : 0 < w)
    (hs : u = s * s) (ht : v = t * t) (huv : u * v = w * w) : w = s * t := by
  have huv' : w * w = u * v := huv.symm
  have hvu' : w * w = v * u := by rw [huv', Nat.mul_comm]
  have hs0 : 0 < s := pos_of_sq_eq_pos (pos_of_mul_eq_pos (Nat.mul_pos hw hw) hvu') hs
  have ht0 : 0 < t := pos_of_sq_eq_pos (pos_of_mul_eq_pos (Nat.mul_pos hw hw) huv') ht
  have h1 : w * w = (s * t) * (s * t) := by
    calc w * w = u * v := huv.symm
      _ = (s * s) * (t * t) := by rw [hs, ht]
      _ = (s * t) * (s * t) := by grind
  exact (Nat.mul_self_inj).mp h1

private theorem ite_true_eq_true {c b : Bool} (h : (if c = true then true else b) = true)
    (hc : c = false) : b = true := by
  rw [hc] at h
  exact h

private theorem dvd_10_cases (k : Nat) (hk : 0 < k) (hle : k ≤ 10) (hmod : 10 % k = 0) :
    k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 10 := by
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert hmod; decide) | simp

private theorem coprime_div_gcd {a b : Nat} (hpos : 0 < Nat.gcd a b) :
    Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  let d := Nat.gcd a b
  rw [Nat.Coprime]
  have hd_le : 1 ≤ Nat.gcd (a / d) (b / d) := by
    by_cases hz : Nat.gcd (a / d) (b / d) = 0
    · have h1 : a / d = 0 := (Nat.gcd_eq_zero_iff.mp hz).1
      have ha_dvd : d ∣ a := Nat.gcd_dvd_left a b
      have ha0 : a = 0 := by
        obtain ⟨q, hq⟩ := ha_dvd
        have : a / d = q := by rw [hq, Nat.mul_div_right _ hpos]
        rw [this] at h1; rw [hq, h1]; simp
      have h2 : b / d = 0 := (Nat.gcd_eq_zero_iff.mp hz).2
      have hb_dvd : d ∣ b := Nat.gcd_dvd_right a b
      have hb0 : b = 0 := by
        obtain ⟨q, hq⟩ := hb_dvd
        have : b / d = q := by rw [hq, Nat.mul_div_right _ hpos]
        rw [this] at h2; rw [hq, h2]; simp
      rw [ha0, hb0] at hpos
      simp at hpos
    · omega
  let k := Nat.gcd (a / d) (b / d)
  have hk1 : d * k ∣ a := by
    have : k ∣ a / d := Nat.gcd_dvd_left _ _
    obtain ⟨m, hm⟩ := this
    have ha : d * (a / d) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    exact ⟨m, by rw [← ha, hm, Nat.mul_assoc]⟩
  have hk2 : d * k ∣ b := by
    have : k ∣ b / d := Nat.gcd_dvd_right _ _
    obtain ⟨m, hm⟩ := this
    have hb : d * (b / d) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    exact ⟨m, by rw [← hb, hm, Nat.mul_assoc]⟩
  have hdk : d * k ∣ d := Nat.dvd_gcd hk1 hk2
  obtain ⟨m, hm⟩ := hdk
  have hkm : k * m = 1 := by
    have : d * (k * m) = d * 1 := by rw [← Nat.mul_assoc, ← hm, Nat.mul_one]
    exact Nat.mul_left_cancel hpos this
  exact Nat.eq_one_of_mul_eq_one_right hkm

private theorem dvd_of_sq_dvd_sq {g w : Nat} (hg : 0 < g) (h : g * g ∣ w * w) : g ∣ w := by
  let d := Nat.gcd g w
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left w hg
  let g1 := g / d
  let w1 := w / d
  have hg_eq : g = d * g1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left g w)).symm
  have hw_eq : w = d * w1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right g w)).symm
  have hcop : Nat.Coprime g1 w1 := coprime_div_gcd hd_pos
  have hcop2 : Nat.Coprime (g1 * g1) (w1 * w1) :=
    (hcop.mul_right hcop).mul_left (hcop.mul_right hcop)
  have hdvd : g1 * g1 ∣ w1 * w1 := by
    obtain ⟨q, hq⟩ := h
    rw [hg_eq, hw_eq] at hq
    have hq' : (d * d) * (w1 * w1) = (d * d) * (g1 * g1 * q) := by
      calc (d * d) * (w1 * w1) = (d * w1) * (d * w1) := by grind
        _ = (d * g1) * (d * g1) * q := hq
        _ = (d * d) * (g1 * g1 * q) := by grind
    have hdd : 0 < d * d := Nat.mul_pos hd_pos hd_pos
    exact ⟨q, Nat.mul_left_cancel hdd hq'⟩
  have hg1_dvd1 : g1 * g1 ∣ 1 := by
    have := hcop2.dvd_of_dvd_mul_left (by rw [Nat.mul_one]; exact hdvd)
    exact this
  have hg1_sq : g1 * g1 = 1 := Nat.dvd_one.mp hg1_dvd1
  have hg1 : g1 = 1 := Nat.eq_one_of_mul_eq_one_left hg1_sq
  have : g = d := by rw [hg_eq, hg1, Nat.mul_one]
  rw [this]
  exact Nat.gcd_dvd_right g w

private theorem coprime_mul_eq_sq {u v w : Nat} (hu : 0 < u) (_hv : 0 < v)
    (hcop : Nat.Coprime u v) (h : u * v = w * w) :
    ∃ s t : Nat, u = s * s ∧ v = t * t := by
  let d := Nat.gcd u w
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left w hu
  let u1 := u / d
  let w1 := w / d
  have hu_eq : u = d * u1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u w)).symm
  have hw_eq : w = d * w1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u w)).symm
  have hu1_pos : 0 < u1 := pos_of_mul_eq_pos hu hu_eq
  have hcop1 : Nat.Coprime u1 w1 := coprime_div_gcd hd_pos
  have hcop2 : Nat.Coprime u1 (w1 * w1) := hcop1.mul_right hcop1
  have hu1v : u1 * v = d * (w1 * w1) := by
    have h1 : d * (u1 * v) = d * (d * (w1 * w1)) := by
      calc d * (u1 * v) = (d * u1) * v := by grind
        _ = u * v := by rw [← hu_eq]
        _ = w * w := h
        _ = (d * w1) * (d * w1) := by rw [hw_eq]
        _ = d * (d * (w1 * w1)) := by grind
    exact Nat.mul_left_cancel hd_pos h1
  have hu1_dvd_dw : u1 ∣ d * (w1 * w1) := ⟨v, hu1v.symm⟩
  have hu1_dvd_d : u1 ∣ d := hcop2.dvd_of_dvd_mul_right hu1_dvd_dw
  obtain ⟨m, hm⟩ := hu1_dvd_d
  have hv_eq : v = m * (w1 * w1) := by
    have h1 : u1 * v = u1 * (m * (w1 * w1)) := by
      calc u1 * v = d * (w1 * w1) := hu1v
        _ = (u1 * m) * (w1 * w1) := by rw [hm]
        _ = u1 * (m * (w1 * w1)) := by grind
    exact Nat.mul_left_cancel hu1_pos h1
  have hm_u : m ∣ u := Nat.dvd_trans ⟨u1, by
    change u.gcd w = u1 * m at hm
    rw [hm, Nat.mul_comm]⟩ (Nat.gcd_dvd_left u w)
  have hm_v : m ∣ v := ⟨w1 * w1, hv_eq⟩
  have hm1 : m = 1 := by
    have hdiv : m ∣ Nat.gcd u v := Nat.dvd_gcd hm_u hm_v
    rw [hcop] at hdiv
    exact Nat.dvd_one.mp hdiv
  have hd_eq : d = u1 := by rw [hm, hm1, Nat.mul_one]
  refine ⟨d, w1, ?_, ?_⟩
  · rw [← hd_eq] at hu_eq; exact hu_eq
  · rw [hm1, Nat.one_mul] at hv_eq; exact hv_eq

private theorem mul_mod_13_check :
    allLt 13 (fun a => allLt 13 (fun b => !(a * b % 13 == 0) || (a == 0 || b == 0))) = true := by
  decide

private theorem mul_mod_37_check :
    allLt 37 (fun a => allLt 37 (fun b => !(a * b % 37 == 0) || (a == 0 || b == 0))) = true := by
  decide

private theorem dvd_mul_13 {a b : Nat} (h : 13 ∣ a * b) : 13 ∣ a ∨ 13 ∣ b := by
  have h1 := (allLt_spec 13 _).mp mul_mod_13_check (a % 13) (Nat.mod_lt a (by omega))
  have h2 := (allLt_spec 13 _).mp h1 (b % 13) (Nat.mod_lt b (by omega))
  have hm : ((a % 13) * (b % 13)) % 13 = 0 := by
    rw [← Nat.mul_mod]; exact Nat.dvd_iff_mod_eq_zero.mp h
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at h2
  rcases h2 with hne | ha0 | hb0
  · exact absurd hm hne
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha0)
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hb0)

private theorem dvd_mul_37 {a b : Nat} (h : 37 ∣ a * b) : 37 ∣ a ∨ 37 ∣ b := by
  have h1 := (allLt_spec 37 _).mp mul_mod_37_check (a % 37) (Nat.mod_lt a (by omega))
  have h2 := (allLt_spec 37 _).mp h1 (b % 37) (Nat.mod_lt b (by omega))
  have hm : ((a % 37) * (b % 37)) % 37 = 0 := by
    rw [← Nat.mul_mod]; exact Nat.dvd_iff_mod_eq_zero.mp h
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at h2
  rcases h2 with hne | ha0 | hb0
  · exact absurd hm hne
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha0)
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hb0)

private theorem mod4_diff_ne_2 :
    allLt 4 (fun t => allLt 4 (fun s => !((t * t + 3 * (s * s)) % 4 == 2))) = true := by
  decide

private theorem mod13_neg_sq_ne_5 :
    allLt 13 (fun s => !((s * s + 5) % 13 == 0)) = true := by
  decide

private theorem mod13_pos_sq_ne_5 :
    allLt 13 (fun t => !((t * t + 8) % 13 == 0)) = true := by
  decide

private theorem mod13_case10_A :
    allLt 13 (fun t => !((11 * (t * t) + 12) % 13 == 0)) = true := by
  decide

private theorem mod13_case10_B :
    allLt 13 (fun s => !((2 * (s * s) + 12) % 13 == 0)) = true := by
  decide

private theorem pell_case1_check :
    allPow2 5 0 (fun t =>
      if t == 0 then true
      else !(natSqrt (481 * t * t - 1) * natSqrt (481 * t * t - 1) == 481 * t * t - 1)) = true := by
  decide

private theorem pell_case2_check :
    allPow2 5 0 (fun s =>
      if s == 0 then true
      else !(natSqrt (481 * s * s + 1) * natSqrt (481 * s * s + 1) == 481 * s * s + 1)) = true := by
  decide

private theorem pell_case3_check :
    allPow2 8 0 (fun t =>
      if t == 0 then true
      else if (37 * t * t - 5) % 13 != 0 then true
      else !(natSqrt ((37 * t * t - 5) / 13) * natSqrt ((37 * t * t - 5) / 13) == (37 * t * t - 5) / 13)) = true := by
  decide

private theorem pell_case4_check :
    allPow2 8 0 (fun s =>
      if s == 0 then true
      else if s == 16 then true
      else if (37 * s * s + 5) % 13 != 0 then true
      else !(natSqrt ((37 * s * s + 5) / 13) * natSqrt ((37 * s * s + 5) / 13) == (37 * s * s + 5) / 13)) = true := by
  decide

private theorem ab_sq_factor {a' b' w' A B u v : Nat}
    (ha'_pos : 0 < a') (hb'_pos : 0 < b') (hw'_pos : 0 < w')
    (hcop : Nat.Coprime a' b') (hab' : a' * b' = 13 * 37 * (w' * w'))
    (hAB481 : A * B = 481) (hu : a' = A * u) (hv : b' = B * v) :
    ∃ s t : Nat, a' = A * (s * s) ∧ b' = B * (t * t) ∧ 0 < s ∧ 0 < t ∧ w' = s * t := by
  have hu_pos : 0 < u := pos_of_mul_eq_pos ha'_pos hu
  have hv_pos : 0 < v := pos_of_mul_eq_pos hb'_pos hv
  have huv : u * v = w' * w' := by
    have h1 : 481 * (u * v) = 481 * (w' * w') := by
      calc 481 * (u * v) = (A * B) * (u * v) := by rw [hAB481]
        _ = (A * u) * (B * v) := by grind
        _ = a' * b' := by rw [← hu, ← hv]
        _ = 13 * 37 * (w' * w') := hab'
        _ = 481 * (w' * w') := by grind
    exact Nat.mul_left_cancel (by omega) h1
  have hcop_uv : Nat.Coprime u v :=
    (hcop.coprime_dvd_left ⟨A, by rw [hu, Nat.mul_comm]⟩).coprime_dvd_right ⟨B, by rw [hv, Nat.mul_comm]⟩
  obtain ⟨s, t, hs, ht⟩ := coprime_mul_eq_sq hu_pos hv_pos hcop_uv huv
  exact ⟨s, t, by rw [hu, hs], by rw [hv, ht],
    pos_of_sq_eq_pos hu_pos hs, pos_of_sq_eq_pos hv_pos ht,
    sq_split_self_inj hw'_pos hs ht huv⟩

private theorem nat_pell_small_pos {x w : Nat} (hx : 0 < x) (hw : 0 < w) (hw_le : w ≤ 219804)
    (hpe : x * x = 25 + 481 * (w * w)) :
    x = 18949 ∧ w = 864 := by
  have hx5 : 5 < x := by
    have : 25 < x * x := by rw [hpe]; have : 1 ≤ w * w := Nat.mul_pos hw hw; omega
    apply Classical.byContradiction
    intro hle
    have h1 : x * x ≤ 5 * 5 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hx_lt : x < 4820679 := by
    have h1 : x * x ≤ 25 + 481 * (219804 * 219804) := by
      rw [hpe]
      have : w * w ≤ 219804 * 219804 := Nat.mul_le_mul hw_le hw_le
      omega
    have h2 : 25 + 481 * (219804 * 219804) < 4820679 * 4820679 := by decide
    apply Classical.byContradiction
    intro hge
    have h3 : 4820679 * 4820679 ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
    omega
  let a := x - 5
  let b := x + 5
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hab : a * b = 481 * (w * w) := by
    have hxa : x = a + 5 := by dsimp only [a]; omega
    have hxb : b = a + 10 := by dsimp only [a, b]; omega
    have hdiff : a * b + 25 = x * x := by rw [hxa, hxb]; grind
    omega
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
  have hg_dvd_10 : g ∣ 10 := by
    have h1 : g ∣ b := Nat.gcd_dvd_right a b
    have h2 : g ∣ a := Nat.gcd_dvd_left a b
    have hsub : b - a = 10 := by omega
    rw [← hsub]
    exact Nat.dvd_sub h1 h2
  let a' := a / g
  let b' := b / g
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hcop : Nat.Coprime a' b' := coprime_div_gcd hg_pos
  have ha'_pos : 0 < a' := pos_of_mul_eq_pos ha_pos ha_eq
  have hb'_pos : 0 < b' := pos_of_mul_eq_pos hb_pos hb_eq
  have hg_le10 : g ≤ 10 := Nat.le_of_dvd (by omega) hg_dvd_10
  have hg_mod10 : 10 % g = 0 := Nat.dvd_iff_mod_eq_zero.mp hg_dvd_10
  have hg_cases : g = 1 ∨ g = 2 ∨ g = 5 ∨ g = 10 :=
    dvd_10_cases g hg_pos hg_le10 hg_mod10
  have hg_cop_481 : Nat.Coprime g 481 := by
    rcases hg_cases with h | h | h | h <;> rw [h] <;> decide
  have hgg_dvd_w2 : g * g ∣ w * w := by
    have h1 : g * g ∣ 481 * (w * w) := ⟨a' * b', by
      calc 481 * (w * w) = a * b := hab.symm
        _ = (g * a') * (g * b') := by rw [ha_eq, hb_eq]
        _ = (g * g) * (a' * b') := by grind⟩
    have hcop2 : Nat.Coprime (g * g) 481 := (hg_cop_481.mul_left hg_cop_481)
    exact hcop2.dvd_of_dvd_mul_left h1
  have hg_dvd_w : g ∣ w := dvd_of_sq_dvd_sq hg_pos hgg_dvd_w2
  let w' := w / g
  have hw_eq : w = g * w' := (Nat.mul_div_cancel' hg_dvd_w).symm
  have hw'_pos : 0 < w' := pos_of_mul_eq_pos hw hw_eq
  have hab' : a' * b' = 13 * 37 * (w' * w') := by
    have h1 : (g * g) * (a' * b') = (g * g) * (13 * 37 * (w' * w')) := by
      calc (g * g) * (a' * b') = (g * a') * (g * b') := by grind
        _ = a * b := by rw [← ha_eq, ← hb_eq]
        _ = 481 * (w * w) := hab
        _ = 481 * ((g * w') * (g * w')) := by rw [hw_eq]
        _ = (g * g) * (13 * 37 * (w' * w')) := by grind
    exact Nat.mul_left_cancel (Nat.mul_pos hg_pos hg_pos) h1
  have hdiff : g * (b' - a') = 10 := by
    have : g * b' - g * a' = 10 := by rw [← hb_eq, ← ha_eq]; omega
    rw [← Nat.mul_sub_left_distrib] at this
    exact this
  have h13_dvd : 13 ∣ a' ∨ 13 ∣ b' := dvd_mul_13 ⟨37 * (w' * w'), by
    calc a' * b' = 13 * 37 * (w' * w') := hab'
      _ = 13 * (37 * (w' * w')) := Nat.mul_assoc _ _ _⟩
  have h37_dvd : 37 ∣ a' ∨ 37 ∣ b' := dvd_mul_37 ⟨13 * (w' * w'), by
    calc a' * b' = 13 * 37 * (w' * w') := hab'
      _ = 37 * (13 * (w' * w')) := by grind⟩
  have cases_AB : ∃ A B s t : Nat,
      ((A = 1 ∧ B = 481) ∨ (A = 481 ∧ B = 1) ∨ (A = 13 ∧ B = 37) ∨ (A = 37 ∧ B = 13)) ∧
      a' = A * (s * s) ∧ b' = B * (t * t) ∧ 0 < s ∧ 0 < t ∧ w' = s * t := by
    rcases h13_dvd with ha13 | hb13 <;> rcases h37_dvd with ha37 | hb37
    · obtain ⟨u, hu⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ha13 ha37
      obtain ⟨s, t, hs, ht, hs_pos, ht_pos, hwst⟩ :=
        ab_sq_factor ha'_pos hb'_pos hw'_pos hcop hab' (A := 481) (B := 1) rfl hu (Nat.one_mul b').symm
      exact ⟨481, 1, s, t, Or.inr (Or.inl ⟨rfl, rfl⟩), hs, ht, hs_pos, ht_pos, hwst⟩
    · obtain ⟨u, hu⟩ := ha13
      obtain ⟨v, hv⟩ := hb37
      obtain ⟨s, t, hs, ht, hs_pos, ht_pos, hwst⟩ :=
        ab_sq_factor ha'_pos hb'_pos hw'_pos hcop hab' (A := 13) (B := 37) rfl hu hv
      exact ⟨13, 37, s, t, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hs, ht, hs_pos, ht_pos, hwst⟩
    · obtain ⟨u, hu⟩ := ha37
      obtain ⟨v, hv⟩ := hb13
      obtain ⟨s, t, hs, ht, hs_pos, ht_pos, hwst⟩ :=
        ab_sq_factor ha'_pos hb'_pos hw'_pos hcop hab' (A := 37) (B := 13) rfl hu hv
      exact ⟨37, 13, s, t, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), hs, ht, hs_pos, ht_pos, hwst⟩
    · obtain ⟨v, hv⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hb13 hb37
      obtain ⟨s, t, hs, ht, hs_pos, ht_pos, hwst⟩ :=
        ab_sq_factor ha'_pos hb'_pos hw'_pos hcop hab' (A := 1) (B := 481) rfl (Nat.one_mul a').symm hv
      exact ⟨1, 481, s, t, Or.inl ⟨rfl, rfl⟩, hs, ht, hs_pos, ht_pos, hwst⟩
  obtain ⟨A, B, s, t, hAB, ha'_eq, hb'_eq, hs_pos, ht_pos, hwst⟩ := cases_AB
  rcases hg_cases with hg1 | hg2 | hg5 | hg10
  · -- g = 1, b' - a' = 10 => mod 4 contradiction!
    have hsub : b' - a' = 10 := by rw [hg1] at hdiff; omega
    have h4 : (B * (t * t) + 3 * (A * (s * s))) % 4 = 2 := by
      have : b' = a' + 10 := by omega
      rw [ha'_eq, hb'_eq] at this
      omega
    have hmod_AB : A % 4 = 1 ∧ B % 4 = 1 := by rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hm4 : ((t % 4) * (t % 4) + 3 * ((s % 4) * (s % 4))) % 4 = 2 := by
      have hB1 : (B * (t * t)) % 4 = (t * t) % 4 := by
        rw [Nat.mul_mod, hmod_AB.2, Nat.one_mul, Nat.mod_mod]
      have hA1 : (A * (s * s)) % 4 = (s * s) % 4 := by
        rw [Nat.mul_mod, hmod_AB.1, Nat.one_mul, Nat.mod_mod]
      have := Nat.add_mod (B * (t * t)) (3 * (A * (s * s))) 4
      rw [hB1, Nat.mul_mod 3, hA1, ← Nat.mul_mod] at this
      have ht2 : (t * t) % 4 = ((t % 4) * (t % 4)) % 4 := Nat.mul_mod t t 4
      have hs2 : (s * s) % 4 = ((s % 4) * (s % 4)) % 4 := Nat.mul_mod s s 4
      omega
    have hc := (allLt_spec 4 _).mp mod4_diff_ne_2 (t % 4) (Nat.mod_lt t (by omega))
    have hc2 := (allLt_spec 4 _).mp hc (s % 4) (Nat.mod_lt s (by omega))
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc2
    exact absurd hm4 hc2
  · -- g = 2, b' - a' = 5
    have hsub : b' - a' = 5 := by rw [hg2] at hdiff; omega
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- 481 t^2 - s^2 = 5 => s^2 + 5 = 481 t^2 => (s^2 + 5) % 13 = 0
      have hm13 : ((s % 13) * (s % 13) + 5) % 13 = 0 := by
        have : s * s + 5 = 13 * (37 * (t * t)) := by rw [ha'_eq, hb'_eq] at hsub; omega
        have h1 : (s * s + 5) % 13 = 0 := by rw [this]; omega
        rw [Nat.add_mod, Nat.mul_mod s s 13, ← Nat.add_mod] at h1
        exact h1
      have hc := (allLt_spec 13 _).mp mod13_neg_sq_ne_5 (s % 13) (Nat.mod_lt s (by omega))
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      exact absurd hm13 hc
    · -- t^2 - 481 s^2 = 5 => t^2 + 8 ≡ 0 mod 13
      have hm13 : ((t % 13) * (t % 13) + 8) % 13 = 0 := by
        have : t * t = 5 + 13 * (37 * (s * s)) := by rw [ha'_eq, hb'_eq] at hsub; omega
        have h1 : (t * t + 8) % 13 = 0 := by rw [this]; omega
        rw [Nat.add_mod, Nat.mul_mod t t 13, ← Nat.add_mod] at h1
        exact h1
      have hc := (allLt_spec 13 _).mp mod13_pos_sq_ne_5 (t % 13) (Nat.mod_lt t (by omega))
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      exact absurd hm13 hc
    · -- A=13, B=37: 37 t^2 - 13 s^2 = 5 => t <= 255
      have ht_le : t < 256 := by
        have hb_le : 2 * (37 * (t * t)) < 4820684 := by rw [← hb'_eq, ← hg2, ← hb_eq]; omega
        have ht2 : t * t < 256 * 256 := by omega
        apply Classical.byContradiction
        intro hge
        have h1 : 256 * 256 ≤ t * t := Nat.mul_le_mul (by omega) (by omega)
        omega
      have heq_t : 13 * (s * s) = 37 * t * t - 5 := by rw [ha'_eq, hb'_eq] at hsub; grind
      have hdvd13 : (37 * t * t - 5) % 13 = 0 := by rw [← heq_t]; omega
      have hdiv13 : (37 * t * t - 5) / 13 = s * s := by rw [← heq_t, Nat.mul_div_right _ (by omega)]
      have hsq := natSqrt_sq_eq (by
        have ht2 : t * t ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
        omega) hdiv13.symm
      have hc := ite_true_eq_true (allPow2_lt pell_case3_check ht_le) (beq_false_of_ne (by omega))
      have hc2 := ite_true_eq_true hc (by rw [hdvd13]; rfl)
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc2
      exact absurd hsq hc2
    · -- A=37, B=13: 13 t^2 - 37 s^2 = 5 => s <= 255 -> ONLY s = 16!
      have hs_le : s < 256 := by
        have ha_le : 2 * (37 * (s * s)) < 4820679 := by rw [← ha'_eq, ← hg2, ← ha_eq]; omega
        have hs2 : s * s < 256 * 256 := by omega
        apply Classical.byContradiction
        intro hge
        have h1 : 256 * 256 ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
        omega
      have heq_s : 13 * (t * t) = 37 * s * s + 5 := by rw [ha'_eq, hb'_eq] at hsub; grind
      have hdvd13 : (37 * s * s + 5) % 13 = 0 := by rw [← heq_s]; omega
      have hdiv13 : (37 * s * s + 5) / 13 = t * t := by rw [← heq_s, Nat.mul_div_right _ (by omega)]
      have hsq := natSqrt_sq_eq (by
        have hs2 : s * s ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
        omega) hdiv13.symm
      have hc := ite_true_eq_true (allPow2_lt pell_case4_check hs_le) (beq_false_of_ne (by omega))
      by_cases hs16 : s = 16
      · subst hs16
        have ht2 : t * t = 27 * 27 := by omega
        have ht27 : t = 27 := (Nat.mul_self_inj).mp ht2
        subst ht27
        have hw864 : w = 864 := by rw [hw_eq, hg2, hwst]
        have hx18949 : x = 18949 := by
          have : a = 2 * (37 * (16 * 16)) := by rw [ha_eq, hg2, ha'_eq]
          omega
        exact ⟨hx18949, hw864⟩
      · have hc2 := ite_true_eq_true hc (beq_false_of_ne hs16)
        have hc3 := ite_true_eq_true hc2 (by rw [hdvd13]; rfl)
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc3
        exact absurd hsq hc3
  · -- g = 5, b' - a' = 2 => mod 4 contradiction!
    have hsub : b' - a' = 2 := by rw [hg5] at hdiff; omega
    have h4 : (B * (t * t) + 3 * (A * (s * s))) % 4 = 2 := by
      have : b' = a' + 2 := by omega
      rw [ha'_eq, hb'_eq] at this
      omega
    have hmod_AB : A % 4 = 1 ∧ B % 4 = 1 := by rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hm4 : ((t % 4) * (t % 4) + 3 * ((s % 4) * (s % 4))) % 4 = 2 := by
      have hB1 : (B * (t * t)) % 4 = (t * t) % 4 := by
        rw [Nat.mul_mod, hmod_AB.2, Nat.one_mul, Nat.mod_mod]
      have hA1 : (A * (s * s)) % 4 = (s * s) % 4 := by
        rw [Nat.mul_mod, hmod_AB.1, Nat.one_mul, Nat.mod_mod]
      have := Nat.add_mod (B * (t * t)) (3 * (A * (s * s))) 4
      rw [hB1, Nat.mul_mod 3, hA1, ← Nat.mul_mod] at this
      have ht2 : (t * t) % 4 = ((t % 4) * (t % 4)) % 4 := Nat.mul_mod t t 4
      have hs2 : (s * s) % 4 = ((s % 4) * (s % 4)) % 4 := Nat.mul_mod s s 4
      omega
    have hc := (allLt_spec 4 _).mp mod4_diff_ne_2 (t % 4) (Nat.mod_lt t (by omega))
    have hc2 := (allLt_spec 4 _).mp hc (s % 4) (Nat.mod_lt s (by omega))
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc2
    exact absurd hm4 hc2
  · -- g = 10, b' - a' = 1
    have hsub : b' - a' = 1 := by rw [hg10] at hdiff; omega
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- A=1, B=481: 481 t^2 - s^2 = 1 => t <= 31
      have ht_le : t < 32 := by
        have hb_le : 10 * (481 * (t * t)) < 4820684 := by rw [← hb'_eq, ← hg10, ← hb_eq]; omega
        have ht2 : t * t < 32 * 32 := by omega
        apply Classical.byContradiction
        intro hge
        have h1 : 32 * 32 ≤ t * t := Nat.mul_le_mul (by omega) (by omega)
        omega
      have heq_t : s * s = 481 * t * t - 1 := by rw [ha'_eq, hb'_eq] at hsub; grind
      have hsq := natSqrt_sq_eq (by
        have ht2 : t * t ≤ 31 * 31 := Nat.mul_le_mul (by omega) (by omega)
        omega) heq_t
      have hc := ite_true_eq_true (allPow2_lt pell_case1_check ht_le) (beq_false_of_ne (by omega))
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      exact absurd hsq hc
    · -- A=481, B=1: t^2 - 481 s^2 = 1 => s <= 31
      have hs_le : s < 32 := by
        have ha_le : 10 * (481 * (s * s)) < 4820679 := by rw [← ha'_eq, ← hg10, ← ha_eq]; omega
        have hs2 : s * s < 32 * 32 := by omega
        apply Classical.byContradiction
        intro hge
        have h1 : 32 * 32 ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
        omega
      have heq_s : t * t = 481 * s * s + 1 := by rw [ha'_eq, hb'_eq] at hsub; grind
      have hsq := natSqrt_sq_eq (by
        have hs2 : s * s ≤ 31 * 31 := Nat.mul_le_mul (by omega) (by omega)
        omega) heq_s
      have hc := ite_true_eq_true (allPow2_lt pell_case2_check hs_le) (beq_false_of_ne (by omega))
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      exact absurd hsq hc
    · -- A=13, B=37: 37 t^2 - 13 s^2 = 1 => 11 t^2 + 12 ≡ 0 mod 13
      have hm13 : (11 * ((t % 13) * (t % 13)) + 12) % 13 = 0 := by
        have heq : 37 * (t * t) = 13 * (s * s) + 1 := by rw [ha'_eq, hb'_eq] at hsub; omega
        have h1 : (11 * (t * t) + 12) % 13 = 0 := by omega
        rw [Nat.add_mod, Nat.mul_mod 11, Nat.mul_mod t t 13, ← Nat.mul_mod, ← Nat.add_mod] at h1
        exact h1
      have hc := (allLt_spec 13 _).mp mod13_case10_A (t % 13) (Nat.mod_lt t (by omega))
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      exact absurd hm13 hc
    · -- A=37, B=13: 13 t^2 - 37 s^2 = 1 => 2 s^2 + 12 ≡ 0 mod 13
      have hm13 : (2 * ((s % 13) * (s % 13)) + 12) % 13 = 0 := by
        have heq : 13 * (t * t) = 37 * (s * s) + 1 := by rw [ha'_eq, hb'_eq] at hsub; omega
        have h1 : (2 * (s * s) + 12) % 13 = 0 := by omega
        rw [Nat.add_mod, Nat.mul_mod 2, Nat.mul_mod s s 13, ← Nat.mul_mod, ← Nat.add_mod] at h1
        exact h1
      have hc := (allLt_spec 13 _).mp mod13_case10_B (s % 13) (Nat.mod_lt s (by omega))
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      exact absurd hm13 hc

/-- Exact classification of all small solutions (`|Z₀| ≤ 219804`, `X₀ > 0`) to `X₀² - 481 Z₀² = 25`. -/
theorem pell481_small_bound {X Z : Int} (hX : 0 < X) (hZ : Z.natAbs ≤ 219804)
    (hpe : X * X - 481 * (Z * Z) = 25) :
    (X = 5 ∧ Z = 0) ∨ (X = 18949 ∧ (Z = 864 ∨ Z = -864)) := by
  by_cases hZ0 : Z = 0
  · subst hZ0
    have hX2 : X * X = 5 * 5 := by omega
    have hX5 : X = 5 := by
      apply Classical.byContradiction
      intro hne
      rcases Int.lt_trichotomy X 5 with hlt | heq | hgt
      · have : X * X ≤ 4 * 4 := by
          have : 0 ≤ X := by omega
          have := Int.mul_le_mul (by omega : X ≤ 4) (by omega : X ≤ 4) (by omega) (by omega)
          omega
        omega
      · exact hne heq
      · have : 6 * 6 ≤ X * X := Int.mul_le_mul (by omega : 6 ≤ X) (by omega : 6 ≤ X) (by omega) (by omega)
        omega
    exact Or.inl ⟨hX5, rfl⟩
  · have hw_pos : 0 < Z.natAbs := Int.natAbs_pos.mpr hZ0
    have hx_pos : 0 < X.natAbs := Int.natAbs_pos.mpr (by omega)
    have hnat : X.natAbs * X.natAbs = 25 + 481 * (Z.natAbs * Z.natAbs) := by
      have hXabs : (X.natAbs : Int) = X := Int.natAbs_of_nonneg (by omega)
      have hZabs : (Z.natAbs : Int) * (Z.natAbs : Int) = Z * Z := by
        rcases Int.natAbs_eq Z with h | h <;> grind
      have hcast : ((X.natAbs * X.natAbs : Nat) : Int) = ((25 + 481 * (Z.natAbs * Z.natAbs) : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul]
        rw [hXabs, hZabs]
        omega
      exact Int.ofNat.inj hcast
    obtain ⟨hx18949, hw864⟩ := nat_pell_small_pos hx_pos hw_pos hZ hnat
    have hXeq : X = 18949 := by
      have hXabs : (X.natAbs : Int) = X := Int.natAbs_of_nonneg (by omega)
      omega
    have hZeq : Z = 864 ∨ Z = -864 := by
      rcases Int.natAbs_eq Z with h | h <;> omega
    exact Or.inr ⟨hXeq, hZeq⟩

private def pell_u1 : Int := 1859131879201
private def pell_v1 : Int := 84769117080

private theorem pell_unit_eq : pell_u1 * pell_u1 - 481 * (pell_v1 * pell_v1) = 1 := by
  decide

private theorem pell_nagell_cutoff :
    25 * (pell_v1 * pell_v1) < 2 * (pell_u1 + 1) * (219805 * 219805) := by
  decide

private theorem pell_unit_mods :
    pell_u1 % 3 = 1 ∧ pell_v1 % 3 = 0 ∧
    pell_u1 % 13 = 12 ∧ pell_u1 % 37 = 36 := by
  decide

private theorem int_sq_lt_sq_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b * b < a * a) :
    b < a := by
  apply Classical.byContradiction
  intro hle
  have hab : a ≤ b := by omega
  have : a * a ≤ b * b := Int.mul_le_mul hab hab ha hb
  omega

private theorem int_sq_le_sq_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b) :
    a * a ≤ b * b :=
  Int.mul_le_mul h h ha hb

private theorem pell481_orbit_aux :
    ∀ n : Nat, ∀ X Z : Int, Z.natAbs = n → 0 < X → X * X - 481 * (Z * Z) = 25 →
      ((X % 13 = 5 ∧ X % 37 = 5) ∨ (X % 13 = 8 ∧ X % 37 = 32)) ∨ X % 3 = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro X Z hn hX hpe
    by_cases hsmall : Z.natAbs ≤ 219804
    · rcases pell481_small_bound hX hsmall hpe with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact Or.inl (Or.inl ⟨by decide, by decide⟩)
      · exact Or.inr (by decide)
    · have hW_ge : (219805 : Int) ≤ (Z.natAbs : Int) := by omega
      let W : Int := (Z.natAbs : Int)
      have hW_pos : 0 < W := by omega
      have hWZ : W * W = Z * Z := by
        rcases Int.natAbs_eq Z with h | h <;> grind
      have hpeW : X * X - 481 * (W * W) = 25 := by rw [hWZ]; exact hpe
      let X' : Int := pell_u1 * X - 481 * pell_v1 * W
      let Z' : Int := pell_u1 * W - pell_v1 * X
      have hu1_pos : (0 : Int) < pell_u1 := by decide
      have hv1_pos : (0 : Int) < pell_v1 := by decide
      have hunit := pell_unit_eq
      have hpe' : X' * X' - 481 * (Z' * Z') = 25 := by
        dsimp only [X', Z']
        calc (pell_u1 * X - 481 * pell_v1 * W) * (pell_u1 * X - 481 * pell_v1 * W) -
              481 * ((pell_u1 * W - pell_v1 * X) * (pell_u1 * W - pell_v1 * X))
            = (pell_u1 * pell_u1 - 481 * (pell_v1 * pell_v1)) * (X * X - 481 * (W * W)) := by grind
          _ = 1 * 25 := by rw [hunit, hpeW]
          _ = 25 := by omega
      have hX'_pos : 0 < X' := by
        have hsq : (481 * pell_v1 * W) * (481 * pell_v1 * W) < (pell_u1 * X) * (pell_u1 * X) := by
          have hu_sq : pell_u1 * pell_u1 = 1 + 481 * (pell_v1 * pell_v1) := by decide
          have hX_sq : X * X = 25 + 481 * (W * W) := by omega
          have h1 : (pell_u1 * X) * (pell_u1 * X) - (481 * pell_v1 * W) * (481 * pell_v1 * W) =
              25 * (pell_u1 * pell_u1) + 481 * (W * W) := by grind
          have hp1 : 0 < 25 * (pell_u1 * pell_u1) := Int.mul_pos (by omega) (Int.mul_pos hu1_pos hu1_pos)
          have hp2 : 0 < 481 * (W * W) := Int.mul_pos (by omega) (Int.mul_pos hW_pos hW_pos)
          have hpos : 0 < (pell_u1 * X) * (pell_u1 * X) - (481 * pell_v1 * W) * (481 * pell_v1 * W) := by
            rw [h1]; exact Int.add_pos hp1 hp2
          omega
        have hlt := int_sq_lt_sq_nonneg
          (Int.mul_nonneg (Int.le_of_lt hu1_pos) (Int.le_of_lt hX))
          (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hv1_pos)) (Int.le_of_lt hW_pos))
          hsq
        dsimp only [X']; omega
      have hZ'_lt : Z' < W := by
        have hsq : ((pell_u1 - 1) * W) * ((pell_u1 - 1) * W) < (pell_v1 * X) * (pell_v1 * X) := by
          have hu_sq : pell_u1 * pell_u1 = 1 + 481 * (pell_v1 * pell_v1) := by decide
          have hX_sq : X * X = 25 + 481 * (W * W) := by omega
          have h1 : (pell_v1 * X) * (pell_v1 * X) - ((pell_u1 - 1) * W) * ((pell_u1 - 1) * W) =
              25 * (pell_v1 * pell_v1) + 2 * (pell_u1 - 1) * (W * W) := by grind
          have hp1 : 0 < 25 * (pell_v1 * pell_v1) := Int.mul_pos (by omega) (Int.mul_pos hv1_pos hv1_pos)
          have hp2 : 0 < 2 * (pell_u1 - 1) * (W * W) :=
            Int.mul_pos (Int.mul_pos (by omega) (by decide)) (Int.mul_pos hW_pos hW_pos)
          have hpos : 0 < (pell_v1 * X) * (pell_v1 * X) - ((pell_u1 - 1) * W) * ((pell_u1 - 1) * W) := by
            rw [h1]; exact Int.add_pos hp1 hp2
          omega
        have hlt := int_sq_lt_sq_nonneg
          (Int.mul_nonneg (Int.le_of_lt hv1_pos) (Int.le_of_lt hX))
          (Int.mul_nonneg (by decide) (Int.le_of_lt hW_pos))
          hsq
        have hexp : (pell_u1 - 1) * W = pell_u1 * W - W := by grind
        dsimp only [Z']; omega
      have hZ'_gt : -W < Z' := by
        apply Classical.byContradiction
        intro hle
        have hexp : (pell_u1 + 1) * W = pell_u1 * W + W := by grind
        have hge : (pell_u1 + 1) * W ≤ pell_v1 * X := by dsimp only [Z'] at hle; omega
        have hsq := int_sq_le_sq_nonneg
          (Int.mul_nonneg (by decide) (Int.le_of_lt hW_pos))
          (Int.mul_nonneg (Int.le_of_lt hv1_pos) (Int.le_of_lt hX))
          hge
        have hu_sq : pell_u1 * pell_u1 = 1 + 481 * (pell_v1 * pell_v1) := by decide
        have hX_sq : X * X = 25 + 481 * (W * W) := by omega
        have h1 : (pell_u1 + 1) * (pell_u1 + 1) * (W * W) - (pell_v1 * X) * (pell_v1 * X) =
            2 * (pell_u1 + 1) * (W * W) - 25 * (pell_v1 * pell_v1) := by
          calc (pell_u1 + 1) * (pell_u1 + 1) * (W * W) - (pell_v1 * X) * (pell_v1 * X)
              = (pell_u1 * pell_u1 + 2 * pell_u1 + 1) * (W * W) - (pell_v1 * pell_v1) * (25 + 481 * (W * W)) := by
                rw [← hX_sq]; grind
            _ = (1 + 481 * (pell_v1 * pell_v1) + 2 * pell_u1 + 1) * (W * W) -
                (25 * (pell_v1 * pell_v1) + 481 * (pell_v1 * pell_v1) * (W * W)) := by
                rw [hu_sq]; grind
            _ = 2 * (pell_u1 + 1) * (W * W) - 25 * (pell_v1 * pell_v1) := by grind
        have hsq' : (pell_u1 + 1) * (pell_u1 + 1) * (W * W) ≤ (pell_v1 * X) * (pell_v1 * X) := by
          calc (pell_u1 + 1) * (pell_u1 + 1) * (W * W)
              = ((pell_u1 + 1) * W) * ((pell_u1 + 1) * W) := by grind
            _ ≤ (pell_v1 * X) * (pell_v1 * X) := hsq
        have hsimp : 2 * (pell_u1 + 1) * (W * W) ≤ 25 * (pell_v1 * pell_v1) := by omega
        have hW2 : (219805 * 219805 : Int) ≤ W * W :=
          int_sq_le_sq_nonneg (by omega) (Int.le_of_lt hW_pos) hW_ge
        have hmul : 2 * (pell_u1 + 1) * (219805 * 219805) ≤ 2 * (pell_u1 + 1) * (W * W) :=
          Int.mul_le_mul_of_nonneg_left hW2 (by decide)
        have hcut := pell_nagell_cutoff
        omega
      have hlt_abs : Z'.natAbs < n := by rw [← hn]; omega
      have hrec := ih Z'.natAbs hlt_abs X' Z' rfl hX'_pos hpe'
      have hX_rec : X = pell_u1 * X' + 481 * pell_v1 * Z' := by
        dsimp only [X', Z']
        calc X = (pell_u1 * pell_u1 - 481 * (pell_v1 * pell_v1)) * X := by rw [hunit]; omega
          _ = pell_u1 * (pell_u1 * X - 481 * pell_v1 * W) + 481 * pell_v1 * (pell_u1 * W - pell_v1 * X) := by grind
      obtain ⟨hu3, hv3, hu13, hu37⟩ := pell_unit_mods
      have h481_13 : (481 * pell_v1 * Z') % 13 = 0 := by rw [Int.mul_assoc]; omega
      have h481_37 : (481 * pell_v1 * Z') % 37 = 0 := by rw [Int.mul_assoc]; omega
      have h481_3 : (481 * pell_v1 * Z') % 3 = 0 := by
        rw [Int.mul_assoc, Int.mul_emod, Int.mul_emod pell_v1 Z' 3, hv3]
        omega
      rcases hrec with (⟨h13, h37⟩ | ⟨h13, h37⟩) | h3
      · refine Or.inl (Or.inr ⟨?_, ?_⟩)
        · have hmod : X % 13 = (pell_u1 * X' + 481 * pell_v1 * Z') % 13 := by rw [← hX_rec]
          rw [Int.add_emod, h481_13, Int.add_zero, Int.emod_emod, Int.mul_emod, hu13, h13] at hmod
          exact hmod
        · have hmod : X % 37 = (pell_u1 * X' + 481 * pell_v1 * Z') % 37 := by rw [← hX_rec]
          rw [Int.add_emod, h481_37, Int.add_zero, Int.emod_emod, Int.mul_emod, hu37, h37] at hmod
          exact hmod
      · refine Or.inl (Or.inl ⟨?_, ?_⟩)
        · have hmod : X % 13 = (pell_u1 * X' + 481 * pell_v1 * Z') % 13 := by rw [← hX_rec]
          rw [Int.add_emod, h481_13, Int.add_zero, Int.emod_emod, Int.mul_emod, hu13, h13] at hmod
          exact hmod
        · have hmod : X % 37 = (pell_u1 * X' + 481 * pell_v1 * Z') % 37 := by rw [← hX_rec]
          rw [Int.add_emod, h481_37, Int.add_zero, Int.emod_emod, Int.mul_emod, hu37, h37] at hmod
          exact hmod
      · refine Or.inr ?_
        have hmod : X % 3 = (pell_u1 * X' + 481 * pell_v1 * Z') % 3 := by rw [← hX_rec]
        rw [Int.add_emod, h481_3, Int.add_zero, Int.emod_emod, Int.mul_emod, hu3, h3] at hmod
        exact hmod

private theorem int_rat_sq_is_int {R : Rat} {K : Int} (h : R * R = (K : Rat)) :
    ∃ r : Int, R = (r : Rat) := by
  have hR_eq : (R.num : Rat) = R * (R.den : Rat) := by
    have hdx : (R.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp R.den_nz
    have hx : (R.num : Rat) / (R.den : Rat) = R := by
      rw [← Rat.intCast_natCast R.den, ← Rat.divInt_eq_div, Rat.num_divInt_den]
    exact (Rat.div_mul_cancel hdx).symm.trans (congrArg (· * (R.den : Rat)) hx)
  have hZ_rat : ((R.num * R.num : Int) : Rat) = ((K * ((R.den : Int) * (R.den : Int)) : Int) : Rat) := by
    push_cast
    calc (R.num : Rat) * (R.num : Rat) = (R * (R.den : Rat)) * (R * (R.den : Rat)) := by rw [hR_eq]
      _ = (R * R) * ((R.den : Rat) * (R.den : Rat)) := by grind
      _ = (K : Rat) * ((R.den : Rat) * (R.den : Rat)) := by rw [h]
  have hZ : R.num * R.num = K * ((R.den : Int) * (R.den : Int)) := Rat.intCast_inj.mp hZ_rat
  have hdvd : R.den * R.den ∣ R.num.natAbs * R.num.natAbs := by
    have hna : ((R.num.natAbs * R.num.natAbs : Nat) : Int) = R.num * R.num := by
      push_cast; rcases Int.natAbs_eq R.num with h1 | h1 <;> grind
    have hK_nn : 0 ≤ K := by
      apply Classical.byContradiction
      intro hlt
      have hK_neg : K < 0 := by omega
      have hden_pos : (0 : Int) < (R.den : Int) * (R.den : Int) := by
        have : (0 : Int) < (R.den : Int) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero R.den_nz)
        exact Int.mul_pos this this
      have hprod_neg : K * ((R.den : Int) * (R.den : Int)) < 0 := Int.mul_neg_of_neg_of_pos hK_neg hden_pos
      have hsq_nn : 0 ≤ R.num * R.num := by
        rw [← hna]; exact Int.natCast_nonneg _
      omega
    have hKn : ((K.natAbs * (R.den * R.den) : Nat) : Int) = ((R.num.natAbs * R.num.natAbs : Nat) : Int) := by
      calc ((K.natAbs * (R.den * R.den) : Nat) : Int)
          = (K.natAbs : Int) * ((R.den : Int) * (R.den : Int)) := by simp only [Int.natCast_mul]
        _ = K * ((R.den : Int) * (R.den : Int)) := by rw [Int.natAbs_of_nonneg hK_nn]
        _ = R.num * R.num := hZ.symm
        _ = ((R.num.natAbs * R.num.natAbs : Nat) : Int) := hna.symm
    have hnat : R.num.natAbs * R.num.natAbs = (R.den * R.den) * K.natAbs := by
      have := Int.ofNat.inj hKn
      grind
    exact ⟨K.natAbs, hnat⟩
  have hcop : Nat.Coprime (R.num.natAbs * R.num.natAbs) (R.den * R.den) :=
    (R.reduced.mul_right R.reduced).mul_left (R.reduced.mul_right R.reduced)
  have hden2_dvd1 : R.den * R.den ∣ 1 := by
    have := hcop.symm.dvd_of_dvd_mul_left (by rw [Nat.mul_one]; exact hdvd)
    exact this
  have hden2 : R.den * R.den = 1 := Nat.dvd_one.mp hden2_dvd1
  have hden1 : R.den = 1 := Nat.eq_one_of_mul_eq_one_left hden2
  refine ⟨R.num, ?_⟩
  have hdx : (R.den : Rat) = 1 := by rw [hden1]; rfl
  have := hR_eq
  rw [hdx] at this
  grind

/-- **Pell impossibility for ALL `m ≥ 1`:** `(1443 m² - 380 m + 25) S² = 3 m²` has NO rational solution. -/
theorem pell481_no_m_pos {m : Int} (hm : 1 ≤ m) (S : Rat) :
    ((1443 * (m : Rat) * (m : Rat) - 380 * (m : Rat) + 25) * (S * S) - 3 * ((m : Rat) * (m : Rat))) ≠ 0 := by
  intro heq
  have hm_rat : (1 : Rat) ≤ (m : Rat) := Rat.intCast_le_intCast.mpr hm
  have hm2_ge1 : (1 : Rat) ≤ (m : Rat) * (m : Rat) := Mat3.rat_sq_ge_one hm_rat
  have hpoly_pos : 0 < 1443 * (m : Rat) * (m : Rat) - 380 * (m : Rat) + 25 := by
    have h1 : 380 * (m : Rat) ≤ 380 * ((m : Rat) * (m : Rat)) := by
      have : (m : Rat) ≤ (m : Rat) * (m : Rat) := by
        have := Rat.mul_le_mul_of_nonneg_left hm_rat (by grind : (0 : Rat) ≤ (m : Rat))
        grind
      grind
    grind
  have hS_ne : S ≠ 0 := by
    intro hS0
    rw [hS0] at heq
    have hm_ne : (m : Rat) ≠ 0 := by grind
    grind
  let R : Rat := 3 * (m : Rat) / S
  have hR2_raw : R * R = 3 * (1443 * (m : Rat) * (m : Rat) - 380 * (m : Rat) + 25) := by
    dsimp only [R]
    have h1 : (1443 * (m : Rat) * (m : Rat) - 380 * (m : Rat) + 25) * (S * S) = 3 * ((m : Rat) * (m : Rat)) := by grind
    calc (3 * (m : Rat) / S) * (3 * (m : Rat) / S)
        = (9 * ((m : Rat) * (m : Rat))) / (S * S) := by grind
      _ = 3 * (3 * ((m : Rat) * (m : Rat))) / (S * S) := by grind
      _ = 3 * ((1443 * (m : Rat) * (m : Rat) - 380 * (m : Rat) + 25) * (S * S)) / (S * S) := by rw [← h1]
      _ = 3 * (1443 * (m : Rat) * (m : Rat) - 380 * (m : Rat) + 25) := by grind
  have hR2 : R * R = ((3 * (1443 * m * m - 380 * m + 25) : Int) : Rat) := by
    push_cast; exact hR2_raw
  obtain ⟨r, hr⟩ := int_rat_sq_is_int hR2
  have hr_int : r * r = 3 * (1443 * m * m - 380 * m + 25) := by
    have h1 : ((r * r : Int) : Rat) = ((3 * (1443 * m * m - 380 * m + 25) : Int) : Rat) := by
      calc ((r * r : Int) : Rat) = (r : Rat) * (r : Rat) := by push_cast; rfl
        _ = R * R := by rw [hr]
        _ = ((3 * (1443 * m * m - 380 * m + 25) : Int) : Rat) := hR2
    exact Rat.intCast_inj.mp h1
  have hr_mod3 : r % 3 = 0 := int_sq_mod3_zero (by rw [hr_int]; omega)
  let Y : Int := r / 3
  have hr3 : r = 3 * Y := by dsimp only [Y]; omega
  have hY : 1443 * m * m - 380 * m + 25 = 3 * (Y * Y) := by
    have : 3 * (3 * (Y * Y)) = 3 * (1443 * m * m - 380 * m + 25) := by
      calc 3 * (3 * (Y * Y)) = (3 * Y) * (3 * Y) := by grind
        _ = r * r := by rw [← hr3]
        _ = 3 * (1443 * m * m - 380 * m + 25) := hr_int
    omega
  let X : Int := 1443 * m - 190
  let Z : Int := 3 * Y
  have hX_pos : 0 < X := by dsimp only [X]; omega
  have hXZ : X * X - 481 * (Z * Z) = 25 := by
    dsimp only [X, Z]
    calc (1443 * m - 190) * (1443 * m - 190) - 481 * ((3 * Y) * (3 * Y))
        = 1443 * (1443 * m * m - 380 * m + 25) + 25 - 1443 * (3 * (Y * Y)) := by grind
      _ = 1443 * (3 * (Y * Y)) + 25 - 1443 * (3 * (Y * Y)) := by rw [hY]
      _ = 25 := by omega
  have horb := pell481_orbit_aux Z.natAbs X Z rfl hX_pos hXZ
  have hX_mod3 : X % 3 = 2 := by dsimp only [X]; omega
  have hX_mod13 : X % 13 = 5 := by dsimp only [X]; omega
  have hX_mod37 : X % 37 = 32 := by dsimp only [X]; omega
  rcases horb with (⟨_, h37⟩ | ⟨h13, _⟩) | h3 <;> omega

private theorem Mm_eliminate_B_beta (m B S beta : Rat) (hm : m ≠ 0) (hS : S ≠ 1)
    (h1 : a1_Mm m B S beta = 0) (h3 : a3_Mm m B S beta = 0) :
    B = ((38 * m - 5) * S + 2 * m) / (8 * m) ∧
    beta = -((75 * m - 10) * S - 2 * m) / 10 := by
  dsimp only [a1_Mm, a3_Mm] at h1 h3
  have hl1 : (151 * m - 20) * S - 16 * m * B + 10 * beta + 2 * m = 0 := by grind
  have hl3 : (189 * m - 25) * S - 24 * m * B + 10 * beta + 4 * m = 0 := by grind
  exact ⟨by grind, by grind⟩

private theorem Mm_a2_subst (m S : Rat) (hm : m ≠ 0) :
    a2_Mm m (((38 * m - 5) * S + 2 * m) / (8 * m)) S (-((75 * m - 10) * S - 2 * m) / 10) =
    ((1443 * m * m - 380 * m + 25) * (S * S) - 3 * (m * m)) / (160 * (m * m)) := by
  have hm2 : 160 * (m * m) ≠ 0 := by grind
  dsimp only [a2_Mm]
  grind

/-- **Theorem (`all_m_galois_elimination`):** For EVERY integer `m ≥ 1` and ALL `B, S, β ∈ ℚ`,
`c₁(M_m, b) ∈ ℚ` iff `S = 1 ∧ (B = 0 ∨ B = 1/2)`. -/
theorem all_m_galois_elimination (m : Int) (hm : 1 ≤ m) (B S beta : Rat) :
    (∃ q : Rat, c1_Mm_wick (m : Rat) B S beta = K4.ofRat q) ↔
      S = 1 ∧ (B = 0 ∨ B = 1 / 2) := by
  have hm_ne : (m : Rat) ≠ 0 := by
    have : (1 : Rat) ≤ (m : Rat) := Rat.intCast_le_intCast.mpr hm
    grind
  rw [c1_Mm_rat_iff (m : Rat) B S beta hm_ne]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hS : S = 1
    · refine ⟨hS, ?_⟩
      subst hS
      dsimp only [a2_Mm] at h2
      have hB : B * (2 * B - 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp hB with hB0 | hBhalf
      · exact Or.inl hB0
      · exact Or.inr (by grind)
    · exfalso
      obtain ⟨hB, hbeta⟩ := Mm_eliminate_B_beta (m : Rat) B S beta hm_ne hS h1 h3
      rw [hB, hbeta, Mm_a2_subst (m : Rat) S hm_ne] at h2
      have hden : 160 * ((m : Rat) * (m : Rat)) ≠ 0 := by grind
      have hrem : (1443 * (m : Rat) * (m : Rat) - 380 * (m : Rat) + 25) * (S * S) - 3 * ((m : Rat) * (m : Rat)) = 0 := by
        grind
      exact pell481_no_m_pos hm S hrem
  · rintro ⟨rfl, rfl | rfl⟩
    · refine ⟨?_, ?_, ?_⟩ <;> dsimp only [a1_Mm, a2_Mm, a3_Mm] <;> grind
    · refine ⟨?_, ?_, ?_⟩ <;> dsimp only [a1_Mm, a2_Mm, a3_Mm] <;> grind

/-- **Theorem (`all_odd_m_galois_elimination`):** For EVERY odd integer `m = 2k + 1 ≥ 1` and ALL `B, S, β ∈ ℚ`,
`c₁(M_m, b) ∈ ℚ` iff `S = 1 ∧ (B = 0 ∨ B = 1/2)`, with exact radial values
`c₁ = -1/24 - 1/40 + β²/(16m)` (`B = 0`) and `c₁ = -1/24 + 1/40 + β²/(16m)` (`B = 1/2`). -/
theorem all_odd_m_galois_elimination (k : Nat) (B S beta : Rat) :
    let m : Int := 2 * (k : Int) + 1
    ((∃ q : Rat, c1_Mm_wick (m : Rat) B S beta = K4.ofRat q) ↔
      S = 1 ∧ (B = 0 ∨ B = 1 / 2)) ∧
    a0_Mm (m : Rat) 0 1 beta = -(1 / 24) - 1 / 40 + beta * beta / (16 * (m : Rat)) ∧
    a0_Mm (m : Rat) (1 / 2) 1 beta = -(1 / 24) + 1 / 40 + beta * beta / (16 * (m : Rat)) := by
  intro m
  have hm : 1 ≤ m := by dsimp only [m]; omega
  have hm_ne : (m : Rat) ≠ 0 := by
    have : (1 : Rat) ≤ (m : Rat) := Rat.intCast_le_intCast.mpr hm
    grind
  refine ⟨all_m_galois_elimination m hm B S beta, ?_, ?_⟩
  · dsimp only [a0_Mm]; grind
  · dsimp only [a0_Mm]; grind

/-! ## Section 3: Universal Weak-Nahm Galois Elimination (`D_{a,v}((2))` and `N_p`) -/

section WeakNahmGalois

/-! ### Embedding `ℚ` and `K2 = ℚ[z₁]/(z₁² + z₁ - 1)` into any Characteristic-0 Field `L` -/

attribute [local instance] Lean.Grind.Ring.intCast Lean.Grind.Semiring.natCast

def ofRatL (L : Type u) [Lean.Grind.Field L] (q : Rat) : L :=
  (q.num : L) / ((q.den : Int) : L)

private theorem natCastL_ne_zero {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {n : Nat} (hn : n ≠ 0) : ((n : Int) : L) ≠ 0 := by
  rw [Lean.Grind.Ring.intCast_natCast]
  exact Lean.Grind.Field.natCast_ne_zero hn

private theorem ofNatL_ne_zero {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (n : Nat) (hn : n ≠ 0) : (OfNat.ofNat n : L) ≠ 0 := by
  rw [Lean.Grind.Semiring.ofNat_eq_natCast]
  exact Lean.Grind.Field.natCast_ne_zero hn

private theorem rat_eq_num_div_den_aux (x : Rat) : (x.num : Rat) = x * (x.den : Rat) := by
  have hdx : (x.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp x.den_nz
  have hx : (x.num : Rat) / (x.den : Rat) = x := by
    rw [← Rat.intCast_natCast x.den, ← Rat.divInt_eq_div, Rat.num_divInt_den]
  exact (Rat.div_mul_cancel hdx).symm.trans (congrArg (· * (x.den : Rat)) hx)

private theorem ofRatL_eq_int_div {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (x : Rat) (n : Int) (d : Nat) (hd : d ≠ 0)
    (h : x * (d : Rat) = (n : Rat)) :
    ofRatL L x = (n : L) / ((d : Int) : L) := by
  have hxq := rat_eq_num_div_den_aux x
  have hZ_rat : ((x.num * (d : Int) : Int) : Rat) = ((n * (x.den : Int) : Int) : Rat) := by
    push_cast
    calc (x.num : Rat) * (d : Rat) = x * (x.den : Rat) * (d : Rat) := by rw [hxq]
      _ = (x * (d : Rat)) * (x.den : Rat) := by grind
      _ = (n : Rat) * (x.den : Rat) := by rw [h]
  have hZ : x.num * (d : Int) = n * (x.den : Int) := Rat.intCast_inj.mp hZ_rat
  have hL : (x.num : L) * ((d : Int) : L) = (n : L) * ((x.den : Int) : L) := by
    calc (x.num : L) * ((d : Int) : L)
        = ((x.num * (d : Int) : Int) : L) := (Lean.Grind.Ring.intCast_mul _ _).symm
      _ = ((n * (x.den : Int) : Int) : L) := by rw [hZ]
      _ = (n : L) * ((x.den : Int) : L) := Lean.Grind.Ring.intCast_mul _ _
  have hxd0 : ((x.den : Int) : L) ≠ 0 := natCastL_ne_zero x.den_nz
  have hd0 : ((d : Int) : L) ≠ 0 := natCastL_ne_zero hd
  dsimp only [ofRatL]
  grind

theorem ofRatL_zero (L : Type u) [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] :
    ofRatL L 0 = 0 := by
  dsimp only [ofRatL]
  change ((0 : Int) : L) / ((1 : Int) : L) = 0
  rw [Lean.Grind.Ring.intCast_zero, Lean.Grind.Ring.intCast_one]
  grind

theorem ofRatL_one (L : Type u) [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] :
    ofRatL L 1 = 1 := by
  dsimp only [ofRatL]
  change ((1 : Int) : L) / ((1 : Int) : L) = 1
  rw [Lean.Grind.Ring.intCast_one]
  grind

theorem ofRatL_int (L : Type u) [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (i : Int) :
    ofRatL L (i : Rat) = (i : L) := by
  have h := ofRatL_eq_int_div (L := L) (i : Rat) i 1 (by omega) (by grind)
  rw [h, Int.natCast_one, Lean.Grind.Ring.intCast_one]
  grind

theorem ofRatL_nat (L : Type u) [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (n : Nat) :
    ofRatL L (n : Rat) = (n : L) := by
  rw [← Rat.intCast_natCast n, ofRatL_int L (n : Int), Lean.Grind.Ring.intCast_natCast]

theorem ofRatL_ofNat (L : Type u) [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (n : Nat) :
    ofRatL L (no_index (OfNat.ofNat n)) = no_index (OfNat.ofNat n) := by
  have hQ : (OfNat.ofNat n : Rat) = ((n : Nat) : Rat) := rfl
  rw [hQ, ofRatL_nat, ← Lean.Grind.Semiring.ofNat_eq_natCast]

theorem ofRatL_add {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (x y : Rat) :
    ofRatL L (x + y) = ofRatL L x + ofRatL L y := by
  have hden : x.den * y.den ≠ 0 := Nat.mul_ne_zero x.den_nz y.den_nz
  have hq : (x + y) * ((x.den * y.den : Nat) : Rat) = ((x.num * (y.den : Int) + y.num * (x.den : Int) : Int) : Rat) := by
    push_cast
    rw [rat_eq_num_div_den_aux x, rat_eq_num_div_den_aux y]
    grind
  have hL := ofRatL_eq_int_div (L := L) (x + y) (x.num * y.den + y.num * x.den) (x.den * y.den) hden hq
  rw [hL, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_mul]
  have hx0 : ((x.den : Int) : L) ≠ 0 := natCastL_ne_zero x.den_nz
  have hy0 : ((y.den : Int) : L) ≠ 0 := natCastL_ne_zero y.den_nz
  have hm0 : ((↑(x.den * y.den) : Int) : L) = ((x.den : Int) : L) * ((y.den : Int) : L) := by
    rw [Int.natCast_mul, Lean.Grind.Ring.intCast_mul]
  rw [hm0]
  dsimp only [ofRatL]
  grind

theorem ofRatL_neg {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (x : Rat) :
    ofRatL L (-x) = -ofRatL L x := by
  have hq : (-x) * (x.den : Rat) = ((-x.num : Int) : Rat) := by
    push_cast; rw [Rat.neg_mul, ← rat_eq_num_div_den_aux x]
  have hL := ofRatL_eq_int_div (L := L) (-x) (-x.num) x.den x.den_nz hq
  rw [hL, Lean.Grind.Ring.intCast_neg]
  have hx0 : ((x.den : Int) : L) ≠ 0 := natCastL_ne_zero x.den_nz
  dsimp only [ofRatL]
  grind

theorem ofRatL_sub {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (x y : Rat) :
    ofRatL L (x - y) = ofRatL L x - ofRatL L y := by
  rw [Rat.sub_eq_add_neg, ofRatL_add, ofRatL_neg]
  grind

theorem ofRatL_mul {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (x y : Rat) :
    ofRatL L (x * y) = ofRatL L x * ofRatL L y := by
  have hden : x.den * y.den ≠ 0 := Nat.mul_ne_zero x.den_nz y.den_nz
  have hq : (x * y) * ((x.den * y.den : Nat) : Rat) = ((x.num * y.num : Int) : Rat) := by
    push_cast
    rw [rat_eq_num_div_den_aux x, rat_eq_num_div_den_aux y]
    grind
  have hL := ofRatL_eq_int_div (L := L) (x * y) (x.num * y.num) (x.den * y.den) hden hq
  rw [hL, Lean.Grind.Ring.intCast_mul]
  have hx0 : ((x.den : Int) : L) ≠ 0 := natCastL_ne_zero x.den_nz
  have hy0 : ((y.den : Int) : L) ≠ 0 := natCastL_ne_zero y.den_nz
  have hm0 : ((↑(x.den * y.den) : Int) : L) = ((x.den : Int) : L) * ((y.den : Int) : L) := by
    rw [Int.natCast_mul, Lean.Grind.Ring.intCast_mul]
  rw [hm0]
  dsimp only [ofRatL]
  grind

theorem ofRatL_inv {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (x : Rat) :
    ofRatL L x⁻¹ = (ofRatL L x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp [ofRatL_zero, Lean.Grind.Field.inv_zero]
  · have hmul : ofRatL L x * ofRatL L x⁻¹ = 1 := by
      rw [← ofRatL_mul, Rat.mul_inv_cancel x hx, ofRatL_one]
    have hl0 : ofRatL L x ≠ 0 := by
      intro h0; rw [h0] at hmul; grind
    grind

theorem ofRatL_div {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (x y : Rat) :
    ofRatL L (x / y) = ofRatL L x / ofRatL L y := by
  rw [Rat.div_def, ofRatL_mul, ofRatL_inv]
  grind

theorem ofRatL_inj {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] {x y : Rat} :
    ofRatL L x = ofRatL L y ↔ x = y := by
  constructor
  · intro h
    have h0 : ofRatL L (x - y) = 0 := by rw [ofRatL_sub, h]; grind
    dsimp only [ofRatL] at h0
    have hd : (((x - y).den : Int) : L) ≠ 0 := natCastL_ne_zero (x - y).den_nz
    have hnumL : ((x - y).num : L) = 0 := by
      calc ((x - y).num : L) = ((x - y).num : L) / (((x - y).den : Int) : L) * (((x - y).den : Int) : L) := by grind
        _ = 0 * (((x - y).den : Int) : L) := by rw [h0]
        _ = 0 := by grind
    have hnum0 : (x - y).num = 0 := by
      have := (Lean.Grind.IsCharP.intCast_eq_zero_iff (α := L) 0 (x - y).num).mp hnumL
      omega
    have hxy : x - y = 0 := by
      have hq := rat_eq_num_div_den_aux (x - y)
      rw [hnum0] at hq
      have hdx : ((x - y).den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp (x - y).den_nz
      grind
    grind
  · intro h; subst h; rfl

def embedK2 {L : Type u} [Lean.Grind.Field L] (z1 : L) (x : K2) : L :=
  ofRatL L x.c0 + ofRatL L x.c1 * z1

theorem embedK2_ofRat {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (z1 : L) (q : Rat) : embedK2 z1 (K2.ofRat q) = ofRatL L q := by
  dsimp only [embedK2, K2.ofRat]
  rw [ofRatL_zero]
  grind

theorem embedK2_zero {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (z1 : L) :
    embedK2 z1 0 = 0 := by
  rw [K2.zero_def]; change embedK2 z1 (K2.ofRat 0) = 0
  rw [embedK2_ofRat, ofRatL_zero]

theorem embedK2_one {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (z1 : L) :
    embedK2 z1 1 = 1 := by
  rw [K2.one_def]; change embedK2 z1 (K2.ofRat 1) = 1
  rw [embedK2_ofRat, ofRatL_one]

theorem embedK2_z1 {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0] (z1 : L) :
    embedK2 z1 K2.z1 = z1 := by
  dsimp only [embedK2, K2.z1]
  rw [ofRatL_zero, ofRatL_one]
  grind

theorem embedK2_add {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (z1 : L) (x y : K2) : embedK2 z1 (x + y) = embedK2 z1 x + embedK2 z1 y := by
  rw [K2.add_def]
  dsimp only [embedK2, K2.add]
  rw [ofRatL_add, ofRatL_add]
  grind

theorem embedK2_neg {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (z1 : L) (x : K2) : embedK2 z1 (-x) = -embedK2 z1 x := by
  rw [K2.neg_def]
  dsimp only [embedK2, K2.neg]
  rw [ofRatL_neg, ofRatL_neg]
  grind

theorem embedK2_sub {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (z1 : L) (x y : K2) : embedK2 z1 (x - y) = embedK2 z1 x - embedK2 z1 y := by
  rw [K2.sub_def]
  dsimp only [embedK2, K2.sub]
  rw [ofRatL_sub, ofRatL_sub]
  grind

theorem embedK2_mul {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {z1 : L} (hz : z1 ^ 2 + z1 - 1 = 0) (x y : K2) :
    embedK2 z1 (x * y) = embedK2 z1 x * embedK2 z1 y := by
  rw [K2.mul_def]
  dsimp only [embedK2, K2.mul]
  rw [ofRatL_add, ofRatL_mul, ofRatL_mul, ofRatL_sub, ofRatL_add, ofRatL_mul, ofRatL_mul, ofRatL_mul]
  grind

theorem embedK2_pow {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {z1 : L} (hz : z1 ^ 2 + z1 - 1 = 0) (x : K2) (n : Nat) :
    embedK2 z1 (x ^ n) = (embedK2 z1 x) ^ n := by
  induction n with
  | zero => rw [K2.pow_zero_def, embedK2_one, Lean.Grind.Semiring.pow_zero]
  | succ n ih =>
    rw [K2.pow_succ_def, embedK2_mul hz, ih, Lean.Grind.Semiring.pow_succ]

theorem embedK2_inv {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {z1 : L} (hz : z1 ^ 2 + z1 - 1 = 0) (x : K2) :
    embedK2 z1 x⁻¹ = (embedK2 z1 x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx; rw [K2.inv_zero, embedK2_zero]; grind
  · have hmul : embedK2 z1 x * embedK2 z1 x⁻¹ = 1 := by
      rw [← embedK2_mul hz, K2.mul_inv_cancel hx, embedK2_one]
    have hne : embedK2 z1 x ≠ 0 := by intro h0; rw [h0] at hmul; grind
    grind

theorem embedK2_zpow {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {z1 : L} (hz : z1 ^ 2 + z1 - 1 = 0) (x : K2) (n : Int) :
    embedK2 z1 (x ^ n) = (embedK2 z1 x) ^ n := by
  cases n with
  | ofNat n =>
    change embedK2 z1 (x ^ n) = (embedK2 z1 x) ^ (n : Int)
    rw [embedK2_pow hz, Lean.Grind.Field.zpow_natCast]
  | negSucc n =>
    change embedK2 z1 (x ^ (n + 1))⁻¹ = (embedK2 z1 x) ^ (Int.negSucc n)
    rw [Int.negSucc_eq, Lean.Grind.Field.zpow_neg, ← Int.natCast_add_one,
        Lean.Grind.Field.zpow_natCast, embedK2_inv hz, embedK2_pow hz]

theorem embedK2_inj {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {z1 : L} (hz : z1 ^ 2 + z1 - 1 = 0) {x y : K2} :
    embedK2 z1 x = embedK2 z1 y ↔ x = y := by
  constructor
  · intro h
    have h0 : embedK2 z1 (x - y) = 0 := by rw [embedK2_sub, h]; grind
    dsimp only [embedK2] at h0
    by_cases hc1 : (x - y).c1 = 0
    · rw [hc1, ofRatL_zero] at h0
      have hc0L : ofRatL L (x - y).c0 = 0 := by grind
      have hc0 : (x - y).c0 = 0 := (ofRatL_inj).mp (hc0L.trans (ofRatL_zero L).symm)
      have hxy : x - y = 0 := by rw [K2.zero_def]; ext <;> dsimp only [K2.zero] <;> assumption
      grind
    · exfalso
      have hc1L : ofRatL L (x - y).c1 ≠ 0 := fun hL => hc1 ((ofRatL_inj).mp (hL.trans (ofRatL_zero L).symm))
      let q : Rat := -((x - y).c0) / (x - y).c1
      have hqL : z1 = ofRatL L q := by
        dsimp only [q]
        rw [ofRatL_div, ofRatL_neg]
        grind
      have hq2 : ofRatL L (q * q + q - 1) = 0 := by
        rw [ofRatL_sub, ofRatL_add, ofRatL_mul, ofRatL_one, ← hqL]
        grind
      have hq0 : q * q + q - 1 = 0 := (ofRatL_inj).mp (hq2.trans (ofRatL_zero L).symm)
      have h5 : (2 * q + 1) * (2 * q + 1) = 5 * ((1 : Rat) * 1) := by grind
      obtain ⟨_, h10⟩ := rat_sq_eq_five_mul_sq h5
      grind
  · intro h; subst h; rfl

/-! ### Field Power Helpers (`field_mul_zpow`, `field_zpow_mul`) -/

private theorem field_mul_pow {L : Type u} [Lean.Grind.Field L] (x y : L) (n : Nat) :
    (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ, ih, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]
    grind

private theorem field_mul_zpow {L : Type u} [Lean.Grind.Field L] (x y : L) (n : Int) :
    (x * y) ^ n = x ^ n * y ^ n := by
  cases n with
  | ofNat n =>
    change (x * y) ^ (n : Int) = x ^ (n : Int) * y ^ (n : Int)
    rw [Lean.Grind.Field.zpow_natCast, Lean.Grind.Field.zpow_natCast, Lean.Grind.Field.zpow_natCast]
    exact field_mul_pow x y n
  | negSucc n =>
    rw [Int.negSucc_eq, Lean.Grind.Field.zpow_neg, Lean.Grind.Field.zpow_neg, Lean.Grind.Field.zpow_neg,
        ← Int.natCast_add_one, Lean.Grind.Field.zpow_natCast, Lean.Grind.Field.zpow_natCast,
        Lean.Grind.Field.zpow_natCast, field_mul_pow, Lean.Grind.Field.inv_mul]

private theorem field_zpow_mul {L : Type u} [Lean.Grind.Field L]
    {x : L} (hx : x ≠ 0) (a b : Int) : (x ^ a) ^ b = x ^ (a * b) := by
  have hzpow_mul_nat : ∀ n : Nat, (x ^ a) ^ n = x ^ (a * (n : Int)) := fun n => by
    induction n with
    | zero =>
      rw [Lean.Grind.Semiring.pow_zero, Int.ofNat_zero, Int.mul_zero, Lean.Grind.Field.zpow_zero]
    | succ n ihn =>
      rw [Lean.Grind.Semiring.pow_succ, ihn, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one,
          Lean.Grind.Field.zpow_add hx]
  cases b with
  | ofNat n =>
    change (x ^ a) ^ (n : Int) = x ^ (a * (n : Int))
    rw [Lean.Grind.Field.zpow_natCast]
    exact hzpow_mul_nat n
  | negSucc n =>
    rw [Int.negSucc_eq, Lean.Grind.Field.zpow_neg, ← Int.natCast_add_one,
        Lean.Grind.Field.zpow_natCast, hzpow_mul_nat (n + 1), ← Lean.Grind.Field.zpow_neg,
        ← Int.mul_neg]

/-! ### Self-Contained Proof of `{1, ρ, ρ²}` Linear Independence over `K2` for ALL `p ≥ 3` -/

@[ext]
private structure KM where
  u : K2
  v : K2
  deriving DecidableEq

private def KM.mul (b γ : K2) (x y : KM) : KM :=
  ⟨x.u * y.u - x.v * y.v * γ, x.u * y.v + x.v * y.u - x.v * y.v * b⟩

private def KM.pow (b γ : K2) (x : KM) : Nat → KM
  | 0 => ⟨1, 0⟩
  | n + 1 => KM.mul b γ (KM.pow b γ x n) x

private def KM.conj (b : K2) (x : KM) : KM :=
  ⟨x.u - x.v * b, -x.v⟩

private def KM.norm (b γ : K2) (x : KM) : K2 :=
  x.u * x.u - x.u * x.v * b + x.v * x.v * γ

private theorem KM.mul_conj (b γ : K2) (x : KM) :
    KM.mul b γ x (KM.conj b x) = ⟨KM.norm b γ x, 0⟩ := by
  dsimp only [KM.mul, KM.conj, KM.norm]
  ext <;> simp only [K2.sub_def, K2.add_def, K2.mul_def, K2.neg_def, K2.zero_def,
    K2.sub, K2.add, K2.mul, K2.neg] <;> grind

private theorem KM.conj_mul (b γ : K2) (x y : KM) :
    KM.conj b (KM.mul b γ x y) = KM.mul b γ (KM.conj b x) (KM.conj b y) := by
  dsimp only [KM.mul, KM.conj]
  ext <;> simp only [K2.sub_def, K2.add_def, K2.mul_def, K2.neg_def,
    K2.sub, K2.add, K2.mul, K2.neg] <;> grind

private theorem KM.norm_mul (b γ : K2) (x y : KM) :
    KM.norm b γ (KM.mul b γ x y) = KM.norm b γ x * KM.norm b γ y := by
  dsimp only [KM.norm, KM.mul]
  ext <;> simp only [K2.sub_def, K2.add_def, K2.mul_def,
    K2.sub, K2.add, K2.mul] <;> grind

private theorem KM.norm_pow (b γ : K2) (x : KM) (n : Nat) :
    KM.norm b γ (KM.pow b γ x n) = (KM.norm b γ x) ^ n := by
  induction n with
  | zero => dsimp only [KM.pow, KM.norm]; grind
  | succ n ih =>
    dsimp only [KM.pow]
    rw [KM.norm_mul, ih]
    rfl

private def KM.eval {L : Type u} [Lean.Grind.Field L] (z1 rho : L) (x : KM) : L :=
  embedK2 z1 x.u + embedK2 z1 x.v * rho

private theorem KM.eval_mul {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {z1 rho : L} (hz : z1 ^ 2 + z1 - 1 = 0) {b γ : K2}
    (hquad : rho * rho + embedK2 z1 b * rho + embedK2 z1 γ = 0) (x y : KM) :
    KM.eval z1 rho (KM.mul b γ x y) = KM.eval z1 rho x * KM.eval z1 rho y := by
  dsimp only [KM.eval, KM.mul]
  rw [embedK2_sub, embedK2_mul hz, embedK2_mul hz, embedK2_mul hz,
      embedK2_sub, embedK2_add, embedK2_mul hz, embedK2_mul hz, embedK2_mul hz, embedK2_mul hz]
  grind

private theorem KM.eval_pow {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {z1 rho : L} (hz : z1 ^ 2 + z1 - 1 = 0) {b γ : K2}
    (hquad : rho * rho + embedK2 z1 b * rho + embedK2 z1 γ = 0) (x : KM) (n : Nat) :
    KM.eval z1 rho (KM.pow b γ x n) = (KM.eval z1 rho x) ^ n := by
  induction n with
  | zero =>
    dsimp only [KM.pow, KM.eval]
    rw [embedK2_one, embedK2_zero, Lean.Grind.Semiring.pow_zero]
    grind
  | succ n ih =>
    dsimp only [KM.pow]
    rw [KM.eval_mul hz hquad, ih, Lean.Grind.Semiring.pow_succ]

private def natXgcd (a b : Nat) : Int × Int :=
  if b = 0 then (1, 0)
  else
    let res := natXgcd b (a % b)
    (res.2, res.1 - ((a / b : Nat) : Int) * res.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹_›)

private theorem natXgcd_spec (a b : Nat) :
    (a : Int) * (natXgcd a b).1 + (b : Int) * (natXgcd a b).2 = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    unfold natXgcd
    split
    · next h0 => subst h0; simp [Nat.gcd_zero_right]
    · next hne =>
      have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hne)
      have hih := ih (a % b) hlt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a % b) b]
      have hdiv_nat : (a / b) * b + a % b = a := by
        rw [Nat.mul_comm (a / b) b, Nat.div_add_mod]
      have hdiv : (a : Int) = ((a / b : Nat) : Int) * (b : Int) + ((a % b : Nat) : Int) := by
        have hc := congrArg (fun k : Nat => (k : Int)) hdiv_nat
        rw [Int.natCast_add, Int.natCast_mul] at hc
        exact hc.symm
      rw [hgcd, ← hih]
      dsimp only
      calc (a : Int) * (natXgcd b (a % b)).2 +
              (b : Int) * ((natXgcd b (a % b)).1 - ((a / b : Nat) : Int) * (natXgcd b (a % b)).2)
          = (((a / b : Nat) : Int) * (b : Int) + ((a % b : Nat) : Int)) * (natXgcd b (a % b)).2 +
              (b : Int) * ((natXgcd b (a % b)).1 - ((a / b : Nat) : Int) * (natXgcd b (a % b)).2) := by rw [← hdiv]
        _ = (b : Int) * (natXgcd b (a % b)).1 + ((a % b : Nat) : Int) * (natXgcd b (a % b)).2 := by grind

private theorem int_bezout_of_coprime {r : Int} {p : Nat} (hcop : Nat.Coprime r.natAbs p) :
    ∃ x y : Int, x * r + y * (p : Int) = 1 := by
  have hxg := natXgcd_spec r.natAbs p
  rw [hcop] at hxg
  rcases Int.natAbs_eq r with hr | hr
  · refine ⟨(natXgcd r.natAbs p).1, (natXgcd r.natAbs p).2, ?_⟩
    rw [← hr] at hxg
    grind
  · refine ⟨-(natXgcd r.natAbs p).1, (natXgcd r.natAbs p).2, ?_⟩
    have hna : (r.natAbs : Int) = -r := by omega
    rw [hna] at hxg
    grind

private theorem k2_norm_neg (x : K2) : (-x).norm = x.norm := by
  rw [K2.neg_def]; dsimp only [K2.neg, K2.norm]; grind

private theorem k2_norm_pow (x : K2) (n : Nat) : (x ^ n).norm = x.norm ^ n := by
  induction n with
  | zero => rw [K2.pow_zero_def, K2.one_def]; dsimp only [K2.one, K2.norm]; grind
  | succ n ih =>
    rw [K2.pow_succ_def, K2.norm_mul, ih, Lean.Grind.Semiring.pow_succ]

private theorem k2_norm_zpow_z1 (r : Int) :
    (K2.z1 ^ r).norm = if r % 2 = 0 then 1 else -1 := by
  have hz1_ne : K2.z1 ≠ 0 := by
    intro h; rw [K2.zero_def] at h; have := congrArg K2.c1 h; dsimp only [K2.z1, K2.zero] at this; grind
  have hpow_nat : ∀ n : Nat, (K2.z1 ^ n).norm = if n % 2 = 0 then 1 else -1 := by
    intro n
    induction n with
    | zero => rw [K2.pow_zero_def, K2.one_def]; dsimp only [K2.one, K2.norm]; simp; grind
    | succ n ih =>
      rw [K2.pow_succ_def, K2.norm_mul, K2.norm_z1, ih]
      by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 = 1 := by omega
        rw [ite_eq_left hn, ite_eq_right (by omega : (n + 1) % 2 ≠ 0)]; grind
      · have hn1 : (n + 1) % 2 = 0 := by omega
        rw [ite_eq_right hn, ite_eq_left hn1]; grind
  cases r with
  | ofNat n =>
    change (K2.z1 ^ n).norm = if (n : Int) % 2 = 0 then 1 else -1
    rw [hpow_nat n]
    have hm : ((n : Int) % 2 = 0) ↔ (n % 2 = 0) := by omega
    by_cases h : n % 2 = 0
    · have hi : (n : Int) % 2 = 0 := hm.mpr h
      rw [ite_eq_left h, ite_eq_left hi]
    · have hi : (n : Int) % 2 ≠ 0 := fun h0 => h (hm.mp h0)
      rw [ite_eq_right h, ite_eq_right hi]
  | negSucc n =>
    change ((K2.z1 ^ (n + 1))⁻¹).norm = if Int.negSucc n % 2 = 0 then 1 else -1
    have hp_ne : K2.z1 ^ (n + 1) ≠ 0 := fun h => hz1_ne (Lean.Grind.Field.of_pow_eq_zero _ _ h)
    have hmul : (K2.z1 ^ (n + 1)).norm * ((K2.z1 ^ (n + 1))⁻¹).norm = 1 := by
      rw [← K2.norm_mul, K2.mul_inv_cancel hp_ne, K2.one_def]
      dsimp only [K2.one, K2.norm]
      grind
    rw [hpow_nat (n + 1)] at hmul
    by_cases h : (n + 1) % 2 = 0
    · have hi : Int.negSucc n % 2 = 0 := by omega
      rw [ite_eq_left h] at hmul
      rw [ite_eq_left hi]
      grind
    · have hi : Int.negSucc n % 2 ≠ 0 := by omega
      rw [ite_eq_right h] at hmul
      rw [ite_eq_right hi]
      grind

private theorem no_k2_even_pow_odd_z1 {m : Nat} {r : Int} (hr : r % 2 ≠ 0) (x : K2) :
    x ^ (2 * m) ≠ K2.z1 ^ r ∧ x ^ (2 * m) ≠ -(K2.z1 ^ r) := by
  have hsq : x ^ (2 * m) = (x ^ m) ^ 2 := by
    calc x ^ (2 * m) = x ^ (m + m) := by rw [Nat.two_mul]
      _ = x ^ m * x ^ m := Lean.Grind.Semiring.pow_add x m m
      _ = (x ^ m) ^ 2 := by
        rw [K2.pow_succ_def, K2.pow_succ_def, K2.pow_zero_def]
        grind
  have hn_nn : 0 ≤ (x ^ (2 * m)).norm := by
    rw [hsq, K2.pow_succ_def, K2.pow_succ_def, K2.pow_zero_def, K2.norm_mul, K2.norm_mul]
    have : (1 : K2).norm = 1 := by rw [K2.one_def]; dsimp only [K2.one, K2.norm]; grind
    rw [this]
    have := Mat3.rat_sq_nonneg (x ^ m).norm
    grind
  have hnz : (K2.z1 ^ r).norm = -1 := by rw [k2_norm_zpow_z1, ite_eq_right hr]
  refine ⟨?_, ?_⟩
  · intro h; rw [h, hnz] at hn_nn; grind
  · intro h; rw [h, k2_norm_neg, hnz] at hn_nn; grind

private theorem rat_pow_ge_one_of_gt_one {u : Rat} (hu : 1 < u) : ∀ n : Nat, 1 ≤ n → 1 < u ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]; grind
    · have ih' := ih (by omega)
      have h1 : 1 * u < (u ^ k) * u := Rat.mul_lt_mul_of_pos_right ih' (by grind)
      rw [Lean.Grind.Semiring.pow_succ]
      grind

private theorem rat_pow_lt_one_of_lt_one {u : Rat} (h0 : 0 ≤ u) (h1 : u < 1) :
    ∀ n : Nat, 1 ≤ n → u ^ n < 1 := by
  intro n hn
  have hpnn : ∀ j : Nat, 0 ≤ u ^ j := fun j => by
    induction j with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; grind
    | succ j ihj => rw [Lean.Grind.Semiring.pow_succ]; exact Rat.mul_nonneg ihj h0
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]; grind
    · have ih' := ih (by omega)
      have hsq : u ^ k * u ≤ u ^ k * 1 := Rat.mul_le_mul_of_nonneg_left (by grind) (hpnn k)
      rw [Lean.Grind.Semiring.pow_succ]
      grind

private theorem rat_neg_pow_odd (u : Rat) : ∀ n : Nat, n % 2 = 1 → (-u) ^ n = -(u ^ n) := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · omega
    · rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]; grind
    · have ihk := ih k (by omega) (by omega)
      rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, ihk,
          Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]
      grind

private theorem rat_pow_nonneg {u : Rat} (hu : 0 ≤ u) (n : Nat) : 0 ≤ u ^ n := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; grind
  | succ k ihk => rw [Lean.Grind.Semiring.pow_succ]; exact Rat.mul_nonneg ihk hu

private theorem rat_odd_pow_eq_neg_one {q : Nat} (hq : q % 2 = 1) {u : Rat}
    (hu : u ^ q = -1) : u = -1 := by
  have hq1 : 1 ≤ q := by omega
  by_cases heq : u = -1
  · exact heq
  · exfalso
    by_cases hlt : u < -1
    · have hpow := rat_pow_ge_one_of_gt_one (by grind : 1 < -u) q hq1
      rw [rat_neg_pow_odd u q hq, hu] at hpow
      grind
    · by_cases h0 : u ≤ 0
      · have hpow := rat_pow_lt_one_of_lt_one (by grind : 0 ≤ -u) (by grind : -u < 1) q hq1
        rw [rat_neg_pow_odd u q hq, hu] at hpow
        grind
      · have hpnn : 0 ≤ u ^ q := rat_pow_nonneg (by grind : 0 ≤ u) q
        rw [hu] at hpnn
        grind

private theorem k2_cayley_hamilton (x : K2) :
    x ^ 2 = K2.ofRat x.trace * x - K2.ofRat x.norm := by
  rw [K2.pow_succ_def, K2.pow_succ_def, K2.pow_zero_def, K2.sub_def, K2.mul_def, K2.mul_def, K2.mul_def, K2.one_def]
  ext <;> dsimp only [K2.sub, K2.mul, K2.one, K2.ofRat, K2.trace, K2.norm] <;> grind

private theorem k2_trace_add (x y : K2) : (x + y).trace = x.trace + y.trace := by
  rw [K2.add_def]; dsimp only [K2.add, K2.trace]; grind

private theorem k2_trace_smul (q : Rat) (x : K2) : (K2.ofRat q * x).trace = q * x.trace := by
  rw [K2.mul_def]; dsimp only [K2.mul, K2.ofRat, K2.trace]; grind

private def lucasRat (t : Rat) : Nat → Rat
  | 0 => 2
  | 1 => t
  | n + 2 => t * lucasRat t (n + 1) + lucasRat t n

private theorem k2_pow_trace_eq_lucas {β : K2} (hnorm : β.norm = -1) :
    ∀ n : Nat, (β ^ n).trace = lucasRat β.trace n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · dsimp only [lucasRat]; rw [K2.pow_zero_def, K2.one_def]; dsimp only [K2.one, K2.trace]; grind
    · dsimp only [lucasRat]; rw [K2.pow_succ_def, K2.pow_zero_def, Lean.Grind.Semiring.one_mul]
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hsq : β ^ 2 = K2.ofRat β.trace * β + 1 := by
        have ch := k2_cayley_hamilton β
        rw [hnorm] at ch
        rw [ch, K2.sub_def, K2.add_def, K2.one_def]
        ext <;> dsimp only [K2.sub, K2.add, K2.one, K2.ofRat] <;> grind
      have hstep : β ^ (k + 2) = K2.ofRat β.trace * (β ^ (k + 1)) + β ^ k := by
        calc β ^ (k + 2) = β ^ k * β ^ 2 := Lean.Grind.Semiring.pow_add β k 2
          _ = β ^ k * (K2.ofRat β.trace * β + 1) := by rw [hsq]
          _ = K2.ofRat β.trace * (β ^ k * β) + β ^ k := by grind
          _ = K2.ofRat β.trace * (β ^ (k + 1)) + β ^ k := rfl
      rw [hstep, k2_trace_add, k2_trace_smul, ih1, ih0]
      rfl

private def lucasInt (a d : Int) : Nat → Int
  | 0 => 2
  | 1 => a
  | n + 2 => a * lucasInt a d (n + 1) + d * d * lucasInt a d n

private theorem lucasRat_eq_lucasInt (t : Rat) :
    ∀ n : Nat, (t.den : Rat) ^ n * lucasRat t n = (lucasInt t.num (t.den : Int) n : Rat) := by
  have ht : (t.num : Rat) = t * (t.den : Rat) := rat_eq_num_div_den_aux t
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · dsimp only [lucasRat, lucasInt]; rw [Lean.Grind.Semiring.pow_zero]; grind
    · dsimp only [lucasRat, lucasInt]; rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero, ht]; grind
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      dsimp only [lucasRat, lucasInt]
      push_cast
      have hp1 : (t.den : Rat) ^ (k + 2) = (t.den : Rat) * (t.den : Rat) ^ (k + 1) := by
        rw [Lean.Grind.Semiring.pow_succ]; grind
      have hp : (t.den : Rat) ^ (k + 2) = (t.den : Rat) * (t.den : Rat) * (t.den : Rat) ^ k := by
        rw [hp1, Lean.Grind.Semiring.pow_succ]; grind
      have hA : (t.den : Rat) ^ (k + 2) * (t * lucasRat t (k + 1)) =
          ((t.den : Rat) * (t.den : Rat) ^ (k + 1)) * (t * lucasRat t (k + 1)) := by rw [hp1]
      have hB : (t.den : Rat) ^ (k + 2) * lucasRat t k =
          ((t.den : Rat) * (t.den : Rat) * (t.den : Rat) ^ k) * lucasRat t k := by rw [hp]
      calc (t.den : Rat) ^ (k + 2) * (t * lucasRat t (k + 1) + lucasRat t k)
          = (t.den : Rat) ^ (k + 2) * (t * lucasRat t (k + 1)) + (t.den : Rat) ^ (k + 2) * lucasRat t k :=
              Lean.Grind.Semiring.left_distrib _ _ _
        _ = ((t.den : Rat) * (t.den : Rat) ^ (k + 1)) * (t * lucasRat t (k + 1)) +
              ((t.den : Rat) * (t.den : Rat) * (t.den : Rat) ^ k) * lucasRat t k := by rw [hA, hB]
        _ = (t * (t.den : Rat)) * ((t.den : Rat) ^ (k + 1) * lucasRat t (k + 1)) +
              ((t.den : Rat) * (t.den : Rat)) * ((t.den : Rat) ^ k * lucasRat t k) := by grind
        _ = (t.num : Rat) * (lucasInt t.num (t.den : Int) (k + 1) : Rat) +
              ((t.den : Int) : Rat) * ((t.den : Int) : Rat) * (lucasInt t.num (t.den : Int) k : Rat) := by
            rw [← ht, ih1, ih0]; simp [Rat.intCast_natCast]

private theorem lucasInt_dvd_sub_pow (a d : Int) :
    ∀ n : Nat, 1 ≤ n → d ∣ lucasInt a d n - a ^ n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · omega
    · dsimp only [lucasInt]; rw [Int.pow_one, Int.sub_self]; exact Int.dvd_zero d
    · by_cases hk : k = 0
      · subst hk; dsimp only [lucasInt]; refine ⟨2 * d, by grind⟩
      · have ih1 := ih (k + 1) (by omega) (by omega)
        obtain ⟨q, hq⟩ := ih1
        dsimp only [lucasInt]
        have hstep : a * lucasInt a d (k + 1) + d * d * lucasInt a d k - a ^ (k + 2) =
            a * (lucasInt a d (k + 1) - a ^ (k + 1)) + d * d * lucasInt a d k := by
          rw [Int.pow_succ]; grind
        rw [hstep, hq]
        exact ⟨a * q + d * lucasInt a d k, by grind⟩

private theorem lucasInt_pos_ge_one {a : Int} (ha : 1 ≤ a) :
    ∀ n : Nat, 1 ≤ n → 1 ≤ lucasInt a 1 n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · omega
    · dsimp only [lucasInt]; omega
    · by_cases hk : k = 0
      · subst hk
        dsimp only [lucasInt]
        have : 1 ≤ a * a := Int.mul_le_mul ha ha (by omega) (by omega)
        omega
      · have ih1 := ih (k + 1) (by omega) (by omega)
        have ih0 := ih k (by omega) (by omega)
        dsimp only [lucasInt]
        have hprod : 1 ≤ a * lucasInt a 1 (k + 1) :=
          Int.mul_le_mul ha ih1 (by omega) (by omega)
        omega

private theorem lucasInt_succ2 (a d : Int) (n : Nat) :
    lucasInt a d (n + 2) = a * lucasInt a d (n + 1) + d * d * lucasInt a d n := rfl

private theorem lucasInt_zero_odd : ∀ k : Nat, lucasInt 0 1 (2 * k + 1) = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [heq, lucasInt_succ2, ih]
    omega

private theorem lucasInt_neg_bounds {a : Int} (ha : a ≤ -1) :
    ∀ k : Nat, 2 ≤ lucasInt a 1 (2 * k) ∧ lucasInt a 1 (2 * k + 1) ≤ -1 ∧
      (1 ≤ k → lucasInt a 1 (2 * k + 1) ≤ -4) := by
  intro k
  induction k with
  | zero =>
    dsimp only [lucasInt]
    exact ⟨by omega, by omega, fun h => by omega⟩
  | succ k ih =>
    obtain ⟨h_even, h_odd, _⟩ := ih
    have heq_even : 2 * (k + 1) = 2 * k + 2 := by omega
    have heq_odd : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have h_even_next : 3 ≤ lucasInt a 1 (2 * (k + 1)) := by
      rw [heq_even, lucasInt_succ2]
      have hna : 1 ≤ -a := by omega
      have hnl : 1 ≤ -lucasInt a 1 (2 * k + 1) := by omega
      have hpos : 1 ≤ (-a) * (-lucasInt a 1 (2 * k + 1)) :=
        Int.mul_le_mul hna hnl (by omega) (by omega)
      have hmul : a * lucasInt a 1 (2 * k + 1) = (-a) * (-lucasInt a 1 (2 * k + 1)) := by grind
      omega
    have h_odd_next : lucasInt a 1 (2 * (k + 1) + 1) ≤ -4 := by
      rw [heq_odd, lucasInt_succ2, show (2 * k + 1 + 1) = 2 * (k + 1) by omega]
      have hna : 1 ≤ -a := by omega
      have hneg : 3 ≤ (-a) * lucasInt a 1 (2 * (k + 1)) :=
        Int.mul_le_mul hna h_even_next (by omega) (by omega)
      have hmul : a * lucasInt a 1 (2 * (k + 1)) = -((-a) * lucasInt a 1 (2 * (k + 1))) := by grind
      omega
    exact ⟨by omega, by omega, fun _ => h_odd_next⟩

private theorem rat_lucas_odd_ne_neg_one {q : Nat} (hq3 : 3 ≤ q) (hq : q % 2 = 1) (t : Rat) :
    lucasRat t q ≠ -1 := by
  intro hL
  have hU_rat := lucasRat_eq_lucasInt t q
  rw [hL] at hU_rat
  have hUq_rat : ((lucasInt t.num (t.den : Int) q : Int) : Rat) = ((-((t.den : Int) ^ q) : Int) : Rat) := by
    have hpow_cast : ∀ m : Nat, ((t.den : Int) : Rat) ^ m = (t.den : Rat) ^ m := fun m => by
      induction m with
      | zero => rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]
      | succ j ihj =>
        rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, ihj, Rat.intCast_natCast]
    push_cast
    rw [← hU_rat]
    have hc : ((t.den : Rat) ^ q) = ((t.den : Rat) ^ q) := rfl
    grind
  have hUq : lucasInt t.num (t.den : Int) q = -((t.den : Int) ^ q) := Rat.intCast_inj.mp hUq_rat
  have hd_dvd_U : (t.den : Int) ∣ lucasInt t.num (t.den : Int) q := by
    obtain ⟨m, hm⟩ : ∃ m : Nat, q = m + 1 := ⟨q - 1, by omega⟩
    rw [hUq, hm, Int.pow_succ]
    exact ⟨-((t.den : Int) ^ m), by grind⟩
  have hd_dvd_pow : (t.den : Int) ∣ t.num ^ q := by
    have hsub := lucasInt_dvd_sub_pow t.num (t.den : Int) q (by omega)
    have h2 : (t.den : Int) ∣ lucasInt t.num (t.den : Int) q - (lucasInt t.num (t.den : Int) q - t.num ^ q) :=
      Int.dvd_sub hd_dvd_U hsub
    have h3 : lucasInt t.num (t.den : Int) q - (lucasInt t.num (t.den : Int) q - t.num ^ q) = t.num ^ q := by omega
    rwa [h3] at h2
  have hnat_dvd : t.den ∣ t.num.natAbs ^ q := by
    have ha : (t.num ^ q).natAbs = t.num.natAbs ^ q := Int.natAbs_pow t.num q
    rw [← ha]
    exact Int.ofNat_dvd_left.mp hd_dvd_pow
  have hcop : Nat.Coprime t.den (t.num.natAbs ^ q) := (t.reduced.symm).pow_right q
  have hden1 : t.den = 1 := Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by rw [Nat.mul_one]; exact hnat_dvd))
  rw [hden1] at hUq
  simp only [Int.natCast_one, Int.one_pow] at hUq
  rcases Int.lt_trichotomy t.num 0 with hneg | h0 | hpos
  · obtain ⟨k, hk⟩ : ∃ k : Nat, 1 ≤ k ∧ q = 2 * k + 1 := ⟨q / 2, by omega, by omega⟩
    have hbd := (lucasInt_neg_bounds (by omega : t.num ≤ -1) k).2.2 hk.1
    rw [← hk.2, hUq] at hbd
    omega
  · rw [h0] at hUq
    obtain ⟨k, hk⟩ : ∃ k : Nat, q = 2 * k + 1 := ⟨q / 2, by omega⟩
    rw [hk, lucasInt_zero_odd] at hUq
    omega
  · have hge := lucasInt_pos_ge_one (by omega : 1 ≤ t.num) q (by omega)
    omega

theorem no_k2_odd_pow_z1 {q : Nat} (hq3 : 3 ≤ q) (hq : q % 2 = 1) (β : K2) :
    β ^ q ≠ K2.z1 := by
  intro hbq
  have hnorm_pow : β.norm ^ q = -1 := by
    calc β.norm ^ q = (β ^ q).norm := (k2_norm_pow β q).symm
      _ = K2.z1.norm := by rw [hbq]
      _ = -1 := K2.norm_z1
  have hnorm : β.norm = -1 := rat_odd_pow_eq_neg_one hq hnorm_pow
  have htr : (β ^ q).trace = -1 := by
    rw [hbq]; dsimp only [K2.z1, K2.trace]; grind
  rw [k2_pow_trace_eq_lucas hnorm q] at htr
  exact rat_lucas_odd_ne_neg_one hq3 hq β.trace htr

private theorem k2_neg_pow_odd (u : K2) : ∀ k : Nat, k % 2 = 1 → (-u) ^ k = -(u ^ k) := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · rw [K2.pow_succ_def, K2.pow_zero_def]; grind
    · have ihk := ih k (by omega) (by omega)
      change (-u) ^ k * (-u) * (-u) = -(u ^ k * u * u)
      rw [ihk]
      grind

private theorem no_k2_pow_eq_z1_rpow_odd {q : Nat} (hq3 : 3 ≤ q) (hq : q % 2 = 1)
    {r : Int} (hcop : Nat.Coprime r.natAbs q) (α : K2) :
    α ^ (q : Int) ≠ K2.z1 ^ r := by
  intro h
  obtain ⟨x, y, hxy⟩ := int_bezout_of_coprime hcop
  let β : K2 := α ^ x * K2.z1 ^ y
  have hz1_ne : K2.z1 ≠ 0 := by
    intro hz; rw [K2.zero_def] at hz; have := congrArg K2.c1 hz; dsimp only [K2.z1, K2.zero] at this; grind
  have hα_ne : α ≠ 0 := by
    intro hα0; subst hα0
    obtain ⟨m, hm⟩ : ∃ m : Nat, q = m + 1 := ⟨q - 1, by omega⟩
    have h0 : (0 : K2) ^ (q : Int) = 0 := by
      rw [Lean.Grind.Field.zpow_natCast, hm, K2.pow_succ_def]; grind
    rw [h0] at h
    have hzr_ne : K2.z1 ^ r ≠ 0 := by
      cases r with
      | ofNat m =>
        change K2.z1 ^ m ≠ 0
        exact fun hz => hz1_ne (Lean.Grind.Field.of_pow_eq_zero _ _ hz)
      | negSucc m =>
        change (K2.z1 ^ (m + 1))⁻¹ ≠ 0
        intro hz
        have hinv := (Lean.Grind.Field.inv_eq_zero_iff).mp hz
        exact hz1_ne (Lean.Grind.Field.of_pow_eq_zero _ _ hinv)
    exact hzr_ne h.symm
  have hbq : β ^ q = K2.z1 := by
    calc β ^ q = β ^ (q : Int) := (Lean.Grind.Field.zpow_natCast β q).symm
      _ = (α ^ x) ^ (q : Int) * (K2.z1 ^ y) ^ (q : Int) := field_mul_zpow (α ^ x) (K2.z1 ^ y) (q : Int)
      _ = α ^ (x * (q : Int)) * K2.z1 ^ (y * (q : Int)) := by
        rw [field_zpow_mul hα_ne, field_zpow_mul hz1_ne]
      _ = (α ^ (q : Int)) ^ x * K2.z1 ^ (y * (q : Int)) := by
        rw [field_zpow_mul hα_ne, show x * (q : Int) = (q : Int) * x by grind]
      _ = (K2.z1 ^ r) ^ x * K2.z1 ^ (y * (q : Int)) := by rw [h]
      _ = K2.z1 ^ (r * x + y * (q : Int)) := by
        rw [field_zpow_mul hz1_ne, Lean.Grind.Field.zpow_add hz1_ne]
      _ = K2.z1 := by
        rw [show r * x + y * (q : Int) = 1 by grind, Lean.Grind.Field.zpow_one]
  exact no_k2_odd_pow_z1 hq3 hq β hbq

private theorem no_k2_pow_eq_z1_rpow {p : Nat} (hp : 3 ≤ p)
    {r : Int} (hcop : Nat.Coprime r.natAbs p) (α : K2) :
    α ^ p ≠ K2.z1 ^ r := by
  by_cases hodd : p % 2 = 1
  · rw [← Lean.Grind.Field.zpow_natCast α p]
    exact no_k2_pow_eq_z1_rpow_odd hp hodd hcop α
  · have heven : ∃ m : Nat, p = 2 * m := ⟨p / 2, by omega⟩
    obtain ⟨m, rfl⟩ := heven
    have hr_odd : r % 2 ≠ 0 := by
      intro hr0
      have hd2 : 2 ∣ Nat.gcd r.natAbs (2 * m) :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hr0)) ⟨m, rfl⟩
      rw [hcop] at hd2
      omega
    exact (no_k2_even_pow_odd_z1 hr_odd α).1

private theorem no_k2_pow_eq_z1_2rpow {p : Nat} (hp : 3 ≤ p)
    {r : Int} (hcop : Nat.Coprime r.natAbs p) (γ : K2) :
    γ ^ p ≠ K2.z1 ^ (2 * r) := by
  by_cases hodd : p % 2 = 1
  · have hcop2 : Nat.Coprime (2 * r).natAbs p := by
      have h2r : (2 * r).natAbs = 2 * r.natAbs := by omega
      rw [h2r]
      have hcop_2p : Nat.Coprime 2 p := by
        have hg := Nat.gcd_dvd_left 2 p
        have hgp := Nat.gcd_dvd_right 2 p
        have hle : Nat.gcd 2 p ≤ 2 := Nat.le_of_dvd (by omega) hg
        have h0 : 0 < Nat.gcd 2 p := Nat.gcd_pos_of_pos_left p (by omega)
        have hcases : Nat.gcd 2 p = 1 ∨ Nat.gcd 2 p = 2 := by omega
        rcases hcases with h1 | h2
        · exact h1
        · rw [h2] at hgp; omega
      exact hcop_2p.mul_left hcop
    rw [← Lean.Grind.Field.zpow_natCast γ p]
    exact no_k2_pow_eq_z1_rpow_odd hp hodd hcop2 γ
  · obtain ⟨k, hk⟩ : ∃ k : Nat, 2 ≤ k ∧ p = 2 * k := ⟨p / 2, by omega, by omega⟩
    rw [hk.2]
    intro hpow
    have hz1_ne : K2.z1 ≠ 0 := by
      intro hz; rw [K2.zero_def] at hz; have := congrArg K2.c1 hz; dsimp only [K2.z1, K2.zero] at this; grind
    have hsq_eq : (γ ^ k) ^ 2 = (K2.z1 ^ r) ^ 2 := by
      have lhs_eq : (γ ^ k) ^ 2 = γ ^ (2 * k) := by
        rw [Nat.two_mul, Lean.Grind.Semiring.pow_add, K2.pow_succ_def, K2.pow_succ_def, K2.pow_zero_def]
        grind
      have rhs_eq : (K2.z1 ^ r) ^ 2 = K2.z1 ^ (2 * r) := by
        rw [← Lean.Grind.Field.zpow_natCast (K2.z1 ^ r) 2, field_zpow_mul hz1_ne,
            show r * ((2 : Nat) : Int) = 2 * r by grind]
      rw [lhs_eq, rhs_eq]
      exact hpow
    have hdiff : (γ ^ k - K2.z1 ^ r) * (γ ^ k + K2.z1 ^ r) = 0 := by
      have hsub : (γ ^ k) ^ 2 - (K2.z1 ^ r) ^ 2 = 0 := by rw [hsq_eq]; grind
      calc (γ ^ k - K2.z1 ^ r) * (γ ^ k + K2.z1 ^ r)
          = γ ^ k * γ ^ k - K2.z1 ^ r * K2.z1 ^ r := by grind
        _ = (γ ^ k) ^ 2 - (K2.z1 ^ r) ^ 2 := by
          rw [K2.pow_succ_def, K2.pow_succ_def, K2.pow_zero_def, K2.pow_succ_def, K2.pow_succ_def, K2.pow_zero_def]
          grind
        _ = 0 := hsub
    have hr_odd : r % 2 ≠ 0 := by
      intro hr0
      have hd2 : 2 ∣ Nat.gcd r.natAbs p :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hr0)) ⟨k, by omega⟩
      rw [hcop] at hd2
      omega
    have hcop_rk : Nat.Coprime r.natAbs k := by
      have hdiv : Nat.gcd r.natAbs k ∣ Nat.gcd r.natAbs (2 * k) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) ⟨2, by omega⟩)
      rw [← hk.2, hcop] at hdiv
      exact Nat.dvd_one.mp hdiv
    rcases Lean.Grind.Field.of_mul_eq_zero hdiff with hm | hp_zero
    · have hpm : γ ^ k = K2.z1 ^ r := by grind
      by_cases hk_odd : k % 2 = 1
      · have hk3 : 3 ≤ k := by omega
        rw [← Lean.Grind.Field.zpow_natCast γ k] at hpm
        exact no_k2_pow_eq_z1_rpow_odd hk3 hk_odd hcop_rk γ hpm
      · obtain ⟨m, hm2⟩ : ∃ m : Nat, k = 2 * m := ⟨k / 2, by omega⟩
        rw [hm2] at hpm
        exact (no_k2_even_pow_odd_z1 hr_odd γ).1 hpm
    · have hpm : γ ^ k = -(K2.z1 ^ r) := by grind
      by_cases hk_odd : k % 2 = 1
      · have hk3 : 3 ≤ k := by omega
        have hneg_pow : (-γ) ^ (k : Int) = K2.z1 ^ r := by
          rw [Lean.Grind.Field.zpow_natCast, k2_neg_pow_odd γ k hk_odd, hpm]
          grind
        exact no_k2_pow_eq_z1_rpow_odd hk3 hk_odd hcop_rk (-γ) hneg_pow
      · obtain ⟨m, hm2⟩ : ∃ m : Nat, k = 2 * m := ⟨k / 2, by omega⟩
        rw [hm2] at hpm
        exact (no_k2_even_pow_odd_z1 hr_odd γ).2 hpm

/-- **Linear independence of `{1, ρ, ρ²}` over `K2 = ℚ(√5)` for ALL `p ≥ 3`**
whenever `ρ^p = z₁^r` with `gcd(|r|, p) = 1` in any characteristic-0 field `L`. -/
theorem k2_linear_indep_1_rho_rho2 {L : Type u} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {z1 rho : L} (hz : z1 ^ 2 + z1 - 1 = 0)
    (p : Nat) (hp : 3 ≤ p) (r : Int) (hcop : Nat.Coprime r.natAbs p)
    (hrp : rho ^ (p : Int) = (embedK2 z1 K2.z1) ^ r)
    (A0 A1 A2 : K2)
    (hcomb : embedK2 z1 A0 + embedK2 z1 A1 * rho + embedK2 z1 A2 * (rho * rho) = 0) :
    A0 = 0 ∧ A1 = 0 ∧ A2 = 0 := by
  have hρ_p : rho ^ p = embedK2 z1 (K2.z1 ^ r) := by
    rw [← Lean.Grind.Field.zpow_natCast rho p, hrp, ← embedK2_zpow hz K2.z1 r]
  have lin_absurd : ∀ α : K2, rho = embedK2 z1 α → False := fun α hα => by
    have hp_eq : embedK2 z1 (α ^ p) = embedK2 z1 (K2.z1 ^ r) := by
      rw [embedK2_pow hz α p, ← hα, hρ_p]
    exact no_k2_pow_eq_z1_rpow hp hcop α ((embedK2_inj hz).mp hp_eq)
  by_cases hA2 : A2 = 0
  · subst hA2
    rw [embedK2_zero] at hcomb
    by_cases hA1 : A1 = 0
    · subst hA1
      rw [embedK2_zero] at hcomb
      have h0 : embedK2 z1 A0 = 0 := by grind
      exact ⟨(embedK2_inj hz).mp (h0.trans (embedK2_zero z1).symm), rfl, rfl⟩
    · exfalso
      have hA1L : embedK2 z1 A1 ≠ 0 := fun h0 => hA1 ((embedK2_inj hz).mp (h0.trans (embedK2_zero z1).symm))
      have hρ : rho = embedK2 z1 (-A0 / A1) := by
        rw [show -A0 / A1 = -A0 * A1⁻¹ from rfl, embedK2_mul hz, embedK2_neg, embedK2_inv hz]
        grind
      exact lin_absurd (-A0 / A1) hρ
  · exfalso
    have hA2L : embedK2 z1 A2 ≠ 0 := fun h0 => hA2 ((embedK2_inj hz).mp (h0.trans (embedK2_zero z1).symm))
    let b : K2 := A1 / A2
    let γ : K2 := A0 / A2
    have hquad : rho * rho + embedK2 z1 b * rho + embedK2 z1 γ = 0 := by
      dsimp only [b, γ]
      rw [show A1 / A2 = A1 * A2⁻¹ from rfl, show A0 / A2 = A0 * A2⁻¹ from rfl,
          embedK2_mul hz, embedK2_mul hz, embedK2_inv hz]
      grind
    let res : KM := KM.pow b γ ⟨0, 1⟩ p
    have hev : KM.eval z1 rho res = embedK2 z1 (K2.z1 ^ r) := by
      dsimp only [res]
      rw [KM.eval_pow hz hquad ⟨0, 1⟩ p]
      have he1 : KM.eval z1 rho ⟨0, 1⟩ = rho := by
        dsimp only [KM.eval]; rw [embedK2_zero, embedK2_one]; grind
      rw [he1, hρ_p]
    by_cases hv0 : res.v = 0
    · have hu_eq : res.u = K2.z1 ^ r := by
        dsimp only [KM.eval] at hev
        rw [hv0, embedK2_zero] at hev
        exact (embedK2_inj hz).mp (by grind)
      have hnorm_res : KM.norm b γ res = (K2.z1 ^ r) * (K2.z1 ^ r) := by
        dsimp only [KM.norm]
        rw [hu_eq, hv0]
        grind
      have hnorm_e : KM.norm b γ ⟨0, 1⟩ = γ := by
        dsimp only [KM.norm]
        grind
      have hnp : KM.norm b γ res = γ ^ p := by
        dsimp only [res]
        rw [KM.norm_pow, hnorm_e]
      have h2r : (K2.z1 ^ r) * (K2.z1 ^ r) = K2.z1 ^ (2 * r) := by
        have hz1_ne : K2.z1 ≠ 0 := by
          intro hz0; rw [K2.zero_def] at hz0; have := congrArg K2.c1 hz0; dsimp only [K2.z1, K2.zero] at this; grind
        rw [← Lean.Grind.Field.zpow_add hz1_ne, show r + r = 2 * r by omega]
      have hγp : γ ^ p = K2.z1 ^ (2 * r) := by
        rw [← hnp, hnorm_res, h2r]
      exact no_k2_pow_eq_z1_2rpow hp hcop γ hγp
    · have hvL : embedK2 z1 res.v ≠ 0 := fun h0 => hv0 ((embedK2_inj hz).mp (h0.trans (embedK2_zero z1).symm))
      let α : K2 := (K2.z1 ^ r - res.u) / res.v
      have hρ_eq : rho = embedK2 z1 α := by
        dsimp only [α, KM.eval] at *
        rw [show (K2.z1 ^ r - res.u) / res.v = (K2.z1 ^ r - res.u) * res.v⁻¹ from rfl,
            embedK2_mul hz, embedK2_sub, embedK2_inv hz]
        grind
      exact lin_absurd α hρ_eq

/-! ### Weak-Nahm Saddle, Hessian Inverse, Wick Formula & Galois Theorem for $\mathcal{D}_{a,v}((2))$ and $N_p$ -/

def Q0_Dav {L : Type u} (z1 : L) : L := z1
def Q1_Dav {L : Type u} [Lean.Grind.Field L] (rho : L) : L := (1 + rho)⁻¹
def Q2_Dav {L : Type u} [Lean.Grind.Field L] (rho : L) : L := rho * (1 + rho)⁻¹

/-- All three Nahm equations `1 - Q_i = ∏_j Q_j^{(N_p)_{ij}}` hold for `N_p = D_{p^2, p}((2))` whenever `ρ^p = z₁`. -/
theorem nahm_equations_Np {L : Type u} [Lean.Grind.Field L]
    {z1 rho : L} (hz : z1 ^ 2 + z1 - 1 = 0) (hr0 : rho ≠ 0) (hr1 : 1 + rho ≠ 0)
    (p : Int) (hrp : rho ^ p = z1) :
    1 - Q0_Dav z1 = (Q0_Dav z1) ^ (3 : Int) * (Q1_Dav rho) ^ p * (Q2_Dav rho) ^ (-p) ∧
    1 - Q1_Dav rho = (Q0_Dav z1) ^ p * (Q1_Dav rho) ^ (p * p) * (Q2_Dav rho) ^ (1 - p * p) ∧
    1 - Q2_Dav rho = (Q0_Dav z1) ^ (-p) * (Q1_Dav rho) ^ (1 - p * p) * (Q2_Dav rho) ^ (p * p) := by
  have hz_ne : z1 ≠ 0 := by intro h0; rw [h0] at hz; grind
  have hQ1_ne : Q1_Dav rho ≠ 0 := fun h0 => hr1 ((Lean.Grind.Field.inv_eq_zero_iff).mp h0)
  have hQ2_ne : Q2_Dav rho ≠ 0 := fun h0 => by
    dsimp only [Q2_Dav] at h0
    rcases Lean.Grind.Field.of_mul_eq_zero h0 with h | h
    · exact hr0 h
    · exact hQ1_ne ((Lean.Grind.Field.inv_eq_zero_iff).mp (by grind))
  have hQ2_fac : Q2_Dav rho = rho * Q1_Dav rho := rfl
  have h1m0 : 1 - Q0_Dav z1 = z1 * z1 := by dsimp only [Q0_Dav]; grind
  have h1m1 : 1 - Q1_Dav rho = Q2_Dav rho := by dsimp only [Q1_Dav, Q2_Dav]; grind
  have h1m2 : 1 - Q2_Dav rho = Q1_Dav rho := by dsimp only [Q1_Dav, Q2_Dav]; grind
  have hrpp : rho ^ (p * p) = z1 ^ p := by
    rw [← field_zpow_mul hr0 p p, hrp]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1m0, hQ2_fac, field_mul_zpow rho (Q1_Dav rho) (-p)]
    dsimp only [Q0_Dav]
    have hz3 : z1 ^ (3 : Int) = z1 * z1 * z1 := by
      rw [show (3 : Int) = ((3 : Nat) : Int) by rfl, Lean.Grind.Field.zpow_natCast,
          Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ,
          Lean.Grind.Semiring.pow_zero]
      grind
    rw [hz3, Lean.Grind.Field.zpow_neg, hrp]
    have hqinv : (Q1_Dav rho) ^ (-p) = ((Q1_Dav rho) ^ p)⁻¹ := Lean.Grind.Field.zpow_neg _ _
    have hqp_ne : (Q1_Dav rho) ^ p ≠ 0 := by
      intro h0
      have : (Q1_Dav rho) ^ p * (Q1_Dav rho) ^ (-p) = 1 := by
        rw [← Lean.Grind.Field.zpow_add hQ1_ne, show p + -p = 0 by omega, Lean.Grind.Field.zpow_zero]
      rw [h0] at this; grind
    rw [hqinv]
    grind
  · rw [h1m1, show (1 - p * p : Int) = 1 + -(p * p) by omega,
        Lean.Grind.Field.zpow_add hQ2_ne, Lean.Grind.Field.zpow_one,
        hQ2_fac, field_mul_zpow rho (Q1_Dav rho) (-(p * p)),
        Lean.Grind.Field.zpow_neg, Lean.Grind.Field.zpow_neg, hrpp]
    have hqp_ne : (Q1_Dav rho) ^ (p * p) ≠ 0 := by
      intro h0
      have : (Q1_Dav rho) ^ (p * p) * (Q1_Dav rho) ^ (-(p * p)) = 1 := by
        rw [← Lean.Grind.Field.zpow_add hQ1_ne, show p * p + -(p * p) = 0 by omega, Lean.Grind.Field.zpow_zero]
      rw [h0] at this; grind
    have hzp_ne : z1 ^ p ≠ 0 := by
      intro h0
      have : z1 ^ p * z1 ^ (-p) = 1 := by
        rw [← Lean.Grind.Field.zpow_add hz_ne, show p + -p = 0 by omega, Lean.Grind.Field.zpow_zero]
      rw [h0] at this; grind
    have hqneg : ((Q1_Dav rho) ^ (p * p))⁻¹ * (Q1_Dav rho) ^ (p * p) = 1 :=
      Lean.Grind.Field.inv_mul_cancel hqp_ne
    have hzneg : z1 ^ p * (z1 ^ p)⁻¹ = 1 :=
      Lean.Grind.Field.mul_inv_cancel hzp_ne
    dsimp only [Q0_Dav]
    grind
  · rw [h1m2, show (1 - p * p : Int) = 1 + -(p * p) by omega,
        Lean.Grind.Field.zpow_add hQ1_ne, Lean.Grind.Field.zpow_one,
        hQ2_fac, field_mul_zpow rho (Q1_Dav rho) (p * p), hrpp]
    have hqp_ne : (Q1_Dav rho) ^ (p * p) ≠ 0 := by
      intro h0
      have : (Q1_Dav rho) ^ (p * p) * (Q1_Dav rho) ^ (-(p * p)) = 1 := by
        rw [← Lean.Grind.Field.zpow_add hQ1_ne, show p * p + -(p * p) = 0 by omega, Lean.Grind.Field.zpow_zero]
      rw [h0] at this; grind
    have hzp_ne : z1 ^ p ≠ 0 := by
      intro h0
      have : z1 ^ p * z1 ^ (-p) = 1 := by
        rw [← Lean.Grind.Field.zpow_add hz_ne, show p + -p = 0 by omega, Lean.Grind.Field.zpow_zero]
      rw [h0] at this; grind
    rw [Lean.Grind.Field.zpow_neg (Q0_Dav z1) p, Lean.Grind.Field.zpow_neg (Q1_Dav rho) (p * p)]
    dsimp only [Q0_Dav]
    grind

def M_Dav {L : Type} [Lean.Grind.Field L] (a v : L) : Mat3 L :=
  ⟨ 2 + v * v / a, v,     -v,
    v,             a,     1 - a,
    -v,            1 - a, a ⟩

def L0_Dav {L : Type} [Lean.Grind.Field L] (z1 rho : L) : L × L × L :=
  (z1 + 1, rho⁻¹, rho)

def Lm1_Dav {L : Type} [Lean.Grind.Field L] (z1 rho : L) : L × L × L :=
  (2 * z1 + 3, (1 + rho) / (rho * rho), rho * (1 + rho))

def Lm2_Dav {L : Type} [Lean.Grind.Field L] (z1 rho : L) : L × L × L :=
  (8 * z1 + 13, (1 + rho) * (2 + rho) / (rho * rho * rho), rho * (1 + rho) * (1 + 2 * rho))

theorem Dav_saddle_L_eq {L : Type} [Lean.Grind.Field L]
    {z1 rho : L} (hz : z1 ^ 2 + z1 - 1 = 0) (hr0 : rho ≠ 0) (hr1 : 1 + rho ≠ 0) :
    let q0 := Q0_Dav z1; let q1 := Q1_Dav rho; let q2 := Q2_Dav rho
    (1 - q0) * (L0_Dav z1 rho).1 = q0 ∧
    (1 - q1) * (L0_Dav z1 rho).2.1 = q1 ∧
    (1 - q2) * (L0_Dav z1 rho).2.2 = q2 ∧
    (1 - q0) ^ 2 * (Lm1_Dav z1 rho).1 = q0 ∧
    (1 - q1) ^ 2 * (Lm1_Dav z1 rho).2.1 = q1 ∧
    (1 - q2) ^ 2 * (Lm1_Dav z1 rho).2.2 = q2 ∧
    (1 - q0) ^ 3 * (Lm2_Dav z1 rho).1 = q0 * (1 + q0) ∧
    (1 - q1) ^ 3 * (Lm2_Dav z1 rho).2.1 = q1 * (1 + q1) ∧
    (1 - q2) ^ 3 * (Lm2_Dav z1 rho).2.2 = q2 * (1 + q2) := by
  dsimp only [Q0_Dav, Q1_Dav, Q2_Dav, L0_Dav, Lm1_Dav, Lm2_Dav]
  refine ⟨by grind, by grind, by grind, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]
    grind

def H_Dav {L : Type} [Lean.Grind.Field L] (a v z1 rho : L) : Mat3 L :=
  let l0 := L0_Dav z1 rho
  M_Dav a v + Mat3.diag3 l0.1 l0.2.1 l0.2.2

/-- Cleared-denominator polynomial Hessian inverse matrix `5 a² (ρ + 1)² G_Dav`. -/
def MG_Dav {L : Type} [Lean.Grind.Field L] (a v z1 rho : L) : Mat3 L :=
  let z := 2 - z1
  let c := 5 * a + 2 * v * v - v * v * z1
  let r1 := rho + 1
  let g00 := a * a * r1 * r1 * z
  let g01 := -a * v * rho * r1 * z
  let g02 := a * v * r1 * z
  let g11 := rho * (5 * a * a + rho * c)
  let g12 := -rho * (-5 * a * a + c)
  let g22 := 5 * a * a * rho + c
  ⟨ g00, g01, g02,
    g01, g11, g12,
    g02, g12, g22 ⟩

def G_Dav {L : Type} [Lean.Grind.Field L] (a v z1 rho : L) : Mat3 L :=
  let d := 5 * a * a * (rho + 1) * (rho + 1)
  let M := MG_Dav a v z1 rho
  ⟨ M.a00 / d, M.a01 / d, M.a02 / d,
    M.a10 / d, M.a11 / d, M.a12 / d,
    M.a20 / d, M.a21 / d, M.a22 / d ⟩

theorem H_Dav_mul_G_Dav {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {a v z1 rho : L} (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    H_Dav a v z1 rho * G_Dav a v z1 rho = Mat3.id3 := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have hd : 5 * a * a * (rho + 1) * (rho + 1) ≠ 0 := by grind
  change Mat3.mul (Mat3.add (M_Dav a v) (Mat3.diag3 (L0_Dav z1 rho).1 (L0_Dav z1 rho).2.1 (L0_Dav z1 rho).2.2))
    (G_Dav a v z1 rho) = Mat3.id3
  have hcleared : Mat3.mul (Mat3.add (M_Dav a v) (Mat3.diag3 (L0_Dav z1 rho).1 (L0_Dav z1 rho).2.1 (L0_Dav z1 rho).2.2))
      (MG_Dav a v z1 rho) =
      ⟨ 5 * a * a * (rho + 1) * (rho + 1), 0, 0,
        0, 5 * a * a * (rho + 1) * (rho + 1), 0,
        0, 0, 5 * a * a * (rho + 1) * (rho + 1) ⟩ := by
    ext <;> dsimp only [Mat3.mul, Mat3.add, M_Dav, Mat3.diag3, L0_Dav, MG_Dav] <;> grind
  have h00 := congrArg Mat3.a00 hcleared
  have h01 := congrArg Mat3.a01 hcleared
  have h02 := congrArg Mat3.a02 hcleared
  have h10 := congrArg Mat3.a10 hcleared
  have h11 := congrArg Mat3.a11 hcleared
  have h12 := congrArg Mat3.a12 hcleared
  have h20 := congrArg Mat3.a20 hcleared
  have h21 := congrArg Mat3.a21 hcleared
  have h22 := congrArg Mat3.a22 hcleared
  dsimp only [Mat3.mul, Mat3.add, M_Dav, Mat3.diag3, L0_Dav, MG_Dav] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  ext <;> dsimp only [Mat3.mul, Mat3.add, M_Dav, Mat3.diag3, L0_Dav, G_Dav, MG_Dav, Mat3.id3] <;> grind

theorem G_Dav_mul_H_Dav {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {a v z1 rho : L} (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    G_Dav a v z1 rho * H_Dav a v z1 rho = Mat3.id3 := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have hd : 5 * a * a * (rho + 1) * (rho + 1) ≠ 0 := by grind
  have hcleared : Mat3.mul (MG_Dav a v z1 rho)
      (Mat3.add (M_Dav a v) (Mat3.diag3 (L0_Dav z1 rho).1 (L0_Dav z1 rho).2.1 (L0_Dav z1 rho).2.2)) =
      ⟨ 5 * a * a * (rho + 1) * (rho + 1), 0, 0,
        0, 5 * a * a * (rho + 1) * (rho + 1), 0,
        0, 0, 5 * a * a * (rho + 1) * (rho + 1) ⟩ := by
    ext <;> dsimp only [Mat3.mul, Mat3.add, M_Dav, Mat3.diag3, L0_Dav, MG_Dav] <;> grind
  have h00 := congrArg Mat3.a00 hcleared
  have h01 := congrArg Mat3.a01 hcleared
  have h02 := congrArg Mat3.a02 hcleared
  have h10 := congrArg Mat3.a10 hcleared
  have h11 := congrArg Mat3.a11 hcleared
  have h12 := congrArg Mat3.a12 hcleared
  have h20 := congrArg Mat3.a20 hcleared
  have h21 := congrArg Mat3.a21 hcleared
  have h22 := congrArg Mat3.a22 hcleared
  dsimp only [Mat3.mul, Mat3.add, M_Dav, Mat3.diag3, L0_Dav, MG_Dav] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  change Mat3.mul (G_Dav a v z1 rho)
    (Mat3.add (M_Dav a v) (Mat3.diag3 (L0_Dav z1 rho).1 (L0_Dav z1 rho).2.1 (L0_Dav z1 rho).2.2)) = Mat3.id3
  ext <;> dsimp only [Mat3.mul, Mat3.add, M_Dav, Mat3.diag3, L0_Dav, G_Dav, MG_Dav, Mat3.id3] <;> grind

private def lGet {L : Type} (i : Fin 3) (v : L × L × L) : L :=
  match i with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2

private def mGet {L : Type} (i j : Fin 3) (A : Mat3 L) : L :=
  match i, j with
  | 0, 0 => A.a00 | 0, 1 => A.a01 | 0, 2 => A.a02
  | 1, 0 => A.a10 | 1, 1 => A.a11 | 1, 2 => A.a12
  | 2, 0 => A.a20 | 2, 1 => A.a21 | 2, 2 => A.a22

def b_Dav {L : Type} [Lean.Grind.Field L] (a v bB S beta : L) : L × L × L :=
  (bB + (v / a) * beta, (S - 1) / 2 + beta, (S - 1) / 2 - beta)

def EV2_Dav {L : Type} [Lean.Grind.Field L] (a v z1 rho : L) : L :=
  let G := G_Dav a v z1 rho
  let l0 := L0_Dav z1 rho
  let lm1 := Lm1_Dav z1 rho
  let lm2 := Lm2_Dav z1 rho
  let term := fun i : Fin 3 =>
    let gii := mGet i i G
    (-(1 : L) / 24) - ((1 : L) / 12) * lGet i l0 +
      ((1 : L) / 4) * lGet i lm1 * gii - ((1 : L) / 8) * lGet i lm2 * (gii * gii)
  term 0 + term 1 + term 2

def t_aa_Dav {L : Type} [Lean.Grind.Field L] (a v z1 rho : L) : L :=
  let G := G_Dav a v z1 rho
  let lm1 := Lm1_Dav z1 rho
  let al := fun i : Fin 3 => ((1 : L) / 6) * lGet i lm1
  let pair := fun i j : Fin 3 =>
    let gii := mGet i i G
    let gjj := mGet j j G
    let gij := mGet i j G
    al i * al j * (9 * gii * gjj * gij + 6 * (gij * gij * gij))
  let row := fun i : Fin 3 => pair i 0 + pair i 1 + pair i 2
  row 0 + row 1 + row 2

def t_uu_Dav {L : Type} [Lean.Grind.Field L] (a v z1 rho bB S beta : L) : L :=
  let G := G_Dav a v z1 rho
  let l0 := L0_Dav z1 rho
  let bv := b_Dav a v bB S beta
  let u := fun i : Fin 3 => lGet i bv + ((1 : L) / 2) * lGet i l0
  let row := fun i : Fin 3 =>
    u i * (u 0 * mGet i 0 G + u 1 * mGet i 1 G + u 2 * mGet i 2 G)
  row 0 + row 1 + row 2

def t_ua_Dav {L : Type} [Lean.Grind.Field L] (a v z1 rho bB S beta : L) : L :=
  let G := G_Dav a v z1 rho
  let l0 := L0_Dav z1 rho
  let lm1 := Lm1_Dav z1 rho
  let bv := b_Dav a v bB S beta
  let u := fun i : Fin 3 => lGet i bv + ((1 : L) / 2) * lGet i l0
  let va := fun j : Fin 3 => ((1 : L) / 6) * lGet j lm1 * mGet j j G
  let Gva := fun i : Fin 3 => mGet i 0 G * va 0 + mGet i 1 G * va 1 + mGet i 2 G * va 2
  (-6) * (u 0 * Gva 0 + u 1 * Gva 1 + u 2 * Gva 2)

def c1_Dav_wick {L : Type} [Lean.Grind.Field L] (a v z1 rho bB S beta : L) : L :=
  EV2_Dav a v z1 rho + ((1 : L) / 2) * (t_uu_Dav a v z1 rho bB S beta + t_ua_Dav a v z1 rho bB S beta + t_aa_Dav a v z1 rho)

private theorem mul_left_cancel_L {L : Type u} [Lean.Grind.Field L] {c x y : L}
    (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  calc x = c⁻¹ * (c * x) := by grind
    _ = c⁻¹ * (c * y) := by rw [h]
    _ = y := by grind

private theorem g_dav_mul_d {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (ha : a ≠ 0) (hr1 : rho + 1 ≠ 0) (i j : Fin 3) :
    (5 * a * a * (rho + 1) * (rho + 1)) * mGet i j (G_Dav a v z1 rho) = mGet i j (MG_Dav a v z1 rho) := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have hd : 5 * a * a * (rho + 1) * (rho + 1) ≠ 0 := by grind
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · dsimp only [mGet, G_Dav]; grind
    · dsimp only [mGet, G_Dav]; grind
    · dsimp only [mGet, G_Dav]; grind
    · omega
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · dsimp only [mGet, G_Dav]; grind
    · dsimp only [mGet, G_Dav]; grind
    · dsimp only [mGet, G_Dav]; grind
    · omega
  · rcases j with ⟨_ | _ | _ | j, hj⟩
    · dsimp only [mGet, G_Dav]; grind
    · dsimp only [mGet, G_Dav]; grind
    · dsimp only [mGet, G_Dav]; grind
    · omega
  · omega

private theorem ev2_dav_t1 {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    (600 * a * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1) * (rho + 1)) *
      ((-(1 : L) / 24) - ((1 : L) / 12) * lGet 1 (L0_Dav z1 rho) +
        ((1 : L) / 4) * lGet 1 (Lm1_Dav z1 rho) * mGet 1 1 (G_Dav a v z1 rho) -
        ((1 : L) / 8) * lGet 1 (Lm2_Dav z1 rho) * (mGet 1 1 (G_Dav a v z1 rho) * mGet 1 1 (G_Dav a v z1 rho))) =
      (rho + 1) * (a * a * a * a * (-25 * (rho * rho * rho * rho) - 125 * (rho * rho * rho) - 75 * (rho * rho) + 50 * rho - 50) +
        a * a * a * (150 * (rho * rho * rho) + 150 * (rho * rho) - 150 * rho) +
        a * a * (-30 * (rho * rho * rho) * v * v * z1 + 60 * (rho * rho * rho) * v * v - 75 * (rho * rho * rho) - 30 * (rho * rho) * v * v * z1 +
          60 * (rho * rho) * v * v - 150 * (rho * rho) + 30 * rho * v * v * z1 - 60 * rho * v * v) +
        a * (30 * (rho * rho * rho) * v * v * z1 - 60 * (rho * rho * rho) * v * v + 60 * (rho * rho) * v * v * z1 - 120 * (rho * rho) * v * v) +
        v * v * v * v * (15 * (rho * rho * rho) * z1 - 15 * (rho * rho * rho) + 30 * (rho * rho) * z1 - 30 * (rho * rho))) := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h24 : (24 : L) ≠ 0 := ofNatL_ne_zero 24 (by decide)
  have h12 : (12 : L) ≠ 0 := ofNatL_ne_zero 12 (by decide)
  have h4 : (4 : L) ≠ 0 := ofNatL_ne_zero 4 (by decide)
  have h8 : (8 : L) ≠ 0 := ofNatL_ne_zero 8 (by decide)
  let d := 5 * a * a * (rho + 1) * (rho + 1)
  have hd : d ≠ 0 := by grind
  have hr2 : rho * rho ≠ 0 := by grind
  have hr3 : rho * rho * rho ≠ 0 := by grind
  have hg11 : d * mGet 1 1 (G_Dav a v z1 rho) = rho * (5 * a * a + rho * (5 * a + 2 * v * v - v * v * z1)) :=
    g_dav_mul_d a v z1 rho ha hr1 1 1
  have ha1 : (24 * rho * d * d) * (-(1 : L) / 24 - ((1 : L) / 12) * lGet 1 (L0_Dav z1 rho)) =
      -(rho * d * d) - 2 * d * d := by
    dsimp only [lGet, L0_Dav]
    generalize (5 * a * a * (rho + 1) * (rho + 1)) = D
    clear hg11 hd hr2 hr3 h5 h4 h8 ha hr1
    grind
  have ha2 : (24 * rho * d * d) * (((1 : L) / 4) * lGet 1 (Lm1_Dav z1 rho) * mGet 1 1 (G_Dav a v z1 rho)) =
      6 * d * (1 + rho) * (5 * a * a + rho * (5 * a + 2 * v * v - v * v * z1)) := by
    dsimp only [lGet, Lm1_Dav]
    have hmul : rho * ((24 * rho * d * d) * (((1 : L) / 4) * ((1 + rho) / (rho * rho)) * mGet 1 1 (G_Dav a v z1 rho))) =
        rho * (6 * d * (1 + rho) * (5 * a * a + rho * (5 * a + 2 * v * v - v * v * z1))) := by
      have hlhs : rho * ((24 * rho * d * d) * (((1 : L) / 4) * ((1 + rho) / (rho * rho)) * mGet 1 1 (G_Dav a v z1 rho))) =
          6 * (1 + rho) * d * (d * mGet 1 1 (G_Dav a v z1 rho)) := by
        generalize mGet 1 1 (G_Dav a v z1 rho) = g11
        generalize (5 * a * a * (rho + 1) * (rho + 1)) = D
        clear ha1 hg11 h5 h12 h8 h24 hd hr3 ha hr1
        grind
      rw [hlhs, hg11]
      clear hlhs ha1 hg11 h5 h12 h8 h24 h4 hd hr2 hr3 ha hr0 hr1
      grind
    exact mul_left_cancel_L hr0 hmul
  have ha3 : (24 * rho * d * d) * (((1 : L) / 8) * lGet 1 (Lm2_Dav z1 rho) * (mGet 1 1 (G_Dav a v z1 rho) * mGet 1 1 (G_Dav a v z1 rho))) =
      3 * (1 + rho) * (2 + rho) * (5 * a * a + rho * (5 * a + 2 * v * v - v * v * z1)) *
        (5 * a * a + rho * (5 * a + 2 * v * v - v * v * z1)) := by
    dsimp only [lGet, Lm2_Dav]
    have hmul : (rho * rho * rho) * ((24 * rho * d * d) * (((1 : L) / 8) * ((1 + rho) * (2 + rho) / (rho * rho * rho)) *
          (mGet 1 1 (G_Dav a v z1 rho) * mGet 1 1 (G_Dav a v z1 rho)))) =
        (rho * rho * rho) * (3 * (1 + rho) * (2 + rho) * (5 * a * a + rho * (5 * a + 2 * v * v - v * v * z1)) *
          (5 * a * a + rho * (5 * a + 2 * v * v - v * v * z1))) := by
      have hlhs : (rho * rho * rho) * ((24 * rho * d * d) * (((1 : L) / 8) * ((1 + rho) * (2 + rho) / (rho * rho * rho)) *
            (mGet 1 1 (G_Dav a v z1 rho) * mGet 1 1 (G_Dav a v z1 rho)))) =
          3 * rho * (1 + rho) * (2 + rho) * ((d * mGet 1 1 (G_Dav a v z1 rho)) * (d * mGet 1 1 (G_Dav a v z1 rho))) := by
        generalize mGet 1 1 (G_Dav a v z1 rho) = g11
        generalize (5 * a * a * (rho + 1) * (rho + 1)) = D
        clear ha1 ha2 hg11 h5 h24 h12 h4 hd hr2 ha hr0 hr1
        grind
      rw [hlhs, hg11]
      clear hlhs ha1 ha2 hg11 h5 h24 h12 h4 h8 hd hr2 hr3 ha hr0 hr1
      grind
    exact mul_left_cancel_L hr3 hmul
  have hcoeff1 : 600 * a * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1) * (rho + 1) = 24 * rho * d * d := by
    clear hg11 ha1 ha2 ha3 h5 h24 h12 h4 h8 hd hr2 hr3 ha hr0 hr1
    dsimp only [d]; grind
  rw [hcoeff1]
  have hdist : (24 * rho * d * d) * ((-(1 : L) / 24) - ((1 : L) / 12) * lGet 1 (L0_Dav z1 rho) +
        ((1 : L) / 4) * lGet 1 (Lm1_Dav z1 rho) * mGet 1 1 (G_Dav a v z1 rho) -
        ((1 : L) / 8) * lGet 1 (Lm2_Dav z1 rho) * (mGet 1 1 (G_Dav a v z1 rho) * mGet 1 1 (G_Dav a v z1 rho))) =
      (24 * rho * d * d) * (-(1 : L) / 24 - ((1 : L) / 12) * lGet 1 (L0_Dav z1 rho)) +
      (24 * rho * d * d) * (((1 : L) / 4) * lGet 1 (Lm1_Dav z1 rho) * mGet 1 1 (G_Dav a v z1 rho)) -
      (24 * rho * d * d) * (((1 : L) / 8) * lGet 1 (Lm2_Dav z1 rho) * (mGet 1 1 (G_Dav a v z1 rho) * mGet 1 1 (G_Dav a v z1 rho))) := by
    generalize (-(1 : L) / 24 - ((1 : L) / 12) * lGet 1 (L0_Dav z1 rho)) = x1
    generalize (((1 : L) / 4) * lGet 1 (Lm1_Dav z1 rho) * mGet 1 1 (G_Dav a v z1 rho)) = x2
    generalize (((1 : L) / 8) * lGet 1 (Lm2_Dav z1 rho) * (mGet 1 1 (G_Dav a v z1 rho) * mGet 1 1 (G_Dav a v z1 rho))) = x3
    clear hcoeff1 hg11 ha1 ha2 ha3 h5 h24 h12 h4 h8 hd hr2 hr3 ha hr0 hr1
    grind
  rw [hdist, ha1, ha2, ha3]
  clear hdist hcoeff1 ha1 ha2 ha3 hg11 h5 h24 h12 h4 h8 hd hr2 hr3 ha hr0 hr1
  dsimp only [d]
  grind

private theorem ev2_dav_t2 {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr1 : rho + 1 ≠ 0) :
    (600 * a * a * a * a * (rho + 1) * (rho + 1) * (rho + 1) * (rho + 1)) *
      ((-(1 : L) / 24) - ((1 : L) / 12) * lGet 2 (L0_Dav z1 rho) +
        ((1 : L) / 4) * lGet 2 (Lm1_Dav z1 rho) * mGet 2 2 (G_Dav a v z1 rho) -
        ((1 : L) / 8) * lGet 2 (Lm2_Dav z1 rho) * (mGet 2 2 (G_Dav a v z1 rho) * mGet 2 2 (G_Dav a v z1 rho))) =
      (rho + 1) * (a * a * a * a * (-50 * (rho * rho * rho * rho) + 50 * (rho * rho * rho) - 75 * (rho * rho) - 125 * rho - 25) +
        a * a * a * (-150 * (rho * rho * rho) + 150 * (rho * rho) + 150 * rho) +
        a * a * (30 * (rho * rho * rho) * v * v * z1 - 60 * (rho * rho * rho) * v * v - 30 * (rho * rho) * v * v * z1 +
          60 * (rho * rho) * v * v - 150 * (rho * rho) - 30 * rho * v * v * z1 + 60 * rho * v * v - 75 * rho) +
        a * (60 * (rho * rho) * v * v * z1 - 120 * (rho * rho) * v * v + 30 * rho * v * v * z1 - 60 * rho * v * v) +
        v * v * v * v * (30 * (rho * rho) * z1 - 30 * (rho * rho) + 15 * rho * z1 - 15 * rho)) := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h24 : (24 : L) ≠ 0 := ofNatL_ne_zero 24 (by decide)
  have h12 : (12 : L) ≠ 0 := ofNatL_ne_zero 12 (by decide)
  have h4 : (4 : L) ≠ 0 := ofNatL_ne_zero 4 (by decide)
  have h8 : (8 : L) ≠ 0 := ofNatL_ne_zero 8 (by decide)
  let d := 5 * a * a * (rho + 1) * (rho + 1)
  have hd : d ≠ 0 := by grind
  have hg22 : d * mGet 2 2 (G_Dav a v z1 rho) = 5 * a * a * rho + (5 * a + 2 * v * v - v * v * z1) :=
    g_dav_mul_d a v z1 rho ha hr1 2 2
  have ha1 : (24 * d * d) * (-(1 : L) / 24 - ((1 : L) / 12) * lGet 2 (L0_Dav z1 rho)) =
      -d * d - 2 * rho * d * d := by
    dsimp only [lGet, L0_Dav]
    generalize (5 * a * a * (rho + 1) * (rho + 1)) = D
    clear hg22 hd h5 h4 h8 ha hr1
    grind
  have ha2 : (24 * d * d) * (((1 : L) / 4) * lGet 2 (Lm1_Dav z1 rho) * mGet 2 2 (G_Dav a v z1 rho)) =
      6 * d * rho * (1 + rho) * (5 * a * a * rho + (5 * a + 2 * v * v - v * v * z1)) := by
    have hfac : (24 * d * d) * (((1 : L) / 4) * (rho * (1 + rho)) * mGet 2 2 (G_Dav a v z1 rho)) =
        6 * d * rho * (1 + rho) * (d * mGet 2 2 (G_Dav a v z1 rho)) := by
      generalize mGet 2 2 (G_Dav a v z1 rho) = g22
      generalize (5 * a * a * (rho + 1) * (rho + 1)) = D
      clear ha1 hg22 h5 h24 h12 h8 hd hr1 ha
      grind
    dsimp only [lGet, Lm1_Dav]
    rw [hfac, hg22]
  have ha3 : (24 * d * d) * (((1 : L) / 8) * lGet 2 (Lm2_Dav z1 rho) * (mGet 2 2 (G_Dav a v z1 rho) * mGet 2 2 (G_Dav a v z1 rho))) =
      3 * rho * (1 + rho) * (1 + 2 * rho) * (5 * a * a * rho + (5 * a + 2 * v * v - v * v * z1)) *
        (5 * a * a * rho + (5 * a + 2 * v * v - v * v * z1)) := by
    have hfac : (24 * d * d) * (((1 : L) / 8) * (rho * (1 + rho) * (1 + 2 * rho)) * (mGet 2 2 (G_Dav a v z1 rho) * mGet 2 2 (G_Dav a v z1 rho))) =
        3 * rho * (1 + rho) * (1 + 2 * rho) * ((d * mGet 2 2 (G_Dav a v z1 rho)) * (d * mGet 2 2 (G_Dav a v z1 rho))) := by
      generalize mGet 2 2 (G_Dav a v z1 rho) = g22
      generalize (5 * a * a * (rho + 1) * (rho + 1)) = D
      clear ha1 ha2 hg22 h5 h24 h12 h4 hd hr1 ha
      grind
    dsimp only [lGet, Lm2_Dav]
    rw [hfac, hg22]
    clear ha1 ha2 hfac hg22 h5 h24 h12 h4 h8 hd hr1 ha
    grind
  have hcoeff2 : 600 * a * a * a * a * (rho + 1) * (rho + 1) * (rho + 1) * (rho + 1) = 24 * d * d := by
    clear hg22 ha1 ha2 ha3 h5 h24 h12 h4 h8 hd ha hr1
    dsimp only [d]; grind
  rw [hcoeff2]
  have hdist : (24 * d * d) * ((-(1 : L) / 24) - ((1 : L) / 12) * lGet 2 (L0_Dav z1 rho) +
        ((1 : L) / 4) * lGet 2 (Lm1_Dav z1 rho) * mGet 2 2 (G_Dav a v z1 rho) -
        ((1 : L) / 8) * lGet 2 (Lm2_Dav z1 rho) * (mGet 2 2 (G_Dav a v z1 rho) * mGet 2 2 (G_Dav a v z1 rho))) =
      (24 * d * d) * (-(1 : L) / 24 - ((1 : L) / 12) * lGet 2 (L0_Dav z1 rho)) +
      (24 * d * d) * (((1 : L) / 4) * lGet 2 (Lm1_Dav z1 rho) * mGet 2 2 (G_Dav a v z1 rho)) -
      (24 * d * d) * (((1 : L) / 8) * lGet 2 (Lm2_Dav z1 rho) * (mGet 2 2 (G_Dav a v z1 rho) * mGet 2 2 (G_Dav a v z1 rho))) := by
    generalize (-(1 : L) / 24 - ((1 : L) / 12) * lGet 2 (L0_Dav z1 rho)) = x1
    generalize (((1 : L) / 4) * lGet 2 (Lm1_Dav z1 rho) * mGet 2 2 (G_Dav a v z1 rho)) = x2
    generalize (((1 : L) / 8) * lGet 2 (Lm2_Dav z1 rho) * (mGet 2 2 (G_Dav a v z1 rho) * mGet 2 2 (G_Dav a v z1 rho))) = x3
    clear hcoeff2 hg22 ha1 ha2 ha3 h5 h24 h12 h4 h8 hd ha hr1
    grind
  rw [hdist, ha1, ha2, ha3]
  clear hdist hcoeff2 ha1 ha2 ha3 hg22 h5 h24 h12 h4 h8 hd ha hr1
  dsimp only [d]
  grind

private theorem EV2_Dav_cleared {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    600 * a * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1) * EV2_Dav a v z1 rho =
      5 * (-10 * a * a * a * a * rho * rho * rho * rho * rho -
        a * a * a * a * rho * rho * rho * rho * z1 - a * a * a * a * rho * rho * rho * rho -
        3 * a * a * a * a * rho * rho * rho * z1 - 58 * a * a * a * a * rho * rho * rho -
        3 * a * a * a * a * rho * rho * z1 - 58 * a * a * a * a * rho * rho -
        a * a * a * a * rho * z1 - a * a * a * a * rho - 10 * a * a * a * a -
        30 * a * a * a * rho * rho * rho * rho + 60 * a * a * a * rho * rho * rho +
        60 * a * a * a * rho * rho - 30 * a * a * a * rho +
        6 * a * a * rho * rho * rho * rho * v * v * z1 - 12 * a * a * rho * rho * rho * rho * v * v -
        12 * a * a * rho * rho * rho * v * v * z1 + 24 * a * a * rho * rho * rho * v * v -
        45 * a * a * rho * rho * rho - 12 * a * a * rho * rho * v * v * z1 +
        24 * a * a * rho * rho * v * v - 45 * a * a * rho * rho +
        6 * a * a * rho * v * v * z1 - 12 * a * a * rho * v * v +
        18 * a * rho * rho * rho * v * v * z1 - 36 * a * rho * rho * rho * v * v +
        18 * a * rho * rho * v * v * z1 - 36 * a * rho * rho * v * v +
        9 * rho * rho * rho * v * v * v * v * z1 - 9 * rho * rho * rho * v * v * v * v +
        9 * rho * rho * v * v * v * v * z1 - 9 * rho * rho * v * v * v * v) := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h24 : (24 : L) ≠ 0 := ofNatL_ne_zero 24 (by decide)
  have ht0 : 120 * ((-(1 : L) / 24) - ((1 : L) / 12) * lGet 0 (L0_Dav z1 rho) +
      ((1 : L) / 4) * lGet 0 (Lm1_Dav z1 rho) * mGet 0 0 (G_Dav a v z1 rho) -
      ((1 : L) / 8) * lGet 0 (Lm2_Dav z1 rho) * (mGet 0 0 (G_Dav a v z1 rho) * mGet 0 0 (G_Dav a v z1 rho))) =
      -z1 - 6 := by
    dsimp only [lGet, mGet, L0_Dav, Lm1_Dav, Lm2_Dav, G_Dav, MG_Dav]
    have hg00 : a * a * (rho + 1) * (rho + 1) * (2 - z1) / (5 * a * a * (rho + 1) * (rho + 1)) = (2 - z1) / 5 := by
      grind
    rw [hg00]
    clear hg00 h24 ha hr0 hr1
    grind
  have ht1 := ev2_dav_t1 a v z1 rho hz ha hr0 hr1
  have ht2 := ev2_dav_t2 a v z1 rho hz ha hr1
  have hmul_r1 : (rho + 1) * (600 * a * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1) * EV2_Dav a v z1 rho) =
      (rho + 1) * (5 * (-10 * a * a * a * a * rho * rho * rho * rho * rho -
        a * a * a * a * rho * rho * rho * rho * z1 - a * a * a * a * rho * rho * rho * rho -
        3 * a * a * a * a * rho * rho * rho * z1 - 58 * a * a * a * a * rho * rho * rho -
        3 * a * a * a * a * rho * rho * z1 - 58 * a * a * a * a * rho * rho -
        a * a * a * a * rho * z1 - a * a * a * a * rho - 10 * a * a * a * a -
        30 * a * a * a * rho * rho * rho * rho + 60 * a * a * a * rho * rho * rho +
        60 * a * a * a * rho * rho - 30 * a * a * a * rho +
        6 * a * a * rho * rho * rho * rho * v * v * z1 - 12 * a * a * rho * rho * rho * rho * v * v -
        12 * a * a * rho * rho * rho * v * v * z1 + 24 * a * a * rho * rho * rho * v * v -
        45 * a * a * rho * rho * rho - 12 * a * a * rho * rho * v * v * z1 +
        24 * a * a * rho * rho * v * v - 45 * a * a * rho * rho +
        6 * a * a * rho * v * v * z1 - 12 * a * a * rho * v * v +
        18 * a * rho * rho * rho * v * v * z1 - 36 * a * rho * rho * rho * v * v +
        18 * a * rho * rho * v * v * z1 - 36 * a * rho * rho * v * v +
        9 * rho * rho * rho * v * v * v * v * z1 - 9 * rho * rho * rho * v * v * v * v +
        9 * rho * rho * v * v * v * v * z1 - 9 * rho * rho * v * v * v * v)) := by
    have hsep : (rho + 1) * (600 * a * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1) * EV2_Dav a v z1 rho) =
        5 * a * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1) * (rho + 1) *
          (120 * ((-(1 : L) / 24) - ((1 : L) / 12) * lGet 0 (L0_Dav z1 rho) +
            ((1 : L) / 4) * lGet 0 (Lm1_Dav z1 rho) * mGet 0 0 (G_Dav a v z1 rho) -
            ((1 : L) / 8) * lGet 0 (Lm2_Dav z1 rho) * (mGet 0 0 (G_Dav a v z1 rho) * mGet 0 0 (G_Dav a v z1 rho)))) +
        (600 * a * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1) * (rho + 1)) *
          ((-(1 : L) / 24) - ((1 : L) / 12) * lGet 1 (L0_Dav z1 rho) +
            ((1 : L) / 4) * lGet 1 (Lm1_Dav z1 rho) * mGet 1 1 (G_Dav a v z1 rho) -
            ((1 : L) / 8) * lGet 1 (Lm2_Dav z1 rho) * (mGet 1 1 (G_Dav a v z1 rho) * mGet 1 1 (G_Dav a v z1 rho))) +
        rho * ((600 * a * a * a * a * (rho + 1) * (rho + 1) * (rho + 1) * (rho + 1)) *
          ((-(1 : L) / 24) - ((1 : L) / 12) * lGet 2 (L0_Dav z1 rho) +
            ((1 : L) / 4) * lGet 2 (Lm1_Dav z1 rho) * mGet 2 2 (G_Dav a v z1 rho) -
            ((1 : L) / 8) * lGet 2 (Lm2_Dav z1 rho) * (mGet 2 2 (G_Dav a v z1 rho) * mGet 2 2 (G_Dav a v z1 rho)))) := by
      dsimp only [EV2_Dav]
      generalize (-(1 : L) / 24) - ((1 : L) / 12) * lGet 0 (L0_Dav z1 rho) +
        ((1 : L) / 4) * lGet 0 (Lm1_Dav z1 rho) * mGet 0 0 (G_Dav a v z1 rho) -
        ((1 : L) / 8) * lGet 0 (Lm2_Dav z1 rho) * (mGet 0 0 (G_Dav a v z1 rho) * mGet 0 0 (G_Dav a v z1 rho)) = T0
      generalize (-(1 : L) / 24) - ((1 : L) / 12) * lGet 1 (L0_Dav z1 rho) +
        ((1 : L) / 4) * lGet 1 (Lm1_Dav z1 rho) * mGet 1 1 (G_Dav a v z1 rho) -
        ((1 : L) / 8) * lGet 1 (Lm2_Dav z1 rho) * (mGet 1 1 (G_Dav a v z1 rho) * mGet 1 1 (G_Dav a v z1 rho)) = T1
      generalize (-(1 : L) / 24) - ((1 : L) / 12) * lGet 2 (L0_Dav z1 rho) +
        ((1 : L) / 4) * lGet 2 (Lm1_Dav z1 rho) * mGet 2 2 (G_Dav a v z1 rho) -
        ((1 : L) / 8) * lGet 2 (Lm2_Dav z1 rho) * (mGet 2 2 (G_Dav a v z1 rho) * mGet 2 2 (G_Dav a v z1 rho)) = T2
      clear ht0 ht1 ht2 h5 h24 ha hr0 hr1
      grind
    rw [hsep, ht0, ht1, ht2]
    clear hsep ht0 ht1 ht2 h5 h24 ha hr0 hr1
    grind
  exact mul_left_cancel_L hr1 hmul_r1

private def pair_Dav {L : Type} [Lean.Grind.Field L] (a v z1 rho : L) (i j : Fin 3) : L :=
  let G := G_Dav a v z1 rho
  let lm1 := Lm1_Dav z1 rho
  let al := fun k : Fin 3 => ((1 : L) / 6) * lGet k lm1
  let gii := mGet i i G
  let gjj := mGet j j G
  let gij := mGet i j G
  al i * al j * (9 * gii * gjj * gij + 6 * (gij * gij * gij))

private theorem t_aa_dav_p01 {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    (1500 * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1)) * pair_Dav a v z1 rho 0 1 =
      a * a * (-75 * rho * rho * v * z1 - 75 * rho * rho * v - 75 * rho * v * z1 - 75 * rho * v) +
      a * (-75 * rho * rho * rho * v * z1 - 75 * rho * rho * rho * v - 75 * rho * rho * v * z1 - 75 * rho * rho * v) +
      v * v * v * (-50 * rho * rho * rho * z1 - 25 * rho * rho * rho - 50 * rho * rho * z1 - 25 * rho * rho) := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h6 : (6 : L) ≠ 0 := ofNatL_ne_zero 6 (by decide)
  have h3 : (3 : L) ≠ 0 := ofNatL_ne_zero 3 (by decide)
  let r1 := rho + 1
  let d := 5 * a * a * r1 * r1
  have hd : d ≠ 0 := by grind
  have hr2 : rho * rho ≠ 0 := by grind
  have hg_d := g_dav_mul_d a v z1 rho ha hr1
  let al0 := ((1 : L) / 6) * lGet 0 (Lm1_Dav z1 rho)
  let al1 := ((1 : L) / 6) * lGet 1 (Lm1_Dav z1 rho)
  have hal0 : 6 * al0 = 2 * z1 + 3 := by dsimp only [al0, lGet, Lm1_Dav]; grind
  have hal1 : (6 * rho * rho) * al1 = 1 + rho := by dsimp only [al1, lGet, Lm1_Dav]; grind
  have hraw : (36 * rho * rho * d * d * d) * pair_Dav a v z1 rho 0 1 =
      (2 * z1 + 3) * (1 + rho) *
        (9 * mGet 0 0 (MG_Dav a v z1 rho) * mGet 1 1 (MG_Dav a v z1 rho) * mGet 0 1 (MG_Dav a v z1 rho) +
         6 * (mGet 0 1 (MG_Dav a v z1 rho) * mGet 0 1 (MG_Dav a v z1 rho) * mGet 0 1 (MG_Dav a v z1 rho))) := by
    have hfactor : (36 * rho * rho * d * d * d) * pair_Dav a v z1 rho 0 1 =
        (6 * al0) * ((6 * rho * rho) * al1) *
          (9 * (d * mGet 0 0 (G_Dav a v z1 rho)) * (d * mGet 1 1 (G_Dav a v z1 rho)) * (d * mGet 0 1 (G_Dav a v z1 rho)) +
           6 * ((d * mGet 0 1 (G_Dav a v z1 rho)) * (d * mGet 0 1 (G_Dav a v z1 rho)) * (d * mGet 0 1 (G_Dav a v z1 rho)))) := by
      dsimp only [pair_Dav, al0, al1]
      clear hal0 hal1 hg_d hd hr2 h5 h6 h3 ha hr0 hr1
      grind
    rw [hfactor, hal0, hal1, hg_d 0 0, hg_d 1 1, hg_d 0 1]
  have hc3 : 3 * a * a * a * r1 * r1 * r1 * rho ≠ 0 := by grind
  have hmul : (3 * a * a * a * r1 * r1 * r1 * rho) * ((1500 * a * a * a * rho * r1 * r1 * r1) * pair_Dav a v z1 rho 0 1) =
      (3 * a * a * a * r1 * r1 * r1 * rho) *
        (a * a * (-75 * rho * rho * v * z1 - 75 * rho * rho * v - 75 * rho * v * z1 - 75 * rho * v) +
         a * (-75 * rho * rho * rho * v * z1 - 75 * rho * rho * rho * v - 75 * rho * rho * v * z1 - 75 * rho * rho * v) +
         v * v * v * (-50 * rho * rho * rho * z1 - 25 * rho * rho * rho - 50 * rho * rho * z1 - 25 * rho * rho)) := by
    have hcoeff : (3 * a * a * a * r1 * r1 * r1 * rho) * ((1500 * a * a * a * rho * r1 * r1 * r1) * pair_Dav a v z1 rho 0 1) =
        (36 * rho * rho * d * d * d) * pair_Dav a v z1 rho 0 1 := by
      generalize pair_Dav a v z1 rho 0 1 = X
      clear hraw hal0 hal1 hg_d hc3 hd hr2 h5 h6 h3 ha hr0 hr1
      dsimp only [d, r1]; grind
    rw [hcoeff, hraw]
    clear hcoeff hraw hal0 hal1 hg_d hc3 hd hr2 h5 h6 h3 ha hr0 hr1
    dsimp only [mGet, MG_Dav, r1]
    grind
  exact mul_left_cancel_L hc3 hmul

private theorem t_aa_dav_p02 {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    (1500 * a * a * a * (rho + 1) * (rho + 1) * (rho + 1)) * pair_Dav a v z1 rho 0 2 =
      a * a * (75 * rho * rho * rho * v * z1 + 75 * rho * rho * rho * v + 75 * rho * rho * v * z1 + 75 * rho * rho * v) +
      a * (75 * rho * rho * v * z1 + 75 * rho * rho * v + 75 * rho * v * z1 + 75 * rho * v) +
      v * v * v * (50 * rho * rho * z1 + 25 * rho * rho + 50 * rho * z1 + 25 * rho) := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h6 : (6 : L) ≠ 0 := ofNatL_ne_zero 6 (by decide)
  have h3 : (3 : L) ≠ 0 := ofNatL_ne_zero 3 (by decide)
  let r1 := rho + 1
  let d := 5 * a * a * r1 * r1
  have hd : d ≠ 0 := by grind
  have hg_d := g_dav_mul_d a v z1 rho ha hr1
  let al0 := ((1 : L) / 6) * lGet 0 (Lm1_Dav z1 rho)
  let al2 := ((1 : L) / 6) * lGet 2 (Lm1_Dav z1 rho)
  have hal0 : 6 * al0 = 2 * z1 + 3 := by dsimp only [al0, lGet, Lm1_Dav]; grind
  have hal2 : 6 * al2 = rho * (1 + rho) := by dsimp only [al2, lGet, Lm1_Dav]; grind
  have hraw : (36 * d * d * d) * pair_Dav a v z1 rho 0 2 =
      (2 * z1 + 3) * (rho * (1 + rho)) *
        (9 * mGet 0 0 (MG_Dav a v z1 rho) * mGet 2 2 (MG_Dav a v z1 rho) * mGet 0 2 (MG_Dav a v z1 rho) +
         6 * (mGet 0 2 (MG_Dav a v z1 rho) * mGet 0 2 (MG_Dav a v z1 rho) * mGet 0 2 (MG_Dav a v z1 rho))) := by
    have hfactor : (36 * d * d * d) * pair_Dav a v z1 rho 0 2 =
        (6 * al0) * (6 * al2) *
          (9 * (d * mGet 0 0 (G_Dav a v z1 rho)) * (d * mGet 2 2 (G_Dav a v z1 rho)) * (d * mGet 0 2 (G_Dav a v z1 rho)) +
           6 * ((d * mGet 0 2 (G_Dav a v z1 rho)) * (d * mGet 0 2 (G_Dav a v z1 rho)) * (d * mGet 0 2 (G_Dav a v z1 rho)))) := by
      dsimp only [pair_Dav, al0, al2]
      clear hal0 hal2 hg_d hd h5 h6 h3 ha hr0 hr1
      grind
    rw [hfactor, hal0, hal2, hg_d 0 0, hg_d 2 2, hg_d 0 2]
  have hc3 : 3 * a * a * a * r1 * r1 * r1 ≠ 0 := by grind
  have hmul : (3 * a * a * a * r1 * r1 * r1) * ((1500 * a * a * a * r1 * r1 * r1) * pair_Dav a v z1 rho 0 2) =
      (3 * a * a * a * r1 * r1 * r1) *
        (a * a * (75 * rho * rho * rho * v * z1 + 75 * rho * rho * rho * v + 75 * rho * rho * v * z1 + 75 * rho * rho * v) +
         a * (75 * rho * rho * v * z1 + 75 * rho * rho * v + 75 * rho * v * z1 + 75 * rho * v) +
         v * v * v * (50 * rho * rho * z1 + 25 * rho * rho + 50 * rho * z1 + 25 * rho)) := by
    have hcoeff : (3 * a * a * a * r1 * r1 * r1) * ((1500 * a * a * a * r1 * r1 * r1) * pair_Dav a v z1 rho 0 2) =
        (36 * d * d * d) * pair_Dav a v z1 rho 0 2 := by
      generalize pair_Dav a v z1 rho 0 2 = X
      clear hraw hal0 hal2 hg_d hc3 hd h5 h6 h3 ha hr0 hr1
      dsimp only [d, r1]; grind
    rw [hcoeff, hraw]
    clear hcoeff hraw hal0 hal2 hg_d hc3 hd h5 h6 h3 ha hr0 hr1
    dsimp only [mGet, MG_Dav, r1]
    grind
  exact mul_left_cancel_L hc3 hmul

private theorem t_aa_dav_p11 {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    (1500 * a ^ 6 * rho * (rho + 1) ^ 4) * pair_Dav a v z1 rho 1 1 =
      625 * a ^ 6 + 1875 * a ^ 5 * rho +
      a ^ 4 * (1875 * rho ^ 2 - 375 * rho * v * v * z1 + 750 * rho * v * v) +
      a ^ 3 * (625 * rho ^ 3 - 750 * rho ^ 2 * v * v * z1 + 1500 * rho ^ 2 * v * v) +
      a ^ 2 * (-375 * rho ^ 3 * v * v * z1 + 750 * rho ^ 3 * v * v - 375 * rho ^ 2 * v ^ 4 * z1 + 375 * rho ^ 2 * v ^ 4) +
      a * (-375 * rho ^ 3 * v ^ 4 * z1 + 375 * rho ^ 3 * v ^ 4) +
      v ^ 6 * (-100 * rho ^ 3 * z1 + 75 * rho ^ 3) := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h6 : (6 : L) ≠ 0 := ofNatL_ne_zero 6 (by decide)
  have h3 : (3 : L) ≠ 0 := ofNatL_ne_zero 3 (by decide)
  let r1 := rho + 1
  let d := 5 * a * a * r1 * r1
  have hd : d ≠ 0 := by grind
  have hr2 : rho * rho ≠ 0 := by grind
  have hr4 : rho * rho * rho * rho ≠ 0 := by grind
  let al1 := ((1 : L) / 6) * lGet 1 (Lm1_Dav z1 rho)
  have hal1 : (6 * rho * rho) * al1 = 1 + rho := by dsimp only [al1, lGet, Lm1_Dav]; grind
  have hg11 := g_dav_mul_d a v z1 rho ha hr1 1 1
  have hraw : (36 * rho * rho * rho * rho * d * d * d) * pair_Dav a v z1 rho 1 1 =
      15 * (1 + rho) * (1 + rho) *
        ((rho * (5 * a * a + rho * (5 * a + 2 * v * v - v * v * z1))) *
         (rho * (5 * a * a + rho * (5 * a + 2 * v * v - v * v * z1))) *
         (rho * (5 * a * a + rho * (5 * a + 2 * v * v - v * v * z1)))) := by
    have hfactor : (36 * rho * rho * rho * rho * d * d * d) * pair_Dav a v z1 rho 1 1 =
        ((6 * rho * rho) * al1) * ((6 * rho * rho) * al1) *
          (15 * ((d * mGet 1 1 (G_Dav a v z1 rho)) * (d * mGet 1 1 (G_Dav a v z1 rho)) * (d * mGet 1 1 (G_Dav a v z1 rho)))) := by
      dsimp only [pair_Dav, al1]
      generalize mGet 1 1 (G_Dav a v z1 rho) = g11
      clear hal1 hg11 hd hr2 hr4 h5 h6 h3 ha hr0 hr1
      grind
    rw [hfactor, hal1, hg11]
    dsimp only [mGet, MG_Dav]
    grind
  have hc : 3 * rho * rho * rho * r1 * r1 ≠ 0 := by grind
  have hmul : (3 * rho * rho * rho * r1 * r1) * ((1500 * a ^ 6 * rho * r1 ^ 4) * pair_Dav a v z1 rho 1 1) =
      (3 * rho * rho * rho * r1 * r1) * (625 * a ^ 6 + 1875 * a ^ 5 * rho +
        a ^ 4 * (1875 * rho ^ 2 - 375 * rho * v * v * z1 + 750 * rho * v * v) +
        a ^ 3 * (625 * rho ^ 3 - 750 * rho ^ 2 * v * v * z1 + 1500 * rho ^ 2 * v * v) +
        a ^ 2 * (-375 * rho ^ 3 * v * v * z1 + 750 * rho ^ 3 * v * v - 375 * rho ^ 2 * v ^ 4 * z1 + 375 * rho ^ 2 * v ^ 4) +
        a * (-375 * rho ^ 3 * v ^ 4 * z1 + 375 * rho ^ 3 * v ^ 4) +
        v ^ 6 * (-100 * rho ^ 3 * z1 + 75 * rho ^ 3)) := by
    have hcoeff : (3 * rho * rho * rho * r1 * r1) * ((1500 * a ^ 6 * rho * r1 ^ 4) * pair_Dav a v z1 rho 1 1) =
        (36 * rho * rho * rho * rho * d * d * d) * pair_Dav a v z1 rho 1 1 := by
      generalize pair_Dav a v z1 rho 1 1 = X
      clear hraw hal1 hg11 hc hd hr2 hr4 h5 h6 h3 ha hr0 hr1
      simp only [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]
      dsimp only [d, r1]; grind
    rw [hcoeff, hraw]
    clear hcoeff hraw hal1 hg11 hc hd hr2 hr4 h5 h6 h3 ha hr0 hr1
    dsimp only [r1]; grind
  exact mul_left_cancel_L hc hmul

private theorem t_aa_dav_p12 {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    (1500 * a ^ 6 * (rho + 1) ^ 4) * pair_Dav a v z1 rho 1 2 =
      625 * a ^ 6 * rho ^ 2 + a ^ 5 * (375 * rho ^ 3 - 1125 * rho ^ 2 + 375 * rho) +
      a ^ 4 * (-75 * rho ^ 3 * v ^ 2 * z1 + 150 * rho ^ 3 * v ^ 2 - 375 * rho ^ 3 +
        225 * rho ^ 2 * v ^ 2 * z1 - 450 * rho ^ 2 * v ^ 2 + 1125 * rho ^ 2 -
        75 * rho * v ^ 2 * z1 + 150 * rho * v ^ 2 - 375 * rho) +
      a ^ 3 * (150 * rho ^ 3 * v ^ 2 * z1 - 300 * rho ^ 3 * v ^ 2 - 450 * rho ^ 2 * v ^ 2 * z1 +
        900 * rho ^ 2 * v ^ 2 - 625 * rho ^ 2 + 150 * rho * v ^ 2 * z1 - 300 * rho * v ^ 2) +
      a ^ 2 * (75 * rho ^ 3 * v ^ 4 * z1 - 75 * rho ^ 3 * v ^ 4 - 225 * rho ^ 2 * v ^ 4 * z1 +
        225 * rho ^ 2 * v ^ 4 + 375 * rho ^ 2 * v ^ 2 * z1 - 750 * rho ^ 2 * v ^ 2 +
        75 * rho * v ^ 4 * z1 - 75 * rho * v ^ 4) +
      a * (375 * rho ^ 2 * v ^ 4 * z1 - 375 * rho ^ 2 * v ^ 4) +
      v ^ 6 * (100 * rho ^ 2 * z1 - 75 * rho ^ 2) := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h6 : (6 : L) ≠ 0 := ofNatL_ne_zero 6 (by decide)
  have h3 : (3 : L) ≠ 0 := ofNatL_ne_zero 3 (by decide)
  let r1 := rho + 1
  let d := 5 * a * a * r1 * r1
  have hd : d ≠ 0 := by grind
  have hr2 : rho * rho ≠ 0 := by grind
  have hg_d := g_dav_mul_d a v z1 rho ha hr1
  let al1 := ((1 : L) / 6) * lGet 1 (Lm1_Dav z1 rho)
  let al2 := ((1 : L) / 6) * lGet 2 (Lm1_Dav z1 rho)
  have hal1 : (6 * rho * rho) * al1 = 1 + rho := by dsimp only [al1, lGet, Lm1_Dav]; grind
  have hal2 : 6 * al2 = rho * (1 + rho) := by dsimp only [al2, lGet, Lm1_Dav]; grind
  have hraw : (36 * rho * rho * d * d * d) * pair_Dav a v z1 rho 1 2 =
      (1 + rho) * (rho * (1 + rho)) *
        (9 * mGet 1 1 (MG_Dav a v z1 rho) * mGet 2 2 (MG_Dav a v z1 rho) * mGet 1 2 (MG_Dav a v z1 rho) +
         6 * (mGet 1 2 (MG_Dav a v z1 rho) * mGet 1 2 (MG_Dav a v z1 rho) * mGet 1 2 (MG_Dav a v z1 rho))) := by
    have hfactor : (36 * rho * rho * d * d * d) * pair_Dav a v z1 rho 1 2 =
        ((6 * rho * rho) * al1) * (6 * al2) *
          (9 * (d * mGet 1 1 (G_Dav a v z1 rho)) * (d * mGet 2 2 (G_Dav a v z1 rho)) * (d * mGet 1 2 (G_Dav a v z1 rho)) +
           6 * ((d * mGet 1 2 (G_Dav a v z1 rho)) * (d * mGet 1 2 (G_Dav a v z1 rho)) * (d * mGet 1 2 (G_Dav a v z1 rho)))) := by
      dsimp only [pair_Dav, al1, al2]
      clear hal1 hal2 hg_d hd hr2 h5 h6 h3 ha hr0 hr1
      grind
    rw [hfactor, hal1, hal2, hg_d 1 1, hg_d 2 2, hg_d 1 2]
  have hc : 3 * rho * rho * r1 * r1 ≠ 0 := by grind
  have hmul : (3 * rho * rho * r1 * r1) * ((1500 * a ^ 6 * r1 ^ 4) * pair_Dav a v z1 rho 1 2) =
      (3 * rho * rho * r1 * r1) * (625 * a ^ 6 * rho ^ 2 + a ^ 5 * (375 * rho ^ 3 - 1125 * rho ^ 2 + 375 * rho) +
        a ^ 4 * (-75 * rho ^ 3 * v ^ 2 * z1 + 150 * rho ^ 3 * v ^ 2 - 375 * rho ^ 3 +
          225 * rho ^ 2 * v ^ 2 * z1 - 450 * rho ^ 2 * v ^ 2 + 1125 * rho ^ 2 -
          75 * rho * v ^ 2 * z1 + 150 * rho * v ^ 2 - 375 * rho) +
        a ^ 3 * (150 * rho ^ 3 * v ^ 2 * z1 - 300 * rho ^ 3 * v ^ 2 - 450 * rho ^ 2 * v ^ 2 * z1 +
          900 * rho ^ 2 * v ^ 2 - 625 * rho ^ 2 + 150 * rho * v ^ 2 * z1 - 300 * rho * v ^ 2) +
        a ^ 2 * (75 * rho ^ 3 * v ^ 4 * z1 - 75 * rho ^ 3 * v ^ 4 - 225 * rho ^ 2 * v ^ 4 * z1 +
          225 * rho ^ 2 * v ^ 4 + 375 * rho ^ 2 * v ^ 2 * z1 - 750 * rho ^ 2 * v ^ 2 +
          75 * rho * v ^ 4 * z1 - 75 * rho * v ^ 4) +
        a * (375 * rho ^ 2 * v ^ 4 * z1 - 375 * rho ^ 2 * v ^ 4) +
        v ^ 6 * (100 * rho ^ 2 * z1 - 75 * rho ^ 2)) := by
    have hcoeff : (3 * rho * rho * r1 * r1) * ((1500 * a ^ 6 * r1 ^ 4) * pair_Dav a v z1 rho 1 2) =
        (36 * rho * rho * d * d * d) * pair_Dav a v z1 rho 1 2 := by
      generalize pair_Dav a v z1 rho 1 2 = X
      clear hraw hal1 hal2 hg_d hc hd hr2 h5 h6 h3 ha hr0 hr1
      simp only [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]
      dsimp only [d, r1]; grind
    rw [hcoeff, hraw]
    clear hcoeff hraw hal1 hal2 hg_d hc hd hr2 h5 h6 h3 ha hr0 hr1
    dsimp only [mGet, MG_Dav, r1]; grind
  exact mul_left_cancel_L hc hmul

private theorem t_aa_dav_p22 {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr1 : rho + 1 ≠ 0) :
    (1500 * a ^ 6 * (rho + 1) ^ 4) * pair_Dav a v z1 rho 2 2 =
      625 * a ^ 6 * rho ^ 5 + 1875 * a ^ 5 * rho ^ 4 +
      a ^ 4 * (-375 * rho ^ 4 * v ^ 2 * z1 + 750 * rho ^ 4 * v ^ 2 + 1875 * rho ^ 3) +
      a ^ 3 * (-750 * rho ^ 3 * v ^ 2 * z1 + 1500 * rho ^ 3 * v ^ 2 + 625 * rho ^ 2) +
      a ^ 2 * (-375 * rho ^ 3 * v ^ 4 * z1 + 375 * rho ^ 3 * v ^ 4 - 375 * rho ^ 2 * v ^ 2 * z1 + 750 * rho ^ 2 * v ^ 2) +
      a * (-375 * rho ^ 2 * v ^ 4 * z1 + 375 * rho ^ 2 * v ^ 4) +
      v ^ 6 * (-100 * rho ^ 2 * z1 + 75 * rho ^ 2) := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h6 : (6 : L) ≠ 0 := ofNatL_ne_zero 6 (by decide)
  have h3 : (3 : L) ≠ 0 := ofNatL_ne_zero 3 (by decide)
  let r1 := rho + 1
  let d := 5 * a * a * r1 * r1
  have hd : d ≠ 0 := by grind
  let al2 := ((1 : L) / 6) * lGet 2 (Lm1_Dav z1 rho)
  have hal2 : 6 * al2 = rho * (1 + rho) := by dsimp only [al2, lGet, Lm1_Dav]; grind
  have hg22 := g_dav_mul_d a v z1 rho ha hr1 2 2
  have hraw : (36 * d * d * d) * pair_Dav a v z1 rho 2 2 =
      15 * (rho * (1 + rho)) * (rho * (1 + rho)) *
        ((5 * a * a * rho + (5 * a + 2 * v * v - v * v * z1)) *
         (5 * a * a * rho + (5 * a + 2 * v * v - v * v * z1)) *
         (5 * a * a * rho + (5 * a + 2 * v * v - v * v * z1))) := by
    have hfactor : (36 * d * d * d) * pair_Dav a v z1 rho 2 2 =
        (6 * al2) * (6 * al2) *
          (15 * ((d * mGet 2 2 (G_Dav a v z1 rho)) * (d * mGet 2 2 (G_Dav a v z1 rho)) * (d * mGet 2 2 (G_Dav a v z1 rho)))) := by
      dsimp only [pair_Dav, al2]
      generalize mGet 2 2 (G_Dav a v z1 rho) = g22
      clear hal2 hg22 hd h5 h6 h3 ha hr1
      grind
    rw [hfactor, hal2, hg22]
    dsimp only [mGet, MG_Dav]
    grind
  have hc : 3 * r1 * r1 ≠ 0 := by grind
  have hmul : (3 * r1 * r1) * ((1500 * a ^ 6 * r1 ^ 4) * pair_Dav a v z1 rho 2 2) =
      (3 * r1 * r1) * (625 * a ^ 6 * rho ^ 5 + 1875 * a ^ 5 * rho ^ 4 +
        a ^ 4 * (-375 * rho ^ 4 * v ^ 2 * z1 + 750 * rho ^ 4 * v ^ 2 + 1875 * rho ^ 3) +
        a ^ 3 * (-750 * rho ^ 3 * v ^ 2 * z1 + 1500 * rho ^ 3 * v ^ 2 + 625 * rho ^ 2) +
        a ^ 2 * (-375 * rho ^ 3 * v ^ 4 * z1 + 375 * rho ^ 3 * v ^ 4 - 375 * rho ^ 2 * v ^ 2 * z1 + 750 * rho ^ 2 * v ^ 2) +
        a * (-375 * rho ^ 2 * v ^ 4 * z1 + 375 * rho ^ 2 * v ^ 4) +
        v ^ 6 * (-100 * rho ^ 2 * z1 + 75 * rho ^ 2)) := by
    have hcoeff : (3 * r1 * r1) * ((1500 * a ^ 6 * r1 ^ 4) * pair_Dav a v z1 rho 2 2) =
        (36 * d * d * d) * pair_Dav a v z1 rho 2 2 := by
      generalize pair_Dav a v z1 rho 2 2 = X
      clear hraw hal2 hg22 hc hd h5 h6 h3 ha hr1
      simp only [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]
      dsimp only [d, r1]; grind
    rw [hcoeff, hraw]
    clear hcoeff hraw hal2 hg22 hc hd h5 h6 h3 ha hr1
    dsimp only [r1]; grind
  exact mul_left_cancel_L hc hmul

private theorem t_aa_Dav_cleared {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    1500 * a * a * a * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1) * (rho + 1) * t_aa_Dav a v z1 rho =
      a * a * a * a * a * a * (625 * rho ^ 6 + 100 * rho ^ 5 * z1 + 175 * rho ^ 5 + 400 * rho ^ 4 * z1 +
        700 * rho ^ 4 + 600 * rho ^ 3 * z1 + 2300 * rho ^ 3 + 400 * rho ^ 2 * z1 + 700 * rho ^ 2 +
        100 * rho * z1 + 175 * rho + 625) +
      a * a * a * a * a * (150 * rho ^ 5 * v * z1 + 150 * rho ^ 5 * v + 1875 * rho ^ 5 +
        300 * rho ^ 4 * v * z1 + 300 * rho ^ 4 * v + 750 * rho ^ 4 - 2250 * rho ^ 3 -
        300 * rho ^ 2 * v * z1 - 300 * rho ^ 2 * v + 750 * rho ^ 2 - 150 * rho * v * z1 -
        150 * rho * v + 1875 * rho) +
      a * a * a * a * (-375 * rho ^ 5 * v * v * z1 + 750 * rho ^ 5 * v * v - 150 * rho ^ 4 * v * v * z1 +
        300 * rho ^ 4 * v * v + 1125 * rho ^ 4 + 450 * rho ^ 3 * v * v * z1 - 900 * rho ^ 3 * v * v +
        2250 * rho ^ 3 - 150 * rho ^ 2 * v * v * z1 + 300 * rho ^ 2 * v * v + 1125 * rho ^ 2 -
        375 * rho * v * v * z1 + 750 * rho * v * v) +
      a * a * a * (-450 * rho ^ 4 * v * v * z1 + 900 * rho ^ 4 * v * v - 900 * rho ^ 3 * v * v * z1 +
        1800 * rho ^ 3 * v * v - 450 * rho ^ 2 * v * v * z1 + 900 * rho ^ 2 * v * v) +
      a * a * (-225 * rho ^ 4 * v * v * v * v * z1 + 225 * rho ^ 4 * v * v * v * v -
        450 * rho ^ 3 * v * v * v * v * z1 + 450 * rho ^ 3 * v * v * v * v -
        225 * rho ^ 2 * v * v * v * v * z1 + 225 * rho ^ 2 * v * v * v * v) := by
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h6 : (6 : L) ≠ 0 := ofNatL_ne_zero 6 (by decide)
  let r1 := rho + 1
  have hsym10 : pair_Dav a v z1 rho 1 0 = pair_Dav a v z1 rho 0 1 := by
    dsimp only [pair_Dav, mGet, G_Dav, MG_Dav, lGet, Lm1_Dav]; grind
  have hsym20 : pair_Dav a v z1 rho 2 0 = pair_Dav a v z1 rho 0 2 := by
    dsimp only [pair_Dav, mGet, G_Dav, MG_Dav, lGet, Lm1_Dav]; grind
  have hsym21 : pair_Dav a v z1 rho 2 1 = pair_Dav a v z1 rho 1 2 := by
    dsimp only [pair_Dav, mGet, G_Dav, MG_Dav, lGet, Lm1_Dav]; grind
  have h00 : 1500 * pair_Dav a v z1 rho 0 0 = 100 * z1 + 175 := by
    dsimp only [pair_Dav, mGet, G_Dav, MG_Dav, lGet, Lm1_Dav]
    have hg00 : a * a * (rho + 1) * (rho + 1) * (2 - z1) / (5 * a * a * (rho + 1) * (rho + 1)) = (2 - z1) / 5 := by grind
    rw [hg00]
    clear hg00 hsym10 hsym20 hsym21 ha hr0 hr1
    grind
  have h01 := t_aa_dav_p01 a v z1 rho hz ha hr0 hr1
  have h02 := t_aa_dav_p02 a v z1 rho hz ha hr0 hr1
  have h11 := t_aa_dav_p11 a v z1 rho hz ha hr0 hr1
  have h12 := t_aa_dav_p12 a v z1 rho hz ha hr0 hr1
  have h22 := t_aa_dav_p22 a v z1 rho hz ha hr1
  have hreorg : t_aa_Dav a v z1 rho = pair_Dav a v z1 rho 0 0 + 2 * pair_Dav a v z1 rho 0 1 + 2 * pair_Dav a v z1 rho 0 2 +
      pair_Dav a v z1 rho 1 1 + 2 * pair_Dav a v z1 rho 1 2 + pair_Dav a v z1 rho 2 2 := by
    change pair_Dav a v z1 rho 0 0 + pair_Dav a v z1 rho 0 1 + pair_Dav a v z1 rho 0 2 +
        (pair_Dav a v z1 rho 1 0 + pair_Dav a v z1 rho 1 1 + pair_Dav a v z1 rho 1 2) +
        (pair_Dav a v z1 rho 2 0 + pair_Dav a v z1 rho 2 1 + pair_Dav a v z1 rho 2 2) = _
    rw [hsym10, hsym20, hsym21]
    clear h00 h01 h02 h11 h12 h22 h5 h6 ha hr0 hr1
    grind
  rw [hreorg]
  have hsplit : 1500 * a * a * a * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1) * (rho + 1) *
        (pair_Dav a v z1 rho 0 0 + 2 * pair_Dav a v z1 rho 0 1 + 2 * pair_Dav a v z1 rho 0 2 +
          pair_Dav a v z1 rho 1 1 + 2 * pair_Dav a v z1 rho 1 2 + pair_Dav a v z1 rho 2 2) =
      a ^ 6 * rho * r1 ^ 4 * (1500 * pair_Dav a v z1 rho 0 0) +
      2 * a ^ 3 * r1 * ((1500 * a * a * a * rho * r1 * r1 * r1) * pair_Dav a v z1 rho 0 1) +
      2 * a ^ 3 * rho * r1 * ((1500 * a * a * a * r1 * r1 * r1) * pair_Dav a v z1 rho 0 2) +
      ((1500 * a ^ 6 * rho * r1 ^ 4) * pair_Dav a v z1 rho 1 1) +
      2 * rho * ((1500 * a ^ 6 * r1 ^ 4) * pair_Dav a v z1 rho 1 2) +
      rho * ((1500 * a ^ 6 * r1 ^ 4) * pair_Dav a v z1 rho 2 2) := by
    clear h00 h01 h02 h11 h12 h22 hreorg hsym10 hsym20 hsym21 h5 h6 ha hr0 hr1
    dsimp only [r1]
    grind
  rw [hsplit, h00, h01, h02, h11, h12, h22]
  clear hsplit h00 h01 h02 h11 h12 h22 hreorg hsym10 hsym20 hsym21 h5 h6 ha hr0 hr1
  dsimp only [r1]
  grind

private theorem ev2_plus_half_taa_cleared {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    (120 * a * a * rho * (rho + 1) * (rho + 1)) * (EV2_Dav a v z1 rho + ((1 : L) / 2) * t_aa_Dav a v z1 rho) =
      15 * a ^ 2 * rho ^ 4 - 34 * a ^ 2 * rho ^ 3 + 22 * a ^ 2 * rho ^ 2 - 34 * a ^ 2 * rho +
      15 * a ^ 2 + 6 * a * rho ^ 3 * v + 45 * a * rho ^ 3 - 30 * a * rho ^ 2 - 6 * a * rho * v +
      45 * a * rho + 18 * rho ^ 3 * v ^ 2 - 12 * rho ^ 2 * v ^ 2 + 18 * rho * v ^ 2 +
      z1 * (3 * a ^ 2 * rho ^ 3 + 6 * a ^ 2 * rho ^ 2 + 3 * a ^ 2 * rho +
        6 * a * rho ^ 3 * v - 6 * a * rho * v - 9 * rho ^ 3 * v ^ 2 + 6 * rho ^ 2 * v ^ 2 - 9 * rho * v ^ 2) := by
  have hev := EV2_Dav_cleared a v z1 rho hz ha hr0 hr1
  have hta := t_aa_Dav_cleared a v z1 rho hz ha hr0 hr1
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h25 : (25 : L) ≠ 0 := ofNatL_ne_zero 25 (by decide)
  have h2 : (2 : L) ≠ 0 := ofNatL_ne_zero 2 (by decide)
  let F := 25 * a ^ 4 * (rho + 1) ^ 2
  have hF : F ≠ 0 := by grind
  have hstep1 : F * ((120 * a * a * rho * (rho + 1) * (rho + 1)) * (EV2_Dav a v z1 rho + ((1 : L) / 2) * t_aa_Dav a v z1 rho)) =
      5 * a * a * (rho + 1) * (600 * a * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1) * EV2_Dav a v z1 rho) +
        (1500 * a * a * a * a * a * a * rho * (rho + 1) * (rho + 1) * (rho + 1) * (rho + 1) * t_aa_Dav a v z1 rho) := by
    generalize EV2_Dav a v z1 rho = E
    generalize t_aa_Dav a v z1 rho = T
    clear hev hta hF h5 h25 ha hr0 hr1
    dsimp only [F]
    grind
  have hbig : F * ((120 * a * a * rho * (rho + 1) * (rho + 1)) * (EV2_Dav a v z1 rho + ((1 : L) / 2) * t_aa_Dav a v z1 rho)) =
      F * (15 * a ^ 2 * rho ^ 4 - 34 * a ^ 2 * rho ^ 3 + 22 * a ^ 2 * rho ^ 2 - 34 * a ^ 2 * rho +
        15 * a ^ 2 + 6 * a * rho ^ 3 * v + 45 * a * rho ^ 3 - 30 * a * rho ^ 2 - 6 * a * rho * v +
        45 * a * rho + 18 * rho ^ 3 * v ^ 2 - 12 * rho ^ 2 * v ^ 2 + 18 * rho * v ^ 2 +
        z1 * (3 * a ^ 2 * rho ^ 3 + 6 * a ^ 2 * rho ^ 2 + 3 * a ^ 2 * rho +
          6 * a * rho ^ 3 * v - 6 * a * rho * v - 9 * rho ^ 3 * v ^ 2 + 6 * rho ^ 2 * v ^ 2 - 9 * rho * v ^ 2)) := by
    rw [hstep1, hev, hta]
    clear hstep1 hev hta hF h5 h25 h2 ha hr0 hr1
    dsimp only [F]
    grind
  exact mul_left_cancel_L hF hbig

def A0_DavL {L : Type} [Lean.Grind.Field L] (a v bB dS beta c : L) (z1 : L) : L :=
  bB * bB / 5 - c - 7 / 120 + dS * dS / (8 * a) + dS * dS * (v * v) / (20 * (a * a)) +
    bB * dS * v / (5 * a) - beta * dS / (2 * a) + beta * beta / (2 * a) +
  z1 * (-(bB * bB) / 10 + bB / 10 - bB * dS * v / (10 * a) + dS * v / (20 * a) -
    dS * dS * (v * v) / (40 * (a * a)))

def A1_DavL {L : Type} [Lean.Grind.Field L] (a v bB dS beta c : L) (z1 : L) : L :=
  2 * (bB * bB) / 5 - 2 * c - 7 / 60 + dS * dS / 2 - dS * dS / (4 * a) -
    dS * dS * (v * v) / (10 * (a * a)) + dS / 2 - dS / (2 * a) -
    dS * (v * v) / (5 * (a * a)) + beta * beta / a +
  z1 * (-(bB * bB) / 5 + bB / 5 + dS * dS * (v * v) / (20 * (a * a)) +
    dS * (v * v) / (10 * (a * a)))

def A2_DavL {L : Type} [Lean.Grind.Field L] (a v bB dS beta c : L) (z1 : L) : L :=
  bB * bB / 5 - c - 7 / 120 + dS * dS / (8 * a) + dS * dS * (v * v) / (20 * (a * a)) -
    bB * dS * v / (5 * a) + beta * dS / (2 * a) + beta * beta / (2 * a) +
  z1 * (-(bB * bB) / 10 + bB / 10 + bB * dS * v / (10 * a) - dS * v / (20 * a) -
    dS * dS * (v * v) / (40 * (a * a)))

private theorem Gva_Dav_cleared {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v z1 rho : L) (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    let G := G_Dav a v z1 rho
    let lm1 := Lm1_Dav z1 rho
    let va := fun j : Fin 3 => ((1 : L) / 6) * lGet j lm1 * mGet j j G
    let Gva := fun i : Fin 3 => mGet i 0 G * va 0 + mGet i 1 G * va 1 + mGet i 2 G * va 2
    let S := 30 * a * a * (rho + 1) * (rho + 1)
    S * Gva 0 = a * a * z1 + a * a + a * v * z1 - 2 * a * v +
        rho * rho * (a * a * z1 + a * a - a * v * z1 + 2 * a * v) + rho * (2 * a * a * z1 + 2 * a * a) ∧
    S * Gva 1 = 5 * a * a + rho * rho * (5 * a * a - a * v * z1 - a * v - 5 * a + v * v * z1 - 2 * v * v) +
        rho * (-5 * a * a - a * v * z1 - a * v + 10 * a - 2 * v * v * z1 + 4 * v * v) ∧
    S * Gva 2 = 5 * a * a * rho * rho + 5 * a * a + a * v * z1 + a * v - 5 * a +
        rho * (-5 * a * a + a * v * z1 + a * v + 10 * a - 2 * v * v * z1 + 4 * v * v) + v * v * z1 - 2 * v * v := by
  dsimp only
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h6 : (6 : L) ≠ 0 := ofNatL_ne_zero 6 (by decide)
  let r1 := rho + 1
  let d := 5 * a * a * r1 * r1
  have hd : d ≠ 0 := by grind
  have hr2 : rho * rho ≠ 0 := by grind
  have hrd : rho * rho * d ≠ 0 := by grind
  have hg_d := g_dav_mul_d a v z1 rho ha hr1
  let va := fun j : Fin 3 => ((1 : L) / 6) * lGet j (Lm1_Dav z1 rho) * mGet j j (G_Dav a v z1 rho)
  have hva0 : (6 * rho * rho * d) * va 0 = rho * rho * (2 * z1 + 3) * mGet 0 0 (MG_Dav a v z1 rho) := by
    have h0 : (6 * rho * rho * d) * va 0 = rho * rho * (2 * z1 + 3) * (d * mGet 0 0 (G_Dav a v z1 rho)) := by
      dsimp only [va, lGet, Lm1_Dav]
      generalize mGet 0 0 (G_Dav a v z1 rho) = g00
      clear hg_d hrd hr2 hd h5 ha hr0 hr1
      grind
    rw [h0, hg_d 0 0]
  have hva1 : (6 * rho * rho * d) * va 1 = (1 + rho) * mGet 1 1 (MG_Dav a v z1 rho) := by
    have h1 : (6 * rho * rho * d) * va 1 = (1 + rho) * (d * mGet 1 1 (G_Dav a v z1 rho)) := by
      dsimp only [va, lGet, Lm1_Dav]
      generalize mGet 1 1 (G_Dav a v z1 rho) = g11
      clear hva0 hg_d hrd hd h5 ha hr0 hr1
      grind
    rw [h1, hg_d 1 1]
  have hva2 : (6 * rho * rho * d) * va 2 = rho * rho * rho * (1 + rho) * mGet 2 2 (MG_Dav a v z1 rho) := by
    have h2 : (6 * rho * rho * d) * va 2 = rho * rho * rho * (1 + rho) * (d * mGet 2 2 (G_Dav a v z1 rho)) := by
      dsimp only [va, lGet, Lm1_Dav]
      generalize mGet 2 2 (G_Dav a v z1 rho) = g22
      clear hva0 hva1 hg_d hrd hr2 hd h5 ha hr0 hr1
      grind
    rw [h2, hg_d 2 2]
  refine ⟨?_, ?_, ?_⟩
  · have hmul : (rho * rho * d) * ((30 * a * a * (rho + 1) * (rho + 1)) *
        (mGet 0 0 (G_Dav a v z1 rho) * va 0 + mGet 0 1 (G_Dav a v z1 rho) * va 1 + mGet 0 2 (G_Dav a v z1 rho) * va 2)) =
        (rho * rho * d) * (a * a * z1 + a * a + a * v * z1 - 2 * a * v +
          rho * rho * (a * a * z1 + a * a - a * v * z1 + 2 * a * v) + rho * (2 * a * a * z1 + 2 * a * a)) := by
      have hfac : (rho * rho * d) * ((30 * a * a * (rho + 1) * (rho + 1)) *
            (mGet 0 0 (G_Dav a v z1 rho) * va 0 + mGet 0 1 (G_Dav a v z1 rho) * va 1 + mGet 0 2 (G_Dav a v z1 rho) * va 2)) =
          (d * mGet 0 0 (G_Dav a v z1 rho)) * ((6 * rho * rho * d) * va 0) +
          (d * mGet 0 1 (G_Dav a v z1 rho)) * ((6 * rho * rho * d) * va 1) +
          (d * mGet 0 2 (G_Dav a v z1 rho)) * ((6 * rho * rho * d) * va 2) := by
        generalize mGet 0 0 (G_Dav a v z1 rho) = g00
        generalize mGet 0 1 (G_Dav a v z1 rho) = g01
        generalize mGet 0 2 (G_Dav a v z1 rho) = g02
        generalize va 0 = v0; generalize va 1 = v1; generalize va 2 = v2
        clear hva0 hva1 hva2 hg_d hrd hr2 hd h5 h6 ha hr0 hr1
        dsimp only [d, r1]; grind
      rw [hfac, hg_d 0 0, hg_d 0 1, hg_d 0 2, hva0, hva1, hva2]
      clear hfac hva0 hva1 hva2 hg_d hrd hr2 hd h5 h6 ha hr0 hr1
      dsimp only [mGet, MG_Dav, d, r1]
      grind
    exact mul_left_cancel_L hrd hmul
  · have hmul : (rho * rho * d) * ((30 * a * a * (rho + 1) * (rho + 1)) *
        (mGet 1 0 (G_Dav a v z1 rho) * va 0 + mGet 1 1 (G_Dav a v z1 rho) * va 1 + mGet 1 2 (G_Dav a v z1 rho) * va 2)) =
        (rho * rho * d) * (5 * a * a + rho * rho * (5 * a * a - a * v * z1 - a * v - 5 * a + v * v * z1 - 2 * v * v) +
          rho * (-5 * a * a - a * v * z1 - a * v + 10 * a - 2 * v * v * z1 + 4 * v * v)) := by
      have hfac : (rho * rho * d) * ((30 * a * a * (rho + 1) * (rho + 1)) *
            (mGet 1 0 (G_Dav a v z1 rho) * va 0 + mGet 1 1 (G_Dav a v z1 rho) * va 1 + mGet 1 2 (G_Dav a v z1 rho) * va 2)) =
          (d * mGet 1 0 (G_Dav a v z1 rho)) * ((6 * rho * rho * d) * va 0) +
          (d * mGet 1 1 (G_Dav a v z1 rho)) * ((6 * rho * rho * d) * va 1) +
          (d * mGet 1 2 (G_Dav a v z1 rho)) * ((6 * rho * rho * d) * va 2) := by
        generalize mGet 1 0 (G_Dav a v z1 rho) = g10
        generalize mGet 1 1 (G_Dav a v z1 rho) = g11
        generalize mGet 1 2 (G_Dav a v z1 rho) = g12
        generalize va 0 = v0; generalize va 1 = v1; generalize va 2 = v2
        clear hva0 hva1 hva2 hg_d hrd hr2 hd h5 h6 ha hr0 hr1
        dsimp only [d, r1]; grind
      rw [hfac, hg_d 1 0, hg_d 1 1, hg_d 1 2, hva0, hva1, hva2]
      clear hfac hva0 hva1 hva2 hg_d hrd hr2 hd h5 h6 ha hr0 hr1
      dsimp only [mGet, MG_Dav, d, r1]
      grind
    exact mul_left_cancel_L hrd hmul
  · have hmul : (rho * rho * d) * ((30 * a * a * (rho + 1) * (rho + 1)) *
        (mGet 2 0 (G_Dav a v z1 rho) * va 0 + mGet 2 1 (G_Dav a v z1 rho) * va 1 + mGet 2 2 (G_Dav a v z1 rho) * va 2)) =
        (rho * rho * d) * (5 * a * a * rho * rho + 5 * a * a + a * v * z1 + a * v - 5 * a +
          rho * (-5 * a * a + a * v * z1 + a * v + 10 * a - 2 * v * v * z1 + 4 * v * v) + v * v * z1 - 2 * v * v) := by
      have hfac : (rho * rho * d) * ((30 * a * a * (rho + 1) * (rho + 1)) *
            (mGet 2 0 (G_Dav a v z1 rho) * va 0 + mGet 2 1 (G_Dav a v z1 rho) * va 1 + mGet 2 2 (G_Dav a v z1 rho) * va 2)) =
          (d * mGet 2 0 (G_Dav a v z1 rho)) * ((6 * rho * rho * d) * va 0) +
          (d * mGet 2 1 (G_Dav a v z1 rho)) * ((6 * rho * rho * d) * va 1) +
          (d * mGet 2 2 (G_Dav a v z1 rho)) * ((6 * rho * rho * d) * va 2) := by
        generalize mGet 2 0 (G_Dav a v z1 rho) = g20
        generalize mGet 2 1 (G_Dav a v z1 rho) = g21
        generalize mGet 2 2 (G_Dav a v z1 rho) = g22
        generalize va 0 = v0; generalize va 1 = v1; generalize va 2 = v2
        clear hva0 hva1 hva2 hg_d hrd hr2 hd h5 h6 ha hr0 hr1
        dsimp only [d, r1]; grind
      rw [hfac, hg_d 2 0, hg_d 2 1, hg_d 2 2, hva0, hva1, hva2]
      clear hfac hva0 hva1 hva2 hg_d hrd hr2 hd h5 h6 ha hr0 hr1
      dsimp only [mGet, MG_Dav, d, r1]
      grind
    exact mul_left_cancel_L hrd hmul

private theorem A_DavL_cleared {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (a v bB dS beta c z1 : L) (ha : a ≠ 0) :
    (120 * a * a) * A0_DavL a v bB dS beta c z1 =
      (24 * a * a * bB * bB - 120 * a * a * c - 7 * a * a + 15 * a * dS * dS +
      6 * dS * dS * v * v + 24 * a * bB * dS * v - 60 * a * beta * dS + 60 * a * beta * beta +
      z1 * (-12 * a * a * bB * bB + 12 * a * a * bB - 12 * a * bB * dS * v + 6 * a * dS * v - 3 * dS * dS * v * v)) ∧
    (120 * a * a) * A1_DavL a v bB dS beta c z1 =
      (48 * a * a * bB * bB - 240 * a * a * c - 14 * a * a + 60 * a * a * dS * dS - 30 * a * dS * dS -
      12 * dS * dS * v * v + 60 * a * a * dS - 60 * a * dS - 24 * dS * v * v + 120 * a * beta * beta +
      z1 * (-24 * a * a * bB * bB + 24 * a * a * bB + 6 * dS * dS * v * v + 12 * dS * v * v)) ∧
    (120 * a * a) * A2_DavL a v bB dS beta c z1 =
      (24 * a * a * bB * bB - 120 * a * a * c - 7 * a * a + 15 * a * dS * dS +
      6 * dS * dS * v * v - 24 * a * bB * dS * v + 60 * a * beta * dS + 60 * a * beta * beta +
      z1 * (-12 * a * a * bB * bB + 12 * a * a * bB + 12 * a * bB * dS * v - 6 * a * dS * v - 3 * dS * dS * v * v)) := by
  have h120 : (120 : L) ≠ 0 := ofNatL_ne_zero 120 (by decide)
  have h60 : (60 : L) ≠ 0 := ofNatL_ne_zero 60 (by decide)
  have h40 : (40 : L) ≠ 0 := ofNatL_ne_zero 40 (by decide)
  have h20 : (20 : L) ≠ 0 := ofNatL_ne_zero 20 (by decide)
  have h10 : (10 : L) ≠ 0 := ofNatL_ne_zero 10 (by decide)
  have h8 : (8 : L) ≠ 0 := ofNatL_ne_zero 8 (by decide)
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h4 : (4 : L) ≠ 0 := ofNatL_ne_zero 4 (by decide)
  have h2 : (2 : L) ≠ 0 := ofNatL_ne_zero 2 (by decide)
  have h40aa : 40 * (a * a) ≠ 0 := by grind
  have h20aa : 20 * (a * a) ≠ 0 := by grind
  have h10aa : 10 * (a * a) ≠ 0 := by grind
  have h5aa : 5 * (a * a) ≠ 0 := by grind
  have h20a : 20 * a ≠ 0 := by grind
  have h10a : 10 * a ≠ 0 := by grind
  have h8a : 8 * a ≠ 0 := by grind
  have h5a : 5 * a ≠ 0 := by grind
  have h4a : 4 * a ≠ 0 := by grind
  have h2a : 2 * a ≠ 0 := by grind
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [A0_DavL]; grind
  · dsimp only [A1_DavL]; grind
  · dsimp only [A2_DavL]; grind

/-- Exact polynomial identity in `L`:
`(ρ + 1)² (c₁(D_{a,v}((2)), b) - c) = A₀ + A₁ ρ + A₂ ρ²`. -/
theorem c1_Dav_poly_eq {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {a v z1 rho bB dS beta c : L} (hz : z1 ^ 2 + z1 - 1 = 0)
    (ha : a ≠ 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0) :
    (rho + 1) * (rho + 1) * (c1_Dav_wick a v z1 rho bB (1 + dS) beta - c) =
      A0_DavL a v bB dS beta c z1 + A1_DavL a v bB dS beta c z1 * rho +
        A2_DavL a v bB dS beta c z1 * (rho * rho) := by
  have h120 : (120 : L) ≠ 0 := ofNatL_ne_zero 120 (by decide)
  have h5 : (5 : L) ≠ 0 := ofNatL_ne_zero 5 (by decide)
  have h2 : (2 : L) ≠ 0 := ofNatL_ne_zero 2 (by decide)
  have haa : a * a ≠ 0 := by grind
  have hrr : rho * rho ≠ 0 := by grind
  have har : a * rho ≠ 0 := by grind
  have h120ar : 120 * a * a * rho ≠ 0 := by grind
  have hev_taa := ev2_plus_half_taa_cleared a v z1 rho hz ha hr0 hr1
  obtain ⟨hg0, hg1, hg2⟩ := Gva_Dav_cleared a v z1 rho hz ha hr0 hr1
  let bv := b_Dav a v bB (1 + dS) beta
  let u := fun i : Fin 3 => lGet i bv + ((1 : L) / 2) * lGet i (L0_Dav z1 rho)
  let U0 := 2 * a * bB + 2 * v * beta + a * (z1 + 1)
  let U1 := (dS + 2 * beta) * rho + 1
  let U2 := dS - 2 * beta + rho
  have hu0 : (2 * a) * u 0 = U0 := by
    dsimp only [u, bv, b_Dav, lGet, L0_Dav, U0]; clear hev_taa hg0 hg1 hg2 h120 h5 haa hrr har h120ar hr0 hr1; grind
  have hu1 : (2 * rho) * u 1 = U1 := by
    dsimp only [u, bv, b_Dav, lGet, L0_Dav, U1]; clear hev_taa hg0 hg1 hg2 h120 h5 haa hrr har h120ar hu0 ha hr1; grind
  have hu2 : 2 * u 2 = U2 := by
    dsimp only [u, bv, b_Dav, lGet, L0_Dav, U2]; clear hev_taa hg0 hg1 hg2 h120 h5 haa hrr har h120ar hu0 hu1 ha hr0 hr1; grind
  let r1 := rho + 1
  let d := 5 * a * a * r1 * r1
  have hg_d := g_dav_mul_d a v z1 rho ha hr1
  let N0_a := a * z1 + a + v * z1 - 2 * v + rho * rho * (a * z1 + a - v * z1 + 2 * v) + rho * (2 * a * z1 + 2 * a)
  let N1 := 5 * a * a + rho * rho * (5 * a * a - a * v * z1 - a * v - 5 * a + v * v * z1 - 2 * v * v) +
      rho * (-5 * a * a - a * v * z1 - a * v + 10 * a - 2 * v * v * z1 + 4 * v * v)
  let N2 := 5 * a * a * rho * rho + 5 * a * a + a * v * z1 + a * v - 5 * a +
      rho * (-5 * a * a + a * v * z1 + a * v + 10 * a - 2 * v * v * z1 + 4 * v * v) + v * v * z1 - 2 * v * v
  let va := fun j : Fin 3 => ((1 : L) / 6) * lGet j (Lm1_Dav z1 rho) * mGet j j (G_Dav a v z1 rho)
  let Gva := fun i : Fin 3 => mGet i 0 (G_Dav a v z1 rho) * va 0 + mGet i 1 (G_Dav a v z1 rho) * va 1 + mGet i 2 (G_Dav a v z1 rho) * va 2
  have htua_eq : (120 * a * a * rho * (rho + 1) * (rho + 1)) * (((1 : L) / 2) * t_ua_Dav a v z1 rho bB (1 + dS) beta) =
      -6 * rho * U0 * N0_a - 6 * U1 * N1 - 6 * rho * U2 * N2 := by
    have hN0_eq : a * N0_a = a * a * z1 + a * a + a * v * z1 - 2 * a * v +
        rho * rho * (a * a * z1 + a * a - a * v * z1 + 2 * a * v) + rho * (2 * a * a * z1 + 2 * a * a) := by
      clear hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr0 hr1
      dsimp only [N0_a]; grind
    have ht0 : (-12 * rho * u 0) * ((30 * a * a * (rho + 1) * (rho + 1)) * Gva 0) = -6 * rho * U0 * N0_a := by
      have hg0' : (30 * a * a * (rho + 1) * (rho + 1)) * Gva 0 = a * N0_a := hg0.trans hN0_eq.symm
      rw [hg0']
      have haN : (-12 * rho * u 0) * (a * N0_a) = -6 * rho * ((2 * a) * u 0) * N0_a := by
        generalize u 0 = u0v; generalize N0_a = n0v
        clear hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d hg0' hN0_eq h120 h5 h2 haa hrr har h120ar ha hr0 hr1
        grind
      rw [haN, hu0]
    have ht1 : (-12 * rho * u 1) * ((30 * a * a * (rho + 1) * (rho + 1)) * Gva 1) = -6 * U1 * N1 := by
      rw [hg1]; change (-12 * rho * u 1) * N1 = _
      have ha1 : (-12 * rho * u 1) * N1 = -6 * ((2 * rho) * u 1) * N1 := by
        generalize u 1 = u1v; generalize N1 = n1v
        clear hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d ht0 hN0_eq h120 h5 h2 haa hrr har h120ar ha hr0 hr1
        grind
      rw [ha1, hu1]
    have ht2 : (-12 * rho * u 2) * ((30 * a * a * (rho + 1) * (rho + 1)) * Gva 2) = -6 * rho * U2 * N2 := by
      rw [hg2]; change (-12 * rho * u 2) * N2 = _
      have ha2 : (-12 * rho * u 2) * N2 = -6 * rho * (2 * u 2) * N2 := by
        generalize u 2 = u2v; generalize N2 = n2v
        clear hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d ht0 ht1 hN0_eq h120 h5 h2 haa hrr har h120ar ha hr0 hr1
        grind
      rw [ha2, hu2]
    have hsplit : (120 * a * a * rho * (rho + 1) * (rho + 1)) * (((1 : L) / 2) * t_ua_Dav a v z1 rho bB (1 + dS) beta) =
        (-12 * rho * u 0) * ((30 * a * a * (rho + 1) * (rho + 1)) * Gva 0) +
        (-12 * rho * u 1) * ((30 * a * a * (rho + 1) * (rho + 1)) * Gva 1) +
        (-12 * rho * u 2) * ((30 * a * a * (rho + 1) * (rho + 1)) * Gva 2) := by
      dsimp only [t_ua_Dav]
      change (120 * a * a * rho * (rho + 1) * (rho + 1)) * (((1 : L) / 2) * ((-6) * (u 0 * Gva 0 + u 1 * Gva 1 + u 2 * Gva 2))) = _
      generalize u 0 = u0v; generalize u 1 = u1v; generalize u 2 = u2v
      generalize Gva 0 = g0v; generalize Gva 1 = g1v; generalize Gva 2 = g2v
      clear hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d ht0 ht1 ht2 hN0_eq h120 h5 haa hrr har h120ar ha hr0 hr1
      grind
    rw [hsplit, ht0, ht1, ht2]; grind
  let cM := 5 * a + 2 * v * v - v * v * z1
  have htuu_eq : (120 * a * a * rho * (rho + 1) * (rho + 1)) * (((1 : L) / 2) * t_uu_Dav a v z1 rho bB (1 + dS) beta) =
      3 * rho * r1 * r1 * U0 * U0 * (2 - z1) - 6 * rho * r1 * v * (2 - z1) * U0 * U1 +
      6 * rho * r1 * v * (2 - z1) * U0 * U2 + 3 * U1 * U1 * (5 * a * a + rho * cM) -
      6 * rho * U1 * U2 * (-5 * a * a + cM) + 3 * rho * U2 * U2 * (5 * a * a * rho + cM) := by
    let P := 60 * a * a * rho * r1 * r1
    let g := fun i j : Fin 3 => mGet i j (G_Dav a v z1 rho)
    have hp00 : P * (u 0 * (u 0 * g 0 0)) = 3 * rho * r1 * r1 * U0 * U0 * (2 - z1) := by
      have hmul : (a * a) * (P * (u 0 * (u 0 * g 0 0))) = (a * a) * (3 * rho * r1 * r1 * U0 * U0 * (2 - z1)) := by
        have hf : (a * a) * (P * (u 0 * (u 0 * g 0 0))) = 3 * rho * ((2 * a * u 0) * (2 * a * u 0)) * (d * g 0 0) := by
          generalize u 0 = u0v; generalize g 0 0 = g00v
          clear htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 hrr har h120ar hr0 hr1
          dsimp only [P, d, r1]; grind
        have hgd : d * g 0 0 = a * a * r1 * r1 * (2 - z1) := hg_d 0 0
        rw [hf, hgd, hu0]
        clear hf hgd htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr0 hr1
        grind
      exact mul_left_cancel_L haa hmul
    have hp01 : P * (u 0 * (u 1 * g 0 1)) = -3 * rho * r1 * v * (2 - z1) * U0 * U1 := by
      have hmul : a * (P * (u 0 * (u 1 * g 0 1))) = a * (-3 * rho * r1 * v * (2 - z1) * U0 * U1) := by
        have hf : a * (P * (u 0 * (u 1 * g 0 1))) = 3 * ((2 * a * u 0) * (2 * rho * u 1)) * (d * g 0 1) := by
          generalize u 0 = u0v; generalize u 1 = u1v; generalize g 0 1 = g01v
          clear hp00 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr1
          dsimp only [P, d, r1]; grind
        have hgd : d * g 0 1 = -a * v * rho * r1 * (2 - z1) := hg_d 0 1
        rw [hf, hgd, hu0, hu1]
        clear hf hgd hp00 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr0 hr1
        grind
      exact mul_left_cancel_L ha hmul
    have hp02 : P * (u 0 * (u 2 * g 0 2)) = 3 * rho * r1 * v * (2 - z1) * U0 * U2 := by
      have hmul : a * (P * (u 0 * (u 2 * g 0 2))) = a * (3 * rho * r1 * v * (2 - z1) * U0 * U2) := by
        have hf : a * (P * (u 0 * (u 2 * g 0 2))) = 3 * rho * ((2 * a * u 0) * (2 * u 2)) * (d * g 0 2) := by
          generalize u 0 = u0v; generalize u 2 = u2v; generalize g 0 2 = g02v
          clear hp00 hp01 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar hr0 hr1
          dsimp only [P, d, r1]; grind
        have hgd : d * g 0 2 = a * v * r1 * (2 - z1) := hg_d 0 2
        rw [hf, hgd, hu0, hu2]
        clear hf hgd hp00 hp01 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr0 hr1
        grind
      exact mul_left_cancel_L ha hmul
    have hp11 : P * (u 1 * (u 1 * g 1 1)) = 3 * U1 * U1 * (5 * a * a + rho * cM) := by
      have hmul : (rho * rho) * (P * (u 1 * (u 1 * g 1 1))) = (rho * rho) * (3 * U1 * U1 * (5 * a * a + rho * cM)) := by
        have hf : (rho * rho) * (P * (u 1 * (u 1 * g 1 1))) = 3 * rho * ((2 * rho * u 1) * (2 * rho * u 1)) * (d * g 1 1) := by
          generalize u 1 = u1v; generalize g 1 1 = g11v
          clear hp00 hp01 hp02 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa har h120ar ha hr0 hr1
          dsimp only [P, d, r1]; grind
        have hgd : d * g 1 1 = rho * (5 * a * a + rho * cM) := hg_d 1 1
        rw [hf, hgd, hu1]
        clear hf hgd hp00 hp01 hp02 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr0 hr1
        grind
      exact mul_left_cancel_L hrr hmul
    have hp12 : P * (u 1 * (u 2 * g 1 2)) = -3 * rho * U1 * U2 * (-5 * a * a + cM) := by
      have hmul : rho * (P * (u 1 * (u 2 * g 1 2))) = rho * (-3 * rho * U1 * U2 * (-5 * a * a + cM)) := by
        have hf : rho * (P * (u 1 * (u 2 * g 1 2))) = 3 * rho * ((2 * rho * u 1) * (2 * u 2)) * (d * g 1 2) := by
          generalize u 1 = u1v; generalize u 2 = u2v; generalize g 1 2 = g12v
          clear hp00 hp01 hp02 hp11 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr1
          dsimp only [P, d, r1]; grind
        have hgd : d * g 1 2 = -rho * (-5 * a * a + cM) := hg_d 1 2
        rw [hf, hgd, hu1, hu2]
        clear hf hgd hp00 hp01 hp02 hp11 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr0 hr1
        grind
      exact mul_left_cancel_L hr0 hmul
    have hp22 : P * (u 2 * (u 2 * g 2 2)) = 3 * rho * U2 * U2 * (5 * a * a * rho + cM) := by
      have hf : P * (u 2 * (u 2 * g 2 2)) = 3 * rho * ((2 * u 2) * (2 * u 2)) * (d * g 2 2) := by
        generalize u 2 = u2v; generalize g 2 2 = g22v
        clear hp00 hp01 hp02 hp11 hp12 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr0 hr1
        dsimp only [P, d, r1]; grind
      have hgd : d * g 2 2 = 5 * a * a * rho + cM := hg_d 2 2
      rw [hf, hgd, hu2]
      clear hf hgd hp00 hp01 hp02 hp11 hp12 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr0 hr1
      grind
    have hgsym10 : mGet 1 0 (G_Dav a v z1 rho) = mGet 0 1 (G_Dav a v z1 rho) := rfl
    have hgsym20 : mGet 2 0 (G_Dav a v z1 rho) = mGet 0 2 (G_Dav a v z1 rho) := rfl
    have hgsym21 : mGet 2 1 (G_Dav a v z1 rho) = mGet 1 2 (G_Dav a v z1 rho) := rfl
    have hre : (120 * a * a * rho * (rho + 1) * (rho + 1)) * (((1 : L) / 2) * t_uu_Dav a v z1 rho bB (1 + dS) beta) =
        P * (u 0 * (u 0 * g 0 0)) + 2 * (P * (u 0 * (u 1 * g 0 1))) + 2 * (P * (u 0 * (u 2 * g 0 2))) +
        P * (u 1 * (u 1 * g 1 1)) + 2 * (P * (u 1 * (u 2 * g 1 2))) + P * (u 2 * (u 2 * g 2 2)) := by
      dsimp only [t_uu_Dav]
      rw [hgsym10, hgsym20, hgsym21]
      change (120 * a * a * rho * (rho + 1) * (rho + 1)) * (((1 : L) / 2) *
          (u 0 * (u 0 * g 0 0 + u 1 * g 0 1 + u 2 * g 0 2) +
           u 1 * (u 0 * g 0 1 + u 1 * g 1 1 + u 2 * g 1 2) +
           u 2 * (u 0 * g 0 2 + u 1 * g 1 2 + u 2 * g 2 2))) = _
      generalize u 0 = u0v; generalize u 1 = u1v; generalize u 2 = u2v
      generalize g 0 0 = g00; generalize g 0 1 = g01; generalize g 0 2 = g02
      generalize g 1 1 = g11; generalize g 1 2 = g12; generalize g 2 2 = g22
      clear hgsym10 hgsym20 hgsym21 hp00 hp01 hp02 hp11 hp12 hp22 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 haa hrr har h120ar ha hr0 hr1
      dsimp only [P, r1]
      grind
    rw [hre, hp00, hp01, hp02, hp11, hp12, hp22]
    clear hre hp00 hp01 hp02 hp11 hp12 hp22 hgsym10 hgsym20 hgsym21 htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr0 hr1
    grind
  obtain ⟨hA0, hA1, hA2⟩ := A_DavL_cleared a v bB dS beta c z1 ha
  have hcleared_all : (120 * a * a * rho) * ((rho + 1) * (rho + 1) * (c1_Dav_wick a v z1 rho bB (1 + dS) beta - c)) =
      (120 * a * a * rho) * (A0_DavL a v bB dS beta c z1 + A1_DavL a v bB dS beta c z1 * rho +
        A2_DavL a v bB dS beta c z1 * (rho * rho)) := by
    have hsplitL : (120 * a * a * rho) * ((rho + 1) * (rho + 1) * (c1_Dav_wick a v z1 rho bB (1 + dS) beta - c)) =
        (120 * a * a * rho * (rho + 1) * (rho + 1)) * (EV2_Dav a v z1 rho + ((1 : L) / 2) * t_aa_Dav a v z1 rho) +
        (120 * a * a * rho * (rho + 1) * (rho + 1)) * (((1 : L) / 2) * t_ua_Dav a v z1 rho bB (1 + dS) beta) +
        (120 * a * a * rho * (rho + 1) * (rho + 1)) * (((1 : L) / 2) * t_uu_Dav a v z1 rho bB (1 + dS) beta) -
        (120 * a * a * rho * (rho + 1) * (rho + 1)) * c := by
      dsimp only [c1_Dav_wick]
      generalize EV2_Dav a v z1 rho = E
      generalize t_uu_Dav a v z1 rho bB (1 + dS) beta = Tuu
      generalize t_ua_Dav a v z1 rho bB (1 + dS) beta = Tua
      generalize t_aa_Dav a v z1 rho = Taa
      clear hA0 hA1 hA2 htuu_eq htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 haa hrr har h120ar ha hr0 hr1
      grind
    have hsplitR : (120 * a * a * rho) * (A0_DavL a v bB dS beta c z1 + A1_DavL a v bB dS beta c z1 * rho +
          A2_DavL a v bB dS beta c z1 * (rho * rho)) =
        rho * ((120 * a * a) * A0_DavL a v bB dS beta c z1) +
        rho * rho * ((120 * a * a) * A1_DavL a v bB dS beta c z1) +
        rho * rho * rho * ((120 * a * a) * A2_DavL a v bB dS beta c z1) := by
      clear hsplitL hA0 hA1 hA2 htuu_eq htua_eq hev_taa hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr0 hr1
      grind
    rw [hsplitL, hsplitR, hev_taa, htua_eq, htuu_eq, hA0, hA1, hA2]
    clear hsplitL hsplitR hev_taa htua_eq htuu_eq hA0 hA1 hA2 hg0 hg1 hg2 hu0 hu1 hu2 hg_d h120 h5 h2 haa hrr har h120ar ha hr0 hr1
    dsimp only [U0, U1, U2, N0_a, N1, N2, cM, r1]
    grind
  exact mul_left_cancel_L h120ar hcleared_all

def A0_Dav_K2 (a v bB dS beta c : Rat) : K2 :=
  ⟨ bB * bB / 5 - c - 7 / 120 + dS * dS / (8 * a) + dS * dS * (v * v) / (20 * (a * a)) +
      bB * dS * v / (5 * a) - beta * dS / (2 * a) + beta * beta / (2 * a),
    -(bB * bB) / 10 + bB / 10 - bB * dS * v / (10 * a) + dS * v / (20 * a) -
      dS * dS * (v * v) / (40 * (a * a)) ⟩

def A1_Dav_K2 (a v bB dS beta c : Rat) : K2 :=
  ⟨ 2 * (bB * bB) / 5 - 2 * c - 7 / 60 + dS * dS / 2 - dS * dS / (4 * a) -
      dS * dS * (v * v) / (10 * (a * a)) + dS / 2 - dS / (2 * a) -
      dS * (v * v) / (5 * (a * a)) + beta * beta / a,
    -(bB * bB) / 5 + bB / 5 + dS * dS * (v * v) / (20 * (a * a)) +
      dS * (v * v) / (10 * (a * a)) ⟩

def A2_Dav_K2 (a v bB dS beta c : Rat) : K2 :=
  ⟨ bB * bB / 5 - c - 7 / 120 + dS * dS / (8 * a) + dS * dS * (v * v) / (20 * (a * a)) -
      bB * dS * v / (5 * a) + beta * dS / (2 * a) + beta * beta / (2 * a),
    -(bB * bB) / 10 + bB / 10 + bB * dS * v / (10 * a) - dS * v / (20 * a) -
      dS * dS * (v * v) / (40 * (a * a)) ⟩

private theorem embedK2_A_Dav {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    (z1 : L) (a v bB dS beta c : Rat) :
    embedK2 z1 (A0_Dav_K2 a v bB dS beta c) =
      A0_DavL (ofRatL L a) (ofRatL L v) (ofRatL L bB) (ofRatL L dS) (ofRatL L beta) (ofRatL L c) z1 ∧
    embedK2 z1 (A1_Dav_K2 a v bB dS beta c) =
      A1_DavL (ofRatL L a) (ofRatL L v) (ofRatL L bB) (ofRatL L dS) (ofRatL L beta) (ofRatL L c) z1 ∧
    embedK2 z1 (A2_Dav_K2 a v bB dS beta c) =
      A2_DavL (ofRatL L a) (ofRatL L v) (ofRatL L bB) (ofRatL L dS) (ofRatL L beta) (ofRatL L c) z1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    dsimp only [embedK2, A0_Dav_K2, A1_Dav_K2, A2_Dav_K2, A0_DavL, A1_DavL, A2_DavL]
    simp only [ofRatL_add, ofRatL_sub, ofRatL_neg, ofRatL_mul, ofRatL_div]
    simp only [ofRatL_ofNat]
    grind

private theorem sq_div_ne_one_of_coprime {a v : Rat} (_ha : a ≠ 0)
    {r : Int} {p : Nat} (hp : 3 ≤ p) (hcop : Nat.Coprime r.natAbs p)
    (hva : v / a = (r : Rat) / (p : Rat)) : (v / a) * (v / a) ≠ 1 := by
  intro h1
  rw [hva] at h1
  have hp_ne : (p : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp (by omega)
  have hsq_rat : ((r * r : Int) : Rat) = (((p : Int) * (p : Int) : Int) : Rat) := by
    push_cast
    grind
  have hsq_int : r * r = (p : Int) * (p : Int) := Rat.intCast_inj.mp hsq_rat
  have hsq_nat : r.natAbs * r.natAbs = p * p := by
    have hna : ((r.natAbs * r.natAbs : Nat) : Int) = r * r := by
      push_cast; rcases Int.natAbs_eq r with h | h <;> grind
    have hcast : ((r.natAbs * r.natAbs : Nat) : Int) = ((p * p : Nat) : Int) := by
      rw [hna, hsq_int]; push_cast; rfl
    exact Int.ofNat.inj hcast
  have hreq : r.natAbs = p := (Nat.mul_self_inj).mp hsq_nat
  rw [hreq] at hcop
  simp only [Nat.Coprime, Nat.gcd_self] at hcop
  omega

/-- **Universal Galois Rationality for $\mathcal{D}_{a,v}((2))$ (Proposition 5.1):**
For ANY `a, v ∈ ℚ` with `a ≠ 0`, `v ≠ 0`, `v/a = r/p` (`p ≥ 3`, `gcd(|r|, p) = 1`),
`c₁(D_{a,v}((2)), b) ∈ ℚ` iff `S = 1 ∧ (b_B = 0 ∨ b_B = 1)`. -/
theorem all_av_weak_nahm_galois {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {z1 rho : L} (hz : z1 ^ 2 + z1 - 1 = 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0)
    (p : Nat) (hp : 3 ≤ p) (r : Int) (hcop : Nat.Coprime r.natAbs p)
    (hrp : rho ^ (p : Int) = (embedK2 z1 K2.z1) ^ r)
    (a v bB S beta : Rat) (ha : a ≠ 0) (hv : v ≠ 0)
    (hva : v / a = (r : Rat) / (p : Rat)) :
    (∃ c : Rat,
      c1_Dav_wick (ofRatL L a) (ofRatL L v) z1 rho (ofRatL L bB) (ofRatL L S) (ofRatL L beta) =
        ofRatL L c) ↔
      S = 1 ∧ (bB = 0 ∨ bB = 1) := by
  have haL : ofRatL L a ≠ 0 := fun h0 => ha (ofRatL_inj.mp (h0.trans (ofRatL_zero L).symm))
  constructor
  · rintro ⟨c, hc⟩
    let dS : Rat := S - 1
    have hS_eq : (ofRatL L S : L) = 1 + ofRatL L dS := by
      dsimp only [dS]; rw [ofRatL_sub, ofRatL_one]; grind
    have hc0 : (rho + 1) * (rho + 1) *
        (c1_Dav_wick (ofRatL L a) (ofRatL L v) z1 rho (ofRatL L bB) (1 + ofRatL L dS) (ofRatL L beta) - ofRatL L c) = 0 := by
      rw [← hS_eq, hc]; grind
    rw [c1_Dav_poly_eq hz haL hr0 hr1] at hc0
    obtain ⟨he0, he1, he2⟩ := embedK2_A_Dav z1 a v bB dS beta c
    rw [← he0, ← he1, ← he2] at hc0
    obtain ⟨hA0, hA1, hA2⟩ := k2_linear_indep_1_rho_rho2 hz p hp r hcop hrp _ _ _ hc0
    have hEsym_c1 : (A1_Dav_K2 a v bB dS beta c - A0_Dav_K2 a v bB dS beta c - A2_Dav_K2 a v bB dS beta c).c1 = 0 := by
      rw [hA0, hA1, hA2]
      simp only [K2.sub_def, K2.sub, K2.zero_def]
      grind
    have hdS_cases : dS = 0 ∨ dS = -1 := by
      have hc1 : dS * (dS + 1) * (v * v) / (10 * (a * a)) = 0 := by
        have : (A1_Dav_K2 a v bB dS beta c - A0_Dav_K2 a v bB dS beta c - A2_Dav_K2 a v bB dS beta c).c1 =
            dS * (dS + 1) * (v * v) / (10 * (a * a)) := by
          dsimp only [A0_Dav_K2, A1_Dav_K2, A2_Dav_K2, K2.sub_def, K2.sub]
          grind
        rw [← this]; exact hEsym_c1
      have hmul : dS * (dS + 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp hmul with h0 | hneg1
      · exact Or.inl h0
      · exact Or.inr (by grind)
    rcases hdS_cases with hdS0 | hdS_neg1
    · refine ⟨by dsimp only [dS] at hdS0; grind, ?_⟩
      have hA0_c1 : (A0_Dav_K2 a v bB dS beta c).c1 = 0 := by rw [hA0]; rfl
      rw [hdS0] at hA0_c1
      dsimp only [A0_Dav_K2] at hA0_c1
      have hbb : bB * (bB - 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp hbb with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by grind)
    · exfalso
      have hEa0 : (A2_Dav_K2 a v bB dS beta c - A0_Dav_K2 a v bB dS beta c).c0 = 0 := by
        rw [hA0, hA2]; simp only [K2.sub_def, K2.sub, K2.zero_def]; grind
      have hEa1 : (A2_Dav_K2 a v bB dS beta c - A0_Dav_K2 a v bB dS beta c).c1 = 0 := by
        rw [hA0, hA2]; simp only [K2.sub_def, K2.sub, K2.zero_def]; grind
      rw [hdS_neg1] at hEa0 hEa1
      have hbB : bB = 1 / 2 := by
        dsimp only [A0_Dav_K2, A2_Dav_K2, K2.sub_def, K2.sub] at hEa1
        grind
      have hbeta : beta = v / 5 := by
        rw [hbB] at hEa0
        dsimp only [A0_Dav_K2, A2_Dav_K2, K2.sub_def, K2.sub] at hEa0
        grind
      have hA0_c1 : (A0_Dav_K2 a v bB dS beta c).c1 = 0 := by rw [hA0]; rfl
      rw [hdS_neg1, hbB, hbeta] at hA0_c1
      dsimp only [A0_Dav_K2] at hA0_c1
      have hsq1 : (v / a) * (v / a) = 1 := by grind
      exact sq_div_ne_one_of_coprime ha hp hcop hva hsq1
  · rintro ⟨rfl, rfl | rfl⟩
    · refine ⟨-(7 / 120) + beta * beta / (2 * a), ?_⟩
      have hc0 : A0_Dav_K2 a v 0 0 beta (-(7 / 120) + beta * beta / (2 * a)) = 0 ∧
          A1_Dav_K2 a v 0 0 beta (-(7 / 120) + beta * beta / (2 * a)) = 0 ∧
          A2_Dav_K2 a v 0 0 beta (-(7 / 120) + beta * beta / (2 * a)) = 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> dsimp only [A0_Dav_K2, A1_Dav_K2, A2_Dav_K2] <;> ext <;> dsimp only [K2.zero_def, K2.zero] <;> grind
      obtain ⟨he0, he1, he2⟩ := embedK2_A_Dav z1 a v 0 0 beta (-(7 / 120) + beta * beta / (2 * a))
      have hz0 := c1_Dav_poly_eq (a := ofRatL L a) (v := ofRatL L v) (bB := ofRatL L 0)
          (dS := ofRatL L 0) (beta := ofRatL L beta) (c := ofRatL L (-(7 / 120) + beta * beta / (2 * a)))
          hz haL hr0 hr1
      have h10 : (1 : L) + ofRatL L 0 = ofRatL L 1 := by rw [ofRatL_zero, ofRatL_one]; grind
      rw [h10, ← he0, ← he1, ← he2, hc0.1, hc0.2.1, hc0.2.2, embedK2_zero] at hz0
      have hmul0 : (rho + 1) * (rho + 1) *
          (c1_Dav_wick (ofRatL L a) (ofRatL L v) z1 rho (ofRatL L 0) (ofRatL L 1) (ofRatL L beta) -
            ofRatL L (-(7 / 120) + beta * beta / (2 * a))) = 0 := by
        rw [hz0]; grind
      grind
    · refine ⟨17 / 120 + beta * beta / (2 * a), ?_⟩
      have hc0 : A0_Dav_K2 a v 1 0 beta (17 / 120 + beta * beta / (2 * a)) = 0 ∧
          A1_Dav_K2 a v 1 0 beta (17 / 120 + beta * beta / (2 * a)) = 0 ∧
          A2_Dav_K2 a v 1 0 beta (17 / 120 + beta * beta / (2 * a)) = 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> dsimp only [A0_Dav_K2, A1_Dav_K2, A2_Dav_K2] <;> ext <;> dsimp only [K2.zero_def, K2.zero] <;> grind
      obtain ⟨he0, he1, he2⟩ := embedK2_A_Dav z1 a v 1 0 beta (17 / 120 + beta * beta / (2 * a))
      have hz0 := c1_Dav_poly_eq (a := ofRatL L a) (v := ofRatL L v) (bB := ofRatL L 1)
          (dS := ofRatL L 0) (beta := ofRatL L beta) (c := ofRatL L (17 / 120 + beta * beta / (2 * a)))
          hz haL hr0 hr1
      have h10 : (1 : L) + ofRatL L 0 = ofRatL L 1 := by rw [ofRatL_zero, ofRatL_one]; grind
      rw [h10, ← he0, ← he1, ← he2, hc0.1, hc0.2.1, hc0.2.2, embedK2_zero] at hz0
      have hmul0 : (rho + 1) * (rho + 1) *
          (c1_Dav_wick (ofRatL L a) (ofRatL L v) z1 rho (ofRatL L 1) (ofRatL L 1) (ofRatL L beta) -
            ofRatL L (17 / 120 + beta * beta / (2 * a))) = 0 := by
        rw [hz0]; grind
      grind

/-- **Theorem (`all_p_weak_nahm_galois`):** For EVERY integer `p ≥ 3`, the infinite weak-Nahm family
`N_p = D_{p², p}((2))` satisfies all three Nahm equations at `Q = (z₁, (1+ρ)⁻¹, ρ(1+ρ)⁻¹)` (`ρ^p = z₁`),
and `c₁(N_p, b) ∈ ℚ ↔ S = 1 ∧ (b_B = 0 ∨ b_B = 1)`. -/
theorem all_p_weak_nahm_galois {L : Type} [Lean.Grind.Field L] [Lean.Grind.IsCharP L 0]
    {z1 rho : L} (hz : z1 ^ 2 + z1 - 1 = 0) (hr0 : rho ≠ 0) (hr1 : rho + 1 ≠ 0)
    (p : Nat) (hp : 3 ≤ p) (hrp : rho ^ (p : Int) = z1) (bB S beta : Rat) :
    (1 - Q0_Dav z1 = (Q0_Dav z1) ^ (3 : Int) * (Q1_Dav rho) ^ (p : Int) * (Q2_Dav rho) ^ (-(p : Int)) ∧
     1 - Q1_Dav rho = (Q0_Dav z1) ^ (p : Int) * (Q1_Dav rho) ^ ((p : Int) * p) * (Q2_Dav rho) ^ (1 - (p : Int) * p) ∧
     1 - Q2_Dav rho = (Q0_Dav z1) ^ (-(p : Int)) * (Q1_Dav rho) ^ (1 - (p : Int) * p) * (Q2_Dav rho) ^ ((p : Int) * p)) ∧
    ((∃ c : Rat,
      c1_Dav_wick (ofRatL L ((p * p : Nat) : Rat)) (ofRatL L (p : Rat)) z1 rho
        (ofRatL L bB) (ofRatL L S) (ofRatL L beta) = ofRatL L c) ↔
      S = 1 ∧ (bB = 0 ∨ bB = 1)) := by
  have hp_rat : (p : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp (by omega)
  have ha_rat : ((p * p : Nat) : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp (Nat.mul_ne_zero (by omega) (by omega))
  have hva : (p : Rat) / ((p * p : Nat) : Rat) = ((1 : Int) : Rat) / (p : Rat) := by
    push_cast
    grind
  have hrp' : rho ^ (p : Int) = (embedK2 z1 K2.z1) ^ (1 : Int) := by
    rw [embedK2_z1, Lean.Grind.Field.zpow_one, hrp]
  refine ⟨nahm_equations_Np hz hr0 (by grind) (p : Int) hrp,
    all_av_weak_nahm_galois hz hr0 hr1 p hp 1 (Nat.gcd_one_left p) hrp'
      ((p * p : Nat) : Rat) (p : Rat) bB S beta ha_rat hp_rat hva⟩

end WeakNahmGalois
end ZagierMatrixDuality
