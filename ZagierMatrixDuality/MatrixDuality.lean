import Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas

/-!
# MatrixDuality: Exact Inversion, Determinant, Positive-Definiteness, and Non-Euler Properties

Self-contained Lean 4.36.0 formalization (pure stdlib, zero `sorry`, zero `native_decide`)
of the matrix algebra for *Matrix-Level Failure of Zagier's Nahm-Duality Conjecture*:

1. General rank-3 symmetric matrix machinery and Sylvester's positive-definiteness criterion
   over `Rat` via an explicit Cholesky identity.
2. General rank-1→rank-3 Durfee-rectangle lifting operator `durfeeLift3 B a v` and its exact
   determinant and inversion formulas.
3. The infinite integer matrix-level counterexample family `M_m = D_{8m, 2m}((1/2))` and its
   exact inverse `M_m_inv = D_{8m/(15m-1), -4m/(15m-1)}((2))`:
   - `M_m * M_m_inv = I_3` and `M_m_inv * M_m = I_3` for all `m ≥ 1`,
   - `det(M_m) = (15m - 1) / 2`,
   - Sylvester positive-definiteness for all `m ≥ 1`,
   - Strict non-Euler property for all `m ≥ 3` (including all odd `m ≥ 3`).
4. The infinite integer weak-Nahm counterexample family `N_p = D_{p^2, p}((2))` and its
   exact inverse `N_p_inv`:
   - `N_p * N_p_inv = I_3` and `N_p_inv * N_p = I_3` for all `p ≥ 1`,
   - `det(N_p) = 4p^2 - 3`,
   - Sylvester positive-definiteness for all `p ≥ 1`,
   - Strict diagonal bounds `1/2 < (2p^2 - 1)/(4p^2 - 3) < 2p^2/(4p^2 - 3) < 1` and
     strict non-Euler property for all `p ≥ 3`.
-/

namespace ZagierMatrixDuality

/-- Explicit 3×3 matrix over a scalar type `α`. -/
@[ext]
structure Mat3 (α : Type) where
  a00 : α
  a01 : α
  a02 : α
  a10 : α
  a11 : α
  a12 : α
  a20 : α
  a21 : α
  a22 : α
  deriving Repr, DecidableEq

namespace Mat3

/-- 3×3 identity matrix. -/
def id3 {α : Type} [Zero α] [One α] : Mat3 α :=
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

/-- 3×3 matrix multiplication. -/
def mul {α : Type} [Add α] [Mul α] (A B : Mat3 α) : Mat3 α :=
  ⟨ A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20,
    A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21,
    A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22,
    A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20,
    A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21,
    A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22,
    A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20,
    A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21,
    A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22 ⟩

instance {α : Type} [Add α] [Mul α] : Mul (Mat3 α) := ⟨Mat3.mul⟩

/-- 3×3 matrix addition. -/
def add {α : Type} [Add α] (A B : Mat3 α) : Mat3 α :=
  ⟨ A.a00 + B.a00, A.a01 + B.a01, A.a02 + B.a02,
    A.a10 + B.a10, A.a11 + B.a11, A.a12 + B.a12,
    A.a20 + B.a20, A.a21 + B.a21, A.a22 + B.a22 ⟩

instance {α : Type} [Add α] : Add (Mat3 α) := ⟨Mat3.add⟩

/-- 3×3 diagonal matrix. -/
def diag3 {α : Type} [Zero α] (d0 d1 d2 : α) : Mat3 α :=
  ⟨d0, 0, 0, 0, d1, 0, 0, 0, d2⟩

/-- Symmetry predicate for 3×3 matrices. -/
def IsSymm {α : Type} (A : Mat3 α) : Prop :=
  A.a01 = A.a10 ∧ A.a02 = A.a20 ∧ A.a12 = A.a21

/-- First leading principal minor `a00`. -/
def minor1 {α : Type} (A : Mat3 α) : α := A.a00

/-- Second leading principal minor `a00 * a11 - a01 * a10`. -/
def minor2 {α : Type} [Mul α] [Sub α] (A : Mat3 α) : α :=
  A.a00 * A.a11 - A.a01 * A.a10

/-- Determinant (third leading principal minor) of a 3×3 matrix. -/
def det {α : Type} [Add α] [Sub α] [Mul α] (A : Mat3 α) : α :=
  A.a00 * (A.a11 * A.a22 - A.a12 * A.a21) -
  A.a01 * (A.a10 * A.a22 - A.a12 * A.a20) +
  A.a02 * (A.a10 * A.a21 - A.a11 * A.a20)

/-- Quadratic form `xᵀ A x`. -/
def quadForm {α : Type} [Add α] [Mul α] (A : Mat3 α) (x0 x1 x2 : α) : α :=
  x0 * (A.a00 * x0 + A.a01 * x1 + A.a02 * x2) +
  x1 * (A.a10 * x0 + A.a11 * x1 + A.a12 * x2) +
  x2 * (A.a20 * x0 + A.a21 * x1 + A.a22 * x2)

/-- Positive-definiteness over `Rat`. -/
def IsPosDef (A : Mat3 Rat) : Prop :=
  A.IsSymm ∧ ∀ x0 x1 x2 : Rat, (x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0) → 0 < A.quadForm x0 x1 x2

/-- Strict non-Euler condition on a rational diagonal entry: avoids `{1, 1/2}`. -/
def AvoidEuler (d : Rat) : Prop :=
  d ≠ 1 ∧ d ≠ 1 / 2

/-- All diagonal entries of `A` avoid `{1, 1/2}`. -/
def DiagAvoidEuler (A : Mat3 Rat) : Prop :=
  AvoidEuler A.a00 ∧ AvoidEuler A.a11 ∧ AvoidEuler A.a22

/-- Embed an integer 3×3 matrix into `Mat3 Rat`. -/
def toRat (A : Mat3 Int) : Mat3 Rat :=
  ⟨ A.a00, A.a01, A.a02,
    A.a10, A.a11, A.a12,
    A.a20, A.a21, A.a22 ⟩

/-- Explicit Cholesky square-completion identity for symmetric 3×3 matrices over `Rat`. -/
theorem cholesky_identity (A : Mat3 Rat) (hs : A.IsSymm) (x0 x1 x2 : Rat) :
    let d1 := A.minor1
    let d2 := A.minor2
    let d3 := A.det
    let u0 := A.a00 * x0 + A.a01 * x1 + A.a02 * x2
    let u1 := d2 * x1 + (A.a00 * A.a12 - A.a01 * A.a02) * x2
    d1 * d2 * A.quadForm x0 x1 x2 = d2 * u0 * u0 + u1 * u1 + d1 * d3 * x2 * x2 := by
  rcases hs with ⟨h01, h02, h12⟩
  dsimp only [minor1, minor2, det, quadForm]
  rw [← h01, ← h02, ← h12]
  grind

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hnn : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    grind

theorem rat_sq_pos {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Rat.mul_pos h h
  · have hn : 0 < -x := by grind
    have hnp : 0 < (-x) * (-x) := Rat.mul_pos hn hn
    have heq : (-x) * (-x) = x * x := by grind
    grind

theorem rat_sq_ge_one {x : Rat} (hx : 1 ≤ x) : 1 ≤ x * x := by
  have hx0 : 0 ≤ x := by grind
  have h1 : 1 * x ≤ x * x := Rat.mul_le_mul_of_nonneg_right hx hx0
  grind

/-- Sylvester's criterion over `Rat`: positive leading principal minors imply positive-definiteness. -/
theorem posDef_of_sylvester (A : Mat3 Rat) (hs : A.IsSymm)
    (h1 : 0 < A.minor1) (h2 : 0 < A.minor2) (h3 : 0 < A.det) :
    A.IsPosDef := by
  refine ⟨hs, fun x0 x1 x2 hnz => ?_⟩
  let d1 := A.minor1
  let d2 := A.minor2
  let d3 := A.det
  let u0 := A.a00 * x0 + A.a01 * x1 + A.a02 * x2
  let u1 := d2 * x1 + (A.a00 * A.a12 - A.a01 * A.a02) * x2
  have hid := cholesky_identity A hs x0 x1 x2
  have hd12 : 0 < d1 * d2 := Rat.mul_pos h1 h2
  have hd13 : 0 < d1 * d3 := Rat.mul_pos h1 h3
  have hu0_nn : 0 ≤ u0 * u0 := rat_sq_nonneg u0
  have hu1_nn : 0 ≤ u1 * u1 := rat_sq_nonneg u1
  have hx2_nn : 0 ≤ x2 * x2 := rat_sq_nonneg x2
  have hsq0 : 0 ≤ d2 * u0 * u0 := by
    have : d2 * u0 * u0 = d2 * (u0 * u0) := by grind
    rw [this]; exact Rat.mul_nonneg (Rat.le_of_lt h2) hu0_nn
  have hsq2 : 0 ≤ d1 * d3 * x2 * x2 := by
    have : d1 * d3 * x2 * x2 = (d1 * d3) * (x2 * x2) := by grind
    rw [this]; exact Rat.mul_nonneg (Rat.le_of_lt hd13) hx2_nn
  have hsum_pos : 0 < d2 * u0 * u0 + u1 * u1 + d1 * d3 * x2 * x2 := by
    by_cases hx2 : x2 = 0
    · by_cases hx1 : x1 = 0
      · have hx0 : x0 ≠ 0 := by rcases hnz with h | h | h <;> grind
        have ha00 : A.a00 ≠ 0 := Rat.ne_of_gt h1
        have hu0_ne : u0 ≠ 0 := by
          dsimp only [u0]; rw [hx1, hx2]; grind
        have hu0_pos : 0 < u0 * u0 := rat_sq_pos hu0_ne
        have : 0 < d2 * (u0 * u0) := Rat.mul_pos h2 hu0_pos
        grind
      · have hd2_ne : d2 ≠ 0 := Rat.ne_of_gt h2
        have hu1_ne : u1 ≠ 0 := by
          dsimp only [u1]; rw [hx2]; grind
        have hu1_pos : 0 < u1 * u1 := rat_sq_pos hu1_ne
        grind
    · have hx2_pos : 0 < x2 * x2 := rat_sq_pos hx2
      have : 0 < (d1 * d3) * (x2 * x2) := Rat.mul_pos hd13 hx2_pos
      grind
  have hprod_pos : 0 < d1 * d2 * A.quadForm x0 x1 x2 := by grind
  exact (Rat.mul_pos_iff_of_pos_left hd12).mp hprod_pos

end Mat3

/-! ## General Durfee-Rectangle Lifting Operator $\mathcal{D}_{a,v}(B)$ -/

/-- Rank-1 → rank-3 Durfee-rectangle lift `D_{a, v}((B))`. -/
def durfeeLift3 (B a v : Rat) : Mat3 Rat :=
  ⟨ B + v * v / a, v, -v,
    v,             a, 1 - a,
    -v,        1 - a, a ⟩

theorem durfeeLift3_symm (B a v : Rat) : (durfeeLift3 B a v).IsSymm := by
  refine ⟨rfl, rfl, rfl⟩

/-- Determinant formula `det(D_{a,v}((B))) = B * γ / a` where `γ = a*(2a - 1) - v^2 / B`. -/
theorem durfeeLift3_det (B a v : Rat) (hB : B ≠ 0) (ha : a ≠ 0) :
    let gamma := a * (2 * a - 1) - v * v / B
    (durfeeLift3 B a v).det = B * gamma / a := by
  dsimp only [durfeeLift3, Mat3.det]
  grind

/-- Exact inversion formula `D_{a,v}((B))⁻¹ = D_{a^2/γ, -av/(Bγ)}((1/B))`. -/
theorem durfeeLift3_mul_inv (B a v : Rat) (hB : B ≠ 0) (ha : a ≠ 0)
    (hγ : a * (2 * a - 1) - v * v / B ≠ 0) :
    let gamma := a * (2 * a - 1) - v * v / B
    let aStar := a * a / gamma
    let vStar := -(a * v) / (B * gamma)
    durfeeLift3 B a v * durfeeLift3 (1 / B) aStar vStar = Mat3.id3 := by
  dsimp only
  have hBg : B * (a * (2 * a - 1) - v * v / B) ≠ 0 := by grind
  have haS : a * a / (a * (2 * a - 1) - v * v / B) ≠ 0 := by grind
  show Mat3.mul _ _ = Mat3.id3
  ext <;> dsimp only [Mat3.mul, Mat3.id3, durfeeLift3] <;> grind

theorem durfeeLift3_inv_mul (B a v : Rat) (hB : B ≠ 0) (ha : a ≠ 0)
    (hγ : a * (2 * a - 1) - v * v / B ≠ 0) :
    let gamma := a * (2 * a - 1) - v * v / B
    let aStar := a * a / gamma
    let vStar := -(a * v) / (B * gamma)
    durfeeLift3 (1 / B) aStar vStar * durfeeLift3 B a v = Mat3.id3 := by
  dsimp only
  have hBg : B * (a * (2 * a - 1) - v * v / B) ≠ 0 := by grind
  have haS : a * a / (a * (2 * a - 1) - v * v / B) ≠ 0 := by grind
  show Mat3.mul _ _ = Mat3.id3
  ext <;> dsimp only [Mat3.mul, Mat3.id3, durfeeLift3] <;> grind

/-! ## Family 1: $M_m = \mathcal{D}_{8m, 2m}((1/2))$ (Theorem 1.2) -/

/-- The rank-3 matrix `M_m = D_{8m, 2m}((1/2))` over `Rat`. -/
def M_m (m : Rat) : Mat3 Rat :=
  ⟨ (m + 1) / 2, 2 * m,     -(2 * m),
    2 * m,       8 * m,     1 - 8 * m,
    -(2 * m),    1 - 8 * m, 8 * m ⟩

/-- Exact integer form of `M_m` for odd `m = 2k + 1`. -/
def M_m_odd_int (k : Int) : Mat3 Int :=
  let m := 2 * k + 1
  ⟨ k + 1,   2 * m,     -(2 * m),
    2 * m,   8 * m,     1 - 8 * m,
    -(2 * m), 1 - 8 * m, 8 * m ⟩

theorem M_m_odd_eq_toRat (k : Int) :
    M_m ((2 * k + 1 : Int) : Rat) = (M_m_odd_int k).toRat := by
  ext <;> dsimp only [M_m, M_m_odd_int, Mat3.toRat] <;> push_cast <;> grind

/-- Exact inverse `M_m⁻¹ = D_{8m/(15m-1), -4m/(15m-1)}((2))`. -/
def M_m_inv (m : Rat) : Mat3 Rat :=
  let d := 15 * m - 1
  ⟨ (32 * m - 2) / d, -(4 * m) / d,    (4 * m) / d,
    -(4 * m) / d,     (8 * m) / d,     (7 * m - 1) / d,
    (4 * m) / d,      (7 * m - 1) / d, (8 * m) / d ⟩

theorem M_m_eq_durfee (m : Rat) (hm : m ≠ 0) :
    M_m m = durfeeLift3 (1 / 2) (8 * m) (2 * m) := by
  ext <;> dsimp only [M_m, durfeeLift3] <;> grind

theorem M_m_inv_eq_durfee (m : Rat) (hm : m ≠ 0) (hd : 15 * m - 1 ≠ 0) :
    M_m_inv m = durfeeLift3 2 (8 * m / (15 * m - 1)) (-(4 * m) / (15 * m - 1)) := by
  ext <;> dsimp only [M_m_inv, durfeeLift3] <;> grind

theorem M_m_symm (m : Rat) : (M_m m).IsSymm := ⟨rfl, rfl, rfl⟩

theorem M_m_inv_symm (m : Rat) : (M_m_inv m).IsSymm := ⟨rfl, rfl, rfl⟩

/-- Exact matrix inversion `M_m * M_m⁻¹ = I_3` for all `m` with `15m - 1 ≠ 0` (in particular all `m ≥ 1`). -/
theorem M_m_mul_inv (m : Rat) (hd : 15 * m - 1 ≠ 0) :
    M_m m * M_m_inv m = Mat3.id3 := by
  show Mat3.mul _ _ = Mat3.id3
  ext <;> dsimp only [Mat3.mul, Mat3.id3, M_m, M_m_inv] <;> grind

/-- Exact matrix inversion `M_m⁻¹ * M_m = I_3` for all `m` with `15m - 1 ≠ 0` (in particular all `m ≥ 1`). -/
theorem M_m_inv_mul (m : Rat) (hd : 15 * m - 1 ≠ 0) :
    M_m_inv m * M_m m = Mat3.id3 := by
  show Mat3.mul _ _ = Mat3.id3
  ext <;> dsimp only [Mat3.mul, Mat3.id3, M_m, M_m_inv] <;> grind

theorem M_m_mul_inv_int (m : Int) (hm : 1 ≤ m) :
    M_m (m : Rat) * M_m_inv (m : Rat) = Mat3.id3 :=
  M_m_mul_inv (m : Rat) (by have : (1 : Rat) ≤ (m : Rat) := Rat.intCast_le_intCast.mpr hm; grind)

theorem M_m_inv_mul_int (m : Int) (hm : 1 ≤ m) :
    M_m_inv (m : Rat) * M_m (m : Rat) = Mat3.id3 :=
  M_m_inv_mul (m : Rat) (by have : (1 : Rat) ≤ (m : Rat) := Rat.intCast_le_intCast.mpr hm; grind)

/-- Exact determinant `det(M_m) = (15m - 1) / 2`. -/
theorem M_m_det (m : Rat) : (M_m m).det = (15 * m - 1) / 2 := by
  dsimp only [M_m, Mat3.det]
  grind

/-- Exact leading principal minors `(m+1)/2`, `4m`, `(15m-1)/2`, all strictly positive for `m ≥ 1`. -/
theorem M_m_leading_minors (m : Rat) :
    (M_m m).minor1 = (m + 1) / 2 ∧
    (M_m m).minor2 = 4 * m ∧
    (M_m m).det = (15 * m - 1) / 2 := by
  dsimp only [M_m, Mat3.minor1, Mat3.minor2, Mat3.det]
  refine ⟨rfl, by grind, by grind⟩

theorem M_m_minors_pos (m : Int) (hm : 1 ≤ m) :
    0 < (M_m (m : Rat)).minor1 ∧
    0 < (M_m (m : Rat)).minor2 ∧
    0 < (M_m (m : Rat)).det := by
  have hm' : (1 : Rat) ≤ (m : Rat) := Rat.intCast_le_intCast.mpr hm
  obtain ⟨h1, h2, h3⟩ := M_m_leading_minors (m : Rat)
  refine ⟨by grind, by grind, by grind⟩

/-- Sylvester positive-definiteness of `M_m` for every integer `m ≥ 1`. -/
theorem M_m_posDef (m : Int) (hm : 1 ≤ m) : (M_m (m : Rat)).IsPosDef := by
  obtain ⟨h1, h2, h3⟩ := M_m_minors_pos m hm
  exact Mat3.posDef_of_sylvester (M_m (m : Rat)) (M_m_symm (m : Rat)) h1 h2 h3

/-- Strict diagonal bounds on `M_m⁻¹` for every `m ≥ 1`. -/
theorem M_m_inv_diag_bounds (m : Int) (hm : 1 ≤ m) :
    2 < (M_m_inv (m : Rat)).a00 ∧
    1 / 2 < (M_m_inv (m : Rat)).a11 ∧ (M_m_inv (m : Rat)).a11 < 1 ∧
    (M_m_inv (m : Rat)).a11 = (M_m_inv (m : Rat)).a22 := by
  have hm' : (1 : Rat) ≤ (m : Rat) := Rat.intCast_le_intCast.mpr hm
  dsimp only [M_m_inv]
  have hd : 0 < 15 * (m : Rat) - 1 := by grind
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [Rat.lt_div_iff hd]; grind
  · rw [Rat.lt_div_iff hd]; grind
  · rw [Rat.div_lt_iff hd]; grind

theorem avoidEuler_of_gt_one {d : Rat} (h : 1 < d) : Mat3.AvoidEuler d :=
  ⟨fun hd => by rw [hd] at h; exact Rat.lt_irrefl h,
   fun hd => by
     have h2 : (0 : Rat) < 2 := by grind
     rw [hd, Rat.lt_div_iff h2] at h
     exact absurd h (by grind)⟩

theorem avoidEuler_of_between {d : Rat} (hlo : 1 / 2 < d) (hhi : d < 1) : Mat3.AvoidEuler d :=
  ⟨fun hd => by rw [hd] at hhi; exact Rat.lt_irrefl hhi,
   fun hd => by rw [hd] at hlo; exact Rat.lt_irrefl hlo⟩

/-- Strict non-Euler property: for all `m ≥ 3` (hence all odd `m ≥ 3`), both `diag(M_m)` and `diag(M_m⁻¹)` avoid `{1, 1/2}`. -/
theorem M_m_nonEuler (m : Int) (hm : 3 ≤ m) :
    (M_m (m : Rat)).DiagAvoidEuler ∧ (M_m_inv (m : Rat)).DiagAvoidEuler := by
  have hm3 : (3 : Rat) ≤ (m : Rat) := Rat.intCast_le_intCast.mpr hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨h00, h11_lo, h11_hi, h22⟩ := M_m_inv_diag_bounds m hm1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact avoidEuler_of_gt_one (by dsimp only [M_m]; grind)
  · exact avoidEuler_of_gt_one (by dsimp only [M_m]; grind)
  · exact avoidEuler_of_gt_one (by dsimp only [M_m]; grind)
  · exact avoidEuler_of_gt_one (by grind)
  · exact avoidEuler_of_between h11_lo h11_hi
  · rw [← h22]; exact avoidEuler_of_between h11_lo h11_hi

/-! ## Family 2: $N_p = \mathcal{D}_{p^2, p}((2))$ (Theorem 1.3) and $N_2$ ($p=2$, $\det = 13$) -/

/-- The rank-3 integer matrix `N_p = D_{p^2, p}((2))`. -/
def N_p (p : Rat) : Mat3 Rat :=
  ⟨ 3,   p,       -p,
    p,   p * p,   1 - p * p,
    -p,  1 - p * p, p * p ⟩

/-- Exact integer form of `N_p` for `p : Int`. -/
def N_p_int (p : Int) : Mat3 Int :=
  ⟨ 3,   p,       -p,
    p,   p * p,   1 - p * p,
    -p,  1 - p * p, p * p ⟩

theorem N_p_eq_toRat (p : Int) : N_p (p : Rat) = (N_p_int p).toRat := by
  ext <;> dsimp only [N_p, N_p_int, Mat3.toRat] <;> push_cast <;> rfl

/-- Exact inverse `N_p⁻¹` with diagonal `(2p^2 - 1)/(4p^2 - 3), 2p^2/(4p^2 - 3), 2p^2/(4p^2 - 3)`. -/
def N_p_inv (p : Rat) : Mat3 Rat :=
  let d := 4 * p * p - 3
  ⟨ (2 * p * p - 1) / d, -p / d,              p / d,
    -p / d,              (2 * p * p) / d,     (2 * p * p - 3) / d,
    p / d,               (2 * p * p - 3) / d, (2 * p * p) / d ⟩

theorem N_p_eq_durfee (p : Rat) (hp : p ≠ 0) :
    N_p p = durfeeLift3 2 (p * p) p := by
  ext <;> dsimp only [N_p, durfeeLift3] <;> grind

theorem N_p_inv_eq_durfee (p : Rat) (hp : p ≠ 0) (hd : 4 * p * p - 3 ≠ 0) :
    N_p_inv p = durfeeLift3 (1 / 2) (2 * p * p / (4 * p * p - 3)) (-p / (4 * p * p - 3)) := by
  ext <;> dsimp only [N_p_inv, durfeeLift3] <;> grind

theorem N_p_symm (p : Rat) : (N_p p).IsSymm := ⟨rfl, rfl, rfl⟩

theorem N_p_inv_symm (p : Rat) : (N_p_inv p).IsSymm := ⟨rfl, rfl, rfl⟩

theorem N_p_mul_inv (p : Rat) (hd : 4 * p * p - 3 ≠ 0) :
    N_p p * N_p_inv p = Mat3.id3 := by
  show Mat3.mul _ _ = Mat3.id3
  ext <;> dsimp only [Mat3.mul, Mat3.id3, N_p, N_p_inv] <;> grind

theorem N_p_inv_mul (p : Rat) (hd : 4 * p * p - 3 ≠ 0) :
    N_p_inv p * N_p p = Mat3.id3 := by
  show Mat3.mul _ _ = Mat3.id3
  ext <;> dsimp only [Mat3.mul, Mat3.id3, N_p, N_p_inv] <;> grind

theorem N_p_mul_inv_int (p : Int) (hp : 1 ≤ p) :
    N_p (p : Rat) * N_p_inv (p : Rat) = Mat3.id3 :=
  N_p_mul_inv (p : Rat) (by
    have h1 : (1 : Rat) ≤ (p : Rat) := Rat.intCast_le_intCast.mpr hp
    have hsq := Mat3.rat_sq_ge_one h1
    grind)

theorem N_p_inv_mul_int (p : Int) (hp : 1 ≤ p) :
    N_p_inv (p : Rat) * N_p (p : Rat) = Mat3.id3 :=
  N_p_inv_mul (p : Rat) (by
    have h1 : (1 : Rat) ≤ (p : Rat) := Rat.intCast_le_intCast.mpr hp
    have hsq := Mat3.rat_sq_ge_one h1
    grind)

theorem N_p_det (p : Rat) : (N_p p).det = 4 * p * p - 3 := by
  dsimp only [N_p, Mat3.det]
  grind

theorem N_p_leading_minors (p : Rat) :
    (N_p p).minor1 = 3 ∧
    (N_p p).minor2 = 2 * p * p ∧
    (N_p p).det = 4 * p * p - 3 := by
  dsimp only [N_p, Mat3.minor1, Mat3.minor2, Mat3.det]
  refine ⟨rfl, by grind, by grind⟩

theorem N_p_minors_pos (p : Int) (hp : 1 ≤ p) :
    0 < (N_p (p : Rat)).minor1 ∧
    0 < (N_p (p : Rat)).minor2 ∧
    0 < (N_p (p : Rat)).det := by
  have hp' : (1 : Rat) ≤ (p : Rat) := Rat.intCast_le_intCast.mpr hp
  have hsq : (1 : Rat) ≤ (p : Rat) * (p : Rat) := Mat3.rat_sq_ge_one hp'
  obtain ⟨h1, h2, h3⟩ := N_p_leading_minors (p : Rat)
  refine ⟨by grind, by grind, by grind⟩

/-- Sylvester positive-definiteness of `N_p` for every integer `p ≥ 1` (including `N_2` at `p=2` and all `p ≥ 3`). -/
theorem N_p_posDef (p : Int) (hp : 1 ≤ p) : (N_p (p : Rat)).IsPosDef := by
  obtain ⟨h1, h2, h3⟩ := N_p_minors_pos p hp
  exact Mat3.posDef_of_sylvester (N_p (p : Rat)) (N_p_symm (p : Rat)) h1 h2 h3

/-- Exact diagonal ordering `1/2 < (2p^2 - 1)/(4p^2 - 3) < 2p^2/(4p^2 - 3) < 1` for all `p ≥ 3` (actually all `p ≥ 2`). -/
theorem N_p_inv_diag_bounds (p : Int) (hp : 3 ≤ p) :
    let d0 := (N_p_inv (p : Rat)).a00
    let d1 := (N_p_inv (p : Rat)).a11
    1 / 2 < d0 ∧ d0 < d1 ∧ d1 < 1 ∧ (N_p_inv (p : Rat)).a22 = d1 := by
  have hp' : (3 : Rat) ≤ (p : Rat) := Rat.intCast_le_intCast.mpr hp
  have hsq9 : (9 : Rat) ≤ (p : Rat) * (p : Rat) := by
    have h1 : (3 : Rat) * (p : Rat) ≤ (p : Rat) * (p : Rat) :=
      Rat.mul_le_mul_of_nonneg_right hp' (by grind)
    grind
  dsimp only [N_p_inv]
  have hd : 0 < 4 * (p : Rat) * (p : Rat) - 3 := by grind
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [Rat.lt_div_iff hd]; grind
  · rw [Rat.div_lt_iff hd, Rat.div_mul_cancel (Rat.ne_of_gt hd)]; grind
  · rw [Rat.div_lt_iff hd]; grind

/-- Strict non-Euler property of `N_p` and `N_p⁻¹` for every integer `p ≥ 3`. -/
theorem N_p_nonEuler (p : Int) (hp : 3 ≤ p) :
    (N_p (p : Rat)).DiagAvoidEuler ∧ (N_p_inv (p : Rat)).DiagAvoidEuler := by
  have hp' : (3 : Rat) ≤ (p : Rat) := Rat.intCast_le_intCast.mpr hp
  have hsq9 : (9 : Rat) ≤ (p : Rat) * (p : Rat) := by
    have h1 : (3 : Rat) * (p : Rat) ≤ (p : Rat) * (p : Rat) :=
      Rat.mul_le_mul_of_nonneg_right hp' (by grind)
    grind
  obtain ⟨h_half, h_lt, h_one, h_eq⟩ := N_p_inv_diag_bounds p hp
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact avoidEuler_of_gt_one (by dsimp only [N_p]; grind)
  · exact avoidEuler_of_gt_one (by dsimp only [N_p]; grind)
  · exact avoidEuler_of_gt_one (by dsimp only [N_p]; grind)
  · exact avoidEuler_of_between h_half (by grind)
  · exact avoidEuler_of_between (by grind) h_one
  · rw [h_eq]; exact avoidEuler_of_between (by grind) h_one

/-- Dedicated witness for `N_2 = N_p 2 = D_{4, 2}((2))` (`det = 13`, positive-definite). -/
def N_2 : Mat3 Rat := N_p 2

theorem N_2_det : N_2.det = 13 := by
  dsimp only [N_2]
  rw [N_p_det]
  grind

theorem N_2_posDef : N_2.IsPosDef := N_p_posDef 2 (by omega)

end ZagierMatrixDuality
