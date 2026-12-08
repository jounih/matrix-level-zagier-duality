import MatrixDuality
import Init.Grind.Ring.Field
import Init.Omega

/-!
# GaloisField: Exact Arithmetic in $K_2 = \mathbb{Q}(\sqrt{5})$ and $K = \mathbb{Q}[r]/(r^4 + r^2 - 1)$

Self-contained Lean 4.36.0 formalization (pure stdlib, zero `sorry`, zero `native_decide`):

1. **Quadratic field `K2` = `ℚ[z₁]/(z₁² + z₁ - 1)`**:
   - Irrationality of `√5`: `p² = 5 q² → p = 0 ∧ q = 0` in `Int` via 5-adic descent,
     implying `K2.norm x = 0 ↔ x = 0`.
   - Complete `Lean.Grind.Field K2` and `Lean.Grind.IsCharP K2 0` instances.
2. **Quartic Galois field `K4` = `ℚ[r]/(r⁴ + r² - 1)`**:
   - Exact ring arithmetic modulo `r⁴ = 1 - r²`, norm `N₄(A + Br) = N₂(A² - z₁ B²)`,
     and exact field inverse via `N₄(x) = 0 ↔ x = 0` (using `N₂(z₁) = -1` so `N₂(A)² + N₂(B)² = 0`).
   - Complete `Lean.Grind.Field K4` and `Lean.Grind.IsCharP K4 0` instances.
   - Irreducibility of `X⁴ + X² - 1` over `ℚ` (no rational roots and no quadratic factorization).
3. **Nahm saddle & Hessian inverse for `M_m` (all odd `m ≥ 1` and all `m ≠ 0`)**:
   - Saddle `Q = (r⁴, (1 + r)⁻¹, r(1 + r)⁻¹)` satisfies ALL THREE Nahm equations
     `1 - Q_i = ∏_j Q_j^{(M_m)_{ij}}` in `K4` for ALL odd `m = 2k + 1`.
   - Exact inverse `G_Mm m` of the Hessian `H_Mm m = M_m + diag(Q_i / (1 - Q_i))` in `K4`:
     `H_Mm m * G_Mm m = I_3` and `G_Mm m * H_Mm m = I_3` for ALL `m ≠ 0`.
-/

namespace ZagierMatrixDuality

/-! ## Part 1: Irrationality of $\sqrt{5}$ and the Quadratic Field $K_2 = \mathbb{Q}[z_1]/(z_1^2 + z_1 - 1)$ -/

private theorem int_sq_mod5_zero {p : Int} (h : (p * p) % 5 = 0) : p % 5 = 0 := by
  have hlt : 0 ≤ p % 5 ∧ p % 5 < 5 := ⟨Int.emod_nonneg p (by omega), Int.emod_lt_of_pos p (by omega)⟩
  have hmul : ((p % 5) * (p % 5)) % 5 = 0 := by
    rw [← Int.mul_emod, h]
  rcases (show p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 by omega) with
    h0 | h1 | h2 | h3 | h4
  · exact h0
  · rw [h1] at hmul; omega
  · rw [h2] at hmul; omega
  · rw [h3] at hmul; omega
  · rw [h4] at hmul; omega

private theorem sq_eq_five_mul_sq_aux :
    ∀ n : Nat, ∀ p q : Int, p.natAbs = n → p * p = 5 * (q * q) → p = 0 ∧ q = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p q hnat hpq
    by_cases hp0 : p = 0
    · subst hp0
      have hq0 : q * q = 0 := by omega
      exact ⟨rfl, (Int.mul_eq_zero.mp hq0).elim id id⟩
    · have hp_mod : p % 5 = 0 := int_sq_mod5_zero (by rw [hpq]; omega)
      have hp5 : p = 5 * (p / 5) := by omega
      let p1 := p / 5
      have hq_sq : q * q = 5 * (p1 * p1) := by
        have h1 : 5 * (5 * (p1 * p1)) = 5 * (q * q) := by
          calc 5 * (5 * (p1 * p1)) = (5 * p1) * (5 * p1) := by grind
            _ = p * p := by rw [← hp5]
            _ = 5 * (q * q) := hpq
        omega
      have hq_mod : q % 5 = 0 := int_sq_mod5_zero (by rw [hq_sq]; omega)
      have hq5 : q = 5 * (q / 5) := by omega
      let q1 := q / 5
      have hp1q1 : p1 * p1 = 5 * (q1 * q1) := by
        have h1 : 5 * (p1 * p1) = 5 * (5 * (q1 * q1)) := by
          calc 5 * (p1 * p1) = q * q := hq_sq.symm
            _ = (5 * q1) * (5 * q1) := by rw [← hq5]
            _ = 5 * (5 * (q1 * q1)) := by grind
        omega
      have hlt : p1.natAbs < n := by rw [← hnat]; omega
      obtain ⟨hp1_0, hq1_0⟩ := ih p1.natAbs hlt p1 q1 rfl hp1q1
      exact ⟨by dsimp only [p1] at hp1_0; omega, by dsimp only [q1] at hq1_0; omega⟩

theorem int_sq_eq_five_mul_sq {p q : Int} (h : p * p = 5 * (q * q)) : p = 0 ∧ q = 0 :=
  sq_eq_five_mul_sq_aux p.natAbs p q rfl h

private theorem rat_eq_num_div_den (x : Rat) : (x.num : Rat) = x * (x.den : Rat) := by
  have hdx : (x.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp x.den_nz
  have hx : (x.num : Rat) / (x.den : Rat) = x := by
    rw [← Rat.intCast_natCast x.den, ← Rat.divInt_eq_div, Rat.num_divInt_den]
  exact (Rat.div_mul_cancel hdx).symm.trans (congrArg (· * (x.den : Rat)) hx)

/-- In `ℚ`, `x² = 5 y²` implies `x = 0 ∧ y = 0`. -/
theorem rat_sq_eq_five_mul_sq {x y : Rat} (h : x * x = 5 * (y * y)) : x = 0 ∧ y = 0 := by
  have hx : (x.num : Rat) = x * (x.den : Rat) := rat_eq_num_div_den x
  have hy : (y.num : Rat) = y * (y.den : Rat) := rat_eq_num_div_den y
  let P : Int := x.num * (y.den : Int)
  let Q : Int := y.num * (x.den : Int)
  have hPQ_rat : ((P * P : Int) : Rat) = ((5 * (Q * Q) : Int) : Rat) := by
    push_cast [P, Q]
    calc (x.num : Rat) * (y.den : Rat) * ((x.num : Rat) * (y.den : Rat))
        = (x * (x.den : Rat)) * (y.den : Rat) * ((x * (x.den : Rat)) * (y.den : Rat)) := by rw [hx]
      _ = (x * x) * ((x.den : Rat) * (x.den : Rat) * ((y.den : Rat) * (y.den : Rat))) := by grind
      _ = (5 * (y * y)) * ((x.den : Rat) * (x.den : Rat) * ((y.den : Rat) * (y.den : Rat))) := by rw [h]
      _ = 5 * ((y * (y.den : Rat)) * (x.den : Rat) * ((y * (y.den : Rat)) * (x.den : Rat))) := by grind
      _ = 5 * ((y.num : Rat) * (x.den : Rat) * ((y.num : Rat) * (x.den : Rat))) := by rw [← hy]
  have hPQ : P * P = 5 * (Q * Q) := Rat.intCast_inj.mp hPQ_rat
  obtain ⟨hP, hQ⟩ := int_sq_eq_five_mul_sq hPQ
  have hdx0 : (x.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr x.den_nz
  have hdy0 : (y.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr y.den_nz
  have hxnum : x.num = 0 := (Int.mul_eq_zero.mp hP).resolve_right hdy0
  have hynum : y.num = 0 := (Int.mul_eq_zero.mp hQ).resolve_right hdx0
  have hdxr : (x.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp x.den_nz
  have hdyr : (y.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp y.den_nz
  have hx0 : x = 0 := by
    have : x * (x.den : Rat) = 0 := by rw [← hx, hxnum]; rfl
    grind
  have hy0 : y = 0 := by
    have : y * (y.den : Rat) = 0 := by rw [← hy, hynum]; rfl
    grind
  exact ⟨hx0, hy0⟩

/-- Quadratic field `K2 = ℚ[z₁]/(z₁² + z₁ - 1)` represented as `c0 + c1 * z₁`. -/
@[ext]
structure K2 where
  c0 : Rat
  c1 : Rat
  deriving Repr, DecidableEq

namespace K2

def zero : K2 := ⟨0, 0⟩
def one : K2 := ⟨1, 0⟩
def z1 : K2 := ⟨0, 1⟩
def ofRat (q : Rat) : K2 := ⟨q, 0⟩

instance : Zero K2 := ⟨zero⟩
instance : One K2 := ⟨one⟩
instance (n : Nat) : OfNat K2 n := ⟨ofRat n⟩
instance : NatCast K2 := ⟨fun n => ofRat n⟩
instance : IntCast K2 := ⟨fun i => ofRat i⟩

def add (x y : K2) : K2 := ⟨x.c0 + y.c0, x.c1 + y.c1⟩
def neg (x : K2) : K2 := ⟨-x.c0, -x.c1⟩
def sub (x y : K2) : K2 := ⟨x.c0 - y.c0, x.c1 - y.c1⟩
def mul (x y : K2) : K2 := ⟨x.c0 * y.c0 + x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0 - x.c1 * y.c1⟩
def smul (q : Rat) (x : K2) : K2 := ⟨q * x.c0, q * x.c1⟩

def conj (x : K2) : K2 := ⟨x.c0 - x.c1, -x.c1⟩
def norm (x : K2) : Rat := x.c0 * x.c0 - x.c0 * x.c1 - x.c1 * x.c1
def trace (x : K2) : Rat := 2 * x.c0 - x.c1

def inv (x : K2) : K2 :=
  let n := x.norm
  if n = 0 then 0 else smul (1 / n) x.conj

def div (x y : K2) : K2 := mul x (inv y)

instance : Add K2 := ⟨add⟩
instance : Neg K2 := ⟨neg⟩
instance : Sub K2 := ⟨sub⟩
instance : Mul K2 := ⟨mul⟩
instance : Inv K2 := ⟨inv⟩
instance : Div K2 := ⟨div⟩
instance : SMul Nat K2 := ⟨fun n x => smul n x⟩
instance : SMul Int K2 := ⟨fun i x => smul i x⟩

def pow (x : K2) : Nat → K2
  | 0 => 1
  | n + 1 => mul (pow x n) x

def zpow (x : K2) : Int → K2
  | Int.ofNat n => pow x n
  | Int.negSucc n => inv (pow x (n + 1))

instance : HPow K2 Nat K2 := ⟨pow⟩
instance : HPow K2 Int K2 := ⟨zpow⟩

theorem zero_def : (0 : K2) = ⟨0, 0⟩ := rfl
theorem one_def : (1 : K2) = ⟨1, 0⟩ := rfl
theorem add_def (x y : K2) : x + y = add x y := rfl
theorem neg_def (x : K2) : -x = neg x := rfl
theorem sub_def (x y : K2) : x - y = sub x y := rfl
theorem mul_def (x y : K2) : x * y = mul x y := rfl
theorem inv_def (x : K2) : x⁻¹ = inv x := rfl
theorem pow_zero_def (x : K2) : x ^ 0 = 1 := rfl
theorem pow_succ_def (x : K2) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem ofNat_def (n : Nat) : (OfNat.ofNat n : K2) = ofRat n := rfl
theorem natCast_def (n : Nat) : (n : K2) = ofRat n := rfl
theorem intCast_def (i : Int) : (i : K2) = ofRat i := rfl
theorem nsmul_def (n : Nat) (x : K2) : n • x = smul n x := rfl
theorem zsmul_def (i : Int) (x : K2) : i • x = smul i x := rfl

theorem norm_mul (x y : K2) : (x * y).norm = x.norm * y.norm := by
  rw [mul_def]
  dsimp only [mul, norm]
  grind

theorem norm_z1 : z1.norm = -1 := by
  dsimp only [z1, norm]
  grind

theorem norm_eq_zero_iff (x : K2) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro hn
    have hsq : (2 * x.c0 - x.c1) * (2 * x.c0 - x.c1) = 5 * (x.c1 * x.c1) := by
      dsimp only [norm] at hn
      grind
    obtain ⟨h1, h2⟩ := rat_sq_eq_five_mul_sq hsq
    rw [zero_def]
    ext <;> dsimp only <;> grind
  · intro hx
    subst hx
    dsimp only [norm, zero_def, zero]
    grind

theorem mul_conj (x : K2) : x * x.conj = ofRat x.norm := by
  rw [mul_def]
  ext <;> dsimp only [mul, conj, ofRat, norm] <;> grind

theorem mul_inv_cancel {x : K2} (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  have hn : x.norm ≠ 0 := fun h => hx ((norm_eq_zero_iff x).mp h)
  rw [mul_def, inv_def, one_def]
  dsimp only [inv]
  rw [ite_eq_right hn]
  dsimp only [norm] at hn
  ext <;> dsimp only [mul, smul, conj, norm] <;> grind

theorem inv_zero : (0 : K2)⁻¹ = 0 := by
  rw [inv_def]
  have h0 : (0 : K2).norm = 0 := (norm_eq_zero_iff 0).mpr rfl
  dsimp only [inv]
  rw [ite_eq_left h0]

theorem inv_inv (x : K2) : x⁻¹⁻¹ = x := by
  by_cases hx : x = 0
  · subst hx; simp only [inv_zero]
  · have h1 := mul_inv_cancel hx
    have hinv_ne : x⁻¹ ≠ 0 := by
      intro h
      rw [h, mul_def] at h1
      have h0 : K2.mul x (0 : K2) = 0 := by
        ext <;> dsimp only [mul, zero_def, zero] <;> grind
      rw [h0] at h1
      have : (0 : Rat) = 1 := congrArg K2.c0 h1
      grind
    have h2 := mul_inv_cancel hinv_ne
    have hm_assoc : ∀ a b c : K2, a * b * c = a * (b * c) := fun a b c => by
      simp only [mul_def]; ext <;> dsimp only [mul] <;> grind
    have hm_comm : ∀ a b : K2, a * b = b * a := fun a b => by
      simp only [mul_def]; ext <;> dsimp only [mul] <;> grind
    have hm_one : ∀ a : K2, a * 1 = a := fun a => by
      rw [mul_def, one_def]; ext <;> dsimp only [mul] <;> grind
    calc x⁻¹⁻¹ = 1 * x⁻¹⁻¹ := by rw [hm_comm, hm_one]
      _ = (x * x⁻¹) * x⁻¹⁻¹ := by rw [h1]
      _ = x * (x⁻¹ * x⁻¹⁻¹) := hm_assoc x x⁻¹ x⁻¹⁻¹
      _ = x * 1 := by rw [h2]
      _ = x := hm_one x

instance instField : Lean.Grind.Field K2 where
  add_zero a := by rw [add_def, zero_def]; ext <;> dsimp only [add, zero] <;> grind
  add_comm a b := by simp only [add_def]; ext <;> dsimp only [add] <;> grind
  add_assoc a b c := by simp only [add_def]; ext <;> dsimp only [add] <;> grind
  mul_assoc a b c := by simp only [mul_def]; ext <;> dsimp only [mul] <;> grind
  mul_one a := by rw [mul_def, one_def]; ext <;> dsimp only [mul, one] <;> grind
  one_mul a := by rw [mul_def, one_def]; ext <;> dsimp only [mul, one] <;> grind
  left_distrib a b c := by simp only [mul_def, add_def]; ext <;> dsimp only [mul, add] <;> grind
  right_distrib a b c := by simp only [mul_def, add_def]; ext <;> dsimp only [mul, add] <;> grind
  zero_mul a := by rw [mul_def, zero_def]; ext <;> dsimp only [mul, zero] <;> grind
  mul_zero a := by rw [mul_def, zero_def]; ext <;> dsimp only [mul, zero] <;> grind
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ n := by
    rw [add_def, ofNat_def, ofNat_def, one_def]
    ext <;> dsimp only [ofRat, add, one] <;> push_cast <;> grind
  ofNat_eq_natCast n := rfl
  nsmul_eq_natCast_mul n a := by
    rw [nsmul_def, mul_def, natCast_def]
    ext <;> dsimp only [smul, ofRat, mul] <;> grind
  neg_add_cancel a := by
    rw [add_def, neg_def, zero_def]
    ext <;> dsimp only [add, neg, zero] <;> grind
  sub_eq_add_neg a b := by
    rw [sub_def, add_def, neg_def]
    ext <;> dsimp only [sub, add, neg] <;> grind
  neg_zsmul i a := by
    rw [zsmul_def, zsmul_def, neg_def]
    ext <;> dsimp only [smul, neg] <;> push_cast <;> grind
  zsmul_natCast_eq_nsmul n a := rfl
  intCast_ofNat n := rfl
  intCast_neg i := by
    rw [intCast_def, neg_def, intCast_def]
    ext <;> dsimp only [ofRat, neg] <;> push_cast <;> grind
  mul_comm a b := by simp only [mul_def]; ext <;> dsimp only [mul] <;> grind
  div_eq_mul_inv a b := rfl
  zero_ne_one := by intro h; have := congrArg K2.c0 h; rw [zero_def, one_def] at this; dsimp only at this; grind
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv_cancel
  zpow_zero a := rfl
  zpow_succ a n := rfl
  zpow_neg a n := by
    cases n with
    | ofNat m =>
      cases m with
      | zero =>
        change (1 : K2) = (1 : K2)⁻¹
        rw [inv_def, one_def]
        dsimp only [inv, one, norm, conj, smul]
        ext <;> grind
      | succ m => rfl
    | negSucc m =>
      change pow a (m + 1) = (inv (pow a (m + 1)))⁻¹
      exact (inv_inv (pow a (m + 1))).symm

instance instIsCharP : Lean.Grind.IsCharP K2 0 :=
  Lean.Grind.IsCharP.mk' 0 K2 fun x => by
    constructor
    · intro hx
      rw [ofNat_def, zero_def] at hx
      have h0 : (x : Rat) = 0 := congrArg K2.c0 hx
      have hnat : x = 0 := Rat.natCast_eq_zero_iff.mp h0
      omega
    · intro hx
      have : x = 0 := by omega
      subst this; rfl

theorem z1_sq_eq : z1 ^ 2 + z1 - 1 = 0 := by
  rw [pow_succ_def, pow_succ_def, pow_zero_def, mul_def, mul_def, add_def, sub_def, one_def, zero_def]
  ext <;> dsimp only [z1, mul, add, sub, one, zero] <;> grind

end K2

/-! ## Part 2: Quartic Galois Field $K_4 = \mathbb{Q}[r]/(r^4 + r^2 - 1)$ -/

/-- Element `c0 + c1*r + c2*r² + c3*r³` of `K = ℚ[r]/(r⁴ + r² - 1)`. -/
@[ext]
structure K4 where
  c0 : Rat
  c1 : Rat
  c2 : Rat
  c3 : Rat
  deriving Repr, DecidableEq

namespace K4

def zero : K4 := ⟨0, 0, 0, 0⟩
def one : K4 := ⟨1, 0, 0, 0⟩
def r : K4 := ⟨0, 1, 0, 0⟩
def ofRat (q : Rat) : K4 := ⟨q, 0, 0, 0⟩

instance : Zero K4 := ⟨zero⟩
instance : One K4 := ⟨one⟩
instance (n : Nat) : OfNat K4 n := ⟨ofRat n⟩
instance : NatCast K4 := ⟨fun n => ofRat n⟩
instance : IntCast K4 := ⟨fun i => ofRat i⟩

def add (x y : K4) : K4 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def neg (x : K4) : K4 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

def sub (x y : K4) : K4 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def smul (q : Rat) (x : K4) : K4 :=
  ⟨q * x.c0, q * x.c1, q * x.c2, q * x.c3⟩

/-- Multiplication modulo `r⁴ + r² - 1 = 0` (`r⁴ = 1 - r²`, `r⁵ = r - r³`, `r⁶ = -1 + 2r²`). -/
def mul (x y : K4) : K4 :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let p4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let p5 := x.c2 * y.c3 + x.c3 * y.c2
  let p6 := x.c3 * y.c3
  ⟨ p0 + p4 - p6,
    p1 + p5,
    p2 - p4 + 2 * p6,
    p3 - p5 ⟩

/-- Embed `K2 = ℚ[r²]/(r⁴ + r² - 1)` into `K4`. -/
def ofK2 (u : K2) : K4 := ⟨u.c0, 0, u.c1, 0⟩

/-- Even part `A ∈ K2` and odd part `B ∈ K2` such that `x = A + B * r`. -/
def evenK2 (x : K4) : K2 := ⟨x.c0, x.c2⟩
def oddK2 (x : K4) : K2 := ⟨x.c1, x.c3⟩

/-- Relative quadratic norm `N_{K4/K2}(A + B r) = A² - r² B² ∈ K2`. -/
def quadNorm (x : K4) : K2 :=
  let A := x.evenK2
  let B := x.oddK2
  A * A - K2.z1 * (B * B)

/-- Absolute norm `N_{K4/ℚ}(x) = N₂(N_{K4/K2}(x)) ∈ ℚ`. -/
def norm (x : K4) : Rat := x.quadNorm.norm

/-- Adjugate `adj(x) = (A - B r) * conj(A² - r² B²)` satisfying `x * adj(x) = ofRat x.norm`. -/
def adj (x : K4) : K4 :=
  mul ⟨x.c0, -x.c1, x.c2, -x.c3⟩ (ofK2 x.quadNorm.conj)

def inv (x : K4) : K4 :=
  let n := x.norm
  if n = 0 then 0 else smul (1 / n) x.adj

def div (x y : K4) : K4 := mul x (inv y)

instance : Add K4 := ⟨add⟩
instance : Neg K4 := ⟨neg⟩
instance : Sub K4 := ⟨sub⟩
instance : Mul K4 := ⟨mul⟩
instance : Inv K4 := ⟨inv⟩
instance : Div K4 := ⟨div⟩
instance : SMul Nat K4 := ⟨fun n x => smul n x⟩
instance : SMul Int K4 := ⟨fun i x => smul i x⟩

def pow (x : K4) : Nat → K4
  | 0 => 1
  | n + 1 => mul (pow x n) x

def zpow (x : K4) : Int → K4
  | Int.ofNat n => pow x n
  | Int.negSucc n => inv (pow x (n + 1))

instance : HPow K4 Nat K4 := ⟨pow⟩
instance : HPow K4 Int K4 := ⟨zpow⟩

theorem zero_def : (0 : K4) = ⟨0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : K4) = ⟨1, 0, 0, 0⟩ := rfl
theorem add_def (x y : K4) : x + y = add x y := rfl
theorem neg_def (x : K4) : -x = neg x := rfl
theorem sub_def (x y : K4) : x - y = sub x y := rfl
theorem mul_def (x y : K4) : x * y = mul x y := rfl
theorem inv_def (x : K4) : x⁻¹ = inv x := rfl
theorem pow_zero_def (x : K4) : x ^ 0 = 1 := rfl
theorem pow_succ_def (x : K4) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem ofNat_def (n : Nat) : (OfNat.ofNat n : K4) = ofRat n := rfl
theorem natCast_def (n : Nat) : (n : K4) = ofRat n := rfl
theorem intCast_def (i : Int) : (i : K4) = ofRat i := rfl
theorem nsmul_def (n : Nat) (x : K4) : n • x = smul n x := rfl
theorem zsmul_def (i : Int) (x : K4) : i • x = smul i x := rfl

theorem mul_adj (x : K4) : mul x x.adj = ofRat x.norm := by
  ext <;>
    dsimp only [mul, adj, ofK2, quadNorm, evenK2, oddK2, K2.conj, K2.norm, K2.z1, ofRat,
      K2.mul_def, K2.sub_def, K2.mul, K2.sub, norm] <;>
    grind

theorem norm_eq_zero_iff (x : K4) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro hn
    have hqn : x.quadNorm = 0 := (K2.norm_eq_zero_iff x.quadNorm).mp hn
    have hrel : x.evenK2 * x.evenK2 = K2.z1 * (x.oddK2 * x.oddK2) := by
      have : x.evenK2 * x.evenK2 - K2.z1 * (x.oddK2 * x.oddK2) = 0 := hqn
      grind
    have hn2 : (x.evenK2.norm) * (x.evenK2.norm) + (x.oddK2.norm) * (x.oddK2.norm) = 0 := by
      have hm := congrArg K2.norm hrel
      rw [K2.norm_mul, K2.norm_mul, K2.norm_mul, K2.norm_z1] at hm
      grind
    have hsqA : 0 ≤ x.evenK2.norm * x.evenK2.norm := Mat3.rat_sq_nonneg _
    have hsqB : 0 ≤ x.oddK2.norm * x.oddK2.norm := Mat3.rat_sq_nonneg _
    have hnA : x.evenK2.norm = 0 := by
      have : x.evenK2.norm * x.evenK2.norm = 0 := by grind
      exact (Rat.mul_eq_zero.mp this).elim id id
    have hnB : x.oddK2.norm = 0 := by
      have : x.oddK2.norm * x.oddK2.norm = 0 := by grind
      exact (Rat.mul_eq_zero.mp this).elim id id
    have hA : x.evenK2 = 0 := (K2.norm_eq_zero_iff _).mp hnA
    have hB : x.oddK2 = 0 := (K2.norm_eq_zero_iff _).mp hnB
    have h0 := congrArg K2.c0 hA
    have h2 := congrArg K2.c1 hA
    have h1 := congrArg K2.c0 hB
    have h3 := congrArg K2.c1 hB
    rw [K2.zero_def] at h0 h1 h2 h3
    rw [zero_def]
    ext <;> assumption
  · intro hx
    subst hx
    dsimp only [norm, quadNorm, evenK2, oddK2, K2.norm, K2.z1, zero_def, zero,
      K2.mul_def, K2.sub_def, K2.mul, K2.sub]
    grind

theorem mul_inv_cancel {x : K4} (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  have hn : x.norm ≠ 0 := fun h => hx ((norm_eq_zero_iff x).mp h)
  rw [mul_def, inv_def, one_def]
  dsimp only [inv]
  rw [ite_eq_right hn]
  dsimp only [norm, quadNorm, evenK2, oddK2, K2.norm, K2.z1, K2.mul_def, K2.sub_def, K2.mul, K2.sub] at hn
  ext <;>
    dsimp only [mul, smul, adj, ofK2, quadNorm, evenK2, oddK2, K2.conj, K2.norm, K2.z1, one,
      K2.mul_def, K2.sub_def, K2.mul, K2.sub, norm] <;>
    grind

theorem inv_zero : (0 : K4)⁻¹ = 0 := by
  rw [inv_def]
  have h0 : (0 : K4).norm = 0 := (norm_eq_zero_iff 0).mpr rfl
  dsimp only [inv]
  rw [ite_eq_left h0]

theorem inv_inv (x : K4) : x⁻¹⁻¹ = x := by
  by_cases hx : x = 0
  · subst hx; simp only [inv_zero]
  · have h1 := mul_inv_cancel hx
    have hinv_ne : x⁻¹ ≠ 0 := by
      intro h
      rw [h, mul_def] at h1
      have h0 : K4.mul x (0 : K4) = 0 := by
        ext <;> dsimp only [mul, zero_def, zero] <;> grind
      rw [h0] at h1
      have : (0 : Rat) = 1 := congrArg K4.c0 h1
      grind
    have h2 := mul_inv_cancel hinv_ne
    have hm_assoc : ∀ a b c : K4, a * b * c = a * (b * c) := fun a b c => by
      simp only [mul_def]; ext <;> dsimp only [mul] <;> grind
    have hm_comm : ∀ a b : K4, a * b = b * a := fun a b => by
      simp only [mul_def]; ext <;> dsimp only [mul] <;> grind
    have hm_one : ∀ a : K4, a * 1 = a := fun a => by
      rw [mul_def, one_def]; ext <;> dsimp only [mul, one] <;> grind
    calc x⁻¹⁻¹ = 1 * x⁻¹⁻¹ := by rw [hm_comm, hm_one]
      _ = (x * x⁻¹) * x⁻¹⁻¹ := by rw [h1]
      _ = x * (x⁻¹ * x⁻¹⁻¹) := hm_assoc x x⁻¹ x⁻¹⁻¹
      _ = x * 1 := by rw [h2]
      _ = x := hm_one x

instance instField : Lean.Grind.Field K4 where
  add_zero a := by rw [add_def, zero_def]; ext <;> dsimp only [add, zero] <;> grind
  add_comm a b := by simp only [add_def]; ext <;> dsimp only [add] <;> grind
  add_assoc a b c := by simp only [add_def]; ext <;> dsimp only [add] <;> grind
  mul_assoc a b c := by simp only [mul_def]; ext <;> dsimp only [mul] <;> grind
  mul_one a := by rw [mul_def, one_def]; ext <;> dsimp only [mul, one] <;> grind
  one_mul a := by rw [mul_def, one_def]; ext <;> dsimp only [mul, one] <;> grind
  left_distrib a b c := by simp only [mul_def, add_def]; ext <;> dsimp only [mul, add] <;> grind
  right_distrib a b c := by simp only [mul_def, add_def]; ext <;> dsimp only [mul, add] <;> grind
  zero_mul a := by rw [mul_def, zero_def]; ext <;> dsimp only [mul, zero] <;> grind
  mul_zero a := by rw [mul_def, zero_def]; ext <;> dsimp only [mul, zero] <;> grind
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ n := by
    rw [add_def, ofNat_def, ofNat_def, one_def]
    ext <;> dsimp only [ofRat, add, one] <;> push_cast <;> grind
  ofNat_eq_natCast n := rfl
  nsmul_eq_natCast_mul n a := by
    rw [nsmul_def, mul_def, natCast_def]
    ext <;> dsimp only [smul, ofRat, mul] <;> grind
  neg_add_cancel a := by
    rw [add_def, neg_def, zero_def]
    ext <;> dsimp only [add, neg, zero] <;> grind
  sub_eq_add_neg a b := by
    rw [sub_def, add_def, neg_def]
    ext <;> dsimp only [sub, add, neg] <;> grind
  neg_zsmul i a := by
    rw [zsmul_def, zsmul_def, neg_def]
    ext <;> dsimp only [smul, neg] <;> push_cast <;> grind
  zsmul_natCast_eq_nsmul n a := rfl
  intCast_ofNat n := rfl
  intCast_neg i := by
    rw [intCast_def, neg_def, intCast_def]
    ext <;> dsimp only [ofRat, neg] <;> push_cast <;> grind
  mul_comm a b := by simp only [mul_def]; ext <;> dsimp only [mul] <;> grind
  div_eq_mul_inv a b := rfl
  zero_ne_one := by intro h; have := congrArg K4.c0 h; rw [zero_def, one_def] at this; dsimp only [zero, one] at this; grind
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv_cancel
  zpow_zero a := rfl
  zpow_succ a n := rfl
  zpow_neg a n := by
    cases n with
    | ofNat m =>
      cases m with
      | zero =>
        change (1 : K4) = (1 : K4)⁻¹
        rw [inv_def, one_def]
        dsimp only [inv, one, norm, quadNorm, evenK2, oddK2, K2.norm, K2.z1, K2.conj, K2.mul_def, K2.sub_def, K2.mul, K2.sub, ofK2, adj, mul, smul]
        ext <;> grind
      | succ m => rfl
    | negSucc m =>
      change pow a (m + 1) = (inv (pow a (m + 1)))⁻¹
      exact (inv_inv (pow a (m + 1))).symm

instance instIsCharP : Lean.Grind.IsCharP K4 0 :=
  Lean.Grind.IsCharP.mk' 0 K4 fun x => by
    constructor
    · intro hx
      rw [ofNat_def, zero_def] at hx
      have h0 : (x : Rat) = 0 := congrArg K4.c0 hx
      have hnat : x = 0 := Rat.natCast_eq_zero_iff.mp h0
      omega
    · intro hx
      have : x = 0 := by omega
      subst this; rfl

/-- Minimal polynomial relation `r⁴ + r² - 1 = 0` in `K4`. -/
theorem r_poly_eq : r ^ 4 + r ^ 2 - 1 = 0 := by
  simp only [pow_succ_def, pow_zero_def, mul_def, add_def, sub_def, one_def, zero_def]
  ext <;> dsimp only [r, mul, add, sub, one, zero] <;> grind

/-- Linear independence of `{1, r, r², r³}` over `ℚ` in `K4`. -/
theorem basis_linear_indep (a0 a1 a2 a3 : Rat) :
    ofRat a0 + ofRat a1 * r + ofRat a2 * r ^ 2 + ofRat a3 * r ^ 3 = 0 ↔
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have heq : ofRat a0 + ofRat a1 * r + ofRat a2 * r ^ 2 + ofRat a3 * r ^ 3 = ⟨a0, a1, a2, a3⟩ := by
    simp only [pow_succ_def, pow_zero_def, mul_def, add_def, one_def]
    ext <;> dsimp only [ofRat, r, mul, add, one] <;> grind
  rw [heq, zero_def]
  constructor
  · intro h
    exact ⟨congrArg c0 h, congrArg c1 h, congrArg c2 h, congrArg c3 h⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Irreducibility of `X⁴ + X² - 1` over `ℚ`: no rational roots and no quadratic factorization. -/
theorem quartic_no_rational_root (x : Rat) : x * x * x * x + x * x - 1 ≠ 0 := by
  intro h
  have hsq : (2 * (x * x) + 1) * (2 * (x * x) + 1) = 5 * (1 * 1) := by grind
  obtain ⟨_, h1⟩ := rat_sq_eq_five_mul_sq hsq
  grind

theorem quartic_no_quadratic_factor (a b c d : Rat) :
    ¬(a + c = 0 ∧ b + d + a * c = 1 ∧ a * d + b * c = 0 ∧ b * d = -1) := by
  rintro ⟨h3, h2, h1, h0⟩
  have hc : c = -a := by grind
  rw [hc] at h2 h1
  by_cases ha : a = 0
  · subst ha
    have hd : d = 1 - b := by grind
    rw [hd] at h0
    have hsq : (2 * b - 1) * (2 * b - 1) = 5 * (1 * 1) := by grind
    obtain ⟨_, h_one⟩ := rat_sq_eq_five_mul_sq hsq
    grind
  · have hdb : a * (d - b) = 0 := by grind
    have hd : d = b := by grind
    rw [hd] at h0
    have hnn : 0 ≤ b * b := Mat3.rat_sq_nonneg b
    grind

end K4

/-! ## Part 3: Nahm Saddle $Q$ and Hessian Inverse $G_m$ for $M_m$ in $K = \mathbb{Q}(r)$ -/

/-- Nahm saddle `Q = (r⁴, (1 + r)⁻¹, r(1 + r)⁻¹)` in `K4`. -/
def Q0 : K4 := K4.r ^ 4
def Q1 : K4 := (1 + K4.r)⁻¹
def Q2 : K4 := K4.r * (1 + K4.r)⁻¹

theorem one_add_r_ne_zero : (1 : K4) + K4.r ≠ 0 := by
  intro h
  rw [K4.add_def, K4.one_def, K4.zero_def] at h
  have := congrArg K4.c0 h
  dsimp only [K4.add, K4.one, K4.r, K4.zero] at this
  grind

theorem Q0_eq : Q0 = ⟨1, 0, -1, 0⟩ := by
  dsimp only [Q0]
  simp only [K4.pow_succ_def, K4.pow_zero_def, K4.mul_def, K4.one_def]
  ext <;> dsimp only [K4.mul, K4.r, K4.one] <;> grind

theorem Q1_eq : Q1 = ⟨2, -2, 1, -1⟩ := by
  have hmul : (1 + K4.r) * (⟨2, -2, 1, -1⟩ : K4) = 1 := by
    rw [K4.add_def, K4.mul_def, K4.one_def]
    ext <;> dsimp only [K4.mul, K4.add, K4.one, K4.r] <;> grind
  have hinv := Lean.Grind.Field.eq_inv_of_mul_eq_one (a := (⟨2, -2, 1, -1⟩ : K4)) (b := 1 + K4.r)
    (by rw [Lean.Grind.CommSemiring.mul_comm]; exact hmul)
  exact hinv.symm

theorem Q2_eq : Q2 = ⟨-1, 2, -1, 1⟩ := by
  change K4.r * Q1 = ⟨-1, 2, -1, 1⟩
  rw [Q1_eq, K4.mul_def]
  ext <;> dsimp only [K4.mul, K4.r] <;> grind

theorem Q0_ne_zero : Q0 ≠ 0 := by
  intro h; have := congrArg K4.c0 h; rw [Q0_eq, K4.zero_def] at this; dsimp only [K4.zero] at this; grind

theorem Q1_ne_zero : Q1 ≠ 0 := by
  intro h; have := congrArg K4.c0 h; rw [Q1_eq, K4.zero_def] at this; dsimp only [K4.zero] at this; grind

theorem Q2_ne_zero : Q2 ≠ 0 := by
  intro h; have := congrArg K4.c0 h; rw [Q2_eq, K4.zero_def] at this; dsimp only [K4.zero] at this; grind

theorem one_sub_Q0_eq : 1 - Q0 = K4.r ^ 2 := by
  rw [Q0_eq]
  simp only [K4.pow_succ_def, K4.pow_zero_def, K4.mul_def, K4.sub_def, K4.one_def]
  ext <;> dsimp only [K4.mul, K4.sub, K4.one, K4.r] <;> grind

theorem one_sub_Q0_ne_zero : 1 - Q0 ≠ 0 := by
  rw [one_sub_Q0_eq]
  simp only [K4.pow_succ_def, K4.pow_zero_def, K4.mul_def, K4.one_def]
  intro h
  have := congrArg K4.c2 h
  rw [K4.zero_def] at this
  dsimp only [K4.mul, K4.r, K4.one, K4.zero] at this
  grind

theorem one_sub_Q1_eq_Q2 : 1 - Q1 = Q2 := by
  rw [Q1_eq, Q2_eq, K4.sub_def, K4.one_def]
  ext <;> dsimp only [K4.sub, K4.one] <;> grind

theorem one_sub_Q2_eq_Q1 : 1 - Q2 = Q1 := by
  rw [Q1_eq, Q2_eq, K4.sub_def, K4.one_def]
  ext <;> dsimp only [K4.sub, K4.one] <;> grind

theorem Q2_eq_r_mul_Q1 : Q2 = K4.r * Q1 := rfl

private theorem k4_zpow_add {x : K4} (hx : x ≠ 0) (a b : Int) : x ^ (a + b) = x ^ a * x ^ b :=
  Lean.Grind.Field.zpow_add hx a b

private theorem k4_zpow_nat (x : K4) (n : Nat) : x ^ (n : Int) = x ^ n :=
  Lean.Grind.Field.zpow_natCast x n

private theorem r4_pow_eq (k : Nat) : Q0 ^ k = K4.r ^ (4 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc Q0 ^ (k + 1) = Q0 ^ k * Q0 := rfl
      _ = K4.r ^ (4 * k) * K4.r ^ 4 := by rw [ih, Q0]
      _ = K4.r ^ (4 * k + 4) := (Lean.Grind.Semiring.pow_add K4.r (4 * k) 4).symm

private theorem Q2_pow_eq (n : Nat) : Q2 ^ n = K4.r ^ n * Q1 ^ n := by
  induction n with
  | zero =>
    change (1 : K4) = 1 * 1
    rw [Lean.Grind.Semiring.one_mul]
  | succ n ih =>
    calc Q2 ^ (n + 1) = Q2 ^ n * Q2 := rfl
      _ = (K4.r ^ n * Q1 ^ n) * (K4.r * Q1) := by rw [ih, Q2_eq_r_mul_Q1]
      _ = (K4.r ^ n * K4.r) * (Q1 ^ n * Q1) := by grind
      _ = K4.r ^ (n + 1) * Q1 ^ (n + 1) := rfl

/-- All three Nahm equations `1 - Q_i = ∏_j Q_j^{(M_m)_{ij}}` hold in `K4` for EVERY odd `m = 2k + 1`. -/
theorem nahm_equations_M_m_odd (k : Nat) :
    let m : Int := 2 * (k : Int) + 1
    1 - Q0 = Q0 ^ ((k + 1 : Nat) : Int) * Q1 ^ (2 * m) * Q2 ^ (-(2 * m)) ∧
    1 - Q1 = Q0 ^ (2 * m) * Q1 ^ (8 * m) * Q2 ^ (1 - 8 * m) ∧
    1 - Q2 = Q0 ^ (-(2 * m)) * Q1 ^ (1 - 8 * m) * Q2 ^ (8 * m) := by
  intro m
  have hr_ne : K4.r ≠ 0 := by
    intro h; rw [K4.zero_def] at h; have := congrArg K4.c1 h; dsimp only [K4.r, K4.zero] at this; grind
  have hQ0 := Q0_ne_zero
  have hQ1 := Q1_ne_zero
  have hQ2 := Q2_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · have hm_pos : 2 * m = ((4 * k + 2 : Nat) : Int) := by dsimp only [m]; omega
    rw [k4_zpow_nat, hm_pos, k4_zpow_nat, Lean.Grind.Field.zpow_neg, k4_zpow_nat]
    rw [one_sub_Q0_eq, r4_pow_eq (k + 1), Q2_pow_eq (4 * k + 2)]
    have hexp : 4 * (k + 1) = 2 + (4 * k + 2) := by omega
    rw [hexp, Lean.Grind.Semiring.pow_add]
    have hp1 : K4.r ^ (4 * k + 2) ≠ 0 := fun h => hr_ne (Lean.Grind.Field.of_pow_eq_zero _ _ h)
    have hp2 : Q1 ^ (4 * k + 2) ≠ 0 := fun h => hQ1 (Lean.Grind.Field.of_pow_eq_zero _ _ h)
    rw [Lean.Grind.Field.inv_mul]
    calc K4.r ^ 2 = K4.r ^ 2 * 1 * 1 := by grind
      _ = K4.r ^ 2 * (K4.r ^ (4 * k + 2) * (K4.r ^ (4 * k + 2))⁻¹) *
            (Q1 ^ (4 * k + 2) * (Q1 ^ (4 * k + 2))⁻¹) := by
          rw [Lean.Grind.Field.mul_inv_cancel hp1, Lean.Grind.Field.mul_inv_cancel hp2]
      _ = K4.r ^ 2 * K4.r ^ (4 * k + 2) * Q1 ^ (4 * k + 2) *
            ((K4.r ^ (4 * k + 2))⁻¹ * (Q1 ^ (4 * k + 2))⁻¹) := by grind
  · let M2 : Nat := 4 * k + 2
    let M8 : Nat := 16 * k + 8
    have hm2 : 2 * m = (M2 : Int) := by dsimp only [m, M2]; omega
    have hm8 : 8 * m = (M8 : Int) := by dsimp only [m, M8]; omega
    have hm18 : 1 - 8 * m = (1 : Int) + -(M8 : Int) := by dsimp only [m, M8]; omega
    rw [one_sub_Q1_eq_Q2, hm2, hm18, hm8, k4_zpow_nat, k4_zpow_nat, k4_zpow_add hQ2,
      Lean.Grind.Field.zpow_one, Lean.Grind.Field.zpow_neg, k4_zpow_nat]
    rw [r4_pow_eq M2, Q2_pow_eq M8]
    have h4m : 4 * M2 = M8 := by dsimp only [M2, M8]; omega
    rw [h4m]
    have hp1 : K4.r ^ M8 ≠ 0 := fun h => hr_ne (Lean.Grind.Field.of_pow_eq_zero _ _ h)
    have hp2 : Q1 ^ M8 ≠ 0 := fun h => hQ1 (Lean.Grind.Field.of_pow_eq_zero _ _ h)
    rw [Lean.Grind.Field.inv_mul]
    calc Q2 = Q2 * 1 * 1 := by grind
      _ = Q2 * (K4.r ^ M8 * (K4.r ^ M8)⁻¹) * (Q1 ^ M8 * (Q1 ^ M8)⁻¹) := by
          rw [Lean.Grind.Field.mul_inv_cancel hp1, Lean.Grind.Field.mul_inv_cancel hp2]
      _ = K4.r ^ M8 * Q1 ^ M8 * (Q2 * ((K4.r ^ M8)⁻¹ * (Q1 ^ M8)⁻¹)) := by grind
  · let M2 : Nat := 4 * k + 2
    let M8 : Nat := 16 * k + 8
    have hm2 : -(2 * m) = -(M2 : Int) := by dsimp only [m, M2]; omega
    have hm8 : 8 * m = (M8 : Int) := by dsimp only [m, M8]; omega
    have hm18 : 1 - 8 * m = (1 : Int) + -(M8 : Int) := by dsimp only [m, M8]; omega
    rw [one_sub_Q2_eq_Q1, hm2, hm18, hm8, Lean.Grind.Field.zpow_neg, k4_zpow_nat,
      k4_zpow_add hQ1, Lean.Grind.Field.zpow_one, Lean.Grind.Field.zpow_neg, k4_zpow_nat, k4_zpow_nat]
    rw [r4_pow_eq M2, Q2_pow_eq M8]
    have h4m : 4 * M2 = M8 := by dsimp only [M2, M8]; omega
    rw [h4m]
    have hp1 : K4.r ^ M8 ≠ 0 := fun h => hr_ne (Lean.Grind.Field.of_pow_eq_zero _ _ h)
    have hp2 : Q1 ^ M8 ≠ 0 := fun h => hQ1 (Lean.Grind.Field.of_pow_eq_zero _ _ h)
    calc Q1 = 1 * 1 * Q1 := by grind
      _ = ((K4.r ^ M8)⁻¹ * K4.r ^ M8) * ((Q1 ^ M8)⁻¹ * Q1 ^ M8) * Q1 := by
          rw [Lean.Grind.Field.inv_mul_cancel hp1, Lean.Grind.Field.inv_mul_cancel hp2]
      _ = (K4.r ^ M8)⁻¹ * (Q1 * (Q1 ^ M8)⁻¹) * (K4.r ^ M8 * Q1 ^ M8) := by grind

/-! ### Exact Hessian $H_m = M_m + \operatorname{diag}(Q_i / (1 - Q_i))$ and Inverse $G_m$ for ALL $m \neq 0$ -/

/-- Exact `L₀ = Q / (1 - Q)` vector in `K4`: `(r², r + r³, r)`. -/
def L0_Mm : K4 × K4 × K4 :=
  (⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 1⟩, ⟨0, 1, 0, 0⟩)

/-- Exact `L₋₁ = Q / (1 - Q)²` vector in `K4`: `(1, 1 + r + r² + r³, r + r²)`. -/
def Lm1_Mm : K4 × K4 × K4 :=
  (⟨1, 0, 0, 0⟩, ⟨1, 1, 1, 1⟩, ⟨0, 1, 1, 0⟩)

/-- Exact `L₋₂ = Q(1 + Q) / (1 - Q)³` vector in `K4`. -/
def Lm2_Mm : K4 × K4 × K4 :=
  (⟨1, 0, 2, 0⟩, ⟨3, 5, 3, 3⟩, ⟨0, 1, 3, 2⟩)

theorem L0_Mm_eq :
    L0_Mm.1 = Q0 / (1 - Q0) ∧
    L0_Mm.2.1 = Q1 / (1 - Q1) ∧
    L0_Mm.2.2 = Q2 / (1 - Q2) := by
  have h1 : (1 - Q0) * L0_Mm.1 = Q0 := by
    rw [Q0_eq, K4.mul_def, K4.sub_def, K4.one_def]
    ext <;> dsimp only [K4.mul, K4.sub, K4.one, L0_Mm] <;> grind
  have h2 : (1 - Q1) * L0_Mm.2.1 = Q1 := by
    rw [Q1_eq, K4.mul_def, K4.sub_def, K4.one_def]
    ext <;> dsimp only [K4.mul, K4.sub, K4.one, L0_Mm] <;> grind
  have h3 : (1 - Q2) * L0_Mm.2.2 = Q2 := by
    rw [Q2_eq, K4.mul_def, K4.sub_def, K4.one_def]
    ext <;> dsimp only [K4.mul, K4.sub, K4.one, L0_Mm] <;> grind
  have hn0 : 1 - Q0 ≠ 0 := one_sub_Q0_ne_zero
  have hn1 : 1 - Q1 ≠ 0 := by rw [one_sub_Q1_eq_Q2]; exact Q2_ne_zero
  have hn2 : 1 - Q2 ≠ 0 := by rw [one_sub_Q2_eq_Q1]; exact Q1_ne_zero
  exact ⟨by grind, by grind, by grind⟩

theorem Lm1_Mm_eq :
    Lm1_Mm.1 = Q0 / (1 - Q0) ^ 2 ∧
    Lm1_Mm.2.1 = Q1 / (1 - Q1) ^ 2 ∧
    Lm1_Mm.2.2 = Q2 / (1 - Q2) ^ 2 := by
  have h1 : (1 - Q0) ^ 2 * Lm1_Mm.1 = Q0 := by
    rw [Q0_eq]
    simp only [K4.pow_succ_def, K4.pow_zero_def, K4.mul_def, K4.sub_def, K4.one_def]
    ext <;> dsimp only [K4.mul, K4.sub, K4.one, Lm1_Mm] <;> grind
  have h2 : (1 - Q1) ^ 2 * Lm1_Mm.2.1 = Q1 := by
    rw [Q1_eq]
    simp only [K4.pow_succ_def, K4.pow_zero_def, K4.mul_def, K4.sub_def, K4.one_def]
    ext <;> dsimp only [K4.mul, K4.sub, K4.one, Lm1_Mm] <;> grind
  have h3 : (1 - Q2) ^ 2 * Lm1_Mm.2.2 = Q2 := by
    rw [Q2_eq]
    simp only [K4.pow_succ_def, K4.pow_zero_def, K4.mul_def, K4.sub_def, K4.one_def]
    ext <;> dsimp only [K4.mul, K4.sub, K4.one, Lm1_Mm] <;> grind
  have hn0 : (1 - Q0) ^ 2 ≠ 0 := fun h => one_sub_Q0_ne_zero (Lean.Grind.Field.of_pow_eq_zero _ _ h)
  have hn1 : (1 - Q1) ^ 2 ≠ 0 := fun h => by rw [one_sub_Q1_eq_Q2] at h; exact Q2_ne_zero (Lean.Grind.Field.of_pow_eq_zero _ _ h)
  have hn2 : (1 - Q2) ^ 2 ≠ 0 := fun h => by rw [one_sub_Q2_eq_Q1] at h; exact Q1_ne_zero (Lean.Grind.Field.of_pow_eq_zero _ _ h)
  exact ⟨by grind, by grind, by grind⟩

theorem Lm2_Mm_eq :
    Lm2_Mm.1 = Q0 * (1 + Q0) / (1 - Q0) ^ 3 ∧
    Lm2_Mm.2.1 = Q1 * (1 + Q1) / (1 - Q1) ^ 3 ∧
    Lm2_Mm.2.2 = Q2 * (1 + Q2) / (1 - Q2) ^ 3 := by
  have h1 : (1 - Q0) ^ 3 * Lm2_Mm.1 = Q0 * (1 + Q0) := by
    rw [Q0_eq]
    simp only [K4.pow_succ_def, K4.pow_zero_def, K4.mul_def, K4.add_def, K4.sub_def, K4.one_def]
    ext <;> dsimp only [K4.mul, K4.add, K4.sub, K4.one, Lm2_Mm] <;> grind
  have h2 : (1 - Q1) ^ 3 * Lm2_Mm.2.1 = Q1 * (1 + Q1) := by
    rw [Q1_eq]
    simp only [K4.pow_succ_def, K4.pow_zero_def, K4.mul_def, K4.add_def, K4.sub_def, K4.one_def]
    ext <;> dsimp only [K4.mul, K4.add, K4.sub, K4.one, Lm2_Mm] <;> grind
  have h3 : (1 - Q2) ^ 3 * Lm2_Mm.2.2 = Q2 * (1 + Q2) := by
    rw [Q2_eq]
    simp only [K4.pow_succ_def, K4.pow_zero_def, K4.mul_def, K4.add_def, K4.sub_def, K4.one_def]
    ext <;> dsimp only [K4.mul, K4.add, K4.sub, K4.one, Lm2_Mm] <;> grind
  have hn0 : (1 - Q0) ^ 3 ≠ 0 := fun h => one_sub_Q0_ne_zero (Lean.Grind.Field.of_pow_eq_zero _ _ h)
  have hn1 : (1 - Q1) ^ 3 ≠ 0 := fun h => by rw [one_sub_Q1_eq_Q2] at h; exact Q2_ne_zero (Lean.Grind.Field.of_pow_eq_zero _ _ h)
  have hn2 : (1 - Q2) ^ 3 ≠ 0 := fun h => by rw [one_sub_Q2_eq_Q1] at h; exact Q1_ne_zero (Lean.Grind.Field.of_pow_eq_zero _ _ h)
  exact ⟨by grind, by grind, by grind⟩

/-- Embed `M_m m` into `Mat3 K4`. -/
def M_m_K4 (m : Rat) : Mat3 K4 :=
  ⟨ K4.ofRat ((m + 1) / 2), K4.ofRat (2 * m),     K4.ofRat (-(2 * m)),
    K4.ofRat (2 * m),       K4.ofRat (8 * m),     K4.ofRat (1 - 8 * m),
    K4.ofRat (-(2 * m)),    K4.ofRat (1 - 8 * m), K4.ofRat (8 * m) ⟩

/-- Exact Hessian `H_m = M_m + diag(Q_i / (1 - Q_i))` in `Mat3 K4`. -/
def H_Mm (m : Rat) : Mat3 K4 :=
  M_m_K4 m + Mat3.diag3 L0_Mm.1 L0_Mm.2.1 L0_Mm.2.2

/-- Exact inverse `G_m = H_m⁻¹` in `Mat3 K4` for all `m ≠ 0`. -/
def G_Mm (m : Rat) : Mat3 K4 :=
  let g00 : K4 := ⟨2 / 5, 0, 4 / 5, 0⟩
  let g01 : K4 := ⟨3 / 10, -(2 / 5), 1 / 10, -(3 / 10)⟩
  let g02 : K4 := ⟨2 / 5, -(2 / 5), 3 / 10, -(3 / 10)⟩
  let g11 : K4 := ⟨(25 - 229 * m) / (40 * m), (153 * m - 15) / (20 * m), (15 - 153 * m) / (40 * m), (48 * m - 5) / (10 * m)⟩
  let g12 : K4 := ⟨(15 - 113 * m) / (20 * m), (151 * m - 20) / (20 * m), (5 - 38 * m) / (10 * m), (189 * m - 25) / (40 * m)⟩
  let g22 : K4 := ⟨(20 - 111 * m) / (20 * m), (149 * m - 25) / (20 * m), (25 - 149 * m) / (40 * m), (93 * m - 15) / (20 * m)⟩
  ⟨ g00, g01, g02,
    g01, g11, g12,
    g02, g12, g22 ⟩

private theorem k4_zero_ofNat : (@OfNat.ofNat K4 0 Zero.toOfNat0) = ⟨0, 0, 0, 0⟩ := rfl
private theorem k4_one_ofNat : (@OfNat.ofNat K4 1 One.toOfNat1) = ⟨1, 0, 0, 0⟩ := rfl

theorem H_Mm_mul_G_Mm (m : Rat) (hm : m ≠ 0) :
    H_Mm m * G_Mm m = Mat3.id3 := by
  change Mat3.mul (Mat3.add (M_m_K4 m) (Mat3.diag3 L0_Mm.1 L0_Mm.2.1 L0_Mm.2.2)) (G_Mm m) = Mat3.id3
  ext <;>
    simp only [Mat3.mul, Mat3.id3, Mat3.add, M_m_K4, Mat3.diag3, L0_Mm, G_Mm,
      K4.ofRat, K4.add_def, K4.mul_def, K4.add, K4.mul, k4_zero_ofNat, k4_one_ofNat] <;>
    grind

theorem G_Mm_mul_H_Mm (m : Rat) (hm : m ≠ 0) :
    G_Mm m * H_Mm m = Mat3.id3 := by
  change Mat3.mul (G_Mm m) (Mat3.add (M_m_K4 m) (Mat3.diag3 L0_Mm.1 L0_Mm.2.1 L0_Mm.2.2)) = Mat3.id3
  ext <;>
    simp only [Mat3.mul, Mat3.id3, Mat3.add, M_m_K4, Mat3.diag3, L0_Mm, G_Mm,
      K4.ofRat, K4.add_def, K4.mul_def, K4.add, K4.mul, k4_zero_ofNat, k4_one_ofNat] <;>
    grind

end ZagierMatrixDuality
