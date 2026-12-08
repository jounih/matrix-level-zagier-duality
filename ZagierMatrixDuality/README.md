# ZagierMatrixDuality (Lean 4.36.0 Formalization)

Standalone, zero-dependency Lean 4.36.0 formalization (pure Lean 4 stdlib, zero Mathlib,
zero `sorry`, zero `native_decide`, zero custom axioms) accompanying:

> **Matrix-Level Failure of Zagier's Nahm-Duality Conjecture: Infinite Integer Counterexample
> Families, Galois Obstructions, and Gieseking-Volume Instanton Oscillations**

## Modules (`261` proved theorems and lemmas)

- `MatrixDuality.lean` (`43` theorems): Rank-3 symmetric matrix algebra, Cholesky/Sylvester
  positive-definiteness over `Rat`, general Durfee-rectangle lift `D_{a,v}((B))` determinant
  and inversion, and exact inverses, determinants, positive-definiteness, and strict non-Euler
  bounds for both `M_m = D_{8m, 2m}((1/2))` (`m >= 1`, non-Euler for `m >= 3`) and
  `N_p = D_{p^2, p}((2))` (`p >= 1`, including `N_2` of determinant `13`, non-Euler for `p >= 3`).
- `GaloisField.lean` (`74` theorems): Irrationality of `sqrt(5)`, exact field structures
  (`Lean.Grind.Field`, characteristic 0) on `K2 = Q[z_1]/(z_1^2 + z_1 - 1)` and
  `K4 = Q[rho]/(rho^4 + rho^2 - 1)`, irreducibility of `X^4 + X^2 - 1` over `Q`, verification
  of all three Nahm equations for `M_m` for every odd `m = 2k + 1`, and closed-form Hessian
  inversion `H_m * G_m = G_m * H_m = I_3` for all `m != 0`.
- `GaloisElimination.lean` (`144` theorems): Direct derivation of the two-loop Wick coefficients
  `c_1(M_m, b)` in `K4`; complete Nagell descent and coprime factorization of `X^2 - 481 Z^2 = 25`
  eliminating `S != 1` for all `m >= 1`; exact Hessian inversion `H_D * G_D = I_3` and Wick
  reduction for `D_{a,v}((2))` over any characteristic-0 field; and a self-contained proof of
  `K2`-linear independence of `{1, rho, rho^2}` yielding the all-`(a, v)` and all-`p >= 3`
  Galois rationality classification for `N_p`.
- `VerifyAxioms.lean`: Runs `#print axioms` on all `59` headline theorems to confirm pure
  standard-foundation dependence with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.

## Build & Verification

Requires Lean `4.36.0` (specified in `lean-toolchain`; installed automatically by `elan`):

```bash
lake build
```

## Verification Boundary

This formalization kernel-checks all algebraic, matrix-theoretic, number-field, two-loop Wick,
and generalized Pell elimination theorems in the paper. Analytic components (asymptotic
identification of the Garoufalidis-Zagier Wick expansion with `c_1`, finite-index modular form
constraints, Durfee collapse and Poisson summation, Slater asymptotics, Meinardus-Cauchy contour
integration, strict concavity and Envelope Theorem bounds, and the odd-Bernoulli all-rank
reduction) are proved analytically in the accompanying manuscript.
