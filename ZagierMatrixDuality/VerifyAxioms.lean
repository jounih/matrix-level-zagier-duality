import MatrixDuality
import GaloisField
import GaloisElimination

/-!
# VerifyAxioms: Kernel Axiom Audit for ZagierMatrixDuality Formalization

Runs `#print axioms` on every main theorem across `MatrixDuality`, `GaloisField`,
and `GaloisElimination` to verify zero `sorryAx`, zero `Lean.ofReduceBool`
(`native_decide`), and zero custom axioms.
-/

-- Section 1: MatrixDuality.lean
#print axioms ZagierMatrixDuality.Mat3.posDef_of_sylvester
#print axioms ZagierMatrixDuality.durfeeLift3_det
#print axioms ZagierMatrixDuality.durfeeLift3_mul_inv
#print axioms ZagierMatrixDuality.durfeeLift3_inv_mul
#print axioms ZagierMatrixDuality.M_m_odd_eq_toRat
#print axioms ZagierMatrixDuality.M_m_mul_inv
#print axioms ZagierMatrixDuality.M_m_inv_mul
#print axioms ZagierMatrixDuality.M_m_mul_inv_int
#print axioms ZagierMatrixDuality.M_m_inv_mul_int
#print axioms ZagierMatrixDuality.M_m_det
#print axioms ZagierMatrixDuality.M_m_leading_minors
#print axioms ZagierMatrixDuality.M_m_minors_pos
#print axioms ZagierMatrixDuality.M_m_posDef
#print axioms ZagierMatrixDuality.M_m_inv_diag_bounds
#print axioms ZagierMatrixDuality.M_m_nonEuler
#print axioms ZagierMatrixDuality.N_p_eq_toRat
#print axioms ZagierMatrixDuality.N_p_mul_inv
#print axioms ZagierMatrixDuality.N_p_inv_mul
#print axioms ZagierMatrixDuality.N_p_mul_inv_int
#print axioms ZagierMatrixDuality.N_p_inv_mul_int
#print axioms ZagierMatrixDuality.N_p_det
#print axioms ZagierMatrixDuality.N_p_leading_minors
#print axioms ZagierMatrixDuality.N_p_minors_pos
#print axioms ZagierMatrixDuality.N_p_posDef
#print axioms ZagierMatrixDuality.N_p_inv_diag_bounds
#print axioms ZagierMatrixDuality.N_p_nonEuler
#print axioms ZagierMatrixDuality.N_2_det
#print axioms ZagierMatrixDuality.N_2_posDef

-- Section 2: GaloisField.lean
#print axioms ZagierMatrixDuality.int_sq_eq_five_mul_sq
#print axioms ZagierMatrixDuality.rat_sq_eq_five_mul_sq
#print axioms ZagierMatrixDuality.K2.mul_inv_cancel
#print axioms ZagierMatrixDuality.K2.z1_sq_eq
#print axioms ZagierMatrixDuality.K4.mul_inv_cancel
#print axioms ZagierMatrixDuality.K4.r_poly_eq
#print axioms ZagierMatrixDuality.K4.basis_linear_indep
#print axioms ZagierMatrixDuality.K4.quartic_no_rational_root
#print axioms ZagierMatrixDuality.K4.quartic_no_quadratic_factor
#print axioms ZagierMatrixDuality.nahm_equations_M_m_odd
#print axioms ZagierMatrixDuality.H_Mm_mul_G_Mm
#print axioms ZagierMatrixDuality.G_Mm_mul_H_Mm

-- Section 3: GaloisElimination.lean
#print axioms ZagierMatrixDuality.c1_Mm_wick_eq
#print axioms ZagierMatrixDuality.c1_Mm_rat_iff
#print axioms ZagierMatrixDuality.det7_coefficients
#print axioms ZagierMatrixDuality.rat_1088_sq_ne_3
#print axioms ZagierMatrixDuality.det7_all_rational_shifts
#print axioms ZagierMatrixDuality.det7_surviving_c1
#print axioms ZagierMatrixDuality.pell481_small_bound
#print axioms ZagierMatrixDuality.pell481_no_m_pos
#print axioms ZagierMatrixDuality.all_m_galois_elimination
#print axioms ZagierMatrixDuality.all_odd_m_galois_elimination
#print axioms ZagierMatrixDuality.no_k2_odd_pow_z1
#print axioms ZagierMatrixDuality.k2_linear_indep_1_rho_rho2
#print axioms ZagierMatrixDuality.nahm_equations_Np
#print axioms ZagierMatrixDuality.Dav_saddle_L_eq
#print axioms ZagierMatrixDuality.H_Dav_mul_G_Dav
#print axioms ZagierMatrixDuality.G_Dav_mul_H_Dav
#print axioms ZagierMatrixDuality.c1_Dav_poly_eq
#print axioms ZagierMatrixDuality.all_av_weak_nahm_galois
#print axioms ZagierMatrixDuality.all_p_weak_nahm_galois
