import Envelope7

/-!
# Full Axiom Audit for `Envelope7` (M4 Paper #7)

Every main theorem across all six modules MUST depend ONLY on standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`, ZERO `Lean.ofReduceBool` / `native_decide`).
-/

-- Theorem 1: Even-sector degree-4 NC-SOS certificates, odd-rank improvement, new 4D SU(3) floor
#print axioms Envelope7.even_deg4_cert_sound_Z
#print axioms Envelope7.even_deg4_cert_sound_pairsZ
#print axioms Envelope7.four_cell_deg4_turan_3_2
#print axioms Envelope7.four_cell_deg4_turan_5_3
#print axioms Envelope7.four_cell_deg4_envelope_5_3
#print axioms Envelope7.four_cell_deg4_turan_27_16
#print axioms Envelope7.four_cell_deg4_envelope_27_16
#print axioms Envelope7.four_cell_deg4_su3_sharp
#print axioms Envelope7.four_cell_deg4_envelope_su3_sharp
#print axioms Envelope7.four_cell_su3_new_record_floor
#print axioms Envelope7.su3_trace_lower_bound
#print axioms Envelope7.deg4_27_16_strictly_beats_paper6_all_odd_rank
#print axioms Envelope7.odd_rank_4d_deg4_floor
#print axioms Envelope7.su3_4d_new_record_floor
#print axioms Envelope7.su3_4d_rational_floor_and_separation

-- Theorem 2: Tetrahedral separation on [0,1]^4 & Universal U(27) obstruction barrier
#print axioms Envelope7.tetField_in_SU2
#print axioms Envelope7.tetField_means
#print axioms Envelope7.refute_abelian_nine_fifths
#print axioms Envelope7.tetSU3Field_unitary_and_means
#print axioms Envelope7.turanU1Field_means
#print axioms Envelope7.z6U1Field_means
#print axioms Envelope7.universal_u5_and_u27_obstruction_barrier
#print axioms Envelope7.universal_u128_tetrahedral_barrier
#print axioms Envelope7.refute_turan_tight_above_16_9_all_N_ge_3

-- Theorem 3: Universal constant-link SU(2) star + skew-hexagon identities (all D >= 3) & D = 3 + all D >= 4 positivity
#print axioms Envelope7.Quat.pfwd_w_eq
#print axioms Envelope7.Quat.mPlaq_eq
#print axioms Envelope7.Quat.pbwd_plus_pfwd_exact
#print axioms Envelope7.Quat.XiShift_eq_staple_sum
#print axioms Envelope7.Quat.stapleShift_eq_XiShift
#print axioms Envelope7.Quat.universal_su2_star_identity
#print axioms Envelope7.Quat.universal_su2_star_identity_raw
#print axioms Envelope7.Quat.quat_skew_hexagon_exact
#print axioms Envelope7.Quat.cauchy_binet_detM
#print axioms Envelope7.Quat.sum_skew_hexagon_all_D
#print axioms Envelope7.Quat.delta_D_su2_exact
#print axioms Envelope7.schur_degree3_nonneg
#print axioms Envelope7.d3_hard_corner_bernstein_lb
#print axioms Envelope7.const_link_su2_d3_positivity
#print axioms Envelope7.const_link_su2_d3_eq_zero_dichotomy
#print axioms Envelope7.d_ge_4_subcase_C_bernstein
#print axioms Envelope7.d_ge_4_subcase_D_bernstein
#print axioms Envelope7.const_link_su2_all_D_ge_4_strict_pos
#print axioms Envelope7.const_link_su2_all_D_ge_4_positivity
#print axioms Envelope7.const_link_su2_all_D_ge_4_eq_zero_iff

-- Theorem 4: Sharp rank-3 breakdown of 4D constant-link positivity for SU(3) and all SU(N), N >= 4
#print axioms Envelope7.tetSO3_symm
#print axioms Envelope7.tetSO3_invol
#print axioms Envelope7.tetSO3_det
#print axioms Envelope7.tetSO3_plaq
#print axioms Envelope7.tetSO3_hex
#print axioms Envelope7.tetSO3_pstar
#print axioms Envelope7.tetrahedral_so3_4d_negative_defect
#print axioms Envelope7.su3_wh_noncommuting_zero
#print axioms Envelope7.su3_wh_plaquettes_and_pstar
#print axioms Envelope7.suN_wh_formula_negative_all_c
#print axioms Envelope7.suN_wh_all_N_ge_4_negative
#print axioms Envelope7.wh4_comm_and_unitary
#print axioms Envelope7.wh_pair_commutators
#print axioms Envelope7.wh_pair_hexagons
