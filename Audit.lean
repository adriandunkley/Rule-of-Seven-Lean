/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Seven

/-!
# Axiom audit

Every theorem of the project is listed here with the axioms it depends on. Each check is a
`#guard_msgs` block, so the build fails if any proof starts to depend on anything beyond Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example on `sorryAx`.
Two arithmetic lemmas proved by `decide` use `propext` alone.
-/

namespace Seven

/-- info: 'Seven.sum_range_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_range_shift

/-- info: 'Seven.pow_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pow_ne_one

/-- info: 'Seven.one_sub_pow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_sub_pow_ne_zero

/-- info: 'Seven.sum_range_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_range_pow

/-- info: 'Seven.sum_Ico_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_Ico_pow

/-- info: 'Seven.sum_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv

/-- info: 'Seven.sumT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumT

/-- info: 'Seven.sumC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumC

/-- info: 'Seven.root_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms root_prim

/-- info: 'Seven.root_inv_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms root_inv_prim

/-- info: 'Seven.root_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms root_ne_zero

/-- info: 'Seven.root_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms root_pow_eq

/-- info: 'Seven.root_pow_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms root_pow_re

/-- info: 'Seven.root_pow_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms root_pow_im

/-- info: 'Seven.norm_root_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_root_pow

/-- info: 'Seven.conj_root_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conj_root_pow

/-- info: 'Seven.sum_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_cos

/-- info: 'Seven.sum_sin_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_sin_zero

/-- info: 'Seven.sum_erase_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_erase_inv

/-- info: 'Seven.polygon_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms polygon_solves

/-- info: 'Seven.field_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms field_split

/-- info: 'Seven.Periodic.mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Periodic.mod

/-- info: 'Seven.mode_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mode_periodic

/-- info: 'Seven.cyc_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cyc_mode

/-- info: 'Seven.coef_cyc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coef_cyc

/-- info: 'Seven.eq_zero_of_coef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_zero_of_coef

/-- info: 'Seven.Splus_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splus_apply

/-- info: 'Seven.symbol_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms symbol_plus

/-- info: 'Seven.symbol_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms symbol_minus

/-- info: 'Seven.Lop_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lop_mode

/-- info: 'Seven.gmode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gmode_eq

/-- info: 'Seven.isEigenvalue_of_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isEigenvalue_of_scalar

/-- info: 'Seven.isEigenvalue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isEigenvalue_iff

/-- info: 'Seven.re_eq_zero_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms re_eq_zero_of_sq

/-- info: 'Seven.gmode_nonpos' depends on axioms: [propext] -/
#guard_msgs in
#print axioms gmode_nonpos

/-- info: 'Seven.gmode_neg' depends on axioms: [propext] -/
#guard_msgs in
#print axioms gmode_neg

/-- info: 'Seven.gmode_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gmode_pos

/-- info: 'Seven.exists_growing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_growing

/-- info: 'Seven.spectrallyStable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spectrallyStable_iff

/-- info: 'Seven.gmode_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gmode_eq_zero_iff

/-- info: 'Seven.heptagon_jordan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heptagon_jordan

/-- info: 'Seven.sin_pos_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sin_pos_of_mem

/-- info: 'Seven.hring_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hring_eq

/-- info: 'Seven.sum_cos_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_cos_one

/-- info: 'Seven.sum_one_sub_cos_mul_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_one_sub_cos_mul_cos

/-- info: 'Seven.sumB_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumB_zero

/-- info: 'Seven.hring_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hring_pos

/-- info: 'Seven.hring_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hring_symm

/-- info: 'Seven.hring_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hring_one

/-- info: 'Seven.two_sin_mul_sum_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_sin_mul_sum_sin

/-- info: 'Seven.sum_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_sin

/-- info: 'Seven.cot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cot_le

/-- info: 'Seven.inv_sin_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inv_sin_ge

/-- info: 'Seven.one_le_inv_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_le_inv_sin

/-- info: 'Seven.sin_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sin_mirror

/-- info: 'Seven.sum_inv_sin_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv_sin_ge

/-- info: 'Seven.sring_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sring_gt

/-- info: 'Seven.cos_pi_div_seven_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cos_pi_div_seven_bounds

/-- info: 'Seven.sum_Ico_one_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_Ico_one_seven

/-- info: 'Seven.sum_Ico_one_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_Ico_one_six

/-- info: 'Seven.sum_Ico_one_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_Ico_one_five

/-- info: 'Seven.sum_Ico_one_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_Ico_one_four

/-- info: 'Seven.sum_Ico_one_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_Ico_one_three

/-- info: 'Seven.sring_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sring_seven

/-- info: 'Seven.g_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g_anti

/-- info: 'Seven.sqrt_three_div_two_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_three_div_two_ge

/-- info: 'Seven.sring_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sring_three

/-- info: 'Seven.sring_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sring_four

/-- info: 'Seven.sring_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sring_five

/-- info: 'Seven.sring_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sring_six

/-- info: 'Seven.sring_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sring_le

/-- info: 'Seven.hring_two_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hring_two_one

/-- info: 'Seven.ring_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ring_iff

/-- info: 'Seven.hring_one_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hring_one_nonpos

/-- info: 'Seven.Upp_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Upp_mirror

/-- info: 'Seven.sum_Upp_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_Upp_sin

/-- info: 'Seven.symbol_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms symbol_ring

/-- info: 'Seven.ring_eigen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ring_eigen_iff

end Seven
