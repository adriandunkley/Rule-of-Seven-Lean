/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sums over roots of unity

Everything in this project reduces to a handful of finite sums over the `N`-th roots of unity.
For a primitive `N`-th root `ζ` and `m` running over `1, …, N - 1`:

* `sum_Ico_pow`: `∑ (ζ^i)^m = -1` when `N ∤ i`;
* `sum_inv`: `∑ 1 / (1 - ζ^m) = (N - 1) / 2`;
* `sumT`: `∑ (ζ^m)^i / (1 - ζ^m) = i - (N + 1) / 2` for `1 ≤ i ≤ N`;
* `sumC`: `∑ (1 - (ζ^m)^j) / (1 - ζ^m)² = ((N - 1) - (j - 1)(N - j + 1)) / 2` for
  `1 ≤ j ≤ N + 1`.

The last one is the sum behind Havelock's eigenvalues of the vortex polygon. The real form
`sum_cos` is what the ring problem needs.
-/

@[expose] public section

open Finset

namespace Seven

variable {ζ : ℂ} {N : ℕ}

/-- A sum over one period of a periodic sequence does not change under a shift. -/
theorem sum_range_shift {f : ℕ → ℂ} (hf : ∀ a, f (a + N) = f a) (c : ℕ) :
    ∑ a ∈ range N, f (a + c) = ∑ a ∈ range N, f a := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : ∑ a ∈ range N, f (a + (c + 1)) = ∑ a ∈ range N, f (a + 1 + c) :=
      sum_congr rfl fun a _ => by rw [add_right_comm, add_assoc]
    rw [h1, ← ih]
    have h2 := sum_range_succ (fun a => f (a + c)) N
    have h3 := sum_range_succ' (fun a => f (a + c)) N
    have h4 : f (N + c) = f (0 + c) := by rw [add_comm N c, hf, zero_add]
    rw [h2, h4] at h3
    exact (add_right_cancel h3).symm

theorem pow_ne_one (hζ : IsPrimitiveRoot ζ N) {m : ℕ} (hm : m ∈ Ico 1 N) : ζ ^ m ≠ 1 := by
  rw [mem_Ico] at hm
  exact hζ.pow_ne_one_of_pos_of_lt (by omega) hm.2

theorem one_sub_pow_ne_zero (hζ : IsPrimitiveRoot ζ N) {m : ℕ} (hm : m ∈ Ico 1 N) :
    1 - ζ ^ m ≠ 0 :=
  sub_ne_zero.mpr (pow_ne_one hζ hm).symm

/-- The geometric sum over a full period of a nontrivial root of unity vanishes. -/
theorem sum_range_pow (hζ : IsPrimitiveRoot ζ N) {i : ℕ} (hi : ¬ N ∣ i) :
    ∑ m ∈ range N, (ζ ^ i) ^ m = 0 := by
  have h1 : ζ ^ i ≠ 1 := fun h => hi ((hζ.pow_eq_one_iff_dvd i).mp h)
  have h2 := geom_sum_mul (ζ ^ i) N
  have h3 : (ζ ^ i) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [h3, sub_self] at h2
  exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr h1)

theorem sum_Ico_pow (hζ : IsPrimitiveRoot ζ N) (hN : 1 ≤ N) {i : ℕ} (hi : ¬ N ∣ i) :
    ∑ m ∈ Ico 1 N, (ζ ^ i) ^ m = -1 := by
  have h := sum_range_pow hζ hi
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at h
  simp only [pow_zero, zero_add] at h
  linear_combination h

/-- `∑ 1 / (1 - ζ^m) = (N - 1) / 2`: pair `m` with `N - m`. -/
theorem sum_inv (hζ : IsPrimitiveRoot ζ N) (hN : 1 ≤ N) :
    ∑ m ∈ Ico 1 N, 1 / (1 - ζ ^ m) = ((N : ℂ) - 1) / 2 := by
  have hrefl : ∑ m ∈ Ico 1 N, 1 / (1 - ζ ^ (N - m)) = ∑ m ∈ Ico 1 N, 1 / (1 - ζ ^ m) := by
    have h := sum_Ico_reflect (fun m => 1 / (1 - ζ ^ m)) 1 (Nat.le_succ N)
    rwa [show N + 1 - N = 1 by omega, show N + 1 - 1 = N by omega] at h
  have hpair : ∀ m ∈ Ico 1 N, 1 / (1 - ζ ^ m) + 1 / (1 - ζ ^ (N - m)) = 1 := by
    intro m hm
    have hm' := mem_Ico.mp hm
    have hxy : ζ ^ (N - m) * ζ ^ m = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hm'.2.le, hζ.pow_eq_one]
    have h1 := one_sub_pow_ne_zero hζ hm
    have h2 : 1 - ζ ^ (N - m) ≠ 0 :=
      one_sub_pow_ne_zero hζ (mem_Ico.mpr ⟨by omega, by omega⟩)
    field_simp
    linear_combination -hxy
  have hsum : ∑ m ∈ Ico 1 N, (1 / (1 - ζ ^ m) + 1 / (1 - ζ ^ (N - m))) = (N : ℂ) - 1 := by
    rw [sum_congr rfl hpair]
    simp [Nat.cast_sub hN]
  rw [sum_add_distrib, hrefl] at hsum
  linear_combination hsum / 2

/-- `∑ (ζ^m)^i / (1 - ζ^m) = i - (N + 1) / 2` for `1 ≤ i ≤ N`. -/
theorem sumT (hζ : IsPrimitiveRoot ζ N) (hN : 1 ≤ N) {i : ℕ} (hi1 : 1 ≤ i) :
    i ≤ N → ∑ m ∈ Ico 1 N, (ζ ^ m) ^ i / (1 - ζ ^ m) = (i : ℂ) - ((N : ℂ) + 1) / 2 := by
  induction i, hi1 using Nat.le_induction with
  | base =>
    intro _
    have h : ∀ m ∈ Ico 1 N, (ζ ^ m) ^ 1 / (1 - ζ ^ m) = 1 / (1 - ζ ^ m) - 1 := by
      intro m hm
      have h1 := one_sub_pow_ne_zero hζ hm
      field_simp
      ring
    rw [sum_congr rfl h, sum_sub_distrib, sum_inv hζ hN]
    simp [Nat.cast_sub hN]
    ring
  | succ i hi ih =>
    intro hiN
    have ih' := ih (by omega)
    have hnd : ¬ N ∣ i := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hs : ∑ m ∈ Ico 1 N, (ζ ^ m) ^ i = -1 := by
      rw [← sum_Ico_pow hζ hN hnd]
      exact sum_congr rfl fun m _ => pow_right_comm ζ m i
    have h : ∀ m ∈ Ico 1 N,
        (ζ ^ m) ^ (i + 1) / (1 - ζ ^ m) = (ζ ^ m) ^ i / (1 - ζ ^ m) - (ζ ^ m) ^ i := by
      intro m hm
      have h1 := one_sub_pow_ne_zero hζ hm
      rw [pow_succ]
      field_simp
      ring
    rw [sum_congr rfl h, sum_sub_distrib, ih', hs]
    push_cast
    ring

/-- The sum behind Havelock's eigenvalues:
`∑ (1 - (ζ^m)^j) / (1 - ζ^m)² = ((N - 1) - (j - 1)(N - j + 1)) / 2` for `1 ≤ j ≤ N + 1`. -/
theorem sumC (hζ : IsPrimitiveRoot ζ N) (hN : 1 ≤ N) {j : ℕ} (hj1 : 1 ≤ j) :
    j ≤ N + 1 → ∑ m ∈ Ico 1 N, (1 - (ζ ^ m) ^ j) / (1 - ζ ^ m) ^ 2
      = (((N : ℂ) - 1) - ((j : ℂ) - 1) * ((N : ℂ) - j + 1)) / 2 := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    intro _
    have h : ∀ m ∈ Ico 1 N, (1 - (ζ ^ m) ^ 1) / (1 - ζ ^ m) ^ 2 = 1 / (1 - ζ ^ m) := by
      intro m hm
      have h1 := one_sub_pow_ne_zero hζ hm
      field_simp
    rw [sum_congr rfl h, sum_inv hζ hN]
    push_cast
    ring
  | succ j hj ih =>
    intro hjN
    have ih' := ih (by omega)
    have h : ∀ m ∈ Ico 1 N, (1 - (ζ ^ m) ^ (j + 1)) / (1 - ζ ^ m) ^ 2
        = (1 - (ζ ^ m) ^ j) / (1 - ζ ^ m) ^ 2 + (ζ ^ m) ^ j / (1 - ζ ^ m) := by
      intro m hm
      have h1 := one_sub_pow_ne_zero hζ hm
      rw [pow_succ]
      field_simp
      ring
    rw [sum_congr rfl h, sum_add_distrib, ih', sumT hζ hN hj (by omega)]
    push_cast
    ring

/-! ### The standard root `e^{2πi/N}` -/

/-- The primitive `N`-th root of unity `e^{2πi/N}`. -/
noncomputable def root (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem root_prim (hN : N ≠ 0) : IsPrimitiveRoot (root N) N :=
  Complex.isPrimitiveRoot_exp N hN

theorem root_inv_prim (hN : N ≠ 0) : IsPrimitiveRoot (root N)⁻¹ N := (root_prim hN).inv

theorem root_ne_zero (N : ℕ) : root N ≠ 0 := Complex.exp_ne_zero _

theorem root_pow_eq (N m : ℕ) :
    root N ^ m = Complex.exp (((2 * Real.pi * m / N : ℝ) : ℂ) * Complex.I) := by
  rw [root, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem root_pow_re (N m : ℕ) : (root N ^ m).re = Real.cos (2 * Real.pi * m / N) := by
  rw [root_pow_eq, Complex.exp_ofReal_mul_I_re]

theorem root_pow_im (N m : ℕ) : (root N ^ m).im = Real.sin (2 * Real.pi * m / N) := by
  rw [root_pow_eq, Complex.exp_ofReal_mul_I_im]

theorem norm_root_pow (N m : ℕ) : ‖root N ^ m‖ = 1 := by
  rw [root_pow_eq, Complex.norm_exp_ofReal_mul_I]

theorem conj_root_pow (N m : ℕ) : (starRingEnd ℂ) (root N ^ m) = (root N ^ m)⁻¹ :=
  (Complex.inv_eq_conj (norm_root_pow N m)).symm

/-- `∑ cos (2π j k / n) = -1` over `k = 1, …, n - 1`, when `n ∤ j`. -/
theorem sum_cos {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : ¬ n ∣ j) :
    ∑ k ∈ Ico 1 n, Real.cos (2 * Real.pi * (j * k) / n) = -1 := by
  have h := congrArg Complex.re (sum_Ico_pow (root_prim (by omega : n ≠ 0)) hn hj)
  rw [Complex.re_sum] at h
  simp only [← pow_mul, root_pow_re, Nat.cast_mul] at h
  simpa using h

/-- `∑ sin (2π j k / n) = 0` over `k = 1, …, n - 1`. -/
theorem sum_sin_zero {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∑ k ∈ Ico 1 n, Real.sin (2 * Real.pi * (j * k) / n) = 0 := by
  by_cases hj : n ∣ j
  · obtain ⟨q, rfl⟩ := hj
    refine sum_eq_zero fun k _ => ?_
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : 2 * Real.pi * (((n * q : ℕ) : ℝ) * k) / n = ((2 * q * k : ℕ) : ℝ) * Real.pi := by
      push_cast
      field_simp
    rw [this, Real.sin_nat_mul_pi]
  · have h := congrArg Complex.im (sum_Ico_pow (root_prim (by omega : n ≠ 0)) hn hj)
    rw [Complex.im_sum] at h
    simp only [← pow_mul, root_pow_im, Nat.cast_mul] at h
    simpa using h

end Seven
