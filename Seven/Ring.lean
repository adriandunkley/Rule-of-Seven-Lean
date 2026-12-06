/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Seven.Polygon
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.BigOperators.Field

/-!
# A ring of `n` small satellites

`n` equal small masses sit at the corners of a regular polygon around a dominant central mass
(Maxwell's model of Saturn's rings). In the limit of small ring mass, Moeckel (1994) showed that
the relative equilibrium is linearly stable exactly when the configuration is a nondegenerate
minimum, modulo rotation, of

`V(θ) = ∑_{i<j} U(θ_i - θ_j)`,  `U(θ) = 1/r + r²/2`,  `r = 2 sin(θ/2)`.

The Hessian of `V` at the regular polygon is the cyclic operator `hessRing`, with eigenvalues

`hring n ℓ = ∑_{k=1}^{n-1} (1 - cos(2πkℓ/n)) U''(2πk/n)`,  `ℓ = 0, …, n - 1`

(`ring_eigen_iff`). This file proves:

* `hring_pos`: `hring n ℓ > 0` for `2 ≤ ℓ ≤ n - 2`;
* `hring_one`: `hring n 1 = (∑ (2 / sin(πk/n) - sin(πk/n))) / 4 - n / 2`;
* `ring_iff`: all `hring n ℓ`, `1 ≤ ℓ ≤ n - 1`, are positive if and only if `n ≥ 7`.

Moeckel's theorem itself, which links the Hessian to the linearized dynamics, is not formalized.
-/

@[expose] public section

open Finset Real

namespace Seven

variable {n : ℕ}

/-- `U''(θ)` for the pair potential `U(θ) = 1/r + r²/2`, `r = 2 sin(θ/2)`, `0 < θ < 2π`. -/
noncomputable def Upp (θ : ℝ) : ℝ := (1 + cos (θ / 2) ^ 2) / (8 * sin (θ / 2) ^ 3) + cos θ

/-- The eigenvalue of the Hessian of the ring potential on the `ℓ`-th Fourier mode. -/
noncomputable def hring (n ℓ : ℕ) : ℝ :=
  ∑ k ∈ Ico 1 n, (1 - cos (2 * π * (ℓ * k) / n)) * Upp (2 * π * k / n)

/-- The sum that decides the mode `ℓ = 1`. -/
noncomputable def sring (n : ℕ) : ℝ := ∑ k ∈ Ico 1 n, (2 / sin (π * k / n) - sin (π * k / n))

theorem sin_pos_of_mem {k : ℕ} (hk : k ∈ Ico 1 n) : 0 < sin (π * k / n) := by
  obtain ⟨h1, h2⟩ := mem_Ico.mp hk
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkn : (k : ℝ) < n := by exact_mod_cast h2
  apply sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hn]
    nlinarith [pi_pos]

theorem hring_eq (ℓ : ℕ) :
    hring n ℓ = ∑ k ∈ Ico 1 n, (1 - cos (2 * π * (ℓ * k) / n))
        * ((1 + cos (π * k / n) ^ 2) / (8 * sin (π * k / n) ^ 3))
      + ∑ k ∈ Ico 1 n, (1 - cos (2 * π * (ℓ * k) / n)) * cos (2 * π * k / n) := by
  rw [hring, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Upp, show 2 * π * (k : ℝ) / n / 2 = π * k / n by ring]
  ring

/-! ### The cosine part -/

theorem sum_cos_one (hn : 2 ≤ n) : ∑ k ∈ Ico 1 n, cos (2 * π * k / n) = -1 := by
  have h := sum_cos (by omega : 1 ≤ n) (j := 1) (Nat.not_dvd_of_pos_of_lt one_pos (by omega))
  simpa using h

theorem sum_one_sub_cos_mul_cos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ k ∈ Ico 1 n, (1 - cos (2 * π * (ℓ * k) / n)) * cos (2 * π * k / n)
      = ∑ k ∈ Ico 1 n, cos (2 * π * k / n)
        - (∑ k ∈ Ico 1 n, cos (2 * π * (((ℓ + 1 : ℕ) : ℝ) * k) / n)
          + ∑ k ∈ Ico 1 n, cos (2 * π * (((ℓ - 1 : ℕ) : ℝ) * k) / n)) / 2 := by
  rw [← sum_add_distrib, Finset.sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h1 : 2 * π * (((ℓ + 1 : ℕ) : ℝ) * k) / n = 2 * π * (ℓ * k) / n + 2 * π * k / n := by
    push_cast
    ring
  have h2 : 2 * π * (((ℓ - 1 : ℕ) : ℝ) * k) / n = 2 * π * (ℓ * k) / n - 2 * π * k / n := by
    push_cast [Nat.cast_sub hℓ]
    ring
  rw [h1, h2, cos_add, cos_sub]
  ring

theorem sumB_zero (hn : 4 ≤ n) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ + 2 ≤ n) :
    ∑ k ∈ Ico 1 n, (1 - cos (2 * π * (ℓ * k) / n)) * cos (2 * π * k / n) = 0 := by
  rw [sum_one_sub_cos_mul_cos (by omega), sum_cos_one (by omega),
    sum_cos (j := ℓ + 1) (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
    sum_cos (j := ℓ - 1) (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
  norm_num

/-! ### The modes `2 ≤ ℓ ≤ n - 2` -/

theorem hring_pos (hn : 4 ≤ n) {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ + 2 ≤ n) : 0 < hring n ℓ := by
  rw [hring_eq, sumB_zero hn h2 hℓ, add_zero]
  apply sum_pos'
  · intro k hk
    have hs := sin_pos_of_mem hk
    exact mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)
  · have h1 : 1 ∈ Ico 1 n := mem_Ico.mpr ⟨le_rfl, by omega⟩
    refine ⟨1, h1, ?_⟩
    have hs := sin_pos_of_mem h1
    have hlt : cos (2 * π * (ℓ * ((1 : ℕ) : ℝ)) / n) < 1 := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
      have hℓn : (ℓ : ℝ) < n := by exact_mod_cast (by omega : ℓ < n)
      have hx0 : 0 < 2 * π * (ℓ * ((1 : ℕ) : ℝ)) / n := by positivity
      have hx1 : 2 * π * (ℓ * ((1 : ℕ) : ℝ)) / n < 2 * π := by
        rw [div_lt_iff₀ hn0]
        push_cast
        nlinarith [pi_pos]
      refine lt_of_le_of_ne (cos_le_one _) fun h => ?_
      have h0 := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) hx1).mp h
      linarith
    exact mul_pos (sub_pos.mpr hlt) (by positivity)

theorem hring_symm {ℓ : ℕ} (hℓ : ℓ ≤ n) (hn : n ≠ 0) : hring n (n - ℓ) = hring n ℓ := by
  rw [hring, hring]
  refine sum_congr rfl fun k _ => ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h : 2 * π * (((n - ℓ : ℕ) : ℝ) * k) / n = k * (2 * π) - 2 * π * (ℓ * k) / n := by
    push_cast [Nat.cast_sub hℓ]
    field_simp
  rw [h, cos_nat_mul_two_pi_sub]

/-! ### The mode `ℓ = 1` -/

theorem hring_one (hn : 3 ≤ n) : hring n 1 = sring n / 4 - n / 2 := by
  have hB : ∑ k ∈ Ico 1 n, (1 - cos (2 * π * (((1 : ℕ) : ℝ) * k) / n)) * cos (2 * π * k / n)
      = -(n : ℝ) / 2 := by
    rw [sum_one_sub_cos_mul_cos le_rfl, sum_cos_one (by omega),
      sum_cos (j := 1 + 1) (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
    simp [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  have hA : ∀ k ∈ Ico 1 n, (1 - cos (2 * π * (((1 : ℕ) : ℝ) * k) / n))
      * ((1 + cos (π * k / n) ^ 2) / (8 * sin (π * k / n) ^ 3))
      = (2 / sin (π * k / n) - sin (π * k / n)) / 4 := by
    intro k hk
    have hs := sin_pos_of_mem hk
    have e : 2 * π * (((1 : ℕ) : ℝ) * k) / n = 2 * (π * k / n) := by
      push_cast
      ring
    rw [e, cos_two_mul, cos_sq' (π * k / n)]
    field_simp
    ring
  rw [hring_eq, sum_congr rfl hA, hB, sring, Finset.sum_div]
  ring

theorem two_sin_mul_sum_sin (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    2 * sin (x / 2) * ∑ k ∈ Ico 1 m, sin (k * x) = cos (x / 2) - cos ((m - 1 / 2) * x) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have e : (((1 : ℕ) : ℝ) - 1 / 2) * x = x / 2 := by
      push_cast
      ring
    rw [Ico_self, sum_empty, mul_zero, e, sub_self]
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm, mul_add, ih]
    have h := cos_sub_cos ((m - 1 / 2) * x) ((m + 1 / 2) * x)
    have e1 : ((m - 1 / 2) * x + (m + 1 / 2) * x) / 2 = m * x := by ring
    have e2 : ((m - 1 / 2) * x - (m + 1 / 2) * x) / 2 = -(x / 2) := by ring
    rw [e1, e2, sin_neg] at h
    have e3 : (((m + 1 : ℕ) : ℝ) - 1 / 2) * x = (m + 1 / 2) * x := by
      push_cast
      ring
    rw [e3]
    linear_combination (-1 : ℝ) * h

/-- `∑_{k=1}^{n-1} sin(πk/n) = cot(π/2n)`. -/
theorem sum_sin (hn : 1 ≤ n) :
    ∑ k ∈ Ico 1 n, sin (π * k / n) = cos (π / (2 * n)) / sin (π / (2 * n)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h := two_sin_mul_sum_sin (π / n) hn
  have e1 : π / n / 2 = π / (2 * n) := by ring
  have e2 : ((n : ℝ) - 1 / 2) * (π / n) = π - π / (2 * n) := by
    field_simp
  rw [e1, e2, cos_pi_sub] at h
  have hs : 0 < sin (π / (2 * n)) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have hsum : ∑ k ∈ Ico 1 n, sin (π * k / n) = ∑ k ∈ Ico 1 n, sin (k * (π / n)) :=
    sum_congr rfl fun k _ => by
      congr 1
      ring
  rw [hsum, eq_div_iff hs.ne']
  linear_combination h / 2

theorem cot_le (hn : 2 ≤ n) : cos (π / (2 * n)) / sin (π / (2 * n)) ≤ 2 * n / π := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < π / (2 * n) := by positivity
  have hy1 : π / (2 * n) < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pi_pos]
  have hc : 0 < cos (π / (2 * n)) := cos_pos_of_mem_Ioo ⟨by linarith, hy1⟩
  have hs : 0 < sin (π / (2 * n)) := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_pos])
  have ht := lt_tan hy0 hy1
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  have h3 := mul_lt_mul_of_pos_right ht (show (0 : ℝ) < 2 * n by positivity)
  have e : π / (2 * n) * cos (π / (2 * n)) * (2 * n) = π * cos (π / (2 * n)) := by
    field_simp
  rw [e] at h3
  rw [div_le_div_iff₀ hs pi_pos]
  linarith

theorem inv_sin_ge {k : ℕ} (hk : k ∈ Ico 1 n) : n / (π * k) ≤ 1 / sin (π * k / n) := by
  obtain ⟨h1, h2⟩ := mem_Ico.mp hk
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hs := sin_pos_of_mem hk
  have hx : 0 < π * k / n := by positivity
  have hle : sin (π * k / n) ≤ π * k / n := (sin_lt hx).le
  calc (n : ℝ) / (π * k) = 1 / (π * k / n) := by field_simp
    _ ≤ 1 / sin (π * k / n) := one_div_le_one_div_of_le hs hle

theorem one_le_inv_sin {k : ℕ} (hk : k ∈ Ico 1 n) : 1 ≤ 1 / sin (π * k / n) := by
  have hs := sin_pos_of_mem hk
  rw [le_div_iff₀ hs, one_mul]
  exact sin_le_one _

theorem sin_mirror {j : ℕ} (hj : j ≤ n) (hn : n ≠ 0) :
    sin (π * ((n - j : ℕ) : ℝ) / n) = sin (π * j / n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h : π * ((n - j : ℕ) : ℝ) / n = π - π * j / n := by
    push_cast [Nat.cast_sub hj]
    field_simp
  rw [h, sin_pi_sub]

theorem sum_inv_sin_ge (hn : 8 ≤ n) :
    3 * n / π + n - 5 ≤ ∑ k ∈ Ico 1 n, 1 / sin (π * k / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsplit1 := sum_Ico_consecutive (fun k : ℕ => 1 / sin (π * k / n))
    (show 1 ≤ 3 by norm_num) (show 3 ≤ n by omega)
  have hsplit2 := sum_Ico_consecutive (fun k : ℕ => 1 / sin (π * k / n))
    (show 3 ≤ n - 2 by omega) (show n - 2 ≤ n by omega)
  have h1 := inv_sin_ge (n := n) (k := 1) (mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have h2 := inv_sin_ge (n := n) (k := 2) (mem_Ico.mpr ⟨by norm_num, by omega⟩)
  have e1 : (n : ℝ) / (π * ((1 : ℕ) : ℝ)) = n / π := by
    push_cast
    ring
  have e2 : (n : ℝ) / (π * ((2 : ℕ) : ℝ)) = n / (2 * π) := by
    push_cast
    ring
  rw [e1] at h1
  rw [e2] at h2
  have hA : (n : ℝ) / π + n / (2 * π) ≤ ∑ k ∈ Ico (1 : ℕ) 3, 1 / sin (π * k / n) := by
    have e : Ico (1 : ℕ) 3 = {1, 2} := by
      ext x
      simp only [mem_Ico, mem_insert, mem_singleton]
      omega
    rw [e, sum_pair (by norm_num)]
    linarith
  have hC : (n : ℝ) / π + n / (2 * π) ≤ ∑ k ∈ Ico (n - 2) n, 1 / sin (π * k / n) := by
    have e : Ico (n - 2) n = {n - 2, n - 1} := by
      ext x
      simp only [mem_Ico, mem_insert, mem_singleton]
      omega
    rw [e, sum_pair (by omega), sin_mirror (j := 2) (by omega) (by omega),
      sin_mirror (j := 1) (by omega) (by omega)]
    linarith
  have hB : (n : ℝ) - 5 ≤ ∑ k ∈ Ico 3 (n - 2), 1 / sin (π * k / n) := by
    have h := card_nsmul_le_sum (Ico 3 (n - 2)) (fun k : ℕ => 1 / sin (π * k / n)) 1
      (fun k hk => one_le_inv_sin (mem_Ico.mpr
        ⟨by have := (mem_Ico.mp hk).1; omega, by have := (mem_Ico.mp hk).2; omega⟩))
    rw [Nat.card_Ico, nsmul_eq_mul, mul_one] at h
    have e : ((n - 2 - 3 : ℕ) : ℝ) = n - 5 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e] at h
    exact h
  rw [← hsplit1, ← hsplit2]
  have e3 : 3 * (n : ℝ) / π = (n / π + n / (2 * π)) + (n / π + n / (2 * π)) := by
    field_simp
    ring
  linarith

theorem sring_gt (hn : 8 ≤ n) : 2 * (n : ℝ) < sring n := by
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := sum_inv_sin_ge hn
  have h2 := sum_sin (n := n) (by omega)
  have h3 := cot_le (n := n) (by omega)
  have hs : sring n
      = 2 * ∑ k ∈ Ico 1 n, 1 / sin (π * k / n) - ∑ k ∈ Ico 1 n, sin (π * k / n) := by
    rw [sring, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [hs, h2]
  have hπ : π < 3.15 := pi_lt_d2
  have hπ0 := pi_pos
  have h4 : 10 < 4 * (n : ℝ) / π := by
    rw [lt_div_iff₀ hπ0]
    linarith
  have e : 2 * (3 * (n : ℝ) / π + n - 5) - 2 * n / π = 4 * n / π + 2 * n - 10 := by
    field_simp
    ring
  linarith

/-! ### The heptagon: `n = 7` -/

theorem cos_pi_div_seven_bounds : 9009 / 10000 < cos (π / 7) ∧ cos (π / 7) < 901 / 1000 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = cos (π / 7) := ⟨_, rfl⟩
  rw [← hc]
  have h3 : cos (3 * (π / 7)) = 4 * c ^ 3 - 3 * c := by rw [hc, cos_three_mul]
  have h4 : cos (4 * (π / 7)) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
    rw [hc, show 4 * (π / 7) = 2 * (2 * (π / 7)) by ring, cos_two_mul, cos_two_mul]
  have h34 : cos (4 * (π / 7)) = -cos (3 * (π / 7)) := by
    rw [show 4 * (π / 7) = π - 3 * (π / 7) by ring, cos_pi_sub]
  have hc0 : 89 / 100 ≤ c := by
    have h := one_sub_sq_div_two_le_cos (x := π / 7)
    have hπ := pi_lt_d2
    have hπ0 := pi_pos
    have hx : (π / 7) ^ 2 < (45 / 100) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    rw [hc]
    linarith
  have hcub : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 := by
    have hprod : (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by
      rw [h3, h4] at h34
      linear_combination h34
    exact (mul_eq_zero.mp hprod).resolve_left (by linarith)
  have hcc : (89 / 100 : ℝ) * c ≤ c * c := by nlinarith
  constructor
  · by_contra hcon
    have hle : c ≤ 9009 / 10000 := not_lt.mp hcon
    have hQ : 0 < 8 * (c ^ 2 + c * (9009 / 10000) + (9009 / 10000) ^ 2)
        - 4 * (c + 9009 / 10000) - 4 := by nlinarith
    have key : (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1)
        - (8 * (9009 / 10000 : ℝ) ^ 3 - 4 * (9009 / 10000) ^ 2 - 4 * (9009 / 10000) + 1)
        = (c - 9009 / 10000) * (8 * (c ^ 2 + c * (9009 / 10000) + (9009 / 10000) ^ 2)
          - 4 * (c + 9009 / 10000) - 4) := by ring
    have hneg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hQ.le
    have hnum : 8 * (9009 / 10000 : ℝ) ^ 3 - 4 * (9009 / 10000) ^ 2 - 4 * (9009 / 10000) + 1
        < 0 := by norm_num
    linarith
  · by_contra hcon
    have hge : 901 / 1000 ≤ c := not_lt.mp hcon
    have hQ : 0 < 8 * (c ^ 2 + c * (901 / 1000) + (901 / 1000) ^ 2)
        - 4 * (c + 901 / 1000) - 4 := by nlinarith
    have key : (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1)
        - (8 * (901 / 1000 : ℝ) ^ 3 - 4 * (901 / 1000) ^ 2 - 4 * (901 / 1000) + 1)
        = (c - 901 / 1000) * (8 * (c ^ 2 + c * (901 / 1000) + (901 / 1000) ^ 2)
          - 4 * (c + 901 / 1000) - 4) := by ring
    have hpos := mul_nonneg (sub_nonneg.mpr hge) hQ.le
    have hnum : 0 < 8 * (901 / 1000 : ℝ) ^ 3 - 4 * (901 / 1000) ^ 2 - 4 * (901 / 1000) + 1 := by
      norm_num
    linarith

theorem sum_Ico_one_seven (f : ℕ → ℝ) :
    ∑ k ∈ Ico 1 7, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

theorem sum_Ico_one_six (f : ℕ → ℝ) : ∑ k ∈ Ico 1 6, f k = f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

theorem sum_Ico_one_five (f : ℕ → ℝ) : ∑ k ∈ Ico 1 5, f k = f 1 + f 2 + f 3 + f 4 := by
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

theorem sum_Ico_one_four (f : ℕ → ℝ) : ∑ k ∈ Ico 1 4, f k = f 1 + f 2 + f 3 := by
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

theorem sum_Ico_one_three (f : ℕ → ℝ) : ∑ k ∈ Ico 1 3, f k = f 1 + f 2 := by
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

/-- The heptagon passes, with a margin of about `0.057` in `14.057`. -/
theorem sring_seven : (14 : ℝ) < sring 7 := by
  obtain ⟨hclo, hchi⟩ := cos_pi_div_seven_bounds
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = cos (π / 7) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = sin (π / 7) := ⟨_, rfl⟩
  rw [← hc] at hclo hchi
  have hs0 : 0 < s := by
    rw [hs]
    exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hsc : s ^ 2 + c ^ 2 = 1 := by rw [hs, hc, sin_sq_add_cos_sq]
  have hc2lo : (9009 / 10000 : ℝ) ^ 2 < c ^ 2 :=
    pow_lt_pow_left₀ hclo (by norm_num) (by norm_num)
  have hc2hi : c ^ 2 < (901 / 1000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hchi (by linarith) (by norm_num)
  have hs_hi : s < 43403 / 100000 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    calc s ^ 2 < 1 - (9009 / 10000 : ℝ) ^ 2 := by linarith
      _ < (43403 / 100000 : ℝ) ^ 2 := by norm_num
  -- the six sines
  have a1 : sin (π * ((1 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) = s := by
    rw [hs]
    congr 1
    push_cast
    ring
  have a2 : sin (π * ((2 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) = 2 * s * c := by
    rw [hs, hc, ← sin_two_mul]
    congr 1
    push_cast
    ring
  have a3 : sin (π * ((3 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) = 3 * s - 4 * s ^ 3 := by
    rw [hs, ← sin_three_mul]
    congr 1
    push_cast
    ring
  have a4 : sin (π * ((4 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) = 3 * s - 4 * s ^ 3 := by
    rw [← a3, ← sin_pi_sub]
    congr 1
    push_cast
    ring
  have a5 : sin (π * ((5 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) = 2 * s * c := by
    rw [← a2, ← sin_pi_sub]
    congr 1
    push_cast
    ring
  have a6 : sin (π * ((6 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) = s := by
    rw [← a1, ← sin_pi_sub]
    congr 1
    push_cast
    ring
  rw [sring, sum_Ico_one_seven, a1, a2, a3, a4, a5, a6]
  -- upper bounds for the three distinct sines
  have hc0 : 0 < c := by linarith
  have h2pos : 0 < 2 * s * c := by positivity
  have h2hi : 2 * s * c < 2 * (43403 / 100000) * (901 / 1000) := by
    have := mul_lt_mul'' hs_hi hchi hs0.le hc0.le
    linarith
  have e3 : 3 * s - 4 * s ^ 3 = s * (4 * c ^ 2 - 1) := by
    have : s ^ 2 = 1 - c ^ 2 := by linarith
    rw [show s ^ 3 = s * s ^ 2 by ring, this]
    ring
  have h3f : 0 < 4 * c ^ 2 - 1 := by nlinarith
  have h3pos : 0 < 3 * s - 4 * s ^ 3 := by
    rw [e3]
    positivity
  have h3hi : 3 * s - 4 * s ^ 3 < 43403 / 100000 * (4 * (901 / 1000) ^ 2 - 1) := by
    rw [e3]
    exact mul_lt_mul'' hs_hi (by linarith) hs0.le h3f.le
  have d1 : 2 / (43403 / 100000 : ℝ) < 2 / s := div_lt_div_of_pos_left two_pos hs0 hs_hi
  have d2 : 2 / (2 * (43403 / 100000) * (901 / 1000) : ℝ) < 2 / (2 * s * c) :=
    div_lt_div_of_pos_left two_pos h2pos h2hi
  have d3 : 2 / (43403 / 100000 * (4 * (901 / 1000) ^ 2 - 1) : ℝ) < 2 / (3 * s - 4 * s ^ 3) :=
    div_lt_div_of_pos_left two_pos h3pos h3hi
  have hnum : (14 : ℝ) < 2 * (2 / (43403 / 100000) + 2 / (2 * (43403 / 100000) * (901 / 1000))
      + 2 / (43403 / 100000 * (4 * (901 / 1000) ^ 2 - 1))
      - 43403 / 100000 - 2 * (43403 / 100000) * (901 / 1000)
      - 43403 / 100000 * (4 * (901 / 1000) ^ 2 - 1)) := by norm_num
  linarith

/-! ### Small rings: `n ≤ 6` -/

theorem g_anti {s s₀ : ℝ} (h0 : 0 < s₀) (h : s₀ ≤ s) : 2 / s - s ≤ 2 / s₀ - s₀ := by
  have h1 : 2 / s ≤ 2 / s₀ := div_le_div_of_nonneg_left (by norm_num) h0 h
  linarith

theorem sqrt_three_div_two_ge : (86 / 100 : ℝ) ≤ √3 / 2 := by
  have h : (172 / 100 : ℝ) ≤ √3 := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
  linarith

theorem sring_three : sring 3 ≤ 6 := by
  have b := sqrt_three_div_two_ge
  have a1 : sin (π * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = √3 / 2 := by
    rw [← sin_pi_div_three]
    congr 1
    push_cast
    ring
  have a2 : sin (π * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = √3 / 2 := by
    rw [← sin_pi_div_three, ← sin_pi_sub (π / 3)]
    congr 1
    push_cast
    ring
  rw [sring, sum_Ico_one_three, a1, a2]
  have g := g_anti (by norm_num) b
  norm_num at g ⊢
  linarith

theorem sring_four : sring 4 ≤ 8 := by
  have b : (7 / 10 : ℝ) ≤ √2 / 2 := by
    have h : (14 / 10 : ℝ) ≤ √2 := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
    linarith
  have a1 : sin (π * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = √2 / 2 := by
    rw [← sin_pi_div_four]
    congr 1
    push_cast
    ring
  have a2 : sin (π * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 1 := by
    rw [← sin_pi_div_two]
    congr 1
    push_cast
    ring
  have a3 : sin (π * ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = √2 / 2 := by
    rw [← sin_pi_div_four, ← sin_pi_sub (π / 4)]
    congr 1
    push_cast
    ring
  rw [sring, sum_Ico_one_four, a1, a2, a3]
  have g := g_anti (by norm_num) b
  norm_num at g ⊢
  linarith

theorem sring_five : sring 5 ≤ 10 := by
  have hπ := pi_gt_d2
  have hπ' := pi_lt_d2
  have b1 : (56 / 100 : ℝ) ≤ sin (π / 5) := by
    have h := sin_gt_sub_cube (x := π / 5) (by positivity)
    have hx : (π / 5) ^ 3 ≤ (63 / 100 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hn : (63 / 100 : ℝ) ^ 3 = 250047 / 1000000 := by norm_num
    linarith
  have b2 : (92 / 100 : ℝ) ≤ sin (2 * (π / 5)) := by
    have h := sin_gt_sub_cube (x := 2 * (π / 5)) (by positivity)
    have hx : (2 * (π / 5)) ^ 3 ≤ (126 / 100 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hn : (126 / 100 : ℝ) ^ 3 = 2000376 / 1000000 := by norm_num
    linarith
  have a1 : sin (π * ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) = sin (π / 5) := by
    congr 1
    push_cast
    ring
  have a2 : sin (π * ((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) = sin (2 * (π / 5)) := by
    congr 1
    push_cast
    ring
  have a3 : sin (π * ((3 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) = sin (2 * (π / 5)) := by
    rw [← sin_pi_sub (2 * (π / 5))]
    congr 1
    push_cast
    ring
  have a4 : sin (π * ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) = sin (π / 5) := by
    rw [← sin_pi_sub (π / 5)]
    congr 1
    push_cast
    ring
  rw [sring, sum_Ico_one_five, a1, a2, a3, a4]
  have g1 := g_anti (by norm_num) b1
  have g2 := g_anti (by norm_num) b2
  norm_num at g1 g2 ⊢
  linarith

theorem sring_six : sring 6 ≤ 12 := by
  have b := sqrt_three_div_two_ge
  have a1 : sin (π * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) = 1 / 2 := by
    rw [← sin_pi_div_six]
    congr 1
    push_cast
    ring
  have a2 : sin (π * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) = √3 / 2 := by
    rw [← sin_pi_div_three]
    congr 1
    push_cast
    ring
  have a3 : sin (π * ((3 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) = 1 := by
    rw [← sin_pi_div_two]
    congr 1
    push_cast
    ring
  have a4 : sin (π * ((4 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) = √3 / 2 := by
    rw [← sin_pi_div_three, ← sin_pi_sub (π / 3)]
    congr 1
    push_cast
    ring
  have a5 : sin (π * ((5 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) = 1 / 2 := by
    rw [← sin_pi_div_six, ← sin_pi_sub (π / 6)]
    congr 1
    push_cast
    ring
  rw [sring, sum_Ico_one_six, a1, a2, a3, a4, a5]
  have g := g_anti (by norm_num) b
  norm_num at g ⊢
  linarith

theorem sring_le (h3 : 3 ≤ n) (h6 : n ≤ 6) : sring n ≤ 2 * n := by
  interval_cases n
  · have := sring_three
    norm_num
    linarith
  · have := sring_four
    norm_num
    linarith
  · have := sring_five
    norm_num
    linarith
  · have := sring_six
    norm_num
    linarith

theorem hring_two_one : hring 2 1 < 0 := by
  have e : Ico 1 2 = {1} := by
    ext x
    simp only [mem_Ico, mem_singleton]
    omega
  have a1 : 2 * π * (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) = π := by
    push_cast
    ring
  have a2 : 2 * π * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = π := by
    push_cast
    ring
  rw [hring, e, sum_singleton, a1, a2, Upp, cos_pi, cos_pi_div_two, sin_pi_div_two]
  norm_num

/-! ### The rule of seven for the ring -/

/-- **The rule of seven for Maxwell's ring (Moeckel 1994).** The regular `n`-gon is a
nondegenerate minimum of the ring potential, modulo rotation, if and only if `n ≥ 7`: all the
Hessian eigenvalues `hring n ℓ`, `1 ≤ ℓ ≤ n - 1`, are positive exactly then. For `n ≤ 6` it is
the mode `ℓ = 1` that fails. -/
theorem ring_iff (hn : 2 ≤ n) : (∀ ℓ, 1 ≤ ℓ → ℓ < n → 0 < hring n ℓ) ↔ 7 ≤ n := by
  constructor
  · intro h
    by_contra hcon
    have h1 := h 1 le_rfl (by omega)
    rcases (by omega : n = 2 ∨ (3 ≤ n ∧ n ≤ 6)) with rfl | ⟨h3, h6⟩
    · exact absurd h1 (not_lt.mpr hring_two_one.le)
    · rw [hring_one h3] at h1
      have := sring_le h3 h6
      linarith
  · intro h7 ℓ h1 hℓ
    have hs : 2 * (n : ℝ) < sring n := by
      rcases (by omega : n = 7 ∨ 8 ≤ n) with rfl | h8
      · have := sring_seven
        push_cast
        linarith
      · exact sring_gt h8
    have hone : 0 < hring n 1 := by
      rw [hring_one (by omega)]
      linarith
    rcases (by omega : ℓ = 1 ∨ ℓ = n - 1 ∨ (2 ≤ ℓ ∧ ℓ + 2 ≤ n)) with rfl | rfl | ⟨h2, h3⟩
    · exact hone
    · rw [hring_symm (by omega) (by omega)]
      exact hone
    · exact hring_pos (by omega) h2 h3

/-- For `n ≤ 6` the mode `ℓ = 1` is a direction of descent. -/
theorem hring_one_nonpos (hn : 2 ≤ n) (h6 : n ≤ 6) : hring n 1 ≤ 0 := by
  rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | h3
  · exact hring_two_one.le
  · rw [hring_one h3]
    have := sring_le h3 h6
    linarith

/-! ### The Hessian as a cyclic operator -/

/-- The Hessian of the ring potential at the regular polygon, acting on displacements of the
angles: `(H v)_a = ∑_{m=1}^{n-1} U''(2πm/n) (v_a - v_{a+m})`. -/
noncomputable def hessRing (n : ℕ) : (ℕ → ℂ) → ℕ → ℂ :=
  cyc n (fun m => ((Upp (2 * π * m / n) : ℝ) : ℂ)) (fun m => ((Upp (2 * π * m / n) : ℝ) : ℂ))

theorem Upp_mirror {m : ℕ} (hm : m ≤ n) (hn : n ≠ 0) :
    Upp (2 * π * ((n - m : ℕ) : ℝ) / n) = Upp (2 * π * m / n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h : 2 * π * ((n - m : ℕ) : ℝ) / n = 2 * π - 2 * π * m / n := by
    push_cast [Nat.cast_sub hm]
    field_simp
  rw [h, Upp, Upp, show (2 * π - 2 * π * m / n) / 2 = π - 2 * π * m / n / 2 by ring,
    cos_pi_sub, sin_pi_sub, cos_two_pi_sub, neg_sq]

theorem sum_Upp_sin (hn : 1 ≤ n) (ℓ : ℕ) :
    ∑ m ∈ Ico 1 n, Upp (2 * π * m / n) * sin (2 * π * (ℓ * m) / n) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrefl := sum_Ico_reflect
    (fun m : ℕ => Upp (2 * π * m / n) * sin (2 * π * (ℓ * m) / n)) 1 (Nat.le_succ n)
  rw [show n + 1 - n = 1 by omega, show n + 1 - 1 = n by omega] at hrefl
  have hneg : ∀ m ∈ Ico 1 n,
      Upp (2 * π * ((n - m : ℕ) : ℝ) / n) * sin (2 * π * (ℓ * ((n - m : ℕ) : ℝ)) / n)
        = -(Upp (2 * π * m / n) * sin (2 * π * (ℓ * m) / n)) := by
    intro m hm
    have hm' := (mem_Ico.mp hm).2.le
    have h : 2 * π * (ℓ * ((n - m : ℕ) : ℝ)) / n = ℓ * (2 * π) - 2 * π * (ℓ * m) / n := by
      push_cast [Nat.cast_sub hm']
      field_simp
    rw [Upp_mirror hm' (by omega), h, sin_nat_mul_two_pi_sub]
    ring
  rw [sum_congr rfl hneg, sum_neg_distrib] at hrefl
  linarith

/-- The symbol of the ring Hessian on mode `ℓ` is the real number `hring n ℓ`. -/
theorem symbol_ring (hn : 1 ≤ n) (ℓ : ℕ) :
    symbol n (fun m => ((Upp (2 * π * m / n) : ℝ) : ℂ))
      (fun m => ((Upp (2 * π * m / n) : ℝ) : ℂ)) ℓ = ((hring n ℓ : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [symbol, Complex.re_sum, Complex.ofReal_re, hring]
    refine sum_congr rfl fun m _ => ?_
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, root_pow_re]
    push_cast
    ring
  · have e : ∀ m ∈ Ico 1 n, (((Upp (2 * π * m / n) : ℝ) : ℂ)
        - ((Upp (2 * π * m / n) : ℝ) : ℂ) * root n ^ (ℓ * m)).im
        = -(Upp (2 * π * m / n) * sin (2 * π * (ℓ * m) / n)) := by
      intro m _
      rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, root_pow_im]
      push_cast
      ring
    rw [symbol, Complex.im_sum, Complex.ofReal_im, sum_congr rfl e, sum_neg_distrib,
      sum_Upp_sin hn ℓ, neg_zero]

/-- The eigenvalues of the ring Hessian on `n`-periodic displacements are exactly the numbers
`hring n ℓ`, `ℓ = 0, …, n - 1`. -/
theorem ring_eigen_iff (hn : 2 ≤ n) (μ : ℂ) :
    (∃ v : ℕ → ℂ, Periodic n v ∧ v ≠ 0 ∧ ∀ a, hessRing n v a = μ * v a)
      ↔ ∃ ℓ < n, μ = ((hring n ℓ : ℝ) : ℂ) := by
  have hn0 : n ≠ 0 := by omega
  constructor
  · rintro ⟨v, hv, hne, hH⟩
    obtain ⟨ℓ, hℓ, hc⟩ : ∃ ℓ < n, coef n ℓ v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hne
      funext a
      rw [hv.mod a]
      exact eq_zero_of_coef hn0 hcon _ (Nat.mod_lt _ (by omega))
    refine ⟨ℓ, hℓ, ?_⟩
    have h1 : coef n ℓ (hessRing n v) = ((hring n ℓ : ℝ) : ℂ) * coef n ℓ v := by
      rw [hessRing, coef_cyc hn0 _ _ hv, symbol_ring (by omega)]
    have h2 : coef n ℓ (hessRing n v) = μ * coef n ℓ v := by
      simp only [coef, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [hH a]
      ring
    exact mul_right_cancel₀ hc (h2.symm.trans h1)
  · rintro ⟨ℓ, hℓ, rfl⟩
    refine ⟨mode n ℓ, mode_periodic hn0 ℓ, ?_, fun a => ?_⟩
    · intro h0
      have h1 := congrFun h0 0
      simp [mode] at h1
    · have h := cyc_mode (N := n) (fun m => ((Upp (2 * π * m / n) : ℝ) : ℂ))
        (fun m => ((Upp (2 * π * m / n) : ℝ) : ℂ)) ℓ 1 a
      rw [symbol_ring (by omega)] at h
      have e : (fun b => (1 : ℂ) * mode n ℓ b) = mode n ℓ := by
        funext b
        ring
      rw [e] at h
      rw [hessRing, h]
      ring

end Seven
