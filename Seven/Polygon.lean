/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Seven.Roots
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Thomson's vortex polygon

`N` point vortices of equal circulation `Γ` at the corners of a regular polygon of radius `R`
rotate rigidly at the rate `Ω = Γ (N - 1) / (4πR²)` (`polygon_solves`).

Writing the perturbed positions as `z_a = R e^{iΩt} w^a (1 + η_a)` with `w = e^{2πi/N}`, the
linearized equation is, in units of `Γ / (4πR²)`,

`η' = -i (N - 1) η - 2i conj (S⁺ η)`,  `(S⁺ η)_a = ∑_{m=1}^{N-1} (η_a - w^m η_{a+m}) / (1 - w^m)²`.

`field_split` is the exact Taylor splitting behind this. The system is real-linear; we work with
its complexification `Lop` on pairs `(ξ, ζ)`, which reduces to the real system on `ζ = conj ξ`.

Main results:

* `isEigenvalue_iff`: the eigenvalues of `Lop` on `N`-periodic perturbations are exactly the
  `ℓ` with `ℓ² = k (N - k) (k (N - k) - 2 (N - 1))` for some `k < N` (Havelock 1931).
* `Lop_mode`: the action on the `k`-th Fourier mode.
-/

@[expose] public section

open Finset Complex

namespace Seven

variable {N : ℕ}

/-! ### The polygon is a relative equilibrium -/

theorem sum_erase_inv (hN : 2 ≤ N) {a : ℕ} (ha : a < N) :
    ∑ b ∈ (range N).erase a, 1 / (1 - root N ^ b / root N ^ a) = ((N : ℂ) - 1) / 2 := by
  have hw := root_prim (by omega : N ≠ 0)
  have hw0 := root_ne_zero N
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℂ, ∀ b, h b = if root N ^ b = 1 then 0 else 1 / (1 - root N ^ b) :=
    ⟨_, fun _ => rfl⟩
  have hper : ∀ b, h (b + N) = h b := by
    intro b
    rw [hh, hh, pow_add, hw.pow_eq_one, mul_one]
  have hinv : root N ^ (N - a) = (root N ^ a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel ha.le, hw.pow_eq_one]
  have hF : ∀ b ∈ (range N).erase a,
      1 / (1 - root N ^ b / root N ^ a) = h (b + (N - a)) := by
    intro b hb
    obtain ⟨hba, hbN⟩ := mem_erase.mp hb
    have hne : root N ^ b / root N ^ a ≠ 1 := by
      intro h1
      rw [div_eq_one_iff_eq (pow_ne_zero _ hw0)] at h1
      exact hba (hw.pow_inj (mem_range.mp hbN) ha h1)
    rw [hh, pow_add, hinv, ← div_eq_mul_inv, ite_eq_right_of_eq_false _ _ (eq_false hne)]
  have hFa : h (a + (N - a)) = 0 := by
    rw [hh, pow_add, hinv, mul_inv_cancel₀ (pow_ne_zero _ hw0),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have h0 : h 0 = 0 := by rw [hh, pow_zero, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  rw [sum_congr rfl hF, sum_erase (range N) (f := fun b => h (b + (N - a))) hFa,
    sum_range_shift hper, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (by omega), h0]
  simp only [zero_add]
  rw [← sum_inv hw (by omega)]
  refine sum_congr rfl fun m hm => ?_
  rw [hh, ite_eq_right_of_eq_false _ _ (eq_false (pow_ne_one hw hm))]

/-- Position of vortex `a` on the polygon of radius `R`, turning at the rate
`Ω = Γ (N - 1) / (4πR²)`. -/
noncomputable def polygon (N : ℕ) (R Γ t : ℝ) (a : ℕ) : ℂ :=
  R * exp (I * ((Γ * (N - 1) / (4 * Real.pi * R ^ 2) * t : ℝ) : ℂ)) * root N ^ a

/-- The velocity induced on vortex `a` by the other vortices of circulation `Γ`:
`conj (ż_a) = Γ / (2πi) ∑_{b ≠ a} 1 / (z_a - z_b)`. -/
noncomputable def velocity (N : ℕ) (Γ : ℝ) (z : ℕ → ℂ) (a : ℕ) : ℂ :=
  (starRingEnd ℂ) (Γ / (2 * Real.pi * I) * ∑ b ∈ (range N).erase a, 1 / (z a - z b))

/-- **Thomson's polygon is a relative equilibrium.** The rigidly rotating polygon solves the
point-vortex equations. -/
theorem polygon_solves (hN : 2 ≤ N) {R : ℝ} (hR : R ≠ 0) (Γ : ℝ) {a : ℕ} (ha : a < N) (t : ℝ) :
    HasDerivAt (fun s => polygon N R Γ s a) (velocity N Γ (polygon N R Γ t) a) t := by
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℝ, Ω = Γ * (N - 1) / (4 * Real.pi * R ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = exp (I * ((Ω * t : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hp : ∀ b, polygon N R Γ t b = R * E * root N ^ b := by
    intro b
    rw [hE, hΩ, polygon]
  have h1 : HasDerivAt (fun s : ℝ => ((Ω * s : ℝ) : ℂ)) ((Ω : ℝ) : ℂ) t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).ofReal_comp
  have h2 := ((h1.const_mul I).cexp.const_mul (R : ℂ)).mul_const (root N ^ a)
  have hfun : (fun s => polygon N R Γ s a)
      = fun s : ℝ => (R : ℂ) * exp (I * ((Ω * s : ℝ) : ℂ)) * root N ^ a := by
    funext s
    rw [hΩ, polygon]
  rw [hfun]
  convert h2 using 1
  rw [← hE]
  have hE0 : E ≠ 0 := by rw [hE]; exact exp_ne_zero _
  have hEc : (starRingEnd ℂ) E = E⁻¹ := by
    refine (Complex.inv_eq_conj ?_).symm
    rw [hE, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  have hwa : root N ^ a ≠ 0 := pow_ne_zero _ (root_ne_zero N)
  have hterm : ∀ b ∈ (range N).erase a, 1 / (polygon N R Γ t a - polygon N R Γ t b)
      = 1 / (R * E * root N ^ a) * (1 / (1 - root N ^ b / root N ^ a)) := by
    intro b _
    rw [one_div_mul_one_div, hp, hp]
    congr 1
    field_simp
  have hI : (Γ : ℂ) / (2 * Real.pi * I) = -(I * Γ) / (2 * Real.pi) := by
    rw [div_eq_div_iff (by simp [Real.pi_ne_zero]) (by simp [Real.pi_ne_zero])]
    linear_combination (2 * Real.pi * Γ : ℂ) * I_sq
  rw [velocity, sum_congr rfl hterm, ← mul_sum, sum_erase_inv hN ha, hI]
  simp only [map_mul, map_div₀, map_neg, map_one, map_sub, Complex.conj_ofReal, Complex.conj_I,
    conj_root_pow, hEc, map_natCast, map_ofNat]
  rw [hΩ]
  push_cast
  field_simp
  ring

/-- **The exact splitting behind the linearization.** With `δ_m = η_a - w^m η_{a+m}`, the left
side is the sum that gives the velocity of vortex `a` on the perturbed polygon; the three terms
on the right are the equilibrium value, the linear operator `S⁺`, and a remainder that is
quadratic in `δ`. -/
theorem field_split (hN : 2 ≤ N) (δ : ℕ → ℂ) (h : ∀ m ∈ Ico 1 N, 1 - root N ^ m + δ m ≠ 0) :
    ∑ m ∈ Ico 1 N, 1 / (1 - root N ^ m + δ m)
      = ((N : ℂ) - 1) / 2 - ∑ m ∈ Ico 1 N, δ m / (1 - root N ^ m) ^ 2
        + ∑ m ∈ Ico 1 N, δ m ^ 2 / ((1 - root N ^ m) ^ 2 * (1 - root N ^ m + δ m)) := by
  have hw := root_prim (by omega : N ≠ 0)
  rw [← sum_inv hw (by omega), ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have h1 := one_sub_pow_ne_zero hw hm
  have h2 := h m hm
  field_simp
  ring

/-! ### Cyclic difference operators and Fourier modes -/

/-- `N`-periodic sequences. -/
def Periodic (N : ℕ) (ξ : ℕ → ℂ) : Prop := ∀ a, ξ (a + N) = ξ a

theorem Periodic.mod {ξ : ℕ → ℂ} (h : Periodic N ξ) (a : ℕ) : ξ a = ξ (a % N) := by
  have key : ∀ q r, ξ (r + q * N) = ξ r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [Nat.succ_mul, ← add_assoc, h, ih]
  conv_lhs => rw [← Nat.mod_add_div a N, mul_comm]
  exact key _ _

/-- The cyclic operator `(C ξ)_a = ∑_{m=1}^{N-1} (α_m ξ_a - β_m ξ_{a+m})`. -/
noncomputable def cyc (N : ℕ) (α β : ℕ → ℂ) (ξ : ℕ → ℂ) (a : ℕ) : ℂ :=
  ∑ m ∈ Ico 1 N, (α m * ξ a - β m * ξ (a + m))

/-- The symbol of `cyc` on the `k`-th Fourier mode. -/
noncomputable def symbol (N : ℕ) (α β : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ m ∈ Ico 1 N, (α m - β m * root N ^ (k * m))

/-- The `k`-th Fourier mode `a ↦ e^{2πi k a / N}`. -/
noncomputable def mode (N k : ℕ) (a : ℕ) : ℂ := root N ^ (k * a)

/-- The `k`-th Fourier coefficient over one period. -/
noncomputable def coef (N k : ℕ) (ξ : ℕ → ℂ) : ℂ :=
  ∑ a ∈ range N, ξ a * (root N)⁻¹ ^ (k * a)

theorem mode_periodic (hN : N ≠ 0) (k : ℕ) : Periodic N (mode N k) := by
  intro a
  rw [mode, mode, mul_add, pow_add, mul_comm k N, pow_mul (root N) N k,
    (root_prim hN).pow_eq_one, one_pow, mul_one]

/-- Fourier modes are eigenvectors of every cyclic operator. -/
theorem cyc_mode (α β : ℕ → ℂ) (k : ℕ) (x : ℂ) (a : ℕ) :
    cyc N α β (fun b => x * mode N k b) a = x * symbol N α β k * mode N k a := by
  simp only [cyc, symbol, mode, mul_sum, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_add k a m, pow_add]
  ring

/-- A cyclic operator multiplies the `k`-th Fourier coefficient by its symbol. -/
theorem coef_cyc (hN : N ≠ 0) (α β : ℕ → ℂ) {ξ : ℕ → ℂ} (hξ : Periodic N ξ) (k : ℕ) :
    coef N k (cyc N α β ξ) = symbol N α β k * coef N k ξ := by
  have hw0 := root_ne_zero N
  have hper : ∀ a, ξ (a + N) * (root N)⁻¹ ^ (k * (a + N)) = ξ a * (root N)⁻¹ ^ (k * a) := by
    intro a
    rw [hξ a, mul_add, pow_add, mul_comm k N, pow_mul (root N)⁻¹ N k,
      (root_inv_prim hN).pow_eq_one, one_pow, mul_one]
  have hshift : ∀ m, ∑ a ∈ range N, ξ (a + m) * (root N)⁻¹ ^ (k * a)
      = root N ^ (k * m) * coef N k ξ := by
    intro m
    rw [coef, ← sum_range_shift (f := fun a => ξ a * (root N)⁻¹ ^ (k * a)) hper m, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have h1 : root N ^ (k * m) * (root N)⁻¹ ^ (k * m) = 1 := by
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hw0)]
    rw [mul_add k a m, pow_add]
    linear_combination (-(ξ (a + m) * (root N)⁻¹ ^ (k * a))) * h1
  have h1 : coef N k (cyc N α β ξ)
      = ∑ m ∈ Ico 1 N, (α m * coef N k ξ - β m * (root N ^ (k * m) * coef N k ξ)) := by
    change ∑ a ∈ range N, cyc N α β ξ a * (root N)⁻¹ ^ (k * a) = _
    simp only [cyc, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [← hshift m, coef, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [h1, symbol, sum_mul]
  exact sum_congr rfl fun m _ => by ring

/-- The discrete Fourier transform is injective. -/
theorem eq_zero_of_coef (hN : N ≠ 0) {ξ : ℕ → ℂ} (h : ∀ k < N, coef N k ξ = 0) :
    ∀ a < N, ξ a = 0 := by
  intro a₀ ha₀
  have hw := root_prim hN
  have hw0 := root_ne_zero N
  have hinner : ∀ a ∈ range N, ∑ k ∈ range N, ξ a * (root N)⁻¹ ^ (k * a) * root N ^ (k * a₀)
      = if a = a₀ then (N : ℂ) * ξ a₀ else 0 := by
    intro a ha
    have hx : ∀ k, ξ a * (root N)⁻¹ ^ (k * a) * root N ^ (k * a₀)
        = ξ a * (root N ^ a₀ * (root N)⁻¹ ^ a) ^ k := by
      intro k
      rw [mul_pow, pow_mul' (root N)⁻¹ k a, pow_mul' (root N) k a₀]
      ring
    simp only [hx, ← mul_sum]
    split_ifs with hab
    · rw [hab, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hw0)]
      simp
      ring
    · have hx1 : root N ^ a₀ * (root N)⁻¹ ^ a ≠ 1 := by
        intro h1
        rw [inv_pow, ← div_eq_mul_inv, div_eq_one_iff_eq (pow_ne_zero _ hw0)] at h1
        exact hab (hw.pow_inj ha₀ (mem_range.mp ha) h1).symm
      have hxN : (root N ^ a₀ * (root N)⁻¹ ^ a) ^ N = 1 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a₀ N, mul_comm a N, pow_mul, pow_mul,
          hw.pow_eq_one, (root_inv_prim hN).pow_eq_one, one_pow, one_pow, one_mul]
      have hg := geom_sum_mul (root N ^ a₀ * (root N)⁻¹ ^ a) N
      rw [hxN, sub_self] at hg
      rw [(mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hx1), mul_zero]
  have key : ∑ k ∈ range N, coef N k ξ * root N ^ (k * a₀) = N * ξ a₀ := by
    simp only [coef, sum_mul]
    rw [sum_comm, sum_congr rfl hinner, sum_ite_eq' (range N) a₀ fun _ => (N : ℂ) * ξ a₀,
      ite_eq_left_of_eq_true _ _ (eq_true (mem_range.mpr ha₀))]
  have hz : ∑ k ∈ range N, coef N k ξ * root N ^ (k * a₀) = 0 :=
    sum_eq_zero fun k hk => by rw [h k (mem_range.mp hk), zero_mul]
  rw [hz] at key
  exact (mul_eq_zero.mp key.symm).resolve_left (Nat.cast_ne_zero.mpr hN)

/-! ### The linearization about the polygon -/

/-- `(S⁺ ξ)_a = ∑ (ξ_a - w^m ξ_{a+m}) / (1 - w^m)²`. -/
noncomputable def Splus (N : ℕ) : (ℕ → ℂ) → ℕ → ℂ :=
  cyc N (fun m => 1 / (1 - root N ^ m) ^ 2) (fun m => root N ^ m / (1 - root N ^ m) ^ 2)

/-- The mirror image of `Splus`, with `w⁻¹` in place of `w`. It is `conj ∘ S⁺ ∘ conj`. -/
noncomputable def Sminus (N : ℕ) : (ℕ → ℂ) → ℕ → ℂ :=
  cyc N (fun m => 1 / (1 - (root N)⁻¹ ^ m) ^ 2)
    (fun m => (root N)⁻¹ ^ m / (1 - (root N)⁻¹ ^ m) ^ 2)

theorem Splus_apply (ξ : ℕ → ℂ) (a : ℕ) :
    Splus N ξ a = ∑ m ∈ Ico 1 N, (ξ a - root N ^ m * ξ (a + m)) / (1 - root N ^ m) ^ 2 := by
  simp only [Splus, cyc]
  exact sum_congr rfl fun m _ => by ring

/-- `c_k = ((N - 1) - k (N - k)) / 2`, the symbol of `S⁺` and of `S⁻` on mode `k`. -/
noncomputable def cmode (N k : ℕ) : ℂ := (((N : ℂ) - 1) - (k : ℂ) * ((N : ℂ) - k)) / 2

theorem symbol_plus (hN : 2 ≤ N) {k : ℕ} (hk : k ≤ N) :
    symbol N (fun m => 1 / (1 - root N ^ m) ^ 2) (fun m => root N ^ m / (1 - root N ^ m) ^ 2) k
      = cmode N k := by
  have hw := root_prim (by omega : N ≠ 0)
  have h := sumC hw (by omega) (j := k + 1) (by omega) (by omega)
  have e : ∀ m ∈ Ico 1 N,
      1 / (1 - root N ^ m) ^ 2 - root N ^ m / (1 - root N ^ m) ^ 2 * root N ^ (k * m)
        = (1 - (root N ^ m) ^ (k + 1)) / (1 - root N ^ m) ^ 2 := by
    intro m _
    rw [pow_succ (root N ^ m) k, ← pow_mul (root N) m k, mul_comm m k, div_mul_eq_mul_div,
      ← sub_div]
    congr 1
    ring
  rw [symbol, cmode, sum_congr rfl e, h]
  push_cast
  ring

theorem symbol_minus (hN : 2 ≤ N) {k : ℕ} (hk : k ≤ N) :
    symbol N (fun m => 1 / (1 - (root N)⁻¹ ^ m) ^ 2)
      (fun m => (root N)⁻¹ ^ m / (1 - (root N)⁻¹ ^ m) ^ 2) k = cmode N k := by
  have hN0 : N ≠ 0 := by omega
  have hv := root_inv_prim hN0
  have hw0 := root_ne_zero N
  have h := sumC hv (by omega) (j := N - k + 1) (by omega) (by omega)
  have e : ∀ m ∈ Ico 1 N, 1 / (1 - (root N)⁻¹ ^ m) ^ 2
        - (root N)⁻¹ ^ m / (1 - (root N)⁻¹ ^ m) ^ 2 * root N ^ (k * m)
      = (1 - ((root N)⁻¹ ^ m) ^ (N - k + 1)) / (1 - (root N)⁻¹ ^ m) ^ 2 := by
    intro m _
    have hkm : root N ^ (k * m) = ((root N)⁻¹ ^ m) ^ (N - k) := by
      have h1 : ((root N)⁻¹ ^ m) ^ (N - k) * ((root N)⁻¹ ^ m) ^ k = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hk, ← pow_mul, mul_comm m N, pow_mul, hv.pow_eq_one,
          one_pow]
      have h2 : root N ^ (k * m) * ((root N)⁻¹ ^ m) ^ k = 1 := by
        rw [← pow_mul (root N)⁻¹ m k, mul_comm m k, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero _ hw0)]
      have h3 : ((root N)⁻¹ ^ m) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hw0))
      exact mul_right_cancel₀ h3 (h2.trans h1.symm)
    rw [hkm, pow_succ ((root N)⁻¹ ^ m) (N - k), div_mul_eq_mul_div, ← sub_div]
    congr 1
    ring
  rw [symbol, cmode, sum_congr rfl e, h]
  push_cast [Nat.cast_sub hk]
  ring

/-- The complexified linearization about the polygon, in units of `Γ / (4πR²)`:
`ξ' = -i (N - 1) ξ - 2i S⁻ ζ`, `ζ' = i (N - 1) ζ + 2i S⁺ ξ`.
The real system is its restriction to `ζ = conj ξ`. -/
noncomputable def Lop (N : ℕ) (p : (ℕ → ℂ) × (ℕ → ℂ)) : (ℕ → ℂ) × (ℕ → ℂ) :=
  (fun a => -I * ((N : ℂ) - 1) * p.1 a - 2 * I * Sminus N p.2 a,
   fun a => I * ((N : ℂ) - 1) * p.2 a + 2 * I * Splus N p.1 a)

/-- `ℓ` is an eigenvalue of the linearization on `N`-periodic perturbations. -/
def IsEigenvalue (N : ℕ) (ℓ : ℂ) : Prop :=
  ∃ ξ ζ : ℕ → ℂ, Periodic N ξ ∧ Periodic N ζ ∧ (ξ ≠ 0 ∨ ζ ≠ 0) ∧
    Lop N (ξ, ζ) = (fun a => ℓ * ξ a, fun a => ℓ * ζ a)

/-- The linearization maps the plane spanned by the `k`-th mode of `ξ` and of `ζ` to itself,
by the matrix `[[-i(N-1), -2i c_k], [2i c_k, i(N-1)]]`. -/
theorem Lop_mode (hN : 2 ≤ N) {k : ℕ} (hk : k ≤ N) (x y : ℂ) :
    Lop N (fun a => x * mode N k a, fun a => y * mode N k a)
      = (fun a => (-I * ((N : ℂ) - 1) * x - 2 * I * cmode N k * y) * mode N k a,
         fun a => (I * ((N : ℂ) - 1) * y + 2 * I * cmode N k * x) * mode N k a) := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · change -I * ((N : ℂ) - 1) * (x * mode N k a)
      - 2 * I * Sminus N (fun b => y * mode N k b) a = _
    rw [Sminus, cyc_mode, symbol_minus hN hk]
    ring
  · change I * ((N : ℂ) - 1) * (y * mode N k a)
      + 2 * I * Splus N (fun b => x * mode N k b) a = _
    rw [Splus, cyc_mode, symbol_plus hN hk]
    ring

/-- `g(N, k) = k (N - k) (k (N - k) - 2 (N - 1))`: the square of the eigenvalues of mode `k`,
in units of `Γ / (4πR²)`. -/
def gmode (N k : ℕ) : ℤ :=
  ((k : ℤ) * ((N : ℤ) - k)) * ((k : ℤ) * ((N : ℤ) - k) - 2 * ((N : ℤ) - 1))

theorem gmode_eq (N k : ℕ) :
    ((gmode N k : ℤ) : ℂ) = 4 * cmode N k ^ 2 - ((N : ℂ) - 1) ^ 2 := by
  simp only [gmode, cmode]
  push_cast
  ring

theorem isEigenvalue_of_scalar (hN : 2 ≤ N) {k : ℕ} (hk : k ≤ N) {ℓ x y : ℂ}
    (hxy : x ≠ 0 ∨ y ≠ 0)
    (h1 : -I * ((N : ℂ) - 1) * x - 2 * I * cmode N k * y = ℓ * x)
    (h2 : I * ((N : ℂ) - 1) * y + 2 * I * cmode N k * x = ℓ * y) : IsEigenvalue N ℓ := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨fun a => x * mode N k a, fun a => y * mode N k a, ?_, ?_, ?_, ?_⟩
  · intro a
    change x * mode N k (a + N) = x * mode N k a
    rw [mode_periodic hN0 k a]
  · intro a
    change y * mode N k (a + N) = y * mode N k a
    rw [mode_periodic hN0 k a]
  · rcases hxy with h | h
    · left
      intro h0
      apply h
      simpa [mode] using congrFun h0 0
    · right
      intro h0
      apply h
      simpa [mode] using congrFun h0 0
  · rw [Lop_mode hN hk]
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · change (-I * ((N : ℂ) - 1) * x - 2 * I * cmode N k * y) * mode N k a
          = ℓ * (x * mode N k a)
      rw [h1]
      ring
    · change (I * ((N : ℂ) - 1) * y + 2 * I * cmode N k * x) * mode N k a
          = ℓ * (y * mode N k a)
      rw [h2]
      ring

/-- **Havelock's spectrum.** The eigenvalues of the linearization about the `N`-gon are exactly
the square roots of `g(N, k)`, `k = 0, …, N - 1`. -/
theorem isEigenvalue_iff (hN : 2 ≤ N) (ℓ : ℂ) :
    IsEigenvalue N ℓ ↔ ∃ k < N, ℓ ^ 2 = (gmode N k : ℂ) := by
  have hN0 : N ≠ 0 := by omega
  constructor
  · rintro ⟨ξ, ζ, hξ, hζ, hne, hL⟩
    have hL1 : ∀ a, -I * ((N : ℂ) - 1) * ξ a - 2 * I * Sminus N ζ a = ℓ * ξ a :=
      fun a => congrFun (congrArg Prod.fst hL) a
    have hL2 : ∀ a, I * ((N : ℂ) - 1) * ζ a + 2 * I * Splus N ξ a = ℓ * ζ a :=
      fun a => congrFun (congrArg Prod.snd hL) a
    obtain ⟨k, hk, hk0⟩ : ∃ k < N, coef N k ξ ≠ 0 ∨ coef N k ζ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hξ0 : ξ = 0 := by
        funext a
        rw [hξ.mod a]
        exact eq_zero_of_coef hN0 (fun k hk => (hcon k hk).1) _ (Nat.mod_lt _ (by omega))
      have hζ0 : ζ = 0 := by
        funext a
        rw [hζ.mod a]
        exact eq_zero_of_coef hN0 (fun k hk => (hcon k hk).2) _ (Nat.mod_lt _ (by omega))
      rcases hne with h | h
      · exact h hξ0
      · exact h hζ0
    refine ⟨k, hk, ?_⟩
    have hS1 : coef N k (Sminus N ζ) = cmode N k * coef N k ζ := by
      rw [Sminus, coef_cyc hN0 _ _ hζ, symbol_minus hN hk.le]
    have hS2 : coef N k (Splus N ξ) = cmode N k * coef N k ξ := by
      rw [Splus, coef_cyc hN0 _ _ hξ, symbol_plus hN hk.le]
    have e1 : -I * ((N : ℂ) - 1) * coef N k ξ - 2 * I * coef N k (Sminus N ζ)
        = ℓ * coef N k ξ := by
      simp only [coef, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      linear_combination ((root N)⁻¹ ^ (k * a)) * hL1 a
    have e2 : I * ((N : ℂ) - 1) * coef N k ζ + 2 * I * coef N k (Splus N ξ)
        = ℓ * coef N k ζ := by
      simp only [coef, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      linear_combination ((root N)⁻¹ ^ (k * a)) * hL2 a
    rw [hS1] at e1
    rw [hS2] at e2
    have hX : (ℓ ^ 2 - (4 * cmode N k ^ 2 - ((N : ℂ) - 1) ^ 2)) * coef N k ξ = 0 := by
      linear_combination (-ℓ + I * ((N : ℂ) - 1)) * e1 + 2 * I * cmode N k * e2
        + (-(4 * cmode N k ^ 2 - ((N : ℂ) - 1) ^ 2) * coef N k ξ) * I_sq
    have hY : (ℓ ^ 2 - (4 * cmode N k ^ 2 - ((N : ℂ) - 1) ^ 2)) * coef N k ζ = 0 := by
      linear_combination (-ℓ - I * ((N : ℂ) - 1)) * e2 - 2 * I * cmode N k * e1
        + (-(4 * cmode N k ^ 2 - ((N : ℂ) - 1) ^ 2) * coef N k ζ) * I_sq
    have h0 : ℓ ^ 2 - (4 * cmode N k ^ 2 - ((N : ℂ) - 1) ^ 2) = 0 := by
      rcases hk0 with h | h
      · exact (mul_eq_zero.mp hX).resolve_right h
      · exact (mul_eq_zero.mp hY).resolve_right h
    rw [gmode_eq]
    linear_combination h0
  · rintro ⟨k, hk, hg⟩
    rw [gmode_eq] at hg
    by_cases hd : 2 * I * cmode N k = 0 ∧ -I * ((N : ℂ) - 1) - ℓ = 0
    · obtain ⟨-, hℓ⟩ := hd
      have hP : (N : ℂ) - 1 ≠ 0 := by
        have h1 : ((N - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
      refine isEigenvalue_of_scalar hN hk.le (x := I * ((N : ℂ) - 1) - ℓ)
        (y := -(2 * I * cmode N k)) (Or.inl ?_) ?_ ?_
      · have h2 : I * ((N : ℂ) - 1) - ℓ = 2 * (I * ((N : ℂ) - 1)) := by
          linear_combination hℓ
        rw [h2]
        exact mul_ne_zero two_ne_zero (mul_ne_zero I_ne_zero hP)
      · linear_combination hg + (4 * cmode N k ^ 2 - ((N : ℂ) - 1) ^ 2) * I_sq
      · ring
    · refine isEigenvalue_of_scalar hN hk.le (x := 2 * I * cmode N k)
        (y := -I * ((N : ℂ) - 1) - ℓ) (not_and_or.mp hd) ?_ ?_
      · ring
      · linear_combination hg + (4 * cmode N k ^ 2 - ((N : ℂ) - 1) ^ 2) * I_sq

end Seven
