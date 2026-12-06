/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Seven.Polygon

/-!
# The rule of seven for vortex polygons

With the spectrum in hand (`isEigenvalue_iff`), stability is a question about the integers
`g(N, k) = k (N - k) (k (N - k) - 2 (N - 1))`.

* `spectrallyStable_iff`: every eigenvalue is purely imaginary if and only if `N ≤ 7`.
* `exists_growing`: for `N ≥ 8` the mode `k = ⌊N/2⌋` grows at the rate `√g(N, ⌊N/2⌋)`.
* `gmode_neg`: for `N ≤ 6` every mode other than `k = 0` oscillates.
* `gmode_eq_zero_iff`: the only polygon with a zero eigenvalue beyond the rotation mode is the
  heptagon, in modes `3` and `4`.
* `heptagon_jordan`: there the linearization has a Jordan block, so the linearized motion grows
  linearly in time. (The heptagon is nevertheless nonlinearly stable; that is not proved here.)
-/

@[expose] public section

open Complex

namespace Seven

variable {N : ℕ}

theorem re_eq_zero_of_sq {ℓ : ℂ} {g : ℝ} (hg : g ≤ 0) (h : ℓ ^ 2 = (g : ℂ)) : ℓ.re = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  by_contra hne
  have hb : ℓ.im = 0 := by
    have h2 : ℓ.re * ℓ.im = 0 := by linear_combination him / 2
    exact (mul_eq_zero.mp h2).resolve_left hne
  rw [hb] at hre
  have hpos : 0 < ℓ.re * ℓ.re := mul_self_pos.mpr hne
  nlinarith

theorem gmode_nonpos (hN : N ≤ 7) {k : ℕ} (hk : k < N) : gmode N k ≤ 0 := by
  interval_cases N <;> interval_cases k <;> decide

/-- For at most six vortices every mode except the rotation mode `k = 0` oscillates. -/
theorem gmode_neg (hN : N ≤ 6) {k : ℕ} (hk0 : 0 < k) (hk : k < N) : gmode N k < 0 := by
  interval_cases N <;> interval_cases k <;> decide

theorem gmode_pos (hN : 8 ≤ N) : 0 < gmode N (N / 2) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · have h2 : 2 * k / 2 = k := by omega
    have hk : (4 : ℤ) ≤ k := by omega
    rw [h2]
    simp only [gmode]
    push_cast
    apply mul_pos
    · nlinarith
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 4 by linarith)
        (show (0 : ℤ) ≤ (k : ℤ) by linarith)]
  · have h2 : (2 * k + 1) / 2 = k := by omega
    have hk : (4 : ℤ) ≤ k := by omega
    rw [h2]
    simp only [gmode]
    push_cast
    apply mul_pos
    · nlinarith
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 4 by linarith)
        (show (0 : ℤ) ≤ (k : ℤ) by linarith)]

/-- The linearization about the polygon is spectrally stable: every eigenvalue is purely
imaginary. -/
def SpectrallyStable (N : ℕ) : Prop := ∀ ℓ : ℂ, IsEigenvalue N ℓ → ℓ.re = 0

/-- For eight or more vortices the mode `k = ⌊N/2⌋` grows exponentially, at the rate
`σ = √(g(N, ⌊N/2⌋))` in units of `Γ / (4πR²)`. -/
theorem exists_growing (hN : 8 ≤ N) :
    ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = gmode N (N / 2) ∧ IsEigenvalue N σ := by
  have hg := gmode_pos hN
  have hgR : (0 : ℝ) < (gmode N (N / 2) : ℝ) := by exact_mod_cast hg
  refine ⟨√(gmode N (N / 2) : ℝ), Real.sqrt_pos.mpr hgR, Real.sq_sqrt hgR.le, ?_⟩
  rw [isEigenvalue_iff (by omega)]
  refine ⟨N / 2, Nat.div_lt_self (by omega) (by norm_num), ?_⟩
  rw [← Complex.ofReal_pow, Real.sq_sqrt hgR.le, Complex.ofReal_intCast]

/-- **The rule of seven (Thomson 1883, Havelock 1931).** The regular polygon of `N` equal point
vortices is spectrally stable if and only if `N ≤ 7`. -/
theorem spectrallyStable_iff (hN : 2 ≤ N) : SpectrallyStable N ↔ N ≤ 7 := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨σ, hσ, -, he⟩ := exists_growing (by omega : 8 ≤ N)
    have h0 := h σ he
    rw [Complex.ofReal_re] at h0
    linarith
  · intro h7 ℓ hℓ
    obtain ⟨k, hk, hg⟩ := (isEigenvalue_iff hN ℓ).mp hℓ
    have hle : ((gmode N k : ℤ) : ℝ) ≤ 0 := by exact_mod_cast gmode_nonpos h7 hk
    refine re_eq_zero_of_sq hle ?_
    rw [hg, Complex.ofReal_intCast]

/-- The heptagon is the only polygon with a zero eigenvalue in a mode other than `k = 0`. -/
theorem gmode_eq_zero_iff {k : ℕ} (hk0 : 0 < k) (hk : k < N) :
    gmode N k = 0 ↔ N = 7 ∧ (k = 3 ∨ k = 4) := by
  constructor
  · intro h
    have hN7 : N ≤ 7 := by
      have hq : (0 : ℤ) < (k : ℤ) * ((N : ℤ) - k) :=
        mul_pos (by omega) (by omega)
      have h2 : (k : ℤ) * ((N : ℤ) - k) - 2 * ((N : ℤ) - 1) = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hq.ne'
        · exact h'
      have hk3 : 3 ≤ k := by
        by_contra hc
        have hk12 : k = 1 ∨ k = 2 := by omega
        rcases hk12 with rfl | rfl
        · push_cast at h2
          omega
        · push_cast at h2
          omega
      have hk3' : k + 3 ≤ N := by
        by_contra hc
        obtain ⟨j, rfl⟩ : ∃ j, N = k + j := ⟨N - k, by omega⟩
        have hj : j = 1 ∨ j = 2 := by omega
        rcases hj with rfl | rfl
        · push_cast at h2
          ring_nf at h2
          omega
        · push_cast at h2
          ring_nf at h2
          omega
      have h3 := mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 3 by omega)
        (show (0 : ℤ) ≤ (N : ℤ) - k - 3 by omega)
      have h4 : (N : ℤ) ≤ 7 := by nlinarith
      omega
    revert h
    interval_cases N <;> interval_cases k <;> decide
  · rintro ⟨rfl, rfl | rfl⟩ <;> decide

/-- **The heptagon has a Jordan block.** For `N = 7` the linearization annihilates the pair
`(mode 3, mode 3)` and maps `(0, -i/6 · mode 3)` onto it. The linearized equations therefore
have a solution that grows linearly in time. -/
theorem heptagon_jordan :
    Lop 7 (mode 7 3, mode 7 3) = (fun _ => 0, fun _ => 0) ∧
    Lop 7 (fun _ => 0, fun a => -I / 6 * mode 7 3 a) = (mode 7 3, mode 7 3) := by
  have hc : cmode 7 3 = -3 := by
    simp only [cmode]
    norm_num
  constructor
  · have e : ((mode 7 3, mode 7 3) : (ℕ → ℂ) × (ℕ → ℂ))
        = (fun a => 1 * mode 7 3 a, fun a => 1 * mode 7 3 a) := by
      refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;> simp
    rw [e, Lop_mode (by norm_num) (by norm_num), hc]
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · change (-I * (((7 : ℕ) : ℂ) - 1) * 1 - 2 * I * (-3) * 1) * mode 7 3 a = 0
      push_cast
      ring
    · change (I * (((7 : ℕ) : ℂ) - 1) * 1 + 2 * I * (-3) * 1) * mode 7 3 a = 0
      push_cast
      ring
  · have e : ((fun _ => 0, fun a => -I / 6 * mode 7 3 a) : (ℕ → ℂ) × (ℕ → ℂ))
        = (fun a => 0 * mode 7 3 a, fun a => -I / 6 * mode 7 3 a) := by
      refine Prod.ext (funext fun a => ?_) rfl
      simp
    rw [e, Lop_mode (by norm_num) (by norm_num), hc]
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · change (-I * (((7 : ℕ) : ℂ) - 1) * 0 - 2 * I * (-3) * (-I / 6)) * mode 7 3 a = mode 7 3 a
      push_cast
      linear_combination (-(mode 7 3 a)) * I_sq
    · change (I * (((7 : ℕ) : ℂ) - 1) * (-I / 6) + 2 * I * (-3) * 0) * mode 7 3 a = mode 7 3 a
      push_cast
      linear_combination (-(mode 7 3 a)) * I_sq

end Seven
