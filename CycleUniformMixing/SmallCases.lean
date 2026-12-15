module

public import CycleUniformMixing.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic

/-!
# Unconditional Positive Witnesses for Small Cycles $C_3$ and $C_4$

Proves unconditionally:
* `hasUniformMixing_three : HasUniformMixing 3` (at $\tau = 2\pi / 9$);
* `hasUniformMixing_four : HasUniformMixing 4` (at $\tau = \pi / 4$).
-/

@[expose] public section

namespace CycleUniformMixing

open Complex BigOperators

lemma cycleEig_three (k : ZMod 3) :
    cycleEig 3 k.val = if k = 0 then 2 else -1 := by
  have hlt : k.val < 3 := k.val_lt
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by
    interval_cases h : k.val
    · left; exact (ZMod.val_eq_zero k).mp h
    · right; left; exact ZMod.val_injective 3 (by rw [h]; decide)
    · right; right; exact ZMod.val_injective 3 (by rw [h]; decide)
  rcases hcases with rfl | rfl | rfl
  · simp [cycleEig]
  · simp only [show (1 : ZMod 3) ≠ 0 by decide, ↓reduceIte, cycleEig,
      show (1 : ZMod 3).val = 1 by decide]
    have h : 2 * Real.pi * (1 : ℕ) / (3 : ℕ) = Real.pi - Real.pi / 3 := by push_cast; ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  · simp only [show (2 : ZMod 3) ≠ 0 by decide, ↓reduceIte, cycleEig,
      show (2 : ZMod 3).val = 2 by decide]
    have h : 2 * Real.pi * (2 : ℕ) / (3 : ℕ) = Real.pi / 3 + Real.pi := by push_cast; ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_three]; ring

lemma cycleEig_four (k : ZMod 4) :
    cycleEig 4 k.val = if k = 0 then 2 else if k = 2 then -2 else 0 := by
  have hlt : k.val < 4 := k.val_lt
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    interval_cases h : k.val
    · left; exact (ZMod.val_eq_zero k).mp h
    · right; left; exact ZMod.val_injective 4 (by rw [h]; decide)
    · right; right; left; exact ZMod.val_injective 4 (by rw [h]; decide)
    · right; right; right; exact ZMod.val_injective 4 (by rw [h]; decide)
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [cycleEig]
  · simp only [show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide, ↓reduceIte,
      cycleEig, show (1 : ZMod 4).val = 1 by decide]
    have h : 2 * Real.pi * (1 : ℕ) / (4 : ℕ) = Real.pi / 2 := by push_cast; ring
    rw [h, Real.cos_pi_div_two]; ring
  · simp only [show (2 : ZMod 4) ≠ 0 by decide, ↓reduceIte, cycleEig,
      show (2 : ZMod 4).val = 2 by decide]
    have h : 2 * Real.pi * (2 : ℕ) / (4 : ℕ) = Real.pi := by push_cast; ring
    rw [h, Real.cos_pi]; ring
  · simp only [show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide, ↓reduceIte,
      cycleEig, show (3 : ZMod 4).val = 3 by decide]
    have h : 2 * Real.pi * (3 : ℕ) / (4 : ℕ) = Real.pi / 2 + Real.pi := by push_cast; ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_two]; ring

/-- Unconditional positive witness: $C_3$ admits instantaneous uniform mixing at $\tau = 2\pi/9$. -/
theorem hasUniformMixing_three : HasUniformMixing 3 := by
  refine ⟨2 * Real.pi / 9, ?_⟩
  rw [uniformMixing_iff_autocorr (by decide : 3 ≤ 3)]
  intro s hs
  have hsum3 : Complex.exp (2 * Real.pi * Complex.I / 3) + 1 +
      Complex.exp (-(2 * Real.pi * Complex.I / 3)) = 0 := by
    have hprim : IsPrimitiveRoot (cycleZeta 3) 3 := cycleZeta_isPrimitiveRoot (by decide)
    have hgeom : ∑ j ∈ Finset.range 3, cycleZeta 3 ^ j = 0 := hprim.geom_sum_eq_zero (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hgeom
    have h2 : cycleZeta 3 ^ 2 = Complex.exp (-(2 * Real.pi * Complex.I / 3)) := by
      have h3 : cycleZeta 3 ^ 3 = 1 := hprim.pow_eq_one
      have hmul : cycleZeta 3 ^ 2 * cycleZeta 3 = 1 := by simpa [pow_succ] using h3
      have hinv : cycleZeta 3 ^ 2 = (cycleZeta 3)⁻¹ := eq_inv_of_mul_eq_one_left hmul
      rw [hinv, cycleZeta, ← Complex.exp_neg]
      push_cast; rfl
    rw [h2, cycleZeta] at hgeom
    push_cast at hgeom
    linear_combination hgeom
  have hlt : s.val < 3 := s.val_lt
  have hcases : s = 1 ∨ s = 2 := by
    interval_cases h : s.val
    · exact absurd ((ZMod.val_eq_zero s).mp h) hs
    · left; exact ZMod.val_injective 3 (by rw [h]; decide)
    · right; exact ZMod.val_injective 3 (by rw [h]; decide)
  have hsum_z3 : ∀ f : ZMod 3 → ℂ, (∑ k : ZMod 3, f k) = f 0 + f 1 + f 2 := by
    intro f
    rw [← Equiv.sum_comp (ZMod.finEquiv 3).toEquiv, Fin.sum_univ_three]
    rfl
  rcases hcases with rfl | rfl
  · unfold autocorr
    rw [hsum_z3]
    simp only [zero_add, show (1 : ZMod 3) + 1 = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide,
      cycleEig_three, ↓reduceIte, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]
    push_cast
    have e1 : Complex.I * (2 * (Real.pi : ℂ) / 9) * (2 - -1) = 2 * Real.pi * Complex.I / 3 := by ring
    have e2 : Complex.I * (2 * (Real.pi : ℂ) / 9) * (-1 - -1) = 0 := by ring
    have e3 : Complex.I * (2 * (Real.pi : ℂ) / 9) * (-1 - 2) = -(2 * Real.pi * Complex.I / 3) := by ring
    rw [e1, e2, e3, Complex.exp_zero]
    exact hsum3
  · unfold autocorr
    rw [hsum_z3]
    simp only [zero_add, show (1 : ZMod 3) + 2 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide,
      cycleEig_three, ↓reduceIte, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]
    push_cast
    have e1 : Complex.I * (2 * (Real.pi : ℂ) / 9) * (2 - -1) = 2 * Real.pi * Complex.I / 3 := by ring
    have e2 : Complex.I * (2 * (Real.pi : ℂ) / 9) * (-1 - 2) = -(2 * Real.pi * Complex.I / 3) := by ring
    have e3 : Complex.I * (2 * (Real.pi : ℂ) / 9) * (-1 - -1) = 0 := by ring
    rw [e1, e2, e3, Complex.exp_zero]
    linear_combination hsum3

/-- Unconditional positive witness: $C_4$ admits instantaneous uniform mixing at $\tau = \pi/4$. -/
theorem hasUniformMixing_four : HasUniformMixing 4 := by
  refine ⟨Real.pi / 4, ?_⟩
  rw [uniformMixing_iff_autocorr (by decide : 3 ≤ 4)]
  intro s hs
  have hexp_pos : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]
    simp
  have hexp_neg : Complex.exp (-(Real.pi / 2 * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, hexp_pos, Complex.inv_I]
  have hexp_pi : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hexp_npi : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
    rw [Complex.exp_neg, hexp_pi, inv_neg, inv_one]
  have hlt : s.val < 4 := s.val_lt
  have hcases : s = 1 ∨ s = 2 ∨ s = 3 := by
    interval_cases h : s.val
    · exact absurd ((ZMod.val_eq_zero s).mp h) hs
    · left; exact ZMod.val_injective 4 (by rw [h]; decide)
    · right; left; exact ZMod.val_injective 4 (by rw [h]; decide)
    · right; right; exact ZMod.val_injective 4 (by rw [h]; decide)
  have hsum_z4 : ∀ f : ZMod 4 → ℂ, (∑ k : ZMod 4, f k) = f 0 + f 1 + f 2 + f 3 := by
    intro f
    rw [← Equiv.sum_comp (ZMod.finEquiv 4).toEquiv, Fin.sum_univ_four]
    rfl
  rcases hcases with rfl | rfl | rfl
  · unfold autocorr
    rw [hsum_z4]
    simp only [zero_add, show (1 : ZMod 4) + 1 = 2 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
      show (3 : ZMod 4) + 1 = 0 by decide, cycleEig_four, ↓reduceIte,
      show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
      show (2 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide]
    push_cast
    have e1 : Complex.I * ((Real.pi : ℂ) / 4) * (2 - 0) = Real.pi / 2 * Complex.I := by ring
    have e2 : Complex.I * ((Real.pi : ℂ) / 4) * (0 - -2) = Real.pi / 2 * Complex.I := by ring
    have e3 : Complex.I * ((Real.pi : ℂ) / 4) * (-2 - 0) = -(Real.pi / 2 * Complex.I) := by ring
    have e4 : Complex.I * ((Real.pi : ℂ) / 4) * (0 - 2) = -(Real.pi / 2 * Complex.I) := by ring
    rw [e1, e2, e3, e4, hexp_pos, hexp_neg]
    ring
  · unfold autocorr
    rw [hsum_z4]
    simp only [zero_add, show (1 : ZMod 4) + 2 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
      show (3 : ZMod 4) + 2 = 1 by decide, cycleEig_four, ↓reduceIte,
      show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
      show (2 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide]
    push_cast
    have e1 : Complex.I * ((Real.pi : ℂ) / 4) * (2 - -2) = Real.pi * Complex.I := by ring
    have e2 : Complex.I * ((Real.pi : ℂ) / 4) * (0 - 0) = 0 := by ring
    have e3 : Complex.I * ((Real.pi : ℂ) / 4) * (-2 - 2) = -(Real.pi * Complex.I) := by ring
    rw [e1, e2, e3, Complex.exp_zero, hexp_pi, hexp_npi]
    ring
  · unfold autocorr
    rw [hsum_z4]
    simp only [zero_add, show (1 : ZMod 4) + 3 = 0 by decide, show (2 : ZMod 4) + 3 = 1 by decide,
      show (3 : ZMod 4) + 3 = 2 by decide, cycleEig_four, ↓reduceIte,
      show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
      show (2 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide]
    push_cast
    have e1 : Complex.I * ((Real.pi : ℂ) / 4) * (2 - 0) = Real.pi / 2 * Complex.I := by ring
    have e2 : Complex.I * ((Real.pi : ℂ) / 4) * (0 - 2) = -(Real.pi / 2 * Complex.I) := by ring
    have e3 : Complex.I * ((Real.pi : ℂ) / 4) * (-2 - 0) = -(Real.pi / 2 * Complex.I) := by ring
    have e4 : Complex.I * ((Real.pi : ℂ) / 4) * (0 - -2) = Real.pi / 2 * Complex.I := by ring
    rw [e1, e2, e3, e4, hexp_pos, hexp_neg]
    ring

end CycleUniformMixing
