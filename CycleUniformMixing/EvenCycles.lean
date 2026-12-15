module

public import CycleUniformMixing.Basic
public import CycleUniformMixing.GelfondSchneider

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic

/-!
# Unconditional Exclusion of All Even Cycles $C_{2m}$ ($m \ge 3$)

Self-contained Lean 4.36 `module` proving **100% unconditionally** (zero Schanuel hypothesis,
zero custom axioms):

> **Theorem (`no_uniform_mixing_even_cycle`)**: For every $m \ge 3$, the even cycle $C_{2m}$
> does not admit instantaneous uniform mixing (`¬ HasUniformMixing (2 * m)`).

Proof outline (following Godsil–Mullin–Roy 2017):
1. Bipartite conjugation symmetry $\overline{u_d} = (-1)^d u_d$ forces $u_d = i^{d \bmod 2} \varepsilon_d / \sqrt{2m}$
   with $\varepsilon_d \in \{\pm 1\}$.
2. Three-row Hadamard divisibility on even vertices $\{0, 2, 4\} \subset \mathbb{Z}/2m\mathbb{Z}$
   forces $4 \mid 2m$, hence $m \ge 4$ is even (unconditionally ruling out $C_6$ and all $C_{4j+2}$).
3. DFT inversion shows all eigenvalues $e^{i\tau \theta_r}$ are algebraic over $\mathbb{Q}$, in
   particular $e^{2i\tau}$ and $e^{2i\tau \cos(\pi/m)}$.
4. For $m \ge 4$, $2\cos(\pi/m) = \zeta_{2m} + \zeta_{2m}^{-1}$ is an algebraic integer strictly
   between $1$ and $2$, hence $\cos(\pi/m) \in \overline{\mathbb{Q}} \setminus \mathbb{Q}$.
5. Applying our unconditional `gelfond_schneider` yields an immediate contradiction.
-/

@[expose] public section

namespace CycleUniformMixing

open Complex BigOperators

private lemma cycleZeta_half_eq_neg_one {m : ℕ} (hm : 0 < m) :
    cycleZeta (2 * m) ^ m = -1 := by
  rw [cycleZeta_pow_nat]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have harg : 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I / ((2 * m : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast
    field_simp [hmC]
  rw [harg, Complex.exp_pi_mul_I]

private lemma cycleEig_even_shift {m : ℕ} (hm : 0 < m) (k : ZMod (2 * m)) :
    letI : NeZero (2 * m) := ⟨by omega⟩
    cycleEig (2 * m) ((m : ZMod (2 * m)) - k).val = -cycleEig (2 * m) k.val := by
  have : NeZero (2 * m) := ⟨by omega⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, cycleEig_eq_zeta_add_inv, cycleEig_eq_zeta_add_inv]
  have hm_val : (m : ZMod (2 * m)).val = m := ZMod.val_natCast_of_lt (by omega)
  have hpow : cycleZeta (2 * m) ^ ((m : ZMod (2 * m)) - k).val = -(cycleZeta (2 * m) ^ k.val)⁻¹ := by
    rw [sub_eq_add_neg, cycleZeta_pow_zmod_add, cycleZeta_pow_zmod_neg, hm_val,
      cycleZeta_half_eq_neg_one hm]
    ring
  rw [hpow, inv_neg, inv_inv]
  ring

private lemma cycleWalk_even_conj {m : ℕ} (hm : 3 ≤ m) (τ : ℝ) (d : ZMod (2 * m)) :
    letI : NeZero (2 * m) := ⟨by omega⟩
    star (cycleWalk (2 * m) τ (finEquivZMod.symm d) (finEquivZMod.symm 0)) =
      ((-1 : ℂ) ^ d.val) * cycleWalk (2 * m) τ (finEquivZMod.symm d) (finEquivZMod.symm 0) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm0 : 0 < m := by omega
  have h2m : 3 ≤ 2 * m := by omega
  rw [cycleWalk_apply_zmod h2m]
  simp only [Equiv.apply_symm_apply, sub_zero]
  rw [star_mul, star_div₀, star_one, star_natCast, star_sum, mul_comm _ (1 / ((2 * m : ℕ) : ℂ)),
    ← mul_assoc, mul_comm ((-1 : ℂ) ^ d.val) (1 / ((2 * m : ℕ) : ℂ)), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  -- Re-index RHS sum by k ↦ (m : ZMod (2*m)) - k
  have hsub_bij : ∀ f : ZMod (2 * m) → ℂ,
      (∑ k : ZMod (2 * m), f k) = ∑ k : ZMod (2 * m), f ((m : ZMod (2 * m)) - k) := by
    intro f
    exact (Equiv.sum_comp (Equiv.subLeft (m : ZMod (2 * m))) f).symm
  conv_rhs => rw [hsub_bij]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, star_cycleZeta_pow_zmod, mul_comm]
  have hstarE :
      star (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig (2 * m) k.val : ℂ))) =
        Complex.exp (Complex.I * (τ : ℂ) * (cycleEig (2 * m) ((m : ZMod (2 * m)) - k).val : ℂ)) := by
    have h1 := star_exp_I_mul_real (τ * cycleEig (2 * m) k.val)
    have h2 : star (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig (2 * m) k.val : ℂ))) =
        Complex.exp (-(Complex.I * (τ : ℂ) * (cycleEig (2 * m) k.val : ℂ))) := by
      simpa [mul_assoc, Complex.ofReal_mul] using h1
    rw [h2, cycleEig_even_shift hm0 k]
    congr 1; push_cast; ring
  have hzeta_shift :
      (-1 : ℂ) ^ d.val * cycleZeta (2 * m) ^ (d * ((m : ZMod (2 * m)) - k)).val =
        cycleZeta (2 * m) ^ (-(d * k)).val := by
    have hm_val : (m : ZMod (2 * m)).val = m := ZMod.val_natCast_of_lt (by omega)
    have hdm : cycleZeta (2 * m) ^ (d * (m : ZMod (2 * m))).val = (-1 : ℂ) ^ d.val := by
      rw [mul_comm d, cycleZeta_pow_zmod_mul, hm_val, cycleZeta_half_eq_neg_one hm0]
    have hsplit : d * ((m : ZMod (2 * m)) - k) = d * (m : ZMod (2 * m)) + (-(d * k)) := by ring
    rw [hsplit, cycleZeta_pow_zmod_add, hdm, ← mul_assoc, ← mul_pow]
    simp
  rw [hstarE, ← hzeta_shift]; ring

private lemma cycleWalk_row_orth {n : ℕ} [NeZero n] (hn : 3 ≤ n) (τ : ℝ) (a b : ZMod n) :
    ∑ x : ZMod n,
      cycleWalk n τ (finEquivZMod.symm (a - x)) (finEquivZMod.symm 0) *
        star (cycleWalk n τ (finEquivZMod.symm (b - x)) (finEquivZMod.symm 0)) =
      if a = b then 1 else 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ x : ZMod n,
      cycleWalk n τ (finEquivZMod.symm (a - x)) (finEquivZMod.symm 0) *
        star (cycleWalk n τ (finEquivZMod.symm (b - x)) (finEquivZMod.symm 0)) =
      (1 / (n : ℂ) ^ 2) *
        ∑ k : ZMod n, ∑ j : ZMod n,
          Complex.exp (Complex.I * (τ : ℂ) * ((cycleEig n k.val : ℂ) - (cycleEig n j.val : ℂ))) *
            cycleZeta n ^ (a * k - b * j).val * cycleZeta n ^ ((j - k) * x).val := by
    intro x
    rw [cycleWalk_apply_zmod hn, cycleWalk_apply_zmod hn]
    simp only [Equiv.apply_symm_apply, sub_zero]
    rw [star_mul, star_div₀, star_one, star_natCast, star_sum]
    have hsq : (1 / (n : ℂ)) * (1 / (n : ℂ)) = 1 / (n : ℂ) ^ 2 := by ring
    calc
      (1 / (n : ℂ) * ∑ k : ZMod n, Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
          cycleZeta n ^ ((a - x) * k).val) *
        ((∑ j : ZMod n, star (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ)) *
          cycleZeta n ^ ((b - x) * j).val)) * (1 / (n : ℂ)))
        = (1 / (n : ℂ) ^ 2) *
            ∑ k : ZMod n, ∑ j : ZMod n,
              (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
                cycleZeta n ^ ((a - x) * k).val) *
              star (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ)) *
                cycleZeta n ^ ((b - x) * j).val) := by
          rw [← hsq, ← Finset.sum_mul_sum]; ring
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [star_mul, star_cycleZeta_pow_zmod]
          have hstarE : star (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ))) =
              Complex.exp (-(Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ))) := by
            simpa [mul_assoc, Complex.ofReal_mul] using star_exp_I_mul_real (τ * cycleEig n j.val)
          rw [hstarE]
          have hexp :
              Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
                Complex.exp (-(Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ))) =
              Complex.exp (Complex.I * (τ : ℂ) * ((cycleEig n k.val : ℂ) - (cycleEig n j.val : ℂ))) := by
            rw [← Complex.exp_add]; congr 1; ring
          have hzeta :
              cycleZeta n ^ ((a - x) * k).val * cycleZeta n ^ (-((b - x) * j)).val =
                cycleZeta n ^ (a * k - b * j).val * cycleZeta n ^ ((j - k) * x).val := by
            rw [← cycleZeta_pow_zmod_add, ← cycleZeta_pow_zmod_add]
            congr 2; ring
          calc
            Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
                cycleZeta n ^ ((a - x) * k).val *
                (cycleZeta n ^ (-((b - x) * j)).val *
                  Complex.exp (-(Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ))))
              = (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
                  Complex.exp (-(Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ)))) *
                (cycleZeta n ^ ((a - x) * k).val * cycleZeta n ^ (-((b - x) * j)).val) := by ring
            _ = _ := by rw [hexp, hzeta, ← mul_assoc]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap :
      ∑ k : ZMod n, ∑ x : ZMod n, ∑ j : ZMod n,
          Complex.exp (Complex.I * (τ : ℂ) * ((cycleEig n k.val : ℂ) - (cycleEig n j.val : ℂ))) *
            cycleZeta n ^ (a * k - b * j).val * cycleZeta n ^ ((j - k) * x).val =
      ∑ k : ZMod n, ∑ j : ZMod n,
          Complex.exp (Complex.I * (τ : ℂ) * ((cycleEig n k.val : ℂ) - (cycleEig n j.val : ℂ))) *
            cycleZeta n ^ (a * k - b * j).val * ∑ x : ZMod n, cycleZeta n ^ ((j - k) * x).val := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [hswap]
  have hcollapse :
      ∑ k : ZMod n, ∑ j : ZMod n,
          Complex.exp (Complex.I * (τ : ℂ) * ((cycleEig n k.val : ℂ) - (cycleEig n j.val : ℂ))) *
            cycleZeta n ^ (a * k - b * j).val * ∑ x : ZMod n, cycleZeta n ^ ((j - k) * x).val =
      (n : ℂ) * ∑ k : ZMod n, cycleZeta n ^ ((a - b) * k).val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [sub_self, sum_cycleZeta_pow_zmod]
      simp only [↓reduceIte, sub_self, mul_zero, Complex.exp_zero, one_mul]
      have : a * k - b * k = (a - b) * k := by ring
      rw [this, mul_comm]
    · intro j _ hjk
      rw [sum_cycleZeta_pow_zmod]
      simp only [sub_ne_zero.mpr hjk, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hcollapse, sum_cycleZeta_pow_zmod]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, ↓reduceIte]
    field_simp [hnC]
  · simp only [hab, sub_ne_zero.mpr hab, ↓reduceIte, mul_zero]

private lemma dft_inversion_eig {n : ℕ} [NeZero n] (hn : 3 ≤ n) (τ : ℝ) (r : ZMod n) :
    Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n r.val : ℂ)) =
      ∑ d : ZMod n,
        cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0) * cycleZeta n ^ (-(r * d)).val := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 :
      ∑ d : ZMod n,
        cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0) * cycleZeta n ^ (-(r * d)).val =
      (1 / (n : ℂ)) * ∑ k : ZMod n,
        Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
          ∑ d : ZMod n, cycleZeta n ^ ((k - r) * d).val := by
    calc
      ∑ d : ZMod n,
          cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0) * cycleZeta n ^ (-(r * d)).val
        = ∑ d : ZMod n,
            ((1 / (n : ℂ)) * ∑ k : ZMod n,
              Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) * cycleZeta n ^ (d * k).val) *
              cycleZeta n ^ (-(r * d)).val := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [cycleWalk_apply_zmod hn]
          simp
      _ = (1 / (n : ℂ)) * ∑ d : ZMod n, ∑ k : ZMod n,
            Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
              cycleZeta n ^ ((k - r) * d).val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [mul_assoc]; congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, ← cycleZeta_pow_zmod_add]
          have hring : d * k + -(r * d) = (k - r) * d := by ring
          rw [hring]
      _ = _ := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  rw [h1]
  rw [Finset.sum_eq_single r]
  · rw [sub_self, sum_cycleZeta_pow_zmod]
    simp only [↓reduceIte]
    field_simp [hnC]
  · intro k _ hkr
    rw [sum_cycleZeta_pow_zmod]
    simp only [sub_ne_zero.mpr hkr, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma zmod_even_parity_sub {m : ℕ} (hm : 0 < m) (a b : ZMod (2 * m))
    (ha : Even a.val) : Even (a - b).val ↔ Even b.val := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have h2dvd : 2 ∣ 2 * m := dvd_mul_right 2 m
  have hmod2 : ∀ x : ZMod (2 * m), Even x.val ↔ (ZMod.castHom h2dvd (ZMod 2) x = 0) := by
    intro x
    have hx : ZMod.castHom h2dvd (ZMod 2) x = (x.val : ZMod 2) := by
      have : ((x.val : ℕ) : ZMod (2 * m)) = x := ZMod.natCast_zmod_val x
      conv_lhs => rw [← this]
      rw [map_natCast]
    rw [hx, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  rw [hmod2, hmod2, map_sub, (hmod2 a).mp ha, zero_sub, neg_eq_zero]

private lemma isAlgebraic_of_isIntegral_rat {x : ℂ} (hx : IsIntegral ℚ x) : IsAlgebraic ℚ x :=
  isAlgebraic_iff_isIntegral.mpr hx

/-- **Unconditional Exclusion of All Even Cycles $C_{2m}$ ($m \ge 3$)**:
Zero Schanuel dependency, zero custom axioms. -/
theorem no_uniform_mixing_even_cycle {m : ℕ} (hm : 3 ≤ m) : ¬ HasUniformMixing (2 * m) := by
  intro ⟨τ, hmix⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm0 : 0 < m := by omega
  have h2m3 : 3 ≤ 2 * m := by omega
  have hτ_ne : τ ≠ 0 := uniformMixing_time_ne_zero (by omega) hmix
  let u : ZMod (2 * m) → ℂ := fun d =>
    cycleWalk (2 * m) τ (finEquivZMod.symm d) (finEquivZMod.symm 0)
  let s : ℝ := Real.sqrt ((2 * m : ℕ) : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hs_sq : s ^ 2 = ((2 * m : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  -- Step E1: Extract sign function ε : ZMod (2*m) → ℤ with ε d ∈ {1, -1}
  have hex_eps : ∀ d : ZMod (2 * m), ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      u d = (if Even d.val then (1 : ℂ) else Complex.I) * (e : ℂ) / (s : ℂ) := by
    intro d
    have hnorm_sq : ‖u d‖ ^ 2 = 1 / ((2 * m : ℕ) : ℝ) := hmix _ _
    have hconj := cycleWalk_even_conj hm τ d
    by_cases hev : Even d.val
    · have h1 : star (u d) = u d := by
        have hpow : (-1 : ℂ) ^ d.val = 1 := hev.neg_one_pow
        simpa [u, hpow] using hconj
      have him0 : (u d).im = 0 := by
        have := congrArg Complex.im h1
        simp only [star_def, Complex.conj_im] at this
        linarith
      have hre_sq : ((u d).re) ^ 2 = (1 / s) ^ 2 := by
        have hnsq : ‖u d‖ ^ 2 = (u d).re ^ 2 + (u d).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hnsq, him0, zero_pow two_ne_zero, add_zero] at hnorm_sq
        rw [hnorm_sq, div_pow, one_pow, hs_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre_sq with hpos | hneg
      · refine ⟨1, Or.inl rfl, ?_⟩
        simp only [hev, ↓reduceIte, Int.cast_one, mul_one]
        apply Complex.ext <;> simp [hpos, him0]
      · refine ⟨-1, Or.inr rfl, ?_⟩
        simp only [hev, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
        apply Complex.ext <;> simp [hneg, him0, neg_div]
    · have hodd : Odd d.val := Nat.not_even_iff_odd.mp hev
      have h1 : star (u d) = -(u d) := by
        have hpow : (-1 : ℂ) ^ d.val = -1 := hodd.neg_one_pow
        simpa [u, hpow] using hconj
      have hre0 : (u d).re = 0 := by
        have := congrArg Complex.re h1
        simp only [star_def, Complex.conj_re, Complex.neg_re] at this
        linarith
      have him_sq : ((u d).im) ^ 2 = (1 / s) ^ 2 := by
        have hnsq : ‖u d‖ ^ 2 = (u d).re ^ 2 + (u d).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hnsq, hre0, zero_pow two_ne_zero, zero_add] at hnorm_sq
        rw [hnorm_sq, div_pow, one_pow, hs_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with hpos | hneg
      · refine ⟨1, Or.inl rfl, ?_⟩
        simp only [hev, ↓reduceIte, Int.cast_one, mul_one]
        apply Complex.ext
        · simp [hre0, Complex.div_ofReal_re]
        · simp [hpos, Complex.div_ofReal_im]
      · refine ⟨-1, Or.inr rfl, ?_⟩
        simp only [hev, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
        apply Complex.ext
        · simp [hre0, Complex.div_ofReal_re]
        · simp [hneg, Complex.div_ofReal_im, neg_div]
  choose ε hε_pm hε_eq using hex_eps
  -- Step E2: Three-row Hadamard 4-divisibility proves 4 ∣ 2 * m, hence m ≥ 4!
  have horth_even : ∀ a b : ZMod (2 * m), Even a.val → Even b.val → a ≠ b →
      ∑ x : ZMod (2 * m), ε (a - x) * ε (b - x) = 0 := by
    intro a b ha hb hab
    have horth := cycleWalk_row_orth h2m3 τ a b
    simp only [hab, ↓reduceIte] at horth
    have hprod_eq : ∀ x : ZMod (2 * m),
        u (a - x) * star (u (b - x)) = ((ε (a - x) * ε (b - x) : ℤ) : ℂ) / ((2 * m : ℕ) : ℂ) := by
      intro x
      rw [hε_eq (a - x), hε_eq (b - x)]
      have hpar : Even (a - x).val ↔ Even (b - x).val := by
        rw [zmod_even_parity_sub hm0 a x ha, zmod_even_parity_sub hm0 b x hb]
      have hphase :
          (if Even (a - x).val then (1 : ℂ) else Complex.I) *
            star (if Even (b - x).val then (1 : ℂ) else Complex.I) = 1 := by
        by_cases hx : Even (a - x).val
        · have hx' : Even (b - x).val := hpar.mp hx
          simp [hx, hx']
        · have hx' : ¬ Even (b - x).val := fun h => hx (hpar.mpr h)
          simp [hx, hx']
      have hss : (s : ℂ) * (s : ℂ) = ((2 * m : ℕ) : ℂ) := by
        exact_mod_cast (by rw [← sq, hs_sq] : s * s = ((2 * m : ℕ) : ℝ))
      have hstar_s : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
      rw [star_div₀, star_mul, hstar_s, star_intCast]
      calc
        (if Even (a - x).val then (1 : ℂ) else Complex.I) * (ε (a - x) : ℂ) / (s : ℂ) *
            ((ε (b - x) : ℂ) * star (if Even (b - x).val then (1 : ℂ) else Complex.I) / (s : ℂ))
          = ((if Even (a - x).val then (1 : ℂ) else Complex.I) *
              star (if Even (b - x).val then (1 : ℂ) else Complex.I)) *
            ((ε (a - x) : ℂ) * (ε (b - x) : ℂ)) / ((s : ℂ) * (s : ℂ)) := by ring
        _ = ((ε (a - x) * ε (b - x) : ℤ) : ℂ) / ((2 * m : ℕ) : ℂ) := by
            rw [hphase, one_mul, hss]; push_cast; rfl
    have hsumC : ((∑ x : ZMod (2 * m), ε (a - x) * ε (b - x) : ℤ) : ℂ) / ((2 * m : ℕ) : ℂ) = 0 := by
      rw [Int.cast_sum, Finset.sum_div]
      have horth' : ∑ x : ZMod (2 * m), u (a - x) * star (u (b - x)) = 0 := horth
      simp_rw [hprod_eq] at horth'
      exact horth'
    have h2mC : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp hsumC).resolve_right h2mC)
  have h4dvd : (4 : ℤ) ∣ (2 * m : ℤ) := by
    let a0 : ZMod (2 * m) := 0
    let a2 : ZMod (2 * m) := (2 : ℕ)
    let a4 : ZMod (2 * m) := (4 : ℕ)
    have ha0 : Even a0.val := by simp [a0]
    have ha2 : Even a2.val := by
      have : a2.val = 2 := ZMod.val_natCast_of_lt (by omega)
      rw [this]; decide
    have ha4 : Even a4.val := by
      have : a4.val = 4 := ZMod.val_natCast_of_lt (by omega)
      rw [this]; decide
    have hne02 : a0 ≠ a2 := by
      intro h; have := congrArg ZMod.val h
      rw [show a0.val = 0 by simp [a0], ZMod.val_natCast_of_lt (by omega)] at this; omega
    have hne04 : a0 ≠ a4 := by
      intro h; have := congrArg ZMod.val h
      rw [show a0.val = 0 by simp [a0], ZMod.val_natCast_of_lt (by omega)] at this; omega
    have hne24 : a2 ≠ a4 := by
      intro h; have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this; omega
    have ho02 := horth_even a0 a2 ha0 ha2 hne02
    have ho04 := horth_even a0 a4 ha0 ha4 hne04
    have ho24 := horth_even a2 a4 ha2 ha4 hne24
    have hterm4 : ∀ x : ZMod (2 * m),
        (4 : ℤ) ∣ (1 + ε (a0 - x) * ε (a2 - x)) * (1 + ε (a0 - x) * ε (a4 - x)) := by
      intro x
      rcases hε_pm (a0 - x) with h0 | h0 <;>
      rcases hε_pm (a2 - x) with h2 | h2 <;>
      rcases hε_pm (a4 - x) with h4 | h4 <;>
      simp [h0, h2, h4]
    have hsum4 : (4 : ℤ) ∣ ∑ x : ZMod (2 * m),
        (1 + ε (a0 - x) * ε (a2 - x)) * (1 + ε (a0 - x) * ε (a4 - x)) :=
      Finset.dvd_sum fun x _ => hterm4 x
    have hexpand :
        ∑ x : ZMod (2 * m), (1 + ε (a0 - x) * ε (a2 - x)) * (1 + ε (a0 - x) * ε (a4 - x)) =
          (2 * m : ℤ) := by
      have hrew : ∀ x : ZMod (2 * m),
          (1 + ε (a0 - x) * ε (a2 - x)) * (1 + ε (a0 - x) * ε (a4 - x)) =
            1 + ε (a0 - x) * ε (a2 - x) + ε (a0 - x) * ε (a4 - x) + ε (a2 - x) * ε (a4 - x) := by
        intro x
        have hsq : ε (a0 - x) * ε (a0 - x) = 1 := by
          rcases hε_pm (a0 - x) with h | h <;> simp [h]
        linear_combination ε (a2 - x) * ε (a4 - x) * hsq
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ho02, ho04, ho24]
      simp [ZMod.card]
    rwa [hexpand] at hsum4
  have hm4 : 4 ≤ m := by
    rcases h4dvd with ⟨k, hk⟩
    omega
  -- Step E3: Algebraicity of e^{2iτ} and e^{2iτ cos(π/m)}
  have hs_intQ : IsIntegral ℚ (s : ℂ) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ((2 * m : ℕ) : ℚ), Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    change Polynomial.aeval (s : ℂ) (Polynomial.X ^ 2 - Polynomial.C ((2 * m : ℕ) : ℚ)) = 0
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
    have : (s : ℂ) ^ 2 = ((2 * m : ℕ) : ℂ) := by exact_mod_cast hs_sq
    rw [this, sub_self]
  have hI_intQ : IsIntegral ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact (Polynomial.monic_X_pow 2).add_of_left (by simp)
    · simp [Complex.I_sq]
  have hζ_intQ : IsIntegral ℚ (cycleZeta (2 * m)) := by
    refine ⟨Polynomial.X ^ (2 * m) - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [(cycleZeta_isPrimitiveRoot (by omega : 2 * m ≠ 0)).pow_eq_one]
  have hinv_s_intQ : IsIntegral ℚ ((s : ℂ)⁻¹) := by
    have hinv_eq : (s : ℂ)⁻¹ = (((2 * m : ℕ) : ℚ)⁻¹ : ℂ) * (s : ℂ) := by
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hss : (s : ℂ) ^ 2 = ((2 * m : ℕ) : ℂ) := by exact_mod_cast hs_sq
      field_simp [hsne]
      rw [hss]; push_cast; ring
    rw [hinv_eq]
    simpa [eq_ratCast] using (isIntegral_algebraMap (x := ((2 * m : ℕ) : ℚ)⁻¹)).mul hs_intQ
  have heig_alg : ∀ r : ZMod (2 * m),
      IsAlgebraic ℚ (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig (2 * m) r.val : ℂ))) := by
    intro r
    apply isAlgebraic_of_isIntegral_rat
    rw [dft_inversion_eig h2m3 τ r]
    refine IsIntegral.sum _ fun d _ => ?_
    change IsIntegral ℚ (u d * cycleZeta (2 * m) ^ (-(r * d)).val)
    rw [hε_eq d, div_eq_mul_inv]
    have hph : IsIntegral ℚ (if Even d.val then (1 : ℂ) else Complex.I) := by
      split_ifs
      · exact isIntegral_one
      · exact hI_intQ
    exact (((hph.mul (isIntegral_intCast _)).mul hinv_s_intQ).mul (hζ_intQ.pow _))
  -- Step E4: Apply Gelfond–Schneider to z = 2iτ and β = cos(π/m)!
  let z : ℂ := 2 * Complex.I * (τ : ℂ)
  let β : ℂ := (Real.cos (Real.pi / (m : ℝ)) : ℂ)
  have hz_ne : z ≠ 0 := by
    dsimp only [z]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ_ne)
  have h2β_eq : 2 * β = cycleZeta (2 * m) + (cycleZeta (2 * m))⁻¹ := by
    have h1 := cycleEig_eq_zeta_add_inv (2 * m) 1
    rw [pow_one] at h1
    rw [← h1]
    have harg : 2 * Real.pi * (1 : ℕ) / ((2 * m : ℕ) : ℝ) = Real.pi / (m : ℝ) := by
      push_cast; field_simp
    dsimp only [β, cycleEig]
    rw [harg]
    push_cast; rfl
  have h2β_intZ : IsIntegral ℤ (2 * β) := by
    rw [h2β_eq]
    have hζZ : IsIntegral ℤ (cycleZeta (2 * m)) := by
      refine ⟨Polynomial.X ^ (2 * m) - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
      simp [(cycleZeta_isPrimitiveRoot (by omega : 2 * m ≠ 0)).pow_eq_one]
    have hinv_eq : (cycleZeta (2 * m))⁻¹ = cycleZeta (2 * m) ^ (2 * m - 1) :=
      (eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ, Nat.sub_add_cancel (by omega),
          (cycleZeta_isPrimitiveRoot (by omega : 2 * m ≠ 0)).pow_eq_one])).symm
    rw [hinv_eq]
    exact hζZ.add (hζZ.pow _)
  have hβ_alg : IsAlgebraic ℚ β := by
    apply isAlgebraic_of_isIntegral_rat
    have h1 : β = ((1 / 2 : ℚ) : ℂ) * (2 * β) := by push_cast; ring
    rw [h1]
    simpa [eq_ratCast] using (isIntegral_algebraMap (x := (1 / 2 : ℚ))).mul (h2β_intZ.tower_top)
  have hβ_irr : ∀ q : ℚ, (q : ℂ) ≠ β := by
    intro q hq
    -- 2 * q is a rational algebraic integer, hence an integer!
    have h2q_int : IsIntegral ℤ (2 * q) := by
      obtain ⟨P, hPmon, hProot⟩ := h2β_intZ
      refine ⟨P, hPmon, ?_⟩
      have hProot' : Polynomial.aeval (2 * β) P = 0 := hProot
      have hC : Polynomial.aeval ((2 * q : ℚ) : ℂ) P = 0 := by
        simpa [hq, Rat.cast_mul, Rat.cast_ofNat] using hProot'
      have hmap : ((Polynomial.aeval (2 * q) P : ℚ) : ℂ) = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hC
      exact Rat.cast_eq_zero.mp hmap
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2q_int
    have hk_real : (k : ℝ) = 2 * Real.cos (Real.pi / (m : ℝ)) := by
      have h1 : ((k : ℤ) : ℂ) = 2 * β := by
        have h2 : ((k : ℤ) : ℚ) = 2 * q := by simpa using hk
        have h3 : (((k : ℤ) : ℚ) : ℂ) = ((2 * q : ℚ) : ℂ) := congrArg (Rat.cast (K := ℂ)) h2
        simpa [hq] using h3
      exact Complex.ofReal_injective (by simpa [β] using h1)
    -- Yet for m ≥ 4, 0 < π / m < π / 3, so 1 < 2 * cos(π/m) < 2!
    have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hpos_ang : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos (by linarith)
    have hlt_pi3 : Real.pi / (m : ℝ) < Real.pi / 3 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    have hcos_gt : 1 / 2 < Real.cos (Real.pi / (m : ℝ)) := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨hpos_ang.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt_pi3
    have hcos_lt : Real.cos (Real.pi / (m : ℝ)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hpos_ang.le, by linarith [Real.pi_pos]⟩ hpos_ang
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by linarith
    have hk_lt2 : (k : ℝ) < (2 : ℝ) := by linarith
    have hk1 : (1 : ℤ) < k := by exact_mod_cast hk_gt1
    have hk2 : k < (2 : ℤ) := by exact_mod_cast hk_lt2
    omega
  have hexp1 : IsAlgebraic ℚ (Complex.exp z) := by
    have h0 := heig_alg 0
    have heq : Complex.I * (τ : ℂ) * (cycleEig (2 * m) (0 : ZMod (2 * m)).val : ℂ) = z := by
      simp only [ZMod.val_zero, cycleEig, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
        mul_one, Complex.ofReal_ofNat, z]
      ring
    rwa [heq] at h0
  have hexp2 : IsAlgebraic ℚ (Complex.exp (β * z)) := by
    have h1 := heig_alg 1
    have hval1 : (1 : ZMod (2 * m)).val = 1 := ZMod.val_one'' (by omega)
    have heq : Complex.I * (τ : ℂ) * (cycleEig (2 * m) (1 : ZMod (2 * m)).val : ℂ) = β * z := by
      rw [hval1]
      dsimp only [β, z, cycleEig]
      have harg : 2 * Real.pi * (1 : ℕ) / ((2 * m : ℕ) : ℝ) = Real.pi / (m : ℝ) := by
        push_cast; field_simp
      rw [harg]
      push_cast; ring
    rwa [heq] at h1
  exact gelfond_schneider hz_ne hβ_alg hβ_irr hexp1 hexp2

end CycleUniformMixing
