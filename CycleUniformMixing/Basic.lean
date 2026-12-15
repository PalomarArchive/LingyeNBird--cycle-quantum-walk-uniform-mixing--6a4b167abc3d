module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Cycle Graph Continuous-Time Quantum Walk and Autocorrelation Equivalence

Self-contained Lean 4.36 `module` defining:
* The cycle graph adjacency matrix `cycleAdj n` on `Fin n`;
* The continuous-time quantum walk `cycleWalk n τ = NormedSpace.exp ((I * τ) • cycleAdj n)`;
* Instantaneous uniform mixing `HasUniformMixing n`;
* `SchanuelConjecture`, definitionally identical to `OAI.NumberTheory.Transcendence.schanuel`;
* Exact DFT diagonalization of `cycleWalk n τ` in terms of `cycleZeta n = exp (2πi/n)` and
  eigenvalues `cycleEig n k = 2 cos (2πk/n)`;
* Exact equivalence between uniform mixing at time `τ` and vanishing of all nonzero cyclic
  autocorrelations `autocorr n τ s = ∑ k, exp (i τ (θ_k - θ_{k+s})) = 0`.
-/

@[expose] public section

namespace CycleUniformMixing

open Complex Matrix BigOperators

/-- Adjacency matrix of the cycle graph $C_n$ on vertex set `Fin n`. -/
def cycleAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun u v => if (u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val then 1 else 0

/-- Continuous-time quantum walk transition matrix $U_n(\tau) = \exp(i\tau A_n)$ on $C_n$. -/
noncomputable def cycleWalk (n : ℕ) (τ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp ((Complex.I * (τ : ℂ)) • cycleAdj n)

/-- Instantaneous uniform mixing on the cycle graph $C_n$. -/
def HasUniformMixing (n : ℕ) : Prop :=
  ∃ τ : ℝ, ∀ u v : Fin n, ‖cycleWalk n τ u v‖ ^ 2 = (1 : ℝ) / (n : ℝ)

/-- Schanuel's Conjecture, matching `OAI.NumberTheory.Transcendence.schanuel` verbatim. -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Standard primitive $n$-th root of unity $\zeta_n = e^{2\pi i / n}$. -/
noncomputable def cycleZeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- Eigenvalue $\theta_k = 2 \cos(2\pi k / n)$ of the cycle graph $C_n$. -/
noncomputable def cycleEig (n : ℕ) (k : ℕ) : ℝ :=
  2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))

/-- Cyclic autocorrelation $R_s(\tau) = \sum_{k=0}^{n-1} e^{i\tau(\theta_k - \theta_{k+s})}$. -/
noncomputable def autocorr (n : ℕ) [NeZero n] (τ : ℝ) (s : ZMod n) : ℂ :=
  ∑ k : ZMod n,
    Complex.exp (Complex.I * (τ : ℂ) * ((cycleEig n k.val : ℂ) - (cycleEig n (k + s).val : ℂ)))

lemma cycleZeta_isPrimitiveRoot {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (cycleZeta n) n := by
  simpa [cycleZeta] using Complex.isPrimitiveRoot_exp n hn

lemma cycleZeta_pow_nat (n k : ℕ) :
    cycleZeta n ^ k = Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / (n : ℂ)) := by
  rw [cycleZeta, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma cycleZeta_pow_mod {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    cycleZeta n ^ (k % n) = cycleZeta n ^ k := by
  have h1 : cycleZeta n ^ n = 1 := (cycleZeta_isPrimitiveRoot hn).pow_eq_one
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, h1, one_pow, one_mul]

lemma cycleZeta_pow_eq_of_modEq {n : ℕ} (hn : n ≠ 0) {a b : ℕ} (h : a ≡ b [MOD n]) :
    cycleZeta n ^ a = cycleZeta n ^ b := by
  rw [← cycleZeta_pow_mod hn a, ← cycleZeta_pow_mod hn b, h]

lemma cycleZeta_pow_zmod_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    cycleZeta n ^ (a + b).val = cycleZeta n ^ a.val * cycleZeta n ^ b.val := by
  rw [← pow_add]
  apply cycleZeta_pow_eq_of_modEq (NeZero.ne n)
  rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]

lemma cycleZeta_pow_zmod_neg {n : ℕ} [NeZero n] (a : ZMod n) :
    cycleZeta n ^ (-a).val = (cycleZeta n ^ a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cycleZeta_pow_zmod_add, neg_add_cancel, ZMod.val_zero, pow_zero]

lemma star_cycleZeta_pow (n k : ℕ) :
    star (cycleZeta n ^ k) = (cycleZeta n ^ k)⁻¹ := by
  rw [cycleZeta_pow_nat, star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

lemma star_cycleZeta_pow_zmod {n : ℕ} [NeZero n] (a : ZMod n) :
    star (cycleZeta n ^ a.val) = cycleZeta n ^ (-a).val := by
  rw [star_cycleZeta_pow, cycleZeta_pow_zmod_neg]

lemma cycleZeta_pow_zmod_mul {n : ℕ} [NeZero n] (a b : ZMod n) :
    cycleZeta n ^ (a * b).val = (cycleZeta n ^ a.val) ^ b.val := by
  rw [← pow_mul]
  apply cycleZeta_pow_eq_of_modEq (NeZero.ne n)
  rw [Nat.ModEq, ZMod.val_mul, Nat.mod_mod]

lemma sum_cycleZeta_pow_zmod {n : ℕ} [NeZero n] (a : ZMod n) :
    (∑ k : ZMod n, cycleZeta n ^ (a * k).val) = if a = 0 then (n : ℂ) else 0 := by
  have hprim := cycleZeta_isPrimitiveRoot (NeZero.ne n)
  by_cases ha : a = 0
  · subst ha
    simp
  · simp only [ha, ↓reduceIte]
    have hneq : cycleZeta n ^ a.val ≠ 1 := by
      intro h1
      have hdvd : n ∣ a.val := hprim.dvd_of_pow_eq_one a.val h1
      have hlt : a.val < n := a.val_lt
      have hz : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact ha ((ZMod.val_eq_zero a).mp hz)
    have hmul : (cycleZeta n ^ a.val - 1) * (∑ k : ZMod n, cycleZeta n ^ (a * k).val) = 0 := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hshift :
          ∑ k : ZMod n, cycleZeta n ^ a.val * cycleZeta n ^ (a * k).val =
          ∑ k : ZMod n, cycleZeta n ^ (a * (k + 1)).val := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_add, mul_one, cycleZeta_pow_zmod_add, mul_comm]
      rw [hshift]
      have hbij :
          ∑ k : ZMod n, cycleZeta n ^ (a * (k + 1)).val =
          ∑ k : ZMod n, cycleZeta n ^ (a * k).val :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun k => cycleZeta n ^ (a * k).val)
      rw [hbij, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hneq)

lemma cycleEig_eq_zeta_add_inv (n k : ℕ) :
    (cycleEig n k : ℂ) = cycleZeta n ^ k + (cycleZeta n ^ k)⁻¹ := by
  rw [cycleEig, cycleZeta_pow_nat, ← Complex.exp_neg]
  push_cast
  rw [Complex.cos]
  have h1 : (2 * (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) * Complex.I =
      2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I / (n : ℂ) := by ring
  have h2 : -(2 * (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) * Complex.I =
      -(2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I / (n : ℂ)) := by ring
  rw [h1, h2]
  ring

lemma cycleEig_mod {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    cycleEig n (k % n) = cycleEig n k := by
  have hc : (cycleEig n (k % n) : ℂ) = (cycleEig n k : ℂ) := by
    rw [cycleEig_eq_zeta_add_inv, cycleEig_eq_zeta_add_inv, cycleZeta_pow_mod hn k]
  exact Complex.ofReal_injective hc

lemma cycleEig_zmod_neg {n : ℕ} [NeZero n] (k : ZMod n) :
    cycleEig n (-k).val = cycleEig n k.val := by
  have hc : (cycleEig n (-k).val : ℂ) = (cycleEig n k.val : ℂ) := by
    rw [cycleEig_eq_zeta_add_inv, cycleEig_eq_zeta_add_inv, cycleZeta_pow_zmod_neg, inv_inv,
      add_comm]
  exact Complex.ofReal_injective hc

/-- Equivalence `Fin n ≃ ZMod n` for `n > 0`, preserving `.val`. -/
def finEquivZMod {n : ℕ} [NeZero n] : Fin n ≃ ZMod n :=
  (ZMod.finEquiv n).toEquiv

@[simp]
lemma finEquivZMod_val {n : ℕ} [NeZero n] (u : Fin n) :
    (finEquivZMod u).val = u.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

@[simp]
lemma finEquivZMod_symm_val {n : ℕ} [NeZero n] (u : ZMod n) :
    (finEquivZMod.symm u).val = u.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

/-- The unitary discrete Fourier transform matrix on `Fin n`. -/
noncomputable def dftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun u k => (1 / (Real.sqrt (n : ℝ) : ℂ)) * cycleZeta n ^ (u.val * k.val)

lemma dftMatrix_mul_conjTranspose {n : ℕ} (hn : 0 < n) :
    dftMatrix n * (dftMatrix n)ᴴ = 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dftMatrix]
  have hsqrt_sq : (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  calc
    ∑ k : Fin n,
        (1 / (Real.sqrt (n : ℝ) : ℂ) * cycleZeta n ^ (u.val * k.val)) *
          star (1 / (Real.sqrt (n : ℝ) : ℂ) * cycleZeta n ^ (v.val * k.val))
      = (1 / (n : ℂ)) * ∑ k : ZMod n, cycleZeta n ^ ((finEquivZMod u - finEquivZMod v) * k).val := by
        rw [Finset.mul_sum]
        rw [← Equiv.sum_comp finEquivZMod.symm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hstarR : star (1 / (Real.sqrt (n : ℝ) : ℂ)) = 1 / (Real.sqrt (n : ℝ) : ℂ) := by
          simp
        rw [star_mul, hstarR, star_cycleZeta_pow]
        have hpow1 : cycleZeta n ^ (u.val * (finEquivZMod.symm k).val) =
            cycleZeta n ^ (finEquivZMod u * k).val := by
          apply cycleZeta_pow_eq_of_modEq (NeZero.ne n)
          rw [Nat.ModEq, ZMod.val_mul, finEquivZMod_val, finEquivZMod_symm_val, Nat.mod_mod]
        have hpow2 : cycleZeta n ^ (v.val * (finEquivZMod.symm k).val) =
            cycleZeta n ^ (finEquivZMod v * k).val := by
          apply cycleZeta_pow_eq_of_modEq (NeZero.ne n)
          rw [Nat.ModEq, ZMod.val_mul, finEquivZMod_val, finEquivZMod_symm_val, Nat.mod_mod]
        rw [hpow1, hpow2, ← cycleZeta_pow_zmod_neg]
        have hprod :
            cycleZeta n ^ (finEquivZMod u * k).val * cycleZeta n ^ (-(finEquivZMod v * k)).val =
            cycleZeta n ^ ((finEquivZMod u - finEquivZMod v) * k).val := by
          rw [← cycleZeta_pow_zmod_add, sub_mul, sub_eq_add_neg]
        have hfrac : (1 / (Real.sqrt (n : ℝ) : ℂ)) * (1 / (Real.sqrt (n : ℝ) : ℂ)) =
            1 / (n : ℂ) := by
          rw [one_div_mul_one_div, hsqrt_sq]
        calc
          1 / (Real.sqrt (n : ℝ) : ℂ) * cycleZeta n ^ (finEquivZMod u * k).val *
              (cycleZeta n ^ (-(finEquivZMod v * k)).val * (1 / (Real.sqrt (n : ℝ) : ℂ)))
            = (1 / (Real.sqrt (n : ℝ) : ℂ) * (1 / (Real.sqrt (n : ℝ) : ℂ))) *
                (cycleZeta n ^ (finEquivZMod u * k).val *
                  cycleZeta n ^ (-(finEquivZMod v * k)).val) := by ring
          _ = 1 / (n : ℂ) * cycleZeta n ^ ((finEquivZMod u - finEquivZMod v) * k).val := by
                rw [hfrac, hprod]
    _ = (1 / (n : ℂ)) * (if finEquivZMod u - finEquivZMod v = 0 then (n : ℂ) else 0) := by
        rw [sum_cycleZeta_pow_zmod]
    _ = if u = v then 1 else 0 := by
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        by_cases huv : u = v
        · subst huv
          simp [hnC]
        · have hne : finEquivZMod u - finEquivZMod v ≠ 0 := by
            intro hsub
            exact huv (finEquivZMod.injective (sub_eq_zero.mp hsub))
          simp [huv, hne]

lemma dftMatrix_transpose (n : ℕ) : (dftMatrix n)ᵀ = dftMatrix n := by
  ext u k
  simp [dftMatrix, mul_comm]

lemma dftMatrix_conjTranspose_mul {n : ℕ} (hn : 0 < n) :
    (dftMatrix n)ᴴ * dftMatrix n = 1 := by
  have h1 : ((dftMatrix n)ᴴ)ᵀ = (dftMatrix n)ᴴ := by
    ext u k
    simp [Matrix.conjTranspose_apply, dftMatrix, mul_comm]
  have h2 := congrArg Matrix.transpose (dftMatrix_mul_conjTranspose hn)
  rw [Matrix.transpose_mul, h1, dftMatrix_transpose, Matrix.transpose_one] at h2
  exact h2

lemma dftMatrix_isUnit {n : ℕ} (hn : 0 < n) : IsUnit (dftMatrix n) :=
  isUnit_iff_exists.mpr ⟨(dftMatrix n)ᴴ, dftMatrix_mul_conjTranspose hn, dftMatrix_conjTranspose_mul hn⟩

lemma dftMatrix_inv {n : ℕ} (hn : 0 < n) : (dftMatrix n)⁻¹ = (dftMatrix n)ᴴ := by
  have hmul := dftMatrix_mul_conjTranspose hn
  have hdet : IsUnit (dftMatrix n).det := (Matrix.isUnit_iff_isUnit_det _).mp (dftMatrix_isUnit hn)
  calc
    (dftMatrix n)⁻¹ = (dftMatrix n)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (dftMatrix n)⁻¹ * (dftMatrix n * (dftMatrix n)ᴴ) := by rw [hmul]
    _ = ((dftMatrix n)⁻¹ * dftMatrix n) * (dftMatrix n)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (dftMatrix n)ᴴ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

lemma cycleAdj_eq_zmod {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u v : Fin n) :
    cycleAdj n u v =
      if finEquivZMod v - finEquivZMod u = 1 ∨ finEquivZMod v - finEquivZMod u = -1
      then 1 else 0 := by
  unfold cycleAdj
  congr 1
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h1 | h2
    · left
      have : finEquivZMod u + 1 = finEquivZMod v := by
        apply ZMod.val_injective n
        rw [ZMod.val_add, finEquivZMod_val, finEquivZMod_val, ZMod.val_one'' (by omega)]
        exact h1
      linear_combination -this
    · right
      have : finEquivZMod v + 1 = finEquivZMod u := by
        apply ZMod.val_injective n
        rw [ZMod.val_add, finEquivZMod_val, finEquivZMod_val, ZMod.val_one'' (by omega)]
        exact h2
      linear_combination this
  · rcases h with h1 | h2
    · left
      have : finEquivZMod u + 1 = finEquivZMod v := by linear_combination -h1
      have hv := congrArg ZMod.val this
      rw [ZMod.val_add, finEquivZMod_val, finEquivZMod_val, ZMod.val_one'' (by omega)] at hv
      exact hv
    · right
      have : finEquivZMod v + 1 = finEquivZMod u := by linear_combination h2
      have hu := congrArg ZMod.val this
      rw [ZMod.val_add, finEquivZMod_val, finEquivZMod_val, ZMod.val_one'' (by omega)] at hu
      exact hu

lemma cycleAdj_mul_dft {n : ℕ} (hn : 3 ≤ n) :
    cycleAdj n * dftMatrix n = dftMatrix n * Matrix.diagonal (fun k : Fin n => (cycleEig n k.val : ℂ)) := by
  have : NeZero n := ⟨by omega⟩
  ext u k
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply]
  have h1ne : (1 : ZMod n) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod n) = 0 := by linear_combination h
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  let v1 : Fin n := finEquivZMod.symm (finEquivZMod u + 1)
  let v2 : Fin n := finEquivZMod.symm (finEquivZMod u - 1)
  have hv12 : v1 ≠ v2 := by
    intro heq
    have := congrArg finEquivZMod heq
    simp only [v1, v2, Equiv.apply_symm_apply] at this
    exact h1ne (by linear_combination this)
  have hsum :
      ∑ v : Fin n, cycleAdj n u v * dftMatrix n v k = dftMatrix n v1 k + dftMatrix n v2 k := by
    have hsub : ({v1, v2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hv12]
      have ha1 : cycleAdj n u v1 = 1 := by
        rw [cycleAdj_eq_zmod hn]
        simp only [v1, Equiv.apply_symm_apply, add_sub_cancel_left, true_or, ↓reduceIte]
      have ha2 : cycleAdj n u v2 = 1 := by
        rw [cycleAdj_eq_zmod hn]
        simp only [v2, Equiv.apply_symm_apply, sub_sub_cancel_left, or_true, ↓reduceIte]
      rw [ha1, ha2, one_mul, one_mul]
    · intro v _ hv
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      have hnot : ¬ (finEquivZMod v - finEquivZMod u = 1 ∨ finEquivZMod v - finEquivZMod u = -1) := by
        rintro (h | h)
        · apply hv.1
          apply finEquivZMod.injective
          simp only [v1, Equiv.apply_symm_apply]
          linear_combination h
        · apply hv.2
          apply finEquivZMod.injective
          simp only [v2, Equiv.apply_symm_apply]
          linear_combination h
      have ha : cycleAdj n u v = 0 := by
        rw [cycleAdj_eq_zmod hn]
        simp [hnot]
      rw [ha, zero_mul]
  rw [hsum]
  simp only [dftMatrix]
  rw [cycleEig_eq_zeta_add_inv]
  have hp1 : cycleZeta n ^ (v1.val * k.val) =
      cycleZeta n ^ (u.val * k.val) * cycleZeta n ^ k.val := by
    rw [← pow_add]
    apply cycleZeta_pow_eq_of_modEq (NeZero.ne n)
    have hmod : v1.val ≡ u.val + 1 [MOD n] := by
      rw [Nat.ModEq, finEquivZMod_symm_val, ZMod.val_add, finEquivZMod_val,
        ZMod.val_one'' (by omega), Nat.mod_mod]
    simpa [add_mul, one_mul] using hmod.mul_right k.val
  have hp2 : cycleZeta n ^ (v2.val * k.val) =
      cycleZeta n ^ (u.val * k.val) * (cycleZeta n ^ k.val)⁻¹ := by
    have hmul : cycleZeta n ^ (v2.val * k.val) * cycleZeta n ^ k.val =
        cycleZeta n ^ (u.val * k.val) := by
      rw [← pow_add]
      apply cycleZeta_pow_eq_of_modEq (NeZero.ne n)
      have hmod : v2.val + 1 ≡ u.val [MOD n] := by
        have h' : finEquivZMod v2 + 1 = finEquivZMod u := by
          simp [v2]
        have hv := congrArg ZMod.val h'
        rw [ZMod.val_add, finEquivZMod_val, finEquivZMod_val, ZMod.val_one'' (by omega)] at hv
        rw [Nat.ModEq, hv, Nat.mod_eq_of_lt u.isLt]
      simpa [add_mul, one_mul] using hmod.mul_right k.val
    have hne : cycleZeta n ^ k.val ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hmul' := congrArg (· * (cycleZeta n ^ k.val)⁻¹) hmul
    simpa [mul_assoc, mul_inv_cancel₀ hne] using hmul'
  rw [hp1, hp2]
  ring

lemma cycleAdj_eq_dft_conj {n : ℕ} (hn : 3 ≤ n) :
    cycleAdj n =
      dftMatrix n * Matrix.diagonal (fun k : Fin n => (cycleEig n k.val : ℂ)) * (dftMatrix n)⁻¹ := by
  have hmul := cycleAdj_mul_dft hn
  have hunit := dftMatrix_isUnit (by omega : 0 < n)
  calc
    cycleAdj n = cycleAdj n * (dftMatrix n * (dftMatrix n)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.mul_one]
    _ = (cycleAdj n * dftMatrix n) * (dftMatrix n)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = dftMatrix n * Matrix.diagonal (fun k : Fin n => (cycleEig n k.val : ℂ)) * (dftMatrix n)⁻¹ := by
      rw [hmul]

/-- Exact spectral / DFT formula for the continuous-time quantum walk on $C_n$ ($n \ge 3$). -/
theorem cycleWalk_apply {n : ℕ} (hn : 3 ≤ n) (τ : ℝ) (u v : Fin n) :
    cycleWalk n τ u v =
      (1 / (n : ℂ)) *
        ∑ k : Fin n,
          Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
            cycleZeta n ^ (u.val * k.val) * (cycleZeta n ^ (v.val * k.val))⁻¹ := by
  have hn0 : 0 < n := by omega
  have hunit := dftMatrix_isUnit hn0
  have hsmul :
      (Complex.I * (τ : ℂ)) • cycleAdj n =
        dftMatrix n *
          Matrix.diagonal (fun k : Fin n => Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
          (dftMatrix n)⁻¹ := by
    rw [cycleAdj_eq_dft_conj hn, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hexp :
      cycleWalk n τ =
        dftMatrix n *
          Matrix.diagonal (fun k : Fin n => Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ))) *
          (dftMatrix n)ᴴ := by
    rw [cycleWalk, hsmul, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, dftMatrix_inv hn0]
    congr 2
    congr 1
    funext k
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin n => ℂ) k)
      (continuous_apply k) _
  rw [hexp, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, dftMatrix]
  have hsqrt_sq : (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hstarR : star (1 / (Real.sqrt (n : ℝ) : ℂ)) = 1 / (Real.sqrt (n : ℝ) : ℂ) := by simp
  rw [star_mul, hstarR, star_cycleZeta_pow]
  have hfrac : (1 / (Real.sqrt (n : ℝ) : ℂ)) * (1 / (Real.sqrt (n : ℝ) : ℂ)) = 1 / (n : ℂ) := by
    rw [one_div_mul_one_div, hsqrt_sq]
  calc
    1 / (Real.sqrt (n : ℝ) : ℂ) * cycleZeta n ^ (u.val * k.val) *
        Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
        ((cycleZeta n ^ (v.val * k.val))⁻¹ * (1 / (Real.sqrt (n : ℝ) : ℂ)))
      = (1 / (Real.sqrt (n : ℝ) : ℂ) * (1 / (Real.sqrt (n : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
            cycleZeta n ^ (u.val * k.val) * (cycleZeta n ^ (v.val * k.val))⁻¹) := by ring
    _ = 1 / (n : ℂ) *
          (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
            cycleZeta n ^ (u.val * k.val) * (cycleZeta n ^ (v.val * k.val))⁻¹) := by
      rw [hfrac]

/-- `ZMod n`-indexed spectral formula for `cycleWalk n τ`. -/
theorem cycleWalk_apply_zmod {n : ℕ} [NeZero n] (hn : 3 ≤ n) (τ : ℝ) (u v : Fin n) :
    cycleWalk n τ u v =
      (1 / (n : ℂ)) *
        ∑ k : ZMod n,
          Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
            cycleZeta n ^ ((finEquivZMod u - finEquivZMod v) * k).val := by
  rw [cycleWalk_apply hn τ u v]
  congr 1
  rw [← Equiv.sum_comp finEquivZMod.symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [finEquivZMod_symm_val]
  have hpow1 : cycleZeta n ^ (u.val * k.val) = cycleZeta n ^ (finEquivZMod u * k).val := by
    apply cycleZeta_pow_eq_of_modEq (NeZero.ne n)
    rw [Nat.ModEq, ZMod.val_mul, finEquivZMod_val, Nat.mod_mod]
  have hpow2 : cycleZeta n ^ (v.val * k.val) = cycleZeta n ^ (finEquivZMod v * k).val := by
    apply cycleZeta_pow_eq_of_modEq (NeZero.ne n)
    rw [Nat.ModEq, ZMod.val_mul, finEquivZMod_val, Nat.mod_mod]
  rw [mul_assoc, hpow1, hpow2, ← cycleZeta_pow_zmod_neg, ← cycleZeta_pow_zmod_add,
    sub_mul, sub_eq_add_neg]

lemma star_exp_I_mul_real (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-(Complex.I * (x : ℂ))) := by
  rw [star_def, ← Complex.exp_conj]
  simp

lemma norm_sq_cycleWalk_eq_autocorr {n : ℕ} [NeZero n] (hn : 3 ≤ n) (τ : ℝ) (d : ZMod n) :
    ((‖cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0)‖ ^ 2 : ℝ) : ℂ) =
      (1 / ((n : ℂ) ^ 2)) * ∑ s : ZMod n, cycleZeta n ^ (-(s * d)).val * autocorr n τ s := by
  have hnorm :
      ((‖cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0)‖ ^ 2 : ℝ) : ℂ) =
        cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0) *
          star (cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0)) := by
    rw [star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm, cycleWalk_apply_zmod hn]
  simp only [Equiv.apply_symm_apply, sub_zero]
  rw [star_mul, star_div₀, star_one, star_natCast, star_sum]
  have hmul :
      (1 / (n : ℂ) * ∑ k : ZMod n,
          Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
            cycleZeta n ^ (d * k).val) *
      ((∑ j : ZMod n,
          star (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ)) *
            cycleZeta n ^ (d * j).val)) * (1 / (n : ℂ)))
      = (1 / (n : ℂ) ^ 2) *
          ∑ k : ZMod n, ∑ j : ZMod n,
            Complex.exp (Complex.I * (τ : ℂ) * ((cycleEig n k.val : ℂ) - (cycleEig n j.val : ℂ))) *
              cycleZeta n ^ (d * (k - j)).val := by
    have hsq : (1 / (n : ℂ)) * (1 / (n : ℂ)) = 1 / (n : ℂ) ^ 2 := by ring
    calc
      (1 / (n : ℂ) * ∑ k : ZMod n,
          Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
            cycleZeta n ^ (d * k).val) *
      ((∑ j : ZMod n,
          star (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ)) *
            cycleZeta n ^ (d * j).val)) * (1 / (n : ℂ)))
        = (1 / (n : ℂ) * (1 / (n : ℂ))) *
            ((∑ k : ZMod n,
                Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
                  cycleZeta n ^ (d * k).val) *
             (∑ j : ZMod n,
                star (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ)) *
                  cycleZeta n ^ (d * j).val))) := by ring
      _ = (1 / (n : ℂ) ^ 2) *
            ∑ k : ZMod n, ∑ j : ZMod n,
              (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
                cycleZeta n ^ (d * k).val) *
              star (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ)) *
                cycleZeta n ^ (d * j).val) := by
          rw [hsq, Finset.sum_mul_sum]
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [star_mul, star_cycleZeta_pow_zmod]
          have hstarE :
              star (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ))) =
                Complex.exp (-(Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ))) := by
            have := star_exp_I_mul_real (τ * cycleEig n j.val)
            simpa [mul_assoc, Complex.ofReal_mul] using this
          rw [hstarE]
          have hexp :
              Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
                Complex.exp (-(Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ))) =
              Complex.exp (Complex.I * (τ : ℂ) * ((cycleEig n k.val : ℂ) - (cycleEig n j.val : ℂ))) := by
            rw [← Complex.exp_add]
            congr 1
            ring
          have hzeta :
              cycleZeta n ^ (d * k).val * cycleZeta n ^ (-(d * j)).val =
                cycleZeta n ^ (d * (k - j)).val := by
            rw [← cycleZeta_pow_zmod_add]
            congr 2
            ring
          calc
            Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
                cycleZeta n ^ (d * k).val *
                (cycleZeta n ^ (-(d * j)).val *
                  Complex.exp (-(Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ))))
              = (Complex.exp (Complex.I * (τ : ℂ) * (cycleEig n k.val : ℂ)) *
                  Complex.exp (-(Complex.I * (τ : ℂ) * (cycleEig n j.val : ℂ)))) *
                (cycleZeta n ^ (d * k).val * cycleZeta n ^ (-(d * j)).val) := by ring
            _ = _ := by rw [hexp, hzeta]
  rw [hmul]
  congr 1
  have hreindex :
      ∑ k : ZMod n, ∑ j : ZMod n,
          Complex.exp (Complex.I * (τ : ℂ) * ((cycleEig n k.val : ℂ) - (cycleEig n j.val : ℂ))) *
            cycleZeta n ^ (d * (k - j)).val
      = ∑ k : ZMod n, ∑ s : ZMod n,
          Complex.exp (Complex.I * (τ : ℂ) * ((cycleEig n k.val : ℂ) - (cycleEig n (k + s).val : ℂ))) *
            cycleZeta n ^ (-(s * d)).val := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft k)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Equiv.coe_addLeft]
    congr 3
    ring
  rw [hreindex, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [autocorr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma autocorr_zero (n : ℕ) [NeZero n] (τ : ℝ) : autocorr n τ 0 = (n : ℂ) := by
  simp [autocorr, ZMod.card]

/-- Exact equivalence between uniform mixing on $C_n$ ($n \ge 3$) at time $\tau$ and vanishing of
all nonzero cyclic autocorrelations $R_s(\tau) = 0$ ($s \neq 0$). -/
theorem uniformMixing_iff_autocorr {n : ℕ} [NeZero n] (hn : 3 ≤ n) (τ : ℝ) :
    (∀ u v : Fin n, ‖cycleWalk n τ u v‖ ^ 2 = (1 : ℝ) / (n : ℝ)) ↔
      ∀ s : ZMod n, s ≠ 0 → autocorr n τ s = 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hmix s hs
    have hsum :
        ∑ d : ZMod n,
          ((‖cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0)‖ ^ 2 : ℝ) : ℂ) *
            cycleZeta n ^ (s * d).val
        = (1 / (n : ℂ)) * autocorr n τ s := by
      have h1 :
          ∑ d : ZMod n,
            ((‖cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0)‖ ^ 2 : ℝ) : ℂ) *
              cycleZeta n ^ (s * d).val
          = (1 / (n : ℂ) ^ 2) *
              ∑ r : ZMod n, autocorr n τ r * ∑ d : ZMod n, cycleZeta n ^ ((s - r) * d).val := by
        calc
          ∑ d : ZMod n,
              ((‖cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0)‖ ^ 2 : ℝ) : ℂ) *
                cycleZeta n ^ (s * d).val
            = ∑ d : ZMod n,
                ((1 / (n : ℂ) ^ 2) * ∑ r : ZMod n, cycleZeta n ^ (-(r * d)).val * autocorr n τ r) *
                  cycleZeta n ^ (s * d).val := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [norm_sq_cycleWalk_eq_autocorr hn τ d]
          _ = (1 / (n : ℂ) ^ 2) *
                ∑ d : ZMod n, ∑ r : ZMod n,
                  autocorr n τ r * cycleZeta n ^ ((s - r) * d).val := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [mul_assoc]
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hzeta :
                  cycleZeta n ^ (-(r * d)).val * cycleZeta n ^ (s * d).val =
                    cycleZeta n ^ ((s - r) * d).val := by
                rw [← cycleZeta_pow_zmod_add]
                congr 2
                ring
              calc
                cycleZeta n ^ (-(r * d)).val * autocorr n τ r * cycleZeta n ^ (s * d).val
                  = autocorr n τ r * (cycleZeta n ^ (-(r * d)).val * cycleZeta n ^ (s * d).val) := by
                    ring
                _ = autocorr n τ r * cycleZeta n ^ ((s - r) * d).val := by rw [hzeta]
          _ = (1 / (n : ℂ) ^ 2) *
                ∑ r : ZMod n, autocorr n τ r * ∑ d : ZMod n, cycleZeta n ^ ((s - r) * d).val := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      rw [h1]
      have hinner :
          ∑ r : ZMod n, autocorr n τ r * ∑ d : ZMod n, cycleZeta n ^ ((s - r) * d).val =
            autocorr n τ s * (n : ℂ) := by
        rw [Finset.sum_eq_single s]
        · rw [sub_self, sum_cycleZeta_pow_zmod]
          simp
        · intro r _ hrs
          rw [sum_cycleZeta_pow_zmod]
          simp [sub_ne_zero.mpr hrs.symm]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [hinner]
      field_simp [hnC]
    have hlhs :
        ∑ d : ZMod n,
          ((‖cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0)‖ ^ 2 : ℝ) : ℂ) *
            cycleZeta n ^ (s * d).val = 0 := by
      have hconst :
          ∑ d : ZMod n,
            ((‖cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0)‖ ^ 2 : ℝ) : ℂ) *
              cycleZeta n ^ (s * d).val
          = (1 / (n : ℂ)) * ∑ d : ZMod n, cycleZeta n ^ (s * d).val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hmix]
        push_cast
        rfl
      rw [hconst, sum_cycleZeta_pow_zmod]
      simp [hs]
    rw [hlhs] at hsum
    have hmul0 : (1 / (n : ℂ)) * autocorr n τ s = 0 := hsum.symm
    exact (mul_eq_zero.mp hmul0).resolve_left (by simp [hnC])
  · intro hauto u v
    let d : ZMod n := finEquivZMod u - finEquivZMod v
    have hcirc :
        cycleWalk n τ u v = cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0) := by
      rw [cycleWalk_apply_zmod hn, cycleWalk_apply_zmod hn]
      simp [d]
    rw [hcirc]
    have hC : ((‖cycleWalk n τ (finEquivZMod.symm d) (finEquivZMod.symm 0)‖ ^ 2 : ℝ) : ℂ) =
        ((1 / (n : ℝ) : ℝ) : ℂ) := by
      rw [norm_sq_cycleWalk_eq_autocorr hn τ d]
      rw [Finset.sum_eq_single (0 : ZMod n)]
      · rw [zero_mul, neg_zero, ZMod.val_zero, pow_zero, one_mul, autocorr_zero]
        push_cast
        field_simp [hnC]
      · intro s _ hs
        rw [hauto s hs, mul_zero]
      · intro h; exact absurd (Finset.mem_univ 0) h
    exact Complex.ofReal_injective hC

/-- Any uniform mixing time on $C_n$ ($n \ge 2$) is necessarily nonzero. -/
theorem uniformMixing_time_ne_zero {n : ℕ} (hn : 2 ≤ n) {τ : ℝ}
    (hmix : ∀ u v : Fin n, ‖cycleWalk n τ u v‖ ^ 2 = (1 : ℝ) / (n : ℝ)) : τ ≠ 0 := by
  intro hτ
  subst hτ
  have h0 : cycleWalk n 0 = 1 := by
    simp [cycleWalk, NormedSpace.exp_zero]
  let z0 : Fin n := ⟨0, by omega⟩
  have heq := hmix z0 z0
  rw [h0, Matrix.one_apply_eq] at heq
  simp only [norm_one, one_pow] at heq
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmul : (n : ℝ) = 1 := by
    have := congrArg (fun x => x * (n : ℝ)) heq
    simp only [one_mul] at this
    rwa [div_mul_cancel₀ _ hpos.ne'] at this
  linarith

end CycleUniformMixing
