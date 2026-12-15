module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# Self-Contained Derivative-Free Proof of the Gelfond–Schneider Theorem

Unconditional Lean 4.36 `module` proving the Waldschmidt / Schneider formulation of the
Gelfond–Schneider theorem (Hilbert's 7th problem):

> **Theorem (`gelfond_schneider`)**: Let $z \in \mathbb{C} \setminus \{0\}$ and $\beta \in \mathbb{C}$
> be algebraic over $\mathbb{Q}$ and irrational ($\forall q : \mathbb{Q},\; (q : \mathbb{C}) \neq \beta$).
> Then $e^z$ and $e^{\beta z}$ cannot both be algebraic over $\mathbb{Q}$.
-/

@[expose] public section

namespace CycleUniformMixing

open Complex Polynomial IntermediateField BigOperators

/-! ### Step 1: Integer Siegel's Lemma (Pigeonhole Principle) -/

private lemma siegel_lemma_int {m H : ℕ} (hm : 0 < m) (hH : 0 < H)
    (A : Fin m → Fin (2 * m) → ℤ)
    (hA : ∀ i j, |A i j| ≤ (H : ℤ)) :
    ∃ c : Fin (2 * m) → ℤ,
      (∃ j, c j ≠ 0) ∧
      (∀ j, |c j| ≤ (4 * m * H : ℤ)) ∧
      (∀ i, ∑ j : Fin (2 * m), A i j * c j = 0) := by
  let B : ℕ := 4 * m * H
  let M : ℤ := (2 * m * H * B : ℤ)
  let box : Finset ℤ := Finset.Icc (-M) M
  let f : (Fin (2 * m) → Fin (B + 1)) → (Fin m → {z : ℤ // z ∈ box}) := fun x i =>
    ⟨∑ j : Fin (2 * m), A i j * (x j : ℤ), by
      rw [Finset.mem_Icc]
      have habs : |∑ j : Fin (2 * m), A i j * (x j : ℤ)| ≤ M := by
        calc
          |∑ j : Fin (2 * m), A i j * (x j : ℤ)|
            ≤ ∑ j : Fin (2 * m), |A i j * (x j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin (2 * m), |A i j| * |(x j : ℤ)| := by
              refine Finset.sum_congr rfl fun j _ => abs_mul _ _
          _ ≤ ∑ _j : Fin (2 * m), (H : ℤ) * (B : ℤ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hxj0 : (0 : ℤ) ≤ (x j : ℤ) := Nat.cast_nonneg _
              have hxjB : |(x j : ℤ)| ≤ (B : ℤ) := by
                rw [abs_of_nonneg hxj0]
                exact_mod_cast Nat.le_of_lt_succ (x j).isLt
              exact mul_le_mul (hA i j) hxjB (abs_nonneg _) (Nat.cast_nonneg H)
          _ = (2 * m : ℕ) * ((H : ℤ) * (B : ℤ)) := by simp
          _ = M := by dsimp only [M]; push_cast; ring
      exact abs_le.mp habs⟩
  have hcard_box : Fintype.card {z : ℤ // z ∈ box} = 4 * m * H * B + 1 := by
    rw [Fintype.card_coe]
    dsimp only [box]
    rw [Int.card_Icc]
    have heq : M + 1 - -M = ((4 * m * H * B + 1 : ℕ) : ℤ) := by
      dsimp only [M]; push_cast; ring
    rw [heq, Int.toNat_natCast]
  have hlt_card : Fintype.card (Fin m → {z : ℤ // z ∈ box}) <
      Fintype.card (Fin (2 * m) → Fin (B + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, hcard_box]
    rw [pow_mul]
    apply Nat.pow_lt_pow_left _ (Nat.ne_of_gt hm)
    have hBpos : 0 < B := by dsimp only [B]; positivity
    dsimp only [B]
    nlinarith
  obtain ⟨x, y, hxy_ne, hfx_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  refine ⟨fun j => (x j : ℤ) - (y j : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hxy_ne
    funext j
    apply Fin.ext
    have := sub_eq_zero.mp (hall j)
    exact_mod_cast this
  · intro j
    have hx : (0 : ℤ) ≤ (x j : ℤ) ∧ (x j : ℤ) ≤ (B : ℤ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (x j).isLt⟩
    have hy : (0 : ℤ) ≤ (y j : ℤ) ∧ (y j : ℤ) ≤ (B : ℤ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (y j).isLt⟩
    rw [abs_le]
    dsimp only [B] at hx hy
    push_cast at hx hy ⊢
    constructor <;> linarith
  · intro i
    have hi : (f x i).val = (f y i).val := congrArg (fun g => (g i).val) hfx_eq
    dsimp only [f] at hi
    calc
      ∑ j : Fin (2 * m), A i j * ((x j : ℤ) - (y j : ℤ))
        = ∑ j : Fin (2 * m), (A i j * (x j : ℤ) - A i j * (y j : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ => mul_sub _ _ _
      _ = (∑ j : Fin (2 * m), A i j * (x j : ℤ)) - (∑ j : Fin (2 * m), A i j * (y j : ℤ)) := by
          rw [Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hi

/-! ### Step 2: Algebraic Integer Scaling & Power Expansion -/

private lemma exists_pos_nat_mul_isIntegral {α : ℂ} (hα : IsAlgebraic ℚ α) :
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : ℂ) * α) := by
  obtain ⟨P, hP_ne, hP_root⟩ := hα
  let Dden : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hDden_pos : 0 < Dden := Finset.prod_pos fun i _ => (P.coeff i).pos
  let Q : ℤ[X] := ∑ i ∈ P.support,
    Polynomial.monomial i ((Dden : ℤ) / ((P.coeff i).den : ℤ) * (P.coeff i).num)
  have hQ_map : Q.map (Int.castRingHom ℚ) = Polynomial.C (Dden : ℚ) * P := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp only [Q]
    rw [show (∑ i ∈ P.support,
        Polynomial.monomial i ((Dden : ℤ) / ((P.coeff i).den : ℤ) * (P.coeff i).num)).coeff n =
      Polynomial.lcoeff ℤ n (∑ i ∈ P.support,
        Polynomial.monomial i ((Dden : ℤ) / ((P.coeff i).den : ℤ) * (P.coeff i).num)) from rfl,
      map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Int.coe_castRingHom]
    split_ifs with hn
    · have hdvd : (P.coeff n).den ∣ Dden := Finset.dvd_prod_of_mem _ hn
      have hdvdZ : ((P.coeff n).den : ℤ) ∣ (Dden : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
      have hden_ne : ((P.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff n).den_nz
      have hdiv : (((Dden : ℤ) / ((P.coeff n).den : ℤ) : ℤ) : ℚ) = (Dden : ℚ) / ((P.coeff n).den : ℚ) := by
        rcases hdvdZ with ⟨k, hk⟩
        rw [hk, Int.mul_ediv_cancel_left k (Int.natCast_ne_zero.mpr (P.coeff n).den_nz)]
        have hkQ : (Dden : ℚ) = ((P.coeff n).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
        rw [hkQ, mul_div_cancel_left₀ _ hden_ne]
      rw [Int.cast_mul, hdiv]
      have hq : P.coeff n = ((P.coeff n).num : ℚ) / ((P.coeff n).den : ℚ) := (Rat.num_div_den _).symm
      conv_rhs => rw [hq]
      field_simp [hden_ne]
    · have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      simp [h0]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hQ_map
    have hC_ne : (Polynomial.C (Dden : ℚ) : ℚ[X]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDden_pos))
    exact mul_ne_zero hC_ne hP_ne hQ_map.symm
  have hQ_root : Polynomial.aeval α Q = 0 := by
    have h1 : Polynomial.aeval α (Q.map (Int.castRingHom ℚ)) = 0 := by
      rw [hQ_map, map_mul, hP_root, mul_zero]
    have hhom : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ :=
      RingHom.ext_int _ _
    rw [Polynomial.aeval_def, ← hhom, ← Polynomial.eval₂_map]
    exact h1
  let d : ℕ := Q.natDegree
  let lc : ℤ := Q.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  have hlc_int : IsIntegral ℤ ((lc : ℂ) * α) := by
    by_cases hd0 : d = 0
    · exfalso
      have hQeq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : Q.coeff 0 ≠ 0 := by
        intro h0; apply hQ_ne; rw [hQeq, h0, map_zero]
      rw [hQeq, Polynomial.aeval_C] at hQ_root
      exact hc0 (Int.cast_eq_zero.mp hQ_root)
    · let R : ℤ[X] := Polynomial.X ^ d +
        ∑ i ∈ Finset.range d, Polynomial.monomial i (Q.coeff i * lc ^ (d - 1 - i))
      refine ⟨R, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff]
        have hdeg_sum : (∑ i ∈ Finset.range d, Polynomial.monomial i (Q.coeff i * lc ^ (d - 1 - i))).natDegree < d := by
          refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_lt]
          refine ⟨Nat.pos_of_ne_zero hd0, fun i hi => ?_⟩
          exact lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) (Finset.mem_range.mp hi)
        have hdegR : R.natDegree = d := by
          dsimp only [R]
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hdeg_sum),
            Polynomial.natDegree_X_pow]
        rw [hdegR]
        dsimp only [R]
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self]
        rw [show (∑ i ∈ Finset.range d,
            Polynomial.monomial i (Q.coeff i * lc ^ (d - 1 - i))).coeff d =
          Polynomial.lcoeff ℤ d (∑ i ∈ Finset.range d,
            Polynomial.monomial i (Q.coeff i * lc ^ (d - 1 - i))) from rfl, map_sum]
        have hsum0 : ∑ i ∈ Finset.range d,
            Polynomial.lcoeff ℤ d (Polynomial.monomial i (Q.coeff i * lc ^ (d - 1 - i))) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hi)).symm
        rw [hsum0, add_zero]
      · have hQ_expand : (Polynomial.aeval α Q : ℂ) =
            (lc : ℂ) * α ^ d + ∑ i ∈ Finset.range d, (Q.coeff i : ℂ) * α ^ i := by
          rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
          congr 1
          · simp only [Algebra.smul_def, eq_intCast]
            rfl
          · refine Finset.sum_congr rfl fun i _ => by simp only [Algebra.smul_def, eq_intCast]
        have hR_eval : Polynomial.aeval ((lc : ℂ) * α) R =
            (lc : ℂ) ^ (d - 1) * (Polynomial.aeval α Q) := by
          dsimp only [R]
          rw [map_add, map_pow, Polynomial.aeval_X, map_sum, hQ_expand, mul_add, Finset.mul_sum]
          congr 1
          · rw [mul_pow, ← mul_assoc, ← pow_succ]
            congr 2
            exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)).symm
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i < d := Finset.mem_range.mp hi
            rw [Polynomial.aeval_monomial, mul_pow]
            simp only [eq_intCast, Int.cast_mul, Int.cast_pow]
            have hexp : d - 1 - i + i = d - 1 := Nat.sub_add_cancel (by omega)
            calc
              (Q.coeff i : ℂ) * (lc : ℂ) ^ (d - 1 - i) * ((lc : ℂ) ^ i * α ^ i)
                = ((lc : ℂ) ^ (d - 1 - i) * (lc : ℂ) ^ i) * ((Q.coeff i : ℂ) * α ^ i) := by ring
              _ = (lc : ℂ) ^ (d - 1) * ((Q.coeff i : ℂ) * α ^ i) := by rw [← pow_add, hexp]
        change Polynomial.aeval ((lc : ℂ) * α) R = 0
        rw [hR_eval, hQ_root, mul_zero]
  refine ⟨lc.natAbs, Int.natAbs_pos.mpr hlc_ne, ?_⟩
  rcases Int.natAbs_eq lc with hpos | hneg
  · have hcast : ((lc.natAbs : ℕ) : ℂ) = (lc : ℂ) := by
      rw [← Int.cast_natCast, hpos.symm]
    rw [hcast]; exact hlc_int
  · have hcast : ((lc.natAbs : ℕ) : ℂ) = -(lc : ℂ) := by
      have h1 : ((lc.natAbs : ℕ) : ℤ) = -lc := by omega
      rw [← Int.cast_natCast, h1, Int.cast_neg]
    rw [hcast, neg_mul]
    exact hlc_int.neg

private lemma integral_pow_expand {x : ℂ} (hx : IsIntegral ℤ x) :
    ∃ (q H : ℕ), 0 < q ∧ 1 ≤ H ∧
      ∀ r : ℕ, ∃ u : Fin q → ℤ,
        x ^ r = ∑ i : Fin q, (u i : ℂ) * x ^ i.val ∧
        ∑ i : Fin q, (u i).natAbs ≤ H ^ r := by
  obtain ⟨P, hP_mon, hP_root⟩ := hx
  let q : ℕ := P.natDegree
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon hq0
    rw [hP1, Polynomial.eval₂_one] at hP_root
    exact one_ne_zero hP_root
  let H : ℕ := 1 + ∑ i : Fin q, (P.coeff i.val).natAbs
  have hH1 : 1 ≤ H := Nat.le_add_right 1 _
  have hxq : x ^ q = ∑ i : Fin q, (-(P.coeff i.val) : ℂ) * x ^ i.val := by
    have hev : (Polynomial.aeval x P : ℂ) = 0 := hP_root
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ] at hev
    have hlc : P.coeff q = 1 := hP_mon.coeff_natDegree
    rw [hlc] at hev
    simp only [Algebra.smul_def, eq_intCast, Int.cast_one, one_mul] at hev
    have h1 : x ^ q = - ∑ i ∈ Finset.range q, (P.coeff i : ℂ) * x ^ i :=
      eq_neg_of_add_eq_zero_right hev
    rw [h1, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨q, H, hq_pos, hH1, ?_⟩
  intro r
  induction r with
  | zero =>
    refine ⟨fun i => if i.val = 0 then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_eq_single ⟨0, hq_pos⟩]
      · simp
      · intro i _ hi
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single ⟨0, hq_pos⟩]
      · simp
      · intro i _ hi
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
    obtain ⟨u, hu_eq, hu_bd⟩ := ih
    let last : Fin q := ⟨q - 1, Nat.sub_lt hq_pos zero_lt_one⟩
    let u' : Fin q → ℤ := fun i =>
      (if h : 0 < i.val then u ⟨i.val - 1, by omega⟩ else 0) + u last * (-(P.coeff i.val))
    refine ⟨u', ?_, ?_⟩
    · have hpow : x ^ (k + 1) = x ^ k * x := pow_succ x k
      rw [hpow, hu_eq, Finset.sum_mul]
      have hsplit :
          ∑ i : Fin q, (u i : ℂ) * x ^ i.val * x =
            (∑ i : Fin q, (if h : 0 < i.val then (u ⟨i.val - 1, by omega⟩ : ℂ) else 0) * x ^ i.val) +
            (u last : ℂ) * x ^ q := by
        have h1 :
            ∑ i : Fin q, (u i : ℂ) * x ^ i.val * x =
              (∑ i ∈ Finset.univ.erase last, (u i : ℂ) * x ^ (i.val + 1)) +
              (u last : ℂ) * x ^ q := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
          · rw [mul_assoc, ← pow_succ]
            have : last.val + 1 = q := Nat.sub_add_cancel hq_pos
            rw [this]
        rw [h1]
        congr 1
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hq_pos⟩ : Fin q))]
        simp only [lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
        refine Finset.sum_bij (fun i _ => ⟨i.val - 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_erase] at hi ⊢
          have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi.1 (Fin.ext h))
          refine ⟨?_, Finset.mem_univ _⟩
          intro heq
          have hv : i.val - 1 = q - 1 := congrArg Fin.val heq
          have := i.isLt
          omega
        · intro i₁ hi₁ i₂ hi₂ heq
          have hi₁0 : 0 < i₁.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hi₁).1 (Fin.ext h))
          have hi₂0 : 0 < i₂.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hi₂).1 (Fin.ext h))
          have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro j hj
          have hj_ne : j ≠ last := (Finset.mem_erase.mp hj).1
          have hj_lt : j.val + 1 < q := by
            have := j.isLt
            by_contra hge
            exact hj_ne (Fin.ext (by dsimp only [last]; omega))
          refine ⟨⟨j.val + 1, hj_lt⟩, ?_, Fin.ext (by simp)⟩
          rw [Finset.mem_erase]
          exact ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
        · intro i hi
          have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h))
          simp only [hi0, ↓reduceDIte, Nat.sub_add_cancel hi0]
      rw [hsplit, hxq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [u']
      split_ifs <;> push_cast <;> ring
    · have htri : ∑ i : Fin q, (u' i).natAbs ≤
          (∑ i : Fin q, (if h : 0 < i.val then (u ⟨i.val - 1, by omega⟩).natAbs else 0)) +
          (u last).natAbs * ∑ i : Fin q, (P.coeff i.val).natAbs := by
        calc
          ∑ i : Fin q, (u' i).natAbs
            ≤ ∑ i : Fin q, ((if h : 0 < i.val then (u ⟨i.val - 1, by omega⟩).natAbs else 0) +
                (u last).natAbs * (P.coeff i.val).natAbs) := by
              refine Finset.sum_le_sum fun i _ => ?_
              dsimp only [u']
              refine le_trans (Int.natAbs_add_le _ _) ?_
              rw [Int.natAbs_mul, Int.natAbs_neg]
              split_ifs <;> simp
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hshift_le : (∑ i : Fin q, (if h : 0 < i.val then (u ⟨i.val - 1, by omega⟩).natAbs else 0)) ≤
          ∑ i : Fin q, (u i).natAbs := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hq_pos⟩ : Fin q))]
        simp only [lt_self_iff_false, ↓reduceDIte, zero_add]
        have hsub :
            ∑ i ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q),
              (if h : 0 < i.val then (u ⟨i.val - 1, by omega⟩).natAbs else 0) =
            ∑ j ∈ Finset.univ.erase last, (u j).natAbs := by
          refine Finset.sum_bij (fun i _ => ⟨i.val - 1, by omega⟩) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_erase] at hi ⊢
            have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi.1 (Fin.ext h))
            refine ⟨fun heq => by
              have hv : i.val - 1 = q - 1 := congrArg Fin.val heq
              have := i.isLt; omega, Finset.mem_univ _⟩
          · intro i₁ hi₁ i₂ hi₂ heq
            have hi₁0 : 0 < i₁.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hi₁).1 (Fin.ext h))
            have hi₂0 : 0 < i₂.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hi₂).1 (Fin.ext h))
            have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val heq
            exact Fin.ext (by omega)
          · intro j hj
            have hj_lt : j.val + 1 < q := by
              have := j.isLt
              by_contra hge
              exact (Finset.mem_erase.mp hj).1 (Fin.ext (by dsimp only [last]; omega))
            refine ⟨⟨j.val + 1, hj_lt⟩,
              Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩,
              Fin.ext (by simp)⟩
          · intro i hi
            have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h))
            simp [hi0]
        rw [hsub]
        exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      have hlast_le : (u last).natAbs ≤ ∑ i : Fin q, (u i).natAbs :=
        Finset.single_le_sum (f := fun i => (u i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
      calc
        ∑ i : Fin q, (u' i).natAbs
          ≤ (∑ i : Fin q, (u i).natAbs) +
            (∑ i : Fin q, (u i).natAbs) * ∑ i : Fin q, (P.coeff i.val).natAbs := by
              exact le_trans htri (Nat.add_le_add hshift_le (Nat.mul_le_mul_right _ hlast_le))
        _ = (∑ i : Fin q, (u i).natAbs) * H := by dsimp only [H]; ring
        _ ≤ H ^ k * H := Nat.mul_le_mul_right H hu_bd
        _ = H ^ (k + 1) := (pow_succ H k).symm

/-! ### Step 3: Exponential Polynomial Non-Vanishing Along $w_s = s\overline{z}$ -/

private lemma exp_poly_ne_zero {L₁ L₂ : ℕ} {z : ℂ} (hz : z ≠ 0)
    (c : Fin L₁ → Fin L₂ → ℤ)
    (hcnz : ∃ j k, c j k ≠ 0) :
    ∃ w : ℂ,
      (∑ j : Fin L₁, ∑ k : Fin L₂, (c j k : ℂ) * w ^ j.val * Complex.exp ((k.val : ℂ) * z * w)) ≠ 0 := by
  classical
  let ks : Finset (Fin L₂) := Finset.univ.filter (fun k => ∃ j : Fin L₁, c j k ≠ 0)
  have hks_ne : ks.Nonempty := by
    rcases hcnz with ⟨j, k, hjk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨j, hjk⟩⟩⟩
  let k₀ : Fin L₂ := ks.max' hks_ne
  have hk₀_mem : k₀ ∈ ks := Finset.max'_mem ks hks_ne
  have hk₀_max : ∀ k : Fin L₂, (∃ j : Fin L₁, c j k ≠ 0) → k.val ≤ k₀.val := by
    intro k hk
    exact Finset.le_max' ks k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  let js : Finset (Fin L₁) := Finset.univ.filter (fun j => c j k₀ ≠ 0)
  have hjs_ne : js.Nonempty := by
    rcases (Finset.mem_filter.mp hk₀_mem).2 with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ : Fin L₁ := js.max' hjs_ne
  have hj₀_ne : c j₀ k₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem js hjs_ne)).2
  have hj₀_max : ∀ j : Fin L₁, c j k₀ ≠ 0 → j.val ≤ j₀.val := by
    intro j hj
    exact Finset.le_max' js j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  let Bsum : ℝ := ∑ j : Fin L₁, ∑ k : Fin L₂, ((c j k).natAbs : ℝ)
  have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz2_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
  let Npow : ℕ := L₁ + 1
  let Kbig : ℝ := (4 * Bsum + 2) * (Npow.factorial : ℝ) / (‖z‖ ^ L₁) + 1
  let s : ℝ := max (1 / ‖z‖) (max ((4 * Bsum + 2) / ‖z‖) (Kbig / (‖z‖ ^ 2) + 1 / (‖z‖ ^ 2)))
  have hs_pos : 0 < s := lt_of_lt_of_le (div_pos one_pos hz_pos) (le_max_left _ _)
  have hsz_ge1 : 1 ≤ s * ‖z‖ := by
    have : 1 / ‖z‖ ≤ s := le_max_left _ _
    rwa [div_le_iff₀ hz_pos] at this
  have hsz_geB : 4 * Bsum + 2 ≤ s * ‖z‖ := by
    have : (4 * Bsum + 2) / ‖z‖ ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
    rwa [div_le_iff₀ hz_pos] at this
  have hsz2_geK : Kbig ≤ s * ‖z‖ ^ 2 := by
    have h1 : Kbig / ‖z‖ ^ 2 ≤ s :=
      le_trans (le_add_of_nonneg_right (div_nonneg zero_le_one hz2_pos.le))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    rwa [div_le_iff₀ hz2_pos] at h1
  have hsz2_pos : 0 < s * ‖z‖ ^ 2 := mul_pos hs_pos hz2_pos
  let w : ℂ := (s : ℂ) * star z
  have hw_norm : ‖w‖ = s * ‖z‖ := by
    simp [w, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  have hzw : z * w = ((s * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [w]
    have hmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      z * ((s : ℂ) * star z) = (s : ℂ) * (z * star z) := by ring
      _ = (s : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
      _ = ((s * ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hexp_norm : ∀ k : ℕ, ‖Complex.exp ((k : ℂ) * z * w)‖ = Real.exp ((k : ℝ) * (s * ‖z‖ ^ 2)) := by
    intro k
    rw [mul_assoc, hzw]
    have : (k : ℂ) * ((s * ‖z‖ ^ 2 : ℝ) : ℂ) = (((k : ℝ) * (s * ‖z‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal]
  let T : Fin L₁ × Fin L₂ → ℂ := fun p =>
    (c p.1 p.2 : ℂ) * w ^ p.1.val * Complex.exp ((p.2.val : ℂ) * z * w)
  have hsum_eq :
      (∑ j : Fin L₁, ∑ k : Fin L₂, (c j k : ℂ) * w ^ j.val * Complex.exp ((k.val : ℂ) * z * w)) =
        T (j₀, k₀) + ∑ p ∈ Finset.univ.erase (j₀, k₀), T p := by
    rw [← Fintype.sum_prod_type', ← Finset.add_sum_erase _ _ (Finset.mem_univ (j₀, k₀))]
  refine ⟨w, ?_⟩
  rw [hsum_eq]
  have hlead_ge : 1 * (‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) ≤ ‖T (j₀, k₀)‖ := by
    have hTnorm : ‖T (j₀, k₀)‖ = ‖(c j₀ k₀ : ℂ)‖ * (‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) := by
      dsimp only [T]
      rw [norm_mul, norm_mul, norm_pow, hexp_norm, mul_assoc]
    rw [hTnorm]
    have hc1 : (1 : ℝ) ≤ ‖(c j₀ k₀ : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have : (1 : ℕ) ≤ (c j₀ k₀).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hj₀_ne)
      have h1 : (1 : ℝ) ≤ ((c j₀ k₀).natAbs : ℝ) := by exact_mod_cast this
      simpa [Int.cast_abs] using h1
    exact mul_le_mul_of_nonneg_right hc1 (by positivity)
  have hother_le :
      ‖∑ p ∈ Finset.univ.erase (j₀, k₀), T p‖ ≤
        (1 / 2) * (‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) := by
    have hstep : ∀ p ∈ Finset.univ.erase (j₀, k₀),
        ‖T p‖ ≤ ((c p.1 p.2).natAbs : ℝ) / (4 * Bsum + 2) *
          (‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) := by
      intro p hp
      rcases p with ⟨j, k⟩
      by_cases hc0 : c j k = 0
      · simp [T, hc0]
      · have hkle : k.val ≤ k₀.val := hk₀_max k ⟨j, hc0⟩
        have hTnorm : ‖T (j, k)‖ = ((c j k).natAbs : ℝ) * (‖w‖ ^ j.val * Real.exp ((k.val : ℝ) * (s * ‖z‖ ^ 2))) := by
          dsimp only [T]
          rw [norm_mul, norm_mul, norm_pow, hexp_norm, Complex.norm_intCast, ← Int.cast_abs,
            Int.abs_eq_natAbs, Int.cast_natCast, mul_assoc]
        rw [hTnorm]
        have hpos_div : (0 : ℝ) < 4 * Bsum + 2 := by linarith
        by_cases hkeq : k.val = k₀.val
        · have hkeq' : k = k₀ := Fin.ext hkeq
          have hjle : j.val ≤ j₀.val := hj₀_max j (hkeq' ▸ hc0)
          have hjne : j ≠ j₀ := fun hj => (Finset.mem_erase.mp hp).1 (Prod.ext hj hkeq')
          have hjlt : j.val < j₀.val := lt_of_le_of_ne hjle (fun h => hjne (Fin.ext h))
          rw [hkeq]
          have hpow_le : ‖w‖ ^ j.val ≤ ‖w‖ ^ j₀.val / (4 * Bsum + 2) := by
            rw [le_div_iff₀ hpos_div]
            have h1 : ‖w‖ ^ (j.val + 1) ≤ ‖w‖ ^ j₀.val :=
              pow_le_pow_right₀ (hw_norm ▸ hsz_ge1) hjlt
            have h2 : ‖w‖ ^ j.val * (4 * Bsum + 2) ≤ ‖w‖ ^ j.val * ‖w‖ :=
              mul_le_mul_of_nonneg_left (hw_norm ▸ hsz_geB) (by positivity)
            rw [← pow_succ] at h2
            exact le_trans h2 h1
          have hmul := mul_le_mul_of_nonneg_right hpow_le
            (Real.exp_pos ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))).le
          have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (c j k).natAbs)
          calc
            ((c j k).natAbs : ℝ) * (‖w‖ ^ j.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2)))
              ≤ ((c j k).natAbs : ℝ) * (‖w‖ ^ j₀.val / (4 * Bsum + 2) * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) := hmul2
            _ = ((c j k).natAbs : ℝ) / (4 * Bsum + 2) * (‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) := by ring
        · have hklt : k.val < k₀.val := lt_of_le_of_ne hkle hkeq
          have hkdiff : (1 : ℝ) ≤ (k₀.val : ℝ) - (k.val : ℝ) := by
            have : (k.val : ℝ) + 1 ≤ (k₀.val : ℝ) := by exact_mod_cast hklt
            linarith
          have hexp_gap :
              Real.exp ((k.val : ℝ) * (s * ‖z‖ ^ 2)) * Real.exp (s * ‖z‖ ^ 2) ≤
                Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            nlinarith
          have hw_ge1 : (1 : ℝ) ≤ ‖w‖ := hw_norm ▸ hsz_ge1
          have hw_pow_le : ‖w‖ ^ j.val ≤ ‖w‖ ^ L₁ := pow_le_pow_right₀ hw_ge1 (le_of_lt j.isLt)
          have h1_le_wj0 : (1 : ℝ) ≤ ‖w‖ ^ j₀.val := one_le_pow₀ hw_ge1
          have hfact_bound : ‖w‖ ^ L₁ * (4 * Bsum + 2) ≤ Real.exp (s * ‖z‖ ^ 2) := by
            have hx_pow : (s * ‖z‖ ^ 2) ^ Npow / (Npow.factorial : ℝ) ≤ Real.exp (s * ‖z‖ ^ 2) :=
              Real.pow_div_factorial_le_exp (s * ‖z‖ ^ 2) hsz2_pos.le Npow
            have hK_le : (4 * Bsum + 2) * (Npow.factorial : ℝ) / (‖z‖ ^ L₁) ≤ s * ‖z‖ ^ 2 :=
              le_trans (by dsimp only [Kbig]; linarith) hsz2_geK
            have hLz_pos : 0 < ‖z‖ ^ L₁ := pow_pos hz_pos L₁
            have hfac_pos : (0 : ℝ) < (Npow.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos Npow)
            have h1 : (4 * Bsum + 2) * (Npow.factorial : ℝ) ≤ (s * ‖z‖ ^ 2) * (‖z‖ ^ L₁) := by
              rwa [div_le_iff₀ hLz_pos] at hK_le
            have h2 : ‖w‖ ^ L₁ * (4 * Bsum + 2) * (Npow.factorial : ℝ) ≤ (s * ‖z‖ ^ 2) ^ Npow := by
              have hw_eq : ‖w‖ ^ L₁ * ‖z‖ ^ L₁ = (s * ‖z‖ ^ 2) ^ L₁ := by
                rw [hw_norm, ← mul_pow]; congr 1; ring
              calc
                ‖w‖ ^ L₁ * (4 * Bsum + 2) * (Npow.factorial : ℝ)
                  = ‖w‖ ^ L₁ * ((4 * Bsum + 2) * (Npow.factorial : ℝ)) := by ring
                _ ≤ ‖w‖ ^ L₁ * ((s * ‖z‖ ^ 2) * ‖z‖ ^ L₁) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = (‖w‖ ^ L₁ * ‖z‖ ^ L₁) * (s * ‖z‖ ^ 2) := by ring
                _ = (s * ‖z‖ ^ 2) ^ L₁ * (s * ‖z‖ ^ 2) := by rw [hw_eq]
                _ = (s * ‖z‖ ^ 2) ^ Npow := (pow_succ _ _).symm
            exact le_trans ((le_div_iff₀ hfac_pos).mpr h2) hx_pow
          have hcomb :
              ‖w‖ ^ j.val * Real.exp ((k.val : ℝ) * (s * ‖z‖ ^ 2)) * (4 * Bsum + 2) ≤
                ‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2)) := by
            calc
              ‖w‖ ^ j.val * Real.exp ((k.val : ℝ) * (s * ‖z‖ ^ 2)) * (4 * Bsum + 2)
                = (‖w‖ ^ j.val * (4 * Bsum + 2)) * Real.exp ((k.val : ℝ) * (s * ‖z‖ ^ 2)) := by ring
              _ ≤ (‖w‖ ^ L₁ * (4 * Bsum + 2)) * Real.exp ((k.val : ℝ) * (s * ‖z‖ ^ 2)) := by gcongr
              _ ≤ Real.exp (s * ‖z‖ ^ 2) * Real.exp ((k.val : ℝ) * (s * ‖z‖ ^ 2)) := by gcongr
              _ = Real.exp ((k.val : ℝ) * (s * ‖z‖ ^ 2)) * Real.exp (s * ‖z‖ ^ 2) := mul_comm _ _
              _ ≤ 1 * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2)) := by rw [one_mul]; exact hexp_gap
              _ ≤ ‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2)) := by gcongr
          have hdiv : ‖w‖ ^ j.val * Real.exp ((k.val : ℝ) * (s * ‖z‖ ^ 2)) ≤
              (‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) / (4 * Bsum + 2) :=
            (le_div_iff₀ hpos_div).mpr hcomb
          calc
            ((c j k).natAbs : ℝ) * (‖w‖ ^ j.val * Real.exp ((k.val : ℝ) * (s * ‖z‖ ^ 2)))
              ≤ ((c j k).natAbs : ℝ) *
                  ((‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) / (4 * Bsum + 2)) :=
                mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
            _ = ((c j k).natAbs : ℝ) / (4 * Bsum + 2) *
                  (‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) := by ring
    calc
      ‖∑ p ∈ Finset.univ.erase (j₀, k₀), T p‖
        ≤ ∑ p ∈ Finset.univ.erase (j₀, k₀), ‖T p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Finset.univ.erase (j₀, k₀),
            ((c p.1 p.2).natAbs : ℝ) / (4 * Bsum + 2) *
              (‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) :=
          Finset.sum_le_sum hstep
      _ = (∑ p ∈ Finset.univ.erase (j₀, k₀), ((c p.1 p.2).natAbs : ℝ)) / (4 * Bsum + 2) *
            (‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) := by
          rw [← Finset.sum_mul, Finset.sum_div]
      _ ≤ Bsum / (4 * Bsum + 2) * (‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) := by
          have hsub : ∑ p ∈ Finset.univ.erase (j₀, k₀), ((c p.1 p.2).natAbs : ℝ) ≤ Bsum := by
            have htot : ∑ p : Fin L₁ × Fin L₂, ((c p.1 p.2).natAbs : ℝ) = Bsum :=
              Fintype.sum_prod_type' (fun j k => ((c j k).natAbs : ℝ))
            rw [← htot]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
          have hpos_div : 0 < 4 * Bsum + 2 := by linarith
          gcongr
      _ ≤ (1 / 2) * (‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2))) := by
          have hhalf : Bsum / (4 * Bsum + 2) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          gcongr
  intro hzero
  have hneg : T (j₀, k₀) = -(∑ p ∈ Finset.univ.erase (j₀, k₀), T p) :=
    eq_neg_of_add_eq_zero_left hzero
  have hnorm_eq : ‖T (j₀, k₀)‖ = ‖∑ p ∈ Finset.univ.erase (j₀, k₀), T p‖ := by
    rw [hneg, norm_neg]
  have hscale_pos : 0 < ‖w‖ ^ j₀.val * Real.exp ((k₀.val : ℝ) * (s * ‖z‖ ^ 2)) := by
    have : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one (hw_norm ▸ hsz_ge1)
    positivity
  linarith

/-! ### Step 4: Entire Function Finset-Zero Schwarz Bound -/

private lemma entire_factor_finset {F : ℂ → ℂ} (hF : Differentiable ℂ F) (S : Finset ℂ)
    (hzeros : ∀ a ∈ S, F a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ w : ℂ, F w = g w * ∏ a ∈ S, (w - a) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨F, hF, fun w => by simp⟩
  | @insert a S' ha ih =>
    obtain ⟨g', hg'_diff, hg'_eq⟩ := ih (fun b hb => hzeros b (Finset.mem_insert_of_mem hb))
    have hprod_ne : ∏ b ∈ S', (a - b) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro b hb h0
      exact ha (sub_eq_zero.mp h0 ▸ hb)
    have hga : g' a = 0 := by
      have := hg'_eq a
      rw [hzeros a (Finset.mem_insert_self a S')] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hprod_ne
    refine ⟨dslope g' a, ?_, ?_⟩
    · rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hg'_diff.differentiableOn
    · intro w
      rw [hg'_eq w, Finset.prod_insert ha]
      have hd : (w - a) * dslope g' a w = g' w := by
        simpa [hga, sub_zero, smul_eq_mul] using sub_smul_dslope g' a w
      calc
        g' w * ∏ b ∈ S', (w - b) = ((w - a) * dslope g' a w) * ∏ b ∈ S', (w - b) := by rw [hd]
        _ = dslope g' a w * ((w - a) * ∏ b ∈ S', (w - b)) := by ring

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self _ _)) (hfg a (Finset.mem_insert_self _ _)))

private lemma entire_schwarz_finset_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (S : Finset ℂ) (hzeros : ∀ a ∈ S, F a = 0)
    {R M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M)
    (hS_in : ∀ a ∈ S, ‖a‖ < R)
    (hbound : ∀ w : ℂ, ‖w‖ = R → ‖F w‖ ≤ M)
    {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ R) :
    ‖F w₀‖ * ∏ a ∈ S, (R - ‖a‖) ≤ M * ∏ a ∈ S, ‖w₀ - a‖ := by
  obtain ⟨g, hg_diff, hg_eq⟩ := entire_factor_finset hF S hzeros
  have hdenom_pos : 0 < ∏ a ∈ S, (R - ‖a‖) :=
    Finset.prod_pos fun a ha => sub_pos.mpr (hS_in a ha)
  have hmax : ‖g w₀‖ ≤ M / ∏ a ∈ S, (R - ‖a‖) := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := Metric.ball (0 : ℂ) R) Metric.isBounded_ball
      hg_diff.diffContOnCl
    · intro w hw
      have hwsph : w ∈ Metric.sphere (0 : ℂ) R := Metric.frontier_ball_subset_sphere hw
      have hwnorm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hwsph
      have hprod_ge : ∏ a ∈ S, (R - ‖a‖) ≤ ∏ a ∈ S, ‖w - a‖ := by
        classical
        refine prod_le_prod_nonneg S (fun a ha => (sub_pos.mpr (hS_in a ha)).le) fun a _ => ?_
        rw [← hwnorm]
        exact norm_sub_norm_le w a
      have hFn : ‖F w‖ = ‖g w‖ * ∏ a ∈ S, ‖w - a‖ := by
        rw [hg_eq w, norm_mul, norm_prod]
      rw [le_div_iff₀ hdenom_pos]
      calc
        ‖g w‖ * ∏ a ∈ S, (R - ‖a‖) ≤ ‖g w‖ * ∏ a ∈ S, ‖w - a‖ :=
          mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg _)
        _ = ‖F w‖ := hFn.symm
        _ ≤ M := hbound w hwnorm
    · have hcl : Metric.closedBall (0 : ℂ) R = closure (Metric.ball (0 : ℂ) R) :=
        (closure_ball (0 : ℂ) hR.ne').symm
      rw [← hcl, Metric.mem_closedBall, dist_zero_right]
      exact hw₀
  rw [hg_eq w₀, norm_mul, norm_prod]
  have hmul := (le_div_iff₀ hdenom_pos).mp hmax
  calc
    ‖g w₀‖ * (∏ a ∈ S, ‖w₀ - a‖) * (∏ a ∈ S, (R - ‖a‖))
      = (‖g w₀‖ * ∏ a ∈ S, (R - ‖a‖)) * ∏ a ∈ S, ‖w₀ - a‖ := by ring
    _ ≤ M * ∏ a ∈ S, ‖w₀ - a‖ :=
      mul_le_mul_of_nonneg_right hmul (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-! ### Step 5: Liouville Norm Lower Bound over $K$ -/

private lemma liouville_norm_lower_bound {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] {ξ : K} (hξ_ne : ξ ≠ 0) (hξ_int : IsIntegral ℤ (ξ : ℂ))
    {C : ℝ} (_hC : 0 ≤ C) (hconj : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ξ‖ ≤ C) :
    (1 : ℝ) ≤ ‖(ξ : ℂ)‖ * C ^ (Module.finrank ℚ K - 1) := by
  classical
  have hξ_intK : IsIntegral ℤ ξ := by
    obtain ⟨P, hPmon, hProot⟩ := hξ_int
    refine ⟨P, hPmon, ?_⟩
    apply Subtype.ext
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hProot
  have hnorm_ne : Algebra.norm ℚ ξ ≠ 0 := by
    intro h0
    exact hξ_ne ((Algebra.norm_eq_zero_iff (R := ℚ) (x := ξ)).mp h0)
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ ξ) := Algebra.isIntegral_norm ℚ hξ_intK
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hk_ne : k ≠ 0 := by
    intro h0; apply hnorm_ne; rw [← hk, h0]; simp
  have hnorm_ge1 : (1 : ℝ) ≤ ‖((Algebra.norm ℚ ξ : ℚ) : ℂ)‖ := by
    rw [← hk]
    simp only [eq_intCast, Rat.cast_intCast, Complex.norm_intCast]
    have : (1 : ℕ) ≤ k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk_ne)
    have h1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast this
    simpa [Int.cast_abs] using h1
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ ξ
  have hnorm_prod : ((Algebra.norm ℚ ξ : ℚ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ ξ := by
    simpa using hprod
  rw [hnorm_prod, norm_prod] at hnorm_ge1
  let σ₀ : K →ₐ[ℚ] ℂ := K.val
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ σ₀)] at hnorm_ge1
  have hcard_emb : Fintype.card (K →ₐ[ℚ] ℂ) = Module.finrank ℚ K :=
    AlgHom.card ℚ K ℂ
  have hcard_erase : (Finset.univ.erase σ₀).card = Module.finrank ℚ K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, hcard_emb]
  have hrest_le : ∏ σ ∈ Finset.univ.erase σ₀, ‖σ ξ‖ ≤ C ^ (Module.finrank ℚ K - 1) := by
    calc
      ∏ σ ∈ Finset.univ.erase σ₀, ‖σ ξ‖
        ≤ ∏ _σ ∈ Finset.univ.erase σ₀, C :=
          prod_le_prod_nonneg (Finset.univ.erase σ₀)
            (fun _ _ => norm_nonneg _) (fun σ _ => hconj σ)
      _ = C ^ (Finset.univ.erase σ₀).card := Finset.prod_const C
      _ = C ^ (Module.finrank ℚ K - 1) := by rw [hcard_erase]
  have hσ₀ : σ₀ ξ = (ξ : ℂ) := rfl
  rw [hσ₀] at hnorm_ge1
  exact le_trans hnorm_ge1 (mul_le_mul_of_nonneg_left hrest_le (norm_nonneg _))

/-! ### Step 6: Factored Helper Lemmas (Keeping Local Contexts Small and Fast) -/

/-- Auxiliary polynomial construction via Siegel's lemma for fixed integer parameter $t \ge 1$. -/
private lemma gelfond_aux_construction {z β : ℂ} {D q₁ q₂ q₃ H₁ H₂ H₃ t : ℕ}
    (hD : 0 < D) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃)
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃) (ht : 0 < t)
    (hu₁ : ∀ r : ℕ, ∃ u : Fin q₁ → ℤ, ((D : ℂ) * β) ^ r = ∑ i : Fin q₁, (u i : ℂ) * ((D : ℂ) * β) ^ i.val ∧
      ∑ i : Fin q₁, (u i).natAbs ≤ H₁ ^ r)
    (hu₂ : ∀ r : ℕ, ∃ u : Fin q₂ → ℤ, ((D : ℂ) * Complex.exp z) ^ r =
      ∑ i : Fin q₂, (u i : ℂ) * ((D : ℂ) * Complex.exp z) ^ i.val ∧
      ∑ i : Fin q₂, (u i).natAbs ≤ H₂ ^ r)
    (hu₃ : ∀ r : ℕ, ∃ u : Fin q₃ → ℤ, ((D : ℂ) * Complex.exp (β * z)) ^ r =
      ∑ i : Fin q₃, (u i : ℂ) * ((D : ℂ) * Complex.exp (β * z)) ^ i.val ∧
      ∑ i : Fin q₃, (u i).natAbs ≤ H₃ ^ r) :
    let Q : ℕ := q₁ * q₂ * q₃
    let M : ℕ := t ^ 3
    let L₁ : ℕ := 2 * Q * t ^ 4
    let L₂ : ℕ := t ^ 2
    let C_A0 : ℕ := D * (D + H₁) + 2
    let C_A1 : ℕ := D * D * H₂ * H₃ + 2
    let Bcoef : ℕ := 4 * (Q * M ^ 2) * ((C_A0 * M) ^ L₁ * C_A1 ^ (M * L₂))
    ∃ c : Fin L₁ → Fin L₂ → ℤ,
      (∃ j k, c j k ≠ 0) ∧
      (∀ j k, |c j k| ≤ (Bcoef : ℤ)) ∧
      (∀ m n : ℕ, m < M → n < M →
        (∑ j : Fin L₁, ∑ k : Fin L₂, (c j k : ℂ) * ((m : ℂ) + (n : ℂ) * β) ^ j.val *
          Complex.exp ((k.val : ℂ) * z * ((m : ℂ) + (n : ℂ) * β))) = 0) := by
  classical
  intro Q M L₁ L₂ C_A0 C_A1 Bcoef
  let α : ℂ := Complex.exp z
  let γ : ℂ := Complex.exp (β * z)
  let x₁ : ℂ := (D : ℂ) * β
  let x₂ : ℂ := (D : ℂ) * α
  let x₃ : ℂ := (D : ℂ) * γ
  have hQ_pos : 0 < Q := by positivity
  have hM_pos : 0 < M := by positivity
  let meq : ℕ := Q * M ^ 2
  have hmeq_pos : 0 < meq := by positivity
  have hcard_eq : Fintype.card (Fin M × Fin M × Fin q₁ × Fin q₂ × Fin q₃) = meq := by
    simp only [Fintype.card_prod, Fintype.card_fin, meq, Q]; ring
  have hcard_var : Fintype.card (Fin L₁ × Fin L₂) = 2 * meq := by
    simp only [Fintype.card_prod, Fintype.card_fin, meq, L₁, L₂, M]; ring
  let eqEquiv : Fin meq ≃ (Fin M × Fin M × Fin q₁ × Fin q₂ × Fin q₃) :=
    (Fintype.equivFinOfCardEq hcard_eq).symm
  let varEquiv : Fin (2 * meq) ≃ (Fin L₁ × Fin L₂) :=
    (Fintype.equivFinOfCardEq hcard_var).symm
  let u₁ : ℕ → Fin q₁ → ℤ := fun r => (hu₁ r).choose
  have hu₁_eq : ∀ r, ((D : ℂ) * β) ^ r = ∑ i : Fin q₁, (u₁ r i : ℂ) * ((D : ℂ) * β) ^ i.val :=
    fun r => (hu₁ r).choose_spec.1
  have hu₁_bd : ∀ r, ∑ i : Fin q₁, (u₁ r i).natAbs ≤ H₁ ^ r :=
    fun r => (hu₁ r).choose_spec.2
  let u₂ : ℕ → Fin q₂ → ℤ := fun r => (hu₂ r).choose
  have hu₂_eq : ∀ r, ((D : ℂ) * Complex.exp z) ^ r = ∑ i : Fin q₂, (u₂ r i : ℂ) * ((D : ℂ) * Complex.exp z) ^ i.val :=
    fun r => (hu₂ r).choose_spec.1
  have hu₂_bd : ∀ r, ∑ i : Fin q₂, (u₂ r i).natAbs ≤ H₂ ^ r :=
    fun r => (hu₂ r).choose_spec.2
  let u₃ : ℕ → Fin q₃ → ℤ := fun r => (hu₃ r).choose
  have hu₃_eq : ∀ r, ((D : ℂ) * Complex.exp (β * z)) ^ r = ∑ i : Fin q₃, (u₃ r i : ℂ) * ((D : ℂ) * Complex.exp (β * z)) ^ i.val :=
    fun r => (hu₃ r).choose_spec.1
  have hu₃_bd : ∀ r, ∑ i : Fin q₃, (u₃ r i).natAbs ≤ H₃ ^ r :=
    fun r => (hu₃ r).choose_spec.2
  let coefPoly (m n j k : ℕ) (a : Fin q₁) (b : Fin q₂) (c₀ : Fin q₃) : ℤ :=
    let binSum : ℤ := ∑ r ∈ Finset.range (j + 1),
      (Nat.choose j r : ℤ) * ((D * m : ℕ) : ℤ) ^ (j - r) * (n : ℤ) ^ r * u₁ r a
    ((D : ℤ) ^ (L₁ - j)) * ((D : ℤ) ^ (M * L₂ - k * m)) * ((D : ℤ) ^ (M * L₂ - k * n)) *
      binSum * u₂ (k * m) b * u₃ (k * n) c₀
  have hcoef_eval : ∀ (m n : Fin M) (j : Fin L₁) (k : Fin L₂),
      ((D : ℂ) ^ (L₁ + 2 * M * L₂)) *
        (((m.val : ℂ) + (n.val : ℂ) * β) ^ j.val * Complex.exp ((k.val : ℂ) * z * ((m.val : ℂ) + (n.val : ℂ) * β))) =
      ∑ a : Fin q₁, ∑ b : Fin q₂, ∑ c₀ : Fin q₃,
        (coefPoly m.val n.val j.val k.val a b c₀ : ℂ) * (x₁ ^ a.val * x₂ ^ b.val * x₃ ^ c₀.val) := by
    intro m n j k
    have hjle : j.val ≤ L₁ := le_of_lt j.isLt
    have hkm_le : k.val * m.val ≤ M * L₂ := by
      have := Nat.mul_le_mul (le_of_lt k.isLt) (le_of_lt m.isLt); linarith
    have hkn_le : k.val * n.val ≤ M * L₂ := by
      have := Nat.mul_le_mul (le_of_lt k.isLt) (le_of_lt n.isLt); linarith
    have hexp_split :
        Complex.exp ((k.val : ℂ) * z * ((m.val : ℂ) + (n.val : ℂ) * β)) =
          α ^ (k.val * m.val) * γ ^ (k.val * n.val) := by
      dsimp only [α, γ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp_split]
    have hD_split :
        (D : ℂ) ^ (L₁ + 2 * M * L₂) *
          (((m.val : ℂ) + (n.val : ℂ) * β) ^ j.val * (α ^ (k.val * m.val) * γ ^ (k.val * n.val))) =
        (D : ℂ) ^ (L₁ - j.val) * (D : ℂ) ^ (M * L₂ - k.val * m.val) * (D : ℂ) ^ (M * L₂ - k.val * n.val) *
          ((((D * m.val : ℕ) : ℂ) + (n.val : ℂ) * x₁) ^ j.val * x₂ ^ (k.val * m.val) * x₃ ^ (k.val * n.val)) := by
      dsimp only [x₁, x₂, x₃]
      rw [mul_pow, mul_pow]
      have h1 : (((D * m.val : ℕ) : ℂ) + (n.val : ℂ) * ((D : ℂ) * β)) ^ j.val =
          (D : ℂ) ^ j.val * ((m.val : ℂ) + (n.val : ℂ) * β) ^ j.val := by
        rw [← mul_pow]; congr 1; push_cast; ring
      rw [h1]
      have h2ML : 2 * M * L₂ = M * L₂ + M * L₂ := by ring
      have hexpD : (L₁ - j.val) + j.val + ((M * L₂ - k.val * m.val) + k.val * m.val) +
          ((M * L₂ - k.val * n.val) + k.val * n.val) = L₁ + 2 * M * L₂ := by omega
      calc
        (D : ℂ) ^ (L₁ + 2 * M * L₂) * (((m.val : ℂ) + (n.val : ℂ) * β) ^ j.val * (α ^ (k.val * m.val) * γ ^ (k.val * n.val)))
          = (D : ℂ) ^ ((L₁ - j.val) + j.val + ((M * L₂ - k.val * m.val) + k.val * m.val) +
              ((M * L₂ - k.val * n.val) + k.val * n.val)) *
            (((m.val : ℂ) + (n.val : ℂ) * β) ^ j.val * (α ^ (k.val * m.val) * γ ^ (k.val * n.val))) := by rw [hexpD]
        _ = _ := by repeat (rw [pow_add]); ring
    rw [hD_split]
    have hbin : (((D * m.val : ℕ) : ℂ) + (n.val : ℂ) * x₁) ^ j.val =
        ∑ a : Fin q₁,
          ((∑ r ∈ Finset.range (j.val + 1),
              (Nat.choose j.val r : ℤ) * ((D * m.val : ℕ) : ℤ) ^ (j.val - r) * (n.val : ℤ) ^ r * u₁ r a : ℤ) : ℂ) *
            x₁ ^ a.val := by
      rw [add_comm, add_pow]
      have hrew :
          ∑ r ∈ Finset.range (j.val + 1),
            ((n.val : ℂ) * x₁) ^ r * ((D * m.val : ℕ) : ℂ) ^ (j.val - r) * (Nat.choose j.val r : ℂ) =
          ∑ r ∈ Finset.range (j.val + 1), ∑ a : Fin q₁,
            ((Nat.choose j.val r : ℂ) * ((D * m.val : ℕ) : ℂ) ^ (j.val - r) * (n.val : ℂ) ^ r * (u₁ r a : ℂ)) *
              x₁ ^ a.val := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow, hu₁_eq r, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    have hmul3 : ∀ (P : ℂ) (f : Fin q₁ → ℂ) (g : Fin q₂ → ℂ) (h : Fin q₃ → ℂ),
        P * ((∑ a, f a) * (∑ b, g b) * (∑ c₀, h c₀)) =
          ∑ a, ∑ b, ∑ c₀, P * f a * g b * h c₀ := by
      intro P f g h
      calc
        P * ((∑ a, f a) * (∑ b, g b) * (∑ c₀, h c₀))
          = ∑ a, P * ((f a * ∑ b, g b) * ∑ c₀, h c₀) := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        _ = ∑ a, ∑ b, P * ((f a * g b) * ∑ c₀, h c₀) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum (f := g), Finset.sum_mul, Finset.mul_sum]
        _ = ∑ a, ∑ b, ∑ c₀, P * f a * g b * h c₀ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum (f := h), Finset.mul_sum]
            refine Finset.sum_congr rfl fun c₀ _ => by ring
    rw [hbin, hu₂_eq (k.val * m.val), hu₃_eq (k.val * n.val), hmul3]
    refine Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c₀ _ => ?_
    simp only [coefPoly, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ring
  let H_mat : ℕ := (C_A0 * M) ^ L₁ * C_A1 ^ (M * L₂)
  have hH_mat_pos : 0 < H_mat := by dsimp only [H_mat, C_A0, C_A1]; positivity
  have hcoef_bd : ∀ (m n : Fin M) (j : Fin L₁) (k : Fin L₂) a b c₀,
      |coefPoly m.val n.val j.val k.val a b c₀| ≤ (H_mat : ℤ) := by
    intro m n j k a b c₀
    have hjle : j.val ≤ L₁ := le_of_lt j.isLt
    have hmle : m.val ≤ M := le_of_lt m.isLt
    have hnle : n.val ≤ M := le_of_lt n.isLt
    have hkm_le : k.val * m.val ≤ M * L₂ := by
      have := Nat.mul_le_mul (le_of_lt k.isLt) (le_of_lt m.isLt); linarith
    have hkn_le : k.val * n.val ≤ M * L₂ := by
      have := Nat.mul_le_mul (le_of_lt k.isLt) (le_of_lt n.isLt); linarith
    have hbin_bd :
        |∑ r ∈ Finset.range (j.val + 1),
            (Nat.choose j.val r : ℤ) * ((D * m.val : ℕ) : ℤ) ^ (j.val - r) * (n.val : ℤ) ^ r * u₁ r a| ≤
        (((D * M + M * H₁ : ℕ) ^ j.val : ℕ) : ℤ) := by
      calc
        |∑ r ∈ Finset.range (j.val + 1),
            (Nat.choose j.val r : ℤ) * ((D * m.val : ℕ) : ℤ) ^ (j.val - r) * (n.val : ℤ) ^ r * u₁ r a|
          ≤ ∑ r ∈ Finset.range (j.val + 1),
              |(Nat.choose j.val r : ℤ) * ((D * m.val : ℕ) : ℤ) ^ (j.val - r) * (n.val : ℤ) ^ r * u₁ r a| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.range (j.val + 1),
              ((Nat.choose j.val r * (D * M) ^ (j.val - r) * (M * H₁) ^ r : ℕ) : ℤ) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hu1r : |u₁ r a| ≤ (H₁ ^ r : ℕ) := by
              have h1 : (u₁ r a).natAbs ≤ H₁ ^ r :=
                le_trans (Finset.single_le_sum (f := fun i => (u₁ r i).natAbs)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) (hu₁_bd r)
              rw [Int.abs_eq_natAbs]; exact_mod_cast h1
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
              abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
            have hm' : ((D * m.val : ℕ) : ℤ) ^ (j.val - r) ≤ ((D * M : ℕ) : ℤ) ^ (j.val - r) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.mul_le_mul_left D hmle) _
            have hn' : (n.val : ℤ) ^ r ≤ (M : ℤ) ^ r :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnle) _
            have h1 : (Nat.choose j.val r : ℤ) * ((D * m.val : ℕ) : ℤ) ^ (j.val - r) * (n.val : ℤ) ^ r * |u₁ r a| ≤
                (Nat.choose j.val r : ℤ) * ((D * M : ℕ) : ℤ) ^ (j.val - r) * (M : ℤ) ^ r * ((H₁ ^ r : ℕ) : ℤ) := by
              gcongr
            refine le_trans h1 ?_
            push_cast; rw [mul_pow]; ring_nf; exact le_rfl
        _ = (((D * M + M * H₁ : ℕ) ^ j.val : ℕ) : ℤ) := by
            rw [← Nat.cast_sum, add_comm (D * M), add_pow]
            congr 1; refine Finset.sum_congr rfl fun r _ => by simp only [Nat.cast_id]; ring
    have hu2_bd' : |u₂ (k.val * m.val) b| ≤ ((H₂ ^ (M * L₂) : ℕ) : ℤ) := by
      have h1 : (u₂ (k.val * m.val) b).natAbs ≤ H₂ ^ (k.val * m.val) :=
        le_trans (Finset.single_le_sum (f := fun i => (u₂ (k.val * m.val) i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)) (hu₂_bd _)
      have h2 : H₂ ^ (k.val * m.val) ≤ H₂ ^ (M * L₂) := Nat.pow_le_pow_right hH₂ hkm_le
      rw [Int.abs_eq_natAbs]; exact_mod_cast le_trans h1 h2
    have hu3_bd' : |u₃ (k.val * n.val) c₀| ≤ ((H₃ ^ (M * L₂) : ℕ) : ℤ) := by
      have h1 : (u₃ (k.val * n.val) c₀).natAbs ≤ H₃ ^ (k.val * n.val) :=
        le_trans (Finset.single_le_sum (f := fun i => (u₃ (k.val * n.val) i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ c₀)) (hu₃_bd _)
      have h2 : H₃ ^ (k.val * n.val) ≤ H₃ ^ (M * L₂) := Nat.pow_le_pow_right hH₃ hkn_le
      rw [Int.abs_eq_natAbs]; exact_mod_cast le_trans h1 h2
    dsimp only [coefPoly]
    have hDnn : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
    simp only [abs_mul, abs_pow, abs_of_nonneg hDnn]
    have hD1 : (D : ℤ) ^ (L₁ - j.val) ≤ (D : ℤ) ^ L₁ :=
      pow_le_pow_right₀ (by exact_mod_cast hD) (Nat.sub_le _ _)
    have hD2 : (D : ℤ) ^ (M * L₂ - k.val * m.val) ≤ (D : ℤ) ^ (M * L₂) :=
      pow_le_pow_right₀ (by exact_mod_cast hD) (Nat.sub_le _ _)
    have hD3 : (D : ℤ) ^ (M * L₂ - k.val * n.val) ≤ (D : ℤ) ^ (M * L₂) :=
      pow_le_pow_right₀ (by exact_mod_cast hD) (Nat.sub_le _ _)
    have hbin2 : (((D * M + M * H₁ : ℕ) ^ j.val : ℕ) : ℤ) ≤ (((D * M + M * H₁ : ℕ) ^ L₁ : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by positivity) hjle
    have hmul_all :
        (D : ℤ) ^ (L₁ - j.val) * (D : ℤ) ^ (M * L₂ - k.val * m.val) * (D : ℤ) ^ (M * L₂ - k.val * n.val) *
          |∑ r ∈ Finset.range (j.val + 1),
            (Nat.choose j.val r : ℤ) * ((D * m.val : ℕ) : ℤ) ^ (j.val - r) * (n.val : ℤ) ^ r * u₁ r a| *
          |u₂ (k.val * m.val) b| * |u₃ (k.val * n.val) c₀| ≤
        (D : ℤ) ^ L₁ * (D : ℤ) ^ (M * L₂) * (D : ℤ) ^ (M * L₂) *
          (((D * M + M * H₁ : ℕ) ^ L₁ : ℕ) : ℤ) *
          ((H₂ ^ (M * L₂) : ℕ) : ℤ) * ((H₃ ^ (M * L₂) : ℕ) : ℤ) := by
      gcongr
      exact le_trans hbin_bd hbin2
    refine le_trans hmul_all ?_
    have hnat :
        D ^ L₁ * D ^ (M * L₂) * D ^ (M * L₂) * (D * M + M * H₁) ^ L₁ * H₂ ^ (M * L₂) * H₃ ^ (M * L₂) ≤
          H_mat := by
      have h1 : D ^ L₁ * (D * M + M * H₁) ^ L₁ ≤ (C_A0 * M) ^ L₁ := by
        rw [← mul_pow]
        apply Nat.pow_le_pow_left
        dsimp only [C_A0]; nlinarith
      have h2 : D ^ (M * L₂) * D ^ (M * L₂) * H₂ ^ (M * L₂) * H₃ ^ (M * L₂) ≤ C_A1 ^ (M * L₂) := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        apply Nat.pow_le_pow_left
        dsimp only [C_A1]; omega
      calc
        D ^ L₁ * D ^ (M * L₂) * D ^ (M * L₂) * (D * M + M * H₁) ^ L₁ * H₂ ^ (M * L₂) * H₃ ^ (M * L₂)
          = (D ^ L₁ * (D * M + M * H₁) ^ L₁) *
              (D ^ (M * L₂) * D ^ (M * L₂) * H₂ ^ (M * L₂) * H₃ ^ (M * L₂)) := by ring
        _ ≤ (C_A0 * M) ^ L₁ * C_A1 ^ (M * L₂) := Nat.mul_le_mul h1 h2
    exact_mod_cast hnat
  let Amat : Fin meq → Fin (2 * meq) → ℤ := fun eqIdx varIdx =>
    let ⟨m, n, a, b, c₀⟩ := eqEquiv eqIdx
    let ⟨j, k⟩ := varEquiv varIdx
    coefPoly m.val n.val j.val k.val a b c₀
  obtain ⟨cvec, hcvec_ne, hcvec_bd, hcvec_zero⟩ :=
    siegel_lemma_int hmeq_pos hH_mat_pos Amat (fun eqIdx varIdx => by
      dsimp only [Amat]
      rcases eqEquiv eqIdx with ⟨m, n, a, b, c₀⟩
      rcases varEquiv varIdx with ⟨j, k⟩
      exact hcoef_bd m n j k a b c₀)
  let c : Fin L₁ → Fin L₂ → ℤ := fun j k => cvec (varEquiv.symm (j, k))
  refine ⟨c, ?_, fun j k => hcvec_bd (varEquiv.symm (j, k)), ?_⟩
  · rcases hcvec_ne with ⟨v, hv⟩
    rcases hpair : varEquiv v with ⟨j, k⟩
    refine ⟨j, k, ?_⟩
    have : varEquiv.symm (j, k) = v := by rw [← hpair, Equiv.symm_apply_apply]
    simpa [c, this] using hv
  · intro m n hm hn
    have hDne : (D : ℂ) ^ (L₁ + 2 * M * L₂) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD))
    suffices hmul :
        (D : ℂ) ^ (L₁ + 2 * M * L₂) *
          ∑ j : Fin L₁, ∑ k : Fin L₂, (c j k : ℂ) * ((m : ℂ) + (n : ℂ) * β) ^ j.val *
            Complex.exp ((k.val : ℂ) * z * ((m : ℂ) + (n : ℂ) * β)) = 0 from
      (mul_eq_zero.mp hmul).resolve_left hDne
    rw [Finset.mul_sum]
    have hinner : ∀ j : Fin L₁,
        (D : ℂ) ^ (L₁ + 2 * M * L₂) *
          ∑ k : Fin L₂, (c j k : ℂ) * ((m : ℂ) + (n : ℂ) * β) ^ j.val *
            Complex.exp ((k.val : ℂ) * z * ((m : ℂ) + (n : ℂ) * β)) =
        ∑ k : Fin L₂, ∑ a : Fin q₁, ∑ b : Fin q₂, ∑ c₀ : Fin q₃,
          ((coefPoly m n j.val k.val a b c₀ * c j k : ℤ) : ℂ) * (x₁ ^ a.val * x₂ ^ b.val * x₃ ^ c₀.val) := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hev := hcoef_eval ⟨m, hm⟩ ⟨n, hn⟩ j k
      have hrew :
          (D : ℂ) ^ (L₁ + 2 * M * L₂) *
            ((c j k : ℂ) * ((m : ℂ) + (n : ℂ) * β) ^ j.val *
              Complex.exp ((k.val : ℂ) * z * ((m : ℂ) + (n : ℂ) * β))) =
          (c j k : ℂ) * ((D : ℂ) ^ (L₁ + 2 * M * L₂) *
            (((m : ℂ) + (n : ℂ) * β) ^ j.val *
              Complex.exp ((k.val : ℂ) * z * ((m : ℂ) + (n : ℂ) * β)))) := by ring
      rw [hrew, hev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₀ _ => by push_cast; ring
    simp_rw [hinner]
    have hswap :
        ∑ j : Fin L₁, ∑ k : Fin L₂, ∑ a : Fin q₁, ∑ b : Fin q₂, ∑ c₀ : Fin q₃,
          ((coefPoly m n j.val k.val a b c₀ * c j k : ℤ) : ℂ) * (x₁ ^ a.val * x₂ ^ b.val * x₃ ^ c₀.val) =
        ∑ a : Fin q₁, ∑ b : Fin q₂, ∑ c₀ : Fin q₃,
          ((∑ j : Fin L₁, ∑ k : Fin L₂, coefPoly m n j.val k.val a b c₀ * c j k : ℤ) : ℂ) *
            (x₁ ^ a.val * x₂ ^ b.val * x₃ ^ c₀.val) := by
      trans (∑ a : Fin q₁, ∑ b : Fin q₂, ∑ c₀ : Fin q₃, ∑ j : Fin L₁, ∑ k : Fin L₂,
          ((coefPoly m n j.val k.val a b c₀ * c j k : ℤ) : ℂ) * (x₁ ^ a.val * x₂ ^ b.val * x₃ ^ c₀.val))
      · calc
          ∑ j : Fin L₁, ∑ k : Fin L₂, ∑ a : Fin q₁, ∑ b : Fin q₂, ∑ c₀ : Fin q₃,
              ((coefPoly m n j.val k.val a b c₀ * c j k : ℤ) : ℂ) * (x₁ ^ a.val * x₂ ^ b.val * x₃ ^ c₀.val)
            = ∑ j : Fin L₁, ∑ a : Fin q₁, ∑ k : Fin L₂, ∑ b : Fin q₂, ∑ c₀ : Fin q₃, _ := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ a : Fin q₁, ∑ j : Fin L₁, ∑ k : Fin L₂, ∑ b : Fin q₂, ∑ c₀ : Fin q₃, _ := Finset.sum_comm
          _ = ∑ a : Fin q₁, ∑ j : Fin L₁, ∑ b : Fin q₂, ∑ k : Fin L₂, ∑ c₀ : Fin q₃, _ := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ a : Fin q₁, ∑ b : Fin q₂, ∑ j : Fin L₁, ∑ k : Fin L₂, ∑ c₀ : Fin q₃, _ := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a : Fin q₁, ∑ b : Fin q₂, ∑ j : Fin L₁, ∑ c₀ : Fin q₃, ∑ k : Fin L₂, _ := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ a : Fin q₁, ∑ b : Fin q₂, ∑ c₀ : Fin q₃, ∑ j : Fin L₁, ∑ k : Fin L₂, _ := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c₀ _ => ?_
        simp only [Int.cast_sum, Finset.sum_mul]
    rw [hswap]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c₀ _ => ?_
    have hcoeff0 : ∑ j : Fin L₁, ∑ k : Fin L₂, coefPoly m n j.val k.val a b c₀ * c j k = 0 := by
      let eqIdx : Fin meq := eqEquiv.symm (⟨m, hm⟩, ⟨n, hn⟩, a, b, c₀)
      have hz0 := hcvec_zero eqIdx
      rw [← Equiv.sum_comp varEquiv.symm] at hz0
      rw [Fintype.sum_prod_type' (fun j k => Amat eqIdx (varEquiv.symm (j, k)) * cvec (varEquiv.symm (j, k)))] at hz0
      simpa [Amat, eqIdx, c] using hz0
    rw [hcoeff0, Int.cast_zero, zero_mul]

/-- Pure real-analytic final asymptotic bound: `2^(N^2) ≤ P_single^(d+1)` implies `log 2 ≤ C_tot / √t`. -/
private lemma gelfond_final_log_bound {Q d t N K₀ : ℕ} {C_base C_exp normz : ℝ}
    (hQ : 0 < Q) (ht : 0 < t) (hMN : t ^ 3 ≤ N)
    (hCbase : 2 ≤ C_base) (hCexp : 2 ≤ C_exp) (hnormz : 0 ≤ normz)
    (h2_le :
      (2 : ℝ) ^ (N ^ 2) ≤
        (((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4 * (C_base * (N : ℝ)) ^ (2 * (2 * Q * t ^ 4)) *
          C_exp ^ (2 * (N * t ^ 2)) * Real.exp ((t ^ 2 : ℕ) * normz * (K₀ : ℝ) * (N : ℝ))) ^ (d + 1)) :
    Real.log 2 ≤
      (((d + 1 : ℕ) : ℝ) *
        (2 * ((8 * Q * Q : ℕ) : ℝ) + 12 * (Q : ℝ) * Real.sqrt C_base +
          6 * Real.log C_exp + 2 * normz * (K₀ : ℝ) + 4)) / Real.sqrt (t : ℝ) := by
  let L₁ : ℕ := 2 * Q * t ^ 4
  let L₂ : ℕ := t ^ 2
  let P_single : ℝ :=
    ((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4 * (C_base * (N : ℝ)) ^ (2 * L₁) *
      C_exp ^ (2 * (N * L₂)) * Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ))
  have hN_ge1 : 1 ≤ N := le_trans (Nat.one_le_pow 3 t ht) hMN
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hlog_ineq : ((N ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ ((d + 1 : ℕ) : ℝ) * Real.log P_single := by
    have h := Real.log_le_log (by positivity) h2_le
    rwa [Real.log_pow, Real.log_pow] at h
  have hlog_P :
      Real.log P_single ≤
        ((8 * Q * Q : ℕ) : ℝ) + 4 * (N : ℝ) +
        (2 * L₁ : ℝ) * (2 * Real.sqrt (C_base * (N : ℝ))) +
        (2 * (N * L₂) : ℝ) * Real.log C_exp +
        (L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ) := by
    dsimp only [P_single]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
    have hl1 : Real.log ((8 * Q * Q : ℕ) : ℝ) ≤ ((8 * Q * Q : ℕ) : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    have hl2 : Real.log (N : ℝ) ≤ (N : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos hN_posR) (by linarith)
    have hl3 : Real.log (C_base * (N : ℝ)) ≤ 2 * Real.sqrt (C_base * (N : ℝ)) := by
      have hsq : Real.sqrt (C_base * (N : ℝ)) ^ 2 = C_base * (N : ℝ) :=
        Real.sq_sqrt (by positivity)
      conv_lhs => rw [← hsq, Real.log_pow]
      have hle := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < C_base * (N : ℝ)))
      push_cast; linarith
    have hcast1 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    have hcast2 : ((2 * L₁ : ℕ) : ℝ) = (2 * L₁ : ℝ) := by push_cast; rfl
    have hcast3 : ((2 * (N * L₂) : ℕ) : ℝ) = (2 * (N * L₂) : ℝ) := by push_cast; rfl
    rw [hcast1, hcast2, hcast3]
    gcongr
  have ht3_le_N : (t : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hMN
  have ht_ge1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_le_t3 : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ ht_ge1R (by decide)
  have hsqrt_t_le_t : Real.sqrt (t : ℝ) ≤ (t : ℝ) := by
    have : Real.sqrt (t : ℝ) ≤ Real.sqrt ((t : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq htR_pos.le] at this
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hsqrt_N_ge : (t : ℝ) * Real.sqrt (t : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : ((t : ℝ) * Real.sqrt (t : ℝ)) ^ 2 = (t : ℝ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt htR_pos.le]; ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (t : ℝ) * Real.sqrt (t : ℝ)), h1]
    exact Real.sqrt_le_sqrt ht3_le_N
  have hN32_ge : (t : ℝ) ^ 4 * Real.sqrt (t : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
    calc
      (t : ℝ) ^ 4 * Real.sqrt (t : ℝ)
        = (t : ℝ) ^ 3 * ((t : ℝ) * Real.sqrt (t : ℝ)) := by ring
      _ ≤ (N : ℝ) * Real.sqrt (N : ℝ) := mul_le_mul ht3_le_N hsqrt_N_ge (by positivity) (by positivity)
  have hterm1 : ((8 * Q * Q : ℕ) : ℝ) / (N : ℝ) ^ 2 ≤ ((8 * Q * Q : ℕ) : ℝ) / Real.sqrt (t : ℝ) := by
    have h1 : Real.sqrt (t : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (t : ℝ) ≤ (N : ℝ) := le_trans ht_le_t3 ht3_le_N
      nlinarith
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr htR_pos) h1
  have hterm2 : 4 * (N : ℝ) / (N : ℝ) ^ 2 ≤ 4 / Real.sqrt (t : ℝ) := by
    rw [sq, mul_div_mul_right _ _ hN_posR.ne']
    have h1 : Real.sqrt (t : ℝ) ≤ (N : ℝ) := le_trans hsqrt_t_le_t (le_trans ht_le_t3 ht3_le_N)
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr htR_pos) h1
  have hterm3 :
      ((2 * L₁ : ℝ) * (2 * Real.sqrt (C_base * (N : ℝ)))) / (N : ℝ) ^ 2 ≤
        (12 * (Q : ℝ) * Real.sqrt C_base) / Real.sqrt (t : ℝ) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ C_base)]
    have hL1R : (L₁ : ℝ) = 2 * (Q : ℝ) * (t : ℝ) ^ 4 := by dsimp only [L₁]; push_cast; ring
    rw [hL1R, div_le_div_iff₀ hN2_pos (Real.sqrt_pos.mpr htR_pos)]
    calc
      2 * (2 * (Q : ℝ) * (t : ℝ) ^ 4) * (2 * (Real.sqrt C_base * Real.sqrt (N : ℝ))) * Real.sqrt (t : ℝ)
        = 8 * (Q : ℝ) * Real.sqrt C_base * ((t : ℝ) ^ 4 * Real.sqrt (t : ℝ)) * Real.sqrt (N : ℝ) := by ring
      _ ≤ 8 * (Q : ℝ) * Real.sqrt C_base * ((N : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := by gcongr
      _ = 8 * (Q : ℝ) * Real.sqrt C_base * (N : ℝ) ^ 2 := by
          rw [mul_assoc (8 * (Q : ℝ) * Real.sqrt C_base), mul_assoc (N : ℝ),
            Real.mul_self_sqrt hN_posR.le, sq]
      _ ≤ 12 * (Q : ℝ) * Real.sqrt C_base * (N : ℝ) ^ 2 := by
          have : 0 ≤ (Q : ℝ) * Real.sqrt C_base * (N : ℝ) ^ 2 := by positivity
          linarith
  have hterm4 :
      ((2 * (N * L₂) : ℝ) * Real.log C_exp) / (N : ℝ) ^ 2 ≤ (6 * Real.log C_exp) / Real.sqrt (t : ℝ) := by
    have hL2R : (L₂ : ℝ) = (t : ℝ) ^ 2 := by dsimp only [L₂]; push_cast; rfl
    rw [hL2R, div_le_div_iff₀ hN2_pos (Real.sqrt_pos.mpr htR_pos)]
    have hlogC_nn : 0 ≤ Real.log C_exp := Real.log_nonneg (by linarith)
    have h1 : (t : ℝ) ^ 2 * Real.sqrt (t : ℝ) ≤ (N : ℝ) :=
      le_trans (by nlinarith [hsqrt_t_le_t]) ht3_le_N
    calc
      2 * ((N : ℝ) * (t : ℝ) ^ 2) * Real.log C_exp * Real.sqrt (t : ℝ)
        = 2 * Real.log C_exp * (N : ℝ) * ((t : ℝ) ^ 2 * Real.sqrt (t : ℝ)) := by ring
      _ ≤ 2 * Real.log C_exp * (N : ℝ) * (N : ℝ) := by gcongr
      _ ≤ 6 * Real.log C_exp * (N : ℝ) ^ 2 := by rw [sq]; nlinarith
  have hterm5 :
      ((L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ)) / (N : ℝ) ^ 2 ≤
        (2 * normz * (K₀ : ℝ)) / Real.sqrt (t : ℝ) := by
    have hL2R : (L₂ : ℝ) = (t : ℝ) ^ 2 := by dsimp only [L₂]; push_cast; rfl
    rw [hL2R, div_le_div_iff₀ hN2_pos (Real.sqrt_pos.mpr htR_pos)]
    have h1 : (t : ℝ) ^ 2 * Real.sqrt (t : ℝ) ≤ (N : ℝ) :=
      le_trans (by nlinarith [hsqrt_t_le_t]) ht3_le_N
    calc
      (t : ℝ) ^ 2 * normz * (K₀ : ℝ) * (N : ℝ) * Real.sqrt (t : ℝ)
        = normz * (K₀ : ℝ) * (N : ℝ) * ((t : ℝ) ^ 2 * Real.sqrt (t : ℝ)) := by ring
      _ ≤ normz * (K₀ : ℝ) * (N : ℝ) * (N : ℝ) := by gcongr
      _ ≤ 2 * normz * (K₀ : ℝ) * (N : ℝ) ^ 2 := by
          have : 0 ≤ normz * (K₀ : ℝ) * (N : ℝ) * (N : ℝ) := by positivity
          rw [sq]; linarith
  have hdiv_log : Real.log 2 ≤ ((d + 1 : ℕ) : ℝ) * (Real.log P_single / (N : ℝ) ^ 2) := by
    have hcast : ((N ^ 2 : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; rfl
    rw [hcast] at hlog_ineq
    rw [← mul_div_assoc, le_div_iff₀ hN2_pos]
    linarith
  have hsum_div : Real.log P_single / (N : ℝ) ^ 2 ≤
      (2 * ((8 * Q * Q : ℕ) : ℝ) + 12 * (Q : ℝ) * Real.sqrt C_base +
        6 * Real.log C_exp + 2 * normz * (K₀ : ℝ) + 4) / Real.sqrt (t : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hlog_P hN2_pos.le
    have hsplit :
        (((8 * Q * Q : ℕ) : ℝ) + 4 * (N : ℝ) +
          (2 * L₁ : ℝ) * (2 * Real.sqrt (C_base * (N : ℝ))) +
          (2 * (N * L₂) : ℝ) * Real.log C_exp +
          (L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ)) / (N : ℝ) ^ 2 =
        ((8 * Q * Q : ℕ) : ℝ) / (N : ℝ) ^ 2 +
        4 * (N : ℝ) / (N : ℝ) ^ 2 +
        ((2 * L₁ : ℝ) * (2 * Real.sqrt (C_base * (N : ℝ)))) / (N : ℝ) ^ 2 +
        ((2 * (N * L₂) : ℝ) * Real.log C_exp) / (N : ℝ) ^ 2 +
        ((L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ)) / (N : ℝ) ^ 2 := by ring
    rw [hsplit] at h1
    have h2 :
        ((8 * Q * Q : ℕ) : ℝ) / Real.sqrt (t : ℝ) + 4 / Real.sqrt (t : ℝ) +
        (12 * (Q : ℝ) * Real.sqrt C_base) / Real.sqrt (t : ℝ) +
        (6 * Real.log C_exp) / Real.sqrt (t : ℝ) +
        (2 * normz * (K₀ : ℝ)) / Real.sqrt (t : ℝ) ≤
        (2 * ((8 * Q * Q : ℕ) : ℝ) + 12 * (Q : ℝ) * Real.sqrt C_base +
          6 * Real.log C_exp + 2 * normz * (K₀ : ℝ) + 4) / Real.sqrt (t : ℝ) := by
      have hpos_st : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr htR_pos
      rw [← add_div, ← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (8 * Q * Q)]) hpos_st.le
    linarith
  calc
    Real.log 2 ≤ ((d + 1 : ℕ) : ℝ) * (Real.log P_single / (N : ℝ) ^ 2) := hdiv_log
    _ ≤ ((d + 1 : ℕ) : ℝ) *
          ((2 * ((8 * Q * Q : ℕ) : ℝ) + 12 * (Q : ℝ) * Real.sqrt C_base +
            6 * Real.log C_exp + 2 * normz * (K₀ : ℝ) + 4) / Real.sqrt (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_div (Nat.cast_nonneg _)
    _ = _ := by ring

/-! ### Step 6b: Grid Schwarz Bound, Nonvanishing Extraction, and Final Bound Combination -/

private lemma gelfond_schwarz_grid {F : ℂ → ℂ} {β : ℂ} {L₁ L₂ Bcoef K₀ : ℕ} {normz : ℝ}
    (hF_diff : Differentiable ℂ F)
    (hgrid_inj : Function.Injective (fun p : ℕ × ℕ => (p.1 : ℂ) + (p.2 : ℂ) * β))
    (hK₀_gt : 3 * (2 + ‖β‖) < (K₀ : ℝ))
    (hK₀_pos : 1 ≤ K₀)
    (hF_ball_bound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ = R →
      ‖F w‖ ≤ ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * R ^ L₁ * Real.exp ((L₂ : ℝ) * normz * R))
    {N : ℕ} (hN1 : 1 ≤ N)
    (hvan : ∀ m n : ℕ, m < N → n < N → F ((m : ℂ) + (n : ℂ) * β) = 0)
    {w₀ : ℂ} (hw₀_norm : ‖w₀‖ ≤ (1 + ‖β‖) * (N : ℝ))
    (hw₀_diff : ∀ m n : ℕ, m < N → n < N → ‖w₀ - ((m : ℂ) + (n : ℂ) * β)‖ ≤ (2 + ‖β‖) * (N : ℝ)) :
    ‖F w₀‖ * (2 : ℝ) ^ (N ^ 2) ≤
      ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((K₀ * N : ℕ) : ℝ) ^ L₁ *
        Real.exp ((L₂ : ℝ) * normz * ((K₀ * N : ℕ) : ℝ)) := by
  classical
  let Sgrid : Finset ℂ :=
    (Finset.range N ×ˢ Finset.range N).image (fun p : ℕ × ℕ => (p.1 : ℂ) + (p.2 : ℂ) * β)
  have hSgrid_card : Sgrid.card = N ^ 2 := by
    rw [Finset.card_image_of_injective _ hgrid_inj, Finset.card_product, Finset.card_range, sq]
  let R : ℝ := ((K₀ * N : ℕ) : ℝ)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hKN_ge1 : 1 ≤ K₀ * N := Nat.mul_pos hK₀_pos hN1
  have hR_pos : 0 < R := Nat.cast_pos.mpr hKN_ge1
  have hR_ge1 : 1 ≤ R := Nat.one_le_cast.mpr hKN_ge1
  have hS_in : ∀ a ∈ Sgrid, ‖a‖ < R := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨⟨m, n⟩, hmn, rfl⟩
    rcases Finset.mem_product.mp hmn with ⟨hm, hn⟩
    have hm' : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hm))
    have hn' : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hn))
    have hna : ‖(m : ℂ) + (n : ℂ) * β‖ ≤ (1 + ‖β‖) * (N : ℝ) := by
      calc
        ‖(m : ℂ) + (n : ℂ) * β‖ ≤ ‖(m : ℂ)‖ + ‖(n : ℂ) * β‖ := norm_add_le _ _
        _ = (m : ℝ) + (n : ℝ) * ‖β‖ := by simp
        _ ≤ (N : ℝ) + (N : ℝ) * ‖β‖ := by gcongr
        _ = (1 + ‖β‖) * (N : ℝ) := by ring
    dsimp only [R]; push_cast
    nlinarith [hK₀_gt, norm_nonneg β]
  have hbound_S := entire_schwarz_finset_bound hF_diff Sgrid
    (fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨⟨m, n⟩, hmn, rfl⟩
      rcases Finset.mem_product.mp hmn with ⟨hm, hn⟩
      exact hvan m n (Finset.mem_range.mp hm) (Finset.mem_range.mp hn))
    hR_pos (by positivity) hS_in (hF_ball_bound R hR_ge1)
    (by dsimp only [R]; push_cast; nlinarith [hK₀_gt, norm_nonneg β])
  have hfactor : ∀ a ∈ Sgrid, 2 * ‖w₀ - a‖ ≤ R - ‖a‖ := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨⟨m, n⟩, hmn, rfl⟩
    rcases Finset.mem_product.mp hmn with ⟨hm, hn⟩
    have hm' : m < N := Finset.mem_range.mp hm
    have hn' : n < N := Finset.mem_range.mp hn
    have hd1 := hw₀_diff m n hm' hn'
    have ha1 : ‖(m : ℂ) + (n : ℂ) * β‖ ≤ (1 + ‖β‖) * (N : ℝ) := by
      calc
        ‖(m : ℂ) + (n : ℂ) * β‖ ≤ ‖(m : ℂ)‖ + ‖(n : ℂ) * β‖ := norm_add_le _ _
        _ = (m : ℝ) + (n : ℝ) * ‖β‖ := by simp
        _ ≤ (N : ℝ) + (N : ℝ) * ‖β‖ := by
          have hmR : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm'.le
          have hnR : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn'.le
          gcongr
        _ = (1 + ‖β‖) * (N : ℝ) := by ring
    dsimp only [R]; push_cast
    nlinarith [hK₀_gt, norm_nonneg β]
  by_cases hFw0 : F w₀ = 0
  · rw [hFw0, norm_zero, zero_mul]; positivity
  · have hprod_pos : 0 < ∏ a ∈ Sgrid, ‖w₀ - a‖ := by
      refine Finset.prod_pos fun a ha => norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
      intro heq
      rcases Finset.mem_image.mp ha with ⟨⟨m, n⟩, hmn, rfl⟩
      rcases Finset.mem_product.mp hmn with ⟨hm, hn⟩
      exact hFw0 (heq ▸ hvan m n (Finset.mem_range.mp hm) (Finset.mem_range.mp hn))
    have hprod_le : (2 : ℝ) ^ (N ^ 2) * ∏ a ∈ Sgrid, ‖w₀ - a‖ ≤ ∏ a ∈ Sgrid, (R - ‖a‖) := by
      rw [← hSgrid_card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact prod_le_prod_nonneg Sgrid (fun _ _ => by positivity) hfactor
    have hstep :
        ‖F w₀‖ * (2 : ℝ) ^ (N ^ 2) * (∏ a ∈ Sgrid, ‖w₀ - a‖) ≤
          (((L₁ * L₂ * Bcoef : ℕ) : ℝ) * R ^ L₁ * Real.exp ((L₂ : ℝ) * normz * R)) *
            (∏ a ∈ Sgrid, ‖w₀ - a‖) := by
      calc
        ‖F w₀‖ * (2 : ℝ) ^ (N ^ 2) * (∏ a ∈ Sgrid, ‖w₀ - a‖)
          = ‖F w₀‖ * ((2 : ℝ) ^ (N ^ 2) * ∏ a ∈ Sgrid, ‖w₀ - a‖) := by ring
        _ ≤ ‖F w₀‖ * ∏ a ∈ Sgrid, (R - ‖a‖) :=
            mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
        _ ≤ _ := hbound_S
    exact le_of_mul_le_mul_right hstep hprod_pos

private lemma gelfond_exists_nonvanishing {F : ℂ → ℂ} {β wstar : ℂ} {L₁ L₂ Bcoef K₀ : ℕ}
    {normz : ℝ} (_hnormz : 0 ≤ normz)
    (hwstar_ne : F wstar ≠ 0)
    (hschwarz : ∀ (N : ℕ), 1 ≤ N →
      (∀ m n : ℕ, m < N → n < N → F ((m : ℂ) + (n : ℂ) * β) = 0) →
      ∀ w₀ : ℂ, ‖w₀‖ ≤ (1 + ‖β‖) * (N : ℝ) →
      (∀ m n : ℕ, m < N → n < N → ‖w₀ - ((m : ℂ) + (n : ℂ) * β)‖ ≤ (2 + ‖β‖) * (N : ℝ)) →
      ‖F w₀‖ * (2 : ℝ) ^ (N ^ 2) ≤
        ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((K₀ * N : ℕ) : ℝ) ^ L₁ *
          Real.exp ((L₂ : ℝ) * normz * ((K₀ * N : ℕ) : ℝ))) :
    ∃ N : ℕ, ∃ m < N, ∃ n < N, F ((m : ℂ) + (n : ℂ) * β) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hvan_all : ∀ m n : ℕ, F ((m : ℂ) + (n : ℂ) * β) = 0 :=
    fun m n => hall (max m n + 1) m (by omega) n (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M₁ : ℝ := ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((K₀ : ℝ) ^ L₁) + 1
  let Nbig : ℕ := Nat.ceil (‖wstar‖ + 1) +
    Nat.ceil ((Real.log (M₁ / ‖F wstar‖ + 2) + (L₁ : ℝ) + (L₂ : ℝ) * normz * (K₀ : ℝ) + 2) / Real.log 2) + 4
  have hNbig1 : 1 ≤ Nbig := by omega
  have hwstar_le : ‖wstar‖ ≤ (Nbig : ℝ) := by
    have : ‖wstar‖ + 1 ≤ (Nat.ceil (‖wstar‖ + 1) : ℝ) := Nat.le_ceil _
    have : (Nat.ceil (‖wstar‖ + 1) : ℝ) ≤ (Nbig : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (‖wstar‖ + 1) ≤ Nbig)
    linarith
  have hbd := hschwarz Nbig hNbig1 (fun m n _ _ => hvan_all m n) wstar
    (by nlinarith [norm_nonneg β])
    (fun m n hm hn => by
      calc
        ‖wstar - ((m : ℂ) + (n : ℂ) * β)‖ ≤ ‖wstar‖ + ‖(m : ℂ) + (n : ℂ) * β‖ := norm_sub_le _ _
        _ ≤ ‖wstar‖ + ((m : ℝ) + (n : ℝ) * ‖β‖) := by
            gcongr; exact le_trans (norm_add_le _ _) (by simp)
        _ ≤ (Nbig : ℝ) + ((Nbig : ℝ) + (Nbig : ℝ) * ‖β‖) := by
            have hmR : (m : ℝ) ≤ (Nbig : ℝ) := Nat.cast_le.mpr hm.le
            have hnR : (n : ℝ) ≤ (Nbig : ℝ) := Nat.cast_le.mpr hn.le
            gcongr
        _ = (2 + ‖β‖) * (Nbig : ℝ) := by ring)
  have hFw_pos : 0 < ‖F wstar‖ := norm_pos_iff.mpr hwstar_ne
  have hNbigR_pos : (0 : ℝ) < (Nbig : ℝ) := Nat.cast_pos.mpr hNbig1
  have hrhs_le :
      ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((K₀ * Nbig : ℕ) : ℝ) ^ L₁ *
        Real.exp ((L₂ : ℝ) * normz * ((K₀ * Nbig : ℕ) : ℝ)) ≤
      M₁ * Real.exp ((L₁ : ℝ) * (Nbig : ℝ) + (L₂ : ℝ) * normz * (K₀ : ℝ) * (Nbig : ℝ)) := by
    have hNpow : ((Nbig : ℝ)) ^ L₁ ≤ Real.exp ((L₁ : ℝ) * (Nbig : ℝ)) := by
      have h1 : (Nbig : ℝ) ≤ Real.exp (Nbig : ℝ) := le_trans (by linarith) (Real.add_one_le_exp (Nbig : ℝ))
      calc
        (Nbig : ℝ) ^ L₁ ≤ (Real.exp (Nbig : ℝ)) ^ L₁ := pow_le_pow_left₀ hNbigR_pos.le h1 L₁
        _ = Real.exp ((L₁ : ℝ) * (Nbig : ℝ)) := by rw [← Real.exp_nat_mul]
    have hM1_ge : ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * (K₀ : ℝ) ^ L₁ ≤ M₁ := by dsimp only [M₁]; linarith
    have hKN_cast : ((K₀ * Nbig : ℕ) : ℝ) = (K₀ : ℝ) * (Nbig : ℝ) := Nat.cast_mul K₀ Nbig
    rw [hKN_cast, mul_pow, Real.exp_add]
    calc
      ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((K₀ : ℝ) ^ L₁ * (Nbig : ℝ) ^ L₁) *
          Real.exp ((L₂ : ℝ) * normz * ((K₀ : ℝ) * (Nbig : ℝ)))
        = (((L₁ * L₂ * Bcoef : ℕ) : ℝ) * (K₀ : ℝ) ^ L₁) * (Nbig : ℝ) ^ L₁ *
            Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (Nbig : ℝ)) := by
          rw [← mul_assoc ((L₂ : ℝ) * normz)]; ring
      _ ≤ M₁ * Real.exp ((L₁ : ℝ) * (Nbig : ℝ)) *
            Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (Nbig : ℝ)) := by gcongr
      _ = M₁ * (Real.exp ((L₁ : ℝ) * (Nbig : ℝ)) * Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (Nbig : ℝ))) := by ring
  have hbd2 := le_trans hbd hrhs_le
  have hdiv2 : (2 : ℝ) ^ (Nbig ^ 2) ≤
      (M₁ / ‖F wstar‖ + 2) * Real.exp ((L₁ : ℝ) * (Nbig : ℝ) + (L₂ : ℝ) * normz * (K₀ : ℝ) * (Nbig : ℝ)) := by
    have h1 := (le_div_iff₀' hFw_pos).mpr hbd2
    have h2 : M₁ / ‖F wstar‖ ≤ M₁ / ‖F wstar‖ + 2 := by linarith
    calc
      (2 : ℝ) ^ (Nbig ^ 2) ≤ M₁ * Real.exp _ / ‖F wstar‖ := h1
      _ = (M₁ / ‖F wstar‖) * Real.exp _ := by ring
      _ ≤ (M₁ / ‖F wstar‖ + 2) * Real.exp _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hM1_pos : 0 < M₁ := by dsimp only [M₁]; positivity
  have hlog2 := Real.log_le_log (by positivity) hdiv2
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog2
  have hNbig_gt :
      (Real.log (M₁ / ‖F wstar‖ + 2) + (L₁ : ℝ) + (L₂ : ℝ) * normz * (K₀ : ℝ) + 2) / Real.log 2 < (Nbig : ℝ) := by
    have h1 := Nat.le_ceil ((Real.log (M₁ / ‖F wstar‖ + 2) + (L₁ : ℝ) + (L₂ : ℝ) * normz * (K₀ : ℝ) + 2) / Real.log 2)
    have h2 : (Nat.ceil ((Real.log (M₁ / ‖F wstar‖ + 2) + (L₁ : ℝ) + (L₂ : ℝ) * normz * (K₀ : ℝ) + 2) / Real.log 2) : ℝ) + 4 ≤ (Nbig : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil _ + 4 ≤ Nbig)
    linarith
  have hmul_gt := (div_lt_iff₀ hlog2_pos).mp hNbig_gt
  have hN_ge1 : (1 : ℝ) ≤ (Nbig : ℝ) := Nat.one_le_cast.mpr hNbig1
  have hsq_ge : (Nbig : ℝ) * (Real.log (M₁ / ‖F wstar‖ + 2) + (L₁ : ℝ) + (L₂ : ℝ) * normz * (K₀ : ℝ) + 2) <
      ((Nbig ^ 2 : ℕ) : ℝ) * Real.log 2 := by
    push_cast; rw [sq]; nlinarith
  have hlogM_nn : 0 ≤ Real.log (M₁ / ‖F wstar‖ + 2) := by
    have h1 : 0 ≤ M₁ / ‖F wstar‖ := by positivity
    exact Real.log_nonneg (by linarith)
  nlinarith

private lemma gelfond_combine_to_P {D Q d M N L₁ L₂ Bcoef K₀ : ℕ}
    {C_E0 C_E1 C_base C_exp normz Cconj : ℝ}
    (hQ_pos : 0 < Q) (hd_pos : 0 < d) (hM_le_N : M ≤ N) (hN_ge1 : 1 ≤ N)
    (hCE0_le : C_E0 ≤ C_base) (hCE1_le : C_E1 ≤ C_exp) (hCE0_nn : 0 ≤ C_E0) (hCE1_nn : 0 ≤ C_E1)
    (hCbase_ge2 : 2 ≤ C_base) (hCexp_ge2 : 2 ≤ C_exp) (hnormz : 0 ≤ normz)
    (hD_le_base : (D : ℝ) ≤ C_base) (hD2_le_exp : (D : ℝ) ^ 2 ≤ C_exp) (hK₀_le_base : (K₀ : ℝ) ≤ C_base)
    (hL1L2_eq : L₁ * L₂ = 2 * Q * M ^ 2)
    (hBcoef_le : (Bcoef : ℝ) ≤ ((4 * Q * N ^ 2 : ℕ) : ℝ) * (C_base * (N : ℝ)) ^ L₁ * C_exp ^ (N * L₂))
    (hCconj_eq : Cconj = ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * (C_E0 * (N : ℝ)) ^ L₁ * C_E1 ^ (N * L₂))
    (hcomb : (2 : ℝ) ^ (N ^ 2) ≤
      (D : ℝ) ^ (L₁ + 2 * N * L₂) * Cconj ^ (d - 1) *
        (((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((K₀ * N : ℕ) : ℝ) ^ L₁ *
          Real.exp ((L₂ : ℝ) * normz * ((K₀ * N : ℕ) : ℝ)))) :
    (2 : ℝ) ^ (N ^ 2) ≤
      (((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4 * (C_base * (N : ℝ)) ^ (2 * L₁) *
        C_exp ^ (2 * (N * L₂)) * Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ))) ^ (d + 1) := by
  let P_single : ℝ :=
    ((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4 * (C_base * (N : ℝ)) ^ (2 * L₁) *
      C_exp ^ (2 * (N * L₂)) * Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ))
  have hL1L2_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ ((2 * Q : ℕ) : ℝ) * (N : ℝ) ^ 2 := by
    rw [hL1L2_eq]; push_cast
    have h1 : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hM_le_N) 2
    gcongr
  have hprod_B : ((L₁ * L₂ * Bcoef : ℕ) : ℝ) ≤
      ((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4 * (C_base * (N : ℝ)) ^ L₁ * C_exp ^ (N * L₂) := by
    have hcast : ((L₁ * L₂ * Bcoef : ℕ) : ℝ) = ((L₁ * L₂ : ℕ) : ℝ) * (Bcoef : ℝ) := by push_cast; ring
    rw [hcast]
    calc
      ((L₁ * L₂ : ℕ) : ℝ) * (Bcoef : ℝ)
        ≤ (((2 * Q : ℕ) : ℝ) * (N : ℝ) ^ 2) *
            (((4 * Q * N ^ 2 : ℕ) : ℝ) * (C_base * (N : ℝ)) ^ L₁ * C_exp ^ (N * L₂)) :=
          mul_le_mul hL1L2_le hBcoef_le (Nat.cast_nonneg _) (by positivity)
      _ = ((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4 * (C_base * (N : ℝ)) ^ L₁ * C_exp ^ (N * L₂) := by
          push_cast; ring
  have hCconj_le_P : Cconj ≤ P_single := by
    rw [hCconj_eq]
    dsimp only [P_single]
    have h2 : (C_E0 * (N : ℝ)) ^ L₁ ≤ (C_base * (N : ℝ)) ^ L₁ :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCE0_le (Nat.cast_nonneg _)) L₁
    have h3 : C_E1 ^ (N * L₂) ≤ C_exp ^ (N * L₂) := pow_le_pow_left₀ hCE1_nn hCE1_le _
    have hexp1 : 1 ≤ Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ)) := Real.one_le_exp (by positivity)
    calc
      ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * (C_E0 * (N : ℝ)) ^ L₁ * C_E1 ^ (N * L₂)
        ≤ (((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4 * (C_base * (N : ℝ)) ^ L₁ * C_exp ^ (N * L₂)) *
            (C_base * (N : ℝ)) ^ L₁ * C_exp ^ (N * L₂) := by gcongr
      _ = ((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4 * (C_base * (N : ℝ)) ^ (2 * L₁) *
            C_exp ^ (2 * (N * L₂)) * 1 := by
          rw [two_mul L₁, two_mul (N * L₂), pow_add, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have hDpow_le_P : (D : ℝ) ^ (L₁ + 2 * N * L₂) ≤ P_single := by
    have h1 : (D : ℝ) ^ (L₁ + 2 * N * L₂) = (D : ℝ) ^ L₁ * ((D : ℝ) ^ 2) ^ (N * L₂) := by
      rw [pow_add, mul_assoc 2 N L₂, pow_mul]
    rw [h1]
    have hD_a : (D : ℝ) ^ L₁ ≤ (C_base * (N : ℝ)) ^ (2 * L₁) := by
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_ge1
      have hbase1 : (D : ℝ) ≤ C_base * (N : ℝ) := by nlinarith
      exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase1 L₁)
        (pow_le_pow_right₀ (by nlinarith) (by omega))
    have hD_b : ((D : ℝ) ^ 2) ^ (N * L₂) ≤ C_exp ^ (2 * (N * L₂)) :=
      le_trans (pow_le_pow_left₀ (by positivity) hD2_le_exp _)
        (pow_le_pow_right₀ (by linarith) (by omega))
    have hpref : (1 : ℝ) ≤ ((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4 := by
      have hq1 : (1 : ℝ) ≤ ((8 * Q * Q : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ 8 * Q * Q)
      have hn1 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ (Nat.one_le_cast.mpr hN_ge1)
      nlinarith
    have hexp1 : 1 ≤ Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ)) := Real.one_le_exp (by positivity)
    dsimp only [P_single]
    calc
      (D : ℝ) ^ L₁ * ((D : ℝ) ^ 2) ^ (N * L₂)
        = 1 * ((D : ℝ) ^ L₁ * ((D : ℝ) ^ 2) ^ (N * L₂)) * 1 := by ring
      _ ≤ (((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4) *
            ((C_base * (N : ℝ)) ^ (2 * L₁) * C_exp ^ (2 * (N * L₂))) *
            Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ)) := by gcongr
      _ = _ := by ring
  have hup_le_P :
      ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((K₀ * N : ℕ) : ℝ) ^ L₁ *
        Real.exp ((L₂ : ℝ) * normz * ((K₀ * N : ℕ) : ℝ)) ≤ P_single := by
    have h2 : ((K₀ * N : ℕ) : ℝ) ^ L₁ ≤ (C_base * (N : ℝ)) ^ L₁ := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hK₀_le_base (Nat.cast_nonneg _)) L₁
    have h3 : C_exp ^ (N * L₂) ≤ C_exp ^ (2 * (N * L₂)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    dsimp only [P_single]
    have h4 : (L₂ : ℝ) * normz * ((K₀ * N : ℕ) : ℝ) = (L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ) := by
      push_cast; ring
    rw [h4]
    calc
      ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((K₀ * N : ℕ) : ℝ) ^ L₁ *
          Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ))
        ≤ (((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4 * (C_base * (N : ℝ)) ^ L₁ * C_exp ^ (N * L₂)) *
            (C_base * (N : ℝ)) ^ L₁ * Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ)) := by gcongr
      _ = ((8 * Q * Q : ℕ) : ℝ) * (N : ℝ) ^ 4 * (C_base * (N : ℝ)) ^ (2 * L₁) *
            C_exp ^ (N * L₂) * Real.exp ((L₂ : ℝ) * normz * (K₀ : ℝ) * (N : ℝ)) := by
          rw [two_mul L₁, pow_add]; ring
      _ ≤ _ := by gcongr
  have hCconj_nn : 0 ≤ Cconj := by rw [hCconj_eq]; positivity
  have hpow_d : P_single * P_single ^ (d - 1) * P_single = P_single ^ (d + 1) := by
    rw [← pow_succ', ← pow_succ]
    congr 1; omega
  calc
    (2 : ℝ) ^ (N ^ 2)
      ≤ (D : ℝ) ^ (L₁ + 2 * N * L₂) * Cconj ^ (d - 1) *
          (((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((K₀ * N : ℕ) : ℝ) ^ L₁ *
            Real.exp ((L₂ : ℝ) * normz * ((K₀ * N : ℕ) : ℝ))) := hcomb
    _ ≤ P_single * P_single ^ (d - 1) * P_single := by gcongr
    _ = P_single ^ (d + 1) := hpow_d

private lemma gelfond_conj_bound {L₁ L₂ Bcoef D N m₀ n₀ : ℕ}
    {Cemb C_E0 C_E1 : ℝ} {βσ ασ γσ : ℂ}
    (c : Fin L₁ → Fin L₂ → ℤ)
    (hc_bd : ∀ j k, |c j k| ≤ (Bcoef : ℤ))
    (hN_ge1 : 1 ≤ N) (hm₀_le : m₀ ≤ N) (hn₀_le : n₀ ≤ N)
    (hCemb_ge1 : 1 ≤ Cemb)
    (hβ : ‖βσ‖ ≤ Cemb) (hα : ‖ασ‖ ≤ Cemb) (hγ : ‖γσ‖ ≤ Cemb)
    (hE0 : (D : ℝ) * (1 + Cemb) ≤ C_E0)
    (hE1 : (D : ℝ) ^ 2 * Cemb ^ 2 ≤ C_E1) :
    (D : ℝ) ^ (L₁ + 2 * N * L₂) *
      ‖∑ j : Fin L₁, ∑ k : Fin L₂,
        (c j k : ℂ) * ((m₀ : ℂ) + (n₀ : ℂ) * βσ) ^ j.val *
          (ασ ^ (k.val * m₀) * γσ ^ (k.val * n₀))‖ ≤
    ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * (C_E0 * (N : ℝ)) ^ L₁ * C_E1 ^ (N * L₂) := by
  have hsum_le :
      ‖∑ j : Fin L₁, ∑ k : Fin L₂,
        (c j k : ℂ) * ((m₀ : ℂ) + (n₀ : ℂ) * βσ) ^ j.val *
          (ασ ^ (k.val * m₀) * γσ ^ (k.val * n₀))‖ ≤
      ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((1 + Cemb) * (N : ℝ)) ^ L₁ * (Cemb ^ 2) ^ (N * L₂) := by
    calc
      ‖∑ j : Fin L₁, ∑ k : Fin L₂,
          (c j k : ℂ) * ((m₀ : ℂ) + (n₀ : ℂ) * βσ) ^ j.val *
            (ασ ^ (k.val * m₀) * γσ ^ (k.val * n₀))‖
        ≤ ∑ j : Fin L₁, ∑ k : Fin L₂,
            ‖(c j k : ℂ) * ((m₀ : ℂ) + (n₀ : ℂ) * βσ) ^ j.val *
              (ασ ^ (k.val * m₀) * γσ ^ (k.val * n₀))‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _j : Fin L₁, ∑ _k : Fin L₂,
            (Bcoef : ℝ) * ((1 + Cemb) * (N : ℝ)) ^ L₁ * (Cemb ^ 2) ^ (N * L₂) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
          have hc1 : ‖(c j k : ℂ)‖ ≤ (Bcoef : ℝ) := by
            rw [Complex.norm_intCast]; exact_mod_cast hc_bd j k
          have hbase : ‖(m₀ : ℂ) + (n₀ : ℂ) * βσ‖ ≤ (1 + Cemb) * (N : ℝ) := by
            calc
              ‖(m₀ : ℂ) + (n₀ : ℂ) * βσ‖
                ≤ ‖(m₀ : ℂ)‖ + ‖(n₀ : ℂ) * βσ‖ := norm_add_le _ _
              _ = (m₀ : ℝ) + (n₀ : ℝ) * ‖βσ‖ := by simp
              _ ≤ (N : ℝ) + (N : ℝ) * Cemb := by
                have hmR : (m₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm₀_le
                have hnR : (n₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn₀_le
                gcongr
              _ = (1 + Cemb) * (N : ℝ) := by ring
          have h1ge : 1 ≤ (1 + Cemb) * (N : ℝ) := by
            have hN1R : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_ge1
            nlinarith
          have hpowj : ‖(m₀ : ℂ) + (n₀ : ℂ) * βσ‖ ^ j.val ≤ ((1 + Cemb) * (N : ℝ)) ^ L₁ :=
            le_trans (pow_le_pow_left₀ (norm_nonneg _) hbase _)
              (pow_le_pow_right₀ h1ge (le_of_lt j.isLt))
          have hkm_le : k.val * m₀ ≤ N * L₂ := by
            have := Nat.mul_le_mul (le_of_lt k.isLt) hm₀_le; linarith
          have hkn_le : k.val * n₀ ≤ N * L₂ := by
            have := Nat.mul_le_mul (le_of_lt k.isLt) hn₀_le; linarith
          have hαp : ‖ασ‖ ^ (k.val * m₀) ≤ Cemb ^ (N * L₂) :=
            le_trans (pow_le_pow_left₀ (norm_nonneg _) hα _) (pow_le_pow_right₀ hCemb_ge1 hkm_le)
          have hγp : ‖γσ‖ ^ (k.val * n₀) ≤ Cemb ^ (N * L₂) :=
            le_trans (pow_le_pow_left₀ (norm_nonneg _) hγ _) (pow_le_pow_right₀ hCemb_ge1 hkn_le)
          have hαγ : ‖ασ‖ ^ (k.val * m₀) * ‖γσ‖ ^ (k.val * n₀) ≤ (Cemb ^ 2) ^ (N * L₂) := by
            calc
              ‖ασ‖ ^ (k.val * m₀) * ‖γσ‖ ^ (k.val * n₀)
                ≤ Cemb ^ (N * L₂) * Cemb ^ (N * L₂) := mul_le_mul hαp hγp (by positivity) (by positivity)
              _ = (Cemb ^ 2) ^ (N * L₂) := by rw [← mul_pow, sq]
          gcongr
      _ = ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((1 + Cemb) * (N : ℝ)) ^ L₁ * (Cemb ^ 2) ^ (N * L₂) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hD_pow :
      (D : ℝ) ^ (L₁ + 2 * N * L₂) = (D : ℝ) ^ L₁ * ((D : ℝ) ^ 2) ^ (N * L₂) := by
    rw [pow_add, mul_assoc 2 N L₂, pow_mul]
  calc
    (D : ℝ) ^ (L₁ + 2 * N * L₂) *
        ‖∑ j : Fin L₁, ∑ k : Fin L₂,
          (c j k : ℂ) * ((m₀ : ℂ) + (n₀ : ℂ) * βσ) ^ j.val *
            (ασ ^ (k.val * m₀) * γσ ^ (k.val * n₀))‖
      ≤ (D : ℝ) ^ (L₁ + 2 * N * L₂) *
          (((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((1 + Cemb) * (N : ℝ)) ^ L₁ * (Cemb ^ 2) ^ (N * L₂)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((L₁ * L₂ * Bcoef : ℕ) : ℝ) *
          (((D : ℝ) * (1 + Cemb)) * (N : ℝ)) ^ L₁ *
          ((D : ℝ) ^ 2 * Cemb ^ 2) ^ (N * L₂) := by
        rw [hD_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        ring
    _ ≤ ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * (C_E0 * (N : ℝ)) ^ L₁ * C_E1 ^ (N * L₂) := by
        have hCE0_nn : 0 ≤ C_E0 := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hE0
        have h1 : ((D : ℝ) * (1 + Cemb)) * (N : ℝ) ≤ C_E0 * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hE0 (Nat.cast_nonneg _)
        gcongr

/-! ### Step 7: Main Theorem — Gelfond–Schneider (100% Unconditional) -/

/-- **Gelfond–Schneider Theorem** (Waldschmidt / Schneider form, 100% unconditional):
If $z \in \mathbb{C} \setminus \{0\}$ and $\beta \in \mathbb{C}$ is algebraic over $\mathbb{Q}$ and
irrational, then $e^z$ and $e^{\beta z}$ cannot both be algebraic over $\mathbb{Q}$. -/
theorem gelfond_schneider {z β : ℂ} (hz : z ≠ 0)
    (hβ_alg : IsAlgebraic ℚ β)
    (hβ_irr : ∀ q : ℚ, (q : ℂ) ≠ β)
    (h1 : IsAlgebraic ℚ (Complex.exp z))
    (h2 : IsAlgebraic ℚ (Complex.exp (β * z))) : False := by
  classical
  let α : ℂ := Complex.exp z
  let γ : ℂ := Complex.exp (β * z)
  obtain ⟨D₁, hD₁, hint₁⟩ := exists_pos_nat_mul_isIntegral hβ_alg
  obtain ⟨D₂, hD₂, hint₂⟩ := exists_pos_nat_mul_isIntegral h1
  obtain ⟨D₃, hD₃, hint₃⟩ := exists_pos_nat_mul_isIntegral h2
  let D : ℕ := D₁ * D₂ * D₃
  have hD_pos : 0 < D := by positivity
  let x₁ : ℂ := (D : ℂ) * β
  let x₂ : ℂ := (D : ℂ) * α
  let x₃ : ℂ := (D : ℂ) * γ
  have hx₁_int : IsIntegral ℤ x₁ := by
    have : x₁ = ((D₂ * D₃ : ℕ) : ℂ) * ((D₁ : ℂ) * β) := by dsimp only [x₁, D]; push_cast; ring
    rw [this]; exact (isIntegral_natCast _).mul hint₁
  have hx₂_int : IsIntegral ℤ x₂ := by
    have : x₂ = ((D₁ * D₃ : ℕ) : ℂ) * ((D₂ : ℂ) * α) := by dsimp only [x₂, D]; push_cast; ring
    rw [this]; exact (isIntegral_natCast _).mul hint₂
  have hx₃_int : IsIntegral ℤ x₃ := by
    have : x₃ = ((D₁ * D₂ : ℕ) : ℂ) * ((D₃ : ℂ) * γ) := by dsimp only [x₃, D]; push_cast; ring
    rw [this]; exact (isIntegral_natCast _).mul hint₃
  obtain ⟨q₁, H₁, hq₁, hH₁, hexp₁⟩ := integral_pow_expand hx₁_int
  obtain ⟨q₂, H₂, hq₂, hH₂, hexp₂⟩ := integral_pow_expand hx₂_int
  obtain ⟨q₃, H₃, hq₃, hH₃, hexp₃⟩ := integral_pow_expand hx₃_int
  let Q : ℕ := q₁ * q₂ * q₃
  have hQ_pos : 0 < Q := by positivity
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({β, α, γ} : Set ℂ)
  have hK_fd : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin (S := {β, α, γ}) ?_
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact isAlgebraic_iff_isIntegral.mp hβ_alg
    · exact isAlgebraic_iff_isIntegral.mp h1
    · exact isAlgebraic_iff_isIntegral.mp h2
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hβK : β ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hαK : α ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hγK : γ ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  let embNorm : (K →ₐ[ℚ] ℂ) → ℝ := fun σ => ‖σ ⟨β, hβK⟩‖ + ‖σ ⟨α, hαK⟩‖ + ‖σ ⟨γ, hγK⟩‖
  have hemb_nn : ∀ σ : K →ₐ[ℚ] ℂ, 0 ≤ embNorm σ := fun σ =>
    add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  let Cemb : ℝ := max 1 (∑ σ : K →ₐ[ℚ] ℂ, embNorm σ)
  have hCemb_ge1 : 1 ≤ Cemb := le_max_left _ _
  have hσ_β : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ⟨β, hβK⟩‖ ≤ Cemb := fun σ =>
    le_trans (by dsimp only [embNorm]; linarith [norm_nonneg (σ ⟨α, hαK⟩), norm_nonneg (σ ⟨γ, hγK⟩)])
      (le_trans (Finset.single_le_sum (fun τ _ => hemb_nn τ) (Finset.mem_univ σ)) (le_max_right _ _))
  have hσ_α : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ⟨α, hαK⟩‖ ≤ Cemb := fun σ =>
    le_trans (by dsimp only [embNorm]; linarith [norm_nonneg (σ ⟨β, hβK⟩), norm_nonneg (σ ⟨γ, hγK⟩)])
      (le_trans (Finset.single_le_sum (fun τ _ => hemb_nn τ) (Finset.mem_univ σ)) (le_max_right _ _))
  have hσ_γ : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ⟨γ, hγK⟩‖ ≤ Cemb := fun σ =>
    le_trans (by dsimp only [embNorm]; linarith [norm_nonneg (σ ⟨β, hβK⟩), norm_nonneg (σ ⟨α, hαK⟩)])
      (le_trans (Finset.single_le_sum (fun τ _ => hemb_nn τ) (Finset.mem_univ σ)) (le_max_right _ _))
  have hgrid_inj : Function.Injective (fun p : ℕ × ℕ => (p.1 : ℂ) + (p.2 : ℂ) * β) := by
    rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ heq
    dsimp only at heq
    by_cases hn : n₁ = n₂
    · subst hn
      have hm : (m₁ : ℂ) = (m₂ : ℂ) := by linear_combination heq
      exact Prod.ext (Nat.cast_injective hm) rfl
    · exfalso
      have hne : ((n₁ : ℂ) - (n₂ : ℂ)) ≠ 0 := by
        intro h0
        exact hn (Nat.cast_injective (sub_eq_zero.mp h0))
      let q : ℚ := ((m₂ : ℚ) - (m₁ : ℚ)) / ((n₁ : ℚ) - (n₂ : ℚ))
      apply hβ_irr q
      dsimp only [q]
      push_cast
      rw [div_eq_iff hne]
      linear_combination -heq
  let K₀ : ℕ := Nat.ceil (3 * (2 + ‖β‖)) + 1
  have hK₀_gt : 3 * (2 + ‖β‖) < (K₀ : ℝ) := by
    have h1 := Nat.le_ceil (3 * (2 + ‖β‖))
    have h2 : (K₀ : ℝ) = (Nat.ceil (3 * (2 + ‖β‖)) : ℝ) + 1 := by dsimp only [K₀]; push_cast; rfl
    linarith
  have hK₀_ge2 : (2 : ℝ) ≤ (K₀ : ℝ) := by linarith [norm_nonneg β]
  let C_A0 : ℕ := D * (D + H₁) + 2
  let C_A1 : ℕ := D * D * H₂ * H₃ + 2
  let C_E0 : ℝ := (D : ℝ) * (1 + Cemb) + (K₀ : ℝ) + 2
  let C_E1 : ℝ := (D : ℝ) ^ 2 * Cemb ^ 2 + Real.exp (‖z‖ * (K₀ : ℝ)) + 2
  have hCE0_ge2 : 2 ≤ C_E0 := by
    dsimp only [C_E0]
    have h1 : 0 ≤ (D : ℝ) * (1 + Cemb) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) K₀]
  have hCE1_ge2 : 2 ≤ C_E1 := by
    dsimp only [C_E1]
    have h1 : 0 ≤ (D : ℝ) ^ 2 * Cemb ^ 2 := by positivity
    linarith [Real.exp_pos (‖z‖ * (K₀ : ℝ))]
  let C_base : ℝ := max (C_A0 : ℝ) C_E0
  let C_exp : ℝ := max (C_A1 : ℝ) C_E1
  have hCbase_ge2 : 2 ≤ C_base := le_trans hCE0_ge2 (le_max_right _ _)
  have hCexp_ge2 : 2 ≤ C_exp := le_trans hCE1_ge2 (le_max_right _ _)
  let C_tot : ℝ :=
    ((d + 1 : ℕ) : ℝ) *
      (2 * ((8 * Q * Q : ℕ) : ℝ) + 12 * (Q : ℝ) * Real.sqrt C_base +
        6 * Real.log C_exp + 2 * ‖z‖ * (K₀ : ℝ) + 4)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let t : ℕ := Nat.ceil ((2 * C_tot / Real.log 2) ^ 2) + 2
  have ht_pos : 0 < t := by omega
  have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hCtot_lt : C_tot / Real.sqrt (t : ℝ) < Real.log 2 := by
    have hCt_nn : 0 ≤ C_tot := by
      dsimp only [C_tot]
      have hlogC : 0 ≤ Real.log C_exp := Real.log_nonneg (by linarith)
      positivity
    have ht_gt : (2 * C_tot / Real.log 2) ^ 2 < (t : ℝ) := by
      have := Nat.le_ceil ((2 * C_tot / Real.log 2) ^ 2)
      have h1 : (t : ℝ) = (Nat.ceil ((2 * C_tot / Real.log 2) ^ 2) : ℝ) + 2 := by
        dsimp only [t]; push_cast; rfl
      linarith
    have hsqrt_gt : 2 * C_tot / Real.log 2 < Real.sqrt (t : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C_tot / Real.log 2)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) ht_gt
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr htR_pos)]
    have hmul := mul_lt_mul_of_pos_right hsqrt_gt hlog2_pos
    rw [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
    linarith
  -- Construct auxiliary polynomial coefficients c via gelfond_aux_construction!
  let M : ℕ := t ^ 3
  let L₁ : ℕ := 2 * Q * t ^ 4
  let L₂ : ℕ := t ^ 2
  let Bcoef : ℕ := 4 * (Q * M ^ 2) * ((C_A0 * M) ^ L₁ * C_A1 ^ (M * L₂))
  obtain ⟨c, hc_ne, hc_bd, hF_zero_M⟩ :=
    gelfond_aux_construction hD_pos hq₁ hq₂ hq₃ hH₁ hH₂ hH₃ ht_pos hexp₁ hexp₂ hexp₃
  let F : ℂ → ℂ := fun w =>
    ∑ j : Fin L₁, ∑ k : Fin L₂, (c j k : ℂ) * w ^ j.val * Complex.exp ((k.val : ℂ) * z * w)
  have hF_diff : Differentiable ℂ F := by
    dsimp only [F]
    refine Differentiable.fun_sum fun j _ => Differentiable.fun_sum fun k _ => ?_
    exact (Differentiable.const_mul (differentiable_id.pow j.val) _).mul ((differentiable_id.const_mul _).cexp)
  obtain ⟨wstar, hwstar_ne⟩ := exp_poly_ne_zero hz c hc_ne
  have hF_ball_bound : ∀ R : ℝ, 1 ≤ R → ∀ w : ℂ, ‖w‖ = R →
      ‖F w‖ ≤ ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * R ^ L₁ * Real.exp ((L₂ : ℝ) * ‖z‖ * R) := by
    intro R hR1 w hwn
    dsimp only [F]
    calc
      ‖∑ j : Fin L₁, ∑ k : Fin L₂, (c j k : ℂ) * w ^ j.val * Complex.exp ((k.val : ℂ) * z * w)‖
        ≤ ∑ j : Fin L₁, ∑ k : Fin L₂, ‖(c j k : ℂ) * w ^ j.val * Complex.exp ((k.val : ℂ) * z * w)‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _j : Fin L₁, ∑ _k : Fin L₂, (Bcoef : ℝ) * R ^ L₁ * Real.exp ((L₂ : ℝ) * ‖z‖ * R) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_mul, norm_pow, hwn, Complex.norm_exp]
          have hc1 : ‖(c j k : ℂ)‖ ≤ (Bcoef : ℝ) := by
            rw [Complex.norm_intCast]; exact_mod_cast hc_bd j k
          have hpow : R ^ j.val ≤ R ^ L₁ := pow_le_pow_right₀ hR1 (le_of_lt j.isLt)
          have hre : (((k.val : ℂ) * z * w).re) ≤ (L₂ : ℝ) * ‖z‖ * R := by
            calc
              (((k.val : ℂ) * z * w).re) ≤ ‖(k.val : ℂ) * z * w‖ := Complex.re_le_norm _
              _ = (k.val : ℝ) * ‖z‖ * R := by simp [hwn]
              _ ≤ (L₂ : ℝ) * ‖z‖ * R := by
                have hk' : (k.val : ℝ) ≤ (L₂ : ℝ) := Nat.cast_le.mpr (le_of_lt k.isLt)
                have : 0 ≤ ‖z‖ * R := by positivity
                nlinarith
          have hexp : Real.exp (((k.val : ℂ) * z * w).re) ≤ Real.exp ((L₂ : ℝ) * ‖z‖ * R) :=
            Real.exp_le_exp.mpr hre
          gcongr
      _ = ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * R ^ L₁ * Real.exp ((L₂ : ℝ) * ‖z‖ * R) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hK₀_pos : 1 ≤ K₀ := by dsimp only [K₀]; omega
  have hschwarz_grid : ∀ (N : ℕ), 1 ≤ N →
      (∀ m n : ℕ, m < N → n < N → F ((m : ℂ) + (n : ℂ) * β) = 0) →
      ∀ w₀ : ℂ, ‖w₀‖ ≤ (1 + ‖β‖) * (N : ℝ) →
      (∀ m n : ℕ, m < N → n < N → ‖w₀ - ((m : ℂ) + (n : ℂ) * β)‖ ≤ (2 + ‖β‖) * (N : ℝ)) →
      ‖F w₀‖ * (2 : ℝ) ^ (N ^ 2) ≤
        ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((K₀ * N : ℕ) : ℝ) ^ L₁ *
          Real.exp ((L₂ : ℝ) * ‖z‖ * ((K₀ * N : ℕ) : ℝ)) :=
    fun N hN1 hvan w₀ hw₀_norm hw₀_diff =>
      gelfond_schwarz_grid hF_diff hgrid_inj hK₀_gt hK₀_pos hF_ball_bound hN1 hvan hw₀_norm hw₀_diff
  have hex_nonvan : ∃ N : ℕ, ∃ m < N, ∃ n < N, F ((m : ℂ) + (n : ℂ) * β) ≠ 0 :=
    gelfond_exists_nonvanishing (norm_nonneg z) hwstar_ne hschwarz_grid
  let N₁ : ℕ := Nat.find hex_nonvan
  have hN₁_spec : ∃ m < N₁, ∃ n < N₁, F ((m : ℂ) + (n : ℂ) * β) ≠ 0 := Nat.find_spec hex_nonvan
  have hM_lt_N₁ : M < N₁ := by
    by_contra hle
    push Not at hle
    rcases hN₁_spec with ⟨m, hm, n, hn, hne⟩
    exact hne (hF_zero_M m n (lt_of_lt_of_le hm hle) (lt_of_lt_of_le hn hle))
  let N : ℕ := N₁ - 1
  have hM_le_N : M ≤ N := by omega
  have hN_ge1 : 1 ≤ N := le_trans (Nat.one_le_pow 3 t ht_pos) hM_le_N
  have hF_zero_N : ∀ m n : ℕ, m < N → n < N → F ((m : ℂ) + (n : ℂ) * β) = 0 := by
    intro m n hm hn
    by_contra hne
    exact Nat.find_min hex_nonvan (by omega : N < N₁) ⟨m, hm, n, hn, hne⟩
  obtain ⟨m₀, hm₀, n₀, hn₀, hF_m0n0_ne⟩ := hN₁_spec
  have hm₀_le : m₀ ≤ N := by omega
  have hn₀_le : n₀ ≤ N := by omega
  let w₀ : ℂ := (m₀ : ℂ) + (n₀ : ℂ) * β
  have hupper := hschwarz_grid N hN_ge1 hF_zero_N w₀
    (by
      calc
        ‖w₀‖ ≤ ‖(m₀ : ℂ)‖ + ‖(n₀ : ℂ) * β‖ := norm_add_le _ _
        _ = (m₀ : ℝ) + (n₀ : ℝ) * ‖β‖ := by simp
        _ ≤ (N : ℝ) + (N : ℝ) * ‖β‖ := by
          have hmR : (m₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm₀_le
          have hnR : (n₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn₀_le
          gcongr
        _ = (1 + ‖β‖) * (N : ℝ) := by ring)
    (fun m n hm hn => by
      have hm_diff : |(m₀ : ℝ) - (m : ℝ)| ≤ (N : ℝ) := by
        rw [abs_le]
        have hm0R : (m₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm₀_le
        have hmR : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm.le
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m₀, Nat.cast_nonneg (α := ℝ) m]
      have hn_diff : |(n₀ : ℝ) - (n : ℝ)| ≤ (N : ℝ) := by
        rw [abs_le]
        have hn0R : (n₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn₀_le
        have hnR : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn.le
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n₀, Nat.cast_nonneg (α := ℝ) n]
      calc
        ‖w₀ - ((m : ℂ) + (n : ℂ) * β)‖
          = ‖(((m₀ : ℝ) - (m : ℝ) : ℝ) : ℂ) + (((n₀ : ℝ) - (n : ℝ) : ℝ) : ℂ) * β‖ := by
            congr 1; dsimp only [w₀]; push_cast; ring
        _ ≤ ‖(((m₀ : ℝ) - (m : ℝ) : ℝ) : ℂ)‖ + ‖(((n₀ : ℝ) - (n : ℝ) : ℝ) : ℂ) * β‖ := norm_add_le _ _
        _ = |(m₀ : ℝ) - (m : ℝ)| + |(n₀ : ℝ) - (n : ℝ)| * ‖β‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (N : ℝ) + (N : ℝ) * ‖β‖ := by gcongr
        _ ≤ (2 + ‖β‖) * (N : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  let ξK : K :=
    ((D : K) ^ (L₁ + 2 * N * L₂)) *
      ∑ j : Fin L₁, ∑ k : Fin L₂,
        (c j k : K) * (((m₀ : K) + (n₀ : K) * ⟨β, hβK⟩) ^ j.val) *
          (⟨α, hαK⟩ ^ (k.val * m₀) * ⟨γ, hγK⟩ ^ (k.val * n₀))
  have hξK_val : (ξK : ℂ) = (D : ℂ) ^ (L₁ + 2 * N * L₂) * F w₀ := by
    change K.val ξK = _
    dsimp only [ξK, F, w₀]
    rw [map_mul, map_pow, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_add, map_pow, map_intCast, map_natCast, IntermediateField.coe_val]
    have hexp_eq : Complex.exp ((k.val : ℂ) * z * ((m₀ : ℂ) + (n₀ : ℂ) * β)) =
        α ^ (k.val * m₀) * γ ^ (k.val * n₀) := by
      dsimp only [α, γ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp_eq]
  have hξK_ne : ξK ≠ 0 := by
    intro h0
    have hval := congrArg Subtype.val h0
    rw [hξK_val] at hval
    have hDne : (D : ℂ) ^ (L₁ + 2 * N * L₂) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos))
    exact hF_m0n0_ne ((mul_eq_zero.mp hval).resolve_left hDne)
  have hξK_int : IsIntegral ℤ (ξK : ℂ) := by
    rw [hξK_val]
    dsimp only [F, w₀]
    rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun j _ => ?_
    rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun k _ => ?_
    have hjle : j.val ≤ L₁ := le_of_lt j.isLt
    have hkm_le : k.val * m₀ ≤ N * L₂ := by
      have := Nat.mul_le_mul (le_of_lt k.isLt) hm₀_le; linarith
    have hkn_le : k.val * n₀ ≤ N * L₂ := by
      have := Nat.mul_le_mul (le_of_lt k.isLt) hn₀_le; linarith
    have hexp_eq : Complex.exp ((k.val : ℂ) * z * ((m₀ : ℂ) + (n₀ : ℂ) * β)) =
        α ^ (k.val * m₀) * γ ^ (k.val * n₀) := by
      dsimp only [α, γ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp_eq]
    have hrew :
        (D : ℂ) ^ (L₁ + 2 * N * L₂) *
          ((c j k : ℂ) * ((m₀ : ℂ) + (n₀ : ℂ) * β) ^ j.val * (α ^ (k.val * m₀) * γ ^ (k.val * n₀))) =
        (c j k : ℂ) * (D : ℂ) ^ (L₁ - j.val) * (D : ℂ) ^ (N * L₂ - k.val * m₀) *
          (D : ℂ) ^ (N * L₂ - k.val * n₀) *
          (((D * m₀ : ℕ) : ℂ) + (n₀ : ℂ) * x₁) ^ j.val * x₂ ^ (k.val * m₀) * x₃ ^ (k.val * n₀) := by
      dsimp only [x₁, x₂, x₃]
      rw [mul_pow, mul_pow]
      have h1 : (((D * m₀ : ℕ) : ℂ) + (n₀ : ℂ) * ((D : ℂ) * β)) ^ j.val =
          (D : ℂ) ^ j.val * ((m₀ : ℂ) + (n₀ : ℂ) * β) ^ j.val := by
        rw [← mul_pow]; congr 1; push_cast; ring
      rw [h1]
      have h2NL : 2 * N * L₂ = N * L₂ + N * L₂ := by ring
      have hexpD : (L₁ - j.val) + j.val + ((N * L₂ - k.val * m₀) + k.val * m₀) +
          ((N * L₂ - k.val * n₀) + k.val * n₀) = L₁ + 2 * N * L₂ := by omega
      calc
        (D : ℂ) ^ (L₁ + 2 * N * L₂) *
            ((c j k : ℂ) * ((m₀ : ℂ) + (n₀ : ℂ) * β) ^ j.val * (α ^ (k.val * m₀) * γ ^ (k.val * n₀)))
          = (D : ℂ) ^ ((L₁ - j.val) + j.val + ((N * L₂ - k.val * m₀) + k.val * m₀) +
              ((N * L₂ - k.val * n₀) + k.val * n₀)) *
            ((c j k : ℂ) * ((m₀ : ℂ) + (n₀ : ℂ) * β) ^ j.val * (α ^ (k.val * m₀) * γ ^ (k.val * n₀))) := by
            rw [hexpD]
        _ = _ := by repeat (rw [pow_add]); ring
    rw [hrew]
    exact (((((((isIntegral_intCast _).mul ((isIntegral_natCast _).pow _)).mul
      ((isIntegral_natCast _).pow _)).mul ((isIntegral_natCast _).pow _)).mul
      (((isIntegral_natCast _).add ((isIntegral_natCast _).mul hx₁_int)).pow _)).mul
      (hx₂_int.pow _)).mul (hx₃_int.pow _))
  let Cconj : ℝ := ((L₁ * L₂ * Bcoef : ℕ) : ℝ) * (C_E0 * (N : ℝ)) ^ L₁ * C_E1 ^ (N * L₂)
  have hCconj_nn : 0 ≤ Cconj := by dsimp only [Cconj]; positivity
  have hconj_bd : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ξK‖ ≤ Cconj := by
    intro σ
    dsimp only [ξK]
    simp only [map_mul, map_pow, map_natCast, map_sum, map_add, map_intCast]
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact gelfond_conj_bound c hc_bd hN_ge1 hm₀_le hn₀_le hCemb_ge1
      (hσ_β σ) (hσ_α σ) (hσ_γ σ)
      (by dsimp only [C_E0]; linarith [Nat.cast_nonneg (α := ℝ) K₀])
      (by dsimp only [C_E1]; linarith [Real.exp_pos (‖z‖ * (K₀ : ℝ))])
  have hlower := liouville_norm_lower_bound hξK_ne hξK_int hCconj_nn hconj_bd
  rw [hξK_val, norm_mul, norm_pow, Complex.norm_natCast] at hlower
  have hcomb :
      (2 : ℝ) ^ (N ^ 2) ≤
        (D : ℝ) ^ (L₁ + 2 * N * L₂) * Cconj ^ (d - 1) *
          (((L₁ * L₂ * Bcoef : ℕ) : ℝ) * ((K₀ * N : ℕ) : ℝ) ^ L₁ *
            Real.exp ((L₂ : ℝ) * ‖z‖ * ((K₀ * N : ℕ) : ℝ))) := by
    calc
      (2 : ℝ) ^ (N ^ 2) = 1 * (2 : ℝ) ^ (N ^ 2) := (one_mul _).symm
      _ ≤ ((D : ℝ) ^ (L₁ + 2 * N * L₂) * ‖F w₀‖ * Cconj ^ (d - 1)) * (2 : ℝ) ^ (N ^ 2) :=
          mul_le_mul_of_nonneg_right hlower (by positivity)
      _ = (D : ℝ) ^ (L₁ + 2 * N * L₂) * Cconj ^ (d - 1) * (‖F w₀‖ * (2 : ℝ) ^ (N ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hupper (by positivity)
  have hD_le_base : (D : ℝ) ≤ C_base := by
    refine le_trans ?_ (le_max_right (C_A0 : ℝ) C_E0)
    dsimp only [C_E0]
    have h1 : (D : ℝ) ≤ (D : ℝ) * (1 + Cemb) := by
      simpa using mul_le_mul_of_nonneg_left (by linarith only [hCemb_ge1] : (1 : ℝ) ≤ 1 + Cemb) (Nat.cast_nonneg D)
    linarith only [h1, Nat.cast_nonneg (α := ℝ) K₀]
  have hD2_le_exp : (D : ℝ) ^ 2 ≤ C_exp := by
    refine le_trans ?_ (le_max_right (C_A1 : ℝ) C_E1)
    dsimp only [C_E1]
    have h1 : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 * Cemb ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hCemb_ge1 (n := 2)) (sq_nonneg (D : ℝ))
    linarith only [h1, Real.exp_pos (‖z‖ * (K₀ : ℝ))]
  have hK₀_le_base : (K₀ : ℝ) ≤ C_base := by
    refine le_trans ?_ (le_max_right (C_A0 : ℝ) C_E0)
    dsimp only [C_E0]
    have h1 : 0 ≤ (D : ℝ) * (1 + Cemb) := mul_nonneg (Nat.cast_nonneg D) (by linarith only [hCemb_ge1])
    linarith only [h1]
  have hBcoef_le : (Bcoef : ℝ) ≤
      ((4 * Q * N ^ 2 : ℕ) : ℝ) * (C_base * (N : ℝ)) ^ L₁ * C_exp ^ (N * L₂) := by
    dsimp only [Bcoef]
    have hM_le_NR : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hM_le_N
    have hML2 : M * L₂ ≤ N * L₂ := Nat.mul_le_mul_right L₂ hM_le_N
    have h1 : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_NR 2
    have h2 : ((C_A0 : ℝ) * (M : ℝ)) ^ L₁ ≤ (C_base * (N : ℝ)) ^ L₁ :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul (le_max_left _ _) hM_le_NR (Nat.cast_nonneg _) (by positivity)) L₁
    have h3 : (C_A1 : ℝ) ^ (M * L₂) ≤ C_exp ^ (N * L₂) :=
      le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_left _ _) _)
        (pow_le_pow_right₀ (by linarith only [hCexp_ge2]) hML2)
    have hcast : ((4 * (Q * M ^ 2) * ((C_A0 * M) ^ L₁ * C_A1 ^ (M * L₂)) : ℕ) : ℝ) =
        ((4 * Q : ℕ) : ℝ) * (M : ℝ) ^ 2 * ((C_A0 : ℝ) * (M : ℝ)) ^ L₁ * (C_A1 : ℝ) ^ (M * L₂) := by
      push_cast; ring
    have hcastR : ((4 * Q * N ^ 2 : ℕ) : ℝ) = ((4 * Q : ℕ) : ℝ) * (N : ℝ) ^ 2 := by
      push_cast; ring
    rw [hcast, hcastR]
    gcongr
  have hL1L2_eq : L₁ * L₂ = 2 * Q * M ^ 2 := by dsimp only [L₁, L₂, M]; ring
  have h2_le_Pd := gelfond_combine_to_P hQ_pos hd_pos hM_le_N hN_ge1
    (le_max_right (C_A0 : ℝ) C_E0) (le_max_right (C_A1 : ℝ) C_E1)
    (by linarith only [hCE0_ge2]) (by linarith only [hCE1_ge2]) hCbase_ge2 hCexp_ge2 (norm_nonneg z)
    hD_le_base hD2_le_exp hK₀_le_base hL1L2_eq hBcoef_le rfl hcomb
  have hfinal := gelfond_final_log_bound (Q := Q) (d := d) (t := t) (N := N) (K₀ := K₀)
    (C_base := C_base) (C_exp := C_exp) (normz := ‖z‖)
    hQ_pos ht_pos hM_le_N hCbase_ge2 hCexp_ge2 (norm_nonneg z) h2_le_Pd
  linarith only [hCtot_lt, hfinal]

end CycleUniformMixing
