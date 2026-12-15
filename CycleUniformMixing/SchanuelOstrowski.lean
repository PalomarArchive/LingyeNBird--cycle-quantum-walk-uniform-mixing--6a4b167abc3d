module

public import CycleUniformMixing.Basic
public import CycleUniformMixing.ParallelCosine

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic

/-!
# Schanuel–UFD–Ostrowski Exclusion of All Odd Cycles $C_n$ ($n \ge 5$ Odd)

Self-contained Lean 4.36 `module` proving:

> **Theorem (`no_uniform_mixing_odd_cycle_of_schanuel`)**: Assuming `SchanuelConjecture`
> (definitionally identical to `OAI.NumberTheory.Transcendence.schanuel`), for every odd
> integer $n \ge 5$, the cycle graph $C_n$ does not admit instantaneous uniform mixing.

Proof structure:
1. **Explicit $\mathbb{Z}$-basis** (`odd_cycle_zbasis`): For all odd $n \ge 5$ (including all
   non-squarefree odd $n$), $\mu_a = \theta_1^a$ ($0 \le a < r = \varphi(n)/2$, $r \ge 2$) is
   $\mathbb{Q}$-linearly independent and expresses every $\theta_k$ with integer coordinates $c_k \in \mathbb{Z}^r$.
2. **Schanuel $\to$ Principal UFD Kernel** (`schanuel_exists_algIndep_codim1`, `ufd_principal_kernel`):
   `SchanuelConjecture` implies $\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(t) \ge r - 1$, yielding an
   algebraically independent subset $\{t_a : a \neq b_0\}$ and an irreducible $Q \in \mathbb{Q}[X_0,\dots,X_{r-1}]$
   ($|\operatorname{supp}(Q)| \ge 2$) dividing every cleared-denominator autocorrelation polynomial $G_s$.
3. **Elementary Lexicographic Ostrowski Lemma** (`exists_ostrowski_weight`, `mul_support_two_minimizers`):
   Moment-curve avoidance + finite minimum constructs $w \in \mathbb{Q}^r$ such that every $G_s$ attains
   $\min \langle w, \cdot \rangle$ at $\ge 2$ distinct indices, while only pairwise $\mathbb{Q}$-parallel
   eigenvalue differences can tie under $w$.
4. **Parallel Cosine Zero-Exceptions + Group-Theoretic Step 5** (`unique_difference_odd`):
   `no_parallel_cosine_diff_odd` leaves at most one tie among $\{0, \dots, (n-1)/2\}$, forcing some
   nonzero shift $s \in \mathbb{Z}/n\mathbb{Z}$ to achieve $\min_k(a(k) - a(k+s))$ uniquely, contradiction!
-/

@[expose] public section

namespace CycleUniformMixing

open Complex Polynomial MvPolynomial IntermediateField BigOperators
open scoped Cardinal

/-! ### Step 1: Explicit $\mathbb{Z}$-Basis $\mu_a = \theta_1^a$ for All Odd $n \ge 5$ -/

private lemma totient_ge_four_of_odd_ge_five {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    4 ≤ Nat.totient n := by
  by_cases h3pow : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 5 ≤ p
  · rcases h3pow with ⟨p, hp, hdvd, hp5⟩
    have hle : Nat.totient p ≤ Nat.totient n :=
      Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hdvd)
    rw [Nat.totient_prime hp] at hle
    omega
  · push Not at h3pow
    -- Every prime factor of odd n ≥ 5 is < 5, hence = 3! So n is a power of 3 with n ≥ 9, so 9 ∣ n!
    have hprime_eq3 : ∀ p : ℕ, p.Prime → p ∣ n → p = 3 := by
      intro p hp hdvd
      have hp5 : p < 5 := h3pow p hp hdvd
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
      have := hp.two_le
      interval_cases p
      · exact absurd rfl hp2
      · rfl
      · exact absurd hp (by decide)
    -- n = 3^k for some k ≥ 2 (since n ≥ 5), so 9 ∣ n
    have h3dvd : 3 ∣ n := by
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      rwa [← hprime_eq3 p hp hdvd]
    rcases h3dvd with ⟨m, rfl⟩
    have hm2 : 2 ≤ m := by omega
    have h3m : 3 ∣ m := by
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hp3 := hprime_eq3 p hp (dvd_mul_of_dvd_right hdvd 3)
      rwa [← hp3]
    have h9dvd : 9 ∣ 3 * m := by
      rcases h3m with ⟨k, rfl⟩
      exact ⟨k, by ring⟩
    have hle : Nat.totient 9 ≤ Nat.totient (3 * m) :=
      Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd h9dvd)
    have hφ9 : Nat.totient 9 = 6 := by decide
    omega

private lemma even_totient_of_ge_three {n : ℕ} (hn : 3 ≤ n) : Even (Nat.totient n) :=
  Nat.totient_even (by omega)

private lemma finrank_adjoin_cycleEig1 {n : ℕ} (hn : 3 ≤ n) :
    2 * Module.finrank ℚ (IntermediateField.adjoin ℚ ({(cycleEig n 1 : ℂ)} : Set ℂ)) = Nat.totient n := by
  have hn0 : 0 < n := by omega
  let ζ : ℂ := cycleZeta n
  let θ₁ : ℂ := (cycleEig n 1 : ℂ)
  let K := IntermediateField.adjoin ℚ ({θ₁} : Set ℂ)
  let L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have hζ_int : IsIntegral ℚ ζ := by
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [ζ, (cycleZeta_isPrimitiveRoot (by omega : n ≠ 0)).pow_eq_one]
  have hθ₁_mem : θ₁ ∈ L := by
    have h1 : θ₁ = ζ + ζ⁻¹ := by
      dsimp only [θ₁, ζ]
      simpa using cycleEig_eq_zeta_add_inv n 1
    rw [h1]
    have hζL : ζ ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)
    exact add_mem hζL (inv_mem hζL)
  have hKL : K ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx; rw [Set.mem_singleton_iff] at hx; exact hx ▸ hθ₁_mem
  let E := IntermediateField.adjoin K ({ζ} : Set ℂ)
  have hEL : E.restrictScalars ℚ = L := by
    apply le_antisymm
    · intro x hx
      have hsub : E ≤ IntermediateField.extendScalars hKL := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy; rw [Set.mem_singleton_iff] at hy; rw [hy]
        exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)
      exact hsub hx
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]
      exact IntermediateField.subset_adjoin K _ (Set.mem_singleton ζ)
  -- [E : K] = 2 because ζ satisfies X^2 - θ₁ X + 1 = 0 and ζ ∉ K (since K ⊆ ℝ, Im(ζ) > 0)!
  have hζ_intK : IsIntegral K ζ := hζ_int.tower_top
  let P2 : K[X] := Polynomial.X ^ 2 - Polynomial.C ⟨θ₁, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton θ₁)⟩ * Polynomial.X + 1
  have hP2_mon : P2.Monic := by
    dsimp only [P2]
    have hdeg1 : (Polynomial.C (⟨θ₁, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton θ₁)⟩ : K) * Polynomial.X).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp)
    have hdeg_sub : (Polynomial.X ^ 2 - Polynomial.C (⟨θ₁, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton θ₁)⟩ : K) * Polynomial.X).Monic :=
      (Polynomial.monic_X_pow 2).sub_of_left (by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega : _ < 2)))
    exact hdeg_sub.add_of_left (by
      rw [Polynomial.degree_one]
      have hdeg2 : (Polynomial.X ^ 2 - Polynomial.C (⟨θ₁, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton θ₁)⟩ : K) * Polynomial.X).degree = 2 := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt]
        · exact Polynomial.degree_X_pow 2
        · rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega : _ < 2))
      rw [hdeg2]; decide)
  have hP2_root : Polynomial.aeval ζ P2 = 0 := by
    dsimp only [P2]
    simp only [map_add, map_sub, map_pow, map_mul, map_one, Polynomial.aeval_X, Polynomial.aeval_C]
    have hθ : θ₁ = ζ + ζ⁻¹ := by dsimp only [θ₁, ζ]; simpa using cycleEig_eq_zeta_add_inv n 1
    have hζne : ζ ≠ 0 := Complex.exp_ne_zero _
    change ζ ^ 2 - θ₁ * ζ + 1 = 0
    rw [hθ]
    field_simp [hζne]
    ring
  have hfin_le2 : Module.finrank K E ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hζ_intK]
    have hdvd := minpoly.dvd K ζ hP2_root
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hP2_mon.ne_zero
    have hP2_deg : P2.natDegree = 2 := by
      have hdeg_sub : (Polynomial.X ^ 2 - Polynomial.C (⟨θ₁, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton θ₁)⟩ : K) * Polynomial.X).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp)
      dsimp only [P2]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hdeg_sub
      · rw [hdeg_sub]; simp
    exact hP2_deg ▸ hdeg_le
  have hζ_not_K : ζ ∉ K := by
    -- Every element of K = ℚ(θ₁) is real (Im = 0), whereas Im(ζ) = sin(2π/n) > 0!
    have hK_real : ∀ x ∈ K, x.im = 0 := by
      let Rfield : IntermediateField ℚ ℂ :=
        { toSubalgebra :=
            { carrier := Set.range ((↑) : ℝ → ℂ)
              mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by simp⟩
              one_mem' := ⟨1, by simp⟩
              add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp⟩
              zero_mem' := ⟨0, by simp⟩
              algebraMap_mem' := fun q => ⟨(q : ℝ), by simp⟩ }
          inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, by simp⟩ }
      have hsub : K ≤ Rfield := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]
        exact ⟨cycleEig n 1, rfl⟩
      intro x hx
      rcases hsub hx with ⟨r, hr⟩
      rw [← hr]; simp
    intro hmem
    have him0 : ζ.im = 0 := hK_real ζ hmem
    have hζ_exp : ζ = Complex.exp ((2 * Real.pi / (n : ℝ) : ℝ) * Complex.I) := by
      dsimp only [ζ, cycleZeta]; congr 1; push_cast; ring
    rw [hζ_exp, Complex.exp_mul_I] at him0
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, Complex.cos_ofReal_im, Complex.sin_ofReal_re] at him0
    have hpos : 0 < Real.sin (2 * Real.pi / (n : ℝ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) (Nat.cast_pos.mpr hn0)) ?_
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hn0)]
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    exact hpos.ne' him0
  have hfin_ge2 : 2 ≤ Module.finrank K E := by
    rw [IntermediateField.adjoin.finrank hζ_intK]
    by_contra hlt
    have hdeg_le1 : (minpoly K ζ).natDegree ≤ 1 := by omega
    have hdeg_pos : 0 < (minpoly K ζ).natDegree := minpoly.natDegree_pos hζ_intK
    have hdeg1 : (minpoly K ζ).natDegree = 1 := by omega
    have hmon := minpoly.monic hζ_intK
    have hroot := minpoly.aeval K ζ
    rw [Polynomial.aeval_eq_sum_range, hdeg1, Finset.sum_range_succ, Finset.sum_range_one] at hroot
    have hlc : (minpoly K ζ).coeff 1 = 1 := hdeg1 ▸ hmon.coeff_natDegree
    rw [hlc] at hroot
    simp only [Algebra.smul_def, pow_zero, mul_one, pow_one, map_one, one_mul] at hroot
    have hζ_eq : ζ = -((minpoly K ζ).coeff 0 : ℂ) := eq_neg_of_add_eq_zero_right hroot
    apply hζ_not_K
    rw [hζ_eq]
    exact neg_mem ((minpoly K ζ).coeff 0).2
  have hfin2 : Module.finrank K E = 2 := le_antisymm hfin_le2 hfin_ge2
  have htower := Module.finrank_mul_finrank ℚ K E
  have hfinL : Module.finrank ℚ E = Nat.totient n := by
    have heq : Module.finrank ℚ E = Module.finrank ℚ L := by
      have : E.restrictScalars ℚ = L := hEL
      rw [← this]; rfl
    rw [heq]
    have hmin : minpoly ℚ ζ = Polynomial.cyclotomic n ℚ := by
      have hprim := cycleZeta_isPrimitiveRoot (by omega : n ≠ 0)
      have hroot : Polynomial.aeval ζ (Polynomial.cyclotomic n ℚ) = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
        exact hprim.isRoot_cyclotomic hn0
      exact (minpoly.eq_of_irreducible_of_monic
        (Polynomial.cyclotomic.irreducible_rat hn0) hroot
        (Polynomial.cyclotomic.monic n ℚ)).symm
    rw [IntermediateField.adjoin.finrank hζ_int, hmin, Polynomial.natDegree_cyclotomic]
  rw [hfin2, hfinL] at htower
  linarith

/-- Step 1: For every odd $n \ge 5$, $\mu_a = \theta_1^a$ ($0 \le a < r = \varphi(n)/2$, $r \ge 2$)
forms a $\mathbb{Q}$-linearly independent $\mathbb{Z}$-spanning family for all eigenvalues $\theta_k$
of $C_n$ (valid for ALL odd $n \ge 5$, including non-squarefree $n$). -/
private lemma odd_cycle_zbasis {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    let r := Nat.totient n / 2
    2 ≤ r ∧
    LinearIndependent ℚ (fun a : Fin r => (cycleEig n 1 : ℂ) ^ a.val) ∧
    ∃ c : ZMod n → Fin r → ℤ,
      (∀ k : ZMod n, (cycleEig n k.val : ℂ) = ∑ a : Fin r, (c k a : ℂ) * (cycleEig n 1 : ℂ) ^ a.val) ∧
      (∀ k : ZMod n, c (-k) = c k) := by
  have : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  let r : ℕ := Nat.totient n / 2
  have hφ4 := totient_ge_four_of_odd_ge_five hn hodd
  have hφ_even := even_totient_of_ge_three hn3
  have hr2 : 2 ≤ r := by
    rcases hφ_even with ⟨k, hk⟩
    dsimp only [r]; omega
  have h2r : 2 * r = Nat.totient n := by
    rcases hφ_even with ⟨k, hk⟩
    dsimp only [r]; omega
  let θ₁ : ℂ := (cycleEig n 1 : ℂ)
  have hθ₁_intZ : IsIntegral ℤ θ₁ := by
    have hζZ : IsIntegral ℤ (cycleZeta n) := by
      refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
      simp [(cycleZeta_isPrimitiveRoot (by omega : n ≠ 0)).pow_eq_one]
    have hinv : (cycleZeta n)⁻¹ = cycleZeta n ^ (n - 1) :=
      (eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ, Nat.sub_add_cancel (by omega),
          (cycleZeta_isPrimitiveRoot (by omega : n ≠ 0)).pow_eq_one])).symm
    have h1 : θ₁ = cycleZeta n + cycleZeta n ^ (n - 1) := by
      dsimp only [θ₁]
      rw [← hinv]
      simpa using cycleEig_eq_zeta_add_inv n 1
    rw [h1]
    exact hζZ.add (hζZ.pow _)
  have hθ₁_intQ : IsIntegral ℚ θ₁ := hθ₁_intZ.tower_top
  have hfin_r : Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ₁} : Set ℂ)) = r := by
    have h2 := finrank_adjoin_cycleEig1 hn3
    dsimp only [θ₁]
    omega
  have hdeg_r : (minpoly ℚ θ₁).natDegree = r := by
    rwa [IntermediateField.adjoin.finrank hθ₁_intQ] at hfin_r
  -- Linear independence of {1, θ₁, ..., θ₁^(r-1)} over ℚ
  let hpb := IntermediateField.adjoin.powerBasis hθ₁_intQ
  have hli : LinearIndependent ℚ (fun a : Fin r => θ₁ ^ a.val) := by
    have hli0 := hpb.basis.linearIndependent
    have hdim : hpb.dim = r := by
      dsimp only [hpb]
      rw [IntermediateField.adjoin.powerBasis_dim hθ₁_intQ, hdeg_r]
    have hcomp : LinearIndependent ℚ (fun a : Fin r => (hpb.gen : ℂ) ^ a.val) := by
      have heq : (fun a : Fin r => (hpb.gen : ℂ) ^ a.val) =
          (IntermediateField.val _) ∘ (fun a : Fin r => hpb.basis (Fin.cast hdim.symm a)) := by
        funext a; simp [PowerBasis.basis_eq_pow]
      rw [heq]
      exact LinearIndependent.map'
        (hli0.comp (Fin.cast hdim.symm) (Fin.cast_injective _))
        (IntermediateField.val _).toLinearMap
        (LinearMap.ker_eq_bot.mpr (IntermediateField.val _).injective)
    have hgen : (hpb.gen : ℂ) = θ₁ := by dsimp only [hpb]; simp
    simpa [hgen] using hcomp
  -- Minimal polynomial of θ₁ over ℤ has degree r (by Gauss's lemma / IntegrallyClosed ℤ)!
  have hminZ_mon : (minpoly ℤ θ₁).Monic := minpoly.monic hθ₁_intZ
  have hminZ_deg : (minpoly ℤ θ₁).natDegree = r := by
    have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) hθ₁_intZ
    have hdeg1 : ((minpoly ℤ θ₁).map (algebraMap ℤ ℚ)).natDegree = (minpoly ℤ θ₁).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) _
    rw [← hdeg_r, hmap, hdeg1]
  -- Every power θ₁^m is a ℤ-linear combination of {1, θ₁, ..., θ₁^(r-1)}!
  have hpow_span : ∀ m : ℕ, ∃ u : Fin r → ℤ, θ₁ ^ m = ∑ a : Fin r, (u a : ℂ) * θ₁ ^ a.val := by
    intro m
    -- Polynomial division of X^m by monic (minpoly ℤ θ₁) in ℤ[X]!
    let R := (Polynomial.X ^ m : ℤ[X]) %ₘ (minpoly ℤ θ₁)
    refine ⟨fun a => R.coeff a.val, ?_⟩
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ m : ℤ[X]) (minpoly ℤ θ₁)
    have hev := congrArg (Polynomial.aeval θ₁) hdiv
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, minpoly.aeval, zero_mul, add_zero] at hev
    rw [← hev]
    have hRdeg : R.natDegree < r := by
      by_cases hR0 : R = 0
      · rw [hR0, Polynomial.natDegree_zero]; omega
      · have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ m : ℤ[X]) hminZ_mon
        rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hminZ_mon.ne_zero] at hlt
        exact hminZ_deg ▸ (WithBot.coe_lt_coe.mp hlt)
    rw [Polynomial.aeval_eq_sum_range' hRdeg, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => by simp only [Algebra.smul_def, eq_intCast]
  -- Every θ_k (k : ℕ) is a ℤ-linear combination of {1, θ₁, ..., θ₁^(r-1)} via Chebyshev recurrence!
  have hcheb : ∀ m : ℕ, ∃ u : Fin r → ℤ, (cycleEig n m : ℂ) = ∑ a : Fin r, (u a : ℂ) * θ₁ ^ a.val := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 =>
        refine ⟨fun a => if a.val = 0 then 2 else 0, ?_⟩
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [cycleEig]
        · intro a _ ha
          have : a.val ≠ 0 := fun h => ha (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      | 1 =>
        refine ⟨fun a => if a.val = 1 then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · simp [θ₁]
        · intro a _ ha
          have : a.val ≠ 1 := fun h => ha (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      | k + 2 =>
        obtain ⟨u1, hu1⟩ := ih (k + 1) (by omega)
        obtain ⟨u0, hu0⟩ := ih k (by omega)
        -- θ_{k+2} = θ₁ * θ_{k+1} - θ_k!
        have hrec : (cycleEig n (k + 2) : ℂ) = θ₁ * (cycleEig n (k + 1) : ℂ) - (cycleEig n k : ℂ) := by
          dsimp only [θ₁]
          rw [cycleEig_eq_zeta_add_inv, cycleEig_eq_zeta_add_inv, cycleEig_eq_zeta_add_inv,
            cycleEig_eq_zeta_add_inv]
          have hζne : cycleZeta n ≠ 0 := Complex.exp_ne_zero _
          have h1 : (cycleZeta n ^ (k + 2))⁻¹ = (cycleZeta n ^ (k + 1))⁻¹ * (cycleZeta n)⁻¹ := by
            rw [pow_succ, mul_inv]
          have h2 : (cycleZeta n ^ (k + 1))⁻¹ * cycleZeta n = (cycleZeta n ^ k)⁻¹ := by
            rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hζne, mul_one]
          have h3 : cycleZeta n ^ (k + 1) * (cycleZeta n)⁻¹ = cycleZeta n ^ k := by
            rw [pow_succ, mul_assoc, mul_inv_cancel₀ hζne, mul_one]
          rw [pow_one, h1, pow_succ (cycleZeta n) (k + 1)]
          linear_combination -h2 - h3
        -- Multiply u1 by θ₁ using hpow_span for θ₁^(a.val + 1)!
        choose v hv using fun a : Fin r => hpow_span (a.val + 1)
        refine ⟨fun b => (∑ a : Fin r, u1 a * v a b) - u0 b, ?_⟩
        rw [hrec, hu1, hu0, Finset.mul_sum]
        have hmul_rew :
            ∑ a : Fin r, θ₁ * ((u1 a : ℂ) * θ₁ ^ a.val) =
              ∑ b : Fin r, ((∑ a : Fin r, u1 a * v a b : ℤ) : ℂ) * θ₁ ^ b.val := by
          have h1 : ∑ a : Fin r, θ₁ * ((u1 a : ℂ) * θ₁ ^ a.val) =
              ∑ a : Fin r, ∑ b : Fin r, ((u1 a * v a b : ℤ) : ℂ) * θ₁ ^ b.val := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hpa : θ₁ * ((u1 a : ℂ) * θ₁ ^ a.val) = (u1 a : ℂ) * θ₁ ^ (a.val + 1) := by
              rw [pow_succ]; ring
            rw [hpa, hv a, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by push_cast; ring
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by rw [Int.cast_sum, Finset.sum_mul]
        rw [hmul_rew, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by push_cast; ring
  choose cNat hcNat using hcheb
  let c : ZMod n → Fin r → ℤ := fun k => cNat k.val
  refine ⟨hr2, hli, c, fun k => hcNat k.val, ?_⟩
  intro k
  funext a
  have heq_sum : ∑ b : Fin r, ((c (-k) b - c k b : ℚ) : ℂ) * θ₁ ^ b.val = 0 := by
    have h1 : (cycleEig n (-k).val : ℂ) = (cycleEig n k.val : ℂ) :=
      congrArg Complex.ofReal (cycleEig_zmod_neg k)
    rw [hcNat (-k).val, hcNat k.val] at h1
    have h2 : (∑ b : Fin r, (c (-k) b : ℂ) * θ₁ ^ b.val) - (∑ b : Fin r, (c k b : ℂ) * θ₁ ^ b.val) = 0 :=
      sub_eq_zero.mpr h1
    rw [← Finset.sum_sub_distrib] at h2
    simpa [c, sub_mul] using h2
  have hlin' : ∑ b : Fin r, ((c (-k) b - c k b : ℤ) : ℚ) • θ₁ ^ b.val = 0 := by
    simpa [Algebra.smul_def] using heq_sum
  have h0 := Fintype.linearIndependent_iff.mp hli (fun b => ((c (-k) b - c k b : ℤ) : ℚ)) hlin' a
  exact sub_eq_zero.mp (Int.cast_eq_zero.mp h0)

/-! ### Step 2: `SchanuelConjecture` $\implies$ Codimension-1 Algebraic Independence $\implies$ UFD Principal Kernel -/

/-- Any intermediate field $E \subseteq \mathbb{C}$ generated over a subfield $F$ by a set $S$ is
algebraic over the polynomial subalgebra $F[S]$ (every element is a quotient of two elements of $F[S]$). -/
private lemma isAlgebraic_adjoin_of_intermediateField {F E : IntermediateField ℚ ℂ}
    (hFE : F ≤ E) (s : Set E)
    (hgen : ∀ x : ℂ, x ∈ E → x ∈ IntermediateField.adjoin ℚ (F.carrier ∪ Subtype.val '' s)) :
    letI : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
    Algebra.IsAlgebraic (Algebra.adjoin F s) E := by
  classical
  let _ : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
  let A : Subalgebra F E := Algebra.adjoin F s
  -- The set of quotients a / b (a, b ∈ A, b ≠ 0) forms an IntermediateField ℚ ℂ containing F and s!
  let Q : IntermediateField ℚ ℂ :=
    { carrier := {y : ℂ | ∃ a b : A, ((b : E) : ℂ) ≠ 0 ∧ y = ((a : E) : ℂ) / ((b : E) : ℂ)}
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [Subalgebra.coe_mul, IntermediateField.coe_mul]
        ring
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, IntermediateField.coe_add,
          IntermediateField.coe_mul]
        field_simp [hb₁, hb₂]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro x ⟨a, b, hb, rfl⟩
        by_cases ha : ((a : E) : ℂ) = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩
          simp [ha]
        · refine ⟨b, a, ha, ?_⟩
          rw [inv_div]
      algebraMap_mem' := fun q => by
        refine ⟨algebraMap F A (algebraMap ℚ F q), 1, one_ne_zero, ?_⟩
        simp only [Subalgebra.coe_one, div_one]
        rfl }
  have hFQ : F.carrier ∪ Subtype.val '' s ⊆ (Q : Set ℂ) := by
    intro y hy
    rcases hy with hyF | ⟨e, he, rfl⟩
    · refine ⟨algebraMap F A ⟨y, hyF⟩, 1, one_ne_zero, ?_⟩
      simp only [Subalgebra.coe_one, div_one]
      rfl
    · refine ⟨⟨e, Algebra.subset_adjoin he⟩, 1, one_ne_zero, ?_⟩
      simp
  have hEQ : ∀ x : E, (x : ℂ) ∈ Q := fun x =>
    (IntermediateField.adjoin_le_iff.mpr hFQ) (hgen x.val x.2)
  refine ⟨fun x => ?_⟩
  obtain ⟨a, b, hbne, hxeq⟩ := hEQ x
  have hbneA : b ≠ 0 := by
    intro h0; apply hbne; rw [h0]; simp
  refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
  · intro h0
    have hc1 := congrArg (fun P : A[X] => P.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc1
    exact hbneA hc1
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    apply Subtype.ext
    change ((b : E) : ℂ) * (x : ℂ) - ((a : E) : ℂ) = 0
    rw [hxeq, mul_div_cancel₀ _ hbne, sub_self]

private lemma schanuel_exists_algIndep_codim1 (hSchanuel : SchanuelConjecture)
    {r : ℕ} (hr : 1 ≤ r) {τ : ℝ} (hτ : τ ≠ 0)
    (μ : Fin r → ℂ) (hμ0 : μ ⟨0, by omega⟩ = 1)
    (hμ_li : LinearIndependent ℚ μ) (hμ_alg : ∀ a : Fin r, IsAlgebraic ℚ (μ a)) :
    let t : Fin r → ℂ := fun a => Complex.exp (Complex.I * (τ : ℂ) * μ a)
    ∃ b₀ : Fin r, AlgebraicIndependent ℚ (fun a : {a : Fin r // a ≠ b₀} => t a) := by
  classical
  intro t
  let z : Fin r → ℂ := fun a => Complex.I * (τ : ℂ) * μ a
  have hz_li : LinearIndependent ℚ z := by
    rw [Fintype.linearIndependent_iff] at hμ_li ⊢
    intro g hg
    have hmul : (Complex.I * (τ : ℂ)) * (∑ a : Fin r, (g a : ℂ) * μ a) = 0 := by
      rw [Finset.mul_sum]
      have : ∀ a : Fin r, Complex.I * (τ : ℂ) * ((g a : ℂ) * μ a) = g a • z a := by
        intro a; dsimp only [z]; rw [Algebra.smul_def]; simp; ring
      simpa [this] using hg
    have hsc_ne : Complex.I * (τ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hτ)
    have hsum0 : ∑ a : Fin r, g a • μ a = 0 := by
      simpa [Algebra.smul_def] using (mul_eq_zero.mp hmul).resolve_left hsc_ne
    exact hμ_li g hsum0
  have hsch := hSchanuel r z hz_li
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range z ∪ Set.range t)
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range t)
  let L₁ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (insert (z ⟨0, by omega⟩) (Set.range t))
  have hL_le_L₁ : L ≤ L₁ := IntermediateField.adjoin.mono ℚ _ _ (Set.subset_insert _ _)
  have hL₁_le_M : L₁ ≤ M := by
    apply IntermediateField.adjoin.mono
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxt
    · exact Or.inl ⟨⟨0, by omega⟩, rfl⟩
    · exact Or.inr hxt
  let _ : Algebra L L₁ := (IntermediateField.inclusion hL_le_L₁).toAlgebra
  let _ : Algebra L₁ M := (IntermediateField.inclusion hL₁_le_M).toAlgebra
  have _ : IsScalarTower ℚ L L₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower ℚ L₁ M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- 1. trdeg L₁ M = 0 because M ⊆ L₁(range z) is finite-dimensional over L₁!
  have hM_alg : Algebra.IsAlgebraic L₁ M := by
    let E : IntermediateField L₁ ℂ := IntermediateField.adjoin L₁ (Set.range z)
    have hE_fd : FiniteDimensional L₁ E := by
      refine IntermediateField.finiteDimensional_adjoin (S := Set.range z) ?_
      rintro _ ⟨a, rfl⟩
      have hza : z a = μ a * z ⟨0, by omega⟩ := by dsimp only [z]; rw [hμ0, mul_one]; ring
      have hμ_intL₁ : IsIntegral L₁ (μ a) := (isAlgebraic_iff_isIntegral.mp (hμ_alg a)).tower_top
      have hz0_L₁ : z ⟨0, by omega⟩ ∈ L₁ :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
      have hz0_intL₁ : IsIntegral L₁ (z ⟨0, by omega⟩) := by
        have : z ⟨0, by omega⟩ = algebraMap L₁ ℂ ⟨z ⟨0, by omega⟩, hz0_L₁⟩ := rfl
        rw [this]; exact isIntegral_algebraMap
      rw [hza]
      exact hμ_intL₁.mul hz0_intL₁
    have hME : ∀ x : ℂ, x ∈ M → x ∈ E := by
      have hsub : Set.range z ∪ Set.range t ⊆ (E.restrictScalars ℚ : Set ℂ) := by
        intro x hx
        rcases hx with hxz | hxt
        · exact IntermediateField.subset_adjoin L₁ _ hxz
        · have hxL₁ : x ∈ L₁ := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ hxt)
          exact E.algebraMap_mem ⟨x, hxL₁⟩
      exact IntermediateField.adjoin_le_iff.mpr hsub
    refine ⟨fun x => ?_⟩
    have hxE : IsIntegral L₁ (⟨x.val, hME x.val x.2⟩ : E) := Algebra.IsIntegral.isIntegral _
    obtain ⟨P, hPmon, hProot⟩ := hxE
    refine isAlgebraic_iff_isIntegral.mpr ⟨P, hPmon, ?_⟩
    apply Subtype.ext
    have hval := congrArg Subtype.val hProot
    have hcoe : ∀ c : L₁, ((algebraMap L₁ M c : M) : ℂ) = (c : ℂ) := fun _ => rfl
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hcoe] using hval
  have htrdeg_M_L₁ : Algebra.trdeg L₁ M = 0 := by
    have _ : Algebra.IsAlgebraic (Algebra.adjoin L₁ (∅ : Set M)) M := by
      refine ⟨fun x => ?_⟩
      obtain ⟨P, hPne, hProot⟩ := hM_alg.isAlgebraic x
      refine ⟨P.map (algebraMap L₁ _),
        (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective L₁ _)).mpr hPne, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (Algebra.adjoin L₁ (∅ : Set M)) M).comp
          (algebraMap L₁ (Algebra.adjoin L₁ (∅ : Set M))) = algebraMap L₁ M :=
        RingHom.ext fun _ => rfl
      rw [hcomp]
      exact hProot
    have hle : Algebra.trdeg L₁ M ≤ #(∅ : Set M) :=
      Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := L₁) (A := M) (s := (∅ : Set M))
    simpa using hle
  -- 2. trdeg L L₁ ≤ 1 because L₁ = L(z 0) is algebraic over L[z 0]!
  have htrdeg_L₁_L : Algebra.trdeg L L₁ ≤ 1 := by
    let z0L₁ : L₁ := ⟨z ⟨0, by omega⟩, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩
    have _ : Algebra.IsAlgebraic (Algebra.adjoin L ({z0L₁} : Set L₁)) L₁ :=
      isAlgebraic_adjoin_of_intermediateField hL_le_L₁ {z0L₁} (fun x hx => by
        refine (IntermediateField.adjoin.mono ℚ _ _ ?_) hx
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hyt
        · exact Or.inr ⟨z0L₁, rfl, rfl⟩
        · exact Or.inl (IntermediateField.subset_adjoin ℚ _ hyt))
    have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := L) (A := L₁) (s := ({z0L₁} : Set L₁))
    simpa using hle
  -- 3. Combine via trdeg_add_eq: (r - 1 : ℕ) ≤ trdeg ℚ L!
  have hadd1 : Algebra.trdeg ℚ L₁ + Algebra.trdeg L₁ M = Algebra.trdeg ℚ M :=
    trdeg_add_eq (R := ℚ) (S := L₁) (A := M)
  have hadd2 : Algebra.trdeg ℚ L + Algebra.trdeg L L₁ = Algebra.trdeg ℚ L₁ :=
    trdeg_add_eq (R := ℚ) (S := L) (A := L₁)
  have htrdeg_L_ge : ((r - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ L := by
    have h1 : (r : Cardinal) ≤ Algebra.trdeg ℚ L + 1 := by
      calc (r : Cardinal) ≤ Algebra.trdeg ℚ M := hsch
        _ = Algebra.trdeg ℚ L₁ := by rw [← hadd1, htrdeg_M_L₁, add_zero]
        _ = Algebra.trdeg ℚ L + Algebra.trdeg L L₁ := hadd2.symm
        _ ≤ Algebra.trdeg ℚ L + 1 := add_le_add le_rfl htrdeg_L₁_L
    by_contra hlt
    have hlt' : Algebra.trdeg ℚ L < ((r - 1 : ℕ) : Cardinal) := not_le.mp hlt
    have hlt_nat : ∃ k : ℕ, k < r - 1 ∧ Algebra.trdeg ℚ L = (k : Cardinal) := by
      have hfin : Algebra.trdeg ℚ L < Cardinal.aleph0 :=
        lt_of_lt_of_le hlt' (Cardinal.natCast_lt_aleph0 (n := r - 1)).le
      obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hfin
      exact ⟨k, by rw [hk] at hlt'; exact_mod_cast hlt', hk⟩
    rcases hlt_nat with ⟨k, hk, hkeq⟩
    rw [hkeq] at h1
    have h1' : (r : Cardinal) ≤ ((k + 1 : ℕ) : Cardinal) := by simpa using h1
    have h1N : r ≤ k + 1 := by exact_mod_cast h1'
    omega
  -- 4. Extract transcendence basis B ⊆ Set.range tL of size ≥ r - 1!
  let tL : Fin r → L := fun a => ⟨t a, IntermediateField.subset_adjoin ℚ _ ⟨a, rfl⟩⟩
  have _ : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range tL)) L := by
    let Q₀ : IntermediateField ℚ ℂ := ⊥
    have hQ₀L : Q₀ ≤ L := bot_le
    let _ : Algebra Q₀ L := (IntermediateField.inclusion hQ₀L).toAlgebra
    have halgQ₀ := isAlgebraic_adjoin_of_intermediateField hQ₀L (Set.range tL) (fun x hx => by
      refine (IntermediateField.adjoin.mono ℚ _ _ ?_) hx
      rintro _ ⟨a, rfl⟩
      exact Or.inr ⟨tL a, ⟨a, rfl⟩, rfl⟩)
    -- Every element of Algebra.adjoin Q₀ (range tL) lies in Algebra.adjoin ℚ (range tL)!
    have hle_sub : ∀ x : L, x ∈ Algebra.adjoin Q₀ (Set.range tL) → x ∈ Algebra.adjoin ℚ (Set.range tL) := by
      intro x hx
      refine Algebra.adjoin_induction
        (p := fun y _ => y ∈ Algebra.adjoin ℚ (Set.range tL))
        (fun y hy => Algebra.subset_adjoin hy)
        (fun c => by
          rcases IntermediateField.mem_bot.mp c.2 with ⟨q, hq⟩
          have : algebraMap Q₀ L c = algebraMap ℚ L q := Subtype.ext hq.symm
          rw [this]; exact Subalgebra.algebraMap_mem _ q)
        (fun _ _ _ _ ha hb => add_mem ha hb)
        (fun _ _ _ _ ha hb => mul_mem ha hb) hx
    refine ⟨fun x => ?_⟩
    obtain ⟨P, hPne, hProot⟩ := halgQ₀.isAlgebraic x
    let f : Algebra.adjoin Q₀ (Set.range tL) →+* Algebra.adjoin ℚ (Set.range tL) :=
      { toFun := fun y => ⟨y.1, hle_sub y.1 y.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hf_inj : Function.Injective f := fun a b h =>
      Subtype.ext (congrArg (fun z : Algebra.adjoin ℚ (Set.range tL) => z.1) h)
    refine ⟨P.map f, (Polynomial.map_ne_zero_iff hf_inj).mpr hPne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (Algebra.adjoin ℚ (Set.range tL)) L).comp f =
        algebraMap (Algebra.adjoin Q₀ (Set.range tL)) L := RingHom.ext fun _ => rfl
    rw [hcomp]
    exact hProot
  obtain ⟨B, hB_sub, hB_tb⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s := Set.range tL)
  have hB_card_eq : #B = Algebra.trdeg ℚ L := hB_tb.cardinalMk_eq_trdeg
  have hB_fin : B.Finite := (Set.finite_range tL).subset hB_sub
  let _ : Fintype B := hB_fin.fintype
  have hB_card_ge : r - 1 ≤ Fintype.card B := by
    have h1 : ((r - 1 : ℕ) : Cardinal) ≤ (Fintype.card B : Cardinal) := by
      rw [← Cardinal.mk_fintype B, hB_card_eq]; exact htrdeg_L_ge
    exact_mod_cast h1
  -- Pull B back to a subset I ⊆ Fin r of size ≥ r - 1!
  let idx : B → Fin r := fun y => (hB_sub y.2).choose
  have hidx_eq : ∀ y : B, tL (idx y) = y.val := fun y => (hB_sub y.2).choose_spec
  have hidx_inj : Function.Injective idx := by
    intro y₁ y₂ heq
    apply Subtype.ext
    rw [← hidx_eq y₁, ← hidx_eq y₂, heq]
  let I : Finset (Fin r) := Finset.univ.image idx
  have hI_card : I.card = Fintype.card B := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ]
  have hI_ge : r - 1 ≤ I.card := hI_card ▸ hB_card_ge
  -- Algebraic independence on I (as elements of ℂ)
  have hI_ind : AlgebraicIndependent ℚ (fun a : I => t a.val) := by
    let eBI : B ≃ I := Equiv.ofBijective (fun y => ⟨idx y, Finset.mem_image_of_mem idx (Finset.mem_univ y)⟩)
      ⟨fun y₁ y₂ h => hidx_inj (congrArg (fun z : I => z.1) h), fun ⟨a, ha⟩ => by
        rcases Finset.mem_image.mp ha with ⟨y, _, rfl⟩
        exact ⟨y, rfl⟩⟩
    have hcomp_L : AlgebraicIndependent ℚ (fun a : I => tL a.val) := by
      have heq : (fun a : I => tL a.val) = (fun y : B => (y : L)) ∘ eBI.symm := by
        funext a
        have heq' : idx (eBI.symm a) = a.val := congrArg (fun z : I => z.1) (eBI.apply_symm_apply a)
        dsimp only [Function.comp_apply]
        rw [← heq', hidx_eq]
      rw [heq]
      exact hB_tb.1.comp eBI.symm eBI.symm.injective
    have hcomp_C : (fun a : I => t a.val) = L.val ∘ (fun a : I => tL a.val) := rfl
    rw [hcomp_C]
    exact hcomp_L.map' (f := L.val) L.val.injective
  -- Choose b₀ : Fin r so {a // a ≠ b₀} embeds into I!
  by_cases hex_out : ∃ b₀ : Fin r, b₀ ∉ I
  · obtain ⟨b₀, hb₀⟩ := hex_out
    have hsub_er : I ⊆ Finset.univ.erase b₀ := fun a ha =>
      Finset.mem_erase.mpr ⟨fun heq => hb₀ (heq ▸ ha), Finset.mem_univ a⟩
    have hcard_er : (Finset.univ.erase b₀).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, Fintype.card_fin]
    have hI_eq_er : I = Finset.univ.erase b₀ :=
      Finset.eq_of_subset_of_card_le hsub_er (by omega)
    refine ⟨b₀, ?_⟩
    let emb : {a : Fin r // a ≠ b₀} → I := fun x =>
      ⟨x.val, hI_eq_er.symm ▸ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.val⟩⟩
    have hemb_inj : Function.Injective emb := fun x y h =>
      Subtype.ext (congrArg (fun z : I => z.1) h)
    exact hI_ind.comp emb hemb_inj
  · push Not at hex_out
    let b₀ : Fin r := ⟨0, by omega⟩
    refine ⟨b₀, ?_⟩
    let emb : {a : Fin r // a ≠ b₀} → I := fun x => ⟨x.val, hex_out x.val⟩
    have hemb_inj : Function.Injective emb := fun x y h =>
      Subtype.ext (congrArg (fun z : I => z.1) h)
    exact hI_ind.comp emb hemb_inj

/-- Step 2b: Elementary UFD Principal Kernel Lemma (zero Krull height theory!).
Given $b_0 \in \mathrm{Fin}\,r$ such that $\{t_a : a \neq b_0\}$ is algebraically independent over $\mathbb{Q}$
and a nonzero $G_1 \in \mathbb{Q}[X_0,\dots,X_{r-1}]$ vanishing at $t \in (\mathbb{C}^\times)^r$, there exists
$Q \in \mathbb{Q}[X_0,\dots,X_{r-1}]$ with $|\operatorname{supp}(Q)| \ge 2$ dividing EVERY $F$ with $F(t) = 0$. -/
private lemma ufd_principal_kernel {r : ℕ} (b₀ : Fin r) (t : Fin r → ℂ)
    (ht_ne : ∀ a : Fin r, t a ≠ 0)
    (hind : AlgebraicIndependent ℚ (fun a : {a : Fin r // a ≠ b₀} => t a))
    {G₁ : MvPolynomial (Fin r) ℚ} (hG₁_ne : G₁ ≠ 0) (hG₁_zero : MvPolynomial.aeval t G₁ = 0) :
    ∃ Q : MvPolynomial (Fin r) ℚ, 2 ≤ Q.support.card ∧
      ∀ F : MvPolynomial (Fin r) ℚ, MvPolynomial.aeval t F = 0 → Q ∣ F := by
  classical
  let σ' := {a : Fin r // a ≠ b₀}
  let e : Fin r ≃ Option σ' :=
    { toFun := fun a => if h : a = b₀ then none else some ⟨a, h⟩
      invFun := fun o => match o with | none => b₀ | some x => x.val
      left_inv := fun a => by dsimp only; split_ifs with h <;> [exact h.symm; rfl]
      right_inv := fun o => by cases o with | none => simp | some x => simp [x.2] }
  let R := MvPolynomial σ' ℚ
  let Φ : MvPolynomial (Fin r) ℚ ≃ₐ[ℚ] Polynomial R :=
    (MvPolynomial.renameEquiv ℚ e).trans (MvPolynomial.optionEquivLeft ℚ σ')
  let evR : R →ₐ[ℚ] ℂ := MvPolynomial.aeval (fun a : σ' => t a.val)
  have hevR_inj : Function.Injective evR := algebraicIndependent_iff_injective_aeval.mp hind
  have hev_compat : ∀ F : MvPolynomial (Fin r) ℚ,
      MvPolynomial.aeval t F = Polynomial.eval₂ evR.toRingHom (t b₀) (Φ F) := by
    let ψ : MvPolynomial (Fin r) ℚ →ₐ[ℚ] ℂ :=
      { toFun := fun F => Polynomial.eval₂ evR.toRingHom (t b₀) (Φ F)
        map_one' := by simp
        map_mul' := fun x y => by simp [Polynomial.eval₂_mul]
        map_zero' := by simp
        map_add' := fun x y => by simp [Polynomial.eval₂_add]
        commutes' := fun q => by
          have : Φ (algebraMap ℚ (MvPolynomial (Fin r) ℚ) q) = Polynomial.C (algebraMap ℚ R q) := by
            rw [AlgEquiv.commutes]; rfl
          rw [this, Polynomial.eval₂_C]
          exact evR.commutes q }
    have hψ : MvPolynomial.aeval t = ψ := by
      apply MvPolynomial.algHom_ext
      intro a
      rw [MvPolynomial.aeval_X]
      change t a = Polynomial.eval₂ evR.toRingHom (t b₀) (Φ (MvPolynomial.X a))
      dsimp only [Φ, AlgEquiv.trans_apply]
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      by_cases ha : a = b₀
      · subst ha
        have hea : e a = none := by simp [e]
        rw [hea, MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_X]
      · have hea : e a = some ⟨a, ha⟩ := by simp [e, ha]
        rw [hea, MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_C]
        change t a = MvPolynomial.aeval (fun x : σ' => t x.val) (MvPolynomial.X ⟨a, ha⟩)
        rw [MvPolynomial.aeval_X]
    intro F
    exact congrArg (fun f => f F) hψ
  -- Factor p₁ = Φ G₁ in the UFD Polynomial R
  let p₁ : Polynomial R := Φ G₁
  have hp₁_ne : p₁ ≠ 0 := fun h0 => hG₁_ne (Φ.injective (h0.trans (map_zero Φ).symm))
  have hp₁_zero : Polynomial.eval₂ evR.toRingHom (t b₀) p₁ = 0 := by
    rw [← hev_compat G₁, hG₁_zero]
  have hprod_assoc := UniqueFactorizationMonoid.factors_prod hp₁_ne
  rcases hprod_assoc with ⟨u, hu⟩
  have hu_eval_ne : Polynomial.eval₂ evR.toRingHom (t b₀) (u : Polynomial R) ≠ 0 := by
    have h1 : Polynomial.eval₂ evR.toRingHom (t b₀) (u : Polynomial R) *
        Polynomial.eval₂ evR.toRingHom (t b₀) ((u⁻¹ : (Polynomial R)ˣ) : Polynomial R) = 1 := by
      rw [← Polynomial.eval₂_mul, Units.mul_inv, Polynomial.eval₂_one]
    exact left_ne_zero_of_mul_eq_one h1
  have hfac_prod_zero :
      Polynomial.eval₂ evR.toRingHom (t b₀) (UniqueFactorizationMonoid.factors p₁).prod = 0 := by
    have h1 : Polynomial.eval₂ evR.toRingHom (t b₀) (UniqueFactorizationMonoid.factors p₁).prod *
        Polynomial.eval₂ evR.toRingHom (t b₀) (u : Polynomial R) = 0 := by
      rw [← Polynomial.eval₂_mul, hu, hp₁_zero]
    exact (mul_eq_zero.mp h1).resolve_right hu_eval_ne
  have hex_q : ∃ q ∈ UniqueFactorizationMonoid.factors p₁,
      Polynomial.eval₂ evR.toRingHom (t b₀) q = 0 := by
    let φ : Polynomial R →+* ℂ := Polynomial.eval₂RingHom evR.toRingHom (t b₀)
    have h1 : (Multiset.map φ (UniqueFactorizationMonoid.factors p₁)).prod = 0 := by
      rw [← map_multiset_prod]; exact hfac_prod_zero
    have hmem := Multiset.prod_eq_zero_iff.mp h1
    rcases Multiset.mem_map.mp hmem with ⟨q, hqmem, hq0⟩
    exact ⟨q, hqmem, hq0⟩
  obtain ⟨q, hq_mem, hq_zero⟩ := hex_q
  have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_mem
  have hq_ne : q ≠ 0 := hq_irr.ne_zero
  -- deg(q) > 0 (since evR is injective!)
  have hq_deg_pos : 0 < q.natDegree := by
    by_contra hle
    have hd0 : q.natDegree = 0 := by omega
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hqC, h0, map_zero])
    rw [hqC, Polynomial.eval₂_C] at hq_zero
    exact hc0 (hevR_inj (hq_zero.trans (map_zero evR).symm))
  -- q is primitive (since q is irreducible in R[X] with natDegree > 0)
  have hq_prim : q.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro c hc
    rcases hc with ⟨g, hg⟩
    rcases hq_irr.isUnit_or_isUnit hg with hu | hu
    · exact Polynomial.isUnit_C.mp hu
    · exfalso
      have hg_deg : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hq_deg : q.natDegree = 0 := by
        rw [hg]
        by_cases hc0 : c = 0
        · simp [hc0]
        · rw [Polynomial.natDegree_C_mul hc0, hg_deg]
      omega
  -- By Gauss's lemma, q.map ι is irreducible in Polynomial (FractionRing R)!
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  have hqK_irr : Irreducible (q.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hq_prim).mp hq_irr
  -- Show q divides f = Φ F for EVERY F with aeval t F = 0!
  have hq_dvd_all : ∀ F : MvPolynomial (Fin r) ℚ, MvPolynomial.aeval t F = 0 → q ∣ Φ F := by
    intro F hF0
    let f : Polynomial R := Φ F
    have hf_zero : Polynomial.eval₂ evR.toRingHom (t b₀) f = 0 := by
      rw [← hev_compat F, hF0]
    have hqK_dvd : q.map ι ∣ f.map ι := by
      by_contra hndvd
      have hcop : IsCoprime (q.map ι) (f.map ι) :=
        hqK_irr.coprime_iff_not_dvd.mpr hndvd
      rcases hcop with ⟨uK, vK, huv⟩
      -- Clear denominators of coefficients of uK and vK in FractionRing R!
      let coeffs : Finset K := uK.support.image uK.coeff ∪ vK.support.image vK.coeff
      obtain ⟨d, hd_spec⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) coeffs
      have hd_ne : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.2
      have hlift : ∀ P : Polynomial K, (∀ i ∈ P.support, P.coeff i ∈ coeffs) →
          ∃ P₀ : Polynomial R, P₀.map ι = Polynomial.C (ι (d : R)) * P := by
        intro P hP
        let cR : ℕ → R := fun i =>
          if h : i ∈ P.support then (hd_spec (P.coeff i) (hP i h)).choose else 0
        refine ⟨∑ i ∈ P.support, Polynomial.monomial i (cR i), ?_⟩
        ext i
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
        rw [show (∑ j ∈ P.support, Polynomial.monomial j (cR j)).coeff i =
            Polynomial.lcoeff R i (∑ j ∈ P.support, Polynomial.monomial j (cR j)) from rfl,
          map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
          Finset.sum_ite_eq']
        split_ifs with hi
        · dsimp only [cR]
          simp only [hi, ↓reduceDIte]
          have hspec := (hd_spec (P.coeff i) (hP i hi)).choose_spec
          simpa [Algebra.smul_def] using hspec
        · rw [map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
      obtain ⟨uR, huR⟩ := hlift uK (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
      obtain ⟨vR, hvR⟩ := hlift vK (fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
      have hmap_eq : (uR * q + vR * f).map ι = (Polynomial.C (d : R)).map ι := by
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, huR, hvR]
        calc
          Polynomial.C (ι (d : R)) * uK * q.map ι + Polynomial.C (ι (d : R)) * vK * f.map ι
            = Polynomial.C (ι (d : R)) * (uK * q.map ι + vK * f.map ι) := by ring
          _ = Polynomial.C (ι (d : R)) * 1 := by rw [huv]
          _ = Polynomial.C (ι (d : R)) := mul_one _
      have hint_eq : uR * q + vR * f = Polynomial.C (d : R) :=
        Polynomial.map_injective ι hι_inj hmap_eq
      have hev_eq := congrArg (Polynomial.eval₂ evR.toRingHom (t b₀)) hint_eq
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        hq_zero, hf_zero, mul_zero, add_zero] at hev_eq
      exact hd_ne (hevR_inj (hev_eq.symm.trans (map_zero evR).symm))
    exact Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map hq_prim hqK_dvd
  -- Transport back Q = Φ.symm q and prove 2 ≤ Q.support.card!
  let Q : MvPolynomial (Fin r) ℚ := Φ.symm q
  have hQ_ne : Q ≠ 0 := fun h0 => hq_ne (Φ.symm.injective (h0.trans (map_zero Φ.symm).symm))
  have hQ_zero : MvPolynomial.aeval t Q = 0 := by
    rw [hev_compat Q]
    simpa [Q] using hq_zero
  have hQ_supp_ge2 : 2 ≤ Q.support.card := by
    have hpos : 1 ≤ Q.support.card := Finset.one_le_card.mpr (MvPolynomial.support_nonempty.mpr hQ_ne)
    by_contra hlt
    have hcard1 : Q.support.card = 1 := by omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard1
    have hQ_mon : Q = MvPolynomial.monomial d (Q.coeff d) := by
      ext e
      rw [MvPolynomial.coeff_monomial]
      split_ifs with he
      · subst he; rfl
      · apply MvPolynomial.notMem_support_iff.mp
        rw [hd, Finset.mem_singleton]
        exact Ne.symm he
    have hc_ne : Q.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp (hd.symm ▸ Finset.mem_singleton_self d)
    rw [hQ_mon, MvPolynomial.aeval_monomial] at hQ_zero
    have hprod_ne : (Finsupp.prod d fun a k => t a ^ k) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (ht_ne a)
    exact mul_ne_zero (Rat.cast_ne_zero.mpr hc_ne) hprod_ne hQ_zero
  refine ⟨Q, hQ_supp_ge2, fun F hF0 => ?_⟩
  rcases hq_dvd_all F hF0 with ⟨g, hg⟩
  refine ⟨Φ.symm g, ?_⟩
  have := congrArg Φ.symm hg
  simpa [Q] using this

/-! ### Step 3: Elementary Lexicographic Ostrowski Lemma (Zero Convex Geometry) -/

private def dotQ {r : ℕ} (w v : Fin r → ℚ) : ℚ := ∑ a : Fin r, w a * v a

private def dotZ {r : ℕ} (w : Fin r → ℚ) (v : Fin r → ℤ) : ℚ := ∑ a : Fin r, w a * (v a : ℚ)

private def dotFinsupp {r : ℕ} (w : Fin r → ℚ) (e : Fin r →₀ ℕ) : ℚ :=
  ∑ a : Fin r, w a * (e a : ℚ)

private lemma dotFinsupp_add {r : ℕ} (w : Fin r → ℚ) (e₁ e₂ : Fin r →₀ ℕ) :
    dotFinsupp w (e₁ + e₂) = dotFinsupp w e₁ + dotFinsupp w e₂ := by
  simp only [dotFinsupp, Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

private lemma moment_curve_avoidance {r : ℕ} (F : Finset (Fin r → ℚ))
    (hF : ∀ b ∈ F, b ≠ 0) :
    ∃ y : Fin r → ℚ, ∀ b ∈ F, dotQ y b ≠ 0 := by
  classical
  let polyOf (b : Fin r → ℚ) : ℚ[X] := ∑ a : Fin r, Polynomial.monomial a.val (b a)
  have hpoly_ne : ∀ b ∈ F, polyOf b ≠ 0 := by
    intro b hb h0
    apply hF b hb
    funext a
    have hc := congrArg (fun P : ℚ[X] => P.coeff a.val) h0
    rw [Polynomial.coeff_zero] at hc
    have hcoeff : (polyOf b).coeff a.val = b a := by
      dsimp only [polyOf]
      rw [show (∑ i : Fin r, Polynomial.monomial i.val (b i)).coeff a.val =
          Polynomial.lcoeff ℚ a.val (∑ i : Fin r, Polynomial.monomial i.val (b i)) from rfl,
        map_sum, Finset.sum_eq_single a]
      · simp [Polynomial.coeff_monomial]
      · intro i _ hia
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne (fun h => hia (Fin.ext h.symm))
      · intro h; exact absurd (Finset.mem_univ a) h
    exact hcoeff ▸ hc
  let bad : Finset ℚ := F.biUnion fun b => (polyOf b).roots.toFinset
  obtain ⟨T, hT⟩ := Infinite.exists_notMem_finset bad
  refine ⟨fun a => T ^ a.val, fun b hb => ?_⟩
  have hTnot : T ∉ (polyOf b).roots.toFinset := fun hmem =>
    hT (Finset.mem_biUnion.mpr ⟨b, hb, hmem⟩)
  have heval_ne : (polyOf b).eval T ≠ 0 := by
    intro h0
    exact hTnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hpoly_ne b hb)).mpr h0))
  have heval_eq : (polyOf b).eval T = dotQ (fun a => T ^ a.val) b := by
    dsimp only [polyOf, dotQ]
    rw [show (∑ a : Fin r, Polynomial.monomial a.val (b a)).eval T =
        Polynomial.evalRingHom T (∑ a : Fin r, Polynomial.monomial a.val (b a)) from rfl,
      map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (Polynomial.monomial a.val (b a)).eval T = T ^ a.val * b a
    rw [Polynomial.eval_monomial, mul_comm]
  rwa [← heval_eq]

private lemma exists_ostrowski_weight {r : ℕ}
    (S : Finset (Fin r →₀ ℕ)) (hS : 2 ≤ S.card)
    (Δ : Finset (Fin r → ℤ)) (hΔ : ∀ δ ∈ Δ, δ ≠ 0) :
    ∃ (w : Fin r → ℚ) (u₁ u₂ : Fin r →₀ ℕ) (v : Fin r → ℚ),
      u₁ ∈ S ∧ u₂ ∈ S ∧ u₁ ≠ u₂ ∧ v ≠ 0 ∧
      (∀ u ∈ S, dotFinsupp w u₁ ≤ dotFinsupp w u) ∧
      dotFinsupp w u₂ = dotFinsupp w u₁ ∧
      ∀ δ ∈ Δ, dotZ w δ = 0 → ∃ q : ℚ, q ≠ 0 ∧ ∀ a : Fin r, (δ a : ℚ) = q * v a := by
  classical
  let toQ (u : Fin r →₀ ℕ) : Fin r → ℚ := fun a => (u a : ℚ)
  let toQZ (δ : Fin r → ℤ) : Fin r → ℚ := fun a => (δ a : ℚ)
  have htoQ_inj : Function.Injective toQ := by
    intro u₁ u₂ h
    ext a
    exact Nat.cast_injective (congrFun h a)
  have htoQZ_ne : ∀ δ ∈ Δ, toQZ δ ≠ 0 := by
    intro δ hδ h0
    apply hΔ δ hδ
    funext a
    exact Int.cast_injective (congrFun h0 a)
  let F₀ : Finset (Fin r → ℚ) :=
    (Δ.image toQZ) ∪ ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image (fun p => toQ p.1 - toQ p.2)
  have hF₀_ne : ∀ b ∈ F₀, b ≠ 0 := by
    intro b hb
    rcases Finset.mem_union.mp hb with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨δ, hδ, rfl⟩
      exact htoQZ_ne δ hδ
    · rcases Finset.mem_image.mp h2 with ⟨⟨p₁, p₂⟩, hp, rfl⟩
      have hne : p₁ ≠ p₂ := (Finset.mem_filter.mp hp).2
      intro h0
      exact hne (htoQ_inj (sub_eq_zero.mp h0))
  obtain ⟨w₀, hw₀⟩ := moment_curve_avoidance F₀ hF₀_ne
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₁, hu₁S, hu₁_min⟩ := Finset.exists_min_image S (dotFinsupp w₀) hS_ne
  have hw₀_pos : ∀ u ∈ S, u ≠ u₁ → 0 < dotQ w₀ (toQ u - toQ u₁) := by
    intro u huS hne
    have hdiff : dotQ w₀ (toQ u - toQ u₁) = dotFinsupp w₀ u - dotFinsupp w₀ u₁ := by
      simp only [dotQ, dotFinsupp, toQ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hge : 0 ≤ dotQ w₀ (toQ u - toQ u₁) := by rw [hdiff]; linarith [hu₁_min u huS]
    have hnz : dotQ w₀ (toQ u - toQ u₁) ≠ 0 := by
      apply hw₀
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, u₁), ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hu₁S⟩, hne⟩
    exact lt_of_le_of_ne hge hnz.symm
  let C : Finset (Fin r → ℚ) :=
    (Δ.image toQZ) ∪ ((S.erase u₁).image (fun u => toQ u - toQ u₁))
  let comb (b₁ b₂ : Fin r → ℚ) : Fin r → ℚ := fun a => dotQ w₀ b₁ * b₂ a - dotQ w₀ b₂ * b₁ a
  let F₁ : Finset (Fin r → ℚ) :=
    C ∪ ((C ×ˢ C).image (fun p => comb p.1 p.2)).filter (fun x => x ≠ 0)
  have hF₁_ne : ∀ b ∈ F₁, b ≠ 0 := by
    intro b hb
    rcases Finset.mem_union.mp hb with h1 | h2
    · rcases Finset.mem_union.mp h1 with h1a | h1b
      · rcases Finset.mem_image.mp h1a with ⟨δ, hδ, rfl⟩
        exact htoQZ_ne δ hδ
      · rcases Finset.mem_image.mp h1b with ⟨u, hu, rfl⟩
        intro h0
        exact (Finset.mem_erase.mp hu).1 (htoQ_inj (sub_eq_zero.mp h0))
    · exact (Finset.mem_filter.mp h2).2
  obtain ⟨η₀, hη₀⟩ := moment_curve_avoidance F₁ hF₁_ne
  -- Pick some u_any ∈ S.erase u₁ and orient η so dotQ η (toQ u_any - toQ u₁) < 0
  have herase_ne : (S.erase u₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu₁S]; omega
  obtain ⟨u_any, hu_any⟩ := herase_ne
  have hη₀_any_ne : dotQ η₀ (toQ u_any - toQ u₁) ≠ 0 := by
    apply hη₀
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u_any, hu_any, rfl⟩))
  let η : Fin r → ℚ := if dotQ η₀ (toQ u_any - toQ u₁) < 0 then η₀ else -η₀
  have hη_avoid : ∀ b ∈ F₁, dotQ η b ≠ 0 := by
    intro b hb
    dsimp only [η]
    split_ifs
    · exact hη₀ b hb
    · have : dotQ (-η₀) b = -dotQ η₀ b := by
        simp only [dotQ, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rw [this]; exact neg_ne_zero.mpr (hη₀ b hb)
  have hη_any_neg : dotQ η (toQ u_any - toQ u₁) < 0 := by
    dsimp only [η]
    split_ifs with hlt
    · exact hlt
    · have : dotQ (-η₀) (toQ u_any - toQ u₁) = -dotQ η₀ (toQ u_any - toQ u₁) := by
        simp only [dotQ, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rw [this]
      have hpos : 0 < dotQ η₀ (toQ u_any - toQ u₁) :=
        lt_of_le_of_ne (not_lt.mp hlt) hη₀_any_ne.symm
      linarith
  let Sneg : Finset (Fin r →₀ ℕ) := (S.erase u₁).filter (fun u => dotQ η (toQ u - toQ u₁) < 0)
  have hSneg_ne : Sneg.Nonempty := ⟨u_any, Finset.mem_filter.mpr ⟨hu_any, hη_any_neg⟩⟩
  let ratio (u : Fin r →₀ ℕ) : ℚ := -dotQ w₀ (toQ u - toQ u₁) / dotQ η (toQ u - toQ u₁)
  obtain ⟨u₂, hu₂_neg, hu₂_min⟩ := Finset.exists_min_image Sneg ratio hSneg_ne
  have hu₂_er : u₂ ∈ S.erase u₁ := (Finset.mem_filter.mp hu₂_neg).1
  have hu₂S : u₂ ∈ S := (Finset.mem_erase.mp hu₂_er).2
  have hu₂_ne : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂_er).1
  have hη_u₂_neg : dotQ η (toQ u₂ - toQ u₁) < 0 := (Finset.mem_filter.mp hu₂_neg).2
  have hw₀_u₂_pos : 0 < dotQ w₀ (toQ u₂ - toQ u₁) := hw₀_pos u₂ hu₂S hu₂_ne
  let sstar : ℚ := ratio u₂
  have hsstar_pos : 0 < sstar := by
    dsimp only [sstar, ratio]
    exact div_pos_of_neg_of_neg (by linarith) hη_u₂_neg
  let w : Fin r → ℚ := fun a => w₀ a + sstar * η a
  let v : Fin r → ℚ := toQ u₂ - toQ u₁
  have hv_ne : v ≠ 0 := fun h0 => hu₂_ne (htoQ_inj (sub_eq_zero.mp h0))
  have hdot_w : ∀ b : Fin r → ℚ, dotQ w b = dotQ w₀ b + sstar * dotQ η b := by
    intro b
    simp only [dotQ, w, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdot_w_diff : ∀ u : Fin r →₀ ℕ, dotFinsupp w u - dotFinsupp w u₁ = dotQ w (toQ u - toQ u₁) := by
    intro u
    simp only [dotQ, dotFinsupp, toQ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  refine ⟨w, u₁, u₂, v, hu₁S, hu₂S, hu₂_ne.symm, hv_ne, ?_, ?_, ?_⟩
  · intro u huS
    by_cases hu : u = u₁
    · subst hu; exact le_rfl
    · rw [← sub_nonneg, hdot_w_diff, hdot_w]
      have hw0u : 0 < dotQ w₀ (toQ u - toQ u₁) := hw₀_pos u huS hu
      by_cases hηu : dotQ η (toQ u - toQ u₁) < 0
      · have hu_neg : u ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu, huS⟩, hηu⟩
        have hle : sstar ≤ ratio u := hu₂_min u hu_neg
        dsimp only [ratio] at hle
        have hmul := mul_le_mul_of_nonpos_right hle hηu.le
        rw [div_mul_cancel₀ _ hηu.ne] at hmul
        linarith
      · have hη_nn : 0 ≤ dotQ η (toQ u - toQ u₁) := not_lt.mp hηu
        have : 0 ≤ sstar * dotQ η (toQ u - toQ u₁) := mul_nonneg hsstar_pos.le hη_nn
        linarith
  · rw [← sub_eq_zero, hdot_w_diff, hdot_w]
    dsimp only [sstar, ratio]
    rw [div_mul_cancel₀ _ hη_u₂_neg.ne]
    ring
  · intro δ hδ hdot0
    have hdotQ0 : dotQ w (toQZ δ) = 0 := hdot0
    rw [hdot_w] at hdotQ0
    have hdot_v0 : dotQ w₀ v + sstar * dotQ η v = 0 := by
      dsimp only [sstar, ratio, v]
      rw [div_mul_cancel₀ _ hη_u₂_neg.ne]
      ring
    -- Eliminate sstar: dotQ η (comb v (toQZ δ)) = 0!
    have hcomb_dot0 : dotQ η (comb v (toQZ δ)) = 0 := by
      have hlin : dotQ η (comb v (toQZ δ)) =
          dotQ w₀ v * dotQ η (toQZ δ) - dotQ w₀ (toQZ δ) * dotQ η v := by
        simp only [dotQ, comb, mul_sub, Finset.sum_sub_distrib]
        congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring)
      rw [hlin]
      have hsne : sstar ≠ 0 := hsstar_pos.ne'
      have hmul : sstar * (dotQ w₀ v * dotQ η (toQZ δ) - dotQ w₀ (toQZ δ) * dotQ η v) = 0 := by
        linear_combination dotQ w₀ v * hdotQ0 - dotQ w₀ (toQZ δ) * hdot_v0
      exact (mul_eq_zero.mp hmul).resolve_left hsne
    -- Therefore comb v (toQZ δ) = 0 (otherwise it lies in F₁, contradicting hη_avoid!)
    have hcomb0 : comb v (toQZ δ) = 0 := by
      by_contra hne
      have hmemC_v : v ∈ C := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₂, hu₂_er, rfl⟩)
      have hmemC_δ : toQZ δ ∈ C := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨δ, hδ, rfl⟩)
      have hmemF₁ : comb v (toQZ δ) ∈ F₁ :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(v, toQZ δ), Finset.mem_product.mpr ⟨hmemC_v, hmemC_δ⟩, rfl⟩, hne⟩)
      exact hη_avoid _ hmemF₁ hcomb_dot0
    have hw₀_δ_ne : dotQ w₀ (toQZ δ) ≠ 0 :=
      hw₀ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨δ, hδ, rfl⟩))
    refine ⟨dotQ w₀ (toQZ δ) / dotQ w₀ v, div_ne_zero hw₀_δ_ne hw₀_u₂_pos.ne', fun a => ?_⟩
    have ha := congrFun hcomb0 a
    dsimp only [comb, Pi.zero_apply, toQZ] at ha
    have h1 : dotQ w₀ v * (δ a : ℚ) = dotQ w₀ (toQZ δ) * v a := sub_eq_zero.mp ha
    rw [div_mul_eq_mul_div, eq_div_iff hw₀_u₂_pos.ne', mul_comm, h1]

private def lexLt {r : ℕ} (u v : Fin r →₀ ℕ) : Prop :=
  ∃ a : Fin r, (∀ b : Fin r, b < a → u b = v b) ∧ u a < v a

private lemma lexLt_irrefl {r : ℕ} (u : Fin r →₀ ℕ) : ¬ lexLt u u := by
  rintro ⟨a, _, hlt⟩; exact Nat.lt_irrefl _ hlt

private lemma lexLt_trans {r : ℕ} {u v z : Fin r →₀ ℕ} (h1 : lexLt u v) (h2 : lexLt v z) :
    lexLt u z := by
  rcases h1 with ⟨a₁, ha₁, hlt₁⟩
  rcases h2 with ⟨a₂, ha₂, hlt₂⟩
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · refine ⟨a₁, fun b hb => by rw [ha₁ b hb, ha₂ b (lt_trans hb hlt)], ?_⟩
    rw [← ha₂ a₁ hlt]; exact hlt₁
  · exact ⟨a₁, fun b hb => by rw [ha₁ b hb, ha₂ b hb], lt_trans hlt₁ hlt₂⟩
  · refine ⟨a₂, fun b hb => by rw [ha₁ b (lt_trans hb hgt), ha₂ b hb], ?_⟩
    rw [ha₁ a₂ hgt]; exact hlt₂

private lemma lexLt_trichotomy {r : ℕ} {u v : Fin r →₀ ℕ} (hne : u ≠ v) :
    lexLt u v ∨ lexLt v u := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < r, u ⟨i, hi⟩ ≠ v ⟨i, hi⟩ := by
    by_contra hall
    push Not at hall
    apply hne
    ext a
    exact hall a.val a.isLt
  let i₀ := Nat.find hex
  obtain ⟨hi₀, hne₀⟩ := Nat.find_spec hex
  have hmin : ∀ b : Fin r, b < ⟨i₀, hi₀⟩ → u b = v b := by
    intro b hb
    by_contra hneb
    exact Nat.find_min hex hb ⟨b.isLt, hneb⟩
  rcases lt_or_gt_of_ne hne₀ with hlt | hgt
  · exact Or.inl ⟨⟨i₀, hi₀⟩, hmin, hlt⟩
  · exact Or.inr ⟨⟨i₀, hi₀⟩, fun b hb => (hmin b hb).symm, hgt⟩

private lemma lexLt_add_of_le {r : ℕ} {u₁ u₂ v₁ v₂ : Fin r →₀ ℕ}
    (hu : lexLt u₁ u₂) (hv : v₁ = v₂ ∨ lexLt v₁ v₂) : lexLt (u₁ + v₁) (u₂ + v₂) := by
  rcases hv with rfl | hv'
  · rcases hu with ⟨a, ha, hlt⟩
    exact ⟨a, fun b hb => by simp [ha b hb], by simp [hlt]⟩
  · rcases hu with ⟨a₁, ha₁, hlt₁⟩
    rcases hv' with ⟨a₂, ha₂, hlt₂⟩
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact ⟨a₁, fun b hb => by simp [ha₁ b hb, ha₂ b (lt_trans hb hlt)],
        by simp [ha₂ a₁ hlt, hlt₁]⟩
    · exact ⟨a₁, fun b hb => by simp [ha₁ b hb, ha₂ b hb], by simp; omega⟩
    · exact ⟨a₂, fun b hb => by simp [ha₁ b (lt_trans hb hgt), ha₂ b hb],
        by simp [ha₁ a₂ hgt, hlt₂]⟩

private lemma exists_strict_min_finset {α : Type*} [DecidableEq α]
    (lt : α → α → Prop)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htrich : ∀ a b, a ≠ b → lt a b ∨ lt b a)
    (S : Finset α) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x = m ∨ lt m x := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a S' ha ih =>
    by_cases hS' : S'.Nonempty
    · obtain ⟨m, hmS', hm_min⟩ := ih hS'
      have hne : a ≠ m := fun h => ha (h ▸ hmS')
      rcases htrich a m hne with ham | hma
      · refine ⟨a, Finset.mem_insert_self _ _, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rcases hm_min x hx' with rfl | hmx
          · exact Or.inr ham
          · exact Or.inr (htrans a m x ham hmx)
      · refine ⟨m, Finset.mem_insert_of_mem hmS', fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inr hma
        · exact hm_min x hx'
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      subst hS'
      exact ⟨a, Finset.mem_singleton_self a, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩

private lemma mul_support_unique_min_of_order {r : ℕ}
    (lt : (Fin r →₀ ℕ) → (Fin r →₀ ℕ) → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (hadd : ∀ a₁ a₂ b₁ b₂, (a₁ = a₂ ∨ lt a₁ a₂) → (b₁ = b₂ ∨ lt b₁ b₂) →
      (a₁ ≠ a₂ ∨ b₁ ≠ b₂) → lt (a₁ + b₁) (a₂ + b₂))
    {Q R : MvPolynomial (Fin r) ℚ}
    {u : Fin r →₀ ℕ} (huQ : u ∈ Q.support) (hu_min : ∀ x ∈ Q.support, x = u ∨ lt u x)
    {β : Fin r →₀ ℕ} (hβR : β ∈ R.support) (hβ_min : ∀ y ∈ R.support, y = β ∨ lt β y) :
    u + β ∈ (Q * R).support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (u, β)]
  · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp huQ) (MvPolynomial.mem_support_iff.mp hβR)
  · rintro ⟨x, y⟩ hxy hne
    have hsum : x + y = u + β := Finset.mem_antidiagonal.mp hxy
    by_cases hxQ : x ∈ Q.support
    · by_cases hyR : y ∈ R.support
      · exfalso
        have hne_or : u ≠ x ∨ β ≠ y := by
          by_contra hboth
          push Not at hboth
          exact hne (Prod.ext hboth.1.symm hboth.2.symm)
        have hlt := hadd u x β y (by rcases hu_min x hxQ with rfl | h <;> [exact Or.inl rfl; exact Or.inr h])
          (by rcases hβ_min y hyR with rfl | h <;> [exact Or.inl rfl; exact Or.inr h]) hne_or
        rw [hsum] at hlt
        exact hirr _ hlt
      · simp [MvPolynomial.notMem_support_iff.mp hyR]
    · simp [MvPolynomial.notMem_support_iff.mp hxQ]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr rfl)

private lemma mul_support_two_minimizers {r : ℕ}
    {Q R : MvPolynomial (Fin r) ℚ} (hR : R ≠ 0) (w : Fin r → ℚ)
    {u₁ u₂ : Fin r →₀ ℕ} (hu₁ : u₁ ∈ Q.support) (hu₂ : u₂ ∈ Q.support) (hne : u₁ ≠ u₂)
    (hu₁_min : ∀ u ∈ Q.support, dotFinsupp w u₁ ≤ dotFinsupp w u)
    (hu₂_eq : dotFinsupp w u₂ = dotFinsupp w u₁) :
    ∃ e₁ ∈ (Q * R).support, ∃ e₂ ∈ (Q * R).support, e₁ ≠ e₂ ∧
      (∀ e ∈ (Q * R).support, dotFinsupp w e₁ ≤ dotFinsupp w e) ∧
      dotFinsupp w e₂ = dotFinsupp w e₁ := by
  classical
  let lt1 (x y : Fin r →₀ ℕ) : Prop :=
    dotFinsupp w x < dotFinsupp w y ∨ (dotFinsupp w x = dotFinsupp w y ∧ lexLt x y)
  let lt2 (x y : Fin r →₀ ℕ) : Prop :=
    dotFinsupp w x < dotFinsupp w y ∨ (dotFinsupp w x = dotFinsupp w y ∧ lexLt y x)
  have hlt1_irr : ∀ x, ¬ lt1 x x := by
    intro x h; rcases h with hlt | ⟨_, hl⟩
    · exact lt_irrefl _ hlt
    · exact lexLt_irrefl x hl
  have hlt2_irr : ∀ x, ¬ lt2 x x := by
    intro x h; rcases h with hlt | ⟨_, hl⟩
    · exact lt_irrefl _ hlt
    · exact lexLt_irrefl x hl
  have hlt1_trans : ∀ a b c, lt1 a b → lt1 b c → lt1 a c := by
    rintro a b c (h1 | ⟨e1, l1⟩) (h2 | ⟨e2, l2⟩)
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, lexLt_trans l1 l2⟩
  have hlt2_trans : ∀ a b c, lt2 a b → lt2 b c → lt2 a c := by
    rintro a b c (h1 | ⟨e1, l1⟩) (h2 | ⟨e2, l2⟩)
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, lexLt_trans l2 l1⟩
  have hlt1_trich : ∀ a b, a ≠ b → lt1 a b ∨ lt1 b a := by
    intro a b hab
    rcases lt_trichotomy (dotFinsupp w a) (dotFinsupp w b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lexLt_trichotomy hab with hl | hr
      · exact Or.inl (Or.inr ⟨heq, hl⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hr⟩)
    · exact Or.inr (Or.inl hgt)
  have hlt2_trich : ∀ a b, a ≠ b → lt2 a b ∨ lt2 b a := by
    intro a b hab
    rcases lt_trichotomy (dotFinsupp w a) (dotFinsupp w b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lexLt_trichotomy hab with hl | hr
      · exact Or.inr (Or.inr ⟨heq.symm, hl⟩)
      · exact Or.inl (Or.inr ⟨heq, hr⟩)
    · exact Or.inr (Or.inl hgt)
  have hlt1_add : ∀ a₁ a₂ b₁ b₂, (a₁ = a₂ ∨ lt1 a₁ a₂) → (b₁ = b₂ ∨ lt1 b₁ b₂) →
      (a₁ ≠ a₂ ∨ b₁ ≠ b₂) → lt1 (a₁ + b₁) (a₂ + b₂) := by
    intro a₁ a₂ b₁ b₂ ha hb hne'
    have hda : dotFinsupp w a₁ ≤ dotFinsupp w a₂ := by
      rcases ha with rfl | h1 | ⟨heq, _⟩ <;> [exact le_rfl; exact h1.le; exact heq.le]
    have hdb : dotFinsupp w b₁ ≤ dotFinsupp w b₂ := by
      rcases hb with rfl | h1 | ⟨heq, _⟩ <;> [exact le_rfl; exact h1.le; exact heq.le]
    by_cases hlt : dotFinsupp w a₁ + dotFinsupp w b₁ < dotFinsupp w a₂ + dotFinsupp w b₂
    · exact Or.inl (by rw [dotFinsupp_add, dotFinsupp_add]; exact hlt)
    · have heqa : dotFinsupp w a₁ = dotFinsupp w a₂ := by linarith
      have heqb : dotFinsupp w b₁ = dotFinsupp w b₂ := by linarith
      right
      refine ⟨by rw [dotFinsupp_add, dotFinsupp_add, heqa, heqb], ?_⟩
      have hla : a₁ = a₂ ∨ lexLt a₁ a₂ := by
        rcases ha with rfl | h1 | ⟨_, hl⟩
        · exact Or.inl rfl
        · linarith
        · exact Or.inr hl
      have hlb : b₁ = b₂ ∨ lexLt b₁ b₂ := by
        rcases hb with rfl | h1 | ⟨_, hl⟩
        · exact Or.inl rfl
        · linarith
        · exact Or.inr hl
      rcases hla with rfl | hla'
      · rcases hlb with rfl | hlb'
        · rcases hne' with h | h <;> exact absurd rfl h
        · rw [add_comm a₁ b₁, add_comm a₁ b₂]; exact lexLt_add_of_le hlb' (Or.inl rfl)
      · exact lexLt_add_of_le hla' hlb
  have hlt2_add : ∀ a₁ a₂ b₁ b₂, (a₁ = a₂ ∨ lt2 a₁ a₂) → (b₁ = b₂ ∨ lt2 b₁ b₂) →
      (a₁ ≠ a₂ ∨ b₁ ≠ b₂) → lt2 (a₁ + b₁) (a₂ + b₂) := by
    intro a₁ a₂ b₁ b₂ ha hb hne'
    have hda : dotFinsupp w a₁ ≤ dotFinsupp w a₂ := by
      rcases ha with rfl | h1 | ⟨heq, _⟩ <;> [exact le_rfl; exact h1.le; exact heq.le]
    have hdb : dotFinsupp w b₁ ≤ dotFinsupp w b₂ := by
      rcases hb with rfl | h1 | ⟨heq, _⟩ <;> [exact le_rfl; exact h1.le; exact heq.le]
    by_cases hlt : dotFinsupp w a₁ + dotFinsupp w b₁ < dotFinsupp w a₂ + dotFinsupp w b₂
    · exact Or.inl (by rw [dotFinsupp_add, dotFinsupp_add]; exact hlt)
    · have heqa : dotFinsupp w a₁ = dotFinsupp w a₂ := by linarith
      have heqb : dotFinsupp w b₁ = dotFinsupp w b₂ := by linarith
      right
      refine ⟨by rw [dotFinsupp_add, dotFinsupp_add, heqa, heqb], ?_⟩
      have hla : a₂ = a₁ ∨ lexLt a₂ a₁ := by
        rcases ha with rfl | h1 | ⟨_, hl⟩
        · exact Or.inl rfl
        · linarith
        · exact Or.inr hl
      have hlb : b₂ = b₁ ∨ lexLt b₂ b₁ := by
        rcases hb with rfl | h1 | ⟨_, hl⟩
        · exact Or.inl rfl
        · linarith
        · exact Or.inr hl
      rcases hla with rfl | hla'
      · rcases hlb with rfl | hlb'
        · rcases hne' with h | h <;> exact absurd rfl h
        · rw [add_comm a₂ b₂, add_comm a₂ b₁]; exact lexLt_add_of_le hlb' (Or.inl rfl)
      · exact lexLt_add_of_le hla' hlb
  have hQne : Q.support.Nonempty := ⟨u₁, hu₁⟩
  have hRne : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hR
  obtain ⟨p₁, hp₁Q, hp₁_min⟩ := exists_strict_min_finset lt1 hlt1_trans hlt1_trich Q.support hQne
  obtain ⟨p₂, hp₂Q, hp₂_min⟩ := exists_strict_min_finset lt2 hlt2_trans hlt2_trich Q.support hQne
  obtain ⟨β₁, hβ₁R, hβ₁_min⟩ := exists_strict_min_finset lt1 hlt1_trans hlt1_trich R.support hRne
  obtain ⟨β₂, hβ₂R, hβ₂_min⟩ := exists_strict_min_finset lt2 hlt2_trans hlt2_trich R.support hRne
  have he₁_mem : p₁ + β₁ ∈ (Q * R).support :=
    mul_support_unique_min_of_order lt1 hlt1_irr hlt1_add hp₁Q hp₁_min hβ₁R hβ₁_min
  have he₂_mem : p₂ + β₂ ∈ (Q * R).support :=
    mul_support_unique_min_of_order lt2 hlt2_irr hlt2_add hp₂Q hp₂_min hβ₂R hβ₂_min
  -- dotFinsupp w p₁ = dotFinsupp w p₂ = dotFinsupp w u₁, and dotFinsupp w β₁ = dotFinsupp w β₂
  have hp₁_dot : dotFinsupp w p₁ = dotFinsupp w u₁ := by
    have hle1 : dotFinsupp w u₁ ≤ dotFinsupp w p₁ := hu₁_min p₁ hp₁Q
    have hle2 : dotFinsupp w p₁ ≤ dotFinsupp w u₁ := by
      rcases hp₁_min u₁ hu₁ with rfl | hlt | ⟨heq, _⟩ <;> linarith
    linarith
  have hp₂_dot : dotFinsupp w p₂ = dotFinsupp w u₁ := by
    have hle1 : dotFinsupp w u₁ ≤ dotFinsupp w p₂ := hu₁_min p₂ hp₂Q
    have hle2 : dotFinsupp w p₂ ≤ dotFinsupp w u₁ := by
      rcases hp₂_min u₁ hu₁ with rfl | hlt | ⟨heq, _⟩ <;> linarith
    linarith
  have hβ_dot : dotFinsupp w β₁ = dotFinsupp w β₂ := by
    have hle1 : dotFinsupp w β₁ ≤ dotFinsupp w β₂ := by
      rcases hβ₁_min β₂ hβ₂R with rfl | hlt | ⟨heq, _⟩ <;> linarith
    have hle2 : dotFinsupp w β₂ ≤ dotFinsupp w β₁ := by
      rcases hβ₂_min β₁ hβ₁R with rfl | hlt | ⟨heq, _⟩ <;> linarith
    linarith
  have hp_lex : lexLt p₁ p₂ := by
    have hp_ne : p₁ ≠ p₂ := by
      intro heq
      subst heq
      -- Then both u₁ and u₂ equal p₁, contradicting u₁ ≠ u₂!
      have huniq : ∀ u ∈ Q.support, dotFinsupp w u = dotFinsupp w u₁ → u = p₁ := by
        intro u hu hd
        rcases hp₁_min u hu with rfl | hlt | ⟨_, hl1⟩
        · rfl
        · linarith
        · rcases hp₂_min u hu with rfl | hlt' | ⟨_, hl2⟩
          · rfl
          · linarith
          · exact absurd (lexLt_trans hl1 hl2) (lexLt_irrefl p₁)
      exact hne ((huniq u₁ hu₁ rfl).trans (huniq u₂ hu₂ hu₂_eq).symm)
    rcases hp₁_min p₂ hp₂Q with h | hlt | ⟨_, hl⟩
    · exact absurd h.symm hp_ne
    · linarith
    · exact hl
  have hβ_lex : β₁ = β₂ ∨ lexLt β₁ β₂ := by
    rcases hβ₁_min β₂ hβ₂R with h | hlt | ⟨_, hl⟩
    · exact Or.inl h.symm
    · linarith
    · exact Or.inr hl
  have he_ne : p₁ + β₁ ≠ p₂ + β₂ := fun h =>
    lexLt_irrefl _ (h ▸ lexLt_add_of_le hp_lex hβ_lex)
  refine ⟨p₁ + β₁, he₁_mem, p₂ + β₂, he₂_mem, he_ne, ?_, ?_⟩
  · intro e he
    have he_supp := MvPolynomial.support_mul Q R he
    rcases Finset.mem_add.mp he_supp with ⟨x, hxQ, y, hyR, rfl⟩
    rw [dotFinsupp_add, dotFinsupp_add]
    have hx_le : dotFinsupp w p₁ ≤ dotFinsupp w x := by
      rcases hp₁_min x hxQ with rfl | hlt | ⟨heq, _⟩ <;> linarith
    have hy_le : dotFinsupp w β₁ ≤ dotFinsupp w y := by
      rcases hβ₁_min y hyR with rfl | hlt | ⟨heq, _⟩ <;> linarith
    linarith
  · rw [dotFinsupp_add, dotFinsupp_add, hp₁_dot, hp₂_dot, hβ_dot]

/-! ### Step 5: Unified Group-Theoretic Unique Difference Lemma on `ZMod n` ($n \ge 5$ Odd) -/

private lemma zmod_two_mul_eq_zero_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) (x : ZMod n) :
    2 * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hcop : Nat.Coprime 2 n := by
      rcases hodd with ⟨m, rfl⟩
      rw [Nat.coprime_two_left]
      exact ⟨m, rfl⟩
    have hunit : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop
    rcases hunit with ⟨u, hu⟩
    have h1 : (u : ZMod n) * x = 0 := by rwa [hu]
    have h2 := congrArg (fun y : ZMod n => ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * y) h1
    simpa [← mul_assoc] using h2
  · rintro rfl; simp

private lemma unique_diff_of_disjoint_symm {n : ℕ} [NeZero n] (hodd : Odd n)
    {S₁ S₂ : Finset (ZMod n)}
    (hdisj : Disjoint S₁ S₂)
    (hS₁_ne : S₁.Nonempty) (hS₂_ne : S₂.Nonempty)
    (hS₁_sym : ∀ x ∈ S₁, -x ∈ S₁) (hS₂_sym : ∀ y ∈ S₂, -y ∈ S₂)
    (hS₁_le2 : S₁.card ≤ 2) (hS₂_le4 : S₂.card ≤ 4) :
    ∃ s : ZMod n, s ≠ 0 ∧ ∃ x₀ ∈ S₁, x₀ + s ∈ S₂ ∧
      ∀ x ∈ S₁, x + s ∈ S₂ → x = x₀ := by
  classical
  by_contra hnone
  push Not at hnone
  have h2z : ∀ z : ZMod n, 2 * z = 0 ↔ z = 0 := zmod_two_mul_eq_zero_of_odd hodd
  have hneg_eq : ∀ z : ZMod n, -z = z ↔ z = 0 := by
    intro z
    constructor
    · intro h
      apply (h2z z).mp
      linear_combination -h
    · rintro rfl; simp
  have hS₁_pos : 1 ≤ S₁.card := Finset.one_le_card.mpr hS₁_ne
  by_cases hcard1 : S₁.card = 1
  · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcard1
    subst hx₀
    obtain ⟨y₀, hy₀⟩ := hS₂_ne
    have hsne : y₀ - x₀ ≠ 0 := by
      intro h0
      have : y₀ = x₀ := sub_eq_zero.mp h0
      exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self x₀) (this ▸ hy₀)
    obtain ⟨x₁, hx₁, _, hne⟩ := hnone (y₀ - x₀) hsne x₀ (Finset.mem_singleton_self x₀) (by simpa)
    exact hne (Finset.mem_singleton.mp hx₁)
  · have hcard2 : S₁.card = 2 := by omega
    obtain ⟨a₁, a₂, ha12, hS₁_eq⟩ := Finset.card_eq_two.mp hcard2
    -- Pick u ∈ S₁ with u ≠ 0; then -u ∈ S₁ and -u ≠ u, so S₁ = {u, -u}
    obtain ⟨u, huS₁, hu_ne⟩ : ∃ u ∈ S₁, u ≠ 0 := by
      by_cases h1 : a₁ = 0
      · exact ⟨a₂, hS₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂), h1 ▸ ha12.symm⟩
      · exact ⟨a₁, hS₁_eq ▸ Finset.mem_insert_self a₁ _, h1⟩
    have hnegu_S₁ : -u ∈ S₁ := hS₁_sym u huS₁
    have hnegu_ne : -u ≠ u := fun h => hu_ne ((hneg_eq u).mp h)
    have hS₁_pair : S₁ = {u, -u} := by
      have hsub : ({u, -u} : Finset (ZMod n)) ⊆ S₁ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact huS₁
        · rw [Finset.mem_singleton.mp hx']; exact hnegu_S₁
      have hcard_pair : ({u, -u} : Finset (ZMod n)).card = 2 := Finset.card_pair hnegu_ne.symm
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let g : ZMod n := 2 * u
    have hg_ne : g ≠ 0 := fun h0 => hu_ne ((h2z u).mp h0)
    -- Every y ∈ S₂ satisfies y + g ∈ S₂!
    have hshift : ∀ y ∈ S₂, y + g ∈ S₂ := by
      intro y hy
      let s : ZMod n := y + u
      have hsne : s ≠ 0 := by
        intro h0
        have hyu : y = -u := eq_neg_of_add_eq_zero_left h0
        exact Finset.disjoint_left.mp hdisj hnegu_S₁ (hyu ▸ hy)
      have hmem1 : -u + s ∈ S₂ := by dsimp only [s]; simpa using hy
      obtain ⟨x₁, hx₁S₁, hx₁_in, hx₁_ne⟩ := hnone s hsne (-u) hnegu_S₁ hmem1
      rw [hS₁_pair, Finset.mem_insert, Finset.mem_singleton] at hx₁S₁
      have hx₁_eq : x₁ = u := hx₁S₁.resolve_right hx₁_ne
      rw [hx₁_eq] at hx₁_in
      have heq : u + s = y + g := by dsimp only [s, g]; ring
      rwa [heq] at hx₁_in
    have hshift_n : ∀ y ∈ S₂, ∀ k : ℕ, y + k • g ∈ S₂ := by
      intro y hy k
      induction k with
      | zero => simpa using hy
      | succ k ih =>
        have : y + (k + 1) • g = (y + k • g) + g := by rw [succ_nsmul, add_assoc]
        rw [this]; exact hshift _ ih
    let d : ℕ := addOrderOf g
    have hd_dvd : d ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    have hd_odd : Odd d := hodd.of_dvd_nat hd_dvd
    have hd_ne1 : d ≠ 1 := by
      intro h1
      have h0 := addOrderOf_nsmul_eq_zero g
      rw [show addOrderOf g = 1 from h1, one_nsmul] at h0
      exact hg_ne h0
    have hd_pos : 0 < d := by
      rcases hd_odd with ⟨m, hm⟩; omega
    have hd_ge3 : 3 ≤ d := by
      rcases hd_odd with ⟨m, hm⟩; omega
    obtain ⟨y₀, hy₀⟩ := hS₂_ne
    let orbit (y : ZMod n) : Finset (ZMod n) := (Finset.range d).image (fun k => y + k • g)
    have horbit_card : ∀ y : ZMod n, (orbit y).card = d := by
      intro y
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj heq
      have hi' : i < d := Finset.mem_range.mp hi
      have hj' : j < d := Finset.mem_range.mp hj
      have hkeq : i • g = j • g := add_left_cancel heq
      rcases le_total i j with hij | hji
      · have h0 : (j - i) • g = 0 := by
          have : (j - i) • g + i • g = j • g := by rw [← add_nsmul, Nat.sub_add_cancel hij]
          rw [hkeq] at this; exact add_right_cancel (this.trans (zero_add _).symm)
        have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
        have hji0 : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have h0 : (i - j) • g = 0 := by
          have : (i - j) • g + j • g = i • g := by rw [← add_nsmul, Nat.sub_add_cancel hji]
          rw [← hkeq] at this; exact add_right_cancel (this.trans (zero_add _).symm)
        have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
        have hij0 : i - j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    have horbit_sub : ∀ y ∈ S₂, orbit y ⊆ S₂ := by
      intro y hy z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      exact hshift_n y hy k
    have hd_le4 : d ≤ 4 := by
      have := Finset.card_le_card (horbit_sub y₀ hy₀)
      rw [horbit_card y₀] at this
      omega
    have hd3 : d = 3 := by rcases hd_odd with ⟨m, hm⟩; omega
    have h3g : (3 : ℕ) • g = 0 := by rw [← hd3]; exact addOrderOf_nsmul_eq_zero g
    -- S₂ must equal orbit y₀ (if z ∈ S₂ \ orbit y₀, orbit z is disjoint from orbit y₀, giving |S₂| ≥ 6 > 4!)
    have hS₂_eq : S₂ = orbit y₀ := by
      by_contra hne_orb
      have hssub : orbit y₀ ⊂ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨horbit_sub y₀ hy₀, Ne.symm hne_orb⟩
      obtain ⟨z, hzS₂, hzn⟩ := Finset.exists_of_ssubset hssub
      have hdisj_orb : Disjoint (orbit y₀) (orbit z) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rcases Finset.mem_image.mp hw1 with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨j, hj, heq⟩
        apply hzn
        have hi3 : i < 3 := hd3 ▸ Finset.mem_range.mp hi
        have hj3 : j < 3 := hd3 ▸ Finset.mem_range.mp hj
        refine Finset.mem_image.mpr ⟨(i + 3 - j) % 3, Finset.mem_range.mpr (by rw [hd3]; exact Nat.mod_lt _ (by decide)), ?_⟩
        have hstep : z = y₀ + ((i + 3 - j) % 3) • g := by
          have hmod : (i + 3 - j) % 3 + j ≡ i [MOD 3] := by
            rw [Nat.ModEq]; omega
          have hnsmul_mod : ∀ a b : ℕ, a % 3 = b % 3 → a • g = b • g := by
            intro a b hab
            have hda : a • g = (a % 3) • g := by
              conv_lhs => rw [← Nat.div_add_mod a 3]
              rw [add_nsmul, mul_nsmul, h3g, smul_zero, zero_add]
            have hdb : b • g = (b % 3) • g := by
              conv_lhs => rw [← Nat.div_add_mod b 3]
              rw [add_nsmul, mul_nsmul, h3g, smul_zero, zero_add]
            rw [hda, hdb, hab]
          have hsum_g : ((i + 3 - j) % 3) • g + j • g = i • g := by
            rw [← add_nsmul]; exact hnsmul_mod _ _ hmod
          linear_combination heq - hsum_g
        exact hstep.symm
      have hcard6 : (orbit y₀ ∪ orbit z).card ≤ S₂.card :=
        Finset.card_le_card (Finset.union_subset (horbit_sub y₀ hy₀) (horbit_sub z hzS₂))
      rw [Finset.card_union_of_disjoint hdisj_orb, horbit_card y₀, horbit_card z, hd3] at hcard6
      omega
    -- Symmetry -y₀ ∈ S₂ = {y₀, y₀ + g, y₀ + 2•g} forces 0 ∈ S₂!
    have hzero_S₂ : (0 : ZMod n) ∈ S₂ := by
      have hnegy : -y₀ ∈ orbit y₀ := hS₂_eq ▸ hS₂_sym y₀ hy₀
      rcases Finset.mem_image.mp hnegy with ⟨k, hk, hkeq⟩
      have hk3 : k < 3 := hd3 ▸ Finset.mem_range.mp hk
      have h3g' : 3 * g = 0 := by simpa [nsmul_eq_mul] using h3g
      interval_cases k
      · simp only [zero_nsmul, add_zero] at hkeq
        have hy0 : y₀ = 0 := (hneg_eq y₀).mp hkeq.symm
        exact hy0 ▸ hy₀
      · simp only [one_nsmul] at hkeq
        have hmem2 : y₀ + (2 : ℕ) • g ∈ S₂ := hshift_n y₀ hy₀ 2
        have hzero : y₀ + (2 : ℕ) • g = 0 := by
          apply (h2z _).mp
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination hkeq + h3g'
        exact hzero ▸ hmem2
      · have hmem1 : y₀ + (1 : ℕ) • g ∈ S₂ := hshift_n y₀ hy₀ 1
        have hzero : y₀ + (1 : ℕ) • g = 0 := by
          apply (h2z _).mp
          simp only [nsmul_eq_mul, Nat.cast_one, one_mul]
          simp only [nsmul_eq_mul, Nat.cast_ofNat] at hkeq
          linear_combination hkeq
        exact hzero ▸ hmem1
    -- Finally 0 + 2•g = 4*u = u ∈ S₂ (since 3*g = 0 ⇒ 2*(3*u) = 0 ⇒ 3*u = 0), contradicting Disjoint S₁ S₂!
    have hu_S₂ : u ∈ S₂ := by
      have h2g : (0 : ZMod n) + (2 : ℕ) • g ∈ S₂ := hshift_n 0 hzero_S₂ 2
      have h3u : 3 * u = 0 := by
        apply (h2z (3 * u)).mp
        have h3g' : 3 * g = 0 := by simpa [nsmul_eq_mul] using h3g
        dsimp only [g] at h3g'
        linear_combination h3g'
      have heq : (0 : ZMod n) + (2 : ℕ) • g = u := by
        simp only [zero_add, nsmul_eq_mul, Nat.cast_ofNat, g]
        linear_combination h3u
      exact heq ▸ h2g
    exact Finset.disjoint_left.mp hdisj huS₁ hu_S₂

private lemma unique_difference_odd {n : ℕ} [NeZero n] (hn : 5 ≤ n) (hodd : Odd n)
    (a : ZMod n → ℚ) (hsym : ∀ k : ZMod n, a (-k) = a k)
    (huniq_tie : ∀ x₁ y₁ x₂ y₂ : ℕ,
      x₁ < y₁ → 2 * y₁ < n → x₂ < y₂ → 2 * y₂ < n →
      a (x₁ : ZMod n) = a (y₁ : ZMod n) → a (x₂ : ZMod n) = a (y₂ : ZMod n) →
      x₁ = x₂ ∧ y₁ = y₂) :
    ∃ s : ZMod n, s ≠ 0 ∧ ∃ k₀ : ZMod n,
      ∀ k : ZMod n, k ≠ k₀ → a k₀ - a (k₀ + s) < a k - a (k + s) := by
  classical
  have himg_ne : (Finset.univ.image a).Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let Amin : ℚ := (Finset.univ.image a).min' himg_ne
  let Amax : ℚ := (Finset.univ.image a).max' himg_ne
  have hAmin_le : ∀ k : ZMod n, Amin ≤ a k := fun k =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem a (Finset.mem_univ k))
  have hle_Amax : ∀ k : ZMod n, a k ≤ Amax := fun k =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem a (Finset.mem_univ k))
  let Smin : Finset (ZMod n) := Finset.univ.filter (fun k => a k = Amin)
  let Smax : Finset (ZMod n) := Finset.univ.filter (fun k => a k = Amax)
  have hSmin_ne : Smin.Nonempty := by
    rcases Finset.mem_image.mp (Finset.min'_mem _ himg_ne) with ⟨k, _, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hSmax_ne : Smax.Nonempty := by
    rcases Finset.mem_image.mp (Finset.max'_mem _ himg_ne) with ⟨k, _, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let H : Finset ℕ := Finset.range ((n + 1) / 2)
  have hmemH : ∀ x : ℕ, x ∈ H ↔ 2 * x < n := by
    intro x; simp only [H, Finset.mem_range]; rcases hodd with ⟨m, rfl⟩; omega
  let Tmin : Finset ℕ := H.filter (fun x : ℕ => a (x : ZMod n) = Amin)
  let Tmax : Finset ℕ := H.filter (fun x : ℕ => a (x : ZMod n) = Amax)
  have hT_le2 : ∀ (v : ℚ), (H.filter (fun x : ℕ => a (x : ZMod n) = v)).card ≤ 2 := by
    intro v
    by_contra hgt
    have h3 : 3 ≤ (H.filter (fun x : ℕ => a (x : ZMod n) = v)).card := by omega
    obtain ⟨x₁, hx₁, hx₁_min⟩ := (H.filter (fun x : ℕ => a (x : ZMod n) = v)).exists_min_image id (Finset.card_pos.mp (by omega))
    have h2 : 2 ≤ ((H.filter (fun x : ℕ => a (x : ZMod n) = v)).erase x₁).card := by
      rw [Finset.card_erase_of_mem hx₁]; omega
    obtain ⟨x₂, hx₂, x₃, hx₃, h23⟩ := Finset.one_lt_card.mp (by omega : 1 < ((H.filter (fun x : ℕ => a (x : ZMod n) = v)).erase x₁).card)
    have hx₂' := Finset.mem_erase.mp hx₂
    have hx₃' := Finset.mem_erase.mp hx₃
    have h12 : x₁ < x₂ := lt_of_le_of_ne (hx₁_min x₂ hx₂'.2) hx₂'.1.symm
    have h13 : x₁ < x₃ := lt_of_le_of_ne (hx₁_min x₃ hx₃'.2) hx₃'.1.symm
    have h1v := (Finset.mem_filter.mp hx₁).2
    have h2v := (Finset.mem_filter.mp hx₂'.2).2
    have h3v := (Finset.mem_filter.mp hx₃'.2).2
    have h2H := (hmemH x₂).mp (Finset.mem_filter.mp hx₂'.2).1
    have h3H := (hmemH x₃).mp (Finset.mem_filter.mp hx₃'.2).1
    have ⟨_, hy⟩ := huniq_tie x₁ x₂ x₁ x₃ h12 h2H h13 h3H (h1v.trans h2v.symm) (h1v.trans h3v.symm)
    exact h23 hy
  have hTmin_le2 : Tmin.card ≤ 2 := hT_le2 Amin
  have hTmax_le2 : Tmax.card ≤ 2 := hT_le2 Amax
  have hAmin_lt : Amin < Amax := by
    rcases lt_or_eq_of_le (Finset.min'_le _ _ (Finset.max'_mem _ himg_ne)) with hlt | heq
    · exact hlt
    · exfalso
      have hH_sub : H ⊆ Tmin := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨hx, ?_⟩
        have h1 := hAmin_le (x : ZMod n)
        have h2 := hle_Amax (x : ZMod n)
        linarith
      have hcardH : H.card = (n + 1) / 2 := Finset.card_range _
      have := Finset.card_le_card hH_sub
      omega
  have hdisj : Disjoint Smin Smax := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    linarith
  -- Every symmetric S = {k : a k = v} has |S| ≤ 2 * |T|
  have hS_card_bound : ∀ (v : ℚ),
      (Finset.univ.filter (fun k : ZMod n => a k = v)).card ≤
        2 * (H.filter (fun x : ℕ => a (x : ZMod n) = v)).card := by
    intro v
    let S := Finset.univ.filter (fun k : ZMod n => a k = v)
    let T : Finset ℕ := H.filter (fun x : ℕ => a (x : ZMod n) = v)
    have hsub : S ⊆ T.image (fun x : ℕ => (x : ZMod n)) ∪ T.image (fun x : ℕ => -(x : ZMod n)) := by
      intro k hk
      have hak : a k = v := (Finset.mem_filter.mp hk).2
      by_cases hlt : 2 * k.val < n
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.val, ?_, ZMod.natCast_zmod_val k⟩)
        exact Finset.mem_filter.mpr ⟨(hmemH k.val).mpr hlt, by rwa [ZMod.natCast_zmod_val]⟩
      · have hne0 : k ≠ 0 := by rintro rfl; simp at hlt; omega
        have hneg_lt : 2 * (-k).val < n := by
          have : NeZero k := ⟨hne0⟩
          have hvn : (-k).val = n - k.val := ZMod.val_neg_of_ne_zero k
          rw [hvn]
          rcases hodd with ⟨m, rfl⟩
          have := k.val_lt
          omega
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(-k).val, ?_, by rw [ZMod.natCast_zmod_val, neg_neg]⟩)
        exact Finset.mem_filter.mpr ⟨(hmemH (-k).val).mpr hneg_lt, by rw [ZMod.natCast_zmod_val, hsym, hak]⟩
    calc
      S.card ≤ (T.image (fun x : ℕ => (x : ZMod n)) ∪ T.image (fun x : ℕ => -(x : ZMod n))).card :=
        Finset.card_le_card hsub
      _ ≤ (T.image (fun x : ℕ => (x : ZMod n))).card + (T.image (fun x : ℕ => -(x : ZMod n))).card :=
        Finset.card_union_le _ _
      _ ≤ T.card + T.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * T.card := by ring
  -- At least one of Tmin, Tmax has card ≤ 1 (else two distinct pairs tie!)
  have hone_le1 : Tmin.card ≤ 1 ∨ Tmax.card ≤ 1 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨x₁, hx₁, y₁, hy₁, h1ne⟩ := Finset.one_lt_card.mp hboth.1
    obtain ⟨x₂, hx₂, y₂, hy₂, h2ne⟩ := Finset.one_lt_card.mp hboth.2
    have hord1 : ∃ p q, p < q ∧ 2 * q < n ∧ a (p : ZMod n) = Amin ∧ a (q : ZMod n) = Amin := by
      rcases lt_or_gt_of_ne h1ne with hlt | hgt
      · exact ⟨x₁, y₁, hlt, (hmemH y₁).mp (Finset.mem_filter.mp hy₁).1,
          (Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hy₁).2⟩
      · exact ⟨y₁, x₁, hgt, (hmemH x₁).mp (Finset.mem_filter.mp hx₁).1,
          (Finset.mem_filter.mp hy₁).2, (Finset.mem_filter.mp hx₁).2⟩
    have hord2 : ∃ p q, p < q ∧ 2 * q < n ∧ a (p : ZMod n) = Amax ∧ a (q : ZMod n) = Amax := by
      rcases lt_or_gt_of_ne h2ne with hlt | hgt
      · exact ⟨x₂, y₂, hlt, (hmemH y₂).mp (Finset.mem_filter.mp hy₂).1,
          (Finset.mem_filter.mp hx₂).2, (Finset.mem_filter.mp hy₂).2⟩
      · exact ⟨y₂, x₂, hgt, (hmemH x₂).mp (Finset.mem_filter.mp hx₂).1,
          (Finset.mem_filter.mp hy₂).2, (Finset.mem_filter.mp hx₂).2⟩
    rcases hord1 with ⟨p₁, q₁, hpq1, hq1, hp1a, hq1a⟩
    rcases hord2 with ⟨p₂, q₂, hpq2, hq2, hp2a, hq2a⟩
    have ⟨hp_eq, _⟩ := huniq_tie p₁ q₁ p₂ q₂ hpq1 hq1 hpq2 hq2 (hp1a.trans hq1a.symm) (hp2a.trans hq2a.symm)
    rw [hp_eq] at hp1a
    linarith
  have hSmin_sym : ∀ x ∈ Smin, -x ∈ Smin := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsym]; exact (Finset.mem_filter.mp hx).2⟩
  have hSmax_sym : ∀ x ∈ Smax, -x ∈ Smax := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsym]; exact (Finset.mem_filter.mp hx).2⟩
  have hSmin_le4 : Smin.card ≤ 4 := by
    have h : Smin.card ≤ 2 * Tmin.card := hS_card_bound Amin
    omega
  have hSmax_le4 : Smax.card ≤ 4 := by
    have h : Smax.card ≤ 2 * Tmax.card := hS_card_bound Amax
    omega
  rcases hone_le1 with hTmin1 | hTmax1
  · have hSmin_le2 : Smin.card ≤ 2 := by
      have h : Smin.card ≤ 2 * Tmin.card := hS_card_bound Amin
      omega
    obtain ⟨s, hsne, k₀, hk₀_min, hk₀s_max, huniq⟩ :=
      unique_diff_of_disjoint_symm hodd hdisj hSmin_ne hSmax_ne hSmin_sym hSmax_sym hSmin_le2 hSmax_le4
    refine ⟨s, hsne, k₀, fun k hkne => ?_⟩
    have h0 : a k₀ - a (k₀ + s) = Amin - Amax := by
      rw [(Finset.mem_filter.mp hk₀_min).2, (Finset.mem_filter.mp hk₀s_max).2]
    have hge : Amin - Amax ≤ a k - a (k + s) := by linarith [hAmin_le k, hle_Amax (k + s)]
    rw [h0]
    refine lt_of_le_of_ne hge ?_
    intro heq
    have hk_min : k ∈ Smin := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by linarith [hAmin_le k, hle_Amax (k + s)]⟩
    have hks_max : k + s ∈ Smax := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hAmin_le k, hle_Amax (k + s)]⟩
    exact hkne (huniq k hk_min hks_max)
  · have hSmax_le2 : Smax.card ≤ 2 := by
      have h : Smax.card ≤ 2 * Tmax.card := hS_card_bound Amax
      omega
    obtain ⟨s', hs'ne, y₀, hy₀_max, hy₀s'_min, huniq⟩ :=
      unique_diff_of_disjoint_symm hodd hdisj.symm hSmax_ne hSmin_ne hSmax_sym hSmin_sym hSmax_le2 hSmin_le4
    let s : ZMod n := -s'
    let k₀ : ZMod n := y₀ + s'
    have hsne : s ≠ 0 := neg_ne_zero.mpr hs'ne
    have hk₀s : k₀ + s = y₀ := by dsimp only [k₀, s]; ring
    refine ⟨s, hsne, k₀, fun k hkne => ?_⟩
    have h0 : a k₀ - a (k₀ + s) = Amin - Amax := by
      rw [hk₀s, (Finset.mem_filter.mp hy₀s'_min).2, (Finset.mem_filter.mp hy₀_max).2]
    have hge : Amin - Amax ≤ a k - a (k + s) := by linarith [hAmin_le k, hle_Amax (k + s)]
    rw [h0]
    refine lt_of_le_of_ne hge ?_
    intro heq
    have hk_min : k ∈ Smin := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by linarith [hAmin_le k, hle_Amax (k + s)]⟩
    have hks_max : k + s ∈ Smax := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hAmin_le k, hle_Amax (k + s)]⟩
    have hks_add : (k + s) + s' = k := by dsimp only [s]; ring
    have hy_eq : k + s = y₀ := huniq (k + s) hks_max (hks_add.symm ▸ hk_min)
    apply hkne
    dsimp only [k₀]
    rw [← hy_eq, hks_add]

/-! ### Step 6: Main Odd-Cycle Theorem (`no_uniform_mixing_odd_cycle_of_schanuel`) -/

/-- **Odd-Cycle Exclusion under Schanuel's Conjecture**: For every odd $n \ge 5$, assuming
`SchanuelConjecture`, the cycle graph $C_n$ does not admit instantaneous uniform mixing. -/
theorem no_uniform_mixing_odd_cycle_of_schanuel (hSchanuel : SchanuelConjecture)
    {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) : ¬ HasUniformMixing n := by
  classical
  intro ⟨τ, hmix⟩
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  have hτ_ne : τ ≠ 0 := uniformMixing_time_ne_zero (by omega) hmix
  have hauto : ∀ s : ZMod n, s ≠ 0 → autocorr n τ s = 0 :=
    (uniformMixing_iff_autocorr (by omega) τ).mp hmix
  -- Step 1: Explicit ℤ-basis μ_a = θ₁^a of rank r = φ(n)/2 ≥ 2
  obtain ⟨hr2, hμ_li, c, hc_eq, hc_sym⟩ := odd_cycle_zbasis hn hodd
  let r : ℕ := Nat.totient n / 2
  let μ : Fin r → ℂ := fun a => (cycleEig n 1 : ℂ) ^ a.val
  have hμ0 : μ ⟨0, by omega⟩ = 1 := by simp [μ]
  have hμ_alg : ∀ a : Fin r, IsAlgebraic ℚ (μ a) := by
    intro a
    apply isAlgebraic_iff_isIntegral.mpr
    have hζQ : IsIntegral ℚ (cycleZeta n) := by
      refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
      simp [(cycleZeta_isPrimitiveRoot (by omega : n ≠ 0)).pow_eq_one]
    have hinv : (cycleZeta n)⁻¹ = cycleZeta n ^ (n - 1) :=
      (eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ, Nat.sub_add_cancel (by omega),
          (cycleZeta_isPrimitiveRoot (by omega : n ≠ 0)).pow_eq_one])).symm
    have hθ₁ : (cycleEig n 1 : ℂ) = cycleZeta n + cycleZeta n ^ (n - 1) := by
      rw [← hinv]; simpa using cycleEig_eq_zeta_add_inv n 1
    dsimp only [μ]
    rw [hθ₁]
    exact (hζQ.add (hζQ.pow _)).pow _
  -- Step 2a: Schanuel gives b₀ : Fin r with {t_a : a ≠ b₀} algebraically independent over ℚ
  let t : Fin r → ℂ := fun a => Complex.exp (Complex.I * (τ : ℂ) * μ a)
  have ht_ne : ∀ a : Fin r, t a ≠ 0 := fun a => Complex.exp_ne_zero _
  obtain ⟨b₀, hind⟩ := schanuel_exists_algIndep_codim1 hSchanuel (by omega) hτ_ne μ hμ0 hμ_li hμ_alg
  -- Build cleared-denominator autocorrelation polynomials G s ∈ ℚ[X_0, ..., X_{r-1}]
  let D : Fin r → ℕ := fun a =>
    (Finset.univ.image (fun p : ZMod n × ZMod n => (c p.2 a - c p.1 a).toNat)).max'
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hD_nonneg : ∀ (k l : ZMod n) (a : Fin r), 0 ≤ c k a - c l a + (D a : ℤ) := by
    intro k l a
    have hle : (c l a - c k a).toNat ≤ D a :=
      Finset.le_max' (Finset.univ.image (fun p : ZMod n × ZMod n => (c p.2 a - c p.1 a).toNat)) _
        (Finset.mem_image_of_mem (fun p : ZMod n × ZMod n => (c p.2 a - c p.1 a).toNat)
          (Finset.mem_univ (k, l)))
    have hleZ : ((c l a - c k a).toNat : ℤ) ≤ (D a : ℤ) := Int.ofNat_le.mpr hle
    have hself : c l a - c k a ≤ ((c l a - c k a).toNat : ℤ) := by omega
    omega
  let expOf (k s : ZMod n) : Fin r →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun a => (c k a - c (k + s) a + (D a : ℤ)).toNat
  have hexpOf_apply : ∀ (k s : ZMod n) (a : Fin r),
      ((expOf k s a : ℕ) : ℤ) = c k a - c (k + s) a + (D a : ℤ) := by
    intro k s a
    change (((c k a - c (k + s) a + (D a : ℤ)).toNat : ℕ) : ℤ) = _
    exact Int.toNat_of_nonneg (hD_nonneg k (k + s) a)
  let G (s : ZMod n) : MvPolynomial (Fin r) ℚ :=
    ∑ k : ZMod n, MvPolynomial.monomial (expOf k s) (1 : ℚ)
  have hG_ne : ∀ s : ZMod n, G s ≠ 0 := by
    intro s h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin r => (1 : ℚ))) h0
    simp only [G, map_sum, MvPolynomial.eval_monomial, one_pow, Finsupp.prod,
      Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, map_zero] at hev
    exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hev
  have hG_eval : ∀ s : ZMod n, MvPolynomial.aeval t (G s) =
      (∏ a : Fin r, t a ^ D a) * autocorr n τ s := by
    intro s
    dsimp only [G, autocorr]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    have hprod_eq : (Finsupp.prod (expOf k s) fun a e => t a ^ e) =
        ∏ a : Fin r, t a ^ (expOf k s a) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [hprod_eq]
    have hfactor : ∀ a : Fin r,
        t a ^ (expOf k s a) =
          Complex.exp (Complex.I * (τ : ℂ) * (((c k a - c (k + s) a + (D a : ℤ) : ℤ) : ℂ) * μ a)) := by
      intro a
      dsimp only [t]
      rw [← Complex.exp_nat_mul]
      congr 1
      have hcast : ((expOf k s a : ℕ) : ℂ) = ((c k a - c (k + s) a + (D a : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast hexpOf_apply k s a
      rw [hcast]; ring
    have hprod_exp : (∏ a : Fin r, t a ^ (expOf k s a)) =
        Complex.exp (∑ a : Fin r,
          Complex.I * (τ : ℂ) * (((c k a - c (k + s) a + (D a : ℤ) : ℤ) : ℂ) * μ a)) := by
      rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun a _ => hfactor a
    have hprod_D : (∏ a : Fin r, t a ^ D a) =
        Complex.exp (∑ a : Fin r, Complex.I * (τ : ℂ) * ((D a : ℂ) * μ a)) := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun a _ => ?_
      dsimp only [t]; rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hprod_exp, hprod_D, ← Complex.exp_add]
    congr 1
    rw [hc_eq k, hc_eq (k + s), ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by push_cast; ring
  have hG_zero : ∀ s : ZMod n, s ≠ 0 → MvPolynomial.aeval t (G s) = 0 := by
    intro s hs
    rw [hG_eval s, hauto s hs, mul_zero]
  have hG_supp : ∀ (s : ZMod n) (e : Fin r →₀ ℕ), e ∈ (G s).support ↔ ∃ k : ZMod n, expOf k s = e := by
    intro s e
    rw [MvPolynomial.mem_support_iff]
    have hcoeff : (G s).coeff e = ∑ k : ZMod n, if expOf k s = e then (1 : ℚ) else 0 := by
      dsimp only [G]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.coeff_monomial]
    rw [hcoeff]
    constructor
    · intro hne
      by_contra hnone
      push Not at hnone
      apply hne
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hnone k]
    · rintro ⟨k₀, hk₀⟩
      have hpos : (0 : ℚ) < ∑ k : ZMod n, if expOf k s = e then (1 : ℚ) else 0 := by
        have h1 : (1 : ℚ) ≤ ∑ k : ZMod n, if expOf k s = e then (1 : ℚ) else 0 := by
          have := Finset.single_le_sum (f := fun k : ZMod n => if expOf k s = e then (1 : ℚ) else 0)
            (fun k _ => by split_ifs <;> norm_num) (Finset.mem_univ k₀)
          simpa [hk₀] using this
        linarith
      exact hpos.ne'
  -- Step 2b: UFD Principal Kernel gives Q with |supp Q| ≥ 2 dividing every G s (s ≠ 0)!
  have h1_ne : (1 : ZMod n) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
    omega
  obtain ⟨Q, hQ_supp2, hQ_dvd⟩ :=
    ufd_principal_kernel b₀ t ht_ne hind (hG_ne 1) (hG_zero 1 h1_ne)
  -- Step 3: Ostrowski weight w avoiding all non-parallel eigenvalue differences!
  let H : Finset ℕ := Finset.range ((n + 1) / 2)
  have hmemH : ∀ x : ℕ, x ∈ H ↔ 2 * x < n := by
    intro x; simp only [H, Finset.mem_range]; rcases hodd with ⟨m, rfl⟩; omega
  let Δ : Finset (Fin r → ℤ) :=
    ((H ×ˢ H).filter (fun p => p.1 < p.2)).image
      (fun p => fun a => c (p.1 : ZMod n) a - c (p.2 : ZMod n) a)
  have hΔ_ne : ∀ δ ∈ Δ, δ ≠ 0 := by
    intro δ hδ h0
    rcases Finset.mem_image.mp hδ with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_filter.mp hxy with ⟨hprod, hlt⟩
    rcases Finset.mem_product.mp hprod with ⟨hxH, hyH⟩
    have hxlt : 2 * x < n := (hmemH x).mp hxH
    have hylt : 2 * y < n := (hmemH y).mp hyH
    have hceq : ∀ a, c (x : ZMod n) a = c (y : ZMod n) a := fun a => sub_eq_zero.mp (congrFun h0 a)
    have heig : cycleEig n x = cycleEig n y := by
      apply Complex.ofReal_injective
      have hxval : (x : ZMod n).val = x := ZMod.val_natCast_of_lt (by omega)
      have hyval : (y : ZMod n).val = y := ZMod.val_natCast_of_lt (by omega)
      rw [← hxval, ← hyval, hc_eq (x : ZMod n), hc_eq (y : ZMod n)]
      exact Finset.sum_congr rfl fun a _ => by rw [hceq a]
    have hxy_eq : x = y := by
      by_contra hne
      have hlt_ang : 2 * Real.pi * (x : ℝ) / (n : ℝ) < 2 * Real.pi * (y : ℝ) / (n : ℝ) := by
        apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr hn0)
        have hltR : (x : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hlt
        nlinarith [Real.pi_pos]
      have hy_pi : 2 * Real.pi * (y : ℝ) / (n : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn0)]
        have : 2 * (y : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * y ≤ n)
        nlinarith [Real.pi_pos]
      have hcos_lt := Real.strictAntiOn_cos
        ⟨by positivity, le_trans hlt_ang.le hy_pi⟩ ⟨by positivity, hy_pi⟩ hlt_ang
      unfold cycleEig at heig
      linarith
    omega
  obtain ⟨w, u₁, u₂, v, hu₁Q, hu₂Q, hu_ne, _hv_ne, hu₁_min, hu₂_eq, hparallel⟩ :=
    exists_ostrowski_weight Q.support hQ_supp2 Δ hΔ_ne
  -- Step 4: By no_parallel_cosine_diff_odd, at most ONE pair in {0, ..., (n-1)/2} ties under a(k) = ⟨w, c_k⟩!
  let a : ZMod n → ℚ := fun k => dotZ w (c k)
  have ha_sym : ∀ k : ZMod n, a (-k) = a k := fun k => by dsimp only [a]; rw [hc_sym k]
  have ha_uniq_tie : ∀ x₁ y₁ x₂ y₂ : ℕ,
      x₁ < y₁ → 2 * y₁ < n → x₂ < y₂ → 2 * y₂ < n →
      a (x₁ : ZMod n) = a (y₁ : ZMod n) → a (x₂ : ZMod n) = a (y₂ : ZMod n) →
      x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ h1 hy1 h2 hy2 heq1 heq2
    let δ₁ : Fin r → ℤ := fun i => c (x₁ : ZMod n) i - c (y₁ : ZMod n) i
    let δ₂ : Fin r → ℤ := fun i => c (x₂ : ZMod n) i - c (y₂ : ZMod n) i
    have hδ₁_mem : δ₁ ∈ Δ := Finset.mem_image.mpr ⟨(x₁, y₁),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hmemH x₁).mpr (by omega), (hmemH y₁).mpr hy1⟩, h1⟩, rfl⟩
    have hδ₂_mem : δ₂ ∈ Δ := Finset.mem_image.mpr ⟨(x₂, y₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hmemH x₂).mpr (by omega), (hmemH y₂).mpr hy2⟩, h2⟩, rfl⟩
    have hdot1 : dotZ w δ₁ = 0 := by
      have : dotZ w δ₁ = a (x₁ : ZMod n) - a (y₁ : ZMod n) := by
        simp only [dotZ, a, δ₁, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      rw [this, heq1, sub_self]
    have hdot2 : dotZ w δ₂ = 0 := by
      have : dotZ w δ₂ = a (x₂ : ZMod n) - a (y₂ : ZMod n) := by
        simp only [dotZ, a, δ₂, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      rw [this, heq2, sub_self]
    obtain ⟨q₁, hq₁_ne, hq₁_eq⟩ := hparallel δ₁ hδ₁_mem hdot1
    obtain ⟨q₂, hq₂_ne, hq₂_eq⟩ := hparallel δ₂ hδ₂_mem hdot2
    let q : ℚ := q₁ / q₂
    have hq_ne : q ≠ 0 := div_ne_zero hq₁_ne hq₂_ne
    have hrel_c : ∀ i : Fin r, (δ₁ i : ℚ) = q * (δ₂ i : ℚ) := by
      intro i
      rw [hq₁_eq i, hq₂_eq i]
      dsimp only [q]; field_simp [hq₂_ne]
    have hrel_eig : cycleEig n x₁ - cycleEig n y₁ = q * (cycleEig n x₂ - cycleEig n y₂) := by
      apply Complex.ofReal_injective
      push_cast
      have hx1v : (x₁ : ZMod n).val = x₁ := ZMod.val_natCast_of_lt (by omega)
      have hy1v : (y₁ : ZMod n).val = y₁ := ZMod.val_natCast_of_lt (by omega)
      have hx2v : (x₂ : ZMod n).val = x₂ := ZMod.val_natCast_of_lt (by omega)
      have hy2v : (y₂ : ZMod n).val = y₂ := ZMod.val_natCast_of_lt (by omega)
      rw [← hx1v, ← hy1v, ← hx2v, ← hy2v, hc_eq (x₁ : ZMod n), hc_eq (y₁ : ZMod n),
        hc_eq (x₂ : ZMod n), hc_eq (y₂ : ZMod n), ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiC : ((δ₁ i : ℚ) : ℂ) = (q : ℂ) * ((δ₂ i : ℚ) : ℂ) := by exact_mod_cast hrel_c i
      dsimp only [δ₁, δ₂] at hiC
      push_cast at hiC
      linear_combination hiC * ((cycleEig n 1 : ℂ) ^ i.val)
    exact no_parallel_cosine_diff_odd hn hodd h1 hy1 h2 hy2 hq_ne hrel_eig
  -- Step 5: Unique difference lemma yields s ≠ 0 and unique minimizer k₀!
  obtain ⟨s, hs_ne, k₀, hk₀_uniq⟩ := unique_difference_odd hn hodd a ha_sym ha_uniq_tie
  -- Step 6: Yet Q ∣ G s implies G s has ≥ 2 distinct minimizers of dotFinsupp w, contradiction!
  obtain ⟨R, hGR⟩ := hQ_dvd (G s) (hG_zero s hs_ne)
  have hR_ne : R ≠ 0 := by
    intro h0; apply hG_ne s; rw [hGR, h0, mul_zero]
  obtain ⟨e₁, he₁, e₂, he₂, he_ne, he₁_min, he₂_eq⟩ :=
    mul_support_two_minimizers hR_ne w hu₁Q hu₂Q hu_ne hu₁_min hu₂_eq
  rw [← hGR] at he₁ he₂ he₁_min
  obtain ⟨k₁, hk₁⟩ := (hG_supp s e₁).mp he₁
  obtain ⟨k₂, hk₂⟩ := (hG_supp s e₂).mp he₂
  have hk_ne : k₁ ≠ k₂ := fun h => he_ne (by rw [← hk₁, ← hk₂, h])
  have hdot_exp : ∀ k : ZMod n,
      dotFinsupp w (expOf k s) = a k - a (k + s) + ∑ i : Fin r, w i * (D i : ℚ) := by
    intro k
    dsimp only [dotFinsupp, a, dotZ]
    have hterm : ∀ i : Fin r,
        w i * ((expOf k s i : ℕ) : ℚ) =
          w i * (c k i : ℚ) - w i * (c (k + s) i : ℚ) + w i * (D i : ℚ) := by
      intro i
      have h1 : ((expOf k s i : ℕ) : ℚ) = (c k i : ℚ) - (c (k + s) i : ℚ) + (D i : ℚ) := by
        exact_mod_cast hexpOf_apply k s i
      rw [h1]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hk₀_mem : expOf k₀ s ∈ (G s).support := (hG_supp s (expOf k₀ s)).mpr ⟨k₀, rfl⟩
  have hle1 : dotFinsupp w (expOf k₁ s) ≤ dotFinsupp w (expOf k₀ s) := hk₁.symm ▸ he₁_min _ hk₀_mem
  have hle2 : dotFinsupp w (expOf k₂ s) ≤ dotFinsupp w (expOf k₀ s) := by
    rw [hk₂, he₂_eq]; exact he₁_min _ hk₀_mem
  rw [hdot_exp k₁, hdot_exp k₀] at hle1
  rw [hdot_exp k₂, hdot_exp k₀] at hle2
  have hk₁_eq : k₁ = k₀ := by
    by_contra hne
    linarith [hk₀_uniq k₁ hne]
  have hk₂_eq : k₂ = k₀ := by
    by_contra hne
    linarith [hk₀_uniq k₂ hne]
  exact hk_ne (hk₁_eq.trans hk₂_eq.symm)

end CycleUniformMixing
