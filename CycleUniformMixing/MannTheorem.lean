module

public import CycleUniformMixing.Basic

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic

/-!
# Mann's (1965) Theorem on Minimal Vanishing Sums of Roots of Unity

Self-contained Lean 4.36 `module` formalizing Theorem 1 of H. B. Mann,
*On linear relations between roots of unity*, Mathematika 12 (1965), 107–117:

If $S \subset \mathbb{C}$ is a finite set of roots of unity with $1 \in S$,
$c : \mathbb{C} \to \mathbb{Q}$ is nonzero on $S$, and $\sum_{\omega \in S} c(\omega) \omega = 0$
has no nonempty proper vanishing subsum, then the minimal positive integer $M$ with
$\forall \omega \in S, \omega^M = 1$ is squarefree and every prime factor $p \mid M$ satisfies
$p \le |S|$.

We also prove the immediate odd-order corollaries used for parallel cosine differences:
* If $|S| \le 8$ and all roots in $S$ have odd order, then every ratio $\omega / \omega'$
  satisfies $(\omega / \omega')^{105} = 1$.
* If $|S| \le 4$ and all roots in $S$ have odd order, then every ratio $\omega / \omega'$
  satisfies $(\omega / \omega')^{3} = 1$.
-/

@[expose] public section

namespace CycleUniformMixing

open Complex Polynomial IntermediateField BigOperators

private lemma minpoly_cycleZeta {M : ℕ} (hM : 0 < M) :
    minpoly ℚ (cycleZeta M) = Polynomial.cyclotomic M ℚ := by
  have hprim : IsPrimitiveRoot (cycleZeta M) M := cycleZeta_isPrimitiveRoot (Nat.ne_of_gt hM)
  have hroot : Polynomial.aeval (cycleZeta M) (Polynomial.cyclotomic M ℚ) = 0 := by
    have h1 := hprim.isRoot_cyclotomic hM
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact h1
  exact (minpoly.eq_of_irreducible_of_monic
    (Polynomial.cyclotomic.irreducible_rat hM) hroot (Polynomial.cyclotomic.monic M ℚ)).symm

private lemma isIntegral_cycleZeta {M : ℕ} (hM : 0 < M) :
    IsIntegral ℚ (cycleZeta M) := by
  refine ⟨Polynomial.X ^ M - 1, Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hM), ?_⟩
  simp [(cycleZeta_isPrimitiveRoot (Nat.ne_of_gt hM)).pow_eq_one]

private lemma finrank_adjoin_cycleZeta {M : ℕ} (hM : 0 < M) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({cycleZeta M} : Set ℂ)) = Nat.totient M := by
  rw [IntermediateField.adjoin.finrank (isIntegral_cycleZeta hM), minpoly_cycleZeta hM,
    Polynomial.natDegree_cyclotomic]

private lemma cycleZeta_mul_pow {p M' : ℕ} (hp : 0 < p) (hM' : 0 < M') :
    cycleZeta (p * M') ^ p = cycleZeta M' := by
  rw [cycleZeta_pow_nat, cycleZeta]
  congr 1
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hM'C : (M' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM')
  push_cast
  field_simp [hpC, hM'C]

private lemma cycleZeta_mul_pow_right {p M' : ℕ} (hp : 0 < p) (hM' : 0 < M') :
    cycleZeta (p * M') ^ M' = cycleZeta p := by
  rw [cycleZeta_pow_nat, cycleZeta]
  congr 1
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hM'C : (M' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM')
  push_cast
  field_simp [hpC, hM'C]

private lemma exists_pow_eq_of_pow_eq_one {M : ℕ} (hM : 0 < M) {ω : ℂ} (hω : ω ^ M = 1) :
    ∃ a : ℕ, a < M ∧ ω = cycleZeta M ^ a := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  have hprim : IsPrimitiveRoot (cycleZeta M) M := cycleZeta_isPrimitiveRoot (Nat.ne_of_gt hM)
  obtain ⟨k, hklt, hkeq⟩ := hprim.eq_pow_of_pow_eq_one hω
  exact ⟨k, hklt, hkeq.symm⟩

private lemma finrank_adjoin_over_sub {α β : ℂ}
    (hmem : β ∈ IntermediateField.adjoin ℚ ({α} : Set ℂ))
    (htop : α ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ ({β} : Set ℂ)) ({α} : Set ℂ)) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set ℂ)) *
      Module.finrank (IntermediateField.adjoin ℚ ({β} : Set ℂ))
        (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({β} : Set ℂ)) ({α} : Set ℂ)) =
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) := by
  let K := IntermediateField.adjoin ℚ ({β} : Set ℂ)
  let L := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  have hKL : K ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hmem
  let E := IntermediateField.adjoin K ({α} : Set ℂ)
  have hEL : E.restrictScalars ℚ = L := by
    apply le_antisymm
    · intro x hx
      have hsub : E ≤ IntermediateField.extendScalars hKL := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact IntermediateField.subset_adjoin ℚ ({α} : Set ℂ) (Set.mem_singleton α)
      exact hsub hx
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact htop
  have hmul := Module.finrank_mul_finrank ℚ K E
  have hfin : Module.finrank ℚ E = Module.finrank ℚ L := by
    have heq : (E.restrictScalars ℚ) = L := hEL
    rw [← heq]
    rfl
  rw [hfin] at hmul
  exact hmul

/-- **Mann (1965), Theorem 1**: For any minimal vanishing $\mathbb{Q}$-linear combination of roots
of unity containing $1$, the minimal common order $M$ is squarefree and every prime factor $p \mid M$
satisfies $p \le |S|$. -/
theorem mann_theorem {N : ℕ} (hN : 0 < N) {S : Finset ℂ} {c : ℂ → ℚ}
    (h1 : (1 : ℂ) ∈ S)
    (hroots : ∀ ω ∈ S, ω ^ N = 1)
    (_hcnz : ∀ ω ∈ S, c ω ≠ 0)
    (hsum : ∑ ω ∈ S, (c ω : ℂ) * ω = 0)
    (hmin : ∀ T : Finset ℂ, T ⊂ S → T.Nonempty → ∑ ω ∈ T, (c ω : ℂ) * ω ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ M ∣ N ∧ (∀ ω ∈ S, ω ^ M = 1) ∧ Squarefree M ∧
      ∀ p : ℕ, p.Prime → p ∣ M → p ≤ S.card := by
  -- Choose minimal positive M such that ∀ ω ∈ S, ω ^ M = 1
  have hex : ∃ M : ℕ, 0 < M ∧ ∀ ω ∈ S, ω ^ M = 1 := ⟨N, hN, hroots⟩
  classical
  let M : ℕ := Nat.find hex
  have hM_spec : 0 < M ∧ ∀ ω ∈ S, ω ^ M = 1 := Nat.find_spec hex
  have hM_pos : 0 < M := hM_spec.1
  have hM_roots : ∀ ω ∈ S, ω ^ M = 1 := hM_spec.2
  have hM_min : ∀ m : ℕ, 0 < m → (∀ ω ∈ S, ω ^ m = 1) → M ≤ m := by
    intro m hm hmr
    exact Nat.find_min' hex ⟨hm, hmr⟩
  -- M divides N (via gcd(M, N))
  have hM_dvd_N : M ∣ N := by
    have hgcd_pos : 0 < Nat.gcd M N := Nat.gcd_pos_of_pos_left N hM_pos
    have hgcd_roots : ∀ ω ∈ S, ω ^ Nat.gcd M N = 1 := by
      intro ω hω
      have hωne : ω ≠ 0 := by
        intro h0
        have := hM_roots ω hω
        rw [h0, zero_pow (Nat.ne_of_gt hM_pos)] at this
        exact zero_ne_one this
      have h1' : (ω : ℂ) ^ (M : ℤ) = 1 := by simpa using hM_roots ω hω
      have h2' : (ω : ℂ) ^ (N : ℤ) = 1 := by simpa using hroots ω hω
      have hbez : (Nat.gcd M N : ℤ) = (M : ℤ) * Nat.gcdA M N + (N : ℤ) * Nat.gcdB M N :=
        Nat.gcd_eq_gcd_ab M N
      have hz : ω ^ (Nat.gcd M N : ℤ) = 1 := by
        rw [hbez, zpow_add₀ hωne, zpow_mul, zpow_mul, h1', h2', one_zpow, one_zpow, mul_one]
      simpa using hz
    have hle : M ≤ Nat.gcd M N := hM_min (Nat.gcd M N) hgcd_pos hgcd_roots
    have hge : Nat.gcd M N ≤ M := Nat.gcd_le_left N hM_pos
    have heq : Nat.gcd M N = M := le_antisymm hge hle
    exact heq ▸ Nat.gcd_dvd_right M N
  -- Key property of any prime p ∣ M:
  have hprime_prop : ∀ p : ℕ, p.Prime → p ∣ M → ¬ (p * p ∣ M) ∧ p ≤ S.card := by
    intro p hp hdvd
    rcases hdvd with ⟨M', hMM'⟩
    have hM'_pos : 0 < M' := by
      rcases Nat.eq_zero_or_pos M' with rfl | hpos
      · simp at hMM'; omega
      · exact hpos
    have hp_pos : 0 < p := hp.pos
    -- Minimal order implies some ω ∈ S has ω ^ M' ≠ 1
    have hex_nontriv : ∃ ω ∈ S, ω ^ M' ≠ 1 := by
      by_contra hall
      push Not at hall
      have hle : M ≤ M' := hM_min M' hM'_pos hall
      have hlt : M' < p * M' := lt_mul_of_one_lt_left hM'_pos hp.one_lt
      omega
    let ζ : ℂ := cycleZeta M
    let ζ' : ℂ := cycleZeta M'
    have hζ_pow_p : ζ ^ p = ζ' := by
      dsimp only [ζ, ζ']
      rw [hMM']
      exact cycleZeta_mul_pow hp_pos hM'_pos
    let K := IntermediateField.adjoin ℚ ({ζ'} : Set ℂ)
    have hζ'_mem : ζ' ∈ IntermediateField.adjoin ℚ ({ζ} : Set ℂ) := by
      rw [← hζ_pow_p]
      exact pow_mem (IntermediateField.subset_adjoin ℚ ({ζ} : Set ℂ) (Set.mem_singleton ζ)) p
    have hζ_int_K : IsIntegral K ζ := (isIntegral_cycleZeta hM_pos).tower_top
    have htower := finrank_adjoin_over_sub hζ'_mem
      (IntermediateField.subset_adjoin K ({ζ} : Set ℂ) (Set.mem_singleton ζ))
    rw [finrank_adjoin_cycleZeta hM'_pos, finrank_adjoin_cycleZeta hM_pos] at htower
    have htot_pos : 0 < Nat.totient M' := Nat.totient_pos.mpr hM'_pos
    -- Case 1: p ∣ M' leads to contradiction
    have hnot_sq : ¬ (p * p ∣ M) := by
      intro hsq
      have hp_dvd_M' : p ∣ M' := by
        rw [hMM'] at hsq
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hsq
      have htot_eq : Nat.totient M = p * Nat.totient M' := by
        rw [hMM']
        exact Nat.totient_mul_of_dvd hp_dvd_M'
      rw [htot_eq] at htower
      have hfin_p : Module.finrank K (IntermediateField.adjoin K ({ζ} : Set ℂ)) = p := by
        nlinarith
      have hdeg_p : (minpoly K ζ).natDegree = p := by
        rwa [IntermediateField.adjoin.finrank hζ_int_K] at hfin_p
      -- {1, ζ, ..., ζ^{p-1}} is K-linearly independent
      let hpb := IntermediateField.adjoin.powerBasis hζ_int_K
      have hli : LinearIndependent K (fun r : Fin p => ζ ^ r.val) := by
        have hli0 := hpb.basis.linearIndependent
        have hdim : hpb.dim = p := by
          dsimp only [hpb]
          rw [IntermediateField.adjoin.powerBasis_dim hζ_int_K, hdeg_p]
        have hcomp : LinearIndependent K (fun r : Fin p => (hpb.gen : ℂ) ^ r.val) := by
          have heq : (fun r : Fin p => (hpb.gen : ℂ) ^ r.val) =
              (IntermediateField.val _) ∘ (fun r : Fin p => hpb.basis (Fin.cast hdim.symm r)) := by
            funext r
            simp [PowerBasis.basis_eq_pow]
          rw [heq]
          exact LinearIndependent.map'
            (hli0.comp (Fin.cast hdim.symm) (Fin.cast_injective _))
            (IntermediateField.val _).toLinearMap
            (LinearMap.ker_eq_bot.mpr (IntermediateField.val _).injective)
        have hgen : (hpb.gen : ℂ) = ζ := by
          dsimp only [hpb]
          simp
        simpa [hgen] using hcomp
      -- Express each ω ∈ S as ζ ^ a(ω) with a(ω) < M
      choose a ha_lt ha_eq using fun (ω : ℂ) (hω : ω ∈ S) =>
        exists_pow_eq_of_pow_eq_one hM_pos (hM_roots ω hω)
      let rem : ℂ → Fin p := fun ω =>
        if hω : ω ∈ S then ⟨a ω hω % p, Nat.mod_lt _ hp_pos⟩ else ⟨0, hp_pos⟩
      let T : Fin p → Finset ℂ := fun r => S.filter (fun ω => rem ω = r)
      let b : Fin p → K := fun r =>
        ∑ ω ∈ T r,
          (⟨(c ω : ℂ), (algebraMap ℚ K (c ω)).2⟩ : K) *
            (⟨ζ', IntermediateField.subset_adjoin ℚ ({ζ'} : Set ℂ) (Set.mem_singleton ζ')⟩ : K) ^
              (if hω : ω ∈ S then a ω hω / p else 0)
      have hlin0 : ∑ r : Fin p, (b r : ℂ) * ζ ^ r.val = 0 := by
        have hpart :
            ∑ r : Fin p, (b r : ℂ) * ζ ^ r.val = ∑ ω ∈ S, (c ω : ℂ) * ω := by
          have hfiber := (Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ)
            (g := rem) (f := fun ω => (c ω : ℂ) * ω) (fun _ _ => Finset.mem_univ _)).symm
          rw [hfiber]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [b, T]
          have hval_sum :
              ((∑ ω ∈ S with rem ω = r,
                (⟨(c ω : ℂ), (algebraMap ℚ K (c ω)).2⟩ : K) *
                  (⟨ζ', IntermediateField.subset_adjoin ℚ ({ζ'} : Set ℂ) (Set.mem_singleton ζ')⟩ : K) ^
                    (if hω : ω ∈ S then a ω hω / p else 0) : K) : ℂ) =
              ∑ ω ∈ S with rem ω = r,
                (c ω : ℂ) * ζ' ^ (if hω : ω ∈ S then a ω hω / p else 0) := by
            change K.val (∑ ω ∈ S with rem ω = r, _) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs <;> simp
          rw [hval_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω hω => ?_
          have hωS : ω ∈ S := (Finset.mem_filter.mp hω).1
          have hrem : rem ω = r := (Finset.mem_filter.mp hω).2
          have hmod : a ω hωS % p = r.val := by
            have := congrArg Fin.val hrem
            simpa [rem, hωS] using this
          simp only [hωS, ↓reduceDIte]
          rw [mul_assoc, ← hζ_pow_p, ← pow_mul, ← pow_add, ← hmod, Nat.div_add_mod, ← ha_eq ω hωS]
        rw [hpart, hsum]
      have hlin0' : ∑ r : Fin p, b r • (ζ ^ r.val) = 0 := by
        simpa [Algebra.smul_def] using hlin0
      have hb0 : b ⟨0, hp_pos⟩ = 0 := Fintype.linearIndependent_iff.mp hli b hlin0' ⟨0, hp_pos⟩
      -- T 0 has vanishing sum
      have hT0_sum : ∑ ω ∈ T ⟨0, hp_pos⟩, (c ω : ℂ) * ω = 0 := by
        have hb0C : (b ⟨0, hp_pos⟩ : ℂ) = 0 := congrArg Subtype.val hb0
        rw [← hb0C]
        dsimp only [b]
        change _ = K.val (∑ ω ∈ T ⟨0, hp_pos⟩, _)
        rw [map_sum]
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hωS : ω ∈ S := (Finset.mem_filter.mp hω).1
        have hrem : rem ω = ⟨0, hp_pos⟩ := (Finset.mem_filter.mp hω).2
        have hmod : a ω hωS % p = 0 := by
          have := congrArg Fin.val hrem
          simpa [rem, hωS] using this
        simp only [map_mul, map_pow, IntermediateField.coe_val, hωS, ↓reduceDIte]
        rw [← hζ_pow_p, ← pow_mul]
        have hdiv : p * (a ω hωS / p) = a ω hωS := by
          have := Nat.div_add_mod (a ω hωS) p
          omega
        rw [hdiv, ← ha_eq ω hωS]
      -- 1 ∈ T 0 so T 0 is nonempty
      have h1_in_T0 : (1 : ℂ) ∈ T ⟨0, hp_pos⟩ := by
        rw [Finset.mem_filter]
        refine ⟨h1, ?_⟩
        apply Fin.ext
        simp only [rem, h1, ↓reduceDIte]
        have ha0 : a 1 h1 = 0 := by
          have h1eq := ha_eq 1 h1
          have hprim := cycleZeta_isPrimitiveRoot (Nat.ne_of_gt hM_pos)
          have hdvd0 : M ∣ a 1 h1 := hprim.dvd_of_pow_eq_one (a 1 h1) h1eq.symm
          exact Nat.eq_zero_of_dvd_of_lt hdvd0 (ha_lt 1 h1)
        simp [ha0]
      -- Some ω ∈ S has ω ∉ T 0 (from hex_nontriv)
      have hT0_ssub : T ⟨0, hp_pos⟩ ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, ?_⟩
        intro heq
        rcases hex_nontriv with ⟨ω, hωS, hωne⟩
        have hωT : ω ∈ T ⟨0, hp_pos⟩ := heq ▸ hωS
        have hrem : rem ω = ⟨0, hp_pos⟩ := (Finset.mem_filter.mp hωT).2
        have hmod : a ω hωS % p = 0 := by
          have := congrArg Fin.val hrem
          simpa [rem, hωS] using this
        have hdiv : p * (a ω hωS / p) = a ω hωS := by
          have := Nat.div_add_mod (a ω hωS) p
          omega
        apply hωne
        rw [ha_eq ω hωS, ← pow_mul]
        have heq_exp : a ω hωS * M' = M * (a ω hωS / p) := by
          rw [hMM']; nlinarith
        rw [heq_exp, pow_mul, (cycleZeta_isPrimitiveRoot (Nat.ne_of_gt hM_pos)).pow_eq_one, one_pow]
      exact hmin (T ⟨0, hp_pos⟩) hT0_ssub ⟨1, h1_in_T0⟩ hT0_sum
    -- Case 2: p ∤ M', prove p ≤ S.card
    have hcop : Nat.Coprime p M' := by
      refine hp.coprime_iff_not_dvd.mpr ?_
      intro hp_dvd
      apply hnot_sq
      rw [hMM']
      exact mul_dvd_mul_left p hp_dvd
    have htot_eq : Nat.totient M = (p - 1) * Nat.totient M' := by
      rw [hMM', Nat.totient_mul hcop, Nat.totient_prime hp]
    rw [htot_eq] at htower
    have hfin_pm1 : Module.finrank K (IntermediateField.adjoin K ({ζ} : Set ℂ)) = p - 1 := by
      nlinarith
    -- Let η = ζ ^ M' = cycleZeta p
    let η : ℂ := cycleZeta p
    have hη_eq : ζ ^ M' = η := by
      dsimp only [ζ, η]
      rw [hMM']
      exact cycleZeta_mul_pow_right hp_pos hM'_pos
    have hη_prim : IsPrimitiveRoot η p := cycleZeta_isPrimitiveRoot hp.ne_zero
    -- K(η) = K(ζ) since gcd(p, M') = 1
    have hKη_eq : IntermediateField.adjoin K ({η} : Set ℂ) =
        IntermediateField.adjoin K ({ζ} : Set ℂ) := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [← hη_eq]
        exact pow_mem (IntermediateField.subset_adjoin K ({ζ} : Set ℂ) (Set.mem_singleton ζ)) M'
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p M' + (M' : ℤ) * Nat.gcdB p M' := by
          have := Nat.gcd_eq_gcd_ab p M'
          rw [hcop.gcd_eq_one] at this
          simpa using this
        have hζne : ζ ≠ 0 := Complex.exp_ne_zero _
        have hζ_decomp : ζ = ζ' ^ (Nat.gcdA p M') * η ^ (Nat.gcdB p M') := by
          calc
            ζ = ζ ^ (1 : ℤ) := (zpow_one ζ).symm
            _ = ζ ^ ((p : ℤ) * Nat.gcdA p M' + (M' : ℤ) * Nat.gcdB p M') := by rw [hbez]
            _ = (ζ ^ (p : ℤ)) ^ (Nat.gcdA p M') * (ζ ^ (M' : ℤ)) ^ (Nat.gcdB p M') := by
                rw [zpow_add₀ hζne, zpow_mul, zpow_mul]
            _ = ζ' ^ (Nat.gcdA p M') * η ^ (Nat.gcdB p M') := by
                rw [zpow_natCast, zpow_natCast, hζ_pow_p, hη_eq]
        rw [hζ_decomp]
        have h1K : ζ' ^ (Nat.gcdA p M') ∈ IntermediateField.adjoin K ({η} : Set ℂ) := by
          refine zpow_mem ?_ _
          exact IntermediateField.algebraMap_mem _
            (⟨ζ', IntermediateField.subset_adjoin ℚ ({ζ'} : Set ℂ) (Set.mem_singleton ζ')⟩ : K)
        have h2K : η ^ (Nat.gcdB p M') ∈ IntermediateField.adjoin K ({η} : Set ℂ) :=
          zpow_mem (IntermediateField.subset_adjoin K ({η} : Set ℂ) (Set.mem_singleton η)) _
        exact mul_mem h1K h2K
    have hη_int_K : IsIntegral K η := (isIntegral_cycleZeta hp_pos).tower_top
    have hdeg_η : (minpoly K η).natDegree = p - 1 := by
      rw [← IntermediateField.adjoin.finrank hη_int_K, hKη_eq, hfin_pm1]
    let hpbη := IntermediateField.adjoin.powerBasis hη_int_K
    have hliη : LinearIndependent K (fun r : Fin (p - 1) => η ^ r.val) := by
      have hli0 := hpbη.basis.linearIndependent
      have hdim : hpbη.dim = p - 1 := by
        dsimp only [hpbη]
        rw [IntermediateField.adjoin.powerBasis_dim hη_int_K, hdeg_η]
      have hcomp : LinearIndependent K (fun r : Fin (p - 1) => (hpbη.gen : ℂ) ^ r.val) := by
        have heq : (fun r : Fin (p - 1) => (hpbη.gen : ℂ) ^ r.val) =
            (IntermediateField.val _) ∘ (fun r : Fin (p - 1) => hpbη.basis (Fin.cast hdim.symm r)) := by
          funext r
          simp [PowerBasis.basis_eq_pow]
        rw [heq]
        exact LinearIndependent.map'
          (hli0.comp (Fin.cast hdim.symm) (Fin.cast_injective _))
          (IntermediateField.val _).toLinearMap
          (LinearMap.ker_eq_bot.mpr (IntermediateField.val _).injective)
      have hgen : (hpbη.gen : ℂ) = η := by
        dsimp only [hpbη]
        simp
      simpa [hgen] using hcomp
    -- Any K-linear relation ∑_{r < p} b_r η^r = 0 forces all b_r equal
    have hη_sum_zero : ∑ r ∈ Finset.range p, η ^ r = 0 :=
      hη_prim.geom_sum_eq_zero hp.one_lt
    have hη_last : η ^ (p - 1) = - ∑ r : Fin (p - 1), η ^ r.val := by
      have hsplit : ∑ r ∈ Finset.range p, η ^ r =
          (∑ r ∈ Finset.range (p - 1), η ^ r) + η ^ (p - 1) := by
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
        conv_lhs => rw [hp1]
        rw [Finset.sum_range_succ]
      rw [hsplit] at hη_sum_zero
      rw [← Fin.sum_univ_eq_sum_range (fun r => η ^ r) (p - 1)] at hη_sum_zero
      exact eq_neg_of_add_eq_zero_right hη_sum_zero
    have hall_eq_of_sum_zero : ∀ b : Fin p → K,
        (∑ r : Fin p, (b r : ℂ) * η ^ r.val) = 0 → ∀ r : Fin p, b r = b ⟨p - 1, Nat.sub_lt hp_pos zero_lt_one⟩ := by
      intro b hb
      let last : Fin p := ⟨p - 1, Nat.sub_lt hp_pos zero_lt_one⟩
      have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp_pos
      have hsplit :
          ∑ r : Fin p, (b r : ℂ) * η ^ r.val =
            (∑ r : Fin (p - 1), (b ⟨r.val, lt_trans r.isLt (Nat.sub_lt hp_pos zero_lt_one)⟩ : ℂ) * η ^ r.val) +
            (b last : ℂ) * η ^ (p - 1) := by
        rw [← Equiv.sum_comp (finCongr hp1)]
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hsplit, hη_last, mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib] at hb
      have hcomb :
          ∑ r : Fin (p - 1),
            (b ⟨r.val, lt_trans r.isLt (Nat.sub_lt hp_pos zero_lt_one)⟩ - b last) • (η ^ r.val) = 0 := by
        simpa [Algebra.smul_def, sub_mul] using hb
      have hcoef := Fintype.linearIndependent_iff.mp hliη _ hcomb
      intro r
      by_cases hr : r.val < p - 1
      · have := hcoef ⟨r.val, hr⟩
        exact sub_eq_zero.mp this
      · have heq : r = last := by
          apply Fin.ext
          dsimp only [last]
          have := r.isLt
          omega
        rw [heq]
    -- Factor each ω ∈ S into α_ω ∈ μ_{M'} ⊂ K and η^{r_ω} ∈ μ_p
    have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p M' + (M' : ℤ) * Nat.gcdB p M' := by
      have := Nat.gcd_eq_gcd_ab p M'
      rw [hcop.gcd_eq_one] at this
      simpa using this
    have hω_factor : ∀ ω ∈ S,
        ∃ (α : K) (r : Fin p), ω = (α : ℂ) * η ^ r.val ∧ (r.val = 0 ↔ ω ^ M' = 1) := by
      intro ω hω
      have hωM : ω ^ M = 1 := hM_roots ω hω
      have hωne : ω ≠ 0 := by
        intro h0
        rw [h0, zero_pow (Nat.ne_of_gt hM_pos)] at hωM
        exact zero_ne_one hωM
      -- α_C = (ω ^ p) ^ gcdA satisfies α_C ^ M' = 1
      let αC : ℂ := (ω ^ p) ^ (Nat.gcdA p M')
      have hα_pow : αC ^ M' = 1 := by
        dsimp only [αC]
        rw [← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdA p M'), zpow_mul, zpow_natCast,
          ← pow_mul, ← hMM', hωM, one_zpow]
      obtain ⟨kα, _, hkα⟩ := exists_pow_eq_of_pow_eq_one hM'_pos hα_pow
      have hαK : αC ∈ K := by
        rw [hkα]
        exact pow_mem (IntermediateField.subset_adjoin ℚ ({ζ'} : Set ℂ) (Set.mem_singleton ζ')) kα
      -- β_C = (ω ^ M') ^ gcdB satisfies β_C ^ p = 1
      let βC : ℂ := (ω ^ M') ^ (Nat.gcdB p M')
      have hβ_pow : βC ^ p = 1 := by
        dsimp only [βC]
        rw [← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdB p M'), zpow_mul, zpow_natCast,
          ← pow_mul, mul_comm M' p, ← hMM', hωM, one_zpow]
      obtain ⟨r, hr_lt, hr_eq⟩ := exists_pow_eq_of_pow_eq_one hp_pos hβ_pow
      have hdecomp : ω = αC * η ^ r := by
        rw [← hr_eq]
        dsimp only [αC, βC]
        calc
          ω = ω ^ (1 : ℤ) := (zpow_one ω).symm
          _ = ω ^ ((p : ℤ) * Nat.gcdA p M' + (M' : ℤ) * Nat.gcdB p M') := by rw [hbez]
          _ = (ω ^ (p : ℤ)) ^ (Nat.gcdA p M') * (ω ^ (M' : ℤ)) ^ (Nat.gcdB p M') := by
              rw [zpow_add₀ hωne, zpow_mul, zpow_mul]
          _ = (ω ^ p) ^ (Nat.gcdA p M') * (ω ^ M') ^ (Nat.gcdB p M') := by
              rw [zpow_natCast, zpow_natCast]
      refine ⟨⟨αC, hαK⟩, ⟨r, hr_lt⟩, hdecomp, ?_⟩
      constructor
      · intro hr0
        change r = 0 at hr0
        rw [hdecomp, hr0, pow_zero, mul_one, hα_pow]
      · intro hM'1
        have hβ1 : βC = 1 := by simp [βC, hM'1]
        rw [hβ1] at hr_eq
        have hdvd_r : p ∣ r := hη_prim.dvd_of_pow_eq_one r hr_eq.symm
        exact Nat.eq_zero_of_dvd_of_lt hdvd_r hr_lt
    choose αF rF hfact hiff0 using hω_factor
    let rMap : ℂ → Fin p := fun ω => if hω : ω ∈ S then rF ω hω else ⟨0, hp_pos⟩
    let T : Fin p → Finset ℂ := fun r => S.filter (fun ω => rMap ω = r)
    let b : Fin p → K := fun r =>
      ∑ ω ∈ T r,
        (⟨(c ω : ℂ), (algebraMap ℚ K (c ω)).2⟩ : K) *
          (if hω : ω ∈ S then αF ω hω else 1)
    have hsum_b : ∑ r : Fin p, (b r : ℂ) * η ^ r.val = 0 := by
      have hpart : ∑ r : Fin p, (b r : ℂ) * η ^ r.val = ∑ ω ∈ S, (c ω : ℂ) * ω := by
        have hfiber := (Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ)
          (g := rMap) (f := fun ω => (c ω : ℂ) * ω) (fun _ _ => Finset.mem_univ _)).symm
        rw [hfiber]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [b, T]
        change K.val (∑ ω ∈ S with rMap ω = r, _) * η ^ r.val = _
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hωS : ω ∈ S := (Finset.mem_filter.mp hω).1
        have hrem : rMap ω = r := (Finset.mem_filter.mp hω).2
        have hreq : (rF ω hωS).val = r.val := by
          have := congrArg Fin.val hrem
          simpa [rMap, hωS] using this
        simp only [map_mul, IntermediateField.coe_val, hωS, ↓reduceDIte]
        rw [mul_assoc, ← hreq, ← hfact ω hωS]
      rw [hpart, hsum]
    have hball_eq := hall_eq_of_sum_zero b hsum_b
    -- b 0 ≠ 0 by minimality of S
    have hb0_ne : b ⟨0, hp_pos⟩ ≠ 0 := by
      intro hb0
      have hT0_sum : ∑ ω ∈ T ⟨0, hp_pos⟩, (c ω : ℂ) * ω = 0 := by
        have hb0C : (b ⟨0, hp_pos⟩ : ℂ) = 0 := congrArg Subtype.val hb0
        rw [← hb0C]
        dsimp only [b]
        change _ = K.val (∑ ω ∈ T ⟨0, hp_pos⟩, _)
        rw [map_sum]
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hωS : ω ∈ S := (Finset.mem_filter.mp hω).1
        have hrem : rMap ω = ⟨0, hp_pos⟩ := (Finset.mem_filter.mp hω).2
        have hr0 : (rF ω hωS).val = 0 := by
          have := congrArg Fin.val hrem
          simpa [rMap, hωS] using this
        simp only [map_mul, IntermediateField.coe_val, hωS, ↓reduceDIte]
        have hω_eq := hfact ω hωS
        rw [hr0, pow_zero, mul_one] at hω_eq
        rw [← hω_eq]
      have h1_in_T0 : (1 : ℂ) ∈ T ⟨0, hp_pos⟩ := by
        rw [Finset.mem_filter]
        refine ⟨h1, ?_⟩
        apply Fin.ext
        simp only [rMap, h1, ↓reduceDIte]
        exact (hiff0 1 h1).mpr (one_pow M')
      have hT0_ssub : T ⟨0, hp_pos⟩ ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, ?_⟩
        intro heq
        rcases hex_nontriv with ⟨ω, hωS, hωne⟩
        have hωT : ω ∈ T ⟨0, hp_pos⟩ := heq ▸ hωS
        have hrem : rMap ω = ⟨0, hp_pos⟩ := (Finset.mem_filter.mp hωT).2
        have hr0 : (rF ω hωS).val = 0 := by
          have := congrArg Fin.val hrem
          simpa [rMap, hωS] using this
        exact hωne ((hiff0 ω hωS).mp hr0)
      exact hmin (T ⟨0, hp_pos⟩) hT0_ssub ⟨1, h1_in_T0⟩ hT0_sum
    -- Every bucket T r is nonempty (since b r = b last = b 0 ≠ 0)
    have hT_nonempty : ∀ r : Fin p, (T r).Nonempty := by
      intro r
      have hbr_ne : b r ≠ 0 := by
        rw [hball_eq r, ← hball_eq ⟨0, hp_pos⟩]
        exact hb0_ne
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hbr_ne
      simp [b, hempty]
    have hcard_le : p ≤ S.card := by
      have hsum_cards : ∑ r : Fin p, (T r).card = S.card := by
        have := Finset.card_eq_sum_card_fiberwise (f := rMap) (s := S) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
        simpa [T] using this.symm
      calc
        p = ∑ _r : Fin p, 1 := by simp
        _ ≤ ∑ r : Fin p, (T r).card :=
          Finset.sum_le_sum fun r _ => Finset.one_le_card.mpr (hT_nonempty r)
        _ = S.card := hsum_cards
    exact ⟨hnot_sq, hcard_le⟩
  refine ⟨M, hM_pos, hM_dvd_N, hM_roots, ?_, fun p hp hdvd => (hprime_prop p hp hdvd).2⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hdvd : p ∣ M := dvd_trans (dvd_mul_left p p) hsq
  exact (hprime_prop p hp hdvd).1 hsq

/-- Helper: any squarefree odd positive integer whose prime factors are all $\le 8$ divides $105$. -/
lemma dvd_105_of_squarefree_odd_prime_le_eight {M : ℕ} (hM : 0 < M) (hodd : Odd M)
    (hsq : Squarefree M) (hle : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 8) : M ∣ 105 := by
  have h105 : 0 < 105 := by decide
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hM) (Nat.ne_of_gt h105)]
  intro p
  by_cases hp : p.Prime
  · by_cases hdvd : p ∣ M
    · have hle8 : p ≤ 8 := hle p hp hdvd
      have hne2 : p ≠ 2 := by
        rintro rfl
        have h2 : Even M := even_iff_two_dvd.mpr hdvd
        exact (Nat.not_even_iff_odd.mpr hodd) h2
      have hcases : p = 3 ∨ p = 5 ∨ p = 7 := by
        have hp2 := hp.two_le
        interval_cases p
        · exact absurd rfl hne2
        · left; rfl
        · exact absurd hp (by decide)
        · right; left; rfl
        · exact absurd hp (by decide)
        · right; right; rfl
        · exact absurd hp (by decide)
      have hM_fac : M.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hsq_dvd : p * p ∣ M := by
          rw [← sq]
          exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hM)).mpr hgt
        exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) hsq_dvd
      have h105_fac : 1 ≤ (105 : ℕ).factorization p := by
        have hp1 : p ^ 1 ∣ 105 := by
          rw [pow_one]
          rcases hcases with rfl | rfl | rfl <;> decide
        exact (hp.pow_dvd_iff_le_factorization (by decide : (105 : ℕ) ≠ 0)).mp hp1
      exact le_trans hM_fac h105_fac
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime M hp]
    exact Nat.zero_le _

/-- Helper: any squarefree odd positive integer whose prime factors are all $\le 4$ divides $3$. -/
lemma dvd_3_of_squarefree_odd_prime_le_four {M : ℕ} (hM : 0 < M) (hodd : Odd M)
    (hsq : Squarefree M) (hle : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 4) : M ∣ 3 := by
  have h3 : 0 < 3 := by decide
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hM) (Nat.ne_of_gt h3)]
  intro p
  by_cases hp : p.Prime
  · by_cases hdvd : p ∣ M
    · have hle4 : p ≤ 4 := hle p hp hdvd
      have hne2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
      have hp3 : p = 3 := by
        have hp2 := hp.two_le
        interval_cases p
        · exact absurd rfl hne2
        · rfl
        · exact absurd hp (by decide)
      have hM_fac : M.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hsq_dvd : p * p ∣ M := by
          rw [← sq]
          exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hM)).mpr hgt
        exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) hsq_dvd
      have h3_fac : 1 ≤ (3 : ℕ).factorization p := by
        have hp1 : p ^ 1 ∣ 3 := by
          rw [pow_one, hp3]
        exact (hp.pow_dvd_iff_le_factorization (by decide : (3 : ℕ) ≠ 0)).mp hp1
      exact le_trans hM_fac h3_fac
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime M hp]
    exact Nat.zero_le _

/-- Corollary of Mann's Theorem (shift-invariant form): in any minimal vanishing $\mathbb{Q}$-linear
combination of odd-order roots of unity of size $\le 8$, every ratio satisfies $(\omega/\omega')^{105} = 1$. -/
theorem mann_odd_ratio_105 {N : ℕ} (hN : 0 < N) (hodd : Odd N) {S : Finset ℂ} {c : ℂ → ℚ}
    (hcard : S.card ≤ 8)
    (hroots : ∀ ω ∈ S, ω ^ N = 1)
    (hcnz : ∀ ω ∈ S, c ω ≠ 0)
    (hsum : ∑ ω ∈ S, (c ω : ℂ) * ω = 0)
    (hmin : ∀ T : Finset ℂ, T ⊂ S → T.Nonempty → ∑ ω ∈ T, (c ω : ℂ) * ω ≠ 0) :
    ∀ ω₁ ∈ S, ∀ ω₂ ∈ S, (ω₁ * ω₂⁻¹) ^ 105 = 1 := by
  intro ω₁ hω₁ ω₂ hω₂
  have hω₂_ne : ω₂ ≠ 0 := by
    intro h0
    have := hroots ω₂ hω₂
    rw [h0, zero_pow (Nat.ne_of_gt hN)] at this
    exact zero_ne_one this
  classical
  let f : ℂ → ℂ := fun ω => ω * ω₂⁻¹
  have hf_inj : Function.Injective f := fun x y hxy => by
    have := congrArg (· * ω₂) hxy
    simpa [f, mul_assoc, inv_mul_cancel₀ hω₂_ne] using this
  let S' : Finset ℂ := S.image f
  let c' : ℂ → ℚ := fun z => c (z * ω₂)
  have h1' : (1 : ℂ) ∈ S' := by
    refine Finset.mem_image.mpr ⟨ω₂, hω₂, ?_⟩
    simp [f, mul_inv_cancel₀ hω₂_ne]
  have hroots' : ∀ z ∈ S', z ^ N = 1 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨ω, hω, rfl⟩
    simp [f, mul_pow, inv_pow, hroots ω hω, hroots ω₂ hω₂]
  have hcnz' : ∀ z ∈ S', c' z ≠ 0 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨ω, hω, rfl⟩
    have hmul : f ω * ω₂ = ω := by simp [f, mul_assoc, inv_mul_cancel₀ hω₂_ne]
    simpa [c', hmul] using hcnz ω hω
  have hsum' : ∑ z ∈ S', (c' z : ℂ) * z = 0 := by
    rw [Finset.sum_image (fun x _ y _ hxy => hf_inj hxy)]
    have hrew : ∑ ω ∈ S, (c' (f ω) : ℂ) * f ω = (∑ ω ∈ S, (c ω : ℂ) * ω) * ω₂⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hmul : f ω * ω₂ = ω := by simp [f, mul_assoc, inv_mul_cancel₀ hω₂_ne]
      simp only [c', hmul, f]
      ring
    rw [hrew, hsum, zero_mul]
  have hmin' : ∀ T' : Finset ℂ, T' ⊂ S' → T'.Nonempty → ∑ z ∈ T', (c' z : ℂ) * z ≠ 0 := by
    intro T' hT' hne
    let T : Finset ℂ := T'.image (· * ω₂)
    have hT_ssub : T ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp (hT'.1 hz) with ⟨ω, hω, rfl⟩
        simpa [f, mul_assoc, inv_mul_cancel₀ hω₂_ne] using hω
      · intro hTS
        apply hT'.2
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨ω, hω, rfl⟩
        have hωT : ω ∈ T := hTS.symm ▸ hω
        rcases Finset.mem_image.mp hωT with ⟨z', hz', hz'eq⟩
        have hzf : z' = f ω := by
          have := congrArg (· * ω₂⁻¹) hz'eq
          simpa [f, mul_assoc, mul_inv_cancel₀ hω₂_ne] using this
        exact hzf ▸ hz'
    have hT_ne : T.Nonempty := hne.image _
    have hT_sum : ∑ z ∈ T', (c' z : ℂ) * z = (∑ ω ∈ T, (c ω : ℂ) * ω) * ω₂⁻¹ := by
      have hinj2 : Function.Injective (fun z : ℂ => z * ω₂) := fun x y hxy => by
        have := congrArg (· * ω₂⁻¹) hxy
        simpa [mul_assoc, mul_inv_cancel₀ hω₂_ne] using this
      rw [Finset.sum_image (fun x _ y _ hxy => hinj2 hxy), Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [c']
      have : z * ω₂ * ω₂⁻¹ = z := by rw [mul_assoc, mul_inv_cancel₀ hω₂_ne, mul_one]
      calc
        (c (z * ω₂) : ℂ) * z = (c (z * ω₂) : ℂ) * (z * ω₂ * ω₂⁻¹) := by rw [this]
        _ = (c (z * ω₂) : ℂ) * (z * ω₂) * ω₂⁻¹ := by ring
    rw [hT_sum]
    exact mul_ne_zero (hmin T hT_ssub hT_ne) (inv_ne_zero hω₂_ne)
  obtain ⟨M, hM_pos, hMdvd, hMroots, hMsq, hMle⟩ :=
    mann_theorem hN h1' hroots' hcnz' hsum' hmin'
  have hModd : Odd M := hodd.of_dvd_nat hMdvd
  have hScard : S'.card = S.card := Finset.card_image_of_injective S hf_inj
  have hM105 : M ∣ 105 := dvd_105_of_squarefree_odd_prime_le_eight hM_pos hModd hMsq
    (fun p hp hdvd => le_trans (hMle p hp hdvd) (hScard.symm ▸ hcard))
  rcases hM105 with ⟨k, hk⟩
  rw [hk, pow_mul, hMroots (f ω₁) (Finset.mem_image_of_mem f hω₁), one_pow]

/-- Corollary of Mann's Theorem (size $\le 4$, odd order): every ratio satisfies $(\omega/\omega')^3 = 1$. -/
theorem mann_odd_ratio_3 {N : ℕ} (hN : 0 < N) (hodd : Odd N) {S : Finset ℂ} {c : ℂ → ℚ}
    (hcard : S.card ≤ 4)
    (hroots : ∀ ω ∈ S, ω ^ N = 1)
    (hcnz : ∀ ω ∈ S, c ω ≠ 0)
    (hsum : ∑ ω ∈ S, (c ω : ℂ) * ω = 0)
    (hmin : ∀ T : Finset ℂ, T ⊂ S → T.Nonempty → ∑ ω ∈ T, (c ω : ℂ) * ω ≠ 0) :
    ∀ ω₁ ∈ S, ∀ ω₂ ∈ S, (ω₁ * ω₂⁻¹) ^ 3 = 1 := by
  intro ω₁ hω₁ ω₂ hω₂
  have hω₂_ne : ω₂ ≠ 0 := by
    intro h0
    have := hroots ω₂ hω₂
    rw [h0, zero_pow (Nat.ne_of_gt hN)] at this
    exact zero_ne_one this
  classical
  let f : ℂ → ℂ := fun ω => ω * ω₂⁻¹
  have hf_inj : Function.Injective f := fun x y hxy => by
    have := congrArg (· * ω₂) hxy
    simpa [f, mul_assoc, inv_mul_cancel₀ hω₂_ne] using this
  let S' : Finset ℂ := S.image f
  let c' : ℂ → ℚ := fun z => c (z * ω₂)
  have h1' : (1 : ℂ) ∈ S' :=
    Finset.mem_image.mpr ⟨ω₂, hω₂, by simp [f, mul_inv_cancel₀ hω₂_ne]⟩
  have hroots' : ∀ z ∈ S', z ^ N = 1 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨ω, hω, rfl⟩
    simp [f, mul_pow, inv_pow, hroots ω hω, hroots ω₂ hω₂]
  have hcnz' : ∀ z ∈ S', c' z ≠ 0 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨ω, hω, rfl⟩
    have hmul : f ω * ω₂ = ω := by simp [f, mul_assoc, inv_mul_cancel₀ hω₂_ne]
    simpa [c', hmul] using hcnz ω hω
  have hsum' : ∑ z ∈ S', (c' z : ℂ) * z = 0 := by
    rw [Finset.sum_image (fun x _ y _ hxy => hf_inj hxy)]
    have hrew : ∑ ω ∈ S, (c' (f ω) : ℂ) * f ω = (∑ ω ∈ S, (c ω : ℂ) * ω) * ω₂⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hmul : f ω * ω₂ = ω := by simp [f, mul_assoc, inv_mul_cancel₀ hω₂_ne]
      simp only [c', hmul, f]
      ring
    rw [hrew, hsum, zero_mul]
  have hmin' : ∀ T' : Finset ℂ, T' ⊂ S' → T'.Nonempty → ∑ z ∈ T', (c' z : ℂ) * z ≠ 0 := by
    intro T' hT' hne
    let T : Finset ℂ := T'.image (· * ω₂)
    have hT_ssub : T ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp (hT'.1 hz) with ⟨ω, hω, rfl⟩
        simpa [f, mul_assoc, inv_mul_cancel₀ hω₂_ne] using hω
      · intro hTS
        apply hT'.2
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨ω, hω, rfl⟩
        have hωT : ω ∈ T := hTS.symm ▸ hω
        rcases Finset.mem_image.mp hωT with ⟨z', hz', hz'eq⟩
        have hzf : z' = f ω := by
          have := congrArg (· * ω₂⁻¹) hz'eq
          simpa [f, mul_assoc, mul_inv_cancel₀ hω₂_ne] using this
        exact hzf ▸ hz'
    have hT_ne : T.Nonempty := hne.image _
    have hT_sum : ∑ z ∈ T', (c' z : ℂ) * z = (∑ ω ∈ T, (c ω : ℂ) * ω) * ω₂⁻¹ := by
      have hinj2 : Function.Injective (fun z : ℂ => z * ω₂) := fun x y hxy => by
        have := congrArg (· * ω₂⁻¹) hxy
        simpa [mul_assoc, mul_inv_cancel₀ hω₂_ne] using this
      rw [Finset.sum_image (fun x _ y _ hxy => hinj2 hxy), Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [c']
      have : z * ω₂ * ω₂⁻¹ = z := by rw [mul_assoc, mul_inv_cancel₀ hω₂_ne, mul_one]
      calc
        (c (z * ω₂) : ℂ) * z = (c (z * ω₂) : ℂ) * (z * ω₂ * ω₂⁻¹) := by rw [this]
        _ = (c (z * ω₂) : ℂ) * (z * ω₂) * ω₂⁻¹ := by ring
    rw [hT_sum]
    exact mul_ne_zero (hmin T hT_ssub hT_ne) (inv_ne_zero hω₂_ne)
  obtain ⟨M, hM_pos, hMdvd, hMroots, hMsq, hMle⟩ :=
    mann_theorem hN h1' hroots' hcnz' hsum' hmin'
  have hModd : Odd M := hodd.of_dvd_nat hMdvd
  have hScard : S'.card = S.card := Finset.card_image_of_injective S hf_inj
  have hM3 : M ∣ 3 := dvd_3_of_squarefree_odd_prime_le_four hM_pos hModd hMsq
    (fun p hp hdvd => le_trans (hMle p hp hdvd) (hScard.symm ▸ hcard))
  rcases hM3 with ⟨k, hk⟩
  rw [hk, pow_mul, hMroots (f ω₁) (Finset.mem_image_of_mem f hω₁), one_pow]

end CycleUniformMixing
