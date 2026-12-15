module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

import CycleUniformMixing

/-!
# Palomar Solution Module: Cycle Graph Quantum Walk Uniform Mixing (`[A36]`)

Verbatim public interface mirror of `Challenge.lean`, discharging all 9 headline theorems via
private import of `CycleUniformMixing` using only standard Lean axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms).
-/

@[expose] public section

namespace CycleUniformMixing.Challenge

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

/-- Schanuel's Conjecture, definitionally identical to `OAI.NumberTheory.Transcendence.schanuel`. -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Eigenvalue $\theta_k = 2 \cos(2\pi k / n)$ of the cycle graph $C_n$. -/
noncomputable def cycleEig (n : ℕ) (k : ℕ) : ℝ :=
  2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))

theorem hasUniformMixing_three : HasUniformMixing 3 :=
  CycleUniformMixing.hasUniformMixing_three

theorem hasUniformMixing_four : HasUniformMixing 4 :=
  CycleUniformMixing.hasUniformMixing_four

theorem gelfond_schneider {z β : ℂ} (hz : z ≠ 0)
    (hβ_alg : IsAlgebraic ℚ β)
    (hβ_irr : ∀ q : ℚ, (q : ℂ) ≠ β)
    (h1 : IsAlgebraic ℚ (Complex.exp z))
    (h2 : IsAlgebraic ℚ (Complex.exp (β * z))) : False :=
  CycleUniformMixing.gelfond_schneider hz hβ_alg hβ_irr h1 h2

theorem no_uniform_mixing_even_cycle {m : ℕ} (hm : 3 ≤ m) : ¬ HasUniformMixing (2 * m) :=
  CycleUniformMixing.no_uniform_mixing_even_cycle hm

theorem mann_theorem {N : ℕ} (hN : 0 < N) {S : Finset ℂ} {c : ℂ → ℚ}
    (h1 : (1 : ℂ) ∈ S)
    (hroots : ∀ ω ∈ S, ω ^ N = 1)
    (hcnz : ∀ ω ∈ S, c ω ≠ 0)
    (hsum : ∑ ω ∈ S, (c ω : ℂ) * ω = 0)
    (hmin : ∀ T : Finset ℂ, T ⊂ S → T.Nonempty → ∑ ω ∈ T, (c ω : ℂ) * ω ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ M ∣ N ∧ (∀ ω ∈ S, ω ^ M = 1) ∧ Squarefree M ∧
      ∀ p : ℕ, p.Prime → p ∣ M → p ≤ S.card :=
  CycleUniformMixing.mann_theorem hN h1 hroots hcnz hsum hmin

theorem no_parallel_cosine_diff_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n)
    {a b c d : ℕ} (hab : a < b) (hb : 2 * b < n) (hcd : c < d) (hd : 2 * d < n)
    {q : ℚ} (hq : q ≠ 0)
    (hrel : cycleEig n a - cycleEig n b = q * (cycleEig n c - cycleEig n d)) :
    a = c ∧ b = d :=
  CycleUniformMixing.no_parallel_cosine_diff_odd hn hodd hab hb hcd hd hq hrel

theorem no_uniform_mixing_odd_cycle_of_schanuel (hSchanuel : SchanuelConjecture)
    {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) : ¬ HasUniformMixing n :=
  CycleUniformMixing.no_uniform_mixing_odd_cycle_of_schanuel hSchanuel hn hodd

theorem no_uniform_mixing_cycle_of_schanuel (hSchanuel : SchanuelConjecture)
    {n : ℕ} (hn : 5 ≤ n) : ¬ HasUniformMixing n :=
  CycleUniformMixing.no_uniform_mixing_cycle_of_schanuel hSchanuel hn

theorem uniform_mixing_cycle_iff (hSchanuel : SchanuelConjecture)
    {n : ℕ} (hn : 3 ≤ n) : HasUniformMixing n ↔ n = 3 ∨ n = 4 :=
  CycleUniformMixing.uniform_mixing_cycle_iff hSchanuel hn

end CycleUniformMixing.Challenge
