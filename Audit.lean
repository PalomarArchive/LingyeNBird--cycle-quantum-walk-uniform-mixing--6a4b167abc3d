module

public import Solution

-- Axiom audit for all exported headline theorems (must report ONLY standard axioms
-- [propext, Classical.choice, Quot.sound] — zero sorryAx, zero Lean.ofReduceBool, zero custom axioms).

#print axioms CycleUniformMixing.Challenge.hasUniformMixing_three
#print axioms CycleUniformMixing.Challenge.hasUniformMixing_four
#print axioms CycleUniformMixing.Challenge.gelfond_schneider
#print axioms CycleUniformMixing.Challenge.no_uniform_mixing_even_cycle
#print axioms CycleUniformMixing.Challenge.mann_theorem
#print axioms CycleUniformMixing.Challenge.no_parallel_cosine_diff_odd
#print axioms CycleUniformMixing.Challenge.no_uniform_mixing_odd_cycle_of_schanuel
#print axioms CycleUniformMixing.Challenge.no_uniform_mixing_cycle_of_schanuel
#print axioms CycleUniformMixing.Challenge.uniform_mixing_cycle_iff

-- Definitional equality check with upstream `OAI.NumberTheory.Transcendence.schanuel`:
example :
    CycleUniformMixing.Challenge.SchanuelConjecture =
      (∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
        (n : Cardinal) ≤ Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))) :=
  rfl
