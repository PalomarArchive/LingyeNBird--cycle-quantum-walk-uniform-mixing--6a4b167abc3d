module

public import CycleUniformMixing.Basic
public import CycleUniformMixing.SmallCases
public import CycleUniformMixing.EvenCycles
public import CycleUniformMixing.SchanuelOstrowski

import Mathlib.Tactic

/-!
# Main Assembly: Instantaneous Uniform Mixing on Cycle Graphs $C_n$ (`[A36]`)

Combines:
* `hasUniformMixing_three`, `hasUniformMixing_four` (unconditional positive witnesses);
* `no_uniform_mixing_even_cycle` (100% unconditional exclusion of all even cycles $C_{2m}$, $m \ge 3$);
* `no_uniform_mixing_odd_cycle_of_schanuel` (exclusion of all odd cycles $C_n$, $n \ge 5$ odd,
  conditional solely on `SchanuelConjecture`)

to establish the complete Ahmadi–Belk–Tamon–Wendler (2003) characterization:
> For every $n \ge 3$, $C_n$ admits instantaneous uniform mixing if and only if $n = 3$ or $n = 4$.
-/

@[expose] public section

namespace CycleUniformMixing

/-- **Ahmadi–Belk–Tamon–Wendler (2003) Conjecture (`[A36]`)**: Assuming `SchanuelConjecture`,
no cycle graph $C_n$ with $n \ge 5$ admits instantaneous uniform mixing.
(Note: for all even $n \ge 6$, see `no_uniform_mixing_even_cycle` which is 100% unconditional.) -/
theorem no_uniform_mixing_cycle_of_schanuel (hSchanuel : SchanuelConjecture)
    {n : ℕ} (hn : 5 ≤ n) : ¬ HasUniformMixing n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · have h2m : m + m = 2 * m := by ring
    rw [h2m]
    exact no_uniform_mixing_even_cycle (by omega)
  · exact no_uniform_mixing_odd_cycle_of_schanuel hSchanuel hn hodd

/-- **Complete Characterization of Uniform Mixing on Cycle Graphs $C_n$ ($n \ge 3$)**:
Assuming `SchanuelConjecture`, $C_n$ admits instantaneous uniform mixing if and only if
$n = 3$ or $n = 4$. -/
theorem uniform_mixing_cycle_iff (hSchanuel : SchanuelConjecture)
    {n : ℕ} (hn : 3 ≤ n) : HasUniformMixing n ↔ n = 3 ∨ n = 4 := by
  constructor
  · intro hmix
    by_contra hne
    push Not at hne
    have h5 : 5 ≤ n := by omega
    exact no_uniform_mixing_cycle_of_schanuel hSchanuel h5 hmix
  · rintro (rfl | rfl)
    · exact hasUniformMixing_three
    · exact hasUniformMixing_four

end CycleUniformMixing
