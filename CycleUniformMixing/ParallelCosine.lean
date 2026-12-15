module

public import CycleUniformMixing.MannTheorem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic

/-!
# Zero Parallel Cosine Differences for All Odd $n \ge 5$

Self-contained Lean 4.36 `module` proving unconditionally (with ZERO `native_decide`):

> **Theorem (`no_parallel_cosine_diff_odd`)**: For every odd integer $n \ge 5$ and every
> $a, b, c, d \in \mathbb{N}$ with $a < b \le (n - 1) / 2$, $c < d \le (n - 1) / 2$, and
> $q \in \mathbb{Q}$ ($q \neq 0$), if
> $\theta_a - \theta_b = q (\theta_c - \theta_d)$, then $a = c$ and $b = d$.

Proof structure:
1. **Master Case $n = 105$**: Reduction modulo prime $p = 211$ at the three primitive $105$-th
   roots of unity $g_1 = 4, g_2 = 16, g_3 = 45 \in \mathbb{F}_{211}^\times$ maps all $\binom{53}{2} = 1378$
   difference vectors to nonzero projective directions in $\mathbb{F}_{211}^3$ with $d_0 \neq 0$,
   verified pairwise distinct in $O(N \log N)$ kernel time via structural `mergeSort` (`decide`).
2. **General Odd $n \ge 5$ Reduction**: Via Mann's (1965) theorem (`mann_odd_ratio_105`,
   `mann_odd_ratio_3`) and the $\mu_{105}$-coset partition of the $\le 8$-term vanishing root sum,
   we show that at most one coset class can be self-conjugate, eliminate the $t = 2$ conjugate-pair
   case via $\mu_3$, and force all roots in the support into $\mu_{105}$, reducing to $n = 105$.
-/

@[expose] public section

namespace CycleUniformMixing

open Complex Polynomial BigOperators

/-! ### Part 1: Fast Kernel-Verified $\mathbb{F}_{211}^3$ Projective Certificate for $n = 105$ -/

private def pow7Mod211 (b k : ℕ) : ℕ :=
  let b1 := b % 211
  let b2 := (b1 * b1) % 211
  let b4 := (b2 * b2) % 211
  let b8 := (b4 * b4) % 211
  let b16 := (b8 * b8) % 211
  let b32 := (b16 * b16) % 211
  let b64 := (b32 * b32) % 211
  let r0 := if k % 2 = 1 then b1 else 1
  let r1 := if (k / 2) % 2 = 1 then (r0 * b2) % 211 else r0
  let r2 := if (k / 4) % 2 = 1 then (r1 * b4) % 211 else r1
  let r3 := if (k / 8) % 2 = 1 then (r2 * b8) % 211 else r2
  let r4 := if (k / 16) % 2 = 1 then (r3 * b16) % 211 else r3
  let r5 := if (k / 32) % 2 = 1 then (r4 * b32) % 211 else r4
  if (k / 64) % 2 = 1 then (r5 * b64) % 211 else r5

private def invMod211 (x : ℕ) : ℕ :=
  let x1 := x % 211
  let x2 := (x1 * x1) % 211
  let x4 := (x2 * x2) % 211
  let x8 := (x4 * x4) % 211
  let x16 := (x8 * x8) % 211
  let x32 := (x16 * x16) % 211
  let x64 := (x32 * x32) % 211
  let x128 := (x64 * x64) % 211
  (((((x1 * x16) % 211) * x64) % 211) * x128) % 211

private def thetaMod211 (g k : ℕ) : ℕ :=
  (pow7Mod211 g k + pow7Mod211 g (105 - k)) % 211

private def diffMod211 (g a b : ℕ) : ℕ :=
  (thetaMod211 g a + 211 - thetaMod211 g b) % 211

private def key211 (p : ℕ × ℕ) : ℕ :=
  let d0 := diffMod211 4 p.1 p.2
  let d1 := diffMod211 16 p.1 p.2
  let d2 := diffMod211 45 p.1 p.2
  let iv := invMod211 d0
  ((d1 * iv) % 211) * 211 + ((d2 * iv) % 211)

/-- Depth-6 binary bucket trie (64 buckets keyed by `k % 64`, max bucket size 34) so every
kernel reduction stays well within default `maxRecDepth` (depth ≤ 112) with zero `native_decide`. -/
private inductive BucketTrie where
  | leaf : List (ℕ × ℕ × ℕ) → BucketTrie
  | node : BucketTrie → BucketTrie → BucketTrie

private def emptyTrie : ℕ → BucketTrie
  | 0 => .leaf []
  | d + 1 => .node (emptyTrie d) (emptyTrie d)

private def isShape : ℕ → BucketTrie → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => isShape d l ∧ isShape d r
  | _, _ => False

private def insertTrie : ℕ → ℕ → (ℕ × ℕ × ℕ) → BucketTrie → BucketTrie
  | 0, _, item, .leaf xs => .leaf (item :: xs)
  | 0, _, _, t => t
  | d + 1, bits, item, .node l r =>
      if bits % 2 = 0 then .node (insertTrie d (bits / 2) item l) r
      else .node l (insertTrie d (bits / 2) item r)
  | _ + 1, _, _, t => t

private def lookupTrie : ℕ → ℕ → BucketTrie → List (ℕ × ℕ × ℕ)
  | 0, _, .leaf xs => xs
  | 0, _, _ => []
  | d + 1, bits, .node l r =>
      if bits % 2 = 0 then lookupTrie d (bits / 2) l
      else lookupTrie d (bits / 2) r
  | _ + 1, _, _ => []

private def listHasDistinctKeys : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, _, _) :: rest =>
      rest.all (fun item => decide (k ≠ item.1)) && listHasDistinctKeys rest

private def checkTrie : BucketTrie → Bool
  | .leaf xs => listHasDistinctKeys xs
  | .node l r => checkTrie l && checkTrie r

private def mergeTrie : BucketTrie → BucketTrie → BucketTrie
  | .leaf xs, .leaf ys => .leaf (xs ++ ys)
  | .node l1 r1, .node l2 r2 => .node (mergeTrie l1 l2) (mergeTrie r1 r2)
  | t, _ => t

private def insertRow (a : ℕ) : ℕ → BucketTrie → BucketTrie
  | 0, t => t
  | b + 1, t =>
      let t' := insertRow a b t
      if a < b then
        let k := key211 (a, b)
        insertTrie 6 k (k, a, b) t'
      else t'

private def rowTrie (a : ℕ) : BucketTrie := insertRow a 53 (emptyTrie 6)

/-- Balanced depth-`h` binary merge of single-row tries for `a ∈ [lo, lo + 2^h)` clipped to `< 53`. -/
private def buildTrieTree : ℕ → ℕ → BucketTrie
  | 0, lo => if lo < 53 then rowTrie lo else emptyTrie 6
  | h + 1, lo => mergeTrie (buildTrieTree h lo) (buildTrieTree h (lo + 2 ^ h))

private def keyTrie53 : BucketTrie := buildTrieTree 6 0

private def checkDiff4Row (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => (if a < b then decide (diffMod211 4 a b ≠ 0) else true) && checkDiff4Row a b

private def checkDiff4All : ℕ → Bool
  | 0 => true
  | a + 1 => checkDiff4Row a 53 && checkDiff4All a

private lemma isShape_emptyTrie (d : ℕ) : isShape d (emptyTrie d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private lemma isShape_insertTrie (d bits : ℕ) (item : ℕ × ℕ × ℕ) (t : BucketTrie)
    (ht : isShape d t) : isShape d (insertTrie d bits item t) := by
  induction d generalizing bits t with
  | zero =>
    cases t with
    | leaf _ => trivial
    | node _ _ => exact ht
  | succ d ih =>
    cases t with
    | leaf _ => exact ht
    | node l r =>
      unfold insertTrie
      split_ifs
      · exact ⟨ih (bits / 2) l ht.1, ht.2⟩
      · exact ⟨ht.1, ih (bits / 2) r ht.2⟩

private lemma mem_lookup_insert_self (d bits : ℕ) (item : ℕ × ℕ × ℕ) (t : BucketTrie)
    (ht : isShape d t) : item ∈ lookupTrie d bits (insertTrie d bits item t) := by
  induction d generalizing bits t with
  | zero =>
    cases t with
    | leaf xs => simp [insertTrie, lookupTrie]
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      unfold insertTrie
      split_ifs with h
      · simp only [lookupTrie, h, ↓reduceIte]
        exact ih (bits / 2) l ht.1
      · simp only [lookupTrie, h, ↓reduceIte]
        exact ih (bits / 2) r ht.2

private lemma mem_lookup_insert_of_mem (d bits bits' : ℕ) (item x : ℕ × ℕ × ℕ) (t : BucketTrie)
    (ht : isShape d t) (hx : x ∈ lookupTrie d bits t) :
    x ∈ lookupTrie d bits (insertTrie d bits' item t) := by
  induction d generalizing bits bits' t with
  | zero =>
    cases t with
    | leaf xs =>
      simp only [lookupTrie] at hx
      simp only [insertTrie, lookupTrie, List.mem_cons]
      exact Or.inr hx
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      unfold insertTrie
      split_ifs with h'
      · unfold lookupTrie at hx ⊢
        by_cases h : bits % 2 = 0
        · simp only [h, ↓reduceIte] at hx ⊢
          exact ih (bits / 2) (bits' / 2) l ht.1 hx
        · simp only [h, ↓reduceIte] at hx ⊢
          exact hx
      · unfold lookupTrie at hx ⊢
        by_cases h : bits % 2 = 0
        · simp only [h, ↓reduceIte] at hx ⊢
          exact hx
        · simp only [h, ↓reduceIte] at hx ⊢
          exact ih (bits / 2) (bits' / 2) r ht.2 hx

private lemma isShape_mergeTrie (d : ℕ) (t1 t2 : BucketTrie)
    (h1 : isShape d t1) (h2 : isShape d t2) : isShape d (mergeTrie t1 t2) := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 <;> cases t2 <;> simp_all [isShape, mergeTrie]
  | succ d ih =>
    cases t1 <;> cases t2 <;> simp_all [isShape, mergeTrie]

private lemma mem_lookup_mergeTrie (d bits : ℕ) (x : ℕ × ℕ × ℕ) (t1 t2 : BucketTrie)
    (h1 : isShape d t1) (h2 : isShape d t2) :
    x ∈ lookupTrie d bits (mergeTrie t1 t2) ↔
      x ∈ lookupTrie d bits t1 ∨ x ∈ lookupTrie d bits t2 := by
  induction d generalizing bits t1 t2 with
  | zero =>
    match t1, t2 with
    | .leaf xs, .leaf ys => simp [mergeTrie, lookupTrie]
    | .leaf _, .node _ _ => cases h2
    | .node _ _, _ => cases h1
  | succ d ih =>
    match t1, t2 with
    | .leaf _, _ => cases h1
    | .node _ _, .leaf _ => cases h2
    | .node l1 r1, .node l2 r2 =>
      unfold mergeTrie lookupTrie
      split_ifs
      · exact ih (bits / 2) l1 l2 h1.1 h2.1
      · exact ih (bits / 2) r1 r2 h1.2 h2.2

private lemma isShape_insertRow (a n : ℕ) (t : BucketTrie) (ht : isShape 6 t) :
    isShape 6 (insertRow a n t) := by
  induction n with
  | zero => exact ht
  | succ b ih =>
    unfold insertRow
    dsimp only
    split_ifs
    · exact isShape_insertTrie 6 _ _ _ ih
    · exact ih

private lemma isShape_buildTrieTree (h lo : ℕ) : isShape 6 (buildTrieTree h lo) := by
  induction h generalizing lo with
  | zero =>
    unfold buildTrieTree
    split_ifs
    · exact isShape_insertRow lo 53 _ (isShape_emptyTrie 6)
    · exact isShape_emptyTrie 6
  | succ h ih =>
    exact isShape_mergeTrie 6 _ _ (ih lo) (ih (lo + 2 ^ h))

private lemma mem_lookup_insertRow_self (a n b : ℕ) (hab : a < b) (hbn : b < n) (t : BucketTrie)
    (ht : isShape 6 t) :
    (key211 (a, b), a, b) ∈ lookupTrie 6 (key211 (a, b)) (insertRow a n t) := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold insertRow
    dsimp only
    by_cases hbk : b = k
    · subst hbk
      simp only [hab, ↓reduceIte]
      exact mem_lookup_insert_self 6 (key211 (a, b)) (key211 (a, b), a, b) _
        (isShape_insertRow a b t ht)
    · have hlt : b < k := by omega
      have hprev := ih hlt
      split_ifs
      · exact mem_lookup_insert_of_mem 6 (key211 (a, b)) _ _ _ _ (isShape_insertRow a k t ht) hprev
      · exact hprev

private lemma mem_lookup_buildTrieTree (h lo a b : ℕ)
    (hlo : lo ≤ a) (hhi : a < lo + 2 ^ h) (hab : a < b) (hb53 : b < 53) :
    (key211 (a, b), a, b) ∈ lookupTrie 6 (key211 (a, b)) (buildTrieTree h lo) := by
  induction h generalizing lo with
  | zero =>
    have haeq : a = lo := by omega
    subst haeq
    have ha53 : a < 53 := by omega
    simp only [buildTrieTree, ha53, ↓reduceIte, rowTrie]
    exact mem_lookup_insertRow_self a 53 b hab hb53 _ (isShape_emptyTrie 6)
  | succ h ih =>
    unfold buildTrieTree
    rw [mem_lookup_mergeTrie 6 _ _ _ _ (isShape_buildTrieTree h lo)
      (isShape_buildTrieTree h (lo + 2 ^ h))]
    by_cases ha : a < lo + 2 ^ h
    · exact Or.inl (ih lo hlo ha)
    · exact Or.inr (ih (lo + 2 ^ h) (by omega) (by rw [pow_succ] at hhi; omega))

private lemma listHasDistinctKeys_sound (xs : List (ℕ × ℕ × ℕ))
    (h : listHasDistinctKeys xs = true) :
    ∀ x ∈ xs, ∀ y ∈ xs, x.1 = y.1 → x = y := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons a rest ih =>
    rcases a with ⟨ka, aa, ba⟩
    simp only [listHasDistinctKeys, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro x hx y hy hkey
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd hkey (h.1 y hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd hkey.symm (h.1 x hx')
      · exact ih h.2 x hx' y hy' hkey

private lemma checkTrie_sound (d bits : ℕ) (t : BucketTrie) (ht : isShape d t)
    (hcheck : checkTrie t = true) :
    listHasDistinctKeys (lookupTrie d bits t) = true := by
  induction d generalizing bits t with
  | zero =>
    cases t with
    | leaf xs => simpa [checkTrie, lookupTrie] using hcheck
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      simp only [checkTrie, Bool.and_eq_true] at hcheck
      unfold lookupTrie
      split_ifs
      · exact ih (bits / 2) l ht.1 hcheck.1
      · exact ih (bits / 2) r ht.2 hcheck.2

private lemma checkDiff4Row_sound (a n : ℕ) (h : checkDiff4Row a n = true) :
    ∀ b, a < b → b < n → diffMod211 4 a b ≠ 0 := by
  induction n with
  | zero => intro b _ hb; omega
  | succ k ih =>
    simp only [checkDiff4Row, Bool.and_eq_true] at h
    intro b hab hbk
    by_cases heq : b = k
    · subst heq
      simp only [hab, ↓reduceIte, decide_eq_true_eq] at h
      exact h.1
    · exact ih h.2 b hab (by omega)

private lemma checkDiff4All_sound (m : ℕ) (h : checkDiff4All m = true) :
    ∀ a b, a < m → a < b → b < 53 → diffMod211 4 a b ≠ 0 := by
  induction m with
  | zero => intro a _ ha; omega
  | succ k ih =>
    simp only [checkDiff4All, Bool.and_eq_true] at h
    intro a b hak hab hb
    by_cases heq : a = k
    · subst heq; exact checkDiff4Row_sound a 53 h.1 b hab hb
    · exact ih h.2 a b (by omega) hab hb

-- Algebraic proofs for ZMod 211 arithmetic (ZERO `decide` on big ranges!)
private lemma prime_211 : Nat.Prime 211 := by norm_num

private lemma invMod211_cast_zmod {x : ℕ} (hx : (x : ZMod 211) ≠ 0) :
    (invMod211 x : ZMod 211) = ((x : ZMod 211))⁻¹ := by
  have : Fact (Nat.Prime 211) := ⟨prime_211⟩
  have hval : (invMod211 x : ZMod 211) = (x : ZMod 211) ^ 209 := by
    unfold invMod211
    simp only [ZMod.natCast_mod, Nat.cast_mul]
    ring
  have hfermat : (x : ZMod 211) ^ 210 = 1 := ZMod.pow_card_sub_one_eq_one hx
  have hmul : (x : ZMod 211) * (invMod211 x : ZMod 211) = 1 := by
    rw [hval, ← pow_succ', hfermat]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma pow7_bit_step (r q b : ℕ) :
    ((if q % 2 = 1 then (r * b) % 211 else r : ℕ) : ZMod 211) =
      (r : ZMod 211) * (b : ZMod 211) ^ (q % 2) := by
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp [ZMod.natCast_mod]

private lemma pow7Mod211_cast_zmod (b k : ℕ) (hk : k < 128) :
    (pow7Mod211 b k : ZMod 211) = (b : ZMod 211) ^ k := by
  unfold pow7Mod211
  dsimp only
  rw [pow7_bit_step _ (k / 64) _, pow7_bit_step _ (k / 32) _,
    pow7_bit_step _ (k / 16) _, pow7_bit_step _ (k / 8) _,
    pow7_bit_step _ (k / 4) _, pow7_bit_step _ (k / 2) _]
  have hr0 : ((if k % 2 = 1 then b % 211 else 1 : ℕ) : ZMod 211) = (b : ZMod 211) ^ (k % 2) := by
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp [ZMod.natCast_mod]
  rw [hr0]
  have hb1 : ((b % 211 : ℕ) : ZMod 211) = (b : ZMod 211) := ZMod.natCast_mod b 211
  have hb2 : (((b % 211) * (b % 211) % 211 : ℕ) : ZMod 211) = (b : ZMod 211) ^ 2 := by
    rw [ZMod.natCast_mod, Nat.cast_mul, hb1, sq]
  have hb4 :
      ((((b % 211) * (b % 211) % 211) * ((b % 211) * (b % 211) % 211) % 211 : ℕ) : ZMod 211) =
        (b : ZMod 211) ^ 4 := by
    rw [ZMod.natCast_mod, Nat.cast_mul, hb2]; ring
  set x1 := b % 211
  set x2 := (x1 * x1) % 211
  set x4 := (x2 * x2) % 211
  set x8 := (x4 * x4) % 211
  set x16 := (x8 * x8) % 211
  set x32 := (x16 * x16) % 211
  set x64 := (x32 * x32) % 211
  have hx2 : (x2 : ZMod 211) = (b : ZMod 211) ^ 2 := hb2
  have hx4 : (x4 : ZMod 211) = (b : ZMod 211) ^ 4 := hb4
  have hx8 : (x8 : ZMod 211) = (b : ZMod 211) ^ 8 := by
    dsimp only [x8]; rw [ZMod.natCast_mod, Nat.cast_mul, hx4]; ring
  have hx16 : (x16 : ZMod 211) = (b : ZMod 211) ^ 16 := by
    dsimp only [x16]; rw [ZMod.natCast_mod, Nat.cast_mul, hx8]; ring
  have hx32 : (x32 : ZMod 211) = (b : ZMod 211) ^ 32 := by
    dsimp only [x32]; rw [ZMod.natCast_mod, Nat.cast_mul, hx16]; ring
  have hx64 : (x64 : ZMod 211) = (b : ZMod 211) ^ 64 := by
    dsimp only [x64]; rw [ZMod.natCast_mod, Nat.cast_mul, hx32]; ring
  rw [hx2, hx4, hx8, hx16, hx32, hx64]
  simp only [← pow_mul, ← pow_add]
  congr 1
  omega

private lemma isPrimitiveRoot_zmod211_of_prime_divs (g : ZMod 211)
    (h105 : g ^ 105 = 1) (h35 : g ^ 35 ≠ 1) (h21 : g ^ 21 ≠ 1) (h15 : g ^ 15 ≠ 1) :
    IsPrimitiveRoot g 105 := by
  have hpow_of_dvd : ∀ {a b : ℕ}, a ∣ b → g ^ a = 1 → g ^ b = 1 := by
    rintro a b ⟨k, rfl⟩ ha; rw [pow_mul, ha, one_pow]
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨h105, ?_⟩
  intro l hl
  have hord : orderOf g ∣ l := orderOf_dvd_of_pow_eq_one hl
  have hord105 : orderOf g ∣ 105 := orderOf_dvd_of_pow_eq_one h105
  have hgcd_pow : g ^ Nat.gcd l 105 = 1 :=
    hpow_of_dvd (Nat.dvd_gcd hord hord105) (pow_orderOf_eq_one g)
  set d := Nat.gcd l 105
  have hd_dvd : d ∣ 105 := Nat.gcd_dvd_right l 105
  have hd_eq : d = 105 := by
    by_contra hne
    rcases hd_dvd with ⟨q, hq⟩
    have hq_ne1 : q ≠ 1 := by rintro rfl; exact hne (by omega)
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq_ne1
    have hp105 : p ∣ 3 * (5 * 7) := by
      have : p ∣ 105 := dvd_trans hpq ⟨d, by rw [hq, mul_comm]⟩
      simpa using this
    have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 := by
      rcases hp.dvd_mul.mp hp105 with h3 | h35'
      · left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3
      · rcases hp.dvd_mul.mp h35' with h5 | h7
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5
        · right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7
    rcases hpq with ⟨k, rfl⟩
    rcases hp_cases with rfl | rfl | rfl
    · exact h35 (hpow_of_dvd ⟨k, Nat.mul_left_cancel (by decide : 0 < 3) (by linarith)⟩ hgcd_pow)
    · exact h21 (hpow_of_dvd ⟨k, Nat.mul_left_cancel (by decide : 0 < 5) (by linarith)⟩ hgcd_pow)
    · exact h15 (hpow_of_dvd ⟨k, Nat.mul_left_cancel (by decide : 0 < 7) (by linarith)⟩ hgcd_pow)
  rw [← hd_eq]
  exact Nat.gcd_dvd_left l 105

private lemma isPrimitiveRoot_4_211 : IsPrimitiveRoot (4 : ZMod 211) 105 :=
  isPrimitiveRoot_zmod211_of_prime_divs 4 (by decide) (by decide) (by decide) (by decide)

private lemma isPrimitiveRoot_16_211 : IsPrimitiveRoot (16 : ZMod 211) 105 :=
  isPrimitiveRoot_zmod211_of_prime_divs 16 (by decide) (by decide) (by decide) (by decide)

private lemma isPrimitiveRoot_45_211 : IsPrimitiveRoot (45 : ZMod 211) 105 :=
  isPrimitiveRoot_zmod211_of_prime_divs 45 (by decide) (by decide) (by decide) (by decide)

-- Pure kernel `decide` (NO `native_decide`, max call stack depth = 112 << 512!)
private lemma checkDiff4All_ok : checkDiff4All 53 = true := by decide

private lemma checkTrie_keyTrie53_ok : checkTrie keyTrie53 = true := by decide

private lemma diffMod211_4_ne_zero {a b : ℕ} (hab : a < b) (hb : b < 53) :
    diffMod211 4 a b ≠ 0 :=
  checkDiff4All_sound 53 checkDiff4All_ok a b (by omega) hab hb

private lemma key211_injective {a b c d : ℕ}
    (hab : a < b) (hb : b < 53) (hcd : c < d) (hd : d < 53)
    (heq : key211 (a, b) = key211 (c, d)) : a = c ∧ b = d := by
  have hsh : isShape 6 keyTrie53 := isShape_buildTrieTree 6 0
  have hdist : listHasDistinctKeys (lookupTrie 6 (key211 (a, b)) keyTrie53) = true :=
    checkTrie_sound 6 (key211 (a, b)) keyTrie53 hsh checkTrie_keyTrie53_ok
  have h1 : (key211 (a, b), a, b) ∈ lookupTrie 6 (key211 (a, b)) keyTrie53 :=
    mem_lookup_buildTrieTree 6 0 a b (Nat.zero_le a) (by omega) hab hb
  have h2 : (key211 (c, d), c, d) ∈ lookupTrie 6 (key211 (a, b)) keyTrie53 := by
    rw [heq]
    exact mem_lookup_buildTrieTree 6 0 c d (Nat.zero_le c) (by omega) hcd hd
  have hpair := listHasDistinctKeys_sound _ hdist _ h1 _ h2 heq
  exact ⟨(Prod.mk.inj (Prod.mk.inj hpair).2).1, (Prod.mk.inj (Prod.mk.inj hpair).2).2⟩

private lemma thetaMod211_cast_zmod (g : ℕ) {k : ℕ} (hk : k < 53) :
    (thetaMod211 g k : ZMod 211) = (g : ZMod 211) ^ k + (g : ZMod 211) ^ (105 - k) := by
  unfold thetaMod211
  rw [ZMod.natCast_mod, Nat.cast_add, pow7Mod211_cast_zmod g k (by omega),
    pow7Mod211_cast_zmod g (105 - k) (by omega)]

private lemma diffMod211_cast_zmod (g : ℕ) {a b : ℕ} (ha : a < 53) (hb : b < 53) :
    (diffMod211 g a b : ZMod 211) =
      ((g : ZMod 211) ^ a + (g : ZMod 211) ^ (105 - a)) -
      ((g : ZMod 211) ^ b + (g : ZMod 211) ^ (105 - b)) := by
  unfold diffMod211
  have hle : thetaMod211 g b ≤ thetaMod211 g a + 211 := by
    have : thetaMod211 g b < 211 := Nat.mod_lt _ (by decide)
    omega
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
    thetaMod211_cast_zmod g ha, thetaMod211_cast_zmod g hb]

private lemma monic_dvd_int_of_dvd_rat {P Φ : ℤ[X]} (hmon : Φ.Monic)
    (hdvd : Φ.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ)) : Φ ∣ P := by
  have hdiv := Polynomial.modByMonic_add_div P Φ
  have hmap :
      (P %ₘ Φ).map (Int.castRingHom ℚ) +
        (Φ.map (Int.castRingHom ℚ)) * ((P /ₘ Φ).map (Int.castRingHom ℚ)) =
      P.map (Int.castRingHom ℚ) := by
    rw [← Polynomial.map_mul, ← Polynomial.map_add, hdiv]
  have hmod_dvd : Φ.map (Int.castRingHom ℚ) ∣ (P %ₘ Φ).map (Int.castRingHom ℚ) := by
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨Q - (P /ₘ Φ).map (Int.castRingHom ℚ), ?_⟩
    linear_combination hmap + hQ
  have hmod_zero_rat : (P %ₘ Φ).map (Int.castRingHom ℚ) = 0 := by
    by_contra hne
    have hdeg_le : (Φ.map (Int.castRingHom ℚ)).degree ≤
        ((P %ₘ Φ).map (Int.castRingHom ℚ)).degree :=
      Polynomial.degree_le_of_dvd hmod_dvd hne
    have hdeg_lt : (P %ₘ Φ).degree < Φ.degree :=
      Polynomial.degree_modByMonic_lt P hmon
    have hdeg1 : ((P %ₘ Φ).map (Int.castRingHom ℚ)).degree = (P %ₘ Φ).degree :=
      Polynomial.degree_map_eq_of_injective Int.cast_injective _
    have hdeg2 : (Φ.map (Int.castRingHom ℚ)).degree = Φ.degree :=
      Polynomial.degree_map_eq_of_injective Int.cast_injective _
    rw [hdeg1, hdeg2] at hdeg_le
    exact not_lt_of_ge hdeg_le hdeg_lt
  have hmod_zero : P %ₘ Φ = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmod_zero_rat)
  rw [hmod_zero, zero_add] at hdiv
  exact ⟨P /ₘ Φ, hdiv.symm⟩

/-- **Master Case $n = 105$**: No two distinct unordered pairs $\{a, b\} \neq \{c, d\}$ in
$\{0, \dots, 52\}$ have $\mathbb{Q}$-parallel eigenvalue differences in $C_{105}$. -/
theorem no_parallel_cosine_diff_105 {a b c d : ℕ}
    (hab : a < b) (hb : b < 53) (hcd : c < d) (hd : d < 53)
    {q : ℚ} (hq : q ≠ 0)
    (hrel : cycleEig 105 a - cycleEig 105 b = q * (cycleEig 105 c - cycleEig 105 d)) :
    a = c ∧ b = d := by
  have : Fact (Nat.Prime 211) := ⟨prime_211⟩
  let u : ℤ := (q.den : ℤ)
  let v : ℤ := q.num
  have hu_ne : u ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hv_ne : v ≠ 0 := Rat.num_ne_zero.mpr hq
  have hrelC :
      (u : ℂ) * ((cycleEig 105 a : ℂ) - (cycleEig 105 b : ℂ)) =
        (v : ℂ) * ((cycleEig 105 c : ℂ) - (cycleEig 105 d : ℂ)) := by
    have hqeq : (q : ℝ) = (v : ℝ) / (u : ℝ) := by
      have h := congrArg (Rat.cast (K := ℝ)) (Rat.num_div_den q).symm
      simpa [u, v] using h
    have hreal : (u : ℝ) * (cycleEig 105 a - cycleEig 105 b) =
        (v : ℝ) * (cycleEig 105 c - cycleEig 105 d) := by
      rw [hrel, hqeq]
      have huR : (u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu_ne
      field_simp [huR]
    exact_mod_cast hreal
  -- Express as an integer polynomial vanishing at cycleZeta 105
  let ζ : ℂ := cycleZeta 105
  have hζ105 : ζ ^ 105 = 1 := (cycleZeta_isPrimitiveRoot (by decide : (105 : ℕ) ≠ 0)).pow_eq_one
  have hinv_eq : ∀ k : ℕ, k ≤ 105 → (ζ ^ k)⁻¹ = ζ ^ (105 - k) := by
    intro k hk
    exact (eq_inv_of_mul_eq_one_left (by rw [← pow_add, Nat.sub_add_cancel hk, hζ105])).symm
  let P : ℤ[X] :=
    Polynomial.C u * (X ^ a + X ^ (105 - a) - X ^ b - X ^ (105 - b)) -
    Polynomial.C v * (X ^ c + X ^ (105 - c) - X ^ d - X ^ (105 - d))
  have hP_root : Polynomial.aeval ζ (P.map (Int.castRingHom ℚ)) = 0 := by
    have h1 : Polynomial.aeval ζ (P.map (Int.castRingHom ℚ)) =
        (u : ℂ) * (ζ ^ a + ζ ^ (105 - a) - ζ ^ b - ζ ^ (105 - b)) -
        (v : ℂ) * (ζ ^ c + ζ ^ (105 - c) - ζ ^ d - ζ ^ (105 - d)) := by
      simp only [P, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_sub, map_mul, map_add, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Int.coe_castRingHom, eq_ratCast, Rat.cast_intCast]
    rw [h1]
    have ha' : (cycleEig 105 a : ℂ) = ζ ^ a + ζ ^ (105 - a) := by
      rw [cycleEig_eq_zeta_add_inv, hinv_eq a (by omega)]
    have hb' : (cycleEig 105 b : ℂ) = ζ ^ b + ζ ^ (105 - b) := by
      rw [cycleEig_eq_zeta_add_inv, hinv_eq b (by omega)]
    have hc' : (cycleEig 105 c : ℂ) = ζ ^ c + ζ ^ (105 - c) := by
      rw [cycleEig_eq_zeta_add_inv, hinv_eq c (by omega)]
    have hd' : (cycleEig 105 d : ℂ) = ζ ^ d + ζ ^ (105 - d) := by
      rw [cycleEig_eq_zeta_add_inv, hinv_eq d (by omega)]
    rw [ha', hb', hc', hd'] at hrelC
    linear_combination hrelC
  -- cyclotomic 105 ℤ divides P in ℤ[X]
  have hmin_eq : minpoly ℚ ζ = Polynomial.cyclotomic 105 ℚ := by
    have hprim : IsPrimitiveRoot ζ 105 := cycleZeta_isPrimitiveRoot (by decide)
    have hroot : Polynomial.aeval ζ (Polynomial.cyclotomic 105 ℚ) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
      exact hprim.isRoot_cyclotomic (by decide)
    exact (minpoly.eq_of_irreducible_of_monic
      (Polynomial.cyclotomic.irreducible_rat (by decide)) hroot
      (Polynomial.cyclotomic.monic 105 ℚ)).symm
  have hdvd_rat : (Polynomial.cyclotomic 105 ℤ).map (Int.castRingHom ℚ) ∣
      P.map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_cyclotomic, ← hmin_eq]
    exact minpoly.dvd ℚ ζ hP_root
  have hdvd_int : Polynomial.cyclotomic 105 ℤ ∣ P :=
    monic_dvd_int_of_dvd_rat (Polynomial.cyclotomic.monic 105 ℤ) hdvd_rat
  -- Evaluate at g ∈ {4, 16, 45} in ZMod 211
  have heval211 : ∀ (g : ℕ), IsPrimitiveRoot (g : ZMod 211) 105 →
      (u : ZMod 211) * (diffMod211 g a b : ZMod 211) =
        (v : ZMod 211) * (diffMod211 g c d : ZMod 211) := by
    intro g hg_prim
    rcases hdvd_int with ⟨Q, hQ⟩
    have hroot_g : Polynomial.eval₂ (Int.castRingHom (ZMod 211)) (g : ZMod 211)
        (Polynomial.cyclotomic 105 ℤ) = 0 := by
      rw [← Polynomial.eval_map, Polynomial.map_cyclotomic]
      exact hg_prim.isRoot_cyclotomic (by decide)
    have hPg : Polynomial.eval₂ (Int.castRingHom (ZMod 211)) (g : ZMod 211) P = 0 := by
      rw [hQ, Polynomial.eval₂_mul, hroot_g, zero_mul]
    have hPexp : Polynomial.eval₂ (Int.castRingHom (ZMod 211)) (g : ZMod 211) P =
        (u : ZMod 211) * (((g : ZMod 211) ^ a + (g : ZMod 211) ^ (105 - a)) -
            ((g : ZMod 211) ^ b + (g : ZMod 211) ^ (105 - b))) -
        (v : ZMod 211) * (((g : ZMod 211) ^ c + (g : ZMod 211) ^ (105 - c)) -
            ((g : ZMod 211) ^ d + (g : ZMod 211) ^ (105 - d))) := by
      simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Int.coe_castRingHom]
      ring
    rw [hPexp, ← diffMod211_cast_zmod g (by omega) hb,
      ← diffMod211_cast_zmod g (by omega) hd] at hPg
    exact sub_eq_zero.mp hPg
  have h4 := heval211 4 isPrimitiveRoot_4_211
  have h16 := heval211 16 isPrimitiveRoot_16_211
  have h45 := heval211 45 isPrimitiveRoot_45_211
  -- Both (u : ZMod 211) and (v : ZMod 211) are nonzero because gcd(u, v) = 1 and diff_4 ≠ 0
  have hd4_ab_ne : (diffMod211 4 a b : ZMod 211) ≠ 0 := by
    intro h0
    have hdvd211 : 211 ∣ diffMod211 4 a b := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hlt : diffMod211 4 a b < 211 := Nat.mod_lt _ (by decide)
    exact diffMod211_4_ne_zero hab hb (Nat.eq_zero_of_dvd_of_lt hdvd211 hlt)
  have hd4_cd_ne : (diffMod211 4 c d : ZMod 211) ≠ 0 := by
    intro h0
    have hdvd211 : 211 ∣ diffMod211 4 c d := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hlt : diffMod211 4 c d < 211 := Nat.mod_lt _ (by decide)
    exact diffMod211_4_ne_zero hcd hd (Nat.eq_zero_of_dvd_of_lt hdvd211 hlt)
  have hnot_both_zero : ¬ ((u : ZMod 211) = 0 ∧ (v : ZMod 211) = 0) := by
    rintro ⟨hu0, hv0⟩
    have h211_u : (211 : ℕ) ∣ q.den := by
      have : ((q.den : ℕ) : ZMod 211) = 0 := by simpa [u] using hu0
      exact (ZMod.natCast_eq_zero_iff _ _).mp this
    have h211_v : (211 : ℕ) ∣ q.num.natAbs := by
      have h1 : (211 : ℤ) ∣ q.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv0
      exact Int.natCast_dvd.mp (by simpa [Int.natCast_natAbs] using dvd_trans h1 (Int.dvd_natAbs.mpr dvd_rfl))
    have hgcd : 211 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h211_v h211_u
    rw [q.reduced] at hgcd
    exact absurd (Nat.le_of_dvd zero_lt_one hgcd) (by decide)
  have hu211_ne : (u : ZMod 211) ≠ 0 := by
    intro hu0
    rw [hu0, zero_mul] at h4
    have hv0 : (v : ZMod 211) = 0 := (mul_eq_zero.mp h4.symm).resolve_right hd4_cd_ne
    exact hnot_both_zero ⟨hu0, hv0⟩
  -- Compare projective keys
  have hratio_eq : ∀ g : ℕ,
      (u : ZMod 211) * (diffMod211 g a b : ZMod 211) =
        (v : ZMod 211) * (diffMod211 g c d : ZMod 211) →
      (diffMod211 g a b * invMod211 (diffMod211 4 a b)) % 211 =
        (diffMod211 g c d * invMod211 (diffMod211 4 c d)) % 211 := by
    intro g hg
    have hz : (((diffMod211 g a b * invMod211 (diffMod211 4 a b)) % 211 : ℕ) : ZMod 211) =
        (((diffMod211 g c d * invMod211 (diffMod211 4 c d)) % 211 : ℕ) : ZMod 211) := by
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul,
        invMod211_cast_zmod hd4_ab_ne, invMod211_cast_zmod hd4_cd_ne]
      field_simp [hd4_ab_ne, hd4_cd_ne]
      have hcross :
          (u : ZMod 211) * (diffMod211 g a b : ZMod 211) * (diffMod211 4 c d : ZMod 211) =
            (u : ZMod 211) * (diffMod211 g c d : ZMod 211) * (diffMod211 4 a b : ZMod 211) := by
        calc
          (u : ZMod 211) * (diffMod211 g a b : ZMod 211) * (diffMod211 4 c d : ZMod 211)
            = (v : ZMod 211) * (diffMod211 g c d : ZMod 211) * (diffMod211 4 c d : ZMod 211) := by rw [hg]
          _ = (diffMod211 g c d : ZMod 211) * ((v : ZMod 211) * (diffMod211 4 c d : ZMod 211)) := by ring
          _ = (diffMod211 g c d : ZMod 211) * ((u : ZMod 211) * (diffMod211 4 a b : ZMod 211)) := by rw [h4]
          _ = (u : ZMod 211) * (diffMod211 g c d : ZMod 211) * (diffMod211 4 a b : ZMod 211) := by ring
      have hmul' : (u : ZMod 211) *
          ((diffMod211 g a b : ZMod 211) * (diffMod211 4 c d : ZMod 211) -
            (diffMod211 4 a b : ZMod 211) * (diffMod211 g c d : ZMod 211)) = 0 := by
        linear_combination hcross
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_left hu211_ne)
    have hval := congrArg ZMod.val hz
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide)),
      ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))] at hval
  have hkey : key211 (a, b) = key211 (c, d) := by
    dsimp only [key211]
    rw [hratio_eq 16 h16, hratio_eq 45 h45]
  exact key211_injective hab hb hcd hd hkey

/-! ### Part 2: General Odd $n \ge 5$ Reduction via Mann (1965) + $\mu_{105}$-Coset Partition -/

private lemma card_ge_three_of_odd_vanishing {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    {S : Finset ℂ} {c : ℂ → ℚ}
    (hroots : ∀ ω ∈ S, ω ^ n = 1)
    (hcnz : ∀ ω ∈ S, c ω ≠ 0)
    (hsum : ∑ ω ∈ S, (c ω : ℂ) * ω = 0)
    (hne : S.Nonempty) : 3 ≤ S.card := by
  by_contra hlt
  push Not at hlt
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hne
  interval_cases hcard : S.card
  · obtain ⟨ω, rfl⟩ := Finset.card_eq_one.mp hcard
    simp only [Finset.sum_singleton] at hsum
    have hωne : ω ≠ 0 := by
      intro h0
      have := hroots ω (Finset.mem_singleton_self ω)
      rw [h0, zero_pow (Nat.ne_of_gt hn)] at this
      exact zero_ne_one this
    have hc0 : (c ω : ℂ) = 0 := (mul_eq_zero.mp hsum).resolve_right hωne
    exact hcnz ω (Finset.mem_singleton_self ω) (Rat.cast_eq_zero.mp hc0)
  · obtain ⟨ω₁, ω₂, hne12, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.sum_pair hne12] at hsum
    have hω₁ : ω₁ ^ n = 1 := hroots ω₁ (Finset.mem_insert_self _ _)
    have hω₂ : ω₂ ^ n = 1 := hroots ω₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hω₂_ne : ω₂ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.ne_of_gt hn)] at hω₂
      exact zero_ne_one hω₂
    have hc₁_ne : c ω₁ ≠ 0 := hcnz ω₁ (Finset.mem_insert_self _ _)
    have hratio : ω₁ * ω₂⁻¹ = (-(c ω₂ / c ω₁) : ℚ) := by
      push_cast
      have h1 : (c ω₁ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc₁_ne
      field_simp [hω₂_ne, h1]
      linear_combination hsum
    have hpow1 : ((-(c ω₂ / c ω₁) : ℚ) : ℂ) ^ n = 1 := by
      rw [← hratio, mul_pow, inv_pow, hω₁, hω₂, inv_one, mul_one]
    have hpowQ : (-(c ω₂ / c ω₁)) ^ n = 1 := by
      exact_mod_cast hpow1
    -- For odd n, q^n = 1 in ℚ forces q = 1
    have hq1 : -(c ω₂ / c ω₁) = 1 := by
      rcases lt_trichotomy (-(c ω₂ / c ω₁)) 1 with hlt1 | heq1 | hgt1
      · rcases le_or_gt (-(c ω₂ / c ω₁)) 0 with hle0 | hpos0
        · have hle0' : (-(c ω₂ / c ω₁)) ^ n ≤ 0 := hodd.pow_nonpos hle0
          linarith
        · have hlt1' : (-(c ω₂ / c ω₁)) ^ n < 1 := by
            exact pow_lt_one₀ hpos0.le hlt1 (Nat.ne_of_gt hn)
          linarith
      · exact heq1
      · have hgt1' : 1 < (-(c ω₂ / c ω₁)) ^ n := one_lt_pow₀ hgt1 (Nat.ne_of_gt hn)
        linarith
    rw [hq1, Rat.cast_one] at hratio
    apply hne12
    have := congrArg (· * ω₂) hratio
    simpa [mul_assoc, inv_mul_cancel₀ hω₂_ne] using this

/-- Strong-induction coset slice lemma: every $\mu_{105}$-coset slice of an odd-order vanishing sum
of size $\le 8$ vanishes separately and (when nonempty) has cardinality $\ge 3$. -/
private lemma coset105_slice_vanishes {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (c : ℂ → ℚ) (γ : ℂ) :
    ∀ k : ℕ, ∀ S : Finset ℂ, S.card ≤ k → S.card ≤ 8 →
      (∀ ω ∈ S, ω ^ n = 1) →
      (∀ ω ∈ S, c ω ≠ 0) →
      (∑ ω ∈ S, (c ω : ℂ) * ω = 0) →
      let C := S.filter (fun ω => (ω * γ⁻¹) ^ 105 = 1)
      (∑ ω ∈ C, (c ω : ℂ) * ω = 0) ∧ (C.Nonempty → 3 ≤ C.card) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hSk _ _ _ _
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hSk)
    subst hS0
    simp
  | succ m ih =>
    intro S hSk hS8 hroots hcnz hsum
    dsimp only
    by_cases hmin : ∀ T : Finset ℂ, T ⊂ S → T.Nonempty → ∑ ω ∈ T, (c ω : ℂ) * ω ≠ 0
    · -- S is minimal: all ratios in S lie in μ_105
      by_cases hCne : (S.filter (fun ω => (ω * γ⁻¹) ^ 105 = 1)).Nonempty
      · rcases hCne with ⟨ω₀, hω₀⟩
        have hω₀S : ω₀ ∈ S := (Finset.mem_filter.mp hω₀).1
        have hω₀C : (ω₀ * γ⁻¹) ^ 105 = 1 := (Finset.mem_filter.mp hω₀).2
        have hω₀ne : ω₀ ≠ 0 := by
          intro h0
          have := hroots ω₀ hω₀S
          rw [h0, zero_pow (Nat.ne_of_gt hn)] at this
          exact zero_ne_one this
        have hCeq : S.filter (fun ω => (ω * γ⁻¹) ^ 105 = 1) = S := by
          rw [Finset.filter_eq_self]
          intro ω hωS
          have hratio := mann_odd_ratio_105 hn hodd hS8 hroots hcnz hsum hmin ω hωS ω₀ hω₀S
          have hmul : ω * γ⁻¹ = (ω * ω₀⁻¹) * (ω₀ * γ⁻¹) := by
            field_simp [hω₀ne]
          rw [hmul, mul_pow, hratio, hω₀C, one_mul]
        rw [hCeq]
        exact ⟨hsum, fun hne => card_ge_three_of_odd_vanishing hn hodd hroots hcnz hsum hne⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hCne
        rw [hCne]
        simp
    · -- S splits into T and S \ T, both strictly smaller
      push Not at hmin
      rcases hmin with ⟨T, hTssub, hTne, hTsum⟩
      let U : Finset ℂ := S \ T
      have hdisj : Disjoint T U := Finset.disjoint_sdiff
      have hunion : T ∪ U = S := Finset.union_sdiff_of_subset hTssub.1
      have hUsum : ∑ ω ∈ U, (c ω : ℂ) * ω = 0 := by
        have hadd : (∑ ω ∈ T, (c ω : ℂ) * ω) + (∑ ω ∈ U, (c ω : ℂ) * ω) =
            ∑ ω ∈ S, (c ω : ℂ) * ω := by
          rw [← Finset.sum_union hdisj, hunion]
        rw [hTsum, zero_add, hsum] at hadd
        exact hadd
      have hTlt : T.card < S.card := Finset.card_lt_card hTssub
      have hUlt : U.card < S.card := by
        have hcard_add : T.card + U.card = S.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
        omega
      have hT_res := ih T (by omega) (by omega)
        (fun ω hω => hroots ω (hTssub.1 hω)) (fun ω hω => hcnz ω (hTssub.1 hω)) hTsum
      have hU_res := ih U (by omega) (by omega)
        (fun ω hω => hroots ω (Finset.sdiff_subset hω))
        (fun ω hω => hcnz ω (Finset.sdiff_subset hω)) hUsum
      have hC_split :
          S.filter (fun ω => (ω * γ⁻¹) ^ 105 = 1) =
            T.filter (fun ω => (ω * γ⁻¹) ^ 105 = 1) ∪ U.filter (fun ω => (ω * γ⁻¹) ^ 105 = 1) := by
        rw [← Finset.filter_union, hunion]
      have hC_disj :
          Disjoint (T.filter (fun ω => (ω * γ⁻¹) ^ 105 = 1))
            (U.filter (fun ω => (ω * γ⁻¹) ^ 105 = 1)) :=
        Finset.disjoint_filter_filter hdisj
      rw [hC_split]
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_union hC_disj, hT_res.1, hU_res.1, add_zero]
      · intro hne
        rw [Finset.card_union_of_disjoint hC_disj]
        rcases Finset.union_nonempty.mp hne with hneT | hneU
        · have := hT_res.2 hneT; omega
        · have := hU_res.2 hneU; omega

private lemma pow_105_of_pow_210_of_odd {n : ℕ} (hodd : Odd n) {ω : ℂ}
    (hωn : ω ^ n = 1) (h210 : ω ^ 210 = 1) : ω ^ 105 = 1 := by
  have hωne : ω ≠ 0 := by
    intro h0
    rcases hodd with ⟨m, rfl⟩
    rw [h0, zero_pow (by omega)] at hωn
    exact zero_ne_one hωn
  have hcop : Nat.Coprime 2 n := by
    rcases hodd with ⟨m, rfl⟩
    rw [Nat.coprime_two_left]
    exact ⟨m, rfl⟩
  have hbez : (1 : ℤ) = 2 * Nat.gcdA 2 n + (n : ℤ) * Nat.gcdB 2 n := by
    have := Nat.gcd_eq_gcd_ab 2 n
    rw [hcop.gcd_eq_one] at this
    simpa using this
  have h105 : (105 : ℤ) = 210 * Nat.gcdA 2 n + (n : ℤ) * (105 * Nat.gcdB 2 n) := by
    linear_combination 105 * hbez
  have hz : ω ^ (105 : ℤ) = 1 := by
    rw [h105, zpow_add₀ hωne, zpow_mul, zpow_mul,
      show ω ^ (210 : ℤ) = ω ^ (210 : ℕ) from rfl, zpow_natCast, h210, hωn,
      one_zpow, one_zpow, mul_one]
  simpa using hz

private lemma cycleEig_strictAnti {n : ℕ} (hn : 0 < n) {x y : ℕ}
    (hxy : x < y) (hy : 2 * y ≤ n) : cycleEig n y < cycleEig n x := by
  unfold cycleEig
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : 2 * Real.pi * (x : ℝ) / (n : ℝ) < 2 * Real.pi * (y : ℝ) / (n : ℝ) := by
    apply div_lt_div_of_pos_right _ hnR
    have hxyR : (x : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hxy
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    nlinarith
  have hx0 : 0 ≤ 2 * Real.pi * (x : ℝ) / (n : ℝ) := by positivity
  have hy_pi : 2 * Real.pi * (y : ℝ) / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hnR]
    have hyR : 2 * (y : ℝ) ≤ (n : ℝ) := by exact_mod_cast hy
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  have hcos := Real.strictAntiOn_cos ⟨hx0, le_trans hlt.le hy_pi⟩ ⟨le_trans hx0 hlt.le, hy_pi⟩ hlt
  linarith

private lemma cycleEig_inj_on_half {n : ℕ} (hn : 0 < n) {x y : ℕ}
    (hx : 2 * x ≤ n) (hy : 2 * y ≤ n) (heq : cycleEig n x = cycleEig n y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq' | hgt
  · exact absurd heq (ne_of_gt (cycleEig_strictAnti hn hlt hy))
  · exact heq'
  · exact absurd heq (ne_of_lt (cycleEig_strictAnti hn hgt hx))

/-- Any conjugation-symmetric vanishing $\mathbb{Q}$-linear combination of at most 8 odd-order roots
of unity with zero total coefficient sum must lie entirely in $\mu_{105}$. -/
private lemma odd_vanishing_le8_symm_subset_mu105 {n : ℕ} (hn0 : 0 < n) (hodd : Odd n)
    {S : Finset ℂ} {coef : ℂ → ℚ} {γ₁ : ℂ}
    (hS_card_le : S.card ≤ 8)
    (hγ₁S : γ₁ ∈ S)
    (hS_roots : ∀ ω ∈ S, ω ^ n = 1)
    (hS_cnz : ∀ ω ∈ S, coef ω ≠ 0)
    (hS_sum : ∑ ω ∈ S, (coef ω : ℂ) * ω = 0)
    (hS_coef_sum : ∑ ω ∈ S, coef ω = 0)
    (hc_inv : ∀ ω : ℂ, coef ω⁻¹ = coef ω)
    (hS_inv : ∀ ω ∈ S, ω⁻¹ ∈ S) :
    ∀ ω ∈ S, ω ^ 105 = 1 := by
  classical
  have hγ₁ne : γ₁ ≠ 0 := by
    intro h0
    have := hS_roots γ₁ hγ₁S
    rw [h0, zero_pow (Nat.ne_of_gt hn0)] at this
    exact zero_ne_one this
  let C₁ : Finset ℂ := S.filter (fun ω => (ω * γ₁⁻¹) ^ 105 = 1)
  have hγ₁_in_C₁ : γ₁ ∈ C₁ := by
    rw [Finset.mem_filter]
    exact ⟨hγ₁S, by simp [mul_inv_cancel₀ hγ₁ne]⟩
  have hC₁_res := coset105_slice_vanishes hn0 hodd coef γ₁ S.card S le_rfl hS_card_le
    hS_roots hS_cnz hS_sum
  have hC₁_ge3 : 3 ≤ C₁.card := hC₁_res.2 ⟨γ₁, hγ₁_in_C₁⟩
  by_cases hC₁_eq : C₁ = S
  · -- Single coset class t = 1: C₁ = S is self-conjugate!
    intro ω hωS
    have hωC₁ : ω ∈ C₁ := hC₁_eq.symm ▸ hωS
    have hωinvC₁ : ω⁻¹ ∈ C₁ := hC₁_eq.symm ▸ hS_inv ω hωS
    have hω1 : (ω * γ₁⁻¹) ^ 105 = 1 := (Finset.mem_filter.mp hωC₁).2
    have hωinv1 : (ω⁻¹ * γ₁⁻¹) ^ 105 = 1 := (Finset.mem_filter.mp hωinvC₁).2
    have hωne : ω ≠ 0 := by
      intro h0
      have := hS_roots ω hωS
      rw [h0, zero_pow (Nat.ne_of_gt hn0)] at this
      exact zero_ne_one this
    have h210 : ω ^ 210 = 1 := by
      have hdiv : (ω * γ₁⁻¹) ^ 105 * ((ω⁻¹ * γ₁⁻¹) ^ 105)⁻¹ = 1 := by
        rw [hω1, hωinv1, inv_one, mul_one]
      have hsimp : (ω * γ₁⁻¹) ^ 105 * ((ω⁻¹ * γ₁⁻¹) ^ 105)⁻¹ = ω ^ 210 := by
        rw [← inv_pow, ← mul_pow]
        have : ω * γ₁⁻¹ * (ω⁻¹ * γ₁⁻¹)⁻¹ = ω ^ 2 := by
          field_simp [hωne, hγ₁ne]
        rw [this, ← pow_mul]
      exact hsimp ▸ hdiv
    exact pow_105_of_pow_210_of_odd hodd (hS_roots ω hωS) h210
  · -- t ≥ 2: pick γ₂ ∈ S \ C₁ and show contradiction!
    exfalso
    have hsub : C₁ ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, hC₁_eq⟩
    obtain ⟨γ₂, hγ₂S, hγ₂nC₁⟩ := Finset.exists_of_ssubset hsub
    let C₂ : Finset ℂ := S.filter (fun ω => (ω * γ₂⁻¹) ^ 105 = 1)
    have hγ₂ne : γ₂ ≠ 0 := by
      intro h0
      have := hS_roots γ₂ hγ₂S
      rw [h0, zero_pow (Nat.ne_of_gt hn0)] at this
      exact zero_ne_one this
    have hγ₂_in_C₂ : γ₂ ∈ C₂ := by
      rw [Finset.mem_filter]
      exact ⟨hγ₂S, by simp [mul_inv_cancel₀ hγ₂ne]⟩
    have hC₂_res := coset105_slice_vanishes hn0 hodd coef γ₂ S.card S le_rfl hS_card_le
      hS_roots hS_cnz hS_sum
    have hC₂_ge3 : 3 ≤ C₂.card := hC₂_res.2 ⟨γ₂, hγ₂_in_C₂⟩
    -- C₁ and C₂ are disjoint
    have hdisj12 : Disjoint C₁ C₂ := by
      rw [Finset.disjoint_left]
      intro ω hω1 hω2
      have h1 := (Finset.mem_filter.mp hω1).2
      have h2 := (Finset.mem_filter.mp hω2).2
      have hωne : ω ≠ 0 := by
        intro h0
        have := hS_roots ω (Finset.mem_filter.mp hω1).1
        rw [h0, zero_pow (Nat.ne_of_gt hn0)] at this
        exact zero_ne_one this
      apply hγ₂nC₁
      rw [Finset.mem_filter]
      refine ⟨hγ₂S, ?_⟩
      have hmul : γ₂ * γ₁⁻¹ = (ω * γ₁⁻¹) * (ω * γ₂⁻¹)⁻¹ := by
        field_simp [hωne, hγ₁ne, hγ₂ne]
      rw [hmul, mul_pow, inv_pow, h1, h2, inv_one, mul_one]
    -- Since |C₁| ≥ 3, |C₂| ≥ 3, |S| ≤ 8, NO third coset class can exist!
    have hunion12 : C₁ ∪ C₂ = S := by
      by_contra hne_u
      have hsub_u : C₁ ∪ C₂ ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S), hne_u⟩
      obtain ⟨γ₃, hγ₃S, hγ₃nu⟩ := Finset.exists_of_ssubset hsub_u
      let C₃ : Finset ℂ := S.filter (fun ω => (ω * γ₃⁻¹) ^ 105 = 1)
      have hγ₃ne : γ₃ ≠ 0 := by
        intro h0
        have := hS_roots γ₃ hγ₃S
        rw [h0, zero_pow (Nat.ne_of_gt hn0)] at this
        exact zero_ne_one this
      have hC₃_res := coset105_slice_vanishes hn0 hodd coef γ₃ S.card S le_rfl hS_card_le
        hS_roots hS_cnz hS_sum
      have hC₃_ge3 : 3 ≤ C₃.card := hC₃_res.2 ⟨γ₃, Finset.mem_filter.mpr ⟨hγ₃S, by simp [mul_inv_cancel₀ hγ₃ne]⟩⟩
      have hdisj_u3 : Disjoint (C₁ ∪ C₂) C₃ := by
        rw [Finset.disjoint_left]
        intro ω hωu hω3
        have h3 := (Finset.mem_filter.mp hω3).2
        have hωne : ω ≠ 0 := by
          intro h0
          have := hS_roots ω (Finset.mem_filter.mp hω3).1
          rw [h0, zero_pow (Nat.ne_of_gt hn0)] at this
          exact zero_ne_one this
        apply hγ₃nu
        rw [Finset.mem_union]
        rcases Finset.mem_union.mp hωu with hω1 | hω2
        · left
          rw [Finset.mem_filter]
          refine ⟨hγ₃S, ?_⟩
          have h1 := (Finset.mem_filter.mp hω1).2
          have hmul : γ₃ * γ₁⁻¹ = (ω * γ₁⁻¹) * (ω * γ₃⁻¹)⁻¹ := by field_simp [hωne, hγ₁ne, hγ₃ne]
          rw [hmul, mul_pow, inv_pow, h1, h3, inv_one, mul_one]
        · right
          rw [Finset.mem_filter]
          refine ⟨hγ₃S, ?_⟩
          have h2 := (Finset.mem_filter.mp hω2).2
          have hmul : γ₃ * γ₂⁻¹ = (ω * γ₂⁻¹) * (ω * γ₃⁻¹)⁻¹ := by field_simp [hωne, hγ₂ne, hγ₃ne]
          rw [hmul, mul_pow, inv_pow, h2, h3, inv_one, mul_one]
      have hcard9 : (C₁ ∪ C₂ ∪ C₃).card ≤ S.card :=
        Finset.card_le_card (Finset.union_subset (Finset.union_subset
          (Finset.filter_subset _ S) (Finset.filter_subset _ S)) (Finset.filter_subset _ S))
      rw [Finset.card_union_of_disjoint hdisj_u3, Finset.card_union_of_disjoint hdisj12] at hcard9
      omega
    -- Inversion maps C₁ strictly to C₂
    have hnot_self1 : ¬ (γ₁⁻¹ ∈ C₁) := by
      intro hinv1
      have hγ₁_105 : γ₁ ^ 105 = 1 := by
        have h1 := (Finset.mem_filter.mp hinv1).2
        have h210 : γ₁ ^ 210 = 1 := by
          have : (γ₁⁻¹ * γ₁⁻¹) ^ 105 = (γ₁ ^ 210)⁻¹ := by
            rw [← mul_inv, inv_pow, ← pow_two, ← pow_mul]
          rw [this] at h1
          exact inv_eq_one.mp h1
        exact pow_105_of_pow_210_of_odd hodd (hS_roots γ₁ hγ₁S) h210
      have hγ₂inv_mem : γ₂⁻¹ ∈ C₁ ∪ C₂ := hunion12.symm ▸ hS_inv γ₂ hγ₂S
      rcases Finset.mem_union.mp hγ₂inv_mem with h1 | h2
      · have h1' := (Finset.mem_filter.mp h1).2
        have hγ₂_105 : γ₂ ^ 105 = 1 := by
          rw [mul_pow, inv_pow, inv_pow, hγ₁_105, inv_one, mul_one] at h1'
          exact inv_eq_one.mp h1'
        apply hγ₂nC₁
        rw [Finset.mem_filter]
        exact ⟨hγ₂S, by rw [mul_pow, inv_pow, hγ₂_105, hγ₁_105, inv_one, mul_one]⟩
      · have h2' := (Finset.mem_filter.mp h2).2
        have h210 : γ₂ ^ 210 = 1 := by
          have : (γ₂⁻¹ * γ₂⁻¹) ^ 105 = (γ₂ ^ 210)⁻¹ := by
            rw [← mul_inv, inv_pow, ← pow_two, ← pow_mul]
          rw [this] at h2'
          exact inv_eq_one.mp h2'
        have hγ₂_105 := pow_105_of_pow_210_of_odd hodd (hS_roots γ₂ hγ₂S) h210
        apply hγ₂nC₁
        rw [Finset.mem_filter]
        exact ⟨hγ₂S, by rw [mul_pow, inv_pow, hγ₂_105, hγ₁_105, inv_one, mul_one]⟩
    have hγ₁inv_C₂ : γ₁⁻¹ ∈ C₂ := by
      have hmem : γ₁⁻¹ ∈ C₁ ∪ C₂ := hunion12.symm ▸ hS_inv γ₁ hγ₁S
      exact (Finset.mem_union.mp hmem).resolve_left hnot_self1
    have hinv_C1_C2 : C₁.image (·⁻¹) = C₂ := by
      ext ω
      constructor
      · intro hω
        rcases Finset.mem_image.mp hω with ⟨z, hzC₁, rfl⟩
        have hzS := (Finset.mem_filter.mp hzC₁).1
        have hz1 := (Finset.mem_filter.mp hzC₁).2
        have hg12 := (Finset.mem_filter.mp hγ₁inv_C₂).2
        rw [Finset.mem_filter]
        refine ⟨hS_inv z hzS, ?_⟩
        have hmul : z⁻¹ * γ₂⁻¹ = (z * γ₁⁻¹)⁻¹ * (γ₁⁻¹ * γ₂⁻¹) := by
          field_simp [hγ₁ne, hγ₂ne]
        rw [hmul, mul_pow, inv_pow, hz1, hg12, inv_one, one_mul]
      · intro hωC₂
        have hωS := (Finset.mem_filter.mp hωC₂).1
        have hω2 := (Finset.mem_filter.mp hωC₂).2
        have hg12 := (Finset.mem_filter.mp hγ₁inv_C₂).2
        refine Finset.mem_image.mpr ⟨ω⁻¹, ?_, inv_inv ω⟩
        rw [Finset.mem_filter]
        refine ⟨hS_inv ω hωS, ?_⟩
        have hωne : ω ≠ 0 := by
          intro h0
          have := hS_roots ω hωS
          rw [h0, zero_pow (Nat.ne_of_gt hn0)] at this
          exact zero_ne_one this
        have hmul : ω⁻¹ * γ₁⁻¹ = (ω * γ₂⁻¹)⁻¹ * (γ₁⁻¹ * γ₂⁻¹) := by
          field_simp [hωne, hγ₁ne, hγ₂ne]
        rw [hmul, mul_pow, inv_pow, hω2, hg12, inv_one, one_mul]
    have hcard_eq : C₁.card = C₂.card := by
      rw [← hinv_C1_C2, Finset.card_image_of_injective C₁ inv_injective]
    have hcard_sum : C₁.card + C₂.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj12, hunion12]
    have hC₁_le4 : C₁.card ≤ 4 := by omega
    have hC₁_min : ∀ T : Finset ℂ, T ⊂ C₁ → T.Nonempty → ∑ ω ∈ T, (coef ω : ℂ) * ω ≠ 0 := by
      intro T hTssub hTne hTsum
      let U' := C₁ \ T
      have hU'sum : ∑ ω ∈ U', (coef ω : ℂ) * ω = 0 := by
        have hadd : (∑ ω ∈ T, (coef ω : ℂ) * ω) + (∑ ω ∈ U', (coef ω : ℂ) * ω) =
            ∑ ω ∈ C₁, (coef ω : ℂ) * ω := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTssub.1]
        rw [hTsum, zero_add, hC₁_res.1] at hadd
        exact hadd
      have hU'ne : U'.Nonempty := Finset.sdiff_nonempty.mpr (fun h => hTssub.2 h)
      have hT3 : 3 ≤ T.card := card_ge_three_of_odd_vanishing hn0 hodd
        (fun ω hω => hS_roots ω ((Finset.filter_subset _ S) (hTssub.1 hω)))
        (fun ω hω => hS_cnz ω ((Finset.filter_subset _ S) (hTssub.1 hω))) hTsum hTne
      have hU3 : 3 ≤ U'.card := card_ge_three_of_odd_vanishing hn0 hodd
        (fun ω hω => hS_roots ω ((Finset.filter_subset _ S) (Finset.sdiff_subset hω)))
        (fun ω hω => hS_cnz ω ((Finset.filter_subset _ S) (Finset.sdiff_subset hω))) hU'sum hU'ne
      have haddc : T.card + U'.card = C₁.card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hTssub.1]
      omega
    have hratio3 : ∀ ω ∈ C₁, (ω * γ₁⁻¹) ^ 3 = 1 := fun ω hω =>
      mann_odd_ratio_3 hn0 hodd hC₁_le4
        (fun z hz => hS_roots z ((Finset.filter_subset _ S) hz))
        (fun z hz => hS_cnz z ((Finset.filter_subset _ S) hz))
        hC₁_res.1 hC₁_min ω hω γ₁ hγ₁_in_C₁
    let ζ₃ : ℂ := cycleZeta 3
    let μ3 : Finset ℂ := {γ₁, γ₁ * ζ₃, γ₁ * ζ₃ ^ 2}
    have hC₁_sub_μ3 : C₁ ⊆ μ3 := by
      intro ω hω
      have h3 := hratio3 ω hω
      have hprim3 : IsPrimitiveRoot ζ₃ 3 := cycleZeta_isPrimitiveRoot (by decide)
      obtain ⟨j, hjlt, hjeq⟩ := hprim3.eq_pow_of_pow_eq_one h3
      have hωeq : ω = γ₁ * ζ₃ ^ j := by
        rw [hjeq]
        field_simp [hγ₁ne]
      rw [hωeq]
      interval_cases j <;> simp [μ3]
    have hμ3_card : μ3.card ≤ 3 := by
      dsimp only [μ3]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ <|
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp)))
    have hC₁_eq3 : C₁.card = 3 := by
      have := Finset.card_le_card hC₁_sub_μ3
      omega
    have hC₁_eq_μ3 : C₁ = μ3 := Finset.eq_of_subset_of_card_le hC₁_sub_μ3 (by omega)
    have hC₁_coef_sum : ∑ ω ∈ C₁, coef ω = 0 := by
      have hsum_eq : ∑ ω ∈ C₂, coef ω = ∑ ω ∈ C₁, coef ω := by
        rw [← hinv_C1_C2, Finset.sum_image (fun x _ y _ h => inv_injective h)]
        refine Finset.sum_congr rfl fun ω _ => hc_inv ω
      have htot : (∑ ω ∈ C₁, coef ω) + (∑ ω ∈ C₂, coef ω) = 0 := by
        rw [← Finset.sum_union hdisj12, hunion12, hS_coef_sum]
      linarith
    have hζ₃_ne1 : ζ₃ ≠ 1 := (cycleZeta_isPrimitiveRoot (by decide : (3 : ℕ) ≠ 0)).ne_one (by decide)
    have hζ₃_ne2 : ζ₃ ^ 2 ≠ 1 := by
      intro h1
      have hdvd := (cycleZeta_isPrimitiveRoot (by decide : (3 : ℕ) ≠ 0)).dvd_of_pow_eq_one 2 h1
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
    have hζ₃_12 : ζ₃ ≠ ζ₃ ^ 2 := by
      intro h
      have hne : ζ₃ ≠ 0 := Complex.exp_ne_zero _
      have : ζ₃ * (1 - ζ₃) = 0 := by linear_combination h
      exact hζ₃_ne1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)).symm
    have hd12 : γ₁ ≠ γ₁ * ζ₃ := fun h =>
      hζ₃_ne1 (mul_left_cancel₀ hγ₁ne (by simpa [mul_one] using h.symm))
    have hd13 : γ₁ ≠ γ₁ * ζ₃ ^ 2 := fun h =>
      hζ₃_ne2 (mul_left_cancel₀ hγ₁ne (by simpa [mul_one] using h.symm))
    have hd23 : γ₁ * ζ₃ ≠ γ₁ * ζ₃ ^ 2 := fun h => hζ₃_12 (mul_left_cancel₀ hγ₁ne h)
    have hsum_μ3 : ∑ ω ∈ C₁, (coef ω : ℂ) * ω = 0 := hC₁_res.1
    rw [hC₁_eq_μ3] at hsum_μ3 hC₁_coef_sum
    have hm1 : γ₁ ∉ ({γ₁ * ζ₃, γ₁ * ζ₃ ^ 2} : Finset ℂ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hd12, hd13⟩
    have hm2 : γ₁ * ζ₃ ∉ ({γ₁ * ζ₃ ^ 2} : Finset ℂ) := by
      simp only [Finset.mem_singleton]; exact hd23
    dsimp only [μ3] at hsum_μ3 hC₁_coef_sum
    rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton] at hsum_μ3 hC₁_coef_sum
    let c0 := coef γ₁
    let c1 := coef (γ₁ * ζ₃)
    let c2 := coef (γ₁ * ζ₃ ^ 2)
    have hlin : (c0 : ℂ) + (c1 : ℂ) * ζ₃ + (c2 : ℂ) * ζ₃ ^ 2 = 0 := by
      have hfac : γ₁ * ((c0 : ℂ) + (c1 : ℂ) * ζ₃ + (c2 : ℂ) * ζ₃ ^ 2) = 0 := by
        linear_combination hsum_μ3
      exact (mul_eq_zero.mp hfac).resolve_left hγ₁ne
    have hgeom3 : 1 + ζ₃ + ζ₃ ^ 2 = 0 := by
      have hg := (cycleZeta_isPrimitiveRoot (by decide : (3 : ℕ) ≠ 0)).geom_sum_eq_zero (by decide)
      simpa [Finset.sum_range_succ] using hg
    have hlin2 : ((c0 - c2 : ℚ) : ℂ) + ((c1 - c2 : ℚ) : ℂ) * ζ₃ = 0 := by
      push_cast
      linear_combination hlin - (c2 : ℂ) * hgeom3
    have him : ζ₃.im ≠ 0 := by
      have hζ3_eq : ζ₃ = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ζ₃, cycleZeta]; congr 1; push_cast; ring
      rw [hζ3_eq, Complex.exp_mul_I]
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, add_zero, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      exact hpos.ne'
    have him_eq := congrArg Complex.im hlin2
    simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_im, Complex.ratCast_re,
      zero_mul, add_zero, zero_add, Complex.zero_im] at him_eq
    have hc12 : c1 = c2 := by
      have : ((c1 - c2 : ℚ) : ℝ) = 0 := (mul_eq_zero.mp him_eq).resolve_right him
      exact sub_eq_zero.mp (by exact_mod_cast this)
    have hc02 : c0 = c2 := by
      rw [hc12, sub_self, Rat.cast_zero, zero_mul, add_zero] at hlin2
      exact sub_eq_zero.mp (Rat.cast_eq_zero.mp hlin2)
    have hc2_zero : c2 = 0 := by
      have : c0 + (c1 + c2) = 0 := hC₁_coef_sum
      linarith
    have hγ₁_c0_zero : coef γ₁ = 0 := by
      show c0 = 0
      rw [hc02, hc2_zero]
    exact hS_cnz γ₁ hγ₁S hγ₁_c0_zero

/-- **No Parallel Cosine Differences for All Odd $n \ge 5$** (100% unconditional, zero exceptions!). -/
theorem no_parallel_cosine_diff_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n)
    {a b c d : ℕ} (hab : a < b) (hb : 2 * b < n) (hcd : c < d) (hd : 2 * d < n)
    {q : ℚ} (hq : q ≠ 0)
    (hrel : cycleEig n a - cycleEig n b = q * (cycleEig n c - cycleEig n d)) :
    a = c ∧ b = d := by
  classical
  have hn0 : 0 < n := by omega
  let ζ : ℂ := cycleZeta n
  have hζprim : IsPrimitiveRoot ζ n := cycleZeta_isPrimitiveRoot (by omega)
  have hζn : ζ ^ n = 1 := hζprim.pow_eq_one
  have hζne : ζ ≠ 0 := Complex.exp_ne_zero _
  -- Helper: ζ^x = ζ^y or ζ^x = (ζ^y)⁻¹ for 2*x < n, 2*y < n forces x = y
  have hroot_inj : ∀ x y : ℕ, 2 * x < n → 2 * y < n →
      (ζ ^ x = ζ ^ y ∨ ζ ^ x = (ζ ^ y)⁻¹) → x = y := by
    intro x y hx hy h
    apply cycleEig_inj_on_half hn0 (by omega) (by omega)
    apply Complex.ofReal_injective
    rw [cycleEig_eq_zeta_add_inv, cycleEig_eq_zeta_add_inv]
    rcases h with h1 | h2
    · rw [h1]
    · rw [h2, inv_inv, add_comm]
  have hinv_eq_self : ∀ x : ℕ, 2 * x < n → (ζ ^ x = (ζ ^ x)⁻¹ ↔ x = 0) := by
    intro x hx
    constructor
    · intro heq
      have h2x : ζ ^ (2 * x) = 1 := by
        have hmul : ζ ^ x * ζ ^ x = 1 := by
          conv_rhs => rw [← mul_inv_cancel₀ (pow_ne_zero x hζne)]
          rw [← heq]
        rwa [← pow_add, ← two_mul] at hmul
      have hdvd : n ∣ 2 * x := hζprim.dvd_of_pow_eq_one (2 * x) h2x
      have h0 : 2 * x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hx
      omega
    · rintro rfl; simp
  -- Coefficient function on ℂ for (θ_a - θ_b) - q(θ_c - θ_d)
  let termCoef (k : ℕ) (m : ℚ) (ω : ℂ) : ℚ :=
    (if ω = ζ ^ k then m else 0) + (if ω = (ζ ^ k)⁻¹ then m else 0)
  let coef : ℂ → ℚ := fun ω =>
    termCoef a 1 ω + termCoef b (-1) ω + termCoef c (-q) ω + termCoef d q ω
  let U : Finset ℂ :=
    {ζ ^ a, (ζ ^ a)⁻¹, ζ ^ b, (ζ ^ b)⁻¹, ζ ^ c, (ζ ^ c)⁻¹, ζ ^ d, (ζ ^ d)⁻¹}
  let S : Finset ℂ := U.filter (fun ω => coef ω ≠ 0)
  have hS_card_le : S.card ≤ 8 := by
    calc S.card ≤ U.card := Finset.card_filter_le _ _
      _ ≤ 8 := by
        dsimp only [U]
        exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ <|
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ <|
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ <|
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ <|
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ <|
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ <|
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ <|
          by simp)))))))
  -- Sum of termCoef k m ω * ω over U equals m * θ_k
  have hterm_sum : ∀ (k : ℕ) (m : ℚ), ζ ^ k ∈ U → (ζ ^ k)⁻¹ ∈ U →
      ∑ ω ∈ U, (termCoef k m ω : ℂ) * ω = (m : ℂ) * (cycleEig n k : ℂ) := by
    intro k m h1 h2
    simp only [termCoef, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    have s1 : ∑ ω ∈ U, ((if ω = ζ ^ k then m else 0 : ℚ) : ℂ) * ω = (m : ℂ) * ζ ^ k := by
      rw [Finset.sum_eq_single (ζ ^ k)]
      · simp
      · intro ω _ hne; simp [hne]
      · intro h; exact absurd h1 h
    have s2 : ∑ ω ∈ U, ((if ω = (ζ ^ k)⁻¹ then m else 0 : ℚ) : ℂ) * ω = (m : ℂ) * (ζ ^ k)⁻¹ := by
      rw [Finset.sum_eq_single (ζ ^ k)⁻¹]
      · simp
      · intro ω _ hne; simp [hne]
      · intro h; exact absurd h2 h
    rw [s1, s2, cycleEig_eq_zeta_add_inv]
    ring
  have hterm_coef_sum : ∀ (k : ℕ) (m : ℚ), ζ ^ k ∈ U → (ζ ^ k)⁻¹ ∈ U →
      ∑ ω ∈ U, termCoef k m ω = 2 * m := by
    intro k m h1 h2
    simp only [termCoef, Finset.sum_add_distrib]
    have s1 : ∑ ω ∈ U, (if ω = ζ ^ k then m else 0) = m := by
      rw [Finset.sum_eq_single (ζ ^ k)] <;> simp_all
    have s2 : ∑ ω ∈ U, (if ω = (ζ ^ k)⁻¹ then m else 0) = m := by
      rw [Finset.sum_eq_single (ζ ^ k)⁻¹] <;> simp_all
    rw [s1, s2]; ring
  have hU_mem_a1 : ζ ^ a ∈ U := by simp only [U, Finset.mem_insert, Finset.mem_singleton, true_or]
  have hU_mem_a2 : (ζ ^ a)⁻¹ ∈ U := by simp only [U, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hU_mem_b1 : ζ ^ b ∈ U := by simp only [U, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hU_mem_b2 : (ζ ^ b)⁻¹ ∈ U := by simp only [U, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hU_mem_c1 : ζ ^ c ∈ U := by simp only [U, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hU_mem_c2 : (ζ ^ c)⁻¹ ∈ U := by simp only [U, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hU_mem_d1 : ζ ^ d ∈ U := by simp only [U, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hU_mem_d2 : (ζ ^ d)⁻¹ ∈ U := by simp only [U, Finset.mem_insert, Finset.mem_singleton, or_true]
  have hS_sum : ∑ ω ∈ S, (coef ω : ℂ) * ω = 0 := by
    have hfilt : ∑ ω ∈ S, (coef ω : ℂ) * ω = ∑ ω ∈ U, (coef ω : ℂ) * ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · rfl
      · rw [not_not.mp h]; simp
    rw [hfilt]
    simp only [coef, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [hterm_sum a 1 hU_mem_a1 hU_mem_a2, hterm_sum b (-1) hU_mem_b1 hU_mem_b2,
      hterm_sum c (-q) hU_mem_c1 hU_mem_c2, hterm_sum d q hU_mem_d1 hU_mem_d2]
    have hrelC : (cycleEig n a : ℂ) - (cycleEig n b : ℂ) =
        (q : ℂ) * ((cycleEig n c : ℂ) - (cycleEig n d : ℂ)) := by exact_mod_cast hrel
    push_cast
    linear_combination hrelC
  have hS_coef_sum : ∑ ω ∈ S, coef ω = 0 := by
    have hfilt : ∑ ω ∈ S, coef ω = ∑ ω ∈ U, coef ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · rfl
      · exact (not_not.mp h).symm
    rw [hfilt]
    simp only [coef, Finset.sum_add_distrib]
    rw [hterm_coef_sum a 1 hU_mem_a1 hU_mem_a2, hterm_coef_sum b (-1) hU_mem_b1 hU_mem_b2,
      hterm_coef_sum c (-q) hU_mem_c1 hU_mem_c2, hterm_coef_sum d q hU_mem_d1 hU_mem_d2]
    ring
  have hS_roots : ∀ ω ∈ S, ω ^ n = 1 := by
    intro ω hω
    have hωU : ω ∈ U := (Finset.mem_filter.mp hω).1
    have hpow_k : ∀ k : ℕ, (ζ ^ k) ^ n = 1 := fun k => by
      rw [← pow_mul, mul_comm, pow_mul, hζn, one_pow]
    have hpow_ki : ∀ k : ℕ, ((ζ ^ k)⁻¹) ^ n = 1 := fun k => by
      rw [inv_pow, hpow_k, inv_one]
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hωU
    rcases hωU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpow_k a
    · exact hpow_ki a
    · exact hpow_k b
    · exact hpow_ki b
    · exact hpow_k c
    · exact hpow_ki c
    · exact hpow_k d
    · exact hpow_ki d
  have hS_cnz : ∀ ω ∈ S, coef ω ≠ 0 := fun ω hω => (Finset.mem_filter.mp hω).2
  -- coef(ω⁻¹) = coef(ω) and S is closed under inversion
  have hc_inv : ∀ ω : ℂ, coef ω⁻¹ = coef ω := by
    intro ω
    have htc : ∀ k m, termCoef k m ω⁻¹ = termCoef k m ω := by
      intro k m
      simp only [termCoef, inv_eq_iff_eq_inv]
      rw [add_comm]
      congr 1; simp
    simp only [coef, htc]
  have hS_inv : ∀ ω ∈ S, ω⁻¹ ∈ S := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨?_, by rw [hc_inv]; exact hω.2⟩
    have hωU := hω.1
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hωU ⊢
    rcases hωU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  -- Every x ∈ {a, b, c, d} satisfies ζ^x ∈ S (assuming ¬ (a = c ∧ b = d))
  by_contra hne_pair
  have hmem_of_ne : ∀ x : ℕ, 2 * x < n →
      x ∈ ({a, b, c, d} : Finset ℕ) → ζ ^ x ∈ S := by
    intro x hx hxmem
    have hval : coef (ζ ^ x) =
        (if x = 0 then 2 else 1) *
          ((if x = a then (1 : ℚ) else 0) + (if x = b then (-1 : ℚ) else 0) +
           (if x = c then (-q : ℚ) else 0) + (if x = d then q else 0)) := by
      have hterm_at : ∀ k m, 2 * k < n →
          termCoef k m (ζ ^ x) = (if x = 0 then 2 else 1) * (if x = k then m else 0) := by
        intro k m hk
        unfold termCoef
        by_cases hxk : x = k
        · subst hxk
          by_cases hx0 : x = 0
          · subst hx0; simp; ring
          · have hne : ζ ^ x ≠ (ζ ^ x)⁻¹ := fun h => hx0 ((hinv_eq_self x hx).mp h)
            simp [hx0, hne]
        · have h1 : ζ ^ x ≠ ζ ^ k := fun h => hxk (hroot_inj x k hx hk (Or.inl h))
          have h2 : ζ ^ x ≠ (ζ ^ k)⁻¹ := fun h => hxk (hroot_inj x k hx hk (Or.inr h))
          simp [hxk, h1, h2]
      dsimp only [coef]
      rw [hterm_at a 1 (by omega), hterm_at b (-1) hb, hterm_at c (-q) (by omega), hterm_at d q hd]
      ring
    have hxU : ζ ^ x ∈ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
      rcases hxmem with rfl | rfl | rfl | rfl <;>
        simp only [U, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    rw [Finset.mem_filter]
    refine ⟨hxU, ?_⟩
    rw [hval]
    have hfac_ne : (if x = 0 then (2 : ℚ) else 1) ≠ 0 := by split_ifs <;> norm_num
    refine mul_ne_zero hfac_ne ?_
    -- Show net multiplier is nonzero using a < b, c < d, ¬(a = c ∧ b = d), and hrel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
    intro hzero
    -- Check all 4 cases of x ∈ {a, b, c, d}
    have hab_ne : a ≠ b := Nat.ne_of_lt hab
    have hcd_ne : c ≠ d := Nat.ne_of_lt hcd
    -- In every case, hzero forces q = ±1 AND a collision among {a,b} and {c,d} yielding θ_u = θ_v
    by_cases ha_eq : x = a
    · rw [ha_eq] at hzero
      simp only [↓reduceIte, hab_ne] at hzero
      by_cases hac : a = c
      · have hbd : b ≠ d := fun h => hne_pair ⟨hac, h⟩
        have had_ne : a ≠ d := by omega
        simp only [hac, ↓reduceIte, hcd_ne] at hzero
        have hq1 : q = 1 := by linarith
        rw [hq1, Rat.cast_one, one_mul, hac] at hrel
        have htb : cycleEig n b = cycleEig n d := by linarith
        exact hbd (cycleEig_inj_on_half hn0 (by omega) (by omega) htb)
      · by_cases had : a = d
        · simp only [had, Ne.symm hcd_ne, ↓reduceIte] at hzero
          have hqn1 : q = -1 := by linarith
          rw [hqn1, Rat.cast_neg, Rat.cast_one, had] at hrel
          have hbc : b = c := cycleEig_inj_on_half hn0 (by omega) (by omega) (by linarith)
          omega
        · simp only [hac, had, ↓reduceIte] at hzero
          norm_num at hzero
    · by_cases hb_eq : x = b
      · rw [hb_eq] at hzero
        have hba_ne : b ≠ a := Ne.symm hab_ne
        simp only [hba_ne, ↓reduceIte] at hzero
        by_cases hbc : b = c
        · simp only [hbc, ↓reduceIte, hcd_ne] at hzero
          have hqn1 : q = -1 := by linarith
          rw [hqn1, Rat.cast_neg, Rat.cast_one, hbc] at hrel
          have had : a = d := cycleEig_inj_on_half hn0 (by omega) (by omega) (by linarith)
          omega
        · by_cases hbd : b = d
          · simp only [hbd, Ne.symm hcd_ne, ↓reduceIte] at hzero
            have hq1 : q = 1 := by linarith
            rw [hq1, Rat.cast_one, one_mul, hbd] at hrel
            have hac : a = c := cycleEig_inj_on_half hn0 (by omega) (by omega) (by linarith)
            exact hne_pair ⟨hac, hbd⟩
          · simp only [hbc, hbd, ↓reduceIte] at hzero
            norm_num at hzero
      · by_cases hc_eq : x = c
        · rw [hc_eq] at hzero
          have hca_ne : c ≠ a := fun h => ha_eq (hc_eq.trans h)
          have hcb_ne : c ≠ b := fun h => hb_eq (hc_eq.trans h)
          simp only [hca_ne, hcb_ne, ↓reduceIte, hcd_ne] at hzero
          exact hq (by linarith)
        · have hd_eq : x = d := ((hxmem.resolve_left ha_eq).resolve_left hb_eq).resolve_left hc_eq
          rw [hd_eq] at hzero
          have hda_ne : d ≠ a := fun h => ha_eq (hd_eq.trans h)
          have hdb_ne : d ≠ b := fun h => hb_eq (hd_eq.trans h)
          have hdc_ne : d ≠ c := Ne.symm hcd_ne
          simp only [hda_ne, hdb_ne, hdc_ne, ↓reduceIte] at hzero
          exact hq (by linarith)
  have haS : ζ ^ a ∈ S := hmem_of_ne a (by omega) (by simp)
  have hbS : ζ ^ b ∈ S := hmem_of_ne b hb (by simp)
  have hcS : ζ ^ c ∈ S := hmem_of_ne c (by omega) (by simp)
  have hdS : ζ ^ d ∈ S := hmem_of_ne d hd (by simp)
  -- Key claim: EVERY ω ∈ S satisfies ω ^ 105 = 1!
  have hall105 : ∀ ω ∈ S, ω ^ 105 = 1 :=
    odd_vanishing_le8_symm_subset_mu105 hn0 hodd hS_card_le haS hS_roots hS_cnz hS_sum
      hS_coef_sum hc_inv hS_inv
  -- Now ALL roots ζ^a, ζ^b, ζ^c, ζ^d satisfy ω^105 = 1! Reduce directly to Master Case n = 105!
  have hmap_to_105 : ∀ x : ℕ, 2 * x < n → ζ ^ x ∈ S →
      ∃ x' : ℕ, x' < 53 ∧ cycleEig n x = cycleEig 105 x' := by
    intro x hx hxS
    have h105 := hall105 (ζ ^ x) hxS
    have hprim105 : IsPrimitiveRoot (cycleZeta 105) 105 := cycleZeta_isPrimitiveRoot (by decide)
    obtain ⟨k, hklt, hkeq⟩ := hprim105.eq_pow_of_pow_eq_one h105
    by_cases hk53 : k < 53
    · refine ⟨k, hk53, ?_⟩
      apply Complex.ofReal_injective
      rw [cycleEig_eq_zeta_add_inv, cycleEig_eq_zeta_add_inv, ← hkeq]
    · refine ⟨105 - k, by omega, ?_⟩
      apply Complex.ofReal_injective
      rw [cycleEig_eq_zeta_add_inv, cycleEig_eq_zeta_add_inv, ← hkeq]
      have hpow_inv : cycleZeta 105 ^ (105 - k) = (cycleZeta 105 ^ k)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_add, Nat.sub_add_cancel (by omega), hprim105.pow_eq_one]
      rw [hpow_inv, inv_inv, add_comm]
  obtain ⟨a', ha'53, ha'eq⟩ := hmap_to_105 a (by omega) haS
  obtain ⟨b', hb'53, hb'eq⟩ := hmap_to_105 b hb hbS
  obtain ⟨c', hc'53, hc'eq⟩ := hmap_to_105 c (by omega) hcS
  obtain ⟨d', hd'53, hd'eq⟩ := hmap_to_105 d hd hdS
  -- Order pairs (a', b') and (c', d') cleanly via sign of q
  have hab'_ne : a' ≠ b' := by
    intro h
    have : cycleEig n a = cycleEig n b := by rw [ha'eq, hb'eq, h]
    exact (Nat.ne_of_lt hab) (cycleEig_inj_on_half hn0 (by omega) (by omega) this)
  have hcd'_ne : c' ≠ d' := by
    intro h
    have : cycleEig n c = cycleEig n d := by rw [hc'eq, hd'eq, h]
    exact (Nat.ne_of_lt hcd) (cycleEig_inj_on_half hn0 (by omega) (by omega) this)
  rw [ha'eq, hb'eq, hc'eq, hd'eq] at hrel
  -- Sort (a', b') and (c', d')
  have hord_ab : (a' < b' ∨ b' < a') := lt_or_gt_of_ne hab'_ne
  have hord_cd : (c' < d' ∨ d' < c') := lt_or_gt_of_ne hcd'_ne
  -- In any ordering, no_parallel_cosine_diff_105 forces {a', b'} = {c', d'}, hence {a, b} = {c, d}!
  have hset_eq : (a' = c' ∧ b' = d') ∨ (a' = d' ∧ b' = c') := by
    rcases hord_ab with hab' | hba'
    · rcases hord_cd with hcd' | hdc'
      · left; exact no_parallel_cosine_diff_105 hab' hb'53 hcd' hd'53 hq hrel
      · right
        have hrel' : cycleEig 105 a' - cycleEig 105 b' =
            ((-q : ℚ) : ℝ) * (cycleEig 105 d' - cycleEig 105 c') := by
          push_cast; linarith
        exact no_parallel_cosine_diff_105 hab' hb'53 hdc' hc'53 (neg_ne_zero.mpr hq) hrel'
    · rcases hord_cd with hcd' | hdc'
      · right
        have hrel' : cycleEig 105 b' - cycleEig 105 a' =
            ((-q : ℚ) : ℝ) * (cycleEig 105 c' - cycleEig 105 d') := by
          push_cast; linarith
        have ⟨h1, h2⟩ := no_parallel_cosine_diff_105 hba' ha'53 hcd' hd'53 (neg_ne_zero.mpr hq) hrel'
        exact ⟨h2, h1⟩
      · left
        have hrel' : cycleEig 105 b' - cycleEig 105 a' =
            (q : ℝ) * (cycleEig 105 d' - cycleEig 105 c') := by linarith
        have ⟨h1, h2⟩ := no_parallel_cosine_diff_105 hba' ha'53 hdc' hc'53 hq hrel'
        exact ⟨h2, h1⟩
  rcases hset_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hac : a = c := cycleEig_inj_on_half hn0 (by omega) (by omega) (by rw [ha'eq, hc'eq, h1])
    have hbd : b = d := cycleEig_inj_on_half hn0 (by omega) (by omega) (by rw [hb'eq, hd'eq, h2])
    exact hne_pair ⟨hac, hbd⟩
  · have had : a = d := cycleEig_inj_on_half hn0 (by omega) (by omega) (by rw [ha'eq, hd'eq, h1])
    have hbc : b = c := cycleEig_inj_on_half hn0 (by omega) (by omega) (by rw [hb'eq, hc'eq, h2])
    omega

end CycleUniformMixing
