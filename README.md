# Instantaneous Uniform Mixing on Cycle Graphs: Unconditional Exclusion of Even Cycles and Complete Characterization Under Schanuel's Conjecture

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0%20%2B%20Mathlib4-blue)](lean-toolchain)
[![Audit](https://img.shields.io/badge/Audit-9%2F9%20Pure%20Kernel%20(0%20sorry)-brightgreen)](Audit.lean)
[![Comparator](https://img.shields.io/badge/Palomar%20Comparator-9%2F9%20nanoda%20%2B%20Lean-teal)](comparator.json)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25246709.svg)](https://doi.org/10.5281/zenodo.25246709)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

**Author:** Zhaoting Ye (Independent Researcher, ORCID [`0009-0006-8457-0482`](https://orcid.org/0009-0006-8457-0482))  
**Repository:** [`https://github.com/LingyeNBird/cycle-quantum-walk-uniform-mixing`](https://github.com/LingyeNBird/cycle-quantum-walk-uniform-mixing)  
**Zenodo Archive:** Concept DOI [`10.5281/zenodo.25246709`](https://doi.org/10.5281/zenodo.25246709) (`v1.0`: [`10.5281/zenodo.25246710`](https://doi.org/10.5281/zenodo.25246710))  
**Companion Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex))  
**Target Problem:** [Open Quantum Problem `[A36]`](https://openquantumproblems.com/p/A36) — Ahmadi–Belk–Tamon–Wendler (2003) Conjecture

This repository provides a self-contained, Mathlib4-only **Lean 4.36.0** native `module` formalization (`CycleUniformMixing`, **8 core modules**, **7,720 core lines**, **7,944 total Lean lines** across 12 files; core library, `Challenge.lean`, and `Solution.lean` frozen at commit `8f14b94`), dual-kernel **Palomar Comparator** verification (**9 / 9** exported headline theorems in [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) with `nanoda` enabled via [`comparator.json`](comparator.json)), pure-kernel axiom auditing in [`Audit.lean`](Audit.lean) using only `[propext, Classical.choice, Quot.sound]` (zero `sorry` outside `Challenge.lean`, zero `admit`, zero `native_decide`, zero custom `axiom`), the complete academic manuscript [`paper/main.pdf`](paper/main.pdf), and a zero-Lean-dependency static cross-reference verifier [`scripts/verify_paper_lean_refs.py`](scripts/verify_paper_lean_refs.py).

> **Strict Unconditional vs. Conditional Boundary & Scope Notes:**
> 1. **6 / 9 Exported Theorems Are 100% Unconditional** (zero transcendence conjectures, zero external assumptions): existence of instantaneous uniform mixing for $C_3$ and $C_4$ (witnessed in [`SmallCases.lean`](CycleUniformMixing/SmallCases.lean) at $\tau = 2\pi/9 > 0$ and $\tau = \pi/4 > 0$), a self-contained derivative-free formalization of the **Gelfond–Schneider theorem**, complete unconditional exclusion of **all even cycles $C_{2m}$ ($m \ge 3$)**, a self-contained formalization of **Mann's (1965) Theorem 1**, and unconditional absence of nontrivial $\mathbb{Q}$-parallel cosine differences $\theta_a - \theta_b = q(\theta_c - \theta_d)$ ($a < b$, $2b < n$, $c < d$, $2d < n$, $q \in \mathbb{Q}^\times$) for **all odd $n \ge 5$** (including all non-squarefree odd $n$, via $\mu_{105}$-cosets and a pure-kernel $\mathbb{F}_{211}^3$ depth-6 binary bucket-trie certificate).
> 2. **3 / 9 Exported Theorems Are Explicitly Conditional on `SchanuelConjecture`** (passed as an ordinary `Prop` parameter `hSchanuel : SchanuelConjecture`, with zero custom `axiom`): exclusion of all odd cycles $C_n$ ($n \ge 5$ odd), exclusion of all cycles $C_n$ ($n \ge 5$), and the complete characterization $\mathrm{HasUniformMixing}(n) \iff n = 3 \lor n = 4$ ($n \ge 3$).
> 3. **Definitional Alignment with `openai/math`:** [`Audit.lean`](Audit.lean) verifies by `rfl` the unfolded Lean type of `CycleUniformMixing.Challenge.SchanuelConjecture`, which matches verbatim `OAI.NumberTheory.Transcendence.schanuel` in `openai/math` (`lean/ComparatorChallenges/Schanuel.lean`, commit `d8a83e95f2784780115951f4e26343f0de305676`, SHA-256 `8c13d781e51f1052637a8c7a3eacef8adbdd811e61fa0444917916dd98484be3`). This repository is a completely self-contained Mathlib4-only conditional reduction package with **zero import dependency** on `openai/math` (in `Audit.lean` or elsewhere) and makes **no independent claim** to prove Schanuel's conjecture unconditionally. Combining our conditional theorems with the claimed proof of Schanuel's conjecture in `openai/math` (which has not yet undergone traditional mathematical peer review) would instantiate an unconditional corollary.
> 4. **Exclusion of Mullin's Companion Question:** Open Quantum Problem `[A36]` also mentions Mullin's question (Coutinho–Guo 2024, Open Problem 3.1), asking whether every graph admitting instantaneous uniform mixing at time $\tau$ has transition matrix $U(\tau) = \exp(i\tau A)$ whose eigenvalues are roots of unity. This work resolves **solely** the Ahmadi–Belk–Tamon–Wendler cycle-graph conjecture and explicitly does **not** address Mullin's question on general or integral graphs (where adjacency eigenvalue $\mathbb{Q}$-rank $r = 1$ renders Schanuel's bound trivial).
> 5. **Formal Interface Quantifiers:** `HasUniformMixing n` is stated as `∃ τ : ℝ, ∀ u v : Fin n, ‖cycleWalk n τ u v‖ ^ 2 = 1 / n` with $U_n(\tau) = \exp(i\tau A_n)$. For $n \ge 2$, `uniformMixing_time_ne_zero` proves $\tau \neq 0$, and real symmetry of $A_n$ gives $U_n(-\tau) = e^{-i\tau A_n} = \overline{U_n(\tau)}$, so `∃ τ : ℝ` is mathematically equivalent to `∃ τ > 0` (and to $e^{-i\tau A_n}$). In `Challenge.lean`, `hasUniformMixing_three` and `hasUniformMixing_four` export the existential statements `HasUniformMixing 3` and `HasUniformMixing 4` (witnessed in `SmallCases.lean` at $\tau = 2\pi/9 > 0$ and $\tau = \pi/4 > 0$). The matrix `cycleAdj n` represents the simple $2$-regular cycle $C_n$ strictly for $n \ge 3$, matching the explicit $3 \le n$, $3 \le m$, and $5 \le n$ prerequisites on all exported theorems.

---

## Headline Verified Theorems (`CycleUniformMixing.Challenge.*`, 9 / 9 Compared)

### Unconditional Theorems (6 / 9 — Zero Schanuel Hypothesis)

| # | Exported Declaration (`CycleUniformMixing.Challenge.*`) | Prerequisites | Headline Statement | Source Module |
| :-: | :--- | :--- | :--- | :--- |
| 1 | `CycleUniformMixing.Challenge.hasUniformMixing_three` | — | $C_3$ admits instantaneous uniform mixing (witnessed at $\tau = 2\pi/9 > 0$). | [`SmallCases.lean`](CycleUniformMixing/SmallCases.lean) |
| 2 | `CycleUniformMixing.Challenge.hasUniformMixing_four` | — | $C_4$ admits instantaneous uniform mixing (witnessed at $\tau = \pi/4 > 0$). | [`SmallCases.lean`](CycleUniformMixing/SmallCases.lean) |
| 3 | `CycleUniformMixing.Challenge.gelfond_schneider` | $z \neq 0$, $\beta \in \overline{\mathbb{Q}} \setminus \mathbb{Q}$ | Self-contained, derivative-free Gelfond–Schneider theorem: $e^z$ and $e^{\beta z}$ cannot both be algebraic over $\mathbb{Q}$. | [`GelfondSchneider.lean`](CycleUniformMixing/GelfondSchneider.lean) |
| 4 | `CycleUniformMixing.Challenge.no_uniform_mixing_even_cycle` | $m \ge 3$ | $\neg\,\mathrm{HasUniformMixing}(2m)$ for every even cycle $C_{2m}$ ($m \ge 3$). | [`EvenCycles.lean`](CycleUniformMixing/EvenCycles.lean) |
| 5 | `CycleUniformMixing.Challenge.mann_theorem` | $N > 0$, $1 \in S \subseteq \mu_N$, subsum-minimal vanishing $\mathbb{Q}$-sum | Self-contained Mann (1965) Theorem 1: $\exists\, M > 0$ with $M \mid N$, $\omega^M = 1$ on $S$, $M$ squarefree, and every prime $p \mid M$ satisfying $p \le \lvert S \rvert$. | [`MannTheorem.lean`](CycleUniformMixing/MannTheorem.lean) |
| 6 | `CycleUniformMixing.Challenge.no_parallel_cosine_diff_odd` | $n \ge 5$ odd, $a < b$, $2b < n$, $c < d$, $2d < n$, $q \in \mathbb{Q}^\times$ | $\theta_a - \theta_b = q(\theta_c - \theta_d) \implies a = c \land b = d$ (all odd $n \ge 5$, including non-squarefree odd $n$, via $\mu_{105}$-cosets and $\mathbb{F}_{211}^3$ depth-6 bucket trie). | [`ParallelCosine.lean`](CycleUniformMixing/ParallelCosine.lean) |

### Conditional Theorems Under `SchanuelConjecture` (3 / 9 — Explicit `Prop` Parameter, Zero Custom Axioms)

| # | Exported Declaration (`CycleUniformMixing.Challenge.*`) | Prerequisites | Headline Statement | Source Module |
| :-: | :--- | :--- | :--- | :--- |
| 7 | `CycleUniformMixing.Challenge.no_uniform_mixing_odd_cycle_of_schanuel` | `hSchanuel : SchanuelConjecture`, $n \ge 5$ odd | $\neg\,\mathrm{HasUniformMixing}(n)$ for every odd cycle $C_n$ ($n \ge 5$ odd). | [`SchanuelOstrowski.lean`](CycleUniformMixing/SchanuelOstrowski.lean) |
| 8 | `CycleUniformMixing.Challenge.no_uniform_mixing_cycle_of_schanuel` | `hSchanuel : SchanuelConjecture`, $n \ge 5$ | $\neg\,\mathrm{HasUniformMixing}(n)$ for every cycle $C_n$ ($n \ge 5$). | [`Main.lean`](CycleUniformMixing/Main.lean) |
| 9 | `CycleUniformMixing.Challenge.uniform_mixing_cycle_iff` | `hSchanuel : SchanuelConjecture`, $n \ge 3$ | Complete characterization: $\mathrm{HasUniformMixing}(n) \iff n = 3 \lor n = 4$. | [`Main.lean`](CycleUniformMixing/Main.lean) |

---

## Module and Line-Count Inventory (Core Library, `Challenge.lean`, and `Solution.lean` Frozen at Commit `8f14b94`)

| File | Lines | Exported (`Challenge.lean`) | Mathematical Role |
| :--- | ---: | :---: | :--- |
| [`CycleUniformMixing/Basic.lean`](CycleUniformMixing/Basic.lean) | 689 | — | `cycleAdj`, `cycleWalk`, `HasUniformMixing`, `SchanuelConjecture`, DFT diagonalization, autocorrelation equivalence |
| [`CycleUniformMixing/SmallCases.lean`](CycleUniformMixing/SmallCases.lean) | 180 | 2 | Unconditional positive witnesses for $C_3$ ($\tau = 2\pi/9$) and $C_4$ ($\tau = \pi/4$) |
| [`CycleUniformMixing/GelfondSchneider.lean`](CycleUniformMixing/GelfondSchneider.lean) | 1,949 | 1 | Self-contained, derivative-free Gelfond–Schneider theorem |
| [`CycleUniformMixing/EvenCycles.lean`](CycleUniformMixing/EvenCycles.lean) | 532 | 1 | Unconditional exclusion of all even cycles $C_{2m}$ ($m \ge 3$) |
| [`CycleUniformMixing/MannTheorem.lean`](CycleUniformMixing/MannTheorem.lean) | 822 | 1 | Self-contained Mann (1965) Theorem 1 and odd-order $\mu_{105}, \mu_3$ ratio corollaries |
| [`CycleUniformMixing/ParallelCosine.lean`](CycleUniformMixing/ParallelCosine.lean) | 1,502 | 1 | All odd $n \ge 5$ via $\mu_{105}$-coset partition + pure-kernel $\mathbb{F}_{211}^3$ depth-6 binary bucket trie (64 buckets, 1,378 pairs, zero `native_decide`) |
| [`CycleUniformMixing/SchanuelOstrowski.lean`](CycleUniformMixing/SchanuelOstrowski.lean) | 1,993 | 1 | Explicit $\mathbb{Z}$-basis $\mu_a = \theta_1^a$, Schanuel UFD principal kernel, lexicographic Ostrowski weight, $\mathbb{Z}/n\mathbb{Z}$ extremum contradiction |
| [`CycleUniformMixing/Main.lean`](CycleUniformMixing/Main.lean) | 53 | 2 | Assembles all $n \ge 5$ exclusion and complete $n \ge 3$ characterization |
| **Core library subtotal (8 modules)** | **7,720** | **9** | Acyclic native Lean 4.36 `module` DAG |
| [`CycleUniformMixing.lean`](CycleUniformMixing.lean) | 10 | — | Root umbrella public import |
| [`Challenge.lean`](Challenge.lean) | 97 | (9) | Pure Mathlib4 Palomar statement surface (zero internal imports) |
| [`Solution.lean`](Solution.lean) | 93 | (9) | Verbatim mirror of `Challenge.lean` discharging all 9 theorems via private import |
| [`Audit.lean`](Audit.lean) | 24 | (9) | `#print axioms` audit on all 9 exported theorems + `rfl` unfolded-type check for `SchanuelConjecture` |
| **Total (12 Lean files)** | **7,944** | **9** | Zero `sorry` outside `Challenge.lean`, zero `native_decide`, zero custom axioms |

Additional repository files:
- [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf): complete 15-page academic manuscript.
- [`docs/proof_blueprint.md`](docs/proof_blueprint.md): detailed mathematical proof blueprint.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`.zenodo.json`](.zenodo.json), [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE): Palomar & archival metadata.
- [`scripts/verify_paper_lean_refs.py`](scripts/verify_paper_lean_refs.py) & [`.github/workflows/hygiene_ci.yml`](.github/workflows/hygiene_ci.yml): zero-Lean static cross-reference and hygiene CI.

---

## Reproducible Verification

### 1. Lean 4 Build, Axiom Audit, and Dual-Kernel Palomar Comparator

Verified on an 8-core, 50 GiB RAM Linux VM with Lean `v4.36.0` + Mathlib4 `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```bash
# Full native module build (7,319 build jobs, 0 errors)
lake build CycleUniformMixing Challenge Solution

# Verify all 9/9 exported theorems depend solely on [propext, Classical.choice, Quot.sound]
# and verify the unfolded Lean type of SchanuelConjecture by rfl
lake env lean Audit.lean

# Dual-kernel Palomar Comparator verification (nanoda + Lean default kernel, 9/9 theorems, ~201s)
lake env lake comparator --inadvisably-no-sandbox
```

Expected Comparator verdict: `nanoda kernel accepts the solution`, `Lean default kernel accepts the solution`, and `Your solution is okay!`.

### 2. Zero-Lean Static Cross-Reference & Hygiene Audit (Local / CI)

```bash
python3 scripts/verify_paper_lean_refs.py
```

Checks 9/9 synchronization across `Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, `README.md`, and `paper/main.tex`; pure-kernel hygiene (zero forbidden keywords across all 12 Lean files); resolution of every `\leanid{...}`, `\leanmod{...}`, and qualified `CycleUniformMixing.*` reference in `paper/main.tex`; valid YAML/JSON parsing with balanced delimiters; exact Lean line-count consistency; and zero dead links to gitignored local reference directories.

### 3. Recompiling the Manuscript

```bash
(cd paper && tectonic main.tex)
```

---

## Authorship & AI Transparency Statement

**Zhaoting Ye** (Independent Researcher, ORCID `0009-0006-8457-0482`) is the sole author of this work and bears full responsibility for problem selection, research direction, scientific review, and all academic claims. In full transparency, AI assistants (**Gemini 4 Neon**) were used under the author's direction for mathematical derivation structuring, Lean 4 formalization, static verification scripts, manuscript drafting, and pre-submission cross-checking. The mathematical correctness of all 9 formalized headline theorems is independently guaranteed by the deterministic Lean 4 type-checking kernel and the independent `nanoda` kernel under Palomar Comparator using standard foundational axioms only.
