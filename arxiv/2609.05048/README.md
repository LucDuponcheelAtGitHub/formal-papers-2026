# Kolmogorov's 0-1 Law as False-Truth Law (`arXiv:2609.05048v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. Deshpande, *Kolmogorov's 0-1 law as false-truth law*, *Sankhya* (2026), DOI [`10.1007/s13171-026-00445-w`](https://doi.org/10.1007/s13171-026-00445-w), [`arXiv:2609.05048v1`](https://arxiv.org/abs/2609.05048) (submitted 2026-09-04, updated 2026-09-07).

## Formalization Notes

Source inspected: A. Deshpande, *Kolmogorov's 0-1 law as false-truth law*, *Sankhya* (2026), DOI `10.1007/s13171-026-00445-w`, `arXiv:2609.05048v1` (submitted 2026-09-04, updated 2026-09-07). Only the compiled body before `\end{document}` was evaluated.

---

### 1. Statement Discrepancy: Lemma 2 & Remark (Section 3)

#### Source text

- **Lemma 2 (Section 3, `K0-1Sankhya.tex:135-146`)**: *"Let the standing assumption hold true. Then for events $A,B,C \in \mathcal{F}$, $R$ will contain $\{(A,B),(B,C),(A,C)\}$. Thus $ARB, BRC$ implies $ARC$, i.e. independence relation $R$ is transitive."*
- **Remark (Section 3, `K0-1Sankhya.tex:147-148`)**: *"We note here that $R$ is not transitive if the assumption of independence between all events $A,B$ and $C$ is dropped. A popular example to cite is that if $A=C$ and $ARB$ and $BRC$ holds, then $ARC$ does not hold in general. This example illustrates the need of the standing assumption."*

#### Note

Mutually independent triples `(A, B, C)` indeed contribute `(A, B)`, `(B, C)`, and `(A, C)` to `R = indepEventSet μ` (`Papers.arxiv_2609_05048.indepEventSet_pairs_of_three_indep` and `Papers.arxiv_2609_05048.indepEventRel_of_isFiniteChoiceIndep`), but that containment does not imply binary transitivity of `R`:

1. **Failure even under the Standing Assumption (`K0-1Sankhya.tex:122`)**: On the sequence `Set.range fairCoinEvent` of mutually independent fair coin tosses (`Papers.arxiv_2609_05048.isFiniteChoiceIndep_fairCoinEvent`), `A = fairCoinEvent 0` and `B = fairCoinEvent 1` satisfy `R A B` and `R B A`, yet `¬ (R A A)` because `μ A = 1/2 ≠ 1/4 = μ A * μ A`. In general, `R` is transitive on `Set.range A` for a mutually independent family `A : ι → Set Ω` (`Nontrivial ι`) if and only if every `A i` has probability `0` or `1` (`Papers.arxiv_2609_05048.transitive_on_range_indepEventRel_iff`).
2. **Global characterization across all measurable events**: On any probability space `(Ω, μ)`, `IsTrans (Set Ω) (indepEventRel μ)` holds if and only if every measurable set has probability `0` or `1` (`Papers.arxiv_2609_05048.transitive_indepEventRel_iff`).
3. **Failure across pairwise distinct triples**: On the ambient `σ`-algebra, transitivity of `R` also fails for triples `(A, B, C)` with `A ≠ B`, `B ≠ C`, and `A ≠ C` (both on the two-coin space and on the infinite coin space, taking `C = Aᶜ`).

#### Lean counterexamples and repairs

- Counterexamples (`Papers.arxiv_2609_05048.BernoulliWitnesses`):
  - `Papers.arxiv_2609_05048.not_transitive_on_range_indepEventRel_fairCoinPi`
  - `Papers.arxiv_2609_05048.not_isTrans_indepEventRel_fairCoinPi`
  - `Papers.arxiv_2609_05048.exists_distinct_triple_indepEventRel_fairCoinPi` (`A = fairCoinEvent 0`, `B = fairCoinEvent 1`, `C = (fairCoinEvent 0)ᶜ`)
  - `Papers.arxiv_2609_05048.not_isTrans_indepEventRel_twoCoin`
  - `Papers.arxiv_2609_05048.exists_distinct_triple_indepEventRel_twoCoin` (`A = firstCoinTrue`, `B = secondCoinTrue`, `C = firstCoinFalse`)
- Sharp positive statements (`Papers.arxiv_2609_05048.BracketClasses`):
  - `Papers.arxiv_2609_05048.indepEventSet_pairs_of_three_indep` & `Papers.arxiv_2609_05048.indepEventRel_of_isFiniteChoiceIndep`
  - `Papers.arxiv_2609_05048.transitive_indepEventRel_iff`
  - `Papers.arxiv_2609_05048.transitive_on_range_indepEventRel_iff`
  - `Papers.arxiv_2609_05048.forall_measure_zero_or_one_of_pairwise_distinct_indepEventRel`

---

### 2. Proof Discrepancy: Bracket-Class Deduction of Theorem 1 (Section 3)

#### Source text

- **Proof of Theorem 1 (Section 3, `K0-1Sankhya.tex:184-187`)**: Starting from `A ∈ τ` and `B_n ∈ σ(A_1, ..., A_n)` with `B_n R A`, invokes Lemma 1, Lemma 2, and Theorem 2 to deduce `"[A] = [B_n] for any n ≥ 1. Therefore [A] = {∅, Ω, A, A^c} must be true, where A^c is complement of A."`

#### Note

Under the hypotheses of Kolmogorov's 0-1 law on a probability space containing events of probability strictly between `0` and `1`:

1. **`[A] = [B_n]` fails**: Since `indepEventRel μ` is not transitive whenever non-`{0, 1}` measurable events exist, Theorem 2 does not apply to `indepEventRel μ`. Although every prefix event `B_n ∈ σ(A₀, ..., Aₘ)` satisfies `indepEventRel μ B_n A` for every tail event `A ∈ eventTailField A n` (`Papers.arxiv_2609_05048.indepEventRel_mem_prefix_eventTailField`), `[A]` contains all measurable events (`B_n ∈ [A]` and `A ∈ [A]`), whereas `[B_n]` need not even contain `B_n` itself when `μ B_n ∉ {0, 1}`.
2. **`[A] = {∅, Ω, A, Aᶜ}` fails for every tail event**: Because any tail event `E ∈ eventTailField A n` has probability `0` or `1`, `E` is `indepEventRel`-related to every measurable set `S`, so `eventBracketClass (indepEventRel μ) E = {S | MeasurableSet S}` (`Papers.arxiv_2609_05048.eventBracketClass_indepEventRel_eq_measurable_of_eventTailField`). Whenever a measurable event of probability not in `{0, 1}` exists (for instance `fairCoinEvent 0` with measure `1/2`), it belongs to `[E]` and lies outside `{∅, Set.univ, E, Eᶜ}` (every member of which has measure `0` or `1`).

#### Lean counterexamples and repairs

- Counterexamples (`Papers.arxiv_2609_05048.BernoulliWitnesses`):
  - `Papers.arxiv_2609_05048.exists_tail_and_prefix_indep_bracketClass_ne` (with non-trivial measure-`1` tail event `tailInfTrueEvent = Filter.limsup fairCoinEvent atTop` and prefix event `fairCoinEvent 0 ∈ σ(fairCoinEvent 0)`)
  - `Papers.arxiv_2609_05048.forall_tail_eventBracketClass_eq_measurable`
  - `Papers.arxiv_2609_05048.forall_tail_eventBracketClass_ne_four_set` (holding for every `E ∈ eventTailField fairCoinEvent n`)
- Formal proof of Theorem 1 (`Papers.arxiv_2609_05048.TailEvents`):
  - Proved directly under standard Lean axioms via Mathlib's `limsup` 0-1 theorem in `Papers.arxiv_2609_05048.measure_eq_zero_or_one_of_measurableSet_eventTailField` and `Papers.arxiv_2609_05048.measureReal_eq_zero_or_one_of_measurableSet_eventTailField`.

## Source & Attribution

- **Title**: *Kolmogorov's 0-1 law as false-truth law*
- **Author(s)**: A. Deshpande
- **Copyright**: Copyright © 2026 A. Deshpande (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05048 (`arXiv:2609.05048v1`, submitted 2026-09-04, updated 2026-09-07); DOI: https://doi.org/10.1007/s13171-026-00445-w
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes every valid mathematical definition, lemma, and theorem compiled in Sections 1 and 3 of `arXiv:2609.05048v1` (Eq. (1), Definition 1.1, Theorem 1, Definition 3.1, Lemma 1, Definition 3.2, Lemma 3, and Theorem 2), together with the valid pairwise-independence conclusion and sharp transitivity characterizations for Lemma 2 (`K0-1Sankhya.tex:135-148`) and explicit Bernoulli counterexamples refuting the false transitivity and bracket-class claims (`## Formalization Notes`). Historical/expository remarks in Section 2 contain no standalone formal theorems.
- **Proof boundary for Kolmogorov's 0-1 law (Theorem 1, `K0-1Sankhya.tex:114-117`)**: The theorem statement itself is formalized faithfully (`Papers.arxiv_2609_05048.measure_eq_zero_or_one_of_measurableSet_eventTailField`) and proved via Mathlib's measure-theoretic tail `limsup` 0-1 theorem (`ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop`). The bracket-class proof argument attempted in Section 3 (`K0-1Sankhya.tex:184-187`) contains mathematical discrepancies documented in `## Formalization Notes` and refuted by explicit Bernoulli counterexamples in `Papers.arxiv_2609_05048.BernoulliWitnesses`.

## Module Structure

| Module | Contents | Source Correspondence |
|:--- |:--- |:--- |
| `Papers.arxiv_2609_05048.TailEvents` | `IsFiniteChoiceIndep`, `iIndepSet` equivalence, `tailGenSigma`, `eventTailField`, `limsup` identification, prefix-tail independence, and Kolmogorov's 0-1 law | Section 1 (`K0-1Sankhya.tex:100-117`): Eq. (1), Definition 1.1 (Eq. (2)), Theorem 1 |
| `Papers.arxiv_2609_05048.BracketClasses` | `indepEventRel`, `indepEventSet`, unconditional symmetry, triple pair-membership, exact transitivity characterizations, `bracketClass`, `eventBracketClass`, absorption & dichotomy lemmas, tail bracket-class characterization | Section 3 (`K0-1Sankhya.tex:125-175`): Definition 3.1, Lemma 1, Lemma 2 & Remark (repaired), Definition 3.2 (Eq. (3)), Lemma 3, Theorem 2 |
| `Papers.arxiv_2609_05048.BernoulliWitnesses` | Fair Bernoulli coin spaces `(Bool × Bool, twoCoinMeasure)` and `(ℕ → Bool, fairCoinPiMeasure)`, non-trivial tail witness `tailInfTrueEvent`, and counterexamples for Section 3 | Non-vacuity witness for Theorem 1 (`K0-1Sankhya.tex:114-117`) and counterexamples for Lemma 2 (`K0-1Sankhya.tex:135-148`) & Section 3 proof of Theorem 1 (`K0-1Sankhya.tex:184-187`) |

## Build & Verification Commands

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2609_05048.TailEvents Papers.arxiv_2609_05048.BracketClasses Papers.arxiv_2609_05048.BernoulliWitnesses
lake exe module-system Papers.arxiv_2609_05048.TailEvents Papers.arxiv_2609_05048.BracketClasses Papers.arxiv_2609_05048.BernoulliWitnesses
lake exe axioms --module Papers.arxiv_2609_05048.BernoulliWitnesses
```
