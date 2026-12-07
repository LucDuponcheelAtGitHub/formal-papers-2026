# Characterizing Streaming Decidability of CSPs via Non-Redundancy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Amatya Sharma and Santhoshini Velusamy,
*Characterizing Streaming Decidability of CSPs via Non-Redundancy* (`arXiv:2604.21922`),
formalizing every compiled definition, lemma, theorem, remark, and counterexample in the source
preprint unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Characterizing Streaming Decidability of CSPs via Non-Redundancy*
- **Author(s)**: Amatya Sharma, Santhoshini Velusamy
- **Copyright**: Copyright © 2026 Amatya Sharma, Santhoshini Velusamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.21922 (`arXiv:2604.21922`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

All public declarations live inside `namespace Papers.arxiv_2604_21922` and reuse the streaming
algorithm model `Cslib.Streaming.Algorithm` / `Cslib.Streaming.Randomized`, the public-coin cost
framework `Cslib.RandomizedCost`, Shannon entropy `Cslib.Probability.PMF.entropy`, and Mathlib's
`Real.binEntropy` and `SimpleGraph.IsBipartite`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| `k`-SAT / `2`-SAT non-redundancy (`main.tex:84-88`) | `choose_le_posNrd_kSAT`, `choose_two_le_nrd_twoSAT` | `Defs.lean` |
| Sub-instance non-redundancy & linear bound `⌊n / k⌋ ≤ NRD_n(Γ)` (`main.tex:434-438`) | `nonRedundant_subset`, `div_le_posNrd_of_nonTrivial`, `div_le_nrd_of_nonTrivial` | `Defs.lean` |
| Theorem `thm:main` (a) — General CSP upper bound `O_{q,k}(NRD_n(Γ) log n)` (`main.tex:93, 480-496`) | `greedySatAlg`, `run_greedySatAlg`, `spaceLE_greedySatAlg`, `main_upper_bound`, `workspace_le_of_nonTrivial` | `UpperBound.lean` |
| Theorem `thm:main-bool-nolit` (a) — Positive CSP upper bound (`main.tex:470, 480-500`) | `posGreedySatAlg`, `run_posGreedySatAlg`, `spaceLE_posGreedySatAlg`, `main_pos_upper_bound` | `UpperBound.lean` |
| Remark — Exact sparsification & streaming enumeration (`main.tex:509-518`) | `exact_sparsification_upper_bound`, `streaming_enumeration_upper_bound`, `exact_sparsification_lower_bound_one_third`, `streaming_enumeration_lower_bound_one_third` | `UpperBound.lean`, `LowerBound.lean` |
| Lemma `lem:index-lb` — One-way `INDEX_m` lower bound (`main.tex:604-607`) | `publicCoinOneWay_index_lower_bound`, `publicCoinOneWay_index_lower_bound_one_third`, `not_isLittleO_publicCoinOneWay_index` | `OneWayIndex.lean` |
| Theorem `thm:equiv-lit` — Equivalence Class Theorem for `CSP(Γ)` (`main.tex:626-648`) | `cspImplies_equivalence`, `exists_isolating_instance` | `LowerBound.lean` |
| Theorem `thm:main` (b) & combined Theorem `thm:main` (`main.tex:90-96, 659-666`) | `main_lower_bound_concrete`, `main_lower_bound_one_third`, `main_lower_bound_not_littleO`, `main_theorem` | `LowerBound.lean` |
| Theorem `thm:equiv-boolean-no-lit` — Non-constant Equivalence Theorem (`main.tex:678-703`) | `posImplies_nonConstant_equivalence` | `PositiveBoolean.lean` |
| Remark — Equivalence classes `{a}` or `{a, ā}` (`main.tex:708-714`) | `posImplies_nonConstant_class_eq` | `PositiveBoolean.lean` |
| Lemma `lem:constraint-suffix-boolean` — Isolating suffix `P_{a,C}` (`main.tex:719-738`) | `exists_constraint_suffix_boolean` | `PositiveBoolean.lean` |
| Theorem `thm:main-bool-nolit` (b) & combined Theorem `thm:main-bool-nolit` (`main.tex:129-133, 466-473, 747-760`) | `exists_good_constraints_card_ge`, `main_pos_boolean_lower_bound_concrete`, `main_pos_boolean_lower_bound_one_third`, `main_pos_boolean_lower_bound_not_littleO`, `main_pos_boolean_theorem` | `PositiveBoolean.lean` |
| Section 4.3.1 — Non-singleton counterexample over `[3]` (`main.tex:768-791`) | `counterLang3`, `counter3_linear_streaming`, `choose_le_posNrd_counterLang3`, `posNrd_counterLang3_le`, `counterLang3_posImplies_not_symm` | `Counterexamples.lean` |
| Section 4.3.2 — Singleton binary counterexample over `[4]` (`main.tex:792-813`) | `counterLang4`, `posSatisfiable_counterLang4_iff_twoColorable`, `posSatisfiable_counterLang4_iff_isBipartite`, `counter4_nlogn_streaming`, `half_mul_le_posNrd_counterLang4`, `posNrd_counterLang4_le`, `counterLang4_posImplies_not_symm` | `Counterexamples.lean` |

## Implementation Notes

- **Standing non-triviality assumption (`main.tex:392`):** Section 2 of the preprint restricts
  attention throughout to *non-trivial* constraint languages (every relation in `Γ` is non-empty,
  and at least one relation is proper). In the Lean formalization this standing assumption is
  carried explicitly as `Γ.NonTrivial` (and as `∀ R ∈ Γ, R.Nonempty` alongside
  `Γ.NonConstantSatisfiable` for positive Boolean CSPs, which together imply `Γ.NonTrivial`).
- **One-way `INDEX_m` lower bound (`lem:index-lb`):** Rather than assuming the cited one-way
  `INDEX_m` communication lower bound externally, `OneWayIndex.lean` proves it directly under
  standard Lean axioms via Yao's averaging argument (`Cslib.RandomizedCost`), chain rule and
  subadditivity of Shannon conditional entropy (`Cslib.Probability.PMF.entropy`), binary Fano's
  inequality, and concavity of `Real.binEntropy`, obtaining the sharp information-theoretic bound
  `(1 - Real.binEntropy ε / Real.log 2) * m ≤ b` for all `ε ≤ 1 / 2` and `m ≤ 15 * b` for
  `ε = 1 / 3`.
- **Padding mixed-arity languages (`main.tex:386`):** Following Section 2, the Section 4.3.1
  unary relations `U_1 = {1}` and `U_2 = {2}` are padded to arity `r` (`relU1`, `relU2`),
  matching the uniform-arity model `Language 3 r` while preserving satisfiability, `2 n`-bit
  streaming decidability, `Θ(n^r)` non-redundancy, and non-symmetry of `ℰ`.
- **Streaming bipartiteness (`main.tex:801`):** For the Section 4.3.2 singleton binary language
  `{T}` over `[4]`, `Counterexamples.lean` includes an explicit deterministic single-pass
  streaming `2`-colorability algorithm (`bipartiteStreamAlg`) maintaining component representatives
  and vertex parities in `1 + n * (1 + Nat.clog 2 n) = O(n log n)` bits of memory.

## Building

```bash
lake build
```
