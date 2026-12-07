# Subcube Stifling (`arXiv:2607.04850`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Arjan Cornelissen, Nikhil S. Mande, and Nithish Raja,
*Subcube Stifling* (`arXiv:2607.04850`). Every compiled definition, lemma, claim, fact, theorem,
corollary, and open conjecture from the paper is formalized and verified unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including self-contained proofs
of all cited theorems (parity decision tree depth lifting, dual polynomial LP duality,
Nisan–Szegedy approximate degree of `AND`, polynomial method, Sherstov's robust polynomial and
`XOR` composition theorems, quantum query complexity of search with bounded wildcards `SW_k`,
Aaronson–Ben-David–Kothari–Rao–Tal spectral sensitivity bound, Breuckmann–Eberhardt random linear
codes, and Hedayat–Sloane–Stufken linear orthogonal arrays).

## Source & Attribution

- **Title**: *Subcube Stifling*
- **Author(s)**: Arjan Cornelissen, Nikhil S. Mande, Nithish Raja
- **Copyright**: Copyright © 2026 Arjan Cornelissen, Nikhil S. Mande, Nithish Raja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04850 (`arXiv:2607.04850v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2607_04850.lean`: root entrypoint exporting all 13 submodules.
- `Papers/arxiv_2607_04850/Defs.lean`: basic Boolean functions, composition, subcube stifling
  number `μ(f)`, `k`-stifled functions, search with bounded wildcards `SW_k`, binary linear code
  distance and indicators, binary covering and orthogonal arrays, Theorem 2.6, Claim 2.7, Claim 4.2.
- `Papers/arxiv_2607_04850/DualAndSpectral.lean`: dual polynomial witness soundness and strong LP
  duality (Lemma 2.5), Bernstein's inequality for trigonometric polynomials, and the spectral
  sensitivity bound `λ(f) ≤ 5 adeg(f)` (Theorem 2.14).
- `Papers/arxiv_2607_04850/SherstovComposition.lean`: Sherstov's `XOR` approximate degree
  composition theorem `n · adeg(g) ≤ 9 · adeg(XOR_n ∘ g)` (Theorem 2.10).
- `Papers/arxiv_2607_04850/SherstovRobust.lean`: Sherstov's robust polynomial theorem (Theorem 2.9).
- `Papers/arxiv_2607_04850/RandomAndCodes.lean`: subcube stifling number of a uniformly random
  Boolean function (Claim 4.1 counterexample and sharp repair), binomial entropy upper bound
  (Fact A.1), and random linear codes with linear distance and dual distance (Theorem 2.17 /
  Appendix A).
- `Papers/arxiv_2607_04850/LinearCodes.lean`: coordinate projection injectivity/surjectivity
  (Lemmas 5.1, 5.3; Corollaries 5.2, 5.4), `μ(I_S) = min(d(S), d(S^⊥)) - 1` (Theorem 5.5),
  linear-`μ` existence (Corollary 5.6), approximate degree and spectral sensitivity of linear codes
  (Lemma 5.7, Corollary 5.8, Claim 5.9, Corollary 5.10).
- `Papers/arxiv_2607_04850/CoveringArrays.lean`: connections between subcube stifling, binary
  covering arrays, binary orthogonal arrays, and approximate degree (Claim 5.12, Claim 5.14,
  Theorem 5.15, Corollary 5.16).
- `Papers/arxiv_2607_04850/DualAdversary.lean`: general Reichardt–Lee–Mittman–Špalek–Szegedy dual
  adversary upper bound (`Q(f) = O(W)`).
- `Papers/arxiv_2607_04850/DualAdversaryCompose.lean`: functorial pullback and additive `XOR`
  composition of dual adversary witnesses.
- `Papers/arxiv_2607_04850/QuantumWildcard.lean`: polynomial method (Theorem 2.8), quantum query
  complexity `Θ(n / √k)` of `SW_k` (Theorem 2.12), approximate degree lifting
  `√(μ(f)) · adeg(g) ≤ 955000 · adeg(f ∘ g)` (Theorem 1.3), and Sherstov's composition upper bound.
- `Papers/arxiv_2607_04850/PivotLemma.lean`: matroid-intersection pivot lemma over `𝔽_2` for
  stifled block extensions.
- `Papers/arxiv_2607_04850/PDTLifting.lean`: parity decision tree depth lifting
  `DT(f) · k ≤ PDT(f ∘ g)` (Theorem 1.1) and non-vacuity witness `isStifled_booleanMaj_three`.
- `Papers/arxiv_2607_04850/ConjecturesAndWitnesses.lean`: open Conjectures 1.4 and 1.5, the
  implication Conjecture 1.4 ⇒ Conjecture 1.5, and concrete non-degenerate witnesses (extended
  Hamming `[8, 4, 4]_2` self-dual code, `XOR_2` dual adversary witness, and `XOR_2 ∘ Maj_3` parity
  decision tree).

## Mapping of Paper Claims to Lean Declarations

All Lean declarations below live in `namespace Papers.arxiv_2607_04850`.

| Paper item (`arxiv-v1.tex`) | Lean declaration(s) | Module |
| --- | --- | --- |
| Theorem 1.1 (`thm: pdt depth lifting`, §1) | `exists_decisionTree_of_parityDecisionTree`, `dtRelComplexity_mul_le_pdtRelComplexity` | `PDTLifting.lean` |
| Definition 1.2 (`def:adeg`, §1) | `Cslib.QueryComplexity.approxDegree` | `CslibFrontier` (`Defs.lean`) |
| **Theorem 1.3** (`thm: subcube stifling adeg lifting`, §1 & §3) | `sqrt_subcubeStiflingNumber_mul_approxDegree_le_compose`, `approxDegree_compose_le_of_robust` | `QuantumWildcard.lean` |
| Conjecture 1.4 (`conj`, §1.1) | `SubcubeStiflingApproxDegreeConjecture` | `ConjecturesAndWitnesses.lean` |
| Conjecture 1.5 (§1.1) | `SubcubeStiflingQuantumConjecture`, `subcubeStiflingQuantumConjecture_of_approxDegreeConjecture` | `ConjecturesAndWitnesses.lean` |
| Definition 2.1 (`def:basic_boolean_functions`) | `booleanOr`, `booleanAnd`, `booleanMaj`, `booleanXor` | `Defs.lean` |
| Definition 2.2 (`def:boolean_function_compostion`) | `compose` | `Defs.lean` |
| Definition 2.3 (`def:ssnum`) | `IsSubcubeStifled`, `subcubeStiflingNumber` | `Defs.lean` |
| Definition 2.4 (`def: stifled`) | `IsStifled` | `Defs.lean` |
| Lemma 2.5 (`lem:dual`) | `dual_witness_lower_bound`, `exists_dual_witness_signVal` | `DualAndSpectral.lean` |
| Theorem 2.6 (`thm:adeg and`) | `card_le_six_mul_approxDegree_booleanAnd_sq`, `approxDegree_booleanAnd_le_sqrt` | `Defs.lean` |
| Claim 2.7 (`claim:bounds_due_to_OR`) | `subcubeStiflingNumber_le_six_mul_approxDegree_sq`, `subcubeStiflingNumber_le_degree`, `subcubeStiflingNumber_le_sensitivity` | `Defs.lean` |
| Theorem 2.8 (`thm:polynomial_method`) | `approxDegree_le_two_mul_quantumQueries`, `approxDegree_le_two_mul_quantumQueryComplexity` | `QuantumWildcard.lean`, `ConjecturesAndWitnesses.lean` |
| Theorem 2.9 (`thm:robust_polynomials`) | `exists_robust_mvPolynomial_sixth`, `exists_robust_mvPolynomial` | `SherstovRobust.lean` |
| Theorem 2.10 (`thm:XOR_composition`) | `mul_approxDegree_le_compose_booleanXor` | `SherstovComposition.lean` |
| Definition 2.11 (`def:search_with_bounded_wildcards`) | `WildcardQuery`, `wildcardEncoding`, `wildcardDomain`, `searchWithBoundedWildcards` | `Defs.lean` |
| Theorem 2.12 (`thm:cmprs`) | `exists_quantum_algorithm_searchWithBoundedWildcards`, `searchWithBoundedWildcards_quantum_lower_bound` | `QuantumWildcard.lean` |
| Definition 2.13 (`def:spectral_sensitivity`) | `Cslib.QueryComplexity.spectralSensitivity` | `CslibFrontier` (`Defs.lean`) |
| Theorem 2.14 (`thm:spectral_sensitivity_lower_bound_adeg`) | `spectralSensitivity_le_of_approxDegree`, `spectralSensitivity_le_five_mul_approxDegree` | `DualAndSpectral.lean` |
| Definition 2.15 (Dual code, §2.2) | `Submodule.euclideanDual` | `TauCeti` (`Defs.lean`) |
| Definition 2.16 (Distance, §2.2) | `codeDist`, `codeIndicator`, `affineCodeIndicator` | `Defs.lean` |
| Theorem 2.17 (`thm: dim random`, §2.2 & App. A) | `exists_linearCode_linear_dist_and_dualDist` | `RandomAndCodes.lean` |
| Claim 4.1 (`claim:subcube_stifling_of_random_func`) | `claim_4_1_literal_counterexample`, `tendsto_prob_subcubeStiflingNumber_mem_pair` | `RandomAndCodes.lean` |
| Claim 4.2 (§4) | `subcubeStiflingNumber_le_one_of_isSymmetric`, `subcubeStiflingNumber_eq_zero_of_monotone`, `subcubeStiflingNumber_booleanAnd`, `subcubeStiflingNumber_booleanOr`, `subcubeStiflingNumber_booleanMaj`, `subcubeStiflingNumber_booleanXor` | `Defs.lean` |
| Lemma 5.1 (`lem:inj`) | `codeProj_compl_injective_iff` | `LinearCodes.lean` |
| Corollary 5.2 (`cor:inj`) | `codeProj_compl_injective_of_card_lt_codeDist`, `exists_not_codeProj_compl_injective_of_ne_bot` | `LinearCodes.lean` |
| Lemma 5.3 (`lem:surj`) | `codeProj_surjective_iff` | `LinearCodes.lean` |
| Corollary 5.4 (`cor:surj`) | `codeProj_surjective_of_card_lt_dualDist`, `exists_not_codeProj_surjective_of_ne_top` | `LinearCodes.lean` |
| Theorem 5.5 (`thm:subcube-stifling_upper_bound_for_codes`) | `subcubeStiflingNumber_codeIndicator_add_one`, `subcubeStiflingNumber_codeIndicator` | `LinearCodes.lean` |
| Corollary 5.6 (`cor:mulinearlb`) | `exists_linear_subcubeStiflingNumber` | `LinearCodes.lean` |
| Lemma 5.7 (`lemma:approx_deg_of_linear_codes`) | `codeDist_dual_le_approxDegree_codeIndicator` | `LinearCodes.lean` |
| Corollary 5.8 (`cor:mu_lower_bounds_approx_deg`) | `subcubeStiflingNumber_le_approxDegree_affineCodeIndicator` | `LinearCodes.lean` |
| Claim 5.9 (`claim:spectral_sensitivity_of_linear_code`) | `spectralSensitivity_codeIndicator_of_three_le_codeDist` | `LinearCodes.lean` |
| Corollary 5.10 (`cor:mutightness`) | `exists_linearCode_tight_measures` | `LinearCodes.lean` |
| Definition 5.11 (Binary covering arrays, §5.3) | `IsBinaryCoveringArray`, `IsMatrixBinaryCoveringArray` | `Defs.lean` |
| Claim 5.12 (`claim:supp_is_CA`) | `support_isBinaryCoveringArray`, `support_isMatrixBinaryCoveringArray` | `CoveringArrays.lean` |
| Definition 5.13 (Binary orthogonal array, §5.3) | `IsBinaryOrthogonalArray`, `IsMatrixBinaryOrthogonalArray` | `Defs.lean` |
| Claim 5.14 (`claim:linear_supp_is_OA`) | `isBinaryOrthogonalArray_of_isBinaryCoveringArray_xorClosed` | `CoveringArrays.lean` |
| Theorem 5.15 (`thm:linear_code_equals_OA`) | `linearCode_isBinaryOrthogonalArray`, `linearCode_isMatrixBinaryOrthogonalArray`, `linearCode_dualDist_of_isBinaryOrthogonalArray` | `CoveringArrays.lean` |
| Corollary 5.16 (`cor:adeg_lower_bound_OA`) | `approxDegree_ge_of_isBinaryOrthogonalArray`, `subcubeStiflingNumber_le_approxDegree_of_linear_OA` | `CoveringArrays.lean` |
| Fact A.1 (`fact: binom`, App. A) | `sum_choose_le_rpow_binaryEntropy` | `RandomAndCodes.lean` |

## Formalization Notes

1. **Claim 4.1 (`claim:subcube_stifling_of_random_func`, `arxiv-v1.tex:455-460`, `arXiv:2607.04850`)**:
   The printed statement writes that for a uniformly random Boolean function `f : {0,1}^n → {0,1}`,
   `μ(f) ∈ {⌈log₂ n⌉ - 1, ⌊log₂ n⌋}` with high probability. When `n` is not a power of `2` — for
   example along the infinite sequence `n = 2^m + 1` (`m ≥ 2`) — we have
   `⌈log₂ n⌉ - 1 = m = ⌊log₂ n⌋`, so the printed two-element set collapses to the singleton `{m}`.
   However, for `n = 2^m + 1` and `k = m` (a subcube on `m` free coordinates, i.e., dimension `m`
   and codimension `n - m`), Markov's inequality (`prob_subcubeStiflingNumber_ge_le`) gives
   `Pr[μ(f) ≥ m] ≤ 2^{n - m - 2^m} = 2^{1 - m} → 0` as `m → ∞`, so `Pr[μ(f) = m] → 0` rather
   than `1`. We prove this explicitly under standard Lean axioms in
   `Papers.arxiv_2607_04850.claim_4_1_literal_counterexample`, and we formalize the sharp repaired
   statement `Pr[μ(f) ∈ {⌊log₂ n⌋ - 1, ⌊log₂ n⌋}] → 1` as `n → ∞` in
   `Papers.arxiv_2607_04850.tendsto_prob_subcubeStiflingNumber_mem_pair`. (The paper's own proof
   writes `k = log n - 1` and `k = log n` without floors/ceilings, corresponding to the sharp
   bounds `⌊log₂ n⌋ - 1` and `⌊log₂ n⌋`.)

2. **Corollary 5.16 (`cor:adeg_lower_bound_OA`, `arxiv-v1.tex:809-814`, `arXiv:2607.04850`)**:
   The printed statement of Corollary 5.16 omits the `linear` hypothesis required by Theorem 5.15
   (which it cites alongside Lemma 5.7); for general nonlinear binary orthogonal arrays `R`,
   `adeg(I_R) = Ω(μ(I_R))` does not follow from Theorem 5.15 and Lemma 5.7. Our formalization
   proves both:
   - For **any** (not necessarily linear) nonempty proper binary orthogonal array `R` of strength
     `k ≤ n` and any error `ε < 1 / 2`, a direct dual polynomial construction gives the exact bound
     `k + 1 ≤ adeg_ε(I_R)` (`Papers.arxiv_2607_04850.approxDegree_ge_of_isBinaryOrthogonalArray`).
   - For every nonempty XOR-closed (linear) binary orthogonal array `R`, combining Theorem 5.15
     with Corollary 5.8 gives `μ(I_R) ≤ adeg_{1/3}(I_R)`
     (`Papers.arxiv_2607_04850.subcubeStiflingNumber_le_approxDegree_of_linear_OA`).
