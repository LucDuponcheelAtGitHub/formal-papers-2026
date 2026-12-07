# The switching conjecture for main eigenvalues is asymptotically true (`arXiv:2609.27046v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Saieed Akbari, Hitesh Kumar, Bojan Mohar, and Shivaramakrishna Pragada,
*The switching conjecture for main eigenvalues is asymptotically true*.

## Source & Attribution

- **Title**: *The switching conjecture for main eigenvalues is asymptotically true*
- **Author(s)**: Saieed Akbari, Hitesh Kumar, Bojan Mohar, Shivaramakrishna Pragada
- **Copyright**: Copyright © 2026 Saieed Akbari, Hitesh Kumar, Bojan Mohar, Shivaramakrishna Pragada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.27046 (`arXiv:2609.27046v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2609.27046v1` (`Switching_v1.tex`).
- **Carriers and upstream reuse**:
  - Signed simple graphs, vertex switchings, Rademacher vectors, signed adjacency matrices, spectra, eigenspaces, main eigenvalues, orthonormal main eigenbasis equivalence, and Zaslavsky's acyclic switching lemma are reused from `PaperLib.Combinatorics.SignedGraph.Simple`, `PaperLib.Combinatorics.SignedGraph.Spectrum`, and `PaperLib.Combinatorics.SignedGraph.MainEigenvalue` (on canonical `SimpleGraph.SignedGraph`, `SimpleGraph.toAllPos`, `SimpleGraph.IsMainEigenvalue`, `SimpleGraph.spectrumMultiset`, and `Matrix.IsHermitian`).
  - The uniform Boolean cube measure and Erdős's Littlewood–Offord counting theorem are reused from `PaperLib.Probability.Combinatorics.LittlewoodOfford` together with the central binomial inequality `Nat.choose_middle_mul_sqrt_le_two_pow` from `TauCeti.Data.Nat.Choose.Central`.
  - Standard graph families and spectral facts are reused from `Mathlib.Combinatorics.SimpleGraph` (`completeGraph`, `pathGraph`, `⊕g`), `PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection` (`diamondGraph`), `PaperLib.Combinatorics.SimpleGraph.Spectrum` (`pathAdjEigenvalue`), and `PaperLib.Combinatorics.SimpleGraph.LabeledConnected` (`card_simpleGraph_fin`).

## Module Organization

All paper-specific declarations live inside `namespace Papers.arxiv_2609_27046`:

- [`Papers/arxiv_2609_27046.lean`](Papers/arxiv_2609_27046/): Top-level export module.
- [`Papers/arxiv_2609_27046/Basic.lean`](Papers/arxiv_2609_27046/Basic.lean): Bijection `boolCubeToSwitching` between `V → Bool` and Rademacher switchings `V → ℤˣ`, eigenvalue counts `M(s)` (`mainEigenvalueCount`), `M_*(s)` (`distinctMainEigenvalueCount`), `N(s)` (`nonMainEigenvalueCount`), `N_*(s)` (`distinctNonMainEigenvalueCount`), support-based spectrum partition `Λ_L` (`smallSupportSpec`) and `Λ_L^c` (`largeSupportSpec`), exact expectation decompositions under `uniformBoolCubeMeasure V`, and first-moment extraction.
- [`Papers/arxiv_2609_27046/Conjectures.lean`](Papers/arxiv_2609_27046/Conjectures.lean): Conjectures 1.1, 1.2, 1.7, and 1.8; Problem 1.6 (trees and connected regular graphs); Proposition 1.3 (equivalence of Conjectures 1.1 and 1.2), count characterizations (`M(s) = n` and `M_*(s) = |spec(G)|`), tree signature–switching equivalence via Zaslavsky's lemma, equivalence of Conjectures 1.2 and 1.8; and explicit non-existence proofs for `K₂`, `K₄ - e` (`diamondGraph`), `K₂ ∪ rK₁`, and `K₂ ∪ P_m` (`m % 3 ≠ 2`).
- [`Papers/arxiv_2609_27046/CountingBounds.lean`](Papers/arxiv_2609_27046/CountingBounds.lean): Rademacher Littlewood–Offord theorem (Theorem 2.1, counting, binomial, and `1 / √(ℓ + 1)` forms), large-support bounds (Claim 2.1, multiplicity-weighted and distinct forms), the `2^k` bound on Rademacher vectors in a `k`-dimensional subspace, induced-subgraph support restriction, `|ℰ(L)|`, and small-support bounds (Claim 2.2, multiplicity-weighted and distinct forms).
- [`Papers/arxiv_2609_27046/Asymptotics.lean`](Papers/arxiv_2609_27046/Asymptotics.lean): Optimal window choice `L = ⌊√(log₂ N)⌋` (`optWindow`), explicit universal constant `asymptConst`, expected non-main eigenvalue bounds (`eq:expected_non_main_eigenvalues`), Theorems 1.4 and 1.5 (both explicit-constant and `IsBigO`/`n(1 - o(1))` universe-polymorphic forms), and concrete order-5 non-vacuity witnesses (`pathGraph 5` and `K₂ ⊕g K₃`).
- [Formalization Notes](#formalization-notes): Formalization errata notes (`None.`).

## Source Correspondence

| Paper item (`Switching_v1.tex`) | Lean declaration(s) |
| :--- | :--- |
| Switching conjugation `\eqref{eq:switching_equivalence}` (Section 1.1) | `SimpleGraph.SignedGraph.adjMatrix_switchBy_eq_switchDiag`, `SimpleGraph.SignedGraph.mulVec_adjMatrix_switchBy_iff`, `SimpleGraph.SignedGraph.spec_switchBy` |
| Conjecture 1.1 (`conj:switching_n_main_eigenvalues`) | `SwitchingMainEigenvaluesConjecture`, `switchingMainEigenvaluesConjecture_iff_forall` |
| Conjecture 1.2 (`conj:switching_n_main_eigenvectors`) | `SwitchingMainEigenbasisConjecture`, `switchingMainEigenbasisConjecture_iff_forall` |
| Proposition 1.3 (`prop:equivalence`) | `switchingMainEigenvaluesConjecture_iff_switchingMainEigenbasisConjecture` (via `SimpleGraph.SignedGraph.forall_isMainEigenvalue_iff_exists_orthonormalEigenbasis_isMainVec`) |
| Exceptions `K₂`, `K₄ - e`, `K₂ ∪ rK₁`, `K₂ ∪ P_m` (Section 1.2) | `not_forall_isMainEigenvalue_signedSwitch_completeGraph_fin_two`, `not_forall_isMainEigenvalue_signedSwitch_diamondGraph`, `not_forall_isMainEigenvalue_signedSwitch_sum_bot`, `not_forall_isMainEigenvalue_signedSwitch_sum_pathGraph` |
| Count equivalences `M(s) = n`, `M_*(s) = \|spec(G)\|` (Section 1.3) | `switchingMainEigenvaluesConjecture_iff_mainEigenvalueCount`, `switchingMainEigenvaluesConjecture_iff_distinctMainEigenvalueCount` |
| Theorem 1.4 (`thm:asymptotic`) | `exists_switching_mainEigenvalueCount_ge` (`2 ≤ \|V\|`), `exists_switching_mainEigenvalueCount_eq_card_of_le_one` (`\|V\| ≤ 1`), `asymptotic_mainEigenvalues` |
| Theorem 1.5 (`thm:asymptotic_distinct`) | `exists_switching_distinctMainEigenvalueCount_ge`, `asymptotic_distinctMainEigenvalues` |
| Problem 1.6 (Section 1.4) | `TreesSwitchingProblem`, `ConnectedRegularSwitchingProblem` |
| Conjecture 1.7 (`conj:signature`) & Zaslavsky tree equivalence | `SignatureMainEigenvaluesConjecture`, `exists_signature_forall_isMainEigenvalue_iff_of_isTree`, `SignatureMainEigenvaluesConjecture.treesSwitchingProblem` |
| Conjecture 1.8 & Rademacher equivalence (Section 1.4) | `RademacherSwitchingConjecture`, `exists_orthonormalEigenbasis_dotProduct_ne_zero_iff`, `switchingMainEigenbasisConjecture_iff_rademacherSwitchingConjecture` |
| Expectation bound `\eqref{eq:expected_non_main_eigenvalues}` (Section 2) | `integral_nonMainEigenvalueCount_eq_sum`, `integral_nonMainEigenvalueCount_le`, `integral_distinctNonMainEigenvalueCount_le` |
| Theorem 2.1 (`thm:Littlewood_Offord`) | `ncard_rademacher_dotProduct_eq_zero_le_choose`, `prob_rademacher_dotProduct_eq_zero_le_choose`, `prob_rademacher_dotProduct_eq_zero_le_inv_sqrt` |
| Claim 2.1 (`claim:large_support`) | `sum_largeSupportSpec_prob_le`, `sum_largeSupportSpec_prob_le_div_sqrt`, `sum_largeSupportSpec_prob_distinct_le`, `sum_largeSupportSpec_prob_distinct_le_div_sqrt` |
| Subspace Rademacher bound `≤ 2^k` (Section 2) | `ncard_rademacher_sub_mem_submodule_le`, `ncard_eigenspaceOrthSwitchings_le`, `prob_eigenspaceOrthSwitchings_le_two_pow_neg` |
| Claim 2.2 (`claim:small_support`) | `mem_spec_induce_support_of_mem_eigenspace`, `smallGraphEigenvalues`, `card_smallGraphEigenvalues_le`, `sum_smallSupportSpec_prob_le`, `sum_smallSupportSpec_prob_distinct_le` |

## Formalization Notes

All definitions, equivalences, counting bounds, asymptotic theorems, and counterexamples in the
compiled source `Switching_v1.tex` (`arXiv:2609.27046v1`) were
formalized faithfully without statement modifications.
