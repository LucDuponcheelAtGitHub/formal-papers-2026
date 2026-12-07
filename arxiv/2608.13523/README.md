# Comeager Hereditary Families of Compact Sets Are Big (`arXiv:2608.13523`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Comeager hereditary families of compact sets are big*
- **Author(s)**: Peter Banáš
- **Copyright**: Copyright © 2026 Peter Banáš (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13523 (`arXiv:2608.13523v2`, submitted 2026-08-13); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, unconditional formalization of `arXiv:2608.13523` in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero external megatheorems and zero
open-conjecture hypotheses are used; in particular, the cited ideal characterization of Matheron and
Zelený (`\label{thm:MZcriterion}`, *Fund. Math.* **185** (2005), Corollary 2.5) is also proved in
full under standard Lean axioms.

Let $X$ be a Polish space (`[TopologicalSpace X] [PolishSpace X]`) and let $\mathcal{K}(X)$
(`TopologicalSpace.Compacts X`) be its hyperspace of compact subsets equipped with the Vietoris
topology. A family $\mathcal{I} \subseteq \mathcal{K}(X)$ is *hereditary* (`IsHereditary`,
equivalent to `IsLowerSet`) if $K \subseteq L \in \mathcal{I}$ implies $K \in \mathcal{I}$, and a
family $\mathcal{A} \subseteq \mathcal{K}(X)$ is *big* (`IsBig`) if it contains a dense hereditary
$G_\delta$ subset of $\mathcal{K}(X)$. Answering Problem 2.1 of Matheron and Zelený (2005) (also
Problem 6.9 of Matheron and Zelený (2007)), the main theorem establishes that
every comeager (`residual (Compacts X)`) hereditary family $\mathcal{I} \subseteq \mathcal{K}(X)$ is
big.

## Module Overview

All paper-specific declarations reside in `namespace Papers.arxiv_2608_13523` and are re-exported
by `Papers/arxiv_2608_13523.lean`:

| Source section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1 (definitions) & Section 2 | `Papers/arxiv_2608_13523/Preliminaries.lean` | `IsHereditary`, `IsBig`, `exists_dense_isGδ_subset_of_mem_residual`, `stratumNowhereDenseCloseds` ($\mathcal{H}$), `stratumSigmaIdeal` ($\mathcal{H}^{\mathrm{ext}}$ and its $\sigma$-ideal universal property), `hereditaryClosure` ($\downarrow A$), `isOpen_hereditaryClosure` (Lemma 2.1), `exists_compatible_complete_metric_le_one`, `boundedHausdorffDist`, `boundedHausdorffMetricSpace` (compatible complete Hausdorff metric $d_H \le 1$ on $\mathcal{K}(X)$), `exists_tendsto_subset_finiteStratum` (Lemma 2.2), `finiteStratum_inter_closure_eq` (Lemma 2.3), `hereditaryClosure_inter_finiteStratum_subset_closure`, `closure_hereditaryClosure_diff_mem_stratumNowhereDenseCloseds` (Proposition 2.4) |
| Section 1 & Section 3 | `Papers/arxiv_2608_13523/MainTheorem.lean` | `upwardClosure`, `isClosed_upwardClosure`, `upwardClosure_mem_stratumNowhereDenseCloseds`, `isBig_iff_compl_mem_stratumSigmaIdeal` and `isBig_iff_univ_diff_mem_stratumSigmaIdeal` (Theorem 1.2, Matheron–Zelený criterion), `upperCone` ($\uparrow K$), `compl_upperCone_eq_biUnion`, `isClosed_upperCone`, `polishSpace_upperCone`, `baireSpace_upperCone`, `closure_hereditaryClosure_diff_seq_mem_stratumNowhereDenseCloseds`, `subset_iUnion_hereditaryClosure_diff_of_isUpperSet_subset_iUnion`, `compl_mem_stratumSigmaIdeal_of_mem_residual_of_isHereditary`, `isBig_of_mem_residual_of_isHereditary`, `exists_dense_isHereditary_isGδ_subset`, `exists_dense_isLowerSet_isGδ_subset` (Theorem 1.1), `IsHereditary.isBig_iff_mem_residual`, plus non-$G_\delta$ non-vacuity and hypothesis-sharpness witnesses on $\mathbb{R}$ |

## Headline Theorem Signatures

- `Papers.arxiv_2608_13523.exists_dense_isHereditary_isGδ_subset`:
  for any Polish space `X` and `ℐ : Set (Compacts X)` with `ℐ ∈ residual (Compacts X)` and
  `IsHereditary ℐ`, there exists `𝒢 ⊆ ℐ` such that `Dense 𝒢 ∧ IsHereditary 𝒢 ∧ IsGδ 𝒢`.
- `Papers.arxiv_2608_13523.exists_dense_isLowerSet_isGδ_subset`:
  the same statement expressed purely in Mathlib primitives (`residual`, `IsLowerSet`, `Dense`,
  `IsGδ`) on `TopologicalSpace.Compacts X`.
- `Papers.arxiv_2608_13523.isBig_iff_compl_mem_stratumSigmaIdeal`:
  for any Polish space `X` and `𝒜 : Set (Compacts X)`,
  `IsBig 𝒜 ↔ 𝒜ᶜ ∈ stratumSigmaIdeal X`.
