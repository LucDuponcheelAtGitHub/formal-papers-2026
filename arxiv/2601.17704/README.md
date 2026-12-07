# Formalization of `arXiv:2601.17704v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **A variant of Tingley's problem for positive unit spheres of continuous functions that vanish at infinity** by Kazuki Ezumi, Min-Ruei Lin, and Takeshi Miura.

## Formalization Notes

Source inspected: `2508v16.tex` (`arXiv:2601.17704v1`).

None.

## Source & Attribution

- **Title**: A variant of Tingley's problem for positive unit spheres of continuous functions that vanish at infinity
- **Authors**: Kazuki Ezumi, Min-Ruei Lin, Takeshi Miura
- **Source**: [arXiv:2601.17704](https://arxiv.org/abs/2601.17704) (`arXiv:2601.17704v1`, `2508v16.tex`, as recorded in `NOTICE`)
- **Journal Reference**: *Journal of Mathematical Analysis and Applications* 563 (2026) 130766 (2026-11-01), DOI [10.1016/j.jmaa.2026.130766](https://doi.org/10.1016/j.jmaa.2026.130766)
- **Copyright**: Copyright © 2026 Kazuki Ezumi, Min-Ruei Lin, Takeshi Miura (retained under the source license)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, this adapted work is provided as-is without warranties of any kind.
- **Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2601_17704.lean` and `Papers/arxiv_2601_17704/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original authors nor the licensors endorse this formalization or its maintainers.

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and the Section 4 $\sigma$-compactness remark in Sections 2–4 of the compiled source `2508v16.tex` (`arXiv:2601.17704v1`; the motivational open question in Section 1 for general ordered Banach spaces and uncompiled `\begin{comment}` blocks are excluded). All paper declarations live strictly inside `namespace Papers.arxiv_2601_17704` and use the canonical `ZeroAtInftyContinuousMap` (`C₀(X, ℝ)`) and `NormedSpace.positiveUnitSphere` carriers. Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Module and Source Map

| Source section / result | Lean module | Main declarations (in `Papers.arxiv_2601_17704`) |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2601_17704/Preliminaries.lean` | `NormedSpace.positiveUnitSphere` (upstream), `maxSet`, `zeroSet`, `openUnitBall`, `peakSet`, `isCompact_maxSet`, `nonempty_maxSet`, `nonempty_peakSet` |
| Lemma 3.1 | `Papers/arxiv_2601_17704/Preliminaries.lean` | `mem_openUnitBall_iff` |
| Lemma 3.2 | `Papers/arxiv_2601_17704/Preliminaries.lean` | `eq_of_peakSet_subset` |
| Lemma 3.3 | `Papers/arxiv_2601_17704/Preliminaries.lean` | `openUnitBall_subset_of_maxSet_subset_of_zeroSet_subset`, `maxSet_subset_of_openUnitBall_subset` |
| Lemma 3.4 | `Papers/arxiv_2601_17704/Isometries.lean` | `image_openUnitBall_eq` |
| Lemma 3.5 | `Papers/arxiv_2601_17704/Isometries.lean` | `nonempty_iInter_maxSet_finset`, `nonempty_iInter_maxSet_Icc` |
| Lemma 3.6 | `Papers/arxiv_2601_17704/Isometries.lean` | `nonempty_iInter_maxSet_peakSet` |
| Lemma 3.7 | `Papers/arxiv_2601_17704/Isometries.lean` | `existsUnique_peakSet_eq` |
| Lemma 3.8 | `Papers/arxiv_2601_17704/Isometries.lean` | `exists_add_scale_mem_peakSet` |
| Theorem 3.1 | `Papers/arxiv_2601_17704/Isometries.lean` | `exists_homeomorph_comp_of_surjective_isometry` |
| Corollary 3.2 | `Papers/arxiv_2601_17704/Isometries.lean` | `existsUnique_linearIsometryEquiv_of_isometry` |
| Section 4, Theorem 4.1 | `Papers/arxiv_2601_17704/PhaseIsometries.lean` | `IsPhaseIsometry`, `isometry_of_isPhaseIsometry`, `exists_homeomorph_comp_of_phaseIsometry`, `existsUnique_linearIsometryEquiv_of_phaseIsometry`, `exists_homeomorph_and_linearIsometryEquiv_of_phaseIsometry` |
| Section 4 Remark (Bauer $\sigma$-compactness) | `Papers/arxiv_2601_17704/PhaseIsometries.lean` | `exists_strictly_pos_iff_sigmaCompact` |
| Noncompact intended-domain & sharpness witnesses | `Papers/arxiv_2601_17704/PhaseIsometries.lean` | `invOneAddSq_mem_positiveUnitSphere`, `shiftPositiveUnitSphere_isPhaseIsometry`, `neg_fullSphere_not_comp_real` |

## Verification

- Build: `lake build`
- Lint & axiom audit: `lake exe runLinter --no-build`
- Module system check: `lake exe module-system Papers.arxiv_2601_17704`
