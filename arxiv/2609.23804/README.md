# Normalized Orbit Frames and Essential Spectrum (`arXiv:2609.23804`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of James Tian, *Normalized Orbit Frames and Essential Spectrum*
([arXiv:2609.23804v1](https://arxiv.org/abs/2609.23804)).

## Overview & Scope

This formalization proves every numbered definition, lemma, proposition, theorem, and corollary
from `orbit.tex` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no custom axioms.

All declarations reside in `namespace Papers.arxiv_2609_23804` and are exported through the
root module `Papers.arxiv_2609_23804`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2609_23804` | Public umbrella re-exporting all submodules below |
| `Papers.arxiv_2609_23804.HyperbolicDisk` | Poincaré distance on `𝔻`, Möbius invariance, hyperbolic area, and boundary-strip / angular bounds (Section 4) |
| `Papers.arxiv_2609_23804.MeasureModel` | Moments `m_n`, outer radius `r(μ)`, rescaling, weighted power-series RKHS `ℋ₀`, analysis `J`, and synthesis `J*` (Section 2) |
| `Papers.arxiv_2609_23804.CircleHarmonic` | Normalized Haar measure `m_𝕋`, monomial orthogonality, Fejér–Riesz domination, and Prokhorov compactness on `closedBall 0 1` (Sections 3–4) |
| `Papers.arxiv_2609_23804.SpectralBridge` | Multiplication operator `M_z`, atomic diagonal essential spectrum, and cyclic spectral representation (Sections 2–4) |
| `Papers.arxiv_2609_23804.AtomicStructure` | Atomic structure of normalized monomial frames (`thm:2-3`), synthesis norm identity (`cor:2-4`), and Riesz-sequence equivalence (`thm:2-5`) |
| `Papers.arxiv_2609_23804.OuterSpectrum` | Outer spectral set `E_μ`, radial moment measures, Bessel lower bound `B · m_𝕋(E_μ) ≥ 1` (`thm:3-3`), sharpness (`thm:3-4`), rigidity (`thm:3-5`), and operator corollaries (`cor:3-6`, `cor:3-7`) |
| `Papers.arxiv_2609_23804.BergmanRiesz` | Bergman-type RKHS `ℬ`, normalized kernel inner product (`lem:4-1`), Riesz sequence from Poincaré separation (`lem:4-2`), and maximal boundary-sector nets (`prop:4-3`) |
| `Papers.arxiv_2609_23804.Realization` | Atomic measure realization (`thm:4-4`), operator realization and converse (`thm:4-5`), and solution of `prob:1-1` |

## Theorem Correspondence

| Paper Reference | Lean Declaration | Module |
|:--- |:--- |:--- |
| `\label{prob:1-1}` | `solution_problem_1_1` | `Realization` |
| `\label{eq:2-3}` | `tendsto_moment_rpow_inv_nat` | `MeasureModel` |
| `\label{lem:2-2}` | `analyticOnNhd_evalFun` | `MeasureModel` |
| `\label{eq:2-8}`, `\label{eq:2-10}` | `analysisOp`, `synthesisOp`, `synthesisOp_poly` | `MeasureModel` |
| `\label{thm:2-3}`, `\label{eq:2-11}` | `atomicStructure_of_isHilbertFrame` | `AtomicStructure` |
| `\label{cor:2-4}`, `\label{eq:2-13}` | `norm_synthesisOp_sq_atomic`, `mem_ker_synthesisOp_iff_forall_evalFun_eq_zero` | `AtomicStructure` |
| `\label{thm:2-5}`, `\label{eq:2-14}` | `isHilbertFrame_normMonomial_iff_isRieszSequence_kernelVec` | `AtomicStructure` |
| `\label{lem:3-1}` | `tendsto_moment_add_div_moment` | `OuterSpectrum` |
| `\label{lem:3-2}` | `support_subseq_limit_subset_outerSpectralSet` | `OuterSpectrum` |
| `\label{thm:3-3}`, `\label{eq:3-1}` | `besselBound_mul_haarCircle_outerSpectralSet_ge_one` | `OuterSpectrum` |
| `\label{thm:3-4}`, `\label{eq:3-4}` | `exists_measure_sharp_besselBound` | `OuterSpectrum` |
| `\label{thm:3-5}`, `\label{eq:3-9}` | `tendsto_radialMomentMeasure_of_besselBound_mul_eq_one` | `OuterSpectrum` |
| `\label{cor:3-6}`, `\label{eq:3-11}` | `besselBound_mul_haarCircle_outerSpectralSet_operator_ge_one` | `OuterSpectrum` |
| `\label{cor:3-7}` | `not_isBesselFamily_normalizedOrbit_of_isSelfAdjoint` | `OuterSpectrum` |
| `\label{lem:4-1}`, `\label{eq:4-2}` | `norm_inner_bergmanNormKernel` | `BergmanRiesz` |
| `\label{lem:4-2}`, `\label{eq:4-3}` | `exists_poincareSep_isRieszSequence_bergman` | `BergmanRiesz` |
| `\label{prop:4-3}`, `\label{eq:4-4}` | `exists_maximal_poincareSep_gammaSector` | `BergmanRiesz` |
| `\label{thm:4-4}`, `\label{eq:4-6}` | `exists_atomicMeasure_frame_of_isClosed_sphere` | `Realization` |
| `\label{thm:4-5}`, `\label{eq:4-8}` | `exists_normal_operator_frame_of_isClosed_sphere`, `besselBound_mul_haarCircle_ge_one_of_essentialSpectrum_eq`, `exists_normal_operator_normalizedOrbit_frame_iff` | `Realization` |

## Source & Attribution

- **Title**: *Normalized Orbit Frames and Essential Spectrum*
- **Author / Creator**: James Tian
- **Copyright Notice**: Copyright © 2026 James Tian
- **Source Identifier & URL**: `arXiv:2609.23804` (<https://arxiv.org/abs/2609.23804>)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical deed at <https://creativecommons.org/licenses/by/4.0/> and full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: Pursuant to CC BY 4.0 Section 5 (<https://creativecommons.org/licenses/by/4.0/legalcode#s5>), the original work and this adapted work are provided "as-is" without warranties of any kind.
- **Modifications**: AI-generated Lean 4 formalization and accompanying documentation adapted from the TeX source of `arXiv:2609.23804` (`orbit.tex`).
- **Non-Endorsement**: No endorsement of this formalization by the original author is implied.
