# Toward a Lean Formalization of Analog Computing with Microwaves (`arXiv:2610.04774v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Toward a Lean Formalization of Analog Computing with Microwaves** by
Matteo Nerini, Xuekang Liu, and Bruno Clerckx (`arXiv:2610.04774v1`).

## Source & Attribution

* **Title**: Toward a Lean Formalization of Analog Computing with Microwaves
* **Authors**: Matteo Nerini (Department of Electrical and Electronic Engineering, Imperial College
  London), Xuekang Liu (School of Engineering, Lancaster University), and Bruno Clerckx (Department
  of Electrical and Electronic Engineering, Imperial College London)
* **Copyright**: Copyright © 2026 Matteo Nerini, Xuekang Liu, Bruno Clerckx (retained under the
  source license)
* **Source**: <https://arxiv.org/abs/2610.04774> (formalized version: `arXiv:2610.04774v1`,
  submitted 2026-10-03, updated 2026-10-06)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; full legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: The original work is licensed under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International
  Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2610.04774.lean`
  and `Papers/arxiv-2610.04774/`, together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint `arXiv:2610.04774v1`. All
  mathematical definitions, statements, and proofs have been translated and verified in Lean 4 on
  top of Mathlib and PaperLib. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Mathematical Scope

Every definition, equation, and theorem in `arXiv:2610.04774v1` (Sections II–V) is formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` or
custom axioms inside `namespace Papers.arxiv_2610_04774`, reusing canonical shared carriers
(`Matrix.IsSymm`, `Matrix.unitaryGroup`, `Equiv.Perm.permMatrix`, `Matrix.blockDiagonal`, and
`Matrix.dftMatrix` from `PaperLib.LinearAlgebra.Matrix.Spark`):

1. **Physical Multiport Scattering Model and Transmission Scattering Matrices (Sections II-A & III)**:
   * $2N$-port microwave linear analog computer (MiLAC) block scattering matrix partition
     (`\label{eq:S}`) and output voltage relation $\mathbf{v} = \mathbf{S}_{21}\mathbf{u}/2$
     (`Papers.arxiv_2610_04774.milacOutput`).
   * Matched ($\mathbf{S}_{11} = \mathbf{0}, \mathbf{S}_{22} = \mathbf{0}$), reciprocal
     ($\mathbf{S}^T = \mathbf{S}$), and lossless ($\mathbf{S} \in \mathrm{U}(m)$ via
     `Matrix.unitaryGroup`) multiport scattering matrices
     (`IsMatched`, `IsReciprocal`, `IsLossless`), together with the characterization of matched
     reciprocal $2N$-port networks by their $N \times N$ transmission scattering matrix
     $\bar{\mathbf{S}} = \mathbf{S}_{21}$ (`matchedReciprocalScattering`,
     `eq_matchedReciprocalScattering_iff`, `isLossless_matchedReciprocalScattering_iff`).
   * Elementary microwave components (Definitions 1–4): ideal interconnection (`interconnection`),
     phase shifter (`phaseShifter`, with $[0, 2\pi)$ periodicity `exists_canonical_phaseShifter`),
     permutation network (`permutationNetwork`), and hybrid coupler (`hybridCoupler`, with
     symmetry `hybridCoupler_isSymm`), together with their $2N \times 2N$ block scattering
     matrices and proofs of their unitarity.
   * Series and parallel connections (Definitions 5–6, `\label{def:series}`, `\label{def:parallel}`:
     `series`, `parallel`) and the inductive predicate `Implementable` (Definition 7,
     `\label{def:impl}`), preservation of unitarity (`Implementable.isLossless`), and
     non-implementability sanity checks (`not_implementable_zero`,
     `not_implementable_two_smul_one`).
2. **Characterization of Implementable Networks (Sections II-B & IV, Theorem 1)**:
   * Layered building blocks: diagonal phase matrices (`phaseDiagonal`, `\label{eq:phaseDiag}`),
     $2 \times 2$ transmission blocks (`block`, `\label{eq:Dellc}`, `\label{eq:block}`) and their
     three-stage series decomposition (`block_eq_series`), strided and adjacent-port layer
     block-diagonal matrices (`blockDiagonal`, `blockDiagonalAdjacent`, `\label{eq:Dell}`),
     `Layer`, and the recursive cascade products (`layered`, `layeredAdjacent`, `\label{eq:theor}`).
   * Sufficient condition (`implementable_if_layered`), necessary condition by structural induction
     over the six constructors of `Implementable` (`implementable_only_if_layered`), Section IV
     Theorem 1 (`implementable_iff_layered`), canonical $[0, 2\pi)$ phase range equivalence
     (`implementable_iff_layered_canonical`), literal adjacent-port Section II-B Theorem 1
     (`blockDiagonalAdjacent_eq_reindex_blockDiagonal`,
     `implementable_iff_layeredAdjacent_canonical`), and the full $2N \times 2N$ scattering-matrix
     characterization (`isMatched_isReciprocal_implementable_iff_exists_layered`).
3. **Implementing the Discrete Fourier Transform (Section V)**:
   * The $N \times N$ DFT transmission scattering matrix (`dft := Matrix.dftMatrix`), entrywise
     equivalence with the paper's formula (`dft_apply_eq`), symmetry (`dft_isSymm`), radix-2
     butterfly blocks (`butterfly`, `butterfly_eq_block`, `implementable_butterfly`), parallel
     two-port block assembly (`parallelBlocks`, `implementable_parallelBlocks`), the radix-2
     Cooley–Tukey decomposition (`dft_add_self_eq`), and the main DFT implementability theorem
     (`implementable_dft`) together with its strided and adjacent-port canonical layered
     decomposition corollaries (`exists_layered_dft`, `exists_layered_canonical_dft`,
     `exists_layeredAdjacent_canonical_dft`), unitarity (`isLossless_dft_two_pow`), and concrete
     $4 \times 4$ witness (`implementable_dft_four`).

## Module Organization

| Paper Section | Lean Module | Key Declarations (`Papers.arxiv_2610_04774.*`) |
|:--- |:--- |:--- |
| Sections II–IV Core Definitions (`\label{eq:S}`, Definitions 1–7, `\label{eq:theor}`–`\label{eq:block}`) | `Papers/arxiv-2610.04774/Defs.lean` | `Network`, `interconnection`, `phaseShifter`, `permutationNetwork`, `hybridCoupler`, `series`, `parallel`, `Implementable`, `milacOutput`, `IsMatched`, `IsReciprocal`, `IsLossless`, `matchedReciprocalScattering`, `phaseDiagonal`, `block`, `blockDiagonal`, `blockDiagonalAdjacent`, `Layer`, `layered`, `layeredAdjacent`, `Layer.InCanonicalRange` |
| Sections II-A & III Scattering Properties | `Papers/arxiv-2610.04774/Scattering.lean` | `implementable_one`, `Implementable.mul`, `Implementable.reindex_equiv_left_right`, `exists_canonical_phaseShifter`, `hybridCoupler_isSymm`, `eq_matchedReciprocalScattering_iff`, `isLossless_matchedReciprocalScattering_iff`, `isLossless_hybridCouplerScattering`, `Implementable.isLossless`, `not_implementable_zero`, `not_implementable_two_smul_one` |
| Sections II-B & IV (Theorem 1 `\label{the:1}`) | `Papers/arxiv-2610.04774/LayeredCharacterization.lean` | `block_eq_series`, `implementable_block`, `implementable_phaseDiagonal`, `implementable_blockDiagonal`, `implementable_if_layered`, `implementable_only_if_layered`, `implementable_iff_layered`, `implementable_iff_layered_canonical`, `blockDiagonalAdjacent_eq_reindex_blockDiagonal`, `implementable_iff_layeredAdjacent_canonical`, `isMatched_isReciprocal_implementable_iff_exists_layered` |
| Section V (DFT & Theorem `implementable_dft`) | `Papers/arxiv-2610.04774/DiscreteFourierTransform.lean` | `dft`, `dft_apply_eq`, `dft_one`, `butterfly`, `butterfly_eq_block`, `implementable_butterfly`, `dft_two`, `parallelBlocks`, `implementable_parallelBlocks`, `butterflyStage`, `dft_add_self_eq`, `implementable_dft`, `exists_layered_dft`, `exists_layered_canonical_dft`, `exists_layeredAdjacent_canonical_dft`, `isLossless_dft_two_pow`, `implementable_dft_four` |
| Top-level Paper Export | `Papers/arxiv-2610.04774.lean` | Re-exports all modules of `Papers.arxiv_2610_04774` |

## Related formalizations

- **Companion Lean formalization (Matteo Nerini, Xuekang Liu, Bruno Clerckx)** ([https://github.com/matteonerini/formalizing-analog-computing](https://github.com/matteonerini/formalizing-analog-computing)) — Original Lean formalization referenced in arXiv:2610.04774; this Lean 4 package is an independent AI-generated formalization from the paper.
