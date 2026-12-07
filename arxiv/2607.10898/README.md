# Design Choices in Splitting-Based Self-Supervised Sparse-View CT Reconstruction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theoretical results from **`arXiv:2607.10898v1`**.

## Formalization Notes

The notes below record minor notation and index discrepancies encountered while formalizing the compiled LaTeX source of Gruber et al., *Design Choices in Splitting-Based Self-Supervised Sparse-View CT Reconstruction* (`arXiv:2607.10898v1`), together with their compiling Lean counterexamples and amended formulations in `namespace Papers.arxiv_2607_10898`.

### 1. Split-Indexed Refined Mask in $\mathcal{P}$-Invariant Inference (`manuscript.tex:235-263`)

- **Source location**: Section II-D3 (`\subsubsection{$\mathcal{P}$-invariant inference}`, `manuscript.tex:235-263` in `arXiv:2607.10898v1`).
- **Note**: The prose states that $\mathcal{P}$-invariant inference aggregates sub-reconstructions in sinogram space *"ensuring the $\Omega$-component is never averaged into itself and thus restoring $\mathcal{P}$-invariance"* (`manuscript.tex:232`) and concludes *"This inference is $\mathcal{P}$-invariant"* (`manuscript.tex:263`). However, the displayed formula (`manuscript.tex:242-246`),
  $$\hat{y}_{\bar{\Omega}} = \sum_{\Omega \in \mathcal{P}} \mathbf{M}_{\bar{\Omega}}\, \mathcal{A} \circ f_{\theta^*}\big((B \circ g^{\Omega^c})(\mathbf{M}_\Omega y)\big),$$
  uses a single unindexed refined mask $\mathbf{M}_{\bar{\Omega}}$ across all summands $\Omega \in \mathcal{P}$ and feeds $\mathbf{M}_\Omega y$ rather than the complementary measurements $\mathbf{M}_{\Omega^c} y$. When $\bar{\Omega} = \iota([m] \times [n])$ denotes the full set of observed angles in the refined grid (matching `manuscript.tex:250-257`, where $\bar{\Omega}^c$ is the unobserved refined complement averaged with factor $1 / |\mathcal{P}|$), summing unindexed $\mathbf{M}_{\bar{\Omega}}$ terms includes the $\Omega$-branch on $\iota(\Omega)$ itself, so the restriction to the coarse sinogram grid fails $\mathcal{P}$-invariance.
- **Lean counterexample**: `Papers.arxiv_2607_10898.not_isPartitionInvariant_restrict_invariantInferenceObservedRaw` (`Papers/arxiv_2607_10898/Inference.lean`) proves on a $2 \times 1$ sinogram with $r = 1$ that the verbatim unindexed sum `invariantInferenceObservedRaw` is not $\mathcal{P}$-invariant.
- **Formalized statement**: Indexing the refined observed support by each split $\iota(\Omega)$ (`refinedSupport hr Ω`) and evaluating the branch on the complementary measurements $\mathbf{M}_{\Omega^c} y$ (`invariantInferenceObserved` / `invariantInference`), as illustrated in Figure 1D of `arXiv:2607.10898v1`, restores exact $\mathcal{P}$-invariance on the embedded coarse sinogram grid, proved in `Papers.arxiv_2607_10898.isPartitionInvariant_restrict_invariantInferenceSinogram`.

### 2. Coordinate Order and Split Parameter in Joint Angular-Detector Splitting (`manuscript.tex:324, 400`)

- **Source location**: Section II-E2 (`Joint Angular and Detector Splitting`, `manuscript.tex:320-325`) and Section II-F (`manuscript.tex:400` in `arXiv:2607.10898v1`).
- **Note**:
  1. At `manuscript.tex:324`, the primary angular partition subsets for multi-partition splitting on $[m] \times [n]$ are written $\Omega_{\mathrm{ang}}^j = [m] \times \{\nu \in [m] \mid \nu \bmod s = j\}$ instead of $\{\nu \in [m] \mid \nu \bmod s = j\} \times [n]$ (compare `manuscript.tex:300`, $\Omega_{\mathrm{ang}}^i = \{j \in [m] \mid j \bmod d^2 = i\} \times [n]$). On rectangular sparse-view sinograms with $0 < m < n$, $[m] \times \{\nu \in [m] \mid \nu \bmod s = j\}$ leaves all detector columns $\nu \ge m$ uncovered and fails to partition $[m] \times [n]$; even when $m = n$, it coincides with the detector partition $\mathcal{P}_{\mathrm{det}}^s$ rather than isolating projection angles.
  2. At `manuscript.tex:400`, following Proposition II.1, the text remarks that for $K = 2$ with $\mathcal{P}_{\mathrm{ang}}^s$ and $\mathcal{P}_{\mathrm{det}}^s$, the intersection partition is identical to $\mathcal{P}_{\mathrm{lat}}^s$. Under Section II-E1's superscript convention (`manuscript.tex:273-292`), $\mathcal{P}_{\mathrm{lat}}^d$ denotes $d \times d$ patch residue classes ($d^2$ total parts), so intersecting an $s$-split angular partition with an $s$-split detector partition yields `latticePartition m n s` ($s^2$ parts), which matches $\mathcal{P}_{\mathrm{lat}}^d$ ($s = d^2$ total parts) when each directional partition uses $d$ splits (`s_dir = d`).
- **Lean counterexamples**:
  - `Papers.arxiv_2607_10898.biUnion_literalManuscript324AngularPart_ne_univ` (`Papers/arxiv_2607_10898/Partitions.lean`) proves that for $0 < m < n$, the union of the literal sets in `manuscript.tex:324` does not equal $[m] \times [n]$.
  - `Papers.arxiv_2607_10898.detectorSplitPartition_ne_latticePartition` proves for $2 \le s \le n$ on $n \times n$ sinograms that $\mathcal{P}_{\mathrm{det}}^s \cap \mathcal{P}_{\mathrm{det}}^s = \mathcal{P}_{\mathrm{det}}^s \neq \mathcal{P}_{\mathrm{lat}}^s$.
  - `Papers.arxiv_2607_10898.angularSplit_s_inf_detectorSplit_s_ne_latticePartition_d` proves for $d \ge 2$ and $d^2 \le \min(m, n)$ that intersecting $s = d^2$ angular splits with $s = d^2$ detector splits yields $d^4$ parts rather than the $d^2$ parts of $\mathcal{P}_{\mathrm{lat}}^d$.
- **Formalized statement**: Using the row-wise angular partition `angularSplitPartition m n s hs` ($\{j \in [m] \mid j \bmod s = a\} \times [n]$), `Papers.arxiv_2607_10898.angularSplitPartition_inf_detectorSplitPartition_eq_latticePartition` proves $\mathcal{P}_{\mathrm{ang}}^s \sqcap \mathcal{P}_{\mathrm{det}}^s = \mathcal{P}_{\mathrm{lat}}^s$ (`latticePartition m n s hs`), and `Papers.arxiv_2607_10898.isPartitionInvariant_latticePartition_of_angular_detector` proves that the 2-partition assembled mapping over $\mathcal{P}_{\mathrm{ang}}^d$ and $\mathcal{P}_{\mathrm{det}}^d$ is $\mathcal{P}_{\mathrm{lat}}^d$-invariant.

## Source & Attribution

- **Title**: *Design Choices in Splitting-Based Self-Supervised Sparse-View CT Reconstruction*
- **Author(s)**: Nadja Gruber, Lukas Neumann, Ander Biguri, Gyeongha Hwang, Markus Haltmeier, Johannes Schwab
- **Copyright**: Copyright © 2026 Nadja Gruber, Lukas Neumann, Ander Biguri, Gyeongha Hwang, Markus Haltmeier, Johannes Schwab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10898 (`arXiv:2607.10898v1`); arXiv cs.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, splitting geometries, preprocessing and inference operators, and numbered theoretical results in Section II (`Methods`, including Subsection II-F `Theoretical Analysis`) and the mathematical proofs in the Supplement (`supplement.tex:4-166`) of `arXiv:2607.10898v1`. Every formalized theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported `megatheorem` axioms and no unproved conjecture hypotheses.

Empirical deep-learning experiments, training curves, visual reconstructions, and quantitative metric tables on the synthetic LoDoPaB-CT dataset and the real-world 2DeteCT dataset (`manuscript.tex:457-760`, `supplement.tex:175-514`) are experimental benchmark evaluations rather than mathematical theorems and lie outside the scope of this formalization.

## Mathematical Overview and Module Mapping

All declarations reside in `namespace Papers.arxiv_2607_10898` and are exported by `Papers/arxiv_2607_10898.lean`:

| Source Section / Statement (`arXiv:2607.10898v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II-A–B: sinogram masks $\mathbf{M}_\Omega$, Hadamard masking, Frobenius geometry, $\Omega$- and $\mathcal{P}$-invariance, assembly map $f^{\mathcal{P}}$ | `Papers/arxiv_2607_10898/Defs.lean` | `sinogramMask`, `maskSinogram`, `sinogramMask_compl`, `frobeniusNormSq`, `frobeniusInner`, `sinogramToEuclidean`, `IsOmegaInvariant`, `IsPartitionInvariant`, `assembleMap`, `isPartitionInvariant_assembleMap` |
| Section II-C & III-A (`\label{sec:preprocessing}`, `manuscript.tex:513-528`): zero-filling and $3 \times 3$ convolution linear interpolation ($\kappa_{\mathrm{lat}}, \kappa_{\mathrm{ang}}, \kappa_{\mathrm{det}}$), training losses $\mathcal{L}^Y$ and $\mathcal{L}^X$ | `Papers/arxiv_2607_10898/Inference.lean` | `zeroFillPreproc`, `sinogramConv3x3`, `latticeKernel`, `angularKernel`, `detectorKernel`, `interpPreproc`, `dataDomainLoss`, `imageDomainLoss` |
| Section II-D: Direct Inference (D-inf), Average Inference (A-inf), non-invariance of D-inf and A-inf, refined angular grid embedding $\iota$, $\mathcal{P}$-invariant inference ($\mathcal{P}$-inf) | `Papers/arxiv_2607_10898/Inference.lean` | `directInference`, `averageInference`, `averageInferenceCompl`, `not_isPartitionInvariant_directInference_id`, `not_isPartitionInvariant_averageInference_twoPoint`, `not_isPartitionInvariant_averageInferenceCompl_threePoint`, `refinedEmbed`, `invariantInference`, `isPartitionInvariant_restrict_invariantInference`, `isPartitionInvariant_restrict_invariantInferenceSinogram` |
| Section II-E: regular and irregular lattice ($\mathcal{P}_{\mathrm{lat}}^d$), regular and irregular angular ($\mathcal{P}_{\mathrm{ang}}^d$), detector ($\mathcal{P}_{\mathrm{det}}^s$), and joint multi-partition splitting ($\mathcal{L}_{\mathrm{mult}}^d$) | `Papers/arxiv_2607_10898/Partitions.lean` | `latticePart`, `latticePartition`, `card_parts_latticePartition`, `angularPart`, `angularSplitPartition`, `angularPartition`, `detectorPart`, `detectorSplitPartition`, `IsIrregularLatticePartition`, `isIrregularLatticePartition_latticePartition`, `exists_strict_irregularLatticePartition`, `IsIrregularAngularPartition`, `jointAngularDetectorLoss`, `jointAngularDetectorLoss_eq_add_dataDomainLoss` |
| Section II-F, Proposition II.1 (`\label{assemble}`, `manuscript.tex:351-401`, proof `supplement.tex:4-21`): multi-partition invariance under intersection $\tilde{\mathcal{P}} = \bigwedge_{k=1}^K \mathcal{P}_k$ and $K = 2$ angular-detector recovery of $\mathcal{P}_{\mathrm{lat}}$ | `Papers/arxiv_2607_10898/Partitions.lean` | `intersectionFinpartition`, `mem_parts_intersectionFinpartition_iff`, `multiPartitionAssembledMap`, `isPartitionInvariant_multiPartitionAssembledMap`, `isPartitionInvariant_multiPartitionAssembledMap_fin`, `angularSplitPartition_inf_detectorSplitPartition_eq_latticePartition`, `isPartitionInvariant_latticePartition_of_angular_detector` |
| Section II-F, Theorem II.2 (`\label{expected_error}`, `manuscript.tex:404-446`, proof `supplement.tex:25-166`): expected data-domain minimization error decomposition under intra-angle correlated, inter-angle independent zero-mean Gaussian noise, plus concrete scintillator-correlated witness | `Papers/arxiv_2607_10898/ExpectedError.lean` | `sinogramForwardModel`, `IsAngleSaturated`, `indepFun_maskSinogram_compl_of_isAngleSaturated`, `expected_frobeniusNormSq_sub_eq_of_isAngleSaturated`, `expected_error_of_angleSaturatedPartition`, `expected_error_angularPartition`, `sum_parts_expected_noise_energy_eq`, `correlatedScintillatorMeasure`, `exists_correlated_scintillator_expected_error_witness` |

See `## Formalization Notes` for formalization notes on minor index and mask-notation discrepancies in `arXiv:2607.10898v1`.
