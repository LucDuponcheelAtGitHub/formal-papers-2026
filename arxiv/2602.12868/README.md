# Formalization of arXiv:2602.12868v1 — *A Complex Analogue of Spencer's Six Standard Deviations Theorem and the Complex Banach--Mazur Distance*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Complex Analogue of Spencer's Six Standard Deviations Theorem and the Complex Banach--Mazur Distance*
- **Authors**: Tomasz Kobos and Marin Varivoda
- **Copyright**: Copyright © 2026 Tomasz Kobos and Marin Varivoda (retained by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2602.12868](https://arxiv.org/abs/2602.12868) (`arXiv:2602.12868v1`, submitted 2026-02-13; compiled TeX source at `PaperArxiv.tex`, license metadata at `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode): `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: Both the source preprint and this adapted Lean 4 formalization are provided on an as-is basis without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode#s5](https://creativecommons.org/licenses/by/4.0/legalcode#s5)).
- **Modifications & Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2602_12868.lean`, `Papers/arxiv_2602_12868/*.lean`, and supporting general discrepancy / finite-dimensional Banach space modules in `PaperLib/Combinatorics/Discrepancy/` and `PaperLib/Analysis/BanachLocalTheory/`, together with `Papers/arxiv_2602_12868/README.md`, are an AI-generated formalization adapted from the source preprint, translating and formally verifying its mathematical statements, definitions, and proofs in Lean 4 (`v4.36.0`).
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Root module**: `Papers/arxiv_2602_12868.lean` (`Papers.arxiv_2602_12868`)
- **Foundations reused**:
  - `PaperLib.Combinatorics.Discrepancy` (`Basic`, `MartonTransport`, `PartialColoring`, `VectorSpencer`, `ComplexSpencer`): Marton transport-entropy inequality, Spencer's Six Standard Deviations Theorem (including $1 \le n \le 36$ concrete handling and $n > 36$ partial-coloring / entropy proof), `Discrepancy.ComplexSpencerConjectureAt`, `Discrepancy.ComplexSpencerConjecture`, and Parseval complex Hadamard lower bounds.
  - `PaperLib.Analysis.BanachLocalTheory` (`BanachMazur`, `ComplexLpDistance`): finite-dimensional `PiLp` strong-dual isometries and Banach–Mazur duality, matrix `PiLp` operator norms (`Matrix.piLpCLM`) and finite Riesz–Thorin interpolation, unnormalized complex DFT Hadamard matrices (`Matrix.dftHadamardMatrix`, `Matrix.dftMatrixOneBased`), and the open conjecture predicates `TauCeti.ComplexBanachMazurL1LInfConjectureAt`, `TauCeti.ComplexBanachMazurLpLqConjectureAt`, `TauCeti.ComplexBanachMazurLpLqConjecture`.
- **Completeness**: Complete formalization of all compiled definitions, theorems, lemmas, remarks, conjectures, and counterexamples in `PaperArxiv.tex` (`arXiv:2602.12868v1`), verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Open conjectures from Section 1 (`ComplexSpencerConjectureAt`, `ComplexBanachMazurL1LInfConjectureAt`, `ComplexBanachMazurLpLqConjectureAt`) appear as explicit `Prop` hypotheses on the paper's general-$n$ conditional implications and are proved unconditionally for $n = 2, 3$ (Complex Spencer and $\ell_1$–$\ell_\infty$) and $n = 2$ ($\ell_p$–$\ell_q$).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Discrepancy.ComplexSpencerConjectureAt`, `Discrepancy.ComplexSpencerConjecture` (`PaperLib.Combinatorics.Discrepancy.ComplexSpencer`), `TauCeti.ComplexBanachMazurL1LInfConjectureAt`, `TauCeti.ComplexBanachMazurLpLqConjectureAt`, `TauCeti.ComplexBanachMazurLpLqConjecture` (`PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance`), passed as explicit `Prop` hypotheses on the general-$n$ conditional implications (`Papers.arxiv_2602_12868.exists_unimodular_eq_sqrt_hadamard_of_complexSpencerConjectureAt`, `Papers.arxiv_2602_12868.complexBanachMazurL1LInfConjectureAt_of_complexSpencerConjectureAt`, `Papers.arxiv_2602_12868.complexBanachMazurL1LInfConjecture_of_complexSpencerConjecture`, `Papers.arxiv_2602_12868.exists_unimodular_mulVec_unimodular_of_complexBanachMazurL1LInfConjectureAt`).

## Mathematical Overview

1. **Preliminaries, Hadamard Matrices, Hall Class IV Order 16, and Remark 2.2 (`Preliminaries.lean`, `HallClassIV.lean`)**:
   - Exports Spencer's Six Standard Deviations Theorem (Theorem 1.1, `spencer_six_standard_deviations`), real and complex Hadamard Parseval identities (equation (1), `real_hadamard_parseval_sq`, `complex_hadamard_parseval_sq`), $\sqrt{n}$ lower bounds (`real_hadamard_discrepancy_ge_sqrt`, `complex_hadamard_discrepancy_ge_sqrt`), and Hajela's complex bound using real sign vectors (`hajela_complex_sign_discrepancy`, with explicit $12\sqrt{n}$ bound).
   - Proves the implication Conjecture 1.2 $\implies$ Conjecture 1.3 (`complexBanachMazurL1LInfConjectureAt_of_complexSpencerConjectureAt`, `complexBanachMazurL1LInfConjecture_of_complexSpencerConjecture`) and conditional equality attainment for complex Hadamard matrices (`exists_unimodular_eq_sqrt_hadamard_of_complexSpencerConjectureAt`).
   - Formalizes Lemma 2.1 (`complex_piLp_banachMazurDist_le`) and its real Hadamard analogue (`real_piLp_banachMazurDist_le_of_isHadamard`), constructs the $16 \times 16$ Hall Class IV real Hadamard matrix in `HallClassIV.lean` (`hallClassIVMatrix`, `isHadamard_hallClassIVMatrix`), and proves the sharper real bound $d_{BM}(\ell_1^{16}(\mathbb{R}), \ell_\infty^{16}(\mathbb{R})) \le 7/2$ (`banachMazurDist_real_l1_linfty_sixteen_le`).
   - Separately formalizes Remark 2.2, verifying both its conditional implication (`exists_unimodular_mulVec_unimodular_of_complexBanachMazurL1LInfConjectureAt`) and unconditional witnesses for $0$-based and $1$-based DFT matrices (`exists_unimodular_dft_mulVec_unimodular`, `exists_unimodular_dftOneBased_mulVec_unimodular`).

2. **Two-Dimensional Theory and Higher-Dimensional Counterexamples (`TwoDim.lean`, `HigherDimCounterexample.lean`)**:
   - Proves Conjecture 1.2 for $n = 2$ via the two-semicircle argument on $S^1$ (`complexSpencer_two`, `complexSpencer_two_family`, `complexSpencerConjectureAt_two`).
   - Proves the maximal-volume bound $|\det A| \le n^{n/2}$ whenever $\|A\|_{1 \to \infty} \le 1$ with equality for complex Hadamard matrices (`norm_det_le_rpow_of_opNorm_one_top_le_one`, `norm_det_eq_of_isHadamard`, `opNorm_piLpCLM_one_top_eq_of_isHadamard`), as well as the $2$-dimensional $\mathcal{B}_\infty^2(\mathbb{C}) \subseteq \mathcal{B}_1^2(\mathbb{C})$ maximal-volume bound $|\det A| \le 1/4$ (`norm_det_le_quarter_of_opNorm_top_one_le_one`) attained at $\frac{1}{2} I_2$ (`opNorm_piLpCLM_top_one_half_one`, `norm_det_half_one`, `exists_opNorm_top_one_le_one_norm_det_eq_quarter`).
   - Proves Lemma 3.1 (`norm_piLpCLM_top_one_ge_two_sqrt_det`: $\|A\|_{\infty \to 1} \ge 2\sqrt{|\det A|}$ for $2 \times 2$ complex matrices) and deduces the full $2$-dimensional $\ell_p$–$\ell_q$ conjecture (`complexBanachMazurLpLqConjectureAt_two`, `complexBanachMazurL1LInfConjectureAt_two`).
   - In `HigherDimCounterexample.lean`, verifies Remark 3.2 rigorously without floating-point assumptions: rational interval arithmetic (`QRat`), stereographic rational parameterization of $S^1$, and binary partition certificate trees (`CertTree`) certify `1 < ‖A₃Raw.det‖` and `‖Matrix.piLpCLM ℂ ⊤ 1 A₃Raw‖ ≤ 29999 / 10000 < 3` on the exact $4$-decimal-digit matrix `A₃Raw`, and induction extends the strict counterexample `‖A‖_{∞ → 1} < n |det A|^{1/n}` to every $n \ge 3$ (`exists_matrix_norm_top_one_lt_card_mul_det`, `exists_matrix_norm_top_one_lt_card_mul_det_rpow`).

3. **Toric Bodies, Nine-Point Grid, Orbit Partition, and Three-Dimensional Complex Spencer (`ToricBodies.lean`, `GridOrbits.lean`, `ThreeDim.lean`, `MainTheorem.lean`)**:
   - Defines the $2$-torus `Torus2`, `toricPoint`, `cInner`, unimodular vectors `IsUnimodularVec`, open and closed toric bodies `toricBody` / `closedToricBody`, the $9$-point grid `toricGrid`, and `IsToricBodyType`.
   - Proves closed covering examples (`closedToricBody_dft_cover`, `closedToricBody_strip_cover`), expansion to at most one non-unit coordinate (Lemma 4.2, `exists_atMostOne_lt_one_toricBody_subset`), translation equivariance (`exists_torus_shift_mul_unimodular`), grid placement (Lemma 4.3, `exists_unimodular_mul_toricBody_inter_grid_card_le_one`, together with the boundary characterization at `(0, 0)` and non-membership of `(1, 1)`), horizontal line type forcing (Lemma 4.5, `norm_one_lt_one_of_horizontal_line_subset_toricBody`), and the opposite-sign quadratic-trigonometric obstruction (Lemma 4.6, `not_exists_angle_opposite_sign_quad_ineq`).
   - In `GridOrbits.lean`, formalizes the six grid symmetries (`gridTransformEquiv`), exact orbit partition of all $\binom{9}{4} = 126$ four-element grid subsets into pairwise disjoint Classes $1$–$4$ (`grid4_mem_classes`, `disjoint_class1Grid_class2Grid`–`disjoint_class3Grid_class4Grid`) of exact cardinalities $27, 18, 54, 27$ (`class1Grid_card`–`class4Grid_card`), pairwise intersection of Class 1 (`class1Grid_inter_nonempty`), the $5$-subset obstruction (`exists_mem_class234_of_card_five`), and explicit Class 1 coverability (`isGridCoverable_rep1Grid`, `isGridCoverable_of_mem_class1Grid`).
   - In `ThreeDim.lean`, proves non-coverability of Classes 2, 3, and 4 (`not_isGridCoverable_rep2Grid`, `not_isGridCoverable_rep3Grid`, `not_isGridCoverable_rep4Grid`, `not_isGridCoverable_of_mem_class234`), the exact Class 1 coverability characterization (`isGridCoverable_iff_mem_class1Grid`), `torus_not_subset_three_toricBodies`, and `complexSpencerConjectureAt_three`.
   - In `MainTheorem.lean`, verifies the non-unimodular equality family `exists_not_isUnimodularVec_discrepancy_eq_sqrt_three`, deduces `complexBanachMazurL1LInfConjectureAt_three` ($d_{BM}(\ell_1^3(\mathbb{C}), \ell_\infty^3(\mathbb{C})) = \sqrt{3}$), and assembles Theorem 1.5 (`main_theorem`).

## Source-to-Lean Correspondence

| Paper Item (`PaperArxiv.tex`, `arXiv:2602.12868v1`) | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, $\ell_p^n$, $\langle \cdot, \cdot \rangle$, Hadamard (`ll. 105–109`) | `ToricBodies`, `PaperLib` | `Papers.arxiv_2602_12868.cInner`, `Matrix.piLpCLM`, `TauCeti.banachMazurDist`, `Matrix.IsHadamard` |
| Sec. 1, Theorem 1.1 (`ll. 113–116`) | `Preliminaries` | `Papers.arxiv_2602_12868.spencer_six_standard_deviations` |
| Sec. 1, Parseval identity (1) (`ll. 118–123`) | `Preliminaries` | `Papers.arxiv_2602_12868.real_hadamard_parseval_sq`, `Papers.arxiv_2602_12868.real_hadamard_discrepancy_ge_sqrt` |
| Sec. 1, Hajela complex bound (`l. 129`) | `Preliminaries` | `Papers.arxiv_2602_12868.hajela_complex_sign_discrepancy` |
| Sec. 1, Conjecture 1.2 (`ll. 133–138`) | `Preliminaries`, `PaperLib`, `MainTheorem` | `Discrepancy.ComplexSpencerConjectureAt`, `Discrepancy.ComplexSpencerConjecture`, `complex_hadamard_discrepancy_ge_sqrt`, `exists_unimodular_eq_sqrt_hadamard_of_complexSpencerConjectureAt`, `exists_not_isUnimodularVec_discrepancy_eq_sqrt_three` |
| Sec. 1, Conjecture 1.3 & Conjecture 1.2 $\implies$ Conjecture 1.3 (`ll. 151–169`) | `Preliminaries`, `PaperLib` | `TauCeti.ComplexBanachMazurL1LInfConjectureAt`, `complexBanachMazurL1LInfConjectureAt_of_complexSpencerConjectureAt`, `complexBanachMazurL1LInfConjecture_of_complexSpencerConjecture` |
| Sec. 1, Conjecture 1.4 (`ll. 173–181`) | `PaperLib` | `TauCeti.ComplexBanachMazurLpLqConjectureAt`, `TauCeti.ComplexBanachMazurLpLqConjecture` |
| Sec. 1, Theorem 1.5 (`ll. 186–188`) | `MainTheorem` | `Papers.arxiv_2602_12868.main_theorem` |
| Sec. 2, DFT Hadamard & Lemma 2.1 (`ll. 195–227`) | `Preliminaries`, `PaperLib` | `Papers.arxiv_2602_12868.exists_complex_hadamard`, `Papers.arxiv_2602_12868.complex_piLp_banachMazurDist_le` |
| Sec. 2, Real Hadamard & Hall Class IV (`l. 229`) | `Preliminaries`, `HallClassIV` | `Papers.arxiv_2602_12868.real_piLp_banachMazurDist_le_of_isHadamard`, `Papers.arxiv_2602_12868.hallClassIVMatrix`, `Papers.arxiv_2602_12868.banachMazurDist_real_l1_linfty_sixteen_le` |
| Sec. 2, Remark 2.2 (`ll. 234–238`) | `Preliminaries` | `Papers.arxiv_2602_12868.exists_unimodular_mulVec_unimodular_of_complexBanachMazurL1LInfConjectureAt`, `Papers.arxiv_2602_12868.exists_unimodular_dft_mulVec_unimodular`, `Papers.arxiv_2602_12868.exists_unimodular_dftOneBased_mulVec_unimodular` |
| Sec. 3, Conjecture 1.2 for $n = 2$ (`ll. 246–252`) | `TwoDim` | `Papers.arxiv_2602_12868.complexSpencer_two`, `Papers.arxiv_2602_12868.complexSpencer_two_family`, `Papers.arxiv_2602_12868.complexSpencerConjectureAt_two` |
| Sec. 3, Max-volume $\mathcal{B}_1^n \subseteq \mathcal{B}_\infty^n$ & $\mathcal{B}_\infty^2 \subseteq \mathcal{B}_1^2$ (`ll. 254–256`) | `TwoDim` | `Papers.arxiv_2602_12868.norm_det_le_rpow_of_opNorm_one_top_le_one`, `Papers.arxiv_2602_12868.norm_det_eq_of_isHadamard`, `Papers.arxiv_2602_12868.opNorm_piLpCLM_one_top_eq_of_isHadamard`, `Papers.arxiv_2602_12868.norm_det_le_quarter_of_opNorm_top_one_le_one`, `Papers.arxiv_2602_12868.exists_opNorm_top_one_le_one_norm_det_eq_quarter` |
| Sec. 3, Lemma 3.1 (`ll. 258–281`) | `TwoDim` | `Papers.arxiv_2602_12868.norm_piLpCLM_top_one_ge_two_sqrt_det` |
| Sec. 3, Conjecture 1.4 / 1.3 for $n = 2$ (`ll. 285–299`) | `TwoDim` | `Papers.arxiv_2602_12868.complexBanachMazurLpLqConjectureAt_two`, `Papers.arxiv_2602_12868.complexBanachMazurL1LInfConjectureAt_two` |
| Sec. 3, Remark 3.2 for $n \ge 3$ (`ll. 306–333`) | `HigherDimCounterexample` | `Papers.arxiv_2602_12868.A₃Raw`, `Papers.arxiv_2602_12868.one_lt_norm_det_A₃Raw`, `Papers.arxiv_2602_12868.norm_piLpCLM_top_one_A₃Raw_le`, `Papers.arxiv_2602_12868.exists_matrix_norm_top_one_lt_card_mul_det`, `Papers.arxiv_2602_12868.exists_matrix_norm_top_one_lt_card_mul_det_rpow` |
| Sec. 4, Definition 4.1, $\mathcal{G}$, closed covers (`ll. 341–417`) | `ToricBodies` | `Papers.arxiv_2602_12868.toricBody`, `Papers.arxiv_2602_12868.closedToricBody`, `Papers.arxiv_2602_12868.toricGrid`, `Papers.arxiv_2602_12868.closedToricBody_dft_cover`, `Papers.arxiv_2602_12868.closedToricBody_strip_cover`, `Papers.arxiv_2602_12868.exists_torus_shift_mul_unimodular` |
| Sec. 4, Lemma 4.2 (`ll. 422–441`) | `ToricBodies` | `Papers.arxiv_2602_12868.exists_atMostOne_lt_one_toricBody_subset` |
| Sec. 4, Lemma 4.3 (`ll. 446–505`) | `ToricBodies` | `Papers.arxiv_2602_12868.exists_unimodular_mul_toricBody_inter_grid_card_le_one`, `Papers.arxiv_2602_12868.gridPoint_zero_mem_toricBody_gridPlacement_iff`, `Papers.arxiv_2602_12868.toricGrid_disjoint_toricBody_gridPlacement_zero` |
| Sec. 4, Definition 4.4 & Lemma 4.5 (`ll. 510–534`) | `ToricBodies` | `Papers.arxiv_2602_12868.IsToricBodyType`, `Papers.arxiv_2602_12868.norm_one_lt_one_of_horizontal_line_subset_toricBody` |
| Sec. 4, Lemma 4.6 (`ll. 538–577`) | `ToricBodies` | `Papers.arxiv_2602_12868.not_exists_angle_opposite_sign_quad_ineq` |
| Sec. 4, Orbit partition & $n = 3$ proof (`ll. 582–789`) | `GridOrbits`, `ThreeDim`, `MainTheorem` | `Papers.arxiv_2602_12868.gridTransformEquiv`, `Papers.arxiv_2602_12868.class1Grid_card`–`class4Grid_card`, `Papers.arxiv_2602_12868.grid4_mem_classes`, `Papers.arxiv_2602_12868.class1Grid_inter_nonempty`, `Papers.arxiv_2602_12868.exists_mem_class234_of_card_five`, `Papers.arxiv_2602_12868.isGridCoverable_rep1Grid`, `Papers.arxiv_2602_12868.isGridCoverable_of_mem_class1Grid`, `Papers.arxiv_2602_12868.not_isGridCoverable_rep2Grid`, `Papers.arxiv_2602_12868.not_isGridCoverable_rep3Grid`, `Papers.arxiv_2602_12868.not_isGridCoverable_rep4Grid`, `Papers.arxiv_2602_12868.isGridCoverable_iff_mem_class1Grid`, `Papers.arxiv_2602_12868.torus_not_subset_three_toricBodies`, `Papers.arxiv_2602_12868.complexSpencerConjectureAt_three`, `Papers.arxiv_2602_12868.complexBanachMazurL1LInfConjectureAt_three` |

## Formalization Notes

Four local statement and proof-step discrepancies in `PaperArxiv.tex` (`arXiv:2602.12868v1`) were identified during formalization, each paired with a formal counterexample and sharp repaired theorem in `Papers.arxiv_2602_12868.Errata` (as well as `ToricBodies` and `ThreeDim`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 3 (`PaperArxiv.tex`, `arXiv:2602.12868v1`, `line 254`) — Column-Norm Bound**:
   - **Observation**: For a linear operator $A : \mathbb{C}^n \to \mathbb{C}^n$ satisfying $\|A\|_{1 \to \infty} \le 1$, the inline chain writes $\|A(e_i)\|_2 \le \sqrt{n}\,\|A(e_i)\|_\infty \le 1$ before applying Hadamard's determinant inequality to conclude $|\det A| \le n^{n/2}$. For $n \ge 2$, the right-hand bound $\le 1$ omits a factor of $\sqrt{n}$: $\sqrt{n}\,\|A(e_i)\|_\infty$ can be as large as $\sqrt{n}$, and $\|A(e_i)\|_2 = \sqrt{n} > 1$ for any $n \times n$ complex Hadamard matrix.
   - **Lean counterexamples**:
     - `Papers.arxiv_2602_12868.erratum_line254_counterexample_id`: for every $n \ge 2$, the identity matrix $A = I_n$ satisfies $\|I_n\|_{1 \to \infty} \le 1$, yet $\sqrt{n}\,\|I_n(e_0)\|_\infty = \sqrt{n} > 1$.
     - `Papers.arxiv_2602_12868.erratum_line254_counterexample_hadamard`: for every $n \ge 2$, the unnormalized DFT matrix $F_n$ (`Matrix.dftHadamardMatrix n`) satisfies $\|F_n\|_{1 \to \infty} \le 1$, yet $\|F_n(e_0)\|_2 = \sqrt{n} > 1$.
   - **Repaired statement**: `Papers.arxiv_2602_12868.erratum_line254_repaired` proves $\|A(e_j)\|_2 \le \sqrt{n}\,\|A(e_j)\|_\infty \le \sqrt{n}$ for every $n \ge 1$, every $A$ with $\|A\|_{1 \to \infty} \le 1$, and every column $j$, which directly yields Hadamard's bound $|\det A| \le n^{n/2}$ (`Papers.arxiv_2602_12868.norm_det_le_rpow_of_opNorm_one_top_le_one`).

2. **Section 4 (`PaperArxiv.tex`, `arXiv:2602.12868v1`, `line 504`) — Remark After Lemma 4.3 (Grid Placement)**:
   - **Observation**: For $b \in [0, 1]$ and $v = (b, u, \overline{u})$ with $u = \exp(i(\arccos(b/2) - \pi/3))$, the remark states that the open toric body $B(v)$ contains the grid point determined by $(k, l) = (1, 1)$ iff $b > 0$. As shown in Case 1 (`lines 465–471`), `gridPoint (1, 1)` (corresponding to $(1, \omega, \omega)$, or $(2, 1)$ after the $-k \mapsto k$ reindexing on `line 457`) has squared inner-product norm identically $3$ for all $b \in [0, 1]$ and never lies in $B(v)$; likewise, if $(k, l) = (1, 1)$ denotes the post-reindexing pair of Case 4 (`lines 485–491`), `gridPoint (2, 1)` has squared norm $3 + \frac{3}{2}b(b - \sqrt{12 - 3b^2}) \le 3$ and never lies in $B(v)$. The unique candidate point from `line 453` is instead $(k, l) = (0, 0)$ (determining $(1, 1, 1)$).
   - **Lean counterexamples**: `Papers.arxiv_2602_12868.gridPoint_one_one_notMem_toricBody_gridPlacement` (`ToricBodies.lean`), `Papers.arxiv_2602_12868.erratum_line504_counterexample`, and `Papers.arxiv_2602_12868.erratum_line504_counterexample_half` (`Errata.lean`) prove that for all $b \in [0, 1]$ (and explicitly at $b = 1/2 > 0$), both `gridPoint (1, 1)` and `gridPoint (2, 1)` lie outside `toricBody ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)]`.
   - **Repaired statement**: `Papers.arxiv_2602_12868.gridPoint_zero_mem_toricBody_gridPlacement_iff` (`ToricBodies.lean`) and `Papers.arxiv_2602_12868.erratum_line504_repaired` (`Errata.lean`) prove that `gridPoint (0, 0)` belongs to `toricBody ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)]` iff $b > 0$, and that for $b = 0$ the open toric body is disjoint from the $9$-point grid (`Papers.arxiv_2602_12868.toricGrid_disjoint_toricBody_gridPlacement_zero`).

3. **Section 4 (`PaperArxiv.tex`, `arXiv:2602.12868v1`, `lines 743–747`) — Class 4 Type 2 Sign Deduction**:
   - **Observation**: In the subcase $b \in [0, 1]$, $x = \cos\gamma \ge 0$, $y = \cos(\gamma + 2\pi/3) \ge 0$, $z = \cos(\gamma + \pi/3) \ge 0$, $t = \cos(\omega + 4\pi/3) > 1/2$, and $w = \cos(\omega + 2\pi/3) \in (-1/2, 1/2)$, `lines 744–746` deduce from inequalities 1 and 3 (`lines 732, 734`) that $-z > (-b + \sqrt{3(4 - b^2)})/4 \ge 1/2$, contradicting that $x$ and $-z$ are cosines of angles differing by $120^\circ$. However, $z \ge 0$ forces $-z \le 0 < 1/2$, and inequality 3 ($4z^2 - 4bwz + b^2 > 3$) with $z \ge 0$ and $w \ge -1/2$ instead yields $+z > (-b + \sqrt{3(4 - b^2)})/4 \ge 1/2$, which does not contradict $x > 1/2$.
   - **Lean counterexample**: `Papers.arxiv_2602_12868.erratum_lines743_747_counterexample` (`Errata.lean`) verifies at $b = 1$, $\gamma = -\pi/4$, $\omega = -13\pi/12$ that $x, y, z > 0$, $w = (\sqrt{3} - 1)\sqrt{2}/4 \in (-1/2, 1/2)$, $t = \sqrt{2}/2 > 1/2$, and inequalities 1, 2, and 3 all hold strictly ($4x^2 + 4bwx + b^2 > 3$, $4x^2 + 4btx + b^2 > 3$, $4z^2 - 4bwz + b^2 > 3$), yet $-z = -(\sqrt{3} + 1)\sqrt{2}/4 < 0 < 1/2$.
   - **Repaired statement**: `Papers.arxiv_2602_12868.erratum_lines743_747_repaired` and `Papers.arxiv_2602_12868.erratum_lines743_747_branch_repaired` (`Errata.lean`) prove the positive-sign deductions $x > (-b + \sqrt{3(4 - b^2)})/4 \ge 1/2$ and $z > (-b + \sqrt{3(4 - b^2)})/4 \ge 1/2$. In `ThreeDim.lean` (`Papers.arxiv_2602_12868.not_isGridCoverable_rep4Grid`), the full $x \ge 0, y \ge 0$ branch (as well as $t \in (-1/2, 1/2)$ with $x \ge 0, z < 0$) is closed directly from inequalities 1 and 4 (respectively 2 and 3) via the elliptic-pair identity $4u^2 v^2 (U^2 + UV + V^2 - 3/4) = (u - v)^2 (1 + 2uv) \ge 0$ on $u^2 + uv + v^2 = 3/4$ with $U = (1 - 2u^2)/(2u)$ and $V = (1 - 2v^2)/(2v)$, so Class 4 Type 2 impossibility holds unconditionally.

4. **Section 4 (`PaperArxiv.tex`, `arXiv:2602.12868v1`, `line 786`) — Class 4 Type 1 Interval Exclusion**:
   - **Observation**: For $t = \cos\omega$ and $w = \cos(\omega - 2\pi/3)$, `line 786` states that $t$ and $w$ cannot both belong to the closed interval $[-1/2, 1/2]$ and branches on $t \notin [-1/2, 1/2]$. At $\omega = \pi/3$, both $t$ and $w$ equal $1/2 \in [-1/2, 1/2]$ (and at $\omega = 4\pi/3$, both equal $-1/2$). The true exclusion for cosines of angles differing by $120^\circ$ is the open interval $(-1/2, 1/2)$, which suffices for the remainder of the proof since Lemma 4.6 applies on $[-1, 1] \setminus (-1/2, 1/2)$.
   - **Lean counterexample**: `Papers.arxiv_2602_12868.erratum_line786_counterexample` (`Errata.lean`) proves that at $\omega = \pi/3$, both $\cos\omega$ and $\cos(\omega - 2\pi/3)$ lie in $[-1/2, 1/2]$.
   - **Repaired statement**: `Papers.arxiv_2602_12868.erratum_line786_repaired` (`Errata.lean`) proves that for all $\omega \in \mathbb{R}$, $\cos\omega$ and $\cos(\omega - 2\pi/3)$ cannot both belong to $(-1/2, 1/2)$, matching the hypothesis used in `Papers.arxiv_2602_12868.not_isGridCoverable_rep4Grid` (`ThreeDim.lean`) and `Papers.arxiv_2602_12868.not_exists_angle_opposite_sign_quad_ineq` (`ToricBodies.lean`).

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2602_12868/Preliminaries.lean` | 682 |
| `Papers/arxiv_2602_12868/HallClassIV.lean` | 877 |
| `Papers/arxiv_2602_12868/TwoDim.lean` | 736 |
| `Papers/arxiv_2602_12868/HigherDimCounterexample.lean` | 1,332 |
| `Papers/arxiv_2602_12868/ToricBodies.lean` | 1,003 |
| `Papers/arxiv_2602_12868/GridOrbits.lean` | 893 |
| `Papers/arxiv_2602_12868/ThreeDim.lean` | 735 |
| `Papers/arxiv_2602_12868/MainTheorem.lean` | 110 |
| `Papers/arxiv_2602_12868/Errata.lean` | 389 |
| `Papers/arxiv_2602_12868.lean` | 153 |
| **Total (`Papers/arxiv_2602_12868*`)** | **6,910** |

## Verification

```bash
lake build PaperLib.Combinatorics.Discrepancy.Basic PaperLib.Combinatorics.Discrepancy.ComplexSpencer PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance
lake exe runLinter --no-build PaperLib.Combinatorics.Discrepancy.Basic PaperLib.Combinatorics.Discrepancy.ComplexSpencer PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance
```
