# Is Dimensionality a Barrier for Retrieval Models? (`arXiv:2605.23556v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Is Dimensionality a Barrier for Retrieval Models?*
- **Author(s)**: Kiril Bangachev, Guy Bresler, Jonathan Kogan, Yury Polyanskiy
- **Copyright**: Copyright © 2026 Kiril Bangachev, Guy Bresler, Jonathan Kogan, Yury Polyanskiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23556 (`arXiv:2605.23556v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, problems, facts, lemmas, propositions,
theorems, and corollaries of Kiril Bangachev, Guy Bresler, Jonathan Kogan, and Yury Polyanskiy,
*"Is Dimensionality a Barrier for Retrieval Models?"* (`arXiv:2605.23556v1`), across the main text
(`Introduction.tex`, `JL.tex`, `LowerBoundsv1.tex`, `Construction.tex`) and appendices
(`SimpleAppendix.tex`, `AppendixMissingConstruction.tex`, `MarginAlgebraic.tex`,
`SpectralAndSnk.tex`, `LargeMarginFromSparseCoding.tex`, `LowerBoundBeyondnchoosek.tex`,
`ProofsofMarginImportance.tex`, and the mathematical proposition in `FreeEmbedding.tex`).
(Section 5 / `FreeEmbedding.tex` §I.2, Figures 1–4, and `LLMs.tex` report empirical SGD/Adam
training runs and LLM prompt logs with no formal theorem statements.)

Six literal boundary or scaling edge cases in `arXiv:2605.23556v1` (`n ≥ 2` in `thm:JL`,
`min n N ≥ 2` in `thm:main`, non-constancy in `prop:rb`, `s < r` in `fact:betadistandpsherical`,
`n ≥ 2` for $I_n$, and `‖c‖₂` scaling in `thm:candestaocertificates`) are documented in
[Formalization Notes](#formalization-notes) with both compiling counterexamples and proved sharp repairs.

## Module Inventory

### `Papers.arxiv_2605_23556`

| Module | Source Coverage | Key Results |
| :--- | :--- | :--- |
| `Defs.lean` | `Introduction.tex`, `SimpleAppendix.tex` | `IsBinaryMatrix`, `IsKSparseMatrix`, `kSubsetIncidenceMatrix` ($S_{n,k}$), `IsMarginEmbedding`, `restrictedMargin`, `unrestrictedMargin`, `signRank`, `hasMarginEmbedding_succ_zero_bias` (`prop:rb`), convex-hull certificate (`lem:convexhullequivalentofmargin`). |
| `DimensionReduction.lean` | `Introduction.tex`, `JL.tex` | `exists_matrix_johnsonLindenstrauss` (`thm:JL`), `exists_empirical_avg_convexHull_le` (`thm:Murrayslemma`), `restrictedMargin_ge_one_sub_mul_unrestrictedMargin` (`thm:main`). |
| `SpectralBounds.lean` | `Introduction.tex`, `SpectralAndSnk.tex` | `unrestrictedMargin_le_spectral_inf` (`thm:spectralboundonmargincomplexity`), `tendsto_two_mul_sqrt_mul_unrestrictedMargin_kSubset` (`cor:sqrtkmargin`), `unrestrictedMargin_one_le` ($I_n$, $n \ge 2$). |
| `ImpossibilityBounds.lean` | `Introduction.tex`, `LowerBoundsv1.tex`, `LowerBoundBeyondnchoosek.tex` | `dim_ge_log_choose_div_weller` (`thm:spherepackinglbweller`), `exists_almostDisjoint_family` (`lem:largedisjointfamilies`), `norm_sum_smul_ge_l1_of_kSubset_embedding` (`lem:reductiontosparselowerbound`), `exists_universal_const_dim_ge_kSubset` (`thm:mainlowerbound`), `norm_sum_smul_ge_l1_of_shattered` (`lem:reductiontoVCdimension`), `dim_ge_of_shattered_almostDisjoint_family` (`rem:ksparsegeneralization`). |
| `SphericalConstruction.lean` | `Introduction.tex`, `Construction.tex`, `AppendixMissingConstruction.tex` | `map_sum_sq_first_coords_uniformSphereMeasure` (`fact:betadistandpsherical`), `betaMeasure_Iic_le` (`prop:betaconcentration`), `exists_gamma_ratio_rpow_bounds`, `restrictedMargin_ge_khatriRao` (`thm:main_construction`). |
| `SignRankAlgebraic.lean` | `Introduction.tex`, `MarginAlgebraic.tex` | `dualSignRank_le_signRank`, `signRank_le_two_mul_add_one`, `two_mul_add_one_le_signRank_kSubset` (`thm:signrankforsparse`), `restrictedMargin_two_mul_add_one_ge` (`cor:marginalgebraic`). |
| `SparseCodingMargin.lean` | `LargeMarginFromSparseCoding.tex` | `exists_dualCertificate_rip` (`thm:candestaocertificates`), `exists_gaussian_rip_high_prob` (`prop:candestaogaussianrip`), `exists_kSubset_margin_sqrt_from_rip` (`cor:sqrtkfromRIP`), `exists_normalized_inner_le_inv_sqrt_of_dualCertificate` (`rmk:candestaoinsufficient`). |
| `MarginImportance.lean` | `ProofsofMarginImportance.tex`, `FreeEmbedding.tex` | `compositional_generalization_of_margin` (`prop:margincompositional`), `downward_generalization_of_margin` (`prop:margindownward`), `robustness_of_margin` (`prop:marginrobustness`), `exists_margin_of_sigmoidLoss_lt_log_two` & `tendsto_div_log_sigmoidLoss` (`prop:marginsigmoid`), `exists_quantization_codebook_of_margin` (`prop:marginquantization`), `tendsto_infoNCELoss_atTop`. |

### Reusable `PaperLib` Modules

- `PaperLib/Statistics/HighDimensional/DualCertificate.lean`: Candès–Tao (2005) Lemma 2.2
  restricted-isometry dual certificate construction (`Matrix.IsRestrictedIsometry.exists_dualCertificate`,
  `exists_dualCertificate_card`).
- `PaperLib/Statistics/HighDimensional/GaussianVectorRIP.lean`: Baraniuk–Davenport–DeVore–Wakin
  (2008) / Candès–Tao (2005) Gaussian matrix RIP tail and existence bounds
  (`ProbabilityTheory.measureReal_isRestrictedIsometry_gaussianRIPMatrix_ge`,
  `ProbabilityTheory.exists_isRestrictedIsometry_gaussianRIPMatrix`).

## Formalization Notes

The following discrepancies were identified when formalizing the compiled LaTeX source of Kiril
Bangachev, Guy Bresler, Jonathan Kogan, and Yury Polyanskiy, *"Is Dimensionality a Barrier for
Retrieval Models?"* (`arXiv:2605.23556v1`). For each item, the Lean formalization includes both a
compiling counterexample on the literal source statement and a proved corrected theorem matching the
intended domain.

1. **Relative-bias reduction lower bound (`SimpleAppendix.tex:5-15`, `prop:rb`)**
   - *Compiled statement*: For every $A \in \{0, 1\}^{N \times n}$ admitting a margin-$m$,
     relative-bias-$\tau$ embedding in dimension $d$, there exists a relative-bias-$0$,
     margin-$\frac{m}{1 + |\tau|}$ embedding in dimension $d + 1$, and the statement asserts
     $\frac{m}{1 + |\tau|} \ge \frac{m}{2}$.
   - *Discrepancy*: The bound $|\tau| \le 1$ (proved at the end of the proof in
     `SimpleAppendix.tex`) requires that $A$ contain at least one $1$-entry (giving $\tau \le 1$)
     and at least one $0$-entry (giving $\tau \ge -1$). If $A$ is constant (for example, $A = 0$),
     arbitrary large relative bias $\tau$ is possible with positive margin $m$.
   - *Counterexample and repair (`Papers/arxiv_2605_23556/Defs.lean`)*:
     `not_hasMarginEmbedding_half_allZero_counterexample` constructs a $2 \times 2$ all-zero
     matrix with a margin-$3$, relative-bias-$4$ embedding in dimension $2$ where
     $\frac{3}{1 + |4|} = \frac{3}{5} < \frac{3}{2}$ and no margin-$\frac{3}{2}$, bias-$0$
     embedding exists in any dimension. `hasMarginEmbedding_succ_zero_bias` proves the
     $\frac{m}{1 + |\tau|}$ embedding unconditionally for all $A$, and
     `hasMarginEmbedding_succ_half_of_hasOne_hasZero` proves $\frac{m}{1 + |\tau|} \ge \frac{m}{2}$
     under the explicit hypotheses `∃ j i, A j i = 1` and `∃ j i, A j i = 0`.

2. **Beta law endpoint $s = r$ (`Construction.tex:5-11`, `fact:betadistandpsherical`)**
   - *Compiled statement*: States that for $z$ uniformly distributed on $\mathbb{S}^{r-1}$ and any
     $1 \le s \le r$, $z_1^2 + \cdots + z_s^2$ has distribution $\mathsf{Beta}(s/2, (r-s)/2)$ with
     the Gamma-ratio Beta density.
   - *Discrepancy*: At the upper endpoint $s = r$, $z_1^2 + \cdots + z_r^2 = \|z\|_2^2 = 1$ almost
     surely on $\mathbb{S}^{r-1}$, so the pushforward distribution is a Dirac point mass at $1$ and
     has no Lebesgue density (whereas the downstream `prop:betaconcentration` restricts to
     $2 \le s \le r - 2$).
   - *Counterexample and repair (`Papers/arxiv_2605_23556/SphericalConstruction.lean`)*:
     `not_hasDensity_sum_sq_all_coords_uniformSphereMeasure` proves on $\mathbb{S}^1$ ($r = s = 2$)
     that the pushforward measure of $\{1\}$ is $1$ while every `volume.withDensity f` assigns
     measure $0$ to $\{1\}$. `map_sum_sq_first_coords_uniformSphereMeasure` and `betaPDFReal_half_eq`
     prove the Beta law and explicit density for all $1 \le s < r$.

3. **Identity-matrix margin complexity bound at $n = 1$ (`SpectralAndSnk.tex:59-63`, Corollary after `cor:sqrtkmargin`)**
   - *Compiled statement*: States unconditionally that
     $\mathsf{m}^{\mathsf{rd}}(+\infty, I_n) \le \frac{n}{3n - 4}$.
   - *Discrepancy*: At $n = 1$, $I_1 = (1)$ trivially has $\mathsf{m}^{\mathsf{rd}}(+\infty, I_1) = 1$,
     whereas $\frac{1}{3(1) - 4} = -1$. In the proof, the dual matrix
     $J = \frac{1}{3n-4} I_n - \frac{2}{n(3n-4)} \mathbf{1}\mathbf{1}^\top$ requires $3n - 4 > 0$
     (i.e., $n \ge 2$) so that diagonal entries $\frac{n - 2}{n(3n - 4)}$ are nonnegative and
     off-diagonal entries $-\frac{2}{n(3n - 4)}$ are nonpositive (for $n = 2$, $J$ has zero
     diagonal and bound $\frac{2}{2} = 1$).
   - *Counterexample and repair (`Papers/arxiv_2605_23556/SpectralBounds.lean`)*:
     `unrestrictedMargin_one_fin1_counterexample` proves
     $\mathsf{m}^{\mathsf{rd}}(+\infty, I_1) = 1$ and $\neg (1 \le -1)$. `unrestrictedMargin_one_le`
     proves $\mathsf{m}^{\mathsf{rd}}(+\infty, I_n) \le \frac{n}{3n - 4}$ for all $n \ge 2$.

4. **Norm scaling and index typo in the RIP dual-certificate theorem (`LargeMarginFromSparseCoding.tex:19-30`, `thm:candestaocertificates`)**
   - *Compiled statement*: Part 1 writes $\langle U_j, V_i \rangle = c_j$ for $i \in T$ (index typo
     for $c_i$), and Part 3 writes $\|U_j\|_2 \le C(\delta_{3k})$ for a constant depending only on
     $\delta_{3k}$, omitting the linear scaling factor $\|c\|_2$.
   - *Discrepancy*: Without $\|c\|_2$, Part 3 is false whenever $\|c\|_2$ is large (for instance,
     for $V = I_3$, $T = \{0\}$, and $c = (M, 0, 0)$ with $M > C(\delta)$).
   - *Counterexample and repair (`Papers/arxiv_2605_23556/SparseCodingMargin.lean`,
     `PaperLib/Statistics/HighDimensional/DualCertificate.lean`)*:
     `not_dualCertificate_unscaled_norm_bound_counterexample` (and
     `Matrix.not_dualCertificate_norm_bound_without_vecL2Norm_fin3`) shows that for every $C$,
     there exist $(V, T, c)$ satisfying $(3|T|, 1/6)$-RIP where every interpolating vector $U$ has
     $\|U\|_2 > C$. `exists_dualCertificate_rip` and `Matrix.IsRestrictedIsometry.exists_dualCertificate`
     prove the sharp corrected bound $\|U\|_2 \le \frac{\sqrt{1 - \delta_{3k}}}{1 - 2\delta_{3k}} \|c\|_2$
     (together with $\|U\|_2 \le 3\|c\|_2$ for $\delta_{3k} \le 1/3$).

5. **Single-point boundary in the Johnson–Lindenstrauss target dimension (`JL.tex:5-9`, `thm:JL`)**
   - *Compiled statement*: States for any finite set $\mathcal{X} \subseteq \mathbb{R}^D$ of
     $n$ points and any $\epsilon > 0$, there exists a matrix
     $\Pi \in \mathbb{R}^{\frac{32 \log n}{\epsilon^2} \times D}$ preserving squared Euclidean norms
     within $[1 - \epsilon, 1]$ on $\mathcal{X}$, without assuming $n \ge 2$ (or $d \ge 1$).
   - *Discrepancy*: At $n = 1$, $\log 1 = 0$ evaluates the literal dimension expression
     $\frac{32 \log 1}{\epsilon^2}$ (and $\lceil 32 \log 1 / \epsilon^2 \rceil$) to $0$. Any
     $0 \times D$ matrix maps every vector to $0 \in \mathbb{R}^0$, violating
     $(1 - \epsilon)\|x\|_2^2 \le \|\Pi x\|_2^2$ whenever $x \neq 0$ and $\epsilon \in (0, 1)$.
   - *Counterexample and repair (`Papers/arxiv_2605_23556/DimensionReduction.lean`)*:
     `not_exists_matrix_johnsonLindenstrauss_fin1` verifies for $n = 1$, $D = 1$, $X = [e_0]$,
     and $\epsilon = 1/2$ that $\lceil 32 \log 1 / \epsilon^2 \rceil = 0$ and no $0 \times 1$
     matrix satisfies the two-sided norm bound. `exists_matrix_johnsonLindenstrauss` and
     `exists_matrix_johnsonLindenstrauss_finset` include the explicit hypothesis `n ≥ 2` (or
     `𝒮.card ≥ 2`), ensuring $\log n \ge \log 2 > 0$.

6. **Single-row or single-column boundary in the main theorem (`Introduction.tex:215-222`, `thm:main`)**
   - *Compiled statement*: States unconditionally for every $A \in \{0, 1\}^{N \times n}$ and
     $\epsilon > 0$ that there exists $C_\epsilon = O(\epsilon^{-4})$ such that
     $\mathsf{m}^{\mathsf{rd}}(C_\epsilon \cdot \mathsf{m}^{\mathsf{rd}}(+\infty, A)^{-2} \cdot \log(\min(n, N)), A) \ge (1 - \epsilon)\,\mathsf{m}^{\mathsf{rd}}(+\infty, A)$,
     without restricting to $\min(n, N) \ge 2$.
   - *Discrepancy*: When $\min(n, N) = 1$ (for instance $N = n = 1$ and $A = (1)$), we have
     $\mathsf{m}^{\mathsf{rd}}(+\infty, A) = 1$ and $\log(\min(n, N)) = \log 1 = 0$, so for
     every $C_\epsilon \in \mathbb{R}$ the literal dimension formula evaluates to $d = 0$ (and
     $\lceil 0 \rceil = 0$). Since no unit vectors exist in $\mathbb{R}^0$,
     $\mathsf{m}^{\mathsf{rd}}(0, A) = 0 < (1 - \epsilon)\,\mathsf{m}^{\mathsf{rd}}(+\infty, A)$
     for every $\epsilon \in (0, 1)$.
   - *Counterexample and repair (`Papers/arxiv_2605_23556/DimensionReduction.lean`)*:
     `not_restrictedMargin_ge_one_sub_mul_unrestrictedMargin_fin1` proves for $A = (1) \in \{0,1\}^{1 \times 1}$,
     $\epsilon = 1/2$, and every $C_\epsilon \in \mathbb{R}$ that $\lceil C_\epsilon \cdot \mathsf{m}^{\mathsf{rd}}(+\infty, A)^{-2} \log 1 \rceil = 0$
     and $\neg ((1 - \epsilon)\,\mathsf{m}^{\mathsf{rd}}(+\infty, A) \le \mathsf{m}^{\mathsf{rd}}(0, A))$.
     `restrictedMargin_ge_one_sub_mul_unrestrictedMargin` and
     `restrictedMargin_ceil_ge_one_sub_mul_unrestrictedMargin` add the explicit hypothesis
     `2 ≤ min n N`.
