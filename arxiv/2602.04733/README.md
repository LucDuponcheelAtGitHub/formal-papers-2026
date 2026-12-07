# Formalization of `arXiv:2602.04733v2`: Comparison of Hyperbolic Metric and Triangular Ratio Metric in a Square

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled source `Kushaeva_Nasyrov_25_05_2026arx.tex` (`arXiv:2602.04733v2`). Each discrepancy is accompanied by a compiling counterexample on the genuine mathematical objects in [`ErrataCounterexamples.lean`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) or [`MaximumPrinciple.lean`](Papers/arxiv_2602_04733/MaximumPrinciple.lean), together with the verified correction used in the formalization under standard Lean axioms.

### 1. Proof of Lemma 3 (Line 331): Sign of the Holomorphic Factor on $G_1$

- **Compiled statement**: Line 331 displays
  $$\frac{f(x) - f(y)}{x - y}\,\frac{y - \overline{x} - 2i}{f(y) - \overline{f(x)}}$$
  as a holomorphic function on $G_1$ whose modulus agrees with the quotient in eq. (9) via eq. (5).
- **Counterexample**: Because $|x - \overline{y} + 2i| = |\overline{x - \overline{y} + 2i}| = |y - \overline{x} + 2i| \ne |y - \overline{x} - 2i|$, [`erratum_line331_holomorphic_factor_sign`](Papers/arxiv_2602_04733/MaximumPrinciple.lean) verifies at $x = -i/2 \in \triangle AOD$ and $y = -3i/4 \in \operatorname{int}(G_1)$ that the modulus of the expression with $y - \overline{x} - 2i$ differs from $\tanh(\rho_K(x, y)/2) / s_K(x, y)$.
- **Formalization repair**: [`holoG1`](Papers/arxiv_2602_04733/MaximumPrinciple.lean) uses `y - conj x + 2 * I`, whose modulus matches `ratioExt x y` on `regionG1 x` ([`norm_holoG1_eq_ratioExt`](Papers/arxiv_2602_04733/MaximumPrinciple.lean)).

### 2. Proof of Lemma 3 (Lines 336, 340): Frontier-Segment Index Range for $G_1$

- **Compiled statement**: Lines 336 and 340 state that for $y \in G_1$, the maximum of $g(y)$ can only be attained on $\Sigma_k$ for $3 \le k \le 5$ (or on the lower side $AD$).
- **Counterexample**: Inside $K$, $G_1$ is bounded by $\Sigma_1 = Ap$, $\Sigma_4 = Dq$, and $\Sigma_5 = pq$, not $\Sigma_3 = Cq$. For $x = -i/2 \in \triangle AOD$, [`erratum_frontier_openG1_not_subset_sigma345`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) exhibits the midpoint $z = \frac{1}{2}A + \frac{1}{2}p(x) \in \partial(\operatorname{int} G_1) \cap K$ lying on $\Sigma_1$ and outside $\Sigma_3 \cup \Sigma_4 \cup \Sigma_5$.
- **Formalization repair**: [`frontier_openG1_subset`](Papers/arxiv_2602_04733/Regions.lean) establishes $\partial(\operatorname{int} G_1) \subseteq AD \cup \Sigma_1 \cup \Sigma_4 \cup \Sigma_5$, and the maximum-principle reduction [`lemma_t3_continuousExt`](Papers/arxiv_2602_04733/MaximumPrinciple.lean) handles all four subregions symmetrically.

### 3. Lemmas 3 and 4 & Line 428: Attainment on the Diagonal and $0 < a < 1$

- **Compiled statement**: Lemma 3 (lines 309–316) states that for fixed $x \in \triangle AOD$, the maximum of eq. (9) is attained at a point $y \in \bigcup_{k=1}^5 \Sigma_k$. Lemma 4 (lines 345–347) states that the global maximum of eq. (9) is attained at a pair $(x, y)$ with $x \in \triangle AOD$ and $y \in \Sigma_5^x$, and line 428 then assumes $0 < a < 1$ where $a = -\operatorname{Im} x$.
- **Counterexamples**:
  - At $x = 0 \in \triangle AOD$, $\Sigma_5^0 = \{0\}$ ([`erratum_segSigma5_zero`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean)), every off-diagonal point $y \in \bigcup_{k=1}^5 \Sigma_k \cap K$ satisfies $\tanh(\rho_K(0, y)/2)/s_K(0, y) < C(\lambda_0)$ ([`erratum_ratio_zero_lt_Clambda0_of_mem_sigmaUnion`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean)), and along the real conformal ray $w = f(s)$ ($s \to 0^+$) the quotient tends to $C(\lambda_0)$ ([`erratum_tendsto_ratio_zero_squareMap_real`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean)). Consequently, no point $y \in \bigcup_{k=1}^5 \Sigma_k \cap K$ attains the off-diagonal supremum at $x = 0$ ([`erratum_lemma_t3_x_eq_zero`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean), [`erratum_lemma_t3_x_eq_zero_all`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean)).
  - Globally, every off-diagonal pair $(x, y)$ with $x \in \triangle AOD$ and $y \in \Sigma_5^x$ has quotient strictly below $C(\lambda_0)$ ([`erratum_ratio_lt_Clambda0_of_mem_segSigma5`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean)), so no off-diagonal pair attains the global supremum ([`erratum_lemma_t4_no_offdiag_max`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean), [`erratum_lemma_t4_no_max_even_diag`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean)).
  - Under the continuous extension across the diagonal (`ratioExt`), the unique global maximum $C(\lambda_0)$ is attained at $(x, y) = (0, 0)$, where $a = -\operatorname{Im} x = 0$ violates $0 < a < 1$ at line 428 ([`erratum_line428_a_eq_zero`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean)).
- **Formalization repair**: Lemma 3 is formalized via the continuous extension `ratioExt` in [`lemma_t3_continuousExt`](Papers/arxiv_2602_04733/MaximumPrinciple.lean) (and off-diagonally for $|{\operatorname{Re}} x| < -{\operatorname{Im}} x$ in [`lemma_t3_offdiag`](Papers/arxiv_2602_04733/MaximumPrinciple.lean)). Lemma 4 is proved via [`lemma_t4_continuousExt`](Papers/arxiv_2602_04733/TheoremSquare.lean), [`lemma_t4_iSup_offdiag`](Papers/arxiv_2602_04733/TheoremSquare.lean), and the strict off-diagonal bound [`ratioExt_lt_Clambda0_of_ne`](Papers/arxiv_2602_04733/TheoremSquare.lean) (using the compact-core reduction of [`HomothetyContraction.lean`](Papers/arxiv_2602_04733/HomothetyContraction.lean) together with the strict center maximum [`two_mul_infDist_div_conformalRadius_lt_Clambda0`](Papers/arxiv_2602_04733/MaximumPrinciple.lean)).

### 4. Proof of Corollary 2 (Line 488): Monotonicity Direction of $F$

- **Compiled statement**: Line 488 asserts that $F(r) = \sqrt{2}\,r / ((1 + r^2)B(r))$ strictly increases on $(0, 1)$.
- **Counterexamples**: [`erratum_Ffun_strictAntiOn`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) proves that `Ffun` is strictly *decreasing* on $(0, 1)$, with concrete witnesses [`erratum_Ffun_half_lt_quarter`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) (`Ffun (1/2) < Ffun (1/4)`) and explicit negations [`erratum_Ffun_not_strictMonoOn`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) and [`erratum_Ffun_not_monotoneOn`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean).
- **Formalization repair**: Corollary 2 ($F(r) < 1$ for $r \ge r_0$) remains valid precisely because $F$ strictly decreases on $(0, 1)$ and $F(r_0) < 1$ ([`Ffun_lt_one_of_ge`](Papers/arxiv_2602_04733/Constants.lean), [`corollary_t7`](Papers/arxiv_2602_04733/MainEstimates.lean)).

### 5. Proof of Lemma 6 (Line 526): Pointwise Derivative Bound on $|z| \le r$

- **Compiled statement**: Line 526 asserts the pointwise estimate
  $$|g'(w) - C| = C|\sqrt{1 + z^4} - 1| \le C A(r) \qquad (|z| \le r),$$
  where $A(r) = \sqrt{1 + r^4} - 1$.
- **Counterexamples**: For every $r \in (0, 1)$ at $z = r \exp(i\pi/4)$ (so $|z| = r$ and $w = f(z)$ lies at the vertex $a(r)(1 + i)$), [`erratum_sqrt_one_add_pow_four_gt_Afun`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) proves $A(r) < |\sqrt{1 + z^4} - 1| = 1 - \sqrt{1 - r^4}$, and [`erratum_deriv_squareInv_sub_Cconst_gt`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) proves $C A(r) < \|g'(w) - C\|$; [`erratum_lemma_t8_deriv_at_opposite_endpoint`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) exhibits an explicit opposite-side endpoint witness with $a = a(1/2) < a_0$.
- **Formalization repair**: The statement of Lemma 6 itself holds ([`lemma_t8`](Papers/arxiv_2602_04733/MainEstimates.lean)): the formal proof derives $\|g'(w)\| \le C(1 + A(r))$ directly from $\|1 + z^4\| \le 1 + r^4$ and $\|z_k - C w_k\| \le A(r) B(r)$ directly by integrating $1 - (1 + \zeta^4)^{-1/2}$ along the radial segment $[0, z_k]$.

### 6. Lines 480, 670, 681: Numerical Values of $a_0$, $a_0^2$, and $1 - a_0^2/(1 + \sqrt{1 - a_0^2})^2$

- **Compiled statement**: Line 480 (eq. (18)) states $a_0 = 0.485087\ldots$, line 670 states $a_0^2 = 0.235309$, and line 681 states $1 - a_0^2/(1 + \sqrt{1 - a_0^2})^2 = 0.933029$ (which enters eqs. (25) and (26) of Lemma 9).
- **Counterexamples**: [`erratum_a0_lt`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) and [`erratum_a0_dist_gt`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) prove $a_0 < 0.485031$ (`|a0 - 0.485087| > 5e-5`); [`erratum_a0_sq_lt`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) and [`erratum_a0_sq_dist_gt`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) prove $a_0^2 < 0.235256$; and [`erratum_one_sub_a0_sq_div_gt`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) and [`erratum_one_sub_a0_sq_div_dist_gt`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) prove $0.93304 < 1 - a_0^2/(1 + \sqrt{1 - a_0^2})^2$.
- **Formalization repair**: Because $a_0^2 < 0.235309$ and $0.933029 < 1 - a_0^2/(1 + \sqrt{1 - a_0^2})^2$, the printed inequality estimates eqs. (25) and (26) in Lemma 9 remain true and are proved in [`lemma_l5`](Papers/arxiv_2602_04733/MainEstimates.lean).

### 7. Lines 627–628, 632: Value of $E(r_0)$ and the Sufficiency Threshold $\gamma > 0.314881$

- **Compiled statement**: Lines 627–628 print
  $$\frac{A(r_0)}{B^2(r_0)} + 2A(r_0) + A^2(r_0) = 0.314881,$$
  and line 632 (eq. (24)) asserts that it suffices to prove $\gamma > 0.314881$.
- **Counterexamples**: [`erratum_Efun_r0_gt`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) establishes $E(r_0) > 0.3358 > 0.314881 + 0.02$ (and [`Efun_r0_bounds`](Papers/arxiv_2602_04733/Constants.lean) gives $0.3358 < E(r_0) < 0.3360$), while [`erratum_gamma_gt_paper_threshold_insufficient`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) shows that $\gamma = 0.32 > 0.314881$ fails to dominate $E(r)$ on $(0, r_0)$.
- **Formalization repair**: Both case constants $\gamma_1$ and $\gamma_2$ satisfy $\gamma_1, \gamma_2 > 0.3360 > E(r_0)$ ([`gamma1_gt`](Papers/arxiv_2602_04733/Constants.lean), [`gamma2_gt`](Papers/arxiv_2602_04733/Constants.lean), [`erratum_gamma1_gamma2_gt_Efun_r0`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean)), so the small-$a$ proof in [`strict_2C_of_opposite_sides_lt_a0`](Papers/arxiv_2602_04733/MainEstimates.lean) closes cleanly.

*(Historical note on `v1`)*: In `arXiv:2602.04733v1`, the Abstract and Introduction printed $\sup$ instead of $\inf$ in the denominator of $s_D(x, y)$; this typo was corrected to $\inf$ in `arXiv:2602.04733v2` (matching eq. (4) at line 184). The standard `Metric.triangularBoundarySum` and `Metric.triangularRatioDist` in [`PaperLib/Analysis/Complex/TriangularRatioMetric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/TriangularRatioMetric.lean) use $\inf$, and the `v1` counterexamples (`erratum_iSup_frontier_openSquare_zero`, `erratum_printedSupRatio_ne_triangularRatioDist`, `erratum_printedSupRatio_violates_theorem_square`) are retained in [`ErrataCounterexamples.lean`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) for reference.

## Source & Attribution

- **Title**: *Comparison of hyperbolic metric and triangular ratio metric in a square*
- **Author(s)**: A. Kushaeva, S. Nasyrov
- **Copyright**: Copyright © 2026 A. Kushaeva, S. Nasyrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.04733 (`arXiv:2602.04733`, version `v2`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, corollaries, remarks, and theorems of `arXiv:2602.04733v2` (`Kushaeva_Nasyrov_25_05_2026arx.tex`) on the open square $K = (-1, 1)^2 \subset \mathbb{C}$, proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external pillars, or conjectural hypotheses.

The general metric theory of the triangular ratio metric (`Metric.triangularBoundarySum`, `Metric.triangularRatioDist`, similarity invariance, open-domain monotonicity, and half-plane exactness) is developed in [`PaperLib/Analysis/Complex/TriangularRatioMetric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/TriangularRatioMetric.lean), while hyperbolic distances and conformal radii build on `PaperLib.Analysis.Complex.HyperbolicDomain` and `PaperLib.Analysis.Complex.ConformalRadius`, as well as elliptic integral identities from `TauCeti`.

Note on source files: the compiled source references Figure 1 (`ris1c.pdf`), which is absent from the staged arXiv source directory; the subdivision of $K$ into $G_1, \dots, G_4$ and $\Sigma_1, \dots, \Sigma_5$ is completely specified by the geometric rules and equations in Section 1 of the compiled TeX and formalized verbatim. Seven statement, numerical, and intermediate-proof discrepancies in `arXiv:2602.04733v2` are resolved and documented with compiling counterexamples in `## Formalization Notes`.

## Main Results

- **Theorem 1**: [`theorem_square`](Papers/arxiv_2602_04733/TheoremSquare.lean) proves
  $$s_K(x, y) \le \tanh\frac{\rho_K(x, y)}{2} \le C(\lambda_0)\, s_K(x, y)$$
  for all $x, y \in (-1, 1)^2$, alongside the strict form [`theorem_square_strict`](Papers/arxiv_2602_04733/TheoremSquare.lean) for $x \ne y$ and [`theorem_square_legendreK`](Papers/arxiv_2602_04733/TheoremSquare.lean) expressing $C(\lambda_0) = \mathcal{K}(\sqrt{2}/2)$ (eq. (3)).
- **Sharpness & Landen identity**: [`theorem_square_sharp_lower`](Papers/arxiv_2602_04733/TheoremSquare.lean) and [`theorem_square_sharp_upper`](Papers/arxiv_2602_04733/TheoremSquare.lean) establish that $C_1 = 1$ and $C_2 = C(\lambda_0)$ are optimal; [`lambda0_landen_identity`](Papers/arxiv_2602_04733/TheoremSquare.lean) verifies $(1 + \lambda_0)\mathcal{K}(\lambda_0) = C(\lambda_0)$ for $\lambda_0 = 3 - 2\sqrt{2}$.
- **Diagonal limit & conformal radius**: [`tendsto_ratio_nhdsNE`](Papers/arxiv_2602_04733/MaximumPrinciple.lean) proves $\lim_{y \to x} \tanh(\rho_K(x,y)/2) / s_K(x,y) = 2 d_K(x) / r_K(x)$, while [`two_mul_infDist_div_conformalRadius_zero`](Papers/arxiv_2602_04733/MaximumPrinciple.lean) and [`two_mul_infDist_div_conformalRadius_lt_Clambda0`](Papers/arxiv_2602_04733/MaximumPrinciple.lean) show this limit attains its unique maximum $C(\lambda_0)$ at $0$.
- **Geometric subdivision & Lemma 1**: [`lemma_l1_G1`](Papers/arxiv_2602_04733/RegionSeparation.lean)–[`lemma_l1_G4`](Papers/arxiv_2602_04733/RegionSeparation.lean) and [`mem_sigmaUnion_iff_exists_ne_minimizer`](Papers/arxiv_2602_04733/RegionSeparation.lean) classify the infimum in `Metric.triangularBoundarySum` across `regionG1`–`regionG4` and the tie locus `sigmaUnion`, with [`lemma_pq`](Papers/arxiv_2602_04733/Regions.lean) and [`corollary_cr1`](Papers/arxiv_2602_04733/Regions.lean) giving the explicit coordinates of $p$ and $q$.
- **Maximum principle & homothety reductions (Lemmas 3 & 4)**: [`lemma_t3_continuousExt`](Papers/arxiv_2602_04733/MaximumPrinciple.lean), [`lemma_t3_offdiag`](Papers/arxiv_2602_04733/MaximumPrinciple.lean), [`lemma_t4_homothety_strict_increase`](Papers/arxiv_2602_04733/HomothetyContraction.lean), [`lemma_t4_continuousExt`](Papers/arxiv_2602_04733/TheoremSquare.lean), [`lemma_t4_iSup_offdiag`](Papers/arxiv_2602_04733/TheoremSquare.lean), and [`ratioExt_lt_Clambda0_of_ne`](Papers/arxiv_2602_04733/TheoremSquare.lean).
- **Opposite-segment estimates (Section 2)**: [`lemma_t6`](Papers/arxiv_2602_04733/MainEstimates.lean), [`corollary_t7`](Papers/arxiv_2602_04733/MainEstimates.lean), [`lemma_t8`](Papers/arxiv_2602_04733/MainEstimates.lean), [`remark_rem1`](Papers/arxiv_2602_04733/MainEstimates.lean), [`lemma_t9`](Papers/arxiv_2602_04733/MainEstimates.lean), [`lemma_t10`](Papers/arxiv_2602_04733/MainEstimates.lean), [`lemma_l5`](Papers/arxiv_2602_04733/MainEstimates.lean), and [`strict_2C_of_opposite_sides`](Papers/arxiv_2602_04733/MainEstimates.lean).

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Constants.lean`](Papers/arxiv_2602_04733/Constants.lean) | `Cconst`, `Clambda0`, `Bfun`, `Afun`, `Ffun`, `Phifun`, `Efun`, `aOfR`, `rOfA`, `r0`, `a0`, monotonicity of `Ffun` and `Efun`, rational bounds |
| [`SquareGeometry.lean`](Papers/arxiv_2602_04733/SquareGeometry.lean) | `openSquare`, boundary sides, Euclidean distance `dist_openSquare_compl`, side reflections `D1`–`D4`, half-plane lower bound |
| [`SquareMap.lean`](Papers/arxiv_2602_04733/SquareMap.lean) | Schwarz–Christoffel map `squareMap`, inverse `squareInv`, 8-fold symmetries, conformal radius, preimage disk containment |
| [`Regions.lean`](Papers/arxiv_2602_04733/Regions.lean) | `triangleAOD`, `symm_orbit_triangleAOD`, `IsPQ`, `pPoint`, `qPoint`, `lemma_pq`, `corollary_cr1`, `segSigma1`–`segSigma5`, `regionG1`–`regionG4`, `openG1`–`openG4` |
| [`RegionSeparation.lean`](Papers/arxiv_2602_04733/RegionSeparation.lean) | Bilinear reflection identities, `lemma_l1_G1`–`G4`, tie-locus characterizations, `cornerHomothety` scaling of `s_K` |
| [`MainEstimates.lean`](Papers/arxiv_2602_04733/MainEstimates.lean) | Opposite-segment reduction (eq. (13)), `lemma_t6`, `corollary_t7`, `lemma_t8`, `remark_rem1`, `lemma_t9`, `lemma_t10`, `lemma_l5`, `strict_2C_of_opposite_sides` |
| [`MaximumPrinciple.lean`](Papers/arxiv_2602_04733/MaximumPrinciple.lean) | `ratioExt`, joint continuity, diagonal/boundary limits, `holoG1`–`holoG4`, strict center maximum, `lemma_t3_continuousExt`, `lemma_t3_offdiag` |
| [`HomothetyContraction.lean`](Papers/arxiv_2602_04733/HomothetyContraction.lean) | Strict Schwarz–Pick contraction on affine sub-squares, `lemma_t4_homothety_strict_increase`, compact-core reduction |
| [`TheoremSquare.lean`](Papers/arxiv_2602_04733/TheoremSquare.lean) | `ratioExt_lt_Clambda0_of_ne`, `lemma_t4_continuousExt`, `lemma_t4_iSup_offdiag`, `theorem_square`, sharpness, `lambda0_landen_identity` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2602_04733/ErrataCounterexamples.lean) | Compiling counterexamples to source-paper discrepancies |
| [`../arxiv-2602.04733.lean`](Papers/arxiv_2602_04733/) | Root module importing and exporting all paper modules |
