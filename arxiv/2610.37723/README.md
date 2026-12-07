# Formalization of `arXiv:2610.37723v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Moser's preprint *"Jacob's ladders and wander from Hardy-Littlewood integral (1918) to the $\zeta$-Platonic cube form of equivalent of the Fermat-Wiles theorem"* (`arXiv:2610.37723v1`, `JL83.tex`).

## Source & Attribution

- **Title**: *Jacob's ladders and wander from Hardy-Littlewood integral (1918) to the $\zeta$-Platonic cube form of equivalent of the Fermat-Wiles theorem*
- **Author(s)**: Jan Moser
- **Copyright**: Copyright © 2026 Jan Moser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.37723v1 (`arXiv:2610.37723v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, construction, formula, lemma, proposition, theorem, and corollary in Sections 2–5 of `JL83.tex` (`arXiv:2610.37723v1`) is formalized without extra paper-level hypotheses inside `namespace Papers.arxiv_2610_37723` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`riemannZeta`, `hardyZ`, `TauCeti.logGamma`, `Real.eulerMascheroniConstant`, `Nat.primeCounting`, `FermatLastTheorem`, `EuclideanSpace ℝ (Fin 3)`, 2D Lebesgue measure `MeasureTheory.volume.real`, 2D Euclidean Hausdorff measure `μHE[2]`, `RiemannSiegel.theta`, `RiemannSiegel.gramPoint`, `RiemannZeta.zetaMeanSq`, `RiemannZeta.jacobsLadder`, and `RiemannZeta.jacobsLadderRevIter`).
- In Remark 13 (`JL83.tex:738-743`, eq. (4.20)), the paper states without proof that the good-index count satisfies $N_1(T) \sim N(T)$ alongside $Z^2(\tilde{t}(n)) \ge \frac{1}{6}(t_{n+1}-t_n)$. Because Theorems 1–5 hold with $q(n) = 0$ on bad indices and only require non-vacuity of good indices, the formalization proves $1 \le N_1(T)$ eventually via `eventually_exists_goodIndex` (constructing a `T`-dependent good-index witness in `standardLadderCutoff_joint_nonvacuity`) and does not formalize the unproved remark claim $N_1(T) \sim N(T)$.
- All modules and declarations in this formalization (including `CubeGeometry.lean`, `JacobsLadder.lean`, `HardyLittlewoodEvolution.lean`, `GramGrid.lean`, `SignalRectangles.lean`, `RectSignalPartition.lean`, `PlatonicCubeForm.lean`, the Good (1977) $\Omega(T^{1/4})$ theorems, and the eq. (5.8) disproof) depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Mapping

| Source Section & Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §2.1–2.2, eqs. (2.1)–(2.5), (2.7)–(2.12), (2.14), Properties 1–2 (`mydef81`, `mydef82`) | `Papers/arxiv_2610_37723/JacobsLadder.lean` | `one_sub_eulerMascheroniConstant_pos`, `jacobsLadder_revIter_eq_eventually`, `revIter_isEquivalent_id`, `primeCounting_revIter_isEquivalent_div_log`, `revIter_step_isEquivalent_primeCounting`, `revIter_step_isEquivalent_base`, `jacobsLadder_property1_partition`, `jacobsLadder_property1_equidistant`, `jacobsLadder_property2_integral_partition` |
| §3.1–3.4 & §2.2 eqs. (2.6), (2.13), (3.1)–(3.23), Formulas 1–4 (`mydef91`–`mydef94`) | `Papers/arxiv_2610_37723/HardyLittlewoodEvolution.lean` | `hardyLittlewood_1918_asymp`, `not_littlewood_1922_omitted_euler_term`, `ingham_1926_secondMoment`, `titchmarsh_1934_secondMoment`, `balasubramanian_1978_secondMoment`, `hardyLittlewoodRemainder`, `good_1977_secondMoment_omega`, `not_hardyLittlewoodRemainder_isBigO_of_lt_quarter`, `formula2_almost_exact_representation`, `formula3_complementary_primeCounting`, `formula3_jacobsLadder_add_primeCounting`, `riemannZeta_eq_exp_integral_primeCounting`, `eq_3_20_of_remainder_isBigO`, `eq_3_21_corrected`, `not_eq_3_21_printed_sign`, `almostLinearIncrements_of_remainder_isBigO`, `formula4_almostLinearIncrements`, `revIter_piece_integral_isEquivalent`, `jacobsLadder_property2_asymptotic_equal`, `eq_3_22_first_zeta_functional`, `fermatRational`, `FirstZetaFermatWilesCondition`, `eq_3_23_first_zeta_fermatWiles_equiv` |
| §4.1, eqs. (4.1)–(4.6), (4.11), (4.15) | `Papers/arxiv_2610_37723/GramGrid.lean` | `localGramIdx0`, `localGramCount`, `localGramPoint`, `tendsto_localGramIdx0_atTop`, `localGramPoint_strictMono`, `eventually_localGram_partition`, `mem_Icc_localGramCount_iff`, `eventually_localGram_step_le_four_pi`, `eventually_localGram_step_le_div_log`, `localGramPoint_isEquivalent_id`, `localGramPoint_succ_sub_uniform_div_log_local`, `localGramPoint_succ_sub_isEquivalent_div_log_local`, `localGramPoint_succ_sub_uniform_div_log`, `localGramPoint_succ_sub_isEquivalent_div_log_of_mem`, `localGramPoint_succ_sub_isEquivalent_div_log`, `localGramCount_isEquivalent` |
| §4.1, eqs. (4.7)–(4.10) | `Papers/arxiv_2610_37723/SignalRectangles.lean` | `rect2D`, `area2D`, `area2D_rect2D`, `measurableSet_rect2D`, `volume_biUnion_eq_sum_of_inter_null`, `exists_meanValuePoint_hardyZ_sq`, `gramMeanPoint`, `hardyZ_sq_gramMeanPoint`, `signalRectA2`, `area2D_signalRectA2`, `signalRectA2_sum_isEquivalent` |
| §4.2–4.3, eqs. (4.12)–(4.14), (4.16)–(4.19), (4.20) non-vacuity ($1 \le N_1(T)$), (4.21)–(4.32), Lemma 1 (`mydef51`), Theorem 1 (`mydef11`) | `Papers/arxiv_2610_37723/RectSignalPartition.lean` | `subdivStep`, `gridTimePoint`, `gridHeightPoint`, `squareCountQ`, `IsBadIndex`, `IsGoodIndex`, `subSquareA3`, `squareUnionA3`, `area2D_squareUnionA3`, `badGramIndices`, `goodGramIndices`, `bad_signalRectA2_sum_isBigO`, `good_signalRectA2_sum_isEquivalent`, `eventually_exists_goodIndex`, `eq_4_25_hardyZ_sq_sub_q_isBigO`, `lemma1_uniform_rect_sub_square_area`, `lemma1_rect_sub_square_area_isBigO`, `theorem1_squareUnionA3_sum_isEquivalent` |
| §5.1, eqs. (5.1), (5.4)–(5.5), (5.9), (5.19) | `Papers/arxiv_2610_37723/CubeGeometry.lean` | `positiveOctant3D`, `projTY`, `platonicCubeFace`, `platonicCubeSurface`, `platonicCubeSurface_coord_bounds`, `platonicCubeSurface_subset_positiveOctant`, `platonicCubeSurface_nonempty`, `surfaceArea3D`, `euclideanHausdorffMeasure_platonicCubeSurface`, `surfaceArea3D_platonicCubeSurface` |
| §5.1–5.2, eqs. (5.4)–(5.20), Theorems 2–5 (`mydef12`–`mydef15`), Corollary 1 (`mydef41`), Lemma 2 (`mydef52`) | `Papers/arxiv_2610_37723/PlatonicCubeForm.lean` | `zetaPlatonicCube`, `zetaPlatonicCube_disjoint`, `not_eq_5_8_printed_union`, `projTY_zetaPlatonicCube_subset_signalRectA2`, `zetaPlatonicCube_subset_signalRectA2_prod`, `squareCountQ_mul_zetaPlatonicCube_area_eq_area2D_A3`, `theorem2_zetaPlatonicCube_sum_isEquivalent`, `theorem3_zetaPlatonicCube_functional`, `corollary1_zetaPlatonicCube_fermatRational`, `ZetaPlatonicCubeFermatWilesCondition`, `theorem4_zetaPlatonicCube_fermatWiles_equiv`, `theorem4_zetaPlatonicCube_fermatWiles`, `lemma2_zetaPlatonicCube_normalized_sum_isEquivalent`, `referencePlatonicCube`, `referencePlatonicCube_area`, `theorem5_platonicCube_asymptotic_decomposition`, `theorem5_zetaPlatonicCube_edge_asymp`, `theorem5_zetaPlatonicCube_edge_asymp_uniform`, `theorem5_zetaPlatonicCube_edge_asymp_uniform_log`, `zetaPlatonicCube_geometric_consistency`, `standardLadderCutoff_joint_nonvacuity` |

## Formalization Notes

Recorded below are the compiled mathematical statements in Jan Moser's preprint
`arXiv:2610.37723v1` (`JL83.tex`) that do not hold literally as
printed under the paper's standing assumptions, together with the compiling Lean 4 disproofs and
repaired statements.

1. **Equation (3.2) (`JL83.tex:468`, Section 3.1, `arXiv:2610.37723v1`)**:
   - *Printed claim*:
     $$\int_0^T \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt =
     T \ln T - (1 + \ln 2\pi) T + \mathcal{O}(T^{1/4 + \delta})$$
     (quoting Littlewood 1922, with the missing $-2cT$ term noted in the immediately following
     Remark at `JL83.tex:476-478`).
   - *Discrepancy and compiling disproof*: Because Euler's constant satisfies $c = \gamma > 1/2$,
     the omitted linear term $2\gamma T$ dominates $T^{1/4 + \delta}$ for every $\delta < 3/4$.
     Proved in `Papers.arxiv_2610_37723.not_littlewood_1922_omitted_euler_term`
     (`Papers/arxiv_2610_37723/HardyLittlewoodEvolution.lean`).
   - *Sharp repair*: Ingham's corrected formula (eq. (3.3)) restores $+2cT$ (writing
     $-(1 + \ln 2\pi - 2c)T$) with error $\mathcal{O}(T^{1/2 + \delta})$, proved in
     `Papers.arxiv_2610_37723.ingham_1926_secondMoment` (and refined to $\mathcal{O}(T^{1/3 + \delta})$
     in `Papers.arxiv_2610_37723.balasubramanian_1978_secondMoment`).

2. **Equation (3.21) (`JL83.tex:603`, Section 3.3, `arXiv:2610.37723v1`)**:
   - *Printed claim*:
     $$\int_0^{\overset{r}{T}} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt
     = \overset{r-1}{T} \ln \overset{r-1}{T} - (c - \ln 2\pi)\overset{r-1}{T} + c_0 +
     \mathcal{O}\!\left(\frac{\ln T}{T}\right).$$
   - *Discrepancy and compiling disproof*: Formula 2 (eq. (3.12), `JL83.tex:545-546`) has
     $+(c - \ln 2\pi)\varphi_1(T)$, so substituting $T \to \overset{r}{T}$ gives
     $+(c - \ln 2\pi)\overset{r-1}{T}$, not $-(c - \ln 2\pi)\overset{r-1}{T}$. Because
     $2(\ln 2\pi - c) > 0$ and $\overset{r-1}{T} \to \infty$, the printed minus sign incurs an
     unbounded linear discrepancy contradicting $\mathcal{O}(\ln T / T)$. Proved in
     `Papers.arxiv_2610_37723.not_eq_3_21_printed_sign`
     (`Papers/arxiv_2610_37723/HardyLittlewoodEvolution.lean`).
   - *Sharp repair*: Replacing $-(c - \ln 2\pi)\overset{r-1}{T}$ with
     $+(c - \ln 2\pi)\overset{r-1}{T}$ yields the valid asymptotic identity proved in
     `Papers.arxiv_2610_37723.eq_3_21_corrected`, from which subtracting eq. (3.20) proves
     eq. (3.18) (`Papers.arxiv_2610_37723.almostLinearIncrements_of_remainder_isBigO`).

3. **Equation (5.8) (`JL83.tex:870-874`, Section 5.1, `arXiv:2610.37723v1`)**:
   - *Printed claim*: $\mathscr{C}_p(n) \cup \mathscr{C}_{p'}(n) = \emptyset$ for $p \ne p'$.
   - *Discrepancy and compiling disproof*: Every $\zeta$-Platonic cube surface $\mathscr{C}_p(n)$
     is nonempty whenever $t_n \le t_{n+1}$, so the union $\mathscr{C}_p(n) \cup \mathscr{C}_{p'}(n)$
     is never empty. Proved in `Papers.arxiv_2610_37723.not_eq_5_8_printed_union`
     (`Papers/arxiv_2610_37723/PlatonicCubeForm.lean`).
   - *Sharp repair*: The intended relation is pairwise disjointness
     $\mathscr{C}_p(n) \cap \mathscr{C}_{p'}(n) = \emptyset$ for $p \ne p'$ when $t_n < t_{n+1}$,
     proved in `Papers.arxiv_2610_37723.zetaPlatonicCube_disjoint`.
