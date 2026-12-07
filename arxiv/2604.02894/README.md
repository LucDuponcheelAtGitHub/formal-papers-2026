# Formalization of *Large sum-free sets in finite vector spaces II* (`arXiv:2604.02894v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Christian Reiher and Sofia Zotova, *"Large sum-free sets in finite vector spaces II"* (`arXiv:2604.02894v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Large sum-free sets in finite vector spaces II*
- **Author(s)**: Christian Reiher, Sofia Zotova
- **Copyright**: Copyright © 2026 Christian Reiher, Sofia Zotova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02894 (`arXiv:2604.02894v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification & Scope

- All 21 `.lean` modules (`Papers/arxiv_2604_02894.lean` and the 20 modules in `Papers/arxiv_2604_02894/`) compile cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorems.
- All declarations reside inside `namespace Papers.arxiv_2604_02894`, built directly over canonical shared carriers (`Fin n → ZMod 5`, `AffineSubspace`, `Submodule`, `Set.IsSumFree`, `Set.IsMaximalSumFree`, `Set.IsAddAperiodic`, `aperiodicMaxSumFreeCard`, Kneser's theorem, and finite-dimensional subspace counting from `Mathlib` and `PaperLib`).
- Five localized statement and typographical discrepancies in the source preprint (`VL-configurations.tex`, `arXiv:2604.02894v1`) are documented below under `## Formalization Notes` with explicit counterexample/verification theorems under standard Lean axioms alongside sharp repaired statements used in all downstream proofs.

## Formalized Results & Paper Correspondence

Every compiled definition, lemma, proposition, theorem, and corollary in `VL-configurations.tex` is formalized below:

| Paper item (`VL-configurations.tex`) | Description | Lean declaration(s) (`Papers.arxiv_2604_02894.*`) |
| :--- | :--- | :--- |
| Section 1, Theorem 1.1, Figure 1.1 | Sum-free hierarchy $\mathrm{SF}_k$, $\mathrm{sf}_k$, normal sets, linear isomorphism, planar classification ($n = 2$), `fig1SetA`, `fig1SetB` | `SFSet`, `sfNumber`, `maxSFSet`, `IsNormalSumFree`, `AreLinearlyIso`, `AreIso`, `fig1SetA`, `fig1SetB`, `theorem_1_1`, `sfNumber_fin_two_one` |
| Definition 1.2 | Lev–Versteegen configuration $\Lambda \subseteq \mathbb{F}_5^3$ and $\mathrm{VL}$-sets in $\mathbb{F}_5^n$ | `lambdaFinset`, `lambdaSet`, `IsVLSet`, `lambdaSet_ncard`, `lambdaSet_isSumFree`, `not_isNormalSumFree_lambdaSet`, `le_sfNumber_one` |
| Theorem 1.3 | $\mathrm{sf}_1(\mathbb{F}_5^n) = 28 \cdot 5^{n-3}$ and structure for $\lvert A \rvert \ge 28 \cdot 5^{n-3}$ ($n \ge 3$) | `main_structure_of_ge_two`, `sfNumber_one`, `thm_main` (see `## Formalization Notes` §1 for the $\mathbb{F}_5^{n-3}$ typo) |
| Theorem 2.1, Corollary 2.2, Fact 2.3, $\mathrm{sf}_0$ | Kneser addition theorem, sumset covering, $\lvert A \rvert + \lvert B \rvert + \lvert C \rvert \le 6 \cdot 5^{n-1}$, extremal structure of `maxSFSet _ 0` | `kneser_add`, `add_eq_univ_of_ncard_add_ncard_gt`, `fact_2_3_sum_le`, `sfNumber_zero`, `mem_maxSFSet_zero_iff`, `mem_SFSet_one_iff` |
| Lemma 2.4 | Three collinear points in sum-free $A \subseteq \mathbb{F}_5^2$ ($\lvert A \rvert \ge 5$) | `three_collinear_of_isSumFree_fin_two`, `isNormalSumFree_of_isSumFree_card_ge_six` |
| Definition 2.5, Figure 2.2, Proposition 2.6 | Fishy functions, prototypes $f_\alpha, f_\beta, f_\gamma$, classification for $\lVert f \rVert_\infty > 3$ | `IsFishy`, `FishyType`, `fAlpha`, `fBeta`, `fGamma`, `fTau`, `CoveredByThreeParallelLines`, `prop_fish` |
| Proposition 2.7 | Dense codimension-$2$ fiber implies normal or $\mathrm{VL}$-set | `prop_0133` |
| Definition 2.8 ((A1)–(A6)), Proposition 2.9 | Standard projection, acceptable functions, existence of line with sum $> 3$ (repaired; counterexample in `## Formalization Notes` §3) | `projXY`, `verticalLine`, `verticalAffineLine`, `stdProj`, `IsAcceptableWith`, `IsAcceptable`, `prop_klein`, `prop_klein_or_covered` |
| Proposition 2.10 & Proof of Theorem 1.3 | Dense antipodal codimension-$2$ pair reduction and inductive subspace averaging | `prop_0135`, `exists_codim_two_affineSubspace_of_inductive_step`, `main_structure_of_ge_two` |
| Section 3: Lemmas 3.1–3.14 (with Claims 3.6–3.8, 3.10–3.13) | Grid lemma, line-of-four bound, enumeration bounds, large-support covering, classification for $\lVert f \rVert_\infty > 4$ and $f_\gamma$, row claims, adjacent-pair bound (repaired) | `lem_Spiel`, `lem_pedantic`, `exists_nonincreasing_enum`, `lem_P4P5`, `lem_P4P5_subset`, `lem_albern`, `lem_fish4`, `lem_gamma`, `lm18A`, `clm_0944`, `mittlererfall`, `lem_314`, `lem_314_or_covered` |
| Section 4: Claims 4.1–4.10 | Normalized acceptable analysis, row sums, rich-row $\Psi$ structure, Fig. 4.7–4.9 contradiction | `IsNormalizedAcceptable`, `clm_1958`, `clm_2001`, `clm_1420`, `clm_55_5`, `clm_55_2`, `clm_55_4`, `clm_psi`, `clm_strange`, `clm_1129`, `clm_ersterclaim` |
| Section 5: Hyperplanes (Lemmas 5.1–5.5, Corollary 5.3, Claim 5.6) | Hyperplane & codimension-$2$ normality criteria | `lem_2planes`, `lem_1419`, `cor_1135`, `lem_62`, `lem_3planes`, `lem_3planes_int` |
| Section 5 (`VL`-sets & Fishy projections): Lemmas 5.7, 5.9, 5.10, Corollary 5.8, Claim 5.11 | 3D fiber classification, stabilizer rigidity, VL-lifting, fishiness of projections | `lem_3dim`, `cor_1500`, `lem_VL`, `lem_VL_comp_equiv`, `lem_1922`, `clm_1312` |
| Section 6 (Concluding remarks) | Recursive hierarchy, $\Lambda \cup (\Lambda+\Lambda) \cup (\Lambda-\Lambda) = \mathbb{F}_5^3$, Lev's invariant $t(\mathbb{F}_5^n)$ for $n = 1, 2, 3$ | `lambdaSet_union_add_sub_eq_univ`, `aperiodicMaxSumFreeCard_zmod_five`, `aperiodicMaxSumFreeCard_fin_one`, `sfNumber_fin_one_one`, `aperiodicMaxSumFreeCard_fin_two`, `aperiodicMaxSumFreeCard_fin_three` |

## Module Structure

- [`Papers/arxiv_2604_02894.lean`](Papers/arxiv_2604_02894/): Root module publicly re-exporting all 20 modules below.
- `Basic.lean`: Sum-free hierarchy, normal sum-free sets (`exists_nonempty_isNormalSumFree`), Kneser bridges, `Fact 2.3`, $\mathrm{sf}_0$, and `lambdaSet` / `IsVLSet` (`exists_isVLSet`).
- `PlanarSumFree.lean`: Planar geometry in $\mathbb{F}_5^2$, `three_collinear_of_isSumFree_fin_two`, `fig1SetA`, `fig1SetB`, `theorem_1_1`, and `sfNumber_fin_two_one`.
- `KneserLemmas.lean`: `lem_2planes`, `lem_1419`, and `cor_1135`.
- `KneserPlanes.lean`: `lem_62`, `lem_3planes_int`, and `lem_3planes`.
- `FishySetup.lean`: `IsFishy`, `fAlpha`, `fBeta`, `fGamma`, `CoveredByThreeParallelLines`, `lem_Spiel`, and `lem_pedantic`.
- `Lem3dim.lean`: Three-dimensional fiber classification (`lem_3dim`, `lem_3dim_comp_equiv`).
- `FishyFunctions.lean`: Nonincreasing enumerations (`exists_nonincreasing_enum`), `lem_P4P5`, and `lem_albern`.
- `FishyLargeMax.lean`: Classification in the $\|f\|_\infty > 4$ regime (`lem_fish4`).
- `FishyGamma.lean`: Classification entering $f_\gamma$ (`lem_gamma`).
- `FishyRowClaims.lean`: Row-sum claims `lm18A`, `clm_0944`, and `mittlererfall`.
- `FishyClassification.lean`: Complete proof of `prop_fish`.
- `FishySmallMax.lean`: Counterexample `lem314Counterexample`, witness `exists_noncovered_fishy_le_three`, and sharp repaired `lem_314`.
- `AcceptableDefs.lean`: Vertical lines, `stdProj`, `IsAcceptable`, `acceptableCounterexample`, and `exists_isAcceptable_not_covered`.
- `AcceptableRowBounds.lean`: Acceptable normalization (`IsNormalizedAcceptable`), `clm_1958`, `clm_2001`, `clm_1420`, and row-$0$ bounds.
- `AcceptableRowFour.lean`: Row bounds `clm_55_5`, `clm_55_2`, `clm_55_4`, and rich-row structure.
- `AcceptableClassification.lean`: `clm_psi`, `clm_strange`, `clm_1129`, `clm_ersterclaim`, and repaired `prop_klein`.
- `VLProjections.lean`: `fiberSet`, `projWeight`, `cor_1500`, and `lem_VL`.
- `ProjectionFishy.lean`: `lem_1922` and `clm_1312`.
- `SubspaceAveraging.lean`: Inductive codimension-$2$ averaging and low-dimensional evaluations of $t(\mathbb{F}_5^n)$.
- `MainTheorem.lean`: `prop_0133`, `prop_0135`, `main_structure_of_ge_two`, `sfNumber_one`, `thm_main`, `aperiodicMaxSumFreeCard_fin_three`, and source-discrepancy verification theorems.

## Formalization Notes

All five items below are localized typographical or missing-hypothesis discrepancies in `arXiv:2604.02894v1` (`VL-configurations.tex`) whose intended mathematical forms hold and are formalized in full under standard Lean axioms. For each item we commit a standard-Lean-axioms verification/counterexample theorem alongside the sharp repaired statement used downstream:

1. **Ambient dimension slip in Theorem 1.3 (`VL-configurations.tex:447, 452`, `arXiv:2604.02894v1`)**:
   - Line 447 prints *"the lower bound $\mathrm{sf}_1(\mathbb{F}_5^{n-3}) \ge 28 \cdot 5^{n-3}$"*, and line 452 prints *"every sum-free set $A \subseteq \mathbb{F}_5^{n-3}$ of size $|A| \ge 28 \cdot 5^{n-3}$ is either normal or a $\mathrm{VL}$-set"*, writing $\mathbb{F}_5^{n-3}$ instead of $\mathbb{F}_5^n$. Because $|\mathbb{F}_5^{n-3}| = 5^{n-3} < 28 \cdot 5^{n-3}$, no subset of $\mathbb{F}_5^{n-3}$ has size $\ge 28 \cdot 5^{n-3}$ and $\mathrm{sf}_1(\mathbb{F}_5^{n-3}) < 28 \cdot 5^{n-3}$ (whereas line 451 and the proof at line 755 state the intended claim for $\mathbb{F}_5^n$).
   - Formalized refutations (`MainTheorem.lean`): `Papers.arxiv_2604_02894.no_subset_fin_sub_three_ncard_ge`, `Papers.arxiv_2604_02894.sfNumber_fin_sub_three_one_lt`, and `Papers.arxiv_2604_02894.sfNumber_fin_sub_three_one_ne`.
   - Sharp repaired theorems: `Papers.arxiv_2604_02894.le_sfNumber_one` (`Basic.lean`), `Papers.arxiv_2604_02894.main_structure_of_ge_two`, `Papers.arxiv_2604_02894.sfNumber_one`, and `Papers.arxiv_2604_02894.thm_main` (`MainTheorem.lean`).

2. **Missing non-covering hypothesis in Lemma 3.14 (`VL-configurations.tex:1753–1760`, `arXiv:2604.02894v1`)**:
   - Line 1793 in the proof of Lemma 3.14 applies Lemma 3.3 to bound $|\{Q : f(Q) > 2.5\}| \le 4$, which requires that $I = \mathrm{supp}(f)$ cannot be covered by three parallel lines in $\mathbb{F}_5^2$. Without this hypothesis, the function $f(x, y) = 3$ on $\{-1, 1\} \times \mathbb{F}_5$ and $0$ elsewhere is fishy with $\|f\|_\infty = 3$ and $f(\pm(1, 0)) = 3 > 2.8$, yet $(1, 0) + Q \notin \mathrm{supp}(f)$ for every $Q \in \mathrm{supp}(f)$.
   - Formalized counterexample (`FishySmallMax.lean`): `Papers.arxiv_2604_02894.lem314Counterexample` and `Papers.arxiv_2604_02894.exists_fishy_counterexample_lem_314`.
   - Sharp repaired theorems and non-vacuity witness (`FishySmallMax.lean`): `Papers.arxiv_2604_02894.lem_314` (adding `¬ CoveredByThreeParallelLines (Function.support f)`), `Papers.arxiv_2604_02894.lem_314_or_covered` (used in `prop_0135`), and `Papers.arxiv_2604_02894.exists_noncovered_fishy_le_three`.

3. **Missing non-covering hypothesis in Proposition 2.9 (`VL-configurations.tex:733–736`, `arXiv:2604.02894v1`)**:
   - Section 4 invokes Lemma 3.14 (line 1886) and Lemma 3.3 (lines 2044, 2384) on $g = \mathrm{stdProj}(f)$, requiring that $\mathrm{supp}(g)$ is not covered by three parallel lines in $\mathbb{F}_5^2$. Without this assumption, the function taking $\frac{211}{225}$ for $(x, y) = (1, 0), z \in \{-1, 0, 1\}$, $\frac{116}{225}$ for $x = 1, y \ne 0$, $\frac{3}{5}$ for $x = -1$, and $0$ otherwise is acceptable (with $P_\star = (1, 0)$) while every affine line $L \subseteq \mathbb{F}_5^3$ has $\sum_{v \in L} f(v) \le 3$.
   - Formalized counterexample (`AcceptableDefs.lean`): `Papers.arxiv_2604_02894.acceptableCounterexample`, `Papers.arxiv_2604_02894.acceptableCounterexample_isAcceptable`, `Papers.arxiv_2604_02894.acceptableCounterexample_line_sum_le_three`, and `Papers.arxiv_2604_02894.exists_acceptable_forall_line_sum_le_three`.
   - Sharp repaired theorems and non-vacuity witness (`AcceptableClassification.lean`, `AcceptableDefs.lean`): `Papers.arxiv_2604_02894.prop_klein` (adding `¬ CoveredByThreeParallelLines (Function.support (stdProj f))`), `Papers.arxiv_2604_02894.prop_klein_or_covered` (used in `prop_0135`), and `Papers.arxiv_2604_02894.exists_isAcceptable_not_covered`.

4. **Coordinate sign typo in the closing line of Section 4 (`VL-configurations.tex:2708–2711`, `arXiv:2604.02894v1`)**:
   - Lines 2708–2710 state that the four green boxes $D = \{(-1, 2, 2), (0, 1, -2), (1, 0, -1), (2, -1, 0)\}$ in Figure 4.9 form a subset of $(0, 1, 2) + \langle (1, -1, 1) \rangle$. The point $(0, 1, -2)$ does not lie on $(0, 1, 2) + \langle (1, -1, 1) \rangle$; rather, all four boxes lie on $(0, 1, -2) + \langle (1, -1, 1) \rangle$, on which $f(D) \le 3$ holds and completes the contradiction.
   - Formalized verification (`MainTheorem.lean`): `Papers.arxiv_2604_02894.vec3_zero_one_neg_two_notMem_printed_line_2710` (and repaired closing line used in `AcceptableClassification.lean`).

5. **Value of Lev's invariant $t(\mathbb{F}_5)$ in Section 6 (`VL-configurations.tex:3320–3325`, `arXiv:2604.02894v1`)**:
   - Line 3325 states *"Clearly, we have $t(\mathbb{F}_5) = 0$"*. However, $\{1, 4\} \subseteq \mathbb{F}_5$ is inclusion-wise maximal sum-free and additively aperiodic, so $t(\mathbb{F}_5) = 2 \ne 0$ (the remark conflates $t(\mathbb{F}_5) = 2$ with $\mathrm{sf}_1(\mathbb{F}_5) = 0$; no downstream theorem depends on $t(\mathbb{F}_5) = 0$).
   - Formalized refutations and evaluations (`SubspaceAveraging.lean`, `MainTheorem.lean`): `Papers.arxiv_2604_02894.isMaximalSumFree_pair_one_four_zmod_five`, `Papers.arxiv_2604_02894.isAddAperiodic_pair_one_four_zmod_five`, `Papers.arxiv_2604_02894.aperiodicMaxSumFreeCard_zmod_five`, `Papers.arxiv_2604_02894.aperiodicMaxSumFreeCard_fin_one`, `Papers.arxiv_2604_02894.sfNumber_fin_one_one`, `Papers.arxiv_2604_02894.aperiodicMaxSumFreeCard_zmod_five_ne_zero`, and `Papers.arxiv_2604_02894.aperiodicMaxSumFreeCard_fin_one_ne_zero`.
