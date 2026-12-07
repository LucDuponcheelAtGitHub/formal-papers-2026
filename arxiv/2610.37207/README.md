# A Nilpotent Version of the First Kac Conjecture (`arXiv:2610.37207v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sections 2–5 and selected Appendix computations (Section 7) of Lydia Gösmann, *"A nilpotent version of the first Kac conjecture"*, `arXiv:2610.37207v1` (2026). All proved results in the paper (Corollary 2.1, Section 2 stack-volume and plethystic-logarithm formulas, Definition 3.1, Remark 3.2, Conjecture 3.3 as a `Prop` predicate, Definition 4.1, Proposition 4.2, Lemma 4.3, Remark 4.4, the unconditional proof of Conjecture 3.3 for quivers with negative-enough Euler form, Theorem 5.1, Remark 5.2, Definition 5.3, and Lemma 5.4) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems. Section 6 (Conjecture 6.1, an unproved BPS cohomology interpretation on $H^0(\mathcal{M}_Q, i^!\mathcal{G}_{\mathbf{d}})$ attributed to private communication) is omitted because perverse sheaves and $i^!$ on coarse moduli spaces of preprojective algebras are not constructed in Lean.

## Source & Attribution

- **Title:** A nilpotent version of the first Kac conjecture
- **Authors:** Lydia Gösmann
- **Copyright:** Copyright (c) 2026 Lydia Gösmann
- **Source URL:** https://arxiv.org/abs/2610.37207 (`arXiv:2610.37207v1`)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Warranty & Disclaimer:** This formalization is an AI-generated Lean 4 adaptation of the source paper, provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code). Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by the original author is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - Conjecture 3.3 (`Papers.arxiv_2610_37207.NilpotentKacConjectureOn`, `Papers.arxiv_2610_37207.NilpotentKacConjecture`): formalized as named `Prop` predicates asserting $\dim_K \mathfrak{g}_Q^{\mathrm{nil}}[\mathbf{d}] = A_{\mathbf{d}}^{\mathrm{nil}}(0)$ for all dimension vectors $\mathbf{d}$. Proved unconditionally for all quivers with negative-enough Euler form (`nilpotentKacConjectureOn_of_isNegativeEnoughEulerForm`), for all one-vertex loopless quivers (`nilpotentKacConjectureOn_of_unique_isEmpty`, Table 1 column `[0]`), and at base degrees `0` and $\mathbf{s}_i$ for arbitrary quivers (together with full graded Lie dimensions for Table 1 column `[1]` and Table 2 $Q_9$).

## Formalization Notes

- **Section 2 gauge-group sign exponent (`main.tex`, lines 167, 171–174, 179, `arXiv:2610.37207v1`):** The vertex gauge group cardinality $|G_{\mathbf{d}}(\mathbb{F}_q)| = \prod_{i \in Q_0} |\mathrm{GL}_{d_i}(\mathbb{F}_q)|$ equals $(-1)^{\sum_{i \in Q_0} d_i} q^{\sum_{i \in Q_0} \binom{d_i}{2}} \prod_{i \in Q_0} (q)_{d_i}$, whereas the printed denominator in equations (2) and following displays writes $(-1)^n$ (with $n = |Q_0|$). For the one-loop quiver ($n = 1$) at dimension vector $(2)$ over $\mathbb{F}_2$, $|\mathrm{GL}_2(\mathbb{F}_2)| = 6$, whereas replacing $(-1)^{\sum_i d_i}$ by $(-1)^n$ produces $-6 \neq 6$ (`Papers.arxiv_2610_37207.erratum_gaugeGroup_sign_counterexample`). The repaired exponent $\sum_i d_i$ is proved in `Papers.arxiv_2610_37207.natCard_gaugeGroup_eq_eval` and `Papers.arxiv_2610_37207.card_gaugeGroup_eq_eval` and used in all stack-volume and plethystic-logarithm identities (`nilpotentRepStackVol_eq_div_gaugeGroup`, `nilpotentModuliStackVol_eq_sum_div_gaugeGroup`, `nilpotentKacLaurent_substituted_formula`).
- **Section 4.2 constant term at $\mathbf{d} = 0$ (`main.tex`, line 289, `arXiv:2610.37207v1`):** The prose writes $\frac{[N_{\mathbf{d}}]}{[G_{\mathbf{d}}]} = 0$ for $\mathbf{d} = 0$, whereas $\frac{[N_0]}{[G_0]} = 1 \neq 0$ (which is also the coefficient $1$ immediately used on line 292 in $1 + \sum_{\mathbf{d} > 0} \frac{[N_{\mathbf{d}}]}{[G_{\mathbf{d}}]} z^{\mathbf{d}}$). Witnessed by `Papers.arxiv_2610_37207.erratum_repStackVol_zero_ne_zero` and proved in full in `Papers.arxiv_2610_37207.coeff_nilpotentRepStackVol_zero`.

## Modules

- `Papers.arxiv_2610_37207` (`Papers/arxiv_2610_37207.lean`): public umbrella module re-exporting all seven formalization modules below.
- `Papers.arxiv_2610_37207.Defs` (`Papers/arxiv_2610_37207/Defs.lean`): `IsNegativeEnoughEulerForm`, combinatorial equivalence `isNegativeEnoughEulerForm_iff_card_hom`, concrete witness `TwoVertexNegQuiver`, Definition 3.1 presentation (`NilpotentKacGen`, `nilpotentKacCartan`, `nilpotentKacRelator`, `nilpotentKacIdeal`, `nilpotentKacLie`, `nilpotentKacGrade`), and Conjecture 3.3 (`NilpotentKacConjectureOn`, `NilpotentKacConjecture`).
- `Papers.arxiv_2610_37207.NilpotentPolynomial` (`Papers/arxiv_2610_37207/NilpotentPolynomial.lean`): Section 2 point counts (Corollary 2.1), gauge-group cardinality and sign-exponent counterexample, nilpotent representation/moduli stack volumes, and explicit plethystic-logarithm formulas.
- `Papers.arxiv_2610_37207.NilpotentKacAlgebra` (`Papers/arxiv_2610_37207/NilpotentKacAlgebra.lean`): Remark 3.2 Borcherds–Cartan comparison (`IsSymmBorcherdsCartan`, `nilpotentKacLieEquivBorcherds`), Definition 4.1 (`BSVKacGen`, `bsvKacLie`), Proposition 4.2 isomorphism for cycle-free-except-loops quivers (`nilpotentKacLieEquivBSVKac`, `twoVertex_cycleFree_bsvKac_witness`), and base-degree verification (`0`, $\mathbf{s}_i$, one-vertex `[0]`/`[1]`).
- `Papers.arxiv_2610_37207.NegativeEnoughSeries` (`Papers/arxiv_2610_37207/NegativeEnoughSeries.lean`): Section 4.2 $q = 0$ evaluation of stack volumes (`coeff_nilpotentRepStackVol_zero`, `coeff_nilpotentModuliStackVol_zero`), generating series, Lemma 4.3 (`lemma_4_3_nilpotentKacZeroVal_negativeEnough`), and Remark 4.4 sharpness witness (`remark_4_4_oneLoop_not_negativeEnough`).
- `Papers.arxiv_2610_37207.NegativeEnoughMain` (`Papers/arxiv_2610_37207/NegativeEnoughMain.lean`): free Lie algebra isomorphism (`nilpotentKacLieEquivFreeLie`), weighted PBW dimension formula, and unconditional proof of Conjecture 3.3 for negative-enough Euler form (`nilpotentKacConjectureOn_of_isNegativeEnoughEulerForm`).
- `Papers.arxiv_2610_37207.SimpleRepresentations` (`Papers/arxiv_2610_37207/SimpleRepresentations.lean`): Section 5 Le Bruyn–Procesi simple dimension vectors (Theorem 5.1, Remark 5.2), real and imaginary simples (Definition 5.3), and generator classification (Lemma 5.4).
- `Papers.arxiv_2610_37207.AppendixTables` (`Papers/arxiv_2610_37207/AppendixTables.lean`): Section 7 selected Appendix verifications across Tables 1–5 (`MatrixQuiver`, `OneLoopQuiver`).

## Supporting Reusable Library Modules

Paper-independent reusable foundations added under `PaperLib/`:

- `PaperLib.RingTheory.PowerSeries.MvPlethystic` — multivariate plethystic exponential and logarithm (`mvPlethysticExpWith`, `mvPlethysticLogWith`, Adams operations).
- `PaperLib.Algebra.Lie.WeightedFreeLie`, `PaperLib.Algebra.Lie.WeightedPBW` — multidegree-weighted free Lie algebras and graded PBW dimension formula via multidimensional Lyndon words (`lyndonDimSum`).
- `PaperLib.RepresentationTheory.Quiver.Nullcone`, `StackVolume`, `EulerDurfeeSeries`, `LooplessRepVolume`, `LooplessStackVolume`, `LooplessKacSeries` — quiver nullcone counting polynomials, stack-volume recurrences, Euler–Durfee $q$-series identity, and one-vertex loopless Kac series.
- `PaperLib.RepresentationTheory.Quiver.ArrowContraction`, `BurnsideDensity`, `SimpleDimNecessity`, `SimpleDimReduction`, `SimpleDimVector`, `StrongConnectivity` — strongly connected subquivers, cycle-free-except-loops structure, and Le Bruyn–Procesi simple dimension-vector theorem.

## Correspondence to Source

| Paper Item | Lean Declaration(s) |
| --- | --- |
| Section 2, Corollary 2.1 | `corollary_2_1_nullcone_counting_poly`, `nullconeCountingPoly_explicit_formula`, `nullconeLaurentSeries_explicit_formula` |
| Section 2, Eq. (2) & Plethystic Log | `card_gaugeGroup_eq_eval`, `erratum_gaugeGroup_sign_counterexample`, `nilpotentRepStackVol_eq_div_gaugeGroup`, `nilpotentModuliStackVol_eq_sum_div_gaugeGroup`, `nilpotentKacLaurent_substituted_formula` |
| Section 3, Definition 3.1 | `NilpotentKacGen`, `nilpotentKacCartan`, `nilpotentKacRelator`, `nilpotentKacIdeal`, `nilpotentKacLie`, `nilpotentKacGrade` |
| Section 3, Remark 3.2 | `isSymmBorcherdsCartan_nilpotentKacCartan`, `borcherdsPosLie`, `nilpotentKacLieEquivBorcherds` |
| Section 3, Conjecture 3.3 | `NilpotentKacConjectureOn`, `NilpotentKacConjecture` |
| Section 4.1, Definition 4.1 & Proposition 4.2 | `BSVKacGen`, `bsvKacLie`, `nilpotentKacLieEquivBSVKac`, `finrank_nilpotentKacGrade_eq_bsvKacGrade`, `twoVertex_cycleFree_bsvKac_witness` |
| Section 4.2, Negative-Enough Euler Form | `IsNegativeEnoughEulerForm`, `isNegativeEnoughEulerForm_iff_card_hom`, `TwoVertexNegQuiver` |
| Section 4.2, Lemma 4.3 & Remark 4.4 | `erratum_repStackVol_zero_ne_zero`, `lemma_4_3_nilpotentKacZeroVal_negativeEnough`, `remark_4_4_oneLoop_not_negativeEnough` |
| Section 4.2, Main Theorem (Conj. 3.3) | `nilpotentKacLieEquivFreeLie`, `nilpotentKacConjectureOn_of_isNegativeEnoughEulerForm` |
| Section 5, Theorem 5.1 & Remark 5.2 | `theorem_5_1_simple_dimVector_iff`, `theorem_5_1_simple_quiverRep_iff`, `theorem_5_1_explicit_branches`, `remark_5_2_*` |
| Section 5, Definition 5.3 & Lemma 5.4 | `IsRealSimpleDimVector`, `IsImaginarySimpleDimVector`, `lemma_5_4_nilpotentKacGen_iff` |
| Section 6, Conjecture 6.1 | Omitted: unproved geometric BPS conjecture on $H^0(\mathcal{M}_Q, i^!\mathcal{G}_{\mathbf{d}})$ attributed to private communication (perverse sheaves and $i^!$ on coarse moduli spaces of preprojective algebras are not constructed in Lean). |
| Section 7, Appendix Tables 1–5 | `nilpotentKacConjectureOn_of_unique_isEmpty`, `table_1_col_zero_witness`, `table_1_col_one_witness`, `table_1_ge_two_loops_complete`, `table2_q16_witnesses`, `finrank_nilpotentKacGrade_table2Q9`, `table3_q9_witnesses`, `table4_q4_disconnected_witness`, `table5_q1_disconnected_witness` |
