# Concentration Inequalities for Vector-Valued Martingales

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of **Tomas Juškevičius and Matas Šileikis**, *Concentration inequalities for vector-valued martingales* (`arXiv:2610.31449`, dated `2026-10-22`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only—with zero imported `megatheorem`s and zero open-conjecture hypotheses.

## Formalization Notes

None (`## Formalization Notes`).

## Source & Attribution

- **Title**: *Concentration inequalities for vector-valued martingales*
- **Authors**: Tomas Juškevičius and Matas Šileikis
- **Copyright**: Copyright © 2026 Tomas Juškevičius and Matas Šileikis, retained under the Creative Commons Attribution 4.0 International license
- **Source**: [https://arxiv.org/abs/2610.31449](https://arxiv.org/abs/2610.31449) (`arXiv:2610.31449v1`, `math.PR`, publication date `2026-10-22` per `SOURCE_LICENSE.txt`; compiled TeX `main__3_.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available" basis without warranties or conditions of any kind, express or implied, as set forth in Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2610.31449.lean` and `Papers/arxiv-2610.31449/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating and proving its mathematical definitions, lemmas, and theorems in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, theorem, remark, and equation in `main__3_.tex` (Sections 1–4) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Moreover, all three cited external results used in Section 4—Kallenberg and Sztencel's (1991) planar martingale reduction, Eaton's (1970) Rademacher majorization / product $\cosh$ inequality and Pinelis's (1994) Rademacher-to-Gaussian comparison, and Bentkus, Kalosha, and van Zuijlen's (2006) cubic Gaussian moment-inversion inequality—are proved from first principles in reusable `PaperLib.Probability.*` modules rather than assumed:

- **Carrier generality**: Whereas the paper states its main inequalities for martingales in a Euclidean space, the main concentration bounds (`Papers.arxiv_2610_31449.VectorMartingale.measureReal_norm_ge_le_subgaussian_tail`, `Papers.arxiv_2610_31449.VectorMartingale.measureReal_norm_ge_le_large_deviation_tail`, `Papers.arxiv_2610_31449.VectorMartingale.integral_cosh_mul_norm_le_prod`, and `Papers.arxiv_2610_31449.VectorMartingale.measureReal_norm_ge_le_pinelis`) hold for discrete-time martingales $(M_k)_{k \ge 0}$ taking values in an **arbitrary real Hilbert space** `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`), with no finite-dimensionality or separability assumption, under almost-sure initial vanishing `M 0 =ᵐ[P] 0` and `0`-indexed increment bounds `∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ a k`.
- **Reusable probability foundations (`PaperLib/Probability/`)**:
  - `PaperLib.Probability.Martingale.KallenbergSztencel`: discrete-time Kallenberg–Sztencel planar martingale reduction (`MeasureTheory.exists_martingale_finTwo_identDistrib_norm`), adjoining $n$ fair Bernoulli coins and separability-free unit-direction projections.
  - `PaperLib.Probability.Concentration.RademacherComparison`: smooth $\sqrt{\cdot}$-convexity, Eaton's (1970) Robin-Hood majorization and product $\cosh$ bound (`ProbabilityTheory.prod_range_cosh_mul_le_cosh_pow`), and Pinelis's (1994, Corollary 2.7) `IsNConvexOrder 4` Rademacher-to-Gaussian comparison (`ProbabilityTheory.integral_range_rademacher_le_gaussianReal_of_convex_secondDeriv`).
  - `PaperLib.Probability.GaussianTail.CubicInversion`: Bentkus–Kalosha–van Zuijlen (2006, Lemma 1.1, $\alpha = 3$) cubic Gaussian tail inversion (`ProbabilityTheory.sInf_integral_posPart_sub_cube_div_le_gaussianReal`, `ProbabilityTheory.exists_lt_integral_even_cubic_div_le_gaussianReal`) derived from strict log-concavity of the Gaussian tail `ProbabilityTheory.gaussianQ`.

## Section-to-Module Mapping

| Paper section & statements | Lean 4 module | Key declarations |
|:--- |:--- |:--- |
| Section 3 (Lemma 4, Lemma 5 / definition of $f_r$, Lemma 6) | `Papers/arxiv-2610.31449/SingleStep.lean` | `Papers.arxiv_2610_31449.VectorMartingale.monotoneOn_deriv_div_self`, `Papers.arxiv_2610_31449.VectorMartingale.rademacherMix`, `Papers.arxiv_2610_31449.VectorMartingale.rademacherMix_eq_integral`, `Papers.arxiv_2610_31449.VectorMartingale.even_rademacherMix`, `Papers.arxiv_2610_31449.VectorMartingale.contDiff_rademacherMix`, `Papers.arxiv_2610_31449.VectorMartingale.convexOn_rademacherMix`, `Papers.arxiv_2610_31449.VectorMartingale.convexOn_iteratedDeriv_two_rademacherMix`, `Papers.arxiv_2610_31449.VectorMartingale.planar_single_pointwise_affine_bound`, `Papers.arxiv_2610_31449.VectorMartingale.integral_norm_add_le_rademacherMix` |
| Section 3 (Theorem 3) & Section 1 pathwise bound | `Papers/arxiv-2610.31449/Moments.lean` | `Papers.arxiv_2610_31449.VectorMartingale.norm_martingale_le_sum_ae`, `Papers.arxiv_2610_31449.VectorMartingale.integral_norm_martingale_le_rademacher` |
| Section 1 (Theorem 1) & Section 4 (Lemmas 7, 8, and 9) | `Papers/arxiv-2610_31449/SubgaussianTail.lean` | `Papers.arxiv_2610_31449.VectorMartingale.exists_planar_martingale_identDistrib_norm`, `Papers.arxiv_2610_31449.VectorMartingale.integral_rademacher_le_gaussianReal`, `Papers.arxiv_2610_31449.VectorMartingale.lintegral_rademacher_le_gaussianReal`, `Papers.arxiv_2610_31449.VectorMartingale.sInf_integral_posPart_sub_cube_div_le_gaussianReal`, `Papers.arxiv_2610_31449.VectorMartingale.measureReal_norm_ge_le_subgaussian_tail`, `Papers.arxiv_2610_31449.VectorMartingale.exists_nontrivial_subgaussian_tail_witness_finThree` |
| Section 1 (Pinelis's inequality, Theorem 2, $x > na$ remark) & Section 4 (cosh moment bound, Cramér dual) | `Papers/arxiv-2610_31449/LargeDeviationTail.lean` | `Papers.arxiv_2610_31449.VectorMartingale.integral_cosh_mul_norm_le_prod`, `Papers.arxiv_2610_31449.VectorMartingale.binaryEntropyRate`, `Papers.arxiv_2610_31449.VectorMartingale.sSup_cramer_cosh_eq_binaryEntropyRate`, `Papers.arxiv_2610_31449.VectorMartingale.sSup_cramer_cosh_mul_eq_mul_binaryEntropyRate`, `Papers.arxiv_2610_31449.VectorMartingale.measureReal_norm_ge_le_large_deviation_tail`, `Papers.arxiv_2610_31449.VectorMartingale.measureReal_norm_ge_eq_zero_of_mul_avg_lt`, `Papers.arxiv_2610_31449.VectorMartingale.measureReal_norm_ge_le_pinelis`, `Papers.arxiv_2610_31449.VectorMartingale.exists_nontrivial_largeDeviation_witness_finThree` |
| Top-level export | `Papers/arxiv-2610.31449.lean` | Re-exports all four paper submodules |
