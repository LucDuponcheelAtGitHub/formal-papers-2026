# On the Converse of the Shimorin–Peláez–Rättyä–Wick Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuerang Li and Zipeng Wang, *On the converse of the
Shimorin–Peláez–Rättyä–Wick theorem* (`arXiv:2604.10464`, compiled source
`2026-Shimorin_kernel-v7.tex`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *On the converse of the Shimorin–Peláez–Rättyä–Wick theorem*
- **Author(s)**: Yuerang Li, Zipeng Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2604.10464 (`arXiv:2604.10464v1`);
  DOI: https://doi.org/10.4153/s0008439526102562; Canadian Mathematical Bulletin
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source paper. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate lemmas, remarks, and main theorems of
`2026-Shimorin_kernel-v7.tex` (`arXiv:2604.10464`) are formalized
with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no additional axioms or unproved hypotheses. All paper declarations live inside
`namespace Papers.arxiv_2604_10464` and are built on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers for the unit disc `Metric.ball (0 : ℂ) 1`, normalized area measure
`Complex.diskAreaMeasure`, radial disc measure `Complex.radialDiskMeasure`, weighted Bergman spaces
and reproducing kernels (`Complex.MeasureBergmanSpace`, `Complex.IsBergmanRKHS`,
`Complex.measureBergmanKernel`, `Complex.IsBergmanKernel`), $\widehat{\mathcal{D}}$-weights
(`Complex.IsDhatWeight`), subharmonic/log-subharmonic functions (`Complex.IsPlurisubharmonicOn`,
`Complex.IsLogSubharmonicOn`), and harmonic Hausdorff moment transforms
(`HarmonicMoment.harmonicBernsteinTransform`, `HarmonicMoment.harmonicMomentTransform`,
`HarmonicMoment.harmonicReciprocalMeasure`).

## Module Map

- `Papers/arxiv_2604_10464.lean`: Top-level export module.
- `Papers/arxiv_2604_10464/ShimorinKernel.lean`: Definition and Taylor expansion of the
  Shimorin-type kernel $S_\nu$, the Peláez–Rättyä–Wick condition, and the Section 2 Berg–Durán
  reciprocal Hausdorff moment lemmas.
- `Papers/arxiv_2604_10464/BergmanRepresentation.lean`: RKHS criterion for radial weights,
  construction and structural properties of the radial measure $\omega$ (finiteness via $f(1/2)$,
  vanishing mass at $1$, tail positivity, and $\widehat{\mathcal{D}}$-doubling), and proofs of
  Theorems 2.1 and 1.1.
- `Papers/arxiv_2604_10464/LogSubharmonicConvexity.lean`: Potential-theoretic lemmas from
  Section 3 (Ransford boundary integrability, logarithmic convexity of radial log-subharmonic
  functions, and removable-singularity extension of radial log-convex weights).
- `Papers/arxiv_2604_10464/MainTheorem.lean`: Polar-to-Laplace change of variables, proofs of
  Theorems 3.1 and 1.2 (plus the unconditional Question 1 characterization), and explicit
  witnesses (unweighted Bergman kernel, singular-at-origin weight $2|z|^2$, and Szegő kernel
  refutation).

## Source Correspondence

| Source item (`2026-Shimorin_kernel-v7.tex`) | Lean declaration(s) in `Papers.arxiv_2604_10464` |
|:--- |:--- |
| Section 1, Shimorin-type kernel $S_\nu$ & Hardy example | `shimorinKernel`, `hasSum_shimorinKernel`, `shimorinKernel_dirac_zero` |
| Section 1, Peláez–Rättyä–Wick condition (`\eqref{eq:prw}`) | `IsPelaezRattyaWick`, `isPelaezRattyaWick_iff_tendsto_harmonicBernsteinTransform` |
| Theorem 1.1 | `isBergmanKernel_shimorinKernel_iff` |
| Theorem 1.2 & Question 1 | `isRadialLogSubharmonicBergmanKernel_shimorinKernel_iff_of_prw`, `isRadialLogSubharmonicBergmanKernel_shimorinKernel_iff` |
| Theorem 2.1 | `exists_radialDiskMeasure_bergmanKernel_eq_shimorinKernel_iff`, `exists_dhatWeight_bergmanKernel_eq_shimorinKernel_iff`, `isDhatWeight_of_measureBergmanKernel_eq_shimorinKernel` |
| Remark 2.2 (RKHS criterion for radial weights) | `isBergmanRKHS_radialDiskMeasure_iff_tail_pos` |
| Lemma 2.2 | `harmonicHausdorffReciprocal_exists`, `exists_hausdorffMoment_reciprocal_of_represents` |
| Lemma 2.3 | `harmonicBernsteinTransform_decomp`, `harmonicProductSemigroup`, `harmonicReciprocalMeasure_representation` |
| Theorem 3.1 | `exists_radial_logSubharmonic_bergmanKernel_eq_shimorinKernel_iff` |
| Lemma 3.2 | `ae_bot_lt_circle_of_isPlurisubharmonicOn`, `circle_integrableOn_toReal_of_isPlurisubharmonicOn`, `circle_negPart_lintegral_lt_top_of_isPlurisubharmonicOn`, `circle_erealAverage_gt_bot_of_isPlurisubharmonicOn` |
| Lemma 3.3 | `pos_of_radial_isLogSubharmonicOn`, `convexOn_log_radial_of_isLogSubharmonicOn` |
| Lemma 3.4 | `isLogSubharmonicOn_radialLogConvexWeight_punctured`, `isLogSubharmonicOn_radialLogConvexWeightExt_of_bddAbove`, `isLogSubharmonicOn_radialLogConvexWeightExt` |
