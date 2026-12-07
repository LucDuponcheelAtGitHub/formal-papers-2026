# By Law, Every Zero-Mean Risk Is the Difference of Two Equally Distributed Risks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Whitmeyer, *"By Law, Every Zero-Mean Risk Is the Difference of Two Equally Distributed Risks"* (`arXiv:2607.05460v1`, arXiv econ.TH / math.PR, 2026).

## Source & Attribution

- **Title**: *By Law, Every Zero-Mean Risk Is the Difference of Two Equally Distributed Risks*
- **Author(s)**: Mark Whitmeyer
- **Copyright**: Copyright © 2026 Mark Whitmeyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05460 (`arXiv:2607.05460v1`); arXiv econ.TH (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, and theorems in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

- **Complete coverage**: Every mathematical construction, equation, footnote claim, and realization result in `zeromeanrisks.tex` (`arXiv:2607.05460v1`) is formalized with full proofs:
  1. The decomposition $\mu = p_0 \delta_0 + \mu_+ + (-\mathrm{id})_\# \mu_-$ and moment balance $a = \int_0^\infty x\,\mu_+(dx) = \int_0^\infty y\,\mu_-(dy)$ for integrable mean-zero laws $\mu$ on $\mathbb{R}$.
  2. The circle rotation $R_{x, y}$ by $x$ on $[-y, x)$, its Lebesgue invariance, its difference pushforward $y \delta_x + x \delta_{-y}$, and the coupling measure $\nu$ on $\mathbb{R} \times \mathbb{R}$, proving $\nu(\mathbb{R}^2) = 1$, equal marginals, and difference pushforward $\mu$.
  3. The law-level theorem on $(\mathbb{R} \times \mathbb{R}, \nu)$, and realization of random variables $X, Y : S \to \mathbb{R}$ with $P_{(X, Y)} = \nu$, $X \stackrel{d}{=} Y$, and $P_{X - Y} = P_f$ on any atomless probability space $(S, P)$ (proving the nonatomic case of Lemma 1 in Maccheroni, Marinacci, Wang, and Wu, 2025), together with its standard Borel `NullSingletonClass` specialization.
  4. Footnote 1 regularity preservation: $f \in \mathcal{L}^\infty(P) \implies X, Y \in \mathcal{L}^\infty(P)$ and $f \in \mathcal{M}^\infty(P) \implies X, Y \in \mathcal{M}^\infty(P)$, together with the explicit closed-form formula for $\mathbb{E}[|Y|^r]$ when $a > 0$ and $r \ge 1$.
  5. The finite-uniform cyclic partial-sum construction on `Fin n` and arbitrary finite spaces under `ProbabilityTheory.uniformOn Set.univ`, its abstract equal-mass atomic generalization (`IsEqualMassAtomic P`), and the combined maintained adequacy theorem under `IsAtomless P ∨ IsEqualMassAtomic P`.
- **Canonical carriers**: Borel measures, pushforwards, Giry monad `Measure.bind`, uniform discrete measures, and Lebesgue integration use Mathlib's `MeasureTheory.Measure`, `MeasureTheory.volume`, `MeasureTheory.Integrable`, `MeasureTheory.MemLp`, `ProbabilityTheory.IdentDistrib`, and `ProbabilityTheory.uniformOn`; atomless transport and equal-mass atomic decomposition use `PaperLib`'s `MeasureTheory.IsAtomless`, `MeasureTheory.IsAtomless.exists_measurable_map_eq`, `MeasureTheory.isAtomless_iff_nullSingletonClass`, `MeasureTheory.IsEqualMassAtomic`, `MeasureTheory.IsEqualMassAtomic.exists_fin_isAtom_partition`, and `MeasureTheory.exists_ae_eq_const_restrict_of_isAtom`.

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| `zeromeanrisks.tex:41–56` | Definitions of $p_0 = \mu(\{0\})$, $\mu_+ = \mu\vert_{(0, \infty)}$, $\mu_- = (-\mathrm{id})_\#(\mu\vert_{(-\infty, 0)})$, measure decomposition, and moment balance $a = \int_0^\infty x\,\mu_+(dx) = \int_0^\infty y\,\mu_-(dy)$ | `Papers.arxiv_2607_05460.PartDecomposition` (`posPartMeasure`, `negPartMeasure`, `measure_eq_dirac_zero_add_posPart_add_map_neg_negPart`, `posFirstMoment`, `posFirstMoment_eq_integral_negPartMeasure`, `eq_dirac_zero_of_posFirstMoment_eq_zero`) |
| `zeromeanrisks.tex:41–56` | Circle rotation $R_{x, y}$ on $[-y, x)$, Lebesgue invariance, difference pushforward $y \delta_x + x \delta_{-y}$, coupling measure $\nu$, probability mass, equal marginals, and $P_{X - Y} = \mu$ | `Papers.arxiv_2607_05460.Coupling` (`circleRotation`, `map_circleRotation_volume_Ico`, `map_circleRotation_sub_self_volume_Ico`, `rotationFiberMeasure`, `couplingMeasure`, `isProbabilityMeasure_couplingMeasure`, `map_fst_couplingMeasure_eq_map_snd`, `fst_couplingMeasure_eq_snd`, `map_sub_couplingMeasure`) |
| `zeromeanrisks.tex:59–68` (Footnote 1) | Preservation of $\mathcal{L}^\infty$ (`MemLp _ ⊤ P`) and $\mathcal{M}^\infty$ (`HasAllMoments`) when $P_{(X, Y)} = \nu$, and the closed-form $r$-th moment identity for $\mathbb{E}[|Y|^r]$ when $a > 0$ and $r \ge 1$ | `Papers.arxiv_2607_05460.Regularity` (`HasAllMoments`, `hasAllMoments_iff_forall_memLp`, `IdentDistrib.hasAllMoments_iff`, `ae_eq_zero_of_map_eq_couplingMeasure_of_posFirstMoment_eq_zero`, `couplingMeasure_Icc_prod_Icc_eq_one`, `memLp_top_of_map_eq_couplingMeasure`, `integral_abs_rpow_snd_couplingMeasure`, `hasAllMoments_of_map_eq_couplingMeasure`, `integral_abs_rpow_eq_of_map_eq_couplingMeasure`) |
| `zeromeanrisks.tex:34–36, 52, 59–69` | Law-level theorem on $(\mathbb{R}^2, \nu)$, atomless and standard Borel realization with $\mathcal{L}^\infty/\mathcal{M}^\infty$ inheritance, finite-uniform and equal-mass atomic cyclic partial sums, and combined maintained adequacy theorem | `Papers.arxiv_2607_05460.Realization` (`identDistrib_fst_snd_couplingMeasure`, `exists_identDistrib_sub_eq_law_of_isAtomless`, `exists_identDistrib_sub_eq_law_memLp_top_of_isAtomless`, `exists_identDistrib_sub_eq_law_hasAllMoments_of_isAtomless`, `exists_identDistrib_sub_eq_law_of_noAtoms`, `cyclicPartialSum`, `cyclicPartialSumShift`, `exists_identDistrib_sub_eq_of_uniformOn_fin`, `exists_identDistrib_sub_eq_of_uniformOn_fintype`, `exists_identDistrib_sub_eq_of_isEqualMassAtomic`, `exists_identDistrib_sub_eq_law_of_adequate`, `nonvacuity_unitInterval_centered`, `nonvacuity_fin_three_uniform`) |
