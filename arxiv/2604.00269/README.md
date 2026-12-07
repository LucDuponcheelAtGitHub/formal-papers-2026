# Formalization of *"Harmonic mappings, univalence criteria and a theorem of Lehtinen"* (`arXiv:2604.00269v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Iason Efraimidis and Rodrigo Hernández, *"Harmonic mappings, univalence criteria and a theorem of
> Lehtinen"*, `arXiv:2604.00269v2` (DOI `10.1007/s41478-026-01157-y`).

All declarations are packaged inside `namespace Papers.arxiv_2604_00269` across the modules in
[`Papers/arxiv_2604_00269/`](Papers/arxiv_2604_00269/), built on canonical complex-analytic,
hyperbolic-geometry, and planar-harmonic carriers in `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

During the Lean 4 formalization of Iason Efraimidis and Rodrigo Hernández, *"Harmonic mappings,
univalence criteria and a theorem of Lehtinen"* (`arXiv:2604.00269v2`,
`Efraimidis,Hernandez_-_revised_manuscript.tex`), one standing convention in Proposition 1 was made
explicit and verified for sharpness under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and Remark 2's puncture-positivity and twice-punctured-plane statements were
analyzed under Section 1's single-valued holomorphic definition:

### Sense-preservation convention in Proposition 1 (`Efraimidis,Hernandez_-_revised_manuscript.tex:L316–318`)

Proposition 1 (`L316–318`) states:

> Let $f = h + \overline{g}$ be a locally univalent harmonic mapping in $\mathbb{D}$, for which
> $h''(0) = 0$. If $|Sh(z)| \le 2c^2$, where $c \approx 0.6533$ is the first non-negative solution
> of the equation $2x \tan x = 1$, then $f$ is injective.

Its proof invokes `[ACHS26, Theorem 5.2]` to deduce convexity of $h(\mathbb{D})$ and then applies
`[CH07]`, which follows the standard planar harmonic-mapping convention of `[Du]` that locally
univalent harmonic mappings $f = h + \overline{g}$ are **sense-preserving** ($|g'(z)| < |h'(z)|$,
i.e., $J_f(z) > 0$). Under the literal local-univalence definition $J_f \ne 0$ from Section 1
(`L108`), orientation-reversing mappings ($|g'| > |h'|$) are also locally univalent, and the
explicit witness

$$h(z) = z, \qquad g(z) = 100\,e^{4z}$$

(`senseReversingWitnessH`, `senseReversingWitnessG`, `senseReversingWitnessF`) satisfies
$h''(0) = 0$, $Sh \equiv 0 \le 2c^2$, and $J_f(z) = 1 - 160000\,e^{8\operatorname{Re}z} < 0$
throughout $\mathbb{D}$, yet fails injectivity at $-\tfrac{1}{2} \pm i y_*$ for some
$y_* \in (3/4, 4/5)$ ([`proposition1_requires_sensePreserving`](Papers/arxiv_2604_00269/ConvexUnivalence.lean),
[`not_proposition1_of_isLocallyUnivalentOn`](Papers/arxiv_2604_00269/ConvexUnivalence.lean)). Making
the standard sense-preserving hypothesis (`Complex.IsSensePreservingOn` /
`∀ z ∈ ball 0 1, ‖deriv g z‖ < ‖deriv h z‖`) explicit yields Proposition 1 unconditionally in
[`proposition1`](Papers/arxiv_2604_00269/ConvexUnivalence.lean) and
[`proposition1_isSensePreserving`](Papers/arxiv_2604_00269/ConvexUnivalence.lean), verified jointly on a non-linear witness
in [`proposition1_joint_witness`](Papers/arxiv_2604_00269/ConvexUnivalence.lean).

### Twice-punctured sphere inner radius in Remark 2 (`Efraimidis,Hernandez_-_revised_manuscript.tex:L199–203`)

Remark 2 (`L202`) states for any sphere $\Omega = \overline{\mathbb{C}} \setminus P$ with finitely
many punctures ($|P| \ge 3$) that $0 < \sigma(\Omega) \le \sigma(\mathbb{C}_{0,1})$, where
$\mathbb{C}_{0,1} = \mathbb{C} \setminus \{0, 1\}$, and remarks that estimating
$\sigma(\mathbb{C}_{0,1})$ or showing $\sigma(\mathbb{C}_{0,1}) \le 2$ appears open. Both strict
positivity $0 < \sigma(\Omega)$ (`remark2_puncture_sphericalInnerRadius_pos` /
`innerRadius_sdiff_finset_pos`) and monotonicity (`remark2_puncture_filling_subset`,
`remark2_puncture_filling`, `remark2_puncture_chain`) are formalized unconditionally here.
Moreover, under Section 1's single-valued holomorphic Schwarzian-norm definition (`Complex.innerRadius`,
testing global injectivity of single-valued locally univalent holomorphic maps $f : \Omega \to \mathbb{C}$),
any such function on $\mathbb{C}_{0,1}$ with $\|Sf\|_{\mathbb{C}_{0,1}} < \infty$ has rational
Schwarzian with at most simple poles at $\{0, 1\}$ satisfying $\sum a_q = 0$ and $\sum q a_q = 0$,
forcing $Sf \equiv 0$ and hence Möbius global univalence; consequently
`sphericalInnerRadius ((↑) '' ({(0 : ℂ), 1}ᶜ)) = ⊤` (`innerRadius_compl_zero_one_eq_top`,
`remark2_sphericalInnerRadius_compl_zero_one_eq_top`). Accordingly, Remark 2's comment (`L202–203`)
that estimating $\sigma(\mathbb{C}_{0,1})$ or showing $\sigma(\mathbb{C}_{0,1}) \le 2$ appears open
is literary commentary in the paper rather than a proved claim, and is not asserted here.

## Source & Attribution

- **Title**: *Harmonic mappings, univalence criteria and a theorem of Lehtinen*
- **Author(s)**: Iason Efraimidis, Rodrigo Hernández
- **Copyright**: Copyright © 2026 Iason Efraimidis, Rodrigo Hernández (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00269 (`arXiv:2604.00269v2`); DOI: https://doi.org/10.1007/s41478-026-01157-y; Springer Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2604.00269v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Section 3's two open conjectures (`Complex.HarmonicInnerRadiusBallEqThreeHalvesConjecture` and `Complex.HarmonicSchwarzianHomeomorphExtensionConjecture` in `PaperLib.Analysis.HarmonicMapping.Schwarzian`) are represented as canonical `Prop` definitions and related by the unconditional implication `Papers.arxiv_2604_00269.conjecture2_implies_conjecture1`.

## Scope

- **Introduction & Section 2 (Theorem 1)**: Chart-independent Möbius-invariant spherical inner radii $\sigma(\Omega)$ and $\sigma_H(\Omega)$ on `OnePoint ℂ`, domain monotonicity $\sigma_H(\Omega) \le \sigma_H(\mathbb{D})$ for domains omitting a nonempty open set, non-injectivity and harmonic Schwarzian norm bound for $f_\alpha$ ($\alpha > 1$), and $\sigma_H(\mathbb{D}) \le 3/2$ (`theorem_main`, `sphericalHarmonicInnerRadius_ball_joint_witness`).
- **Remarks 1 & 2**: The holomorphic Lehtinen inequality $\sigma(\Omega) \le \sigma(\mathbb{D}) = 2$ (`remark1_sphericalInnerRadius_le_ball`, `remark1_sphericalInnerRadius_le_two`), finite-puncture strict positivity (`innerRadius_sdiff_finset_pos`, `remark2_puncture_sphericalInnerRadius_pos`), finite-puncture filling monotonicity and full Remark 2 chain $0 < \sigma(\overline{\mathbb{C}} \setminus P) \le \sigma(\mathbb{C}_{0,1})$ (`remark2_puncture_filling_subset`, `remark2_puncture_filling`, `remark2_puncture_chain`, `remark2_puncture_harmonicInnerRadius_le`), and exact evaluation `innerRadius_compl_zero_one_eq_top` / `remark2_sphericalInnerRadius_compl_zero_one_eq_top`. Remark 2 also mentions background literature characterizations of $\sigma(\Omega) = 0$ by Gehring (`[Ge77]`) and Beardon–Gehring (`[BG80]`) for non-Jordan simply connected domains and finitely connected domains with a non-point boundary component; those cited zero-radius characterizations are background context rather than proved claims of the paper and are not restated or axiomatized here.
- **Section 3 (Conjectures 1–2)**: Horizontal shear identities (`exampleH_one_sub_exampleG_one`, `harmonicDilatation_exampleF_one`), global univalence of $f_1$ on the closed unit disk (`injOn_exampleF_one_closedBall`), exact norm $\|S_{f_1}\|_{\mathbb{D}} = 3/2$ (`harmonicSchwarzianNorm_exampleF_one`), and the unconditional implication showing that the homeomorphic-extension conjecture implies $\sigma_H(\mathbb{D}) = 3/2$ (`conjecture2_implies_conjecture1`).
- **Section 4 (Lemma 1, Theorem 2, harmonic Möbius maps, and Proposition 1)**: Second-order Schwarz–Pick inequality (`lemma_hyperbolicDeriv_second_bound`), affine-invariant harmonic order criterion (`theorem_harmonicOrder_univalence`, `theorem_harmonicOrder_univalence_of_isLocallyUnivalentOn`, `theorem_harmonicOrder_univalence_add_conj`), exact affine hyperbolic derivative transformation law (`hyperbolicDeriv_moebius_affine_post`, `norm_hyperbolicDeriv_moebius_affine_post`), verification for harmonic Möbius transformations (`harmonicMobius_satisfies_thm2`, `harmonicMobius_injOn`, `harmonicMobius_joint_witness`), and Proposition 1 under sense-preservation (`proposition1`, `proposition1_isSensePreserving`, `proposition1_joint_witness`, together with the sharpness witnesses `proposition1_requires_sensePreserving` and `not_proposition1_of_isLocallyUnivalentOn`).

## Module Map

| Module | Summary |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2604_00269/Defs.lean) | Core definitions: spherical domains, Möbius charts, $\sigma$ and $\sigma_H$, $\omega^*$, $A_f$, $f_\alpha = h_\alpha + \overline{g_\alpha}$, and harmonic Möbius maps |
| [`SphericalInnerRadius.lean`](Papers/arxiv_2604_00269/SphericalInnerRadius.lean) | Chart independence and Möbius invariance of $\sigma(\Omega)$ and $\sigma_H(\Omega)$ on `OnePoint ℂ` |
| [`ExampleFamily.lean`](Papers/arxiv_2604_00269/ExampleFamily.lean) | Analytical properties of $\omega^*$, $A_f$, $f_\alpha = h_\alpha + \overline{g_\alpha}$, and $\alpha = 1$ shear identities |
| [`DomainNormalization.lean`](Papers/arxiv_2604_00269/DomainNormalization.lean) | Möbius normalization of spherical domains into `Metric.ball (0 : ℂ) 1` for Theorem 1 and Remark 1 |
| [`Lehtinen.lean`](Papers/arxiv_2604_00269/Lehtinen.lean) | Theorem 1 ($\sigma_H(\Omega) \le \sigma_H(\mathbb{D}) \le 3/2$) and joint non-vacuity witness |
| [`PunctureDensity.lean`](Papers/arxiv_2604_00269/PunctureDensity.lean) | Puncture/infinity hyperbolic density bounds, partial-fraction Schwarzian representation on `ℂ \ S`, and `innerRadius_compl_zero_one_eq_top` |
| [`PuncturePositivity.lean`](Papers/arxiv_2604_00269/PuncturePositivity.lean) | Uniform small-Schwarzian ODE barrier and strict positivity `0 < Complex.innerRadius ((S : Set ℂ)ᶜ)` for `2 ≤ S.card` |
| [`RemarksAndConjectures.lean`](Papers/arxiv_2604_00269/RemarksAndConjectures.lean) | Remarks 1–2 ($\sigma(\Omega) \le 2$, puncture positivity, filling monotonicity, $\sigma(\mathbb{C}_{0,1}) = \top$), $f_1$ univalence on $\overline{\mathbb{D}}$ and $\|S_{f_1}\| = 3/2$, Conjecture 2 $\implies$ Conjecture 1 |
| [`HarmonicOrder.lean`](Papers/arxiv_2604_00269/HarmonicOrder.lean) | Lemma 1 ($\omega^*$ second-order bound) and Theorem 2 (`theorem_harmonicOrder_univalence`, `theorem_harmonicOrder_univalence_of_isLocallyUnivalentOn`) |
| [`HarmonicMobius.lean`](Papers/arxiv_2604_00269/HarmonicMobius.lean) | Harmonic Möbius maps ($S_f = SM \equiv 0$, $\omega^* \equiv 0$, injectivity, joint witness) and affine hyperbolic derivative transformation (`L283`) |
| [`ConvexUnivalence.lean`](Papers/arxiv_2604_00269/ConvexUnivalence.lean) | Proposition 1 (`L316–322`, `proposition1`, `proposition1_isSensePreserving`, `proposition1_joint_witness`) and sense-reversing witnesses (`proposition1_requires_sensePreserving`, `not_proposition1_of_isLocallyUnivalentOn`) |

## Upstream Reusable Mathematical Components

The formalization builds on reusable, paper-independent complex-analytic infrastructure in `PaperLib` and `TauCeti`:
- Hyperbolic metric density, planar Schwarzian norms, inner radii, and finite-puncture monotonicity (`PaperLib.Analysis.Complex.HyperbolicDomain.Density`).
- Nehari's univalence theorem $\|Sf\|_{\mathbb{D}} \le 2$ (`PaperLib.Analysis.Complex.UnivalentDistortion.Nehari`).
- Study's convexity criterion, Chuaqui–Hernández harmonic univalence for convex analytic parts, and the `ACHS26` Riccati bound for $2x \tan x = 1$ (`PaperLib.Analysis.Complex.UnivalentDistortion.ConvexUnivalence`).
- Planar harmonic pre-Schwarzian, harmonic Schwarzian, Möbius invariance, harmonic inner radius, and canonical `Prop` definitions for the two Section 3 conjectures (`PaperLib.Analysis.HarmonicMapping.Schwarzian`).
