# Formalization of "An Alt-Caffarelli problem for elastic graphs"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marius Müller, *An Alt-Caffarelli problem for elastic graphs* (`arXiv:2610.34447`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` Sobolev and measure-theory carriers (`TauCeti.Wkp volume omega01 2 2`, `TauCeti.Wkp volume omega01 ⊤ 3`, `TauCeti.Wkp volume omega01 1 4`, and `MeasureTheory.Measure.Regular`). All definitions and theorems are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Scope

Every compiled mathematical definition, proposition, lemma, corollary, theorem, and structural remark in `AltCaffarelliElastica.tex` is formalized in full:

- **Main Theorems (§1)**:
  - **Theorem 1** (`theorem_existence_and_nonexistence` in `Nonexistence.lean`): existence of minimizers in $\mathcal{A}_{\mathrm{sym}}(h)$ for all $h > 0$ when $\theta < c_0^2$, and existence of $h_* > 0$ with nonexistence for all $h \ge h_*$ when $\theta > c_0^2$.
  - **Theorem 2** (`theorem_improved_nonexistence_threshold` in `Threshold.lean`): improved explicit nonexistence threshold $h_* = \sup_{b, s > 0} \frac{1}{\sqrt{\theta+b}} \int_{\theta/(\theta+b)}^1 \frac{s^2 y}{(1+s^2 y^2)^{5/4}} \frac{1}{\sqrt{1-y}}\,\mathrm{d}y$ for $\theta > c_0^2$, with nonexistence for all $h \ge h_*$ and the purely analytic strict inequality $h_* < \frac{1}{\sqrt{\theta}} \frac{8}{c_0^2}$.
  - **Theorem 3** (`theorem_structure_of_minimizers` in `Structure.lean`): full structure of non-constant minimizers ($u \in W^{3,\infty}(0, 1)$, $u''(0) = u''(1) = 0$, strict convexity on $(0, 1)$, two-point free boundary $\{u = 0\} = \{a, 1 - a\}$ with $a \in (0, 1/2)$, nonvanishing slope $u'(a), u'(1 - a) \neq 0$, and smooth non-affine graphical elastica decomposition on $[0, a]$, $[a, 1 - a]$, $[1 - a, 1]$).
- **Section 2 (`Auxiliary.lean`, `Existence.lean`, `Nonexistence.lean`)**: auxiliary function $G$, constant $c_0 > 2$, inverse $G^{-1}$, graphical elasticae $u_c$, Propositions 2.1–2.3, Corollary 2.4, small-height and large-height remarks, and Proposition 2.5.
- **Section 3 (`EulerLagrange.lean`, `Regularity.lean`, `Convexity.lean`, `RadonMeasure.lean`, `InnerVariation.lean`, `Structure.lean`)**: Lemma 3.1, Proposition 3.2, Remark 3.3, Lemma 3.4, Lemma 3.5 (Radon measure $\mu$, $u \in W^{3,\infty}$, $v_u \in W^{1,\infty}$), Lemma 3.6 (inner variation), Propositions 3.7–3.9, Remark 3.10, Proposition 3.11, Remark 3.12, Corollary 3.13, Remark 3.14 ($u \notin W^{4,1}(0, 1)$), Corollary 3.15, Remark 3.16, and Proposition 3.17.
- **Section 4 (`ThresholdBounds.lean`, `Threshold.lean`)**: shape parameters $(b, s)$, Proposition 4.1, Corollary 4.2, Proposition 4.3, Remark 4.4, Lemma 4.5, and Lemma 4.6 ($c_0^2 < 6$).

Uncompiled `\if 0 ... \fi` blocks in the source TeX (including the commented-out numerical experiments sketch) are outside the compiled document.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2610_34447.lean` | Umbrella re-exporting all 12 submodules |
| `Papers/arxiv_2610_34447/Defs.lean` | `W^{2,2}(0, 1)` carrier, `C¹` representatives, `𝒜_sym(h)`, `ℬ`, `ℰ_θ`, minimizers, compactness |
| `Papers/arxiv_2610_34447/Auxiliary.lean` | `G`, `c₀ > 2`, `G⁻¹`, and symmetric graphical elasticae `u_c` (§2.1) |
| `Papers/arxiv_2610_34447/Existence.lean` | Propositions 2.1–2.3, Corollary 2.4, existence remarks (§2.2) |
| `Papers/arxiv_2610_34447/Nonexistence.lean` | Proposition 2.5 and Theorem 1 (§§1, 2.3) |
| `Papers/arxiv_2610_34447/EulerLagrange.lean` | Lemma 3.1: Fréchet derivative of `ℬ` and `v_u` formulation (§3.1) |
| `Papers/arxiv_2610_34447/Regularity.lean` | Proposition 3.2, Remark 3.3, Lemma 3.4 (`C^∞` on `{u ≠ 0}`, `u''(0) = u''(1) = 0`) |
| `Papers/arxiv_2610_34447/Convexity.lean` | Propositions 3.7–3.9: convexity, non-flatness `u' ≠ 0`, zero-set dichotomy |
| `Papers/arxiv_2610_34447/RadonMeasure.lean` | Lemma 3.5 and Remark 3.10: finite Radon measure `μ`, `W^{3,∞}`, `v_u ∈ W^{1,∞}` |
| `Papers/arxiv_2610_34447/InnerVariation.lean` | Lemma 3.6: inner-variation identity for `μ` |
| `Papers/arxiv_2610_34447/Structure.lean` | Propositions 3.11 & 3.17, Corollaries 3.13 & 3.15, Remarks 3.12, 3.14 & 3.16, Theorem 3 |
| `Papers/arxiv_2610_34447/ThresholdBounds.lean` | Proposition 4.3, Remark 4.4, Lemmas 4.5–4.6 (`c₀² < 6`, strict analytic threshold bound) |
| `Papers/arxiv_2610_34447/Threshold.lean` | Parameters `(b, s)`, Proposition 4.1, Corollary 4.2, Theorem 2 |

## Source & Attribution

- **Title**: *An Alt-Caffarelli problem for elastic graphs*
- **Author(s)**: Marius Müller
- **Copyright**: Copyright © 2026 Marius Müller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34447 (`arXiv:2610.34447v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Paper: Marius Müller, *An Alt-Caffarelli problem for elastic graphs* (`arXiv:2610.34447`, `AltCaffarelliElastica.tex`).
