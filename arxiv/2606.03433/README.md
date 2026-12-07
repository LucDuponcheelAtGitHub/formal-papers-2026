# First-order Schwartian derivative and some classes of univalent functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milutin Obradović and Nikola Tuneski, *First-order Schwartian derivative
and some classes of univalent functions* (`arXiv:2606.03433v1`, `MONT-2026-3-v1.tex`).

## Scope

All compiled definitions, intermediate coefficient identities, lemmas, theorems, and sharpness
results from the source paper are formalized in Lean 4.

## Module Structure

- [`Papers/arxiv-2606.03433.lean`](Papers/arxiv_2606_03433/): Umbrella module exporting all paper
  declarations inside `namespace Papers.arxiv_2606_03433`.
- [`Papers/arxiv-2606.03433/Defs.lean`](Papers/arxiv_2606_03433/Defs.lean): Section 1 definitions of the bounded-turning
  class $\mathcal{R}(\alpha)$ (`IsBoundedTurningOfOrder`), the Ozaki class $\mathcal{G}(\alpha)$
  (`IsOzakiClassG`), and the class $\mathcal{U}(\lambda)$ (`IsClassU`), together with connections
  to the canonical `PaperLib` classes $\mathcal{A}$ (`Complex.IsNormalizedAnalytic`),
  $\mathcal{S}$ (`Complex.IsSchlicht`), $\mathcal{S}^\star(\alpha)$
  (`Complex.IsStarlikeOfOrder`), $\mathcal{C}(\alpha)$ (`Complex.IsConvexOfOrder`),
  $\mathcal{SS}^\star_\beta$ (`Complex.IsStronglyStarlikeOfOrder`), $\mathcal{SC}_\beta$
  (`Complex.IsStronglyConvexOfOrder`), and $\mathcal{R}(0)$ (`Complex.IsNoshiroWarschawski`),
  plus Equation (2) (`deriv_schwarzian_zero_of_isNormalizedAnalytic`):
  $$S'_f(0) = 24(a_4 - 2 a_2 a_3 + a_2^3).$$
- [`Papers/arxiv-2606.03433/ProkhorovSzynal.lean`](Papers/arxiv_2606_03433/ProkhorovSzynal.lean): Section 2 **Lemma 1**
  (`lemma_one_prokhorov_szynal`, `lemma_one_prokhorov_szynal_sharp`), proving the sharp
  Prokhorov–Szynal bound $|c_3 + \mu c_1 c_2 + \nu c_1^3| \le \Phi(\mu, \nu)$ on
  $D_1 \cup D_2 \cup \{(2, 1)\} \cup D_6$ directly under standard Lean axioms, together with the
  parameter-region membership lemmas for Theorems 1–3.
- [`Papers/arxiv-2606.03433/Subclasses.lean`](Papers/arxiv_2606_03433/Subclasses.lean): Section 2 **Theorem 1**
  (`theorem_one_boundedTurning`, `theorem_one_boundedTurning_sharp`:
  $|S'_f(0)| \le 12(1 - \alpha)$ on $\mathcal{R}(\alpha)$ for $0 \le \alpha < 1$, plus
  Equation (5)), **Theorem 2** (`theorem_two_convex`, `theorem_two_convex_sharp`:
  $|S'_f(0)| \le 4(1 - \alpha)$ on $\mathcal{C}(\alpha)$ for $-\frac{1}{2} \le \alpha < 1$, plus
  Equations (6)–(7)), and **Theorem 3** (`theorem_three_ozaki`, `theorem_three_ozaki_sharp`:
  $|S'_f(0)| \le \alpha^2 + 2\alpha$ on $\mathcal{G}(\alpha)$ for $0 < \alpha \le 1$, plus
  Equations (8)–(9)).
- [`Papers/arxiv-2606.03433/ClassU.lean`](Papers/arxiv_2606_03433/ClassU.lean): Section 2 **Lemma 2**
  (`lemma_two_classU_repr`: representation Equations (10)–(11) for $f \in \mathcal{U}(\lambda)$
  with $0 < \lambda \le 1$) and **Theorem 4** (`theorem_four_classU`,
  `theorem_four_classU_sharp`: $|S'_f(0)| \le 12\lambda$, sharp for
  $f(z) = z / (1 - \frac{\lambda}{2} z^3)$).
- [`Papers/arxiv-2606.03433/GeneralSchlicht.lean`](Papers/arxiv_2606_03433/GeneralSchlicht.lean): Section 3 odd
  square-root transform $f_2(z) = \sqrt{f(z^2)} \in \mathcal{S}$ (`oddSqrtLift`, Equation (13)),
  Grunsky coefficients $\omega_{p,q}$ via Faber polynomials (`oddGrunskyCoeff`), the first-row
  Grunsky inequality (Equation (16), `grunsky_first_row_ineq`), all four Lebedev coefficient
  relations (Equation (17)), optimization of
  $g(x, y) = \frac{1}{\sqrt{5}}\sqrt{1 - x^2 - 3 y^2} + x y$ on $\Omega$ (with unscaled maximum
  $\frac{4\sqrt{3}}{15}$ and scaled value $48 g(1/\sqrt{5}, 1/\sqrt{15}) = \frac{64}{5}\sqrt{3}$),
  and **Theorem 5** (`theorem_five_schlicht`: $|S'_f(0)| \le \frac{64}{5}\sqrt{3}$ for all
  $f \in \mathcal{S}$).

## Source & Attribution

- **Title**: *First-order Schwartian derivative and some classes of univalent functions*
- **Author(s)**: Milutin Obradovic, Nikola Tuneski
- **Copyright**: Copyright © 2026 Milutin Obradovic, Nikola Tuneski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03433 (`arXiv:2606.03433v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
