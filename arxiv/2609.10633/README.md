# Lean 4 Formalization of *A Proof of Liu's Conjecture on the Fundamental Triangle Inequality* (`arXiv:2609.10633v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Proof of Liu's Conjecture on the Fundamental Triangle Inequality*
- **Author(s)**: Tserendorj Batbold
- **Copyright**: Copyright © 2026 Tserendorj Batbold (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10633 (`arXiv:2609.10633v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes the complete proof of Liu's conjecture on the fundamental triangle inequality from Tserendorj Batbold's preprint (`arXiv:2609.10633v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- For every nondegenerate Euclidean triangle $ABC$ (`Affine.Triangle ℝ P`) with side lengths $a, b, c$, circumradius $R$ (`Affine.Simplex.circumradius`), and inradius $r$ (`Affine.Simplex.inradius`),
  $$
    \sum_{\mathrm{cyc}} \left(\frac{a(b+c-a)}{bc}\right)^k
    \begin{cases}
      \ge 2 + \left(\frac{2r}{R}\right)^k, & k > 1,\\
      \le 2 + \left(\frac{2r}{R}\right)^k, & k < 1,
    \end{cases}
  $$
  with equality for $k \ne 0, 1$ if and only if $ABC$ is isosceles, and equality for every nondegenerate triangle when $k = 0$ or $k = 1$.

## Module Structure & Source Correspondence

- **`Papers/arxiv_2609_10633.lean`**: Root module re-exporting the formalization.
- **`Papers/arxiv_2609_10633/AlgebraicLemma.lean`** (Section 2, Lemma 2.1):
  - `Papers.arxiv_2609_10633.constraintSet` and `Papers.arxiv_2609_10633.powerSumObj`: the compact constraint set $\mathcal{S}_q = \{(x, y, z) \in (0, \infty)^3 : x + y + z = 2 + q,\; xyz = q\}$ and objective $F(x, y, z) = x^k + y^k + z^k$.
  - `Papers.arxiv_2609_10633.power_sum_ge_of_one_lt`: $x^k + y^k + z^k \ge 2 + q^k$ for $k > 1$.
  - `Papers.arxiv_2609_10633.power_sum_le_of_lt_one`: $x^k + y^k + z^k \le 2 + q^k$ for $k < 1$.
  - `Papers.arxiv_2609_10633.power_sum_eq_iff_of_ne_zero_ne_one`: equality characterization ($k \ne 0, 1$) by permutations of $(q, 1, 1)$ via Lagrange multipliers, Rolle's theorem, and strict convexity/concavity of $u \mapsto u^k$.
  - `Papers.arxiv_2609_10633.power_sum_eq_of_eq_zero_or_eq_one`: universal equality for $k \in \{0, 1\}$.
- **`Papers/arxiv_2609_10633/TriangleInequality.lean`** (Section 2, Theorem 2.2):
  - `Papers.arxiv_2609_10633.sideA`, `sideB`, `sideC`, `semiperimeter`, `raviU`, `raviV`, `raviW`, `cycTermA`, `cycTermB`, `cycTermC`, `IsIsosceles`: metric elements and Ravi substitution on `Affine.Triangle ℝ P`.
  - `Papers.arxiv_2609_10633.inradius_eq_volume_div_semiperimeter`, `circumradius_eq_mul_sides_div_four_volume`, `volume_sq_eq_heron`, `two_mul_inradius_div_circumradius_eq`, `two_mul_inradius_div_circumradius_le_one`: $r = \Delta/s$, $R = abc/(4\Delta)$, Heron's formula, and Euler's inequality $2r/R \le 1$.
  - `Papers.arxiv_2609_10633.liu_conjecture_gt_one`, `liu_conjecture_lt_one`, `liu_conjecture_eq_iff_isosceles`, `liu_conjecture_eq_of_eq_zero_or_eq_one`: main theorem and equality cases, together with planar triangle witnesses (`modelEquilateral_eq_for_all_exp`, `rightIsosceles_eq_for_all_exp`).
