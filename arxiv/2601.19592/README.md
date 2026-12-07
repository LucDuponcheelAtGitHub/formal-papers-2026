# Torsion Groups and the Bienvenu--Geroldinger Conjecture (`arXiv:2601.19592v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Torsion groups and the Bienvenu--Geroldinger conjecture* by Salvatore
Tringali and Weihao Yan (`arXiv:2601.19592v2`, published in *Bulletin of the London Mathematical
Society* 58 (2026), No. 7, Art. ID e70439, DOI: `10.1112/blms.70439`).

## Source & Attribution

- **Title**: *Torsion groups and the Bienvenu--Geroldinger conjecture*
- **Author(s)**: Salvatore Tringali and Weihao Yan
- **Source**: https://arxiv.org/abs/2601.19592 (`arXiv:2601.19592v2`, corresponding to *Bull. Lond. Math. Soc.* 58 (2026), No. 7, Art. ID e70439, DOI: `10.1112/blms.70439`)
- **Copyright**: Copyright © 2026 Salvatore Tringali and Weihao Yan (retained under the source license).
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2601_19592.lean` and `Papers/arxiv_2601_19592/**/*.lean`) and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Notes

This formalization covers all compiled definitions, lemmas, propositions, theorems, corollaries, and
examples in Sections 1–5 of `arXiv:2601.19592v2` inside `namespace Papers.arxiv_2601_19592` with
zero `sorry`s, using the canonical `ReducedPowerMonoid` and `ReducedFinPowerMonoid` carriers from
`PaperLib.Algebra.Group.Pointwise.PowerMonoid`.

All compiled statements in the paper hold as stated and are formalized without weakening their
hypotheses; see `## Formalization Notes` below for a note on an intermediate step in the proof of
Proposition 4.7.

## Formalization Notes

- **Proposition 4.7 (`04_properties_of_pullback.tex:314–330`, , `arXiv:2601.19592v2`)**:
  All compiled theorem, proposition, lemma, and corollary statements in `arXiv:2601.19592v2` hold as
  stated. In the published proof of Proposition 4.7, where $H$ and $K$ are arbitrary cancellative
  monoids and $x, y \in H$ are torsion elements, the argument assumes $g(xy) \neq g(x) g(y)$,
  deduces $x^2 y^2 = 1_H$ and $x^2 \neq 1_H \neq y^2$ from Lemmas 4.5 and 4.6, obtains
  $g(x^2 y) \neq g(x) g(xy)$, and then invokes Lemma 4.5 (,
  line 330) on the pair $(x, xy)$ to conclude $x^2 (xy)^2 = 1_H$. Because Lemma 4.5 requires both arguments
  to be torsion elements, this intermediate step requires $xy$ to be torsion; in a general
  non-abelian cancellative monoid (even a group), two torsion elements $x, y$ with $x^2 y^2 = 1_H$
  and $x^2 \neq 1_H \neq y^2$ need not have torsion product $xy$. (Theorem 5.1 assumes $H$ is a
  torsion monoid, where $xy$ is automatically torsion, so Theorem 5.1 is unaffected.)
  - **Verified counterexample to the intermediate torsion assumption**: In $\mathrm{GL}_2(\mathbb{Q})$,
    the matrices $x = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ and
    $y = \begin{pmatrix} 0 & -2 \\ 1/2 & 0 \end{pmatrix}$ are torsion elements of order $4$ with
    $x^2 = y^2 = -I \neq I$ and $x^2 y^2 = I$, yet $xy = \mathrm{diag}(-1/2, -2)$ has infinite
    order. This is formally verified as
    `Papers.arxiv_2601_19592.exists_torsion_sq_mul_sq_eq_one_not_torsion_mul` in
    `Papers/arxiv_2601_19592/MainResult.lean`.
  - **Direct unconditional proof**: Proposition 4.7 holds without assuming $xy$ is torsion. Letting
    $n = \mathrm{ord}_H(y) \ge 1$, $a = g(x)$, and $b = g(y)$, $x^2 y^2 = 1_H$ and right
    cancellation give $x^2 y = y^{n-1}$ while $(xy) y^{n-1} = x y^n = x$, whence
    $\{1_H, xy\}\{1_H, y^{n-1}\} = \{1_H, y^{n-1}, xy, x\} = \{1_H, x\}\{1_H, xy\}$. Applying $f$
    and Proposition 4.3 ($g(y^{n-1}) = b^{n-1}$) yields
    $a \in \{1_K, g(xy)\}\{1_K, b^{n-1}\} = \{1_K, b^{n-1}, g(xy), g(xy) b^{n-1}\}$, and each of
    the four cases contradicts $x^2 \neq 1_H$, $y^2 \neq 1_H$, or $g(xy) \neq ab$. This direct
    proof is formalized as `Papers.arxiv_2601_19592.pullback_mul_of_isTorsionElem` in
    `Papers/arxiv_2601_19592/MainResult.lean`.

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2601_19592`.

| Paper Section | Compiled Source Items | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 1 (`01_intro.tex`) | Generalities (torsion elements, torsion monoids, element order) | `Papers/arxiv_2601_19592/Order.lean` | `IsTorsionElem`, `IsTorsionMonoid`, `groupOfIsTorsionMonoid`, `elemOrder`, `elemOrder_eq_orderOf_of_isRegular`, `pow_eq_pow_iff_modEq_of_isRegular`, `pow_eq_one_iff_dvd_of_isRegular` |
| Section 2 (`02_order.tex`) | Lemma 2.1, Lemma 2.2, Example 2.3, Lemma 2.4, Proposition 2.5 | `Papers/arxiv_2601_19592/PairPow.lean` | `elemOrder_eq_coe_iff_isLeast_pair_pow_eq`, `pair_pow_mul_pair_pow_eq`, `pair_pow_mul_pair_pow_ne`, `exists_noncancellative_pair_pow_mul_pair_pow_eq`, `pair_pow_mul_pair_mul_pair_pow_eq`, `exists_minimal_pow_eq_of_isRegular_isTorsionElem` |
| Section 3 (`03_pullback.tex`) | Lemma 3.1, Theorem 3.2, Corollary 3.3, Definition 3.4 | `Papers/arxiv_2601_19592/Pullback.lean` | `sdiff_pow_mul_eq_pow`, `card_solutions_mul_eq_pow_ge`, `reducedFin_sdiff_pow_mul_eq_pow`, `ncard_solutions_mul_eq_pow_ge`, `ncard_map_eq_two_of_ncard_eq_two`, `existsUnique_bijective_map_pair`, `pullback` |
| Section 4, Part 1 (`04_properties_of_pullback.tex`) | Proposition 4.1, Lemma 4.2, Proposition 4.3, Example 4.4 | `Papers/arxiv_2601_19592/PullbackPowers.lean` | `elemOrder_pullback`, `isTorsionElem_pullback_iff`, `isTorsionMonoid_iff_of_mulEquiv`, `exists_le_pullback_pow_eq`, `pullback_pow`, `exists_noncancellative_pullback_pow_ne` |
| Section 4, Part 2 (`04_properties_of_pullback.tex`) | Lemma 4.5 | `Papers/arxiv_2601_19592/TorsionMul.lean` | `pullback_mul_eq_or_sq_mul_sq_eq_one` |
| Sections 4–5 (`04_properties_of_pullback.tex`) | Lemma 4.6, Proposition 4.7, Theorem 5.1, Corollary 5.2 | `Papers/arxiv_2601_19592/MainResult.lean` | `pullback_mul_of_sq_eq_one`, `pullback_mul_of_isTorsionElem`, `isTorsionMonoid_and_pullback_mul_of_isTorsionMonoid`, `pullbackMulEquiv`, `nonempty_mulEquiv_of_reducedFinPowerMonoid_mulEquiv`, `reducedFinPowerMonoid_mulEquiv_iff_of_isMulTorsion`, `pullbackMulEquiv_refl_perm_fin_three`, `exists_torsion_sq_mul_sq_eq_one_not_torsion_mul` |
| Umbrella | Re-exports all sections | `Papers/arxiv_2601_19592.lean` | Re-exports `Order`, `PairPow`, `Pullback`, `PullbackPowers`, `TorsionMul`, and `MainResult` |

## Building

```bash
lake build
```
