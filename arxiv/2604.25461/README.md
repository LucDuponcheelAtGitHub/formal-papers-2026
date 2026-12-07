# Cyclotomic Numbers of Order $q - 1$ over $\mathbb{F}_{q^r}$ (`arXiv:2604.25461`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Hayaki Kudo and Yuto Nogata, *Cyclotomic Numbers of Order $q - 1$ over $\mathbb{F}_{q^r}$*,
`arXiv:2604.25461` (`main.tex`).

### 1. Strict negativity remark at $q = 3$ (`\label{rem:half-k-adjacency-criterion}`, `main.tex:851`)

- **Compiled statement**: Remark 4.5 (`\label{rem:half-k-adjacency-criterion}`, line 851) states
  that, when $r$ is even and $q \neq 2$, the equivalent adjacency-power lower-bound conditions in
  items (2) and (3) are automatically satisfied "since the right-hand sides in (2) and (3) are
  negative, while the left-hand sides are walk counts."
- **Note**: For odd $q$, the right-hand side of item (2) is
  \[
    \frac{-(q - 3) q^r + 2(q - 2)^r + q - 5}{2(q - 1)^2}.
  \]
  At $q = 3$, this expression evaluates identically to
  $\frac{0 \cdot 3^r + 2 \cdot 1^r + 3 - 5}{2 \cdot 2^2} = \frac{2 - 2}{8} = 0$ for every even
  $r \ge 2$, so it is **zero** rather than strictly negative.
- **Compiled counterexample & repair**:
  - `Papers.arxiv_2604_25461.rem_half_k_adjacency_rhs_eq_zero_of_card_three`
    (`Papers/arxiv_2604_25461/CayleyDigraph.lean`) proves that for every $r \in \mathbb{N}$ (in
    particular every even $r \ge 2$), the item-(2) right-hand side at $q = 3$ equals $0$.
  - `Papers.arxiv_2604_25461.rem_half_k_adjacency_rhs_odd_card_neg` proves strict negativity for
    all $q \ge 4$ and even $r$, and `rem_half_k_adjacency_rhs_odd_card_nonpos` proves nonpositivity
    for all $q \neq 2$ and even $r$. Since walk counts are nonnegative integers, the conclusion of
    Remark 4.5 — that $(a, b)_{q - 1} \le \lceil k / 2 \rceil$ follows automatically for all even
    $r$ and $q \neq 2$ — holds intact and is proved in
    `Papers.arxiv_2604_25461.cyclotomicNumber_le_ceil_half_of_even_finrank_of_card_ne_two`.

## Source & Attribution

- **Title**: *Cyclotomic Numbers of Order $q-1$ over $\mathbb{F}_{q^r}$*
- **Author(s)**: Hayaki Kudo, Yuto Nogata
- **Copyright**: Copyright © 2026 Hayaki Kudo, Yuto Nogata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25461 (`arXiv:2604.25461v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This folder formalizes Hayaki Kudo and Yuto Nogata's preprint *Cyclotomic Numbers of Order $q - 1$
over $\mathbb{F}_{q^r}$* (`arXiv:2604.25461`, `main.tex`) in Lean 4.
Every compiled definition, lemma, proposition, corollary, example, remark, and the three-part Main
Theorem (Theorem 1.4) is formalized unconditionally under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems
or conjectures.

Note: Section 1 also recalls a background theorem of Betsumiya–Hirasaka–Komatsu–Munemasa (Fact 1.3,
cited from *Linear Algebra Appl.* 438 (2013), Theorem 1.1(i)–(v)) for historical context only; it is
not used in the proof of any result in the paper and is not needed for Theorem 1.4. The matrix rank
identity cited on line 79 (BHKM Lemma 3.1, $(a, b)_e = k - \mathrm{rank}_{\mathbb{F}}(C^{(a, b)})$)
and all background facts from Section 2 (character orthogonality, Gauss–Jacobi factorization and
modulus, Davenport–Hasse Gauss-sum relation, Sylvester resultants and common roots, and
Artin–Schreier quadratic irreducibility in characteristic $2$) are proved in full under standard
Lean axioms.

See `## Formalization Notes` for a minor boundary note on strict negativity vs.
nonpositivity at $q = 3$ in Remark 4.5.

## Module Map

All declarations live inside `namespace Papers.arxiv_2604_25461` and are exported by
`Papers/arxiv_2604_25461.lean`:

| Module | Paper Section(s) | Key Results |
|:--- |:--- |:--- |
| `Defs.lean` | §1 (Defs 1.1–1.2, BHKM rank), §2 (`eq:ceil-half-k`, Lemmas 2.11–2.13), §3 (Rem 3.9) | `cyclotomicCoset`, `cyclotomicNumber`, `cyclotomicMatrix`, `cyclotomicNumber_eq_sub_rank`, `relNormIndex`, `normGen`, `ceil_half_relNormIndex_eq_ite`, `cyclotomicSubgroup_eq_ker_norm`, `mem_cyclotomicCoset_iff_norm_eq`, `cyclotomicNumber_of_card_eq_two`, `cyclotomicMatrix_of_card_eq_two` |
| `PolynomialPrelims.lean` | §2 (Sylvester/Res, Facts 2.8–2.9, Lemma 2.10), §5 (Lemma 5.5) | `blockSylvester`, `det_blockSylvester`, `resultant_ne_zero_iff_no_common_root`, `irreducible_X_sq_add_X_add_C_iff`, `minpoly_coeff_zero_eq_sign_mul_norm_gen`, `minpoly_eval_neg_one_eq_sign_mul_norm_gen_add_one`, `resultant_X_pow_three_sub_C_X_add_one_pow_three_sub_C` |
| `CharacterPrelims.lean` | §2 (Facts 2.1, 2.3; Lemmas 2.2, 2.4–2.7), §3 (Prop 3.1) | `canonicalAddChar`, `shiftedJacobiSum`, `mulCharFinset`, `sum_mulChar_eq_ite`, `sum_mulChar_eq_zero_of_ne_one`, `jacobiSum_eq_gaussSum_div`, `norm_gaussSum_eq_sqrt_card`, `gaussSum_normLift_canonicalAddChar`, `norm_shiftedJacobiSum_eq_sqrt_card`, `shiftedJacobiSum_normLift_of_ne_one_one`, `sum_weighted_shiftedJacobiSum_normLift`, `cyclotomicNumber_eq_character_sum` |
| `QuadraticExtension.lean` | §3.1 (Props 3.5–3.6, Cor 3.7) | `quadraticDiscriminant`, `cyclotomicNumber_of_finrank_two_of_odd_card`, `cyclotomicNumber_of_finrank_two_of_charTwo`, `cyclotomicNumber_mem_zero_one_two_of_finrank_two`, `cyclotomicNumber_lt_ceil_half_of_four_le_card_of_finrank_two` |
| `CharacterEstimates.lean` | §3 (Prop 3.2, Cors 3.3, 3.4, 3.8) | `mainTermA`, `mainTermB`, `mainTermC`, `mainTerm`, `errorTerm`, `cyclotomicNumber_eq_mainTerm_add_errorTerm`, `norm_errorTerm_le_rpow`, `cyclotomicNumber_of_card_eq_three`, `cyclotomicNumber_lt_ceil_half_of_four_le_card_of_three_le_finrank`, `cyclotomicNumber_half_k_dichotomy`, `cyclotomicNumber_le_ceil_half_iff` |
| `CayleyDigraph.lean` | §4 (Def 4.1, Lem 4.2, Prop 4.3, Exam 4.4, Rem 4.5) | `walkCount`, `cayleyStepSet`, `cayleyDigraph`, `cayleyAdjMatrix`, `walkCount_eq_indexed_adjMatrix_pow`, `cyclotomicNumber_eq_walkCount_formula`, `cyclotomicNumber_eq_adjMatrix_pow_formula`, `q5_cayleyAdjMatrixIndexed_eq_paperMatrix`, `q5_r6_cyclotomicNumber_zero_zero`, `q5_r6_cyclotomicNumber_zero_one`, `cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_odd_finrank`, `rem_half_k_adjacency_rhs_eq_zero_of_card_three` |
| `OddPrimeBounds.lean` | §5 (Props 5.1–5.3, Cor 5.4) | `baseLayer`, `irredLayer`, `monicLayer`, `cyclotomicNumber_eq_card_baseLayer_add_mul_irredLayer`, `card_baseLayer_of_ringChar_eq`, `card_baseLayer_le_of_ringChar_ne`, `card_monicLayer`, `card_irredLayer_le`, `cyclotomicNumber_le_of_odd_prime` |
| `CubicExtension.lean` | §5 (Lem 5.5, Props 5.6–5.7, Cor 5.8) | `resultant_cubic_normGen`, `negOneExp`, `card_baseLayer_three_eq`, `card_baseLayer_three_le_two`, `cubicParamDomain`, `cubicParamMap`, `card_irredLayer_three_eq_sub_card_image`, `two_le_card_irredLayer_three`, `card_irredLayer_three_le`, `cyclotomicNumber_bounds_of_finrank_three`, `cyclotomicNumber_six_le_and_le_two_mul_add_four_of_finrank_three` |
| `MainTheorem.lean` | §1 (Thm 1.4) | `main_theorem`, `main_theorem_part1`, `main_theorem_part2`, `main_theorem_part3` |

## Verification

Build and check axioms for the umbrella target:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2604_25461'
```
