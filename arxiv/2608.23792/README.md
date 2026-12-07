# Formalization of *Collapsing Fifty Dilogarithm Arguments to Five Terms over $\mathbb{Q}\bigl(u,\sqrt{4-3u^{2}}\bigr)$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Collapsing Fifty Dilogarithm Arguments to Five Terms over $\mathbb{Q}\bigl(u,\sqrt{4-3u^{2}}\bigr)$*
- **Author(s)**: Cetin Hakimoglu-Brown
- **Copyright**: Copyright © 2026 Cetin Hakimoglu-Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.23792 (`arXiv:2608.23792v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All proved theorems, propositions, lemmas, corollaries, and definitions of `main.tex` (`arXiv:2608.23792v1`) are formalized in [`Papers.arxiv_2608_23792`](Papers/arxiv_2608_23792/) with zero `sorry` placeholders on canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`Real.rogersDilog`, `TauCeti.Polylog.polylog 2`, `MultipleZeta.polylog 2`, `Real.multipleClausen [2]`, `DirichletBeta.catalanConstant`, and `TauCeti` quartic Galois theory). Seven minor statement clarifications against `arXiv:2608.23792v1` are documented with compiling counterexamples and proved sharp statements under `## Formalization Notes` below.

## Open Conjecture & Scope Notes

- **Conjecture  (Subsection 8.4, `\eqref{eq:p1}`–`\eqref{eq:p2}`)**: The four PSLQ dilogarithm ladder relations for the $V_4$ palindromic quartic $x^4 + 2x^3 - 7x^2 + 2x + 1$ ($c = 17, -31$) and the $C_4$ palindromic quartic $x^4 + 4x^3 - 14x^2 + 4x + 1$ ($c = 4, -8$) are open conjectures supported numerically in the paper without an analytic derivation. They are formalized via the parameterized predicates `IsQuarticV4PalindromicLadder` and `IsQuarticC4PalindromicLadder` (never assumed as axioms), accompanied by unconditional proofs of the irreducibility, total reality, Galois groups ($V_4$ and $C_4$), and quadratic subfields (`QuarticBases.lean`), together with unconditional proofs of exact Bloch-wedge multiplicative cancellation reducing all four conjectural identities to pure real `Real.rogersDilog` ladders (`quarticV4Roots_wedge_and_rogersDilog`, `quarticC4Roots_wedge_and_rogersDilog`, `palindromic_quartic_conjecture_rogersDilog` in `AlgebraicLadders.lean`).
- **Search remarks (, Subsection 8.4 PSLQ bounds, and numerical digit checks)**: The paper's computer-search summaries over quadratic parameters $t$ (`Remark `), the bounded PSLQ scan over palindromic units ($|a| \le 40$, $|b| \le 70$, $N \le 40$), and multi-digit numerical verification remarks are recorded as exploratory context rather than mathematical theorems; the underlying algebraic factorizations, Galois structures, and analytical reductions are formalized unconditionally.

## Module Structure

| Module | Paper Section(s) | Key Formalized Contents |
| :--- | :--- | :--- |
| [`Papers.arxiv_2608_23792`](Papers/arxiv_2608_23792/) | All | Root re-export of all 14 modules |
| [`RogersDilogarithm`](Papers/arxiv_2608_23792/RogersDilogarithm.lean) | Sec. 1, Sec. 2 | Global properties of `Real.rogersDilog`, `rogersL`, branch-cut $\mathrm{Re}\,\mathrm{Li}_2$, `rogersFiveTerm_eq` (Lichtenbaum sign), `ModPiSqRat`, `lima_identity`, `kirillov_lewin_identity` |
| [`MainIdentity`](Papers/arxiv_2608_23792/MainIdentity.lean) | Sec. 1, Sec. 3, Sec. 4, App. A | Conic parametrization, 50-argument/10-instance array (`rogersArraySum`), `main_identity` ($5\pi^2/12$), `im_mainComplexLHS_not_const`, `rank_blochWedgeMatrix` ($= 4$), `six_term_identity` |
| [`SexticIntegrals`](Papers/arxiv_2608_23792/SexticIntegrals.lean) | Sec. 5.1, Sec. 5.2 | Sextic integral equality `sexticIntegralW1_eq_sexticIntegralW2`, `nonsingularDomainOmega`, `sextic_diff_factorization`, `polylog_two_four_term` |
| [`DilogarithmBlocks`](Papers/arxiv_2608_23792/DilogarithmBlocks.lean) | Sec. 5.3 (`\eqref{eq:blocks}`, `\eqref{eq:antider}`) | Principal radicals `radR`/`radIR`, blocks `blockA`–`blockK`/`blockM`, `neg_sexticIntegralW1_div_eq_blockK` |
| [`BlockRecombination`](Papers/arxiv_2608_23792/BlockRecombination.lean) | Sec. 5.3 | `blockA_add_blockB_eq_blockM`, smooth recombination `blockM_add_recombLogJC_add_recombLogHD_eq_blockK`, `block_identity`, `neg_sexticIntegralW2_div_eq_blocks` |
| [`BlockCutResidual`](Papers/arxiv_2608_23792/BlockCutResidual.lean) | Sec. 5.3 | Exact residual `block_identity_residual_on_cut`, counterexample `block_identity_counterexample_on_cut` ($1 + i\sqrt{2}$), `exists_lower_half_plane_block_identity_ne` |
| [`ExponentClassification`](Papers/arxiv_2608_23792/ExponentClassification.lean) | Sec. 5.4 | Classification of all $101$ triples ($0 \le a,b,c \le 4$, $2 \le a+b+c \le 8$): $24$ literal degree $\le 2$ splits, $18$ quadratic-field triples, uniqueness of $(2,2,2)$ in degree $6$ |
| [`CubicDiscriminants`](Papers/arxiv_2608_23792/CubicDiscriminants.lean) | Sec. 5.4 ($\deg P = 3$ bullet) | Non-linearity disproof for all $10$ cubic discriminants, modulo-squares pairwise separation, exact $(3, 6, 1)$ class counts |
| [`Specializations`](Papers/arxiv_2608_23792/Specializations.lean) | Sec. 6 | Clean rational-$u$ criterion (`u = 1/3`), `qSqrt33_four_term_identity`, `vanishing_numerator_conjugate_pair`, `seven_term_identity`, `qSqrt17_identity_a`/`b`, mod-$3$ unreachability of $\mathbb{Q}(\sqrt{17})$ |
| [`ClausenRelations`](Papers/arxiv_2608_23792/ClausenRelations.lean) | Sec. 7 (, Table 1) | `clausenImageA1_mul_clausenImageA2`, Niven classification `clausen_rational_sq_iff`, `clausen_master_identity`, `clausen_relation_sqrt13`, `clausen_relation_sqrt7_catalan`, `clausen_relation_sqrt5` |
| [`QuarticBases`](Papers/arxiv_2608_23792/QuarticBases.lean) | Sec. 8.1, Sec. 8.3, Sec. 8.4 | Irreducibility, total reality, discriminants, and $D_4/V_4/C_4$ Galois groups; Gordon–McIntosh $\delta$ (`discr = -275`), Campbell trinomials, $\mathbb{Q}(\sqrt{33})$ parameters |
| [`CubeRootCollapse`](Papers/arxiv_2608_23792/CubeRootCollapse.lean) | Sec. 8.2, Sec. 8.3 | Closed-disk $n=3$ distribution `polylog_two_cube_root_distribution`, `conjugate_pair_eq_cube_roots_iff`, `cube_radius_sign_counterexample`, upper-half-plane limits at $u_1, u_2$ |
| [`QuarticLadders`](Papers/arxiv_2608_23792/QuarticLadders.lean) | Sec. 8.3 (`\eqref{eq:ladder1}`, `\eqref{eq:ladder2}`) | Supercritical boundary limit `supercritical_block_limit`, both $\mathbb{Q}(\sqrt{33})$ quartic ladders in complex/real $\mathrm{Li}_2$ and `Real.rogersDilog` forms |
| [`AlgebraicLadders`](Papers/arxiv_2608_23792/AlgebraicLadders.lean) | Sec. 8 intro, Sec. 8.4 | Classical ladders (`browkin_ladder_identity`, `watson_ladder_identity`, `loxton_ladder_identity`, `gordonMcIntosh_pi18_ladder_identity`) and Bloch-wedge reductions (`palindromic_quartic_conjecture_rogersDilog`) |

## Formalization Notes

Each item below records a minor discrepancy in `main.tex` (`arXiv:2608.23792v1`) under all standing assumptions, together with a compiling Lean 4 counterexample under standard Lean axioms and the corresponding sharp formalized statement. All downstream results in the paper remain unaffected.

1. **Branch-cut hyperbola residual in Proposition  (`main.tex:535-538`, `arXiv:2608.23792v1`)**:
   The proposition states $A(u) + B(u) + J(u) + C(u) + H(u) + D(u) = K(u)$ for every $u \in \{z \in \mathbb{C} : \mathrm{Im}\,z > 0,\ \mathrm{Re}\,z \ge 0\}$ under the principal branches $\arg \in (-\pi, \pi]$ and $\sqrt{z} = \exp(\tfrac{1}{2}\log z)$. Along the one-dimensional branch-cut hyperbola $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$ inside that half-quadrant, $\mathrm{Im}(r(u) + u) = 0$ and $\mathrm{Re}(r(u) + u) = 4\,\mathrm{Re}\,u > 2$, so the arguments $-4 / (-i\sqrt{3u^2 - 4} + u + 2)$ in $J(u)$ and $(i\sqrt{3u^2 - 4} - u + 2)/4$ in $C(u)$ both lie on $(-\infty, 0)$, where the half-open principal branch assigns $\arg = +\pi$ to both rather than opposite boundary signs $\pm\pi$ and leaves an exact residual of $-i\pi\log\bigl(\mathrm{Re}\,u + \tfrac{1}{2}\bigr) \ne 0$.
   - *Counterexample*: `Papers.arxiv_2608_23792.block_identity_counterexample_on_cut` (`BlockCutResidual.lean`) at $u = 1 + i\sqrt{2}$ (residual $-i\pi\log(3/2) \ne 0$), with general cut formula `block_identity_residual_on_cut` (and `exists_lower_half_plane_block_identity_ne` at $u = 2 - i$ confirming Remark ).
   - *Sharp repair*: `Papers.arxiv_2608_23792.blockM_add_recombLogJC_add_recombLogHD_eq_blockK` holds unconditionally on the entire half-quadrant `blockDomain` when $J + C$ is written via `recombLogJC`, and `Papers.arxiv_2608_23792.block_identity` proves $A + B + J + C + H + D = K$ on `blockDomain` away from $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$ (covering all imaginary-axis and supercritical ladder parameters).

2. **Degree-two triples in Proposition  (`main.tex:672-679`, `arXiv:2608.23792v1`)**:
   Lines 669–670 explain that generating a quadratic extension over $\mathbb{Q}(u)$ requires every irreducible factor of $P(u) - P(x)$ to have degree at most $2$ *with at least one irreducible factor of degree $2$*, whereas line 674 summarizes the condition as *"splits into factors of degree at most two over $\mathbb{Q}(u)$"* while stating the count $18$ ($10$ of degree $3$, $7$ of degree $4$, $1$ of degree $6$). All $6$ degree-$2$ triples ($a + b + c = 2$) satisfy the literal degree-$\le 2$ condition by splitting into linear factors, yielding $24$ triples literally and $18$ quadratic-field triples.
   - *Counterexample*: `Papers.arxiv_2608_23792.splitsIntoAtMostQuadratics_two_zero_zero` and `splitsIntoAtMostQuadratics_of_deg_two` (`ExponentClassification.lean`), with `card_filter_splitsIntoAtMostQuadratics` ($= 24$).
   - *Sharp repair*: `Papers.arxiv_2608_23792.card_filter_generatesQuadraticField` ($= 18$), `generatesQuadraticField_degree_counts`, and `generatesQuadraticField_deg_six_iff` formalize the intended predicate `GeneratesQuadraticField`.

3. **Degree-three discriminant classes in Section 5.4 (`main.tex:689-693`, `arXiv:2608.23792v1`)**:
   The second bullet of Section 5.4 states that among the $10$ surviving degree-$3$ triples, *"six have discriminant linear in $u$"* and the remaining discriminants form two affine-mod-squares classes ($4u - 3u^2$ and $4 - 3u^2$). In fact, all $10$ irreducible quadratic factors have discriminant of degree $2$ in $u$ with leading term $-3u^2$ ($0$ linear cases), and under affine substitution $u \mapsto \alpha u + \beta$ ($\alpha \ne 0$) modulo nonzero squares in $\mathbb{Q}(u)$ they partition into **three** pairwise distinct classes with counts `(3, 6, 1)`: three pure-cube triples (`-3u^2`, `-3(u-1)^2`, `-3(u+1)^2`), six mixed two-factor triples (class of `4u - 3u^2`), and `(1, 1, 1)` (`4 - 3u^2`).
   - *Counterexample*: `Papers.arxiv_2608_23792.deg_three_quadDiscriminant_not_linear`, `card_deg_three_linear_discriminant_eq_zero`, and `cubic_pure_power_not_two_classes` (`CubicDiscriminants.lean`), with pairwise mod-squares separation theorems `not_sameModSq_*`.
   - *Sharp repair*: `Papers.arxiv_2608_23792.deg_three_monic_quad_discriminant_class`, `cubic_unique_quad_discriminant_cases`, and `cubic_discriminant_class_counts`.

4. **Four-term image formula in `\eqref{eq:clkey}` (`main.tex:832-836`, `arXiv:2608.23792v1`)**:
   For $X_1 = 2/(u - r)$ and $X_2 = -2/(u + r)$ at $u = ik$ ($k > 0$), the prose writes $A_j = (X_j - 2)/(X_j + 2)$ before stating $A_1 A_2 = (k + i)/(k - i) = e^{2i\arctan(1/k)}$. Since $X_1 = \overline{X_2}$, the map $(X - 2)/(X + 2)$ sends $X_1, X_2$ to complex conjugates whose product is positive real, whereas the complex four-term relation `\eqref{eq:fourterm}` maps $X \mapsto (1 - X)/(1 + X)$ ($A_1 = (1 - X_1)/(1 + X_1)$ and $A_2 = (1 + X_2)/(1 - X_2)$).
   - *Counterexample*: `Papers.arxiv_2608_23792.clausen_printed_image_counterexample` (`ClausenRelations.lean`) at $k = 1$.
   - *Sharp repair*: `Papers.arxiv_2608_23792.clausenImageA1_mul_clausenImageA2`, `clausenImageA2_polar`, `clausen_master_identity`, and the Table 1 / `\eqref{eq:cl13}` / `\eqref{eq:cl7}` evaluations (`clausen_relation_sqrt13`, `clausen_relation_sqrt7_catalan`, `clausen_relation_sqrt5`).

5. **Coefficient in Browkin's quadratic ladder `\eqref{eq:browkin}` (`main.tex:876`, `arXiv:2608.23792v1`)**:
   In Display `\eqref{eq:browkin}` at $x = (\sqrt{13} - 1)/6$, the coefficient $3$ in front of $L_{\mathbb{R}}(x^2)$ was omitted in print; since $x^2 \in (0, 1)$, $L_{\mathbb{R}}(x^2) > 0$ so the printed relation with $+L_{\mathbb{R}}(x^2)$ does not hold.
   - *Counterexample*: `Papers.arxiv_2608_23792.browkin_printed_ladder_ne` (`AlgebraicLadders.lean`).
   - *Sharp repair*: `Papers.arxiv_2608_23792.browkin_ladder_identity` proves $L_{\mathbb{R}}(x^6) - 6L_{\mathbb{R}}(x^3) + 3L_{\mathbb{R}}(x^2) + 18L_{\mathbb{R}}(x) = 4\pi^2/3$.

6. **Discriminant of the Gordon–McIntosh quartic in Section 8.1 (`main.tex:912`, `arXiv:2608.23792v1`)**:
   The prose gives the discriminant of $x^4 + 2x^3 - x - 1$ as $-1728$; its discriminant over $\mathbb{Q}$ is $-275 = -5^2 \cdot 11$ (still negative with two real roots).
   - *Counterexample*: `Papers.arxiv_2608_23792.discr_gordonMcIntoshBase_ne_neg_1728` (`QuarticBases.lean`).
   - *Sharp repair*: `Papers.arxiv_2608_23792.discr_gordonMcIntoshBase` ($= -275$) and `natCard_rootSet_real_gordonMcIntoshBase` ($= 2$).

7. **Radius sign in Lemma  (`main.tex:1004-1010`, `\eqref{eq:cubecond}`, `arXiv:2608.23792v1`)**:
   Since $e^{2\pi i/3} + e^{-2\pi i/3} = -1$ and $f_+ + f_- = 2a(u)/h(u)$, matching $\{f_+, f_-\} = \{\rho e^{2\pi i/3}, \rho e^{-2\pi i/3}\}$ requires $\rho = -2a(u)/h(u)$ rather than the printed $\rho = 2a(u)/h(u)$.
   - *Counterexample*: `Papers.arxiv_2608_23792.cube_radius_sign_counterexample` (`CubeRootCollapse.lean`) at $a = 1, w = i\sqrt{3}, h = 4$.
   - *Sharp repair*: `Papers.arxiv_2608_23792.conjugate_pair_eq_cube_roots_iff` (`CubeRootCollapse.lean`); Subsection 8.3 uses the positive sign $\rho_1 = -2(u_1^2 - 2)/(-(u_1 + 1)u_1) > 0$, so `ladder_identity_rho1` and `ladder_identity_rho2` hold verbatim.
