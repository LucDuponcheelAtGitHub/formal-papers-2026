# On Regular Higher Power Rational Diophantine Triples (`arXiv:2604.17018v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alen Andrašek**, *"On Regular Higher Power Rational Diophantine Triples"*
(`arXiv:2604.17018v2`, `math.NT`, 2026), in namespace `Papers.arxiv_2604_17018` under standard
Lean axioms.

## Formalization Notes

**Paper:** Alen Andrašek, *"On Regular Higher Power Rational Diophantine Triples"*,
`arXiv:2604.17018v2` (<https://arxiv.org/abs/2604.17018>), source file
`On_Regular_Higher_Power_Rational_Diophantine_Triples_v2.tex`.

All main definitions, propositions, theorems, and parametric families in `arXiv:2604.17018v2` are
mathematically sound and verified under standard Lean axioms in `Papers.arxiv_2604_17018`. Below
we document five minor typographical discrepancies in intermediate displayed formulas, each
accompanied by a standard-Lean-axioms counterexample theorem on genuine mathematical objects and a
sharp repaired theorem.

---

### 1. Quadratic Exponent Typo $x^2 + 2r^2(r^2 - 1)$ vs. $x + 2r^2(r^2 - 1)$ (`On_Regular_Higher_Power_Rational_Diophantine_Triples_v2.tex:225`, `arXiv:2604.17018v2`)

- **Printed formula:** In the Section 2.2 derivation of the Weierstrass form $E_r$, substituting
  $y_0 = 2(r^4 - 1)r^2 v$ and $x_0 = 2r^2(r^4 - 1) u$ into
  $v^2 = (u(r^2 - 1) + 1)(u(r^2 + 1) + 1)(2r^2 u + 1)$ (line 221), line 225 prints
  $$y^2 = (x + 2r^2(r^2 + 1))(x^2 + 2r^2(r^2 - 1))(x + r^4 - 1).$$
- **Discrepancy:** Clearing denominators by multiplying line 221 by $4r^4(r^4 - 1)^2$ yields the
  linear middle factor $(x_0 + 2r^2(r^2 - 1))$ rather than the quadratic $(x_0^2 + 2r^2(r^2 - 1))$.
  Applying the subsequent translation $x_0 = x - 2r^4$ (line 227) to the corrected cubic
  $y_0^2 = (x_0 + 2r^2(r^2 + 1))(x_0 + 2r^2(r^2 - 1))(x_0 + r^4 - 1)$ produces
  $E_r : y^2 = (x + 2r^2)(x - 2r^2)(x - r^4 - 1)$ (Eq. (8), line 232) used
  throughout the rest of the paper.
- **Lean witness & repair:**
  - Counterexample at $(r, u, v) = (2, -1/5, 0)$ (giving $x_0 = -24, y_0 = 0$):
    `Papers.arxiv_2604_17018.erratum_line225_x_sq_typo`
  - Repaired pre-translation cubic & translation to `mainCurveOver r`:
    `Papers.arxiv_2604_17018.mainCurve_pretranslation_repaired`
  - Full downstream transformation specification:
    `Papers.arxiv_2604_17018.mainCurve_transformation_spec`

---

### 2. Sign Swap on Degenerate $r = \pm 1$ Images of $P$ and $P + (0, 0)$ (`On_Regular_Higher_Power_Rational_Diophantine_Triples_v2.tex:308–311`, `arXiv:2604.17018v2`)

- **Printed statement:** Under the Section 3 map $r = \frac{-y}{2x(u^2 + 1)}$ (`tex:278, 299`),
  lines 308–311 state that $P = (2(u^2+1)(u-1)^2, 4(u^2+1)^2(u-1)^2)$ maps to $r = 1$ (dropping
  the leading minus sign in $-y$ on line 308) while $P + (0, 0)$ maps to $r = -1$.
- **Discrepancy:** Substituting $P$ directly into $r = \frac{-y}{2x(u^2+1)}$ gives $r = -1$.
  Meanwhile, adding the $2$-torsion point $(0, 0)$ to $P$ on $y^2 = x^3 + 4(u^4 - 1)^2 x$ gives
  $P + (0, 0) = (2(u^2+1)(u+1)^2, -4(u^2+1)^2(u+1)^2)$, which maps under
  $r = \frac{-y}{2x(u^2+1)}$ to $r = +1$. Both degenerate values satisfy $r^4 = 1$ ($ab = 0$), and
  for $2P = (4u^2, -4u(u^4 + 1))$ (`tex:314`) the negative $y$-coordinate cancels the minus sign in
  $r = \frac{-y}{2x(u^2+1)}$ to yield $r = +\frac{u^4+1}{2u(u^2+1)}$ and
  $s = +\frac{u^4+1}{2u(u^2-1)}$ (`tex:318–319`) as printed.
- **Lean witness & repair:**
  - Pointwise curve membership, group addition $P + (0, 0)$, doubling $2P$, and coordinate
    evaluations for all $u \in \mathbb{Q} \setminus \{0, 1, -1\}$:
    `Papers.arxiv_2604_17018.erratum_lines308_311_r_sign_swap`
  - Generic addition $P + (0, 0)$ on `firstFamilyCurve` over $\mathbb{Q}(u)$:
    `Papers.arxiv_2604_17018.firstFamily_gen_add_zeroTwo`

---

### 3. Sign Typo in Pullback $x$-Coordinate of $2P$ (`On_Regular_Higher_Power_Rational_Diophantine_Triples_v2.tex:569`, `arXiv:2604.17018v2`)

- **Printed formula:** In Section 6.1 following Proposition 8, lines 569–570 display the pullback
  of $2P$ from $Y^2 - 9(z^3 + 1)Y = X^3 - 27(z^3 + 1)^2$ to $x^3 + y^3 = z^3 + 1$ as
  $$x = -\frac{2z^3 - 1}{z^3 - 1}, \qquad y = \frac{z(z^3 + 2)}{z^3 - 1}.$$
- **Discrepancy:** The numerator of $x$ is $2z^3 + 1$ rather than $2z^3 - 1$, i.e.
  $x = -\frac{2z^3 + 1}{z^3 - 1}$; note that line 574 immediately below already uses the repaired
  factor $2z^3 + 1$ in $xyz = -\frac{z^2(2z^3 + 1)(z^3 + 2)}{(z^3 - 1)^2}$.
- **Lean witness & repair:**
  - Counterexample at $z = 2$: `Papers.arxiv_2604_17018.erratum_line569_twoP_x_sign`
  - Repaired $2P$ pullback and $xyz$ product identity for all $z \neq 1$:
    `Papers.arxiv_2604_17018.prop8_twoP_pullback`

---

### 4. Inverted Fraction in $x = \chi^2, z = k^2 y$ Sextic Reduction (`On_Regular_Higher_Power_Rational_Diophantine_Triples_v2.tex:623`, `arXiv:2604.17018v2`)

- **Printed formula:** In Section 6.1, substituting $x = \chi^2$ and $z = k^2 y$ into
  $x^3 + y^3 = z^3 + 1$ is written on line 623 as $y^3 = \frac{k^6 - 1}{\chi^6 - 1}$.
- **Discrepancy:** From $\chi^6 + y^3 = k^6 y^3 + 1$ one obtains $(k^6 - 1) y^3 = \chi^6 - 1$, i.e.
  $y^3 = \frac{\chi^6 - 1}{k^6 - 1}$ (reciprocal of the printed fraction).
- **Lean witness & repair:**
  - Counterexample at $(\chi, k) = (2, 3)$:
    `Papers.arxiv_2604_17018.errata_sextic_and_octic_typos` (first conjunct)
  - Repaired identity and two-way $A^6 + h^3 B^6$ consequence:
    `Papers.arxiv_2604_17018.sextic_square_x_reduction`

---

### 5. Reciprocal Scaling Factor $a^{14}$ and Substitution $t = u^2$ in Section 6.2 (`On_Regular_Higher_Power_Rational_Diophantine_Triples_v2.tex:648–652`, `arXiv:2604.17018v2`)

- **Printed formulas:** Setting $f(a) = YW|_{b=1}$ (degree $12$), line 648 writes
  $XZ = a^2 f(1/a)$, line 650 writes $XYZW = v^2 = u^{12} - 23u^{10} + 141u^8 - 266u^6 - 80u^4 + 351u^2 + 324$
  for $u = a + 1/a$, and line 652 writes "We may further set $u = t^2$" to obtain
  $v^2 = t^6 - 23t^5 + 141t^4 - 266t^3 - 80t^2 + 351t + 324$.
- **Discrepancy:** Since $\deg f = 12$ and $XZ = a^2(a^{12} + 2a^{10} - \dots + 1)$ has degree $14$,
  the exact reciprocal identity is $XZ = a^{14} f(1/a)$, so the degree-$12$ polynomial in
  $u = a + 1/a$ equals $XYZW / a^{14}$ (differing from $XYZW$ by the rational square $(a^7)^2$,
  which preserves the square condition $XYZW = \square$ for $a \neq 0$). In addition, halving the
  degree from $12$ to $6$ substitutes $t = u^2$ rather than $u = t^2$.
- **Lean witness & repair:**
  - Counterexamples on concrete rational inputs:
    `Papers.arxiv_2604_17018.errata_sextic_and_octic_typos` (second and third conjuncts)
  - Repaired identities: `Papers.arxiv_2604_17018.euler_octic_family_identities`

## Source & Attribution

- **Title:** *On Regular Higher Power Rational Diophantine Triples*
- **Author / Creator:** Alen Andrašek (University of Zagreb, Faculty of Civil Engineering)
- **Copyright:** Copyright © 2026 Alen Andrašek
- **Source Preprint:** `arXiv:2604.17018v2` (<https://arxiv.org/abs/2604.17018>)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties:** Provided without warranties of any kind as described in Section 5
  of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice:** Adapted (AI-generated Lean 4 formalization and
  accompanying Markdown documentation) from the `arXiv:2604.17018v2` LaTeX source; mathematical
  definitions, propositions, theorems, remarks, and explicit witnesses have been translated and
  mechanically verified in Lean 4, with minor typographical discrepancies in intermediate formulas
  repaired and documented in `README.md` (`## Formalization Notes`). No endorsement by the original
  author or licensor is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2604_17018.Defs` | Definitions 1–3, Remark 6 (`regularityPoly = 4` equivalence), Fermat's $x^4 - y^4 = z^2$ descent (`r^4 - 1 = \square \iff r = \pm 1`), Proposition 1 (`prop_abc_definition`), Section 1–2.1 witnesses (`{2, 171, 25326}`, `{1352, 9539880, 9768370}`, `(507, 1242)`, Batta–Szikszai–Tengely family, $\alpha = 2$ curve $y^2 = x^3 - 2x$ with $P = (1, 1)$ of infinite order, $T = (-1, 0)$ of order $2$, and $3P = (337, 3107)$), and Remark 1 Gaussian integer quartic triples |
| `Papers.arxiv_2604_17018.MainCurve` | Section 2.2 curve $E_r$ (Eq. (8)), discriminant, Eqs. (5), (7) & Footnote 2 (`mainCurve_step_back_to_quartic`, `mainCurve_footnote2_form`), pre-translation cubic repair (`mainCurve_pretranslation_repaired`, `erratum_line225_x_sq_typo`), birational $(r, s, t) \leftrightarrow (x, y)$ correspondence (`mainCurve_transformation_spec`, `mainCurve_r337_witness`), $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ torsion action (`mainCurve_torsion_action_on_s_and_t`, `mainTorsionHom`), Footnote 3 & Remark 2 (`mainCurve_footnote3_and_remark2`), and reduced denominator structure over $\mathbb{Q}(r)$ (`ratFunc_point_denom_structure`) |
| `Papers.arxiv_2604_17018.MainCurveClasses` | Exhaustive $16$-case $2$-descent square-class classification over $\mathbb{Q}[r]$ and $\mathbb{Q}(i)$ for $E_r(\mathbb{Q}(r))$ (`mainCurve_poly_four_classes`) |
| `Papers.arxiv_2604_17018.MainCurveRank` | Proof of **Proposition 2**: coset halving (`mainCurve_exists_coset_two_nsmul`), Fermat infinite descent (`mainCurve_four_nsmul_eq_zero`), $E_r(\mathbb{Q}(r)) \simeq^+ \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ (`mainCurvePointsEquiv`, `mainCurveTorsionEquiv`), and $\mathrm{rank}_{\mathbb{Z}} E_r(\mathbb{Q}(r)) = 0$ (`mainCurve_rank_eq_zero`, `mainCurve_finrank_eq_zero`, `mainCurve_freeRank_eq_zero`) |
| `Papers.arxiv_2604_17018.FirstFamilyCurve` | Polynomial Nagell–Lutz integrality over $\mathbb{Q}(X)$ (`poly_ratFunc_coords_of_torsion`), Section 3 curve $y^2 = x^3 + 4(u^4-1)^2 x$, **Proposition 3** (`prop3_weierstrass_derivation`, `prop3_point_gives_regular_triple`, `firstFamilyGen_infinite_order`, `firstFamily_torsion_eq`, `firstFamilyTorsionEquiv`), and sign-swap verification (`firstFamily_gen_add_zeroTwo`, `erratum_lines308_311_r_sign_swap`) |
| `Papers.arxiv_2604_17018.FirstSecondFamilies` | Eq. (12) parametric family, octic-to-quartic factorizations, **Theorem 1** (`thm_infinitely_many_positive`), $u = 3$ witness, **Remark 3** (negation symmetry, infinitely many negative triples, infinitely many mixed-sign triples), Section 4 curve $y^2 = x^3 + 4\alpha^2(\alpha^2-1)^2 x$, and **Proposition 4** (`prop_second_family`) |
| `Papers.arxiv_2604_17018.ThirdFamily` | Change-of-variables torsion helpers, **Proposition 5** (`prop_pell_infinite_order`), Section 5 / **Remark 4** Pell witnesses ($r = 2911, 10864, 40545$), **Propositions 6 & 7** (`prop_third_family_one`, `prop_third_family_two`), sign distinction, and **Remark 5** (`y^2 = x^3 - 12x`, infinite order of $P = (-2, 4)$, and the $u = -2$ triple `(240/49, 833/16, 69745/784)`) |
| `Papers.arxiv_2604_17018.HigherPowers` | Section 6 general $2k$-th power $r, s, t \leftrightarrow x, y, z$ correspondence (Eq. (19)), **Remark 7** projective homogenization, Mordell-over-$\mathbb{Q}[X]$ torsion & mod-$p$ $2$-descent lemmas, Section 6.1 **Proposition 8** (`prop8Curve_torsion_subsingleton`, `prop8Gen_infinite_order`, `prop8_twoP_pullback`, `erratum_line569_twoP_x_sign`), and **Proposition 9** (`prop9Curve_torsion_subsingleton`, `prop9_points_linearIndependent_and_rank_ge_two`) |
| `Papers.arxiv_2604_17018.FurtherRemarks` | Section 6.1 concrete positive sextic regular Diophantine triples (`sextic_positive_regular_triples`), taxicab & $x^6 + h^3 y^6$ identities, `sextic_square_x_reduction`, Section 6.2 Euler octic family (`euler_octic_family_identities`, `errata_sextic_and_octic_typos`), and Section 7 "GH from MO" family (`ghFamily_isRegularQuarticTriple`) & $2$-isogeny (`ghCurve_two_isogeny_to_secondFamily`) |

## Paper-to-Lean Result Map

- **Definitions 1–3 & Remark 6** (`On_Regular_Higher_Power_Rational_Diophantine_Triples_v2.tex:104–128, 487–503`):
  `IsQuarticDiophantineTriple`, `IsQuarticDiophantineFinset`, `IsEvenPowerDiophantineTriple`,
  `IsRegularEvenPowerTripleOrdered`, `IsRegularQuarticTripleOrdered`, `IsRegularQuarticFinset`,
  `regularityPoly`, `isRegularEvenPowerFinset_tfae` (where `IsRegularEvenPowerTripleOrdered k`
  models $2k$-th power regularity and is instantiated only at $k \ge 1$, namely $k = 2, 3$ and
  `hm : 1 ≤ m`).
- **Introductory Examples, BST Family & Section 2.1 Special Case** (`tex:70–82, 168–193`):
  `bugeaud_dujella_cubic_triple`, `bugeaud_dujella_quartic_regular_triple`,
  `pair_507_1242_rational_nonintegral`, `bst_even_power_family_regular_and_has_neg`,
  `section2_1_special_case_identities`, `alphaTwo_P_infinite_order_and_three_nsmul` (verifying
  infinite order of $P = (1, 1)$, order $2$ of $T = (-1, 0)$, and $3P = (337, 3107)$ on
  $y^2 = x^3 - 2x$, without asserting full Mordell–Weil generation).
- **Proposition 1** (`tex:145–166`): `prop_abc_definition` (backed by Fermat's right-triangle
  descent `int_pow_four_sub_pow_four_ne_sq` and `rat_isSquare_pow_four_sub_one_iff`).
- **Remark 1** (`tex:194–200`): `remark_gaussian_quartic_triples` (over Mathlib's `GaussianInt`).
- **Section 2.2 Derivation, Remark 2 & Footnotes 2–3** (`tex:209–245, 260–262`):
  `mainCurve_step_back_to_quartic`, `mainCurve_footnote2_form`, `mainCurve_pretranslation_repaired`,
  `erratum_line225_x_sq_typo`, `mainCurve_transformation_spec`, `mainCurve_r337_witness`,
  `mainCurve_torsion_action_on_s_and_t`, `mainCurve_footnote3_and_remark2`.
- **Proposition 2** (`tex:248–258`): `mainCurvePointsEquiv`, `mainCurveTorsionEquiv`,
  `mainCurve_torsion_eq_top`, `mainCurve_rank_eq_zero`, `mainCurve_finrank_eq_zero`,
  `mainCurve_freeRank_eq_zero`.
- **Proposition 3** (`tex:273–319`): `prop3_weierstrass_derivation`,
  `prop3_point_gives_regular_triple`, `firstFamilyGen_infinite_order`, `firstFamily_torsion_eq`,
  `firstFamilyTorsionEquiv`, `firstFamily_two_nsmul_gen`, `firstFamily_gen_add_zeroTwo`,
  `erratum_lines308_311_r_sign_swap`.
- **Theorem 1** (`tex:321–349`): `firstFamily_isRegularQuarticTriple`,
  `firstFamily_pos_of_three_le`, `thm_infinitely_many_positive`, `firstFamily_u3_witness`.
- **Remark 3** (`tex:350–352`): `neg_isRegularQuarticFinset`, `remark3_infinitely_many_negative`,
  `remark3_infinitely_many_mixed_sign`.
- **Proposition 4** (`tex:357–397`): `secondFamily_k_quartic_reduction`,
  `secondFamilyGen_infinite_order`, `secondFamily_birational_quartic`,
  `secondFamily_2P_maps_to_r`, `prop_second_family`.
- **Proposition 5 & Remark 4** (`tex:404–432`): `prop_pell_infinite_order`,
  `pell_convergent_witnesses`.
- **Propositions 6 & 7 and Remark 5** (`tex:434–483`): `pell_rational_parametrization_and_eight_s`,
  `prop_third_family_one`, `prop_third_family_two`, `thirdFamily_quartic_factorizations`,
  `thirdFamily_sign_distinction`, `remark5_curve_transformation`,
  `remark5_gen_infinite_order_and_witness` (verifying infinite order of $P = (-2, 4)$ on
  $y^2 = x^3 - 12x$ via $2P = (4, -4)$ and $4P = (49/4, 329/8)$ together with the $u = -2$ triple
  $(240/49, 833/16, 69745/784)$, without asserting exact rank $= 1$ for $y^2 = x^3 - 12x$).
- **Section 6, Remark 7 & General $2k$-th Power System** (`tex:504–555`):
  `evenPower_rst_algebraic`, `evenPower_xyz_from_rst`, `evenPower_rst_from_xyz`,
  `evenPower_regular_triple_of_rst`, `remark7_homogenization_and_sextic_curve`.
- **Proposition 8** (`tex:560–575`): `prop8_birational`, `prop8Curve_torsion_subsingleton`,
  `prop8Gen_infinite_order`, `prop8_twoP_pullback`, `erratum_line569_twoP_x_sign`.
- **Proposition 9** (`tex:579–589`): `prop9_birational`, `prop9Curve_torsion_subsingleton`,
  `prop9_points_linearIndependent_and_rank_ge_two`.
- **Section 6.1 Witnesses, Section 6.2 Octic Analysis & Section 7** (`tex:593–673`):
  `sextic_taxicab_and_sectic_form_identities`, `sextic_positive_regular_triples`,
  `sextic_square_x_reduction`, `euler_octic_family_identities`, `errata_sextic_and_octic_typos`,
  `ghFamily_isRegularQuarticTriple`, `ghCurve_two_isogeny_to_secondFamily` (noting that the
  background remark on `tex:672` concerning the fibration $u = \frac{3v^2 + v}{v - 1}$ is
  explanatory commentary; `ghFamily_isRegularQuarticTriple` directly verifies the "GH from MO"
  family for all $u \in \mathbb{Q} \setminus \{0, 1, -1/3\}$).

Section 8 (`Conclusion`, `tex:674–680`) summarizes the preceding results and poses open research
questions on higher-power Diophantine tuples without additional theorem statements. Minor
typographical discrepancies in intermediate displayed formulas (`tex:225`, `tex:308–311`,
`tex:569`, `tex:623`, and `tex:648–652`) are documented with both counterexample witnesses and
repaired theorems in `## Formalization Notes` above.
