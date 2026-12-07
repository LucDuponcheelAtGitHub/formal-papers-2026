# Explicitly Combing Hedgehogs over Fields of Stufe 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Müller, *"Explicitly combing hedgehogs over fields of Stufe 4"*
(`arXiv:2605.15452`).

## Formalization Notes

Statement discrepancies and typographic notes observed while formalizing the compiled LaTeX source
`combing.tex` of Peter Müller, *"Explicitly combing hedgehogs over
fields of Stufe 4"* (`arXiv:2605.15452`, 2026-05-14).

---

### 1. Sign in the Determinant Formula of Theorem 1.2 (`combing.tex`, line 153 vs. line 268)

- **Source location**: Section 1.1, Theorem 1.2 (`\label{theo}`, `combing.tex`, lines 136–155,
  displayed equation on line 153), compared with Section 2 (`\label{proof}`, `combing.tex`, line
  268).
- **Note**: Theorem 1.2 (line 153) displays the determinant of $M$ in
  $K[x, y, z] = K[X, Y, Z] / (X^2 + Y^2 + Z^2 - 1)$ as
  $$\det(M) = 2 a^2 (a^2 + d^2) (2 a b c - a^2 + b^2),$$
  whereas the paper's `SageMath` verification script in Section 2 (line 268) defines the opposite
  sign
  $$\mathrm{detM} = 2 a^2 (a^2 + d^2) (a^2 - b^2 - 2 a b c).$$
  Expanding $\det(M)$ modulo $X^2 + Y^2 + Z^2 - 1$ and $a^2 + b^2 + c^2 + d^2 + 1$ confirms the
  Section 2 sign $\det(M) = 2 a^2 (a^2 + d^2) (a^2 - b^2 - 2 a b c) = -2 a^2 (a^2 + d^2) (2 a b c -
  a^2 + b^2)$. This sign also matches Theorem 1.3 (`\label{theo7}`, lines 174–190): at
  $(a, b, c, d) = (\omega / 7, 1, 3\omega / 7, 2\omega / 7)$ with $\omega^2 = -7$, $\det(M) =
  -20 / 343$, so multiplying rows $1$ and $2$ by $-7\omega / 2$ multiplies the determinant by
  $(-7\omega / 2)^2 = -343 / 4$ and produces $+5$. Note that the sign does not affect nonvanishing
  of $\det(M)$.
- **Counterexample witnesses**:
  - `Papers.arxiv_2605_15452.det_muellerMatrix_padic_two_ne_printed` (`PadicExamples.lean`): over
    the Stufe-$4$ field $K = \mathbb{Q}_2$ (`stufe_padic_two`) at
    $(a, b, c, d) = (\omega / 7, 1, 3\omega / 7, 2\omega / 7)$ satisfying
    $a^2 + b^2 + c^2 + d^2 = -1$ (`sum_four_sq_padicTwoSqrtNegSeven`), $\det(M) = -20 / 343 \ne
    +20 / 343$.
  - `Papers.arxiv_2605_15452.det_muellerMatrix_complex_I_ne_printed` (`StufeFourMatrix.lean`):
    over $K = \mathbb{C}$ at $(a, b, c, d) = (i, 0, 0, 0)$, $\det(M) = -2 \ne +2$.
- **Amended statements**: `Papers.arxiv_2605_15452.det_muellerPolyMatrix_sub_C`,
  `Papers.arxiv_2605_15452.det_muellerMatrix`, and
  `Papers.arxiv_2605_15452.det_muellerMatrix_eq_neg_printed` (`StufeFourMatrix.lean`).

---

### 2. Characteristic-`2` Specialization in Case (a) Following Theorem 1.2 (`combing.tex`, lines 156–160)

- **Source location**: Section 1.1, `combing.tex`, lines 156–160.
- **Note**: Immediately after Theorem 1.2 (which assumes only that $K$ is a field), lines
  156–160 deduce $\det(M) \ne 0$ for fields of Stufe $\le 4$ by splitting into Cases (a), (b), and
  (c), setting $a = \sqrt{-1}$ and $b = c = d = 0$ in Case (a) when $K$ has Stufe $1$. Unlike
  Section 1.2 (line 200), Section 1.1 does not assume $\mathrm{char}(K) \ne 2$. Over a field of
  characteristic $2$ (such as $K = \mathbb{F}_2$, which has Stufe $1$ since $1^2 = -1$), the
  prefactor $2$ in $\det(M) = 2 a^2 (a^2 + d^2) (a^2 - b^2 - 2 a b c)$ vanishes, so $\det(M) = 0$
  for all $(a, b, c, d) \in K^4$. By contrast, Cases (b) ($\mathrm{Stufe}(K) = 2$) and (c)
  ($\mathrm{Stufe}(K) = 4$) automatically imply $(2 : K) \ne 0$, and Question 1.1 itself still has
  an explicit affirmative answer for every field $K$ of Stufe $\le 4$ in arbitrary characteristic
  by using Zannier's determinant-$1$ matrix when $\mathrm{Stufe}(K) \le 2$.
- **Counterexample witnesses**: `Papers.arxiv_2605_15452.stufe_zmod_two`,
  `Papers.arxiv_2605_15452.det_muellerMatrix_eq_zero_of_charP_two`, and
  `Papers.arxiv_2605_15452.det_muellerMatrix_zmod_two_eq_zero` (`StufeFourMatrix.lean`).
- **Amended statements**: `Papers.arxiv_2605_15452.exists_mueller_sl3_of_stufe_eq_one` and
  `Papers.arxiv_2605_15452.exists_mueller_sl3_of_stufe_le_four_of_two_ne_zero` (assuming
  `(2 : K) ≠ 0`), together with the characteristic-free completion theorem
  `Papers.arxiv_2605_15452.exists_sl3_sphereCoordRow_of_stufe_le_four` (`StufeFourMatrix.lean`).

---

### 3. Exact Stufe of Odd-`p`-Adic Fields (`combing.tex`, line 107)

- **Source location**: Section 1.1, `combing.tex`, line 107 ("The fields $\mathbb{Q}_p$ for odd $p$
  have Stufe $2$").
- **Note**: For odd primes $p \equiv 1 \pmod{4}$ (for instance $p = 5$), $-1$ is already a
  square in $\mathbb{Q}_p$, so $\mathbb{Q}_p$ has Stufe $1$ rather than $2$. An odd-$p$-adic field
  $\mathbb{Q}_p$ has Stufe $2$ precisely when $p \equiv 3 \pmod{4}$, and satisfies
  $\mathrm{Stufe}(\mathbb{Q}_p) \le 2$ for every odd prime $p$, which suffices for Zannier's
  explicit matrix (setting $b = 0$ when $p \equiv 1 \pmod{4}$).
- **Counterexample witnesses**: `Papers.arxiv_2605_15452.stufe_padic_five` and
  `Papers.arxiv_2605_15452.stufe_padic_five_ne_two` (`PadicExamples.lean`).
- **Amended statements**: `Papers.arxiv_2605_15452.stufe_padic_le_two_of_ne_two`,
  `Papers.arxiv_2605_15452.stufe_padic_eq_one_of_mod_four_eq_one`,
  `Papers.arxiv_2605_15452.stufe_padic_eq_two_of_mod_four_eq_three`, and
  `Papers.arxiv_2605_15452.exists_sl3_sphereCoordRow_padic_of_ne_two` (`PadicExamples.lean`).

---

### 4. Exponent Typo and Real Zero Locus of `F(r, s, t, u)` in Section 3 (`combing.tex`, lines 517–520)

- **Source location**: Section 3, `combing.tex`, lines 517–520.
- **Note**: Line 520 writes $F = q_0^2 + q_1^2 + q_2^2 + q_3^2 + q_4^4$ immediately after
  stating "$F$ is actually a sum of five squared polynomials" (line 519) and before writing
  $(q_1 / q_0)^2 + (q_2 / q_0)^2 + (q_3 / q_0)^2 + (q_4 / q_0)^2 = -1$ (lines 529–533). The fifth
  summand has exponent $2$ rather than $4$: $F = q_0^2 + q_1^2 + q_2^2 + q_3^2 + q_4^2$. In
  addition, on $\mathbb{R}^4$ (line 517), $F(r, s, t, u) \ge 0$ everywhere and $F(r, s, t, u) > 0$
  whenever $u \ne 0$ (or $s t \ne 0$), while $F$ vanishes on the degenerate subset
  $\{(r, s, t, u) \in \mathbb{R}^4 \mid u = 0 \text{ and } s t = 0\}$ where $q_0 = u^2 = 0$ (for
  example at $(r, s, t, u) = (0, 0, 1, 0)$).
- **Counterexample witnesses**: `Papers.arxiv_2605_15452.searchPolyF_ne_sum_with_fourth_pow_padic_two`,
  `Papers.arxiv_2605_15452.searchPolyF_ne_sum_with_fourth_pow_rat`, and
  `Papers.arxiv_2605_15452.searchPolyF_zero_zero_one_zero` (`SearchAnsatz.lean`).
- **Amended statements**: `Papers.arxiv_2605_15452.searchPolyF_eq_sum_five_sq`,
  `Papers.arxiv_2605_15452.searchPolyF_real_nonneg`,
  `Papers.arxiv_2605_15452.searchPolyF_real_pos_of_u_ne_zero`, and
  `Papers.arxiv_2605_15452.searchPolyF_real_eq_zero_iff` (`SearchAnsatz.lean`).

## Source & Attribution

- **Title**: *Explicitly combing hedgehogs over fields of Stufe 4*
- **Author(s)**: Peter Müller
- **Copyright**: Copyright © 2026 Peter Müller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15452 (`arXiv:2605.15452v1`); arXiv `math.NT` (2026-05-14).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original author or copyright holder is
  implied.

## Overview & Scope

Let $R[x, y, z] = R[X, Y, Z] / (X^2 + Y^2 + Z^2 - 1)$ be the coordinate ring of the algebraic unit
$2$-sphere over a commutative ring $R$. Umberto Zannier asked (Question 1.1) whether $(x, y, z)$
appears as the first row of a matrix in $\mathrm{SL}_3(K[x, y, z])$, giving an explicit positive
construction whenever $-1$ is a sum of two squares in $K$ (in particular for $K = \mathbb{Q}_p$
with $p$ odd) and posing the Stufe-$4$ case $K = \mathbb{Q}_2$ (as well as $R = \mathbb{Z}_2$).
Alexey Ananyevskiy and Marc Levine (2025) proved existentially that such a matrix over a field $K$
exists if and only if $K$ has Stufe at most $4$; Müller complements their existential theorem with
explicit matrices over any field of Stufe at most $4$ (Theorem 1.2) and over
$\mathbb{Z}[\sqrt{-7}]$ / $\mathbb{Z}_2$ (Theorem 1.3).

All formalized definitions, theorems, algebraic reductions, and concrete examples in this directory
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
imported megatheorems and no open-conjecture hypotheses:

- Every numbered question and theorem (Question 1.1, Theorem 1.2, Theorem 1.3), the finite-Stufe
  $\le 4$ case analysis (Cases (a), (b), (c)), the odd-$p$-adic and $2$-adic integer / $2$-adic
  field applications, the bidirectional correspondence with nowhere-vanishing algebraic tangent
  vector fields on $S(\bar{K})$ (Section 1.2 and Section 4 Appendix), the real hairy-ball
  obstruction and the $\mathbb{Q}_2$-rational vector field $(y + z, -x, -x)$ (Section 1.3), and the
  polynomial verification identities of Section 2 are formalized in full.
- The existential background theorem of Ananyevskiy–Levine (2025) cited in the introduction for
  historical context is not needed in any proof of `arXiv:2605.15452`; the constructive sufficiency
  direction (`Ring.stufe K ≤ 4`) is proved explicitly from scratch.
- In Section 3 (`The search for the example in Theorem 1.2`), the algebraic steps and structural
  propositions — characteristic-$0$ reduction for Stufe-$4$ fields, non-constancy of rows when
  `2 < Ring.stufe K`, the $24$-variable affine degree-$\le 1$ matrix ansatz and its equivalence
  with the $16$ quadratic equations $Q$, row-operation gauge normalizations, and the
  sum-of-five-squares polynomial $F = q_0^2 + q_1^2 + q_2^2 + q_3^2 + q_4^2$ with its rational
  Stufe-$4$ parameterization — are formalized, while narrative discussion of interactive
  `SageMath`/`msolve` Gröbner-basis runs is documented as context.
- Minor sign, characteristic-$2$, odd-$p$-adic Stufe, and exponent discrepancies in the preprint are
  documented with compiling counterexample witnesses in `## Formalization Notes`.

## Module Structure & Section Mapping

All declarations live inside `namespace Papers.arxiv_2605_15452` and are re-exported by
`Papers/arxiv_2605_15452.lean`:

| Module | Paper sections (`combing.tex`) | Mathematical content |
|:--- |:--- |:--- |
| `Papers/arxiv_2605_15452/SphereCoordRing.lean` | Section 1.1 (lines 92–117), Question 1.1 | Coordinate ring `SphereCoordRing R`, unimodular row `sphereCoordRow R`, sphere points `AlgebraicSphere A`, evaluation `sphereEval`, functoriality `sphereCoordMap`, unit-determinant rescaling `sl3OfUnitDet`, and Zannier's Stufe-$\le 2$ matrix `zannierSL3` |
| `Papers/arxiv_2605_15452/SphereVectorFields.lean` | Sections 1.2–1.3 (lines 196–237), Section 4 Appendix (`\label{app}`, lines 549–590) | Algebraic sphere tangent and nowhere-vanishing vector fields, tangent projection from $\mathrm{SL}_3(K[x, y, z])$, Nullstellensatz converse on $S(\bar{K})$, real hairy-ball nonexistence, and $(y + z, -x, -x)$ on $S(\mathbb{Q}_2)$ vs. $S(\overline{\mathbb{Q}_2})$ |
| `Papers/arxiv_2605_15452/StufeFourMatrix.lean` | Section 1.1 (lines 104–106, 136–169, Theorem 1.2 `\label{theo}`), Section 2 Part 1 (lines 252–274), Section 3 (lines 300–301) | Explicit matrix `muellerMatrix a b c d` and polynomial lift `muellerPolyMatrix a b c d`, cofactor and determinant identities, characteristic-$0$ reduction for Stufe $> 2$, Cases (a)–(c), unconditional $\mathrm{SL}_3(K[x, y, z])$ completion and $S(\bar{K})$ combing for `Ring.stufe K ≤ 4` |
| `Papers/arxiv_2605_15452/PadicExamples.lean` | Section 1.1 (lines 107–119, 170–195, Theorem 1.3 `\label{theo7}`), Section 2 Part 2 (lines 275–286) | Odd-$p$-adic Stufe dichotomy (`Ring.stufe ℚ_[p] ≤ 2`), determinant-$5$ matrix `muellerSevenMatrix` over $\mathbb{Z}[\sqrt{-7}][x, y, z]$, Hensel root $\sqrt{-7} \in \mathbb{Z}_2$, explicit $\mathrm{SL}_3(\mathbb{Z}_2[x, y, z])$ and $\mathrm{SL}_3(\mathbb{Q}_2[x, y, z])$ completions, `Ring.stufe ℚ_[2] = Ring.stufe ℤ_[2] = 4`, and row-rescaling bridge from `muellerMatrix` |
| `Papers/arxiv_2605_15452/SearchAnsatz.lean` | Section 3 (`\label{comp}`, lines 289–548) | Non-constancy of rows when `2 < Ring.stufe K`, $24$-variable affine ansatz `affineAnsatzMatrix` and equivalence with the $16$ quadratics `affineAnsatzQuad`, row-operation gauge reductions, explicit $\mathbb{Z}_2$ ansatz inhabitation and bridge to `padicIntTwoSL3`, sum-of-five-squares polynomial `searchPolyF`, and rational Stufe-$4$ parameterization |

## Main Formalized Results

- **Theorem 1.2 (`det_muellerMatrix`, `spherePoly_dvd_det_muellerPolyMatrix_sub_C`)**: For any
  commutative ring $R$ and $a, b, c, d \in R$ with $a^2 + b^2 + c^2 + d^2 = -1$, the explicit
  matrix `muellerMatrix a b c d` over $R[x, y, z]$ has first row $(x, y, z)$ and determinant
  $2 a^2 (a^2 + d^2) (a^2 - b^2 - 2 a b c)$.
- **Explicit $\mathrm{SL}_3$ completion and sphere combing for Stufe $\le 4$
  (`exists_sl3_sphereCoordRow_of_stufe_le_four`,
  `exists_mueller_sl3_of_stufe_le_four_of_two_ne_zero`,
  `exists_isNowhereVanishingAlgVecField_algClosure_of_stufe_le_four`)**: Every field $K$ with
  `Ring.stufe K ≤ 4` admits an explicit matrix in $\mathrm{SL}_3(K[x, y, z])$ with first row
  $(x, y, z)$ and a nowhere-vanishing algebraic tangent vector field on $S(\bar{K})$ defined over
  $K[x, y, z]$.
- **Theorem 1.3 and $2$-adic integer completion (`det_muellerSevenMatrix`, `padicIntTwoSL3`,
  `exists_sl3_sphereCoordRow_padicInt_two`, `stufe_padic_two`, `stufe_padicInt_two`)**: Over
  $\mathbb{Z}[\sqrt{-7}][x, y, z]$, `muellerSevenMatrix` has determinant $5$; embedding
  $\mathbb{Z}[\sqrt{-7}] \hookrightarrow \mathbb{Z}_2$ via Hensel's lemma and dividing row $1$ by
  $5 \in \mathbb{Z}_2^\times$ yields an explicit completion in $\mathrm{SL}_3(\mathbb{Z}_2[x, y, z])$,
  while both $\mathbb{Z}_2$ and $\mathbb{Q}_2$ have exact Stufe $4$.
- **Nullstellensatz equivalence and real / $2$-adic vector fields
  (`exists_sl3_sphereCoordRow_iff_exists_isNowhereVanishingAlgVecField_algClosure`,
  `not_exists_sl3_sphereCoordRow_real`,
  `isNowhereVanishingAlgVecField_rationalSphereVecField_padic_two`,
  `not_isNowhereVanishingAlgVecField_rationalSphereVecField_algClosure_padic_two`)**: Over any
  field $K$, $\mathrm{SL}_3(K[x, y, z])$ completions of $(x, y, z)$ exist if and only if
  $S(\bar{K})$ admits a nowhere-vanishing algebraic tangent vector field defined over $K[x, y, z]$;
  no such completion exists over $\mathbb{R}$, whereas $(y + z, -x, -x)$ combs $S(\mathbb{Q}_2)$
  without combing $S(\overline{\mathbb{Q}_2})$.
