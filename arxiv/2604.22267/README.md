# Formalization of `arXiv:2604.22267v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shruthi C. Bhat and B. R. Srivatsa Kumar, *"On a new modular equation of degree five and Eisenstein series identities of associated levels"* (`arXiv:2604.22267v1`).

## Source & Attribution

- **Title**: *On a new modular equation of degree five and Eisenstein series identities of associated levels*
- **Author(s)**: Shruthi C. Bhat, B. R. Srivatsa Kumar
- **Copyright**: Copyright © 2026 Shruthi C. Bhat, B. R. Srivatsa Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.22267 (`arXiv:2604.22267v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable result in the compiled TeX of `arXiv:2604.22267v1` (`ME_of_degree_5_ArXiv.tex`, lines 1–654, excluding the `%`-commented block at lines 260–296) is formalized in `namespace Papers.arxiv_2604_22267`. Several identities in the preprint contain omitted side conditions, sign flips, or typographical coefficient discrepancies in their printed expressions; for each such discrepancy, the sharp mathematically valid statement is proved and a genuine-carrier counterexample to the literal printed text is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [Formalization Notes](#formalization-notes) for the complete item-by-item accounting.

## Main Results Formalized

1. **Theta functions, Eisenstein series, and addition formulas (Sections 1–2)**:
   - Ramanujan's general theta function $f(r, s)$, specializations $\varphi(q), \psi(q), f(q), f_n, \chi(q)$, Eisenstein series $E_{2k}(\tau), L(q), M(q), N(q), L_n(q)$, and level-10 theta quotients $\Gamma_1, \Gamma_2, \Omega_1, \Omega_2$ (`ThetaDefs`).
   - Jacobi triple product (Eq. (1)), Eqs. (2)–(4), Remark 1, and Lemma 2.3.
   - Generalized hypergeometric convergence (Eq. (6)), Bernoulli–Eisenstein bridges, Jacobi inversion formula, complementary nome relation, nome parameterization equivalence `hasModularDegree_iff_exists_nome`, and Ramanujan's theta-to-$(z, \alpha)$ catalog evaluations (`JacobiInversion`).
   - Lemma 2.1 ((i)–(iii)) via the annulus Liouville theorem on $\mathbb{C} \setminus \{0\}$, repaired Lemma 2.2 (Eqs. (9)–(12)), and Eq. (21) (`ThetaAddition`).

2. **Level-10 theta function identities via ${}_1\psi_1$ (Section 3)**:
   - Bilateral Lambert specialization of Ramanujan's ${}_1\psi_1$ summation (Eqs. (13) and (17)) and Berndt's Lambert expansions for $\psi(q^2)^2$ and $\varphi(q)^2$.
   - Lemma 3.1 (`omega1_sub_omega2`), repaired identity of Harshitha et al. (`gamma1_sub_gamma2`), Theorem 3.1 (`gamma1_sq_add_gamma2_sq`), Theorem 3.2 (`omega1_sq_add_omega2_sq`), repaired odd-$k$ identity of Bhat et al. (`sum_bhat_odd`, `sum_bhat_odd_of_odd`), and Theorem 3.3 (`inv_omega1_sq_add_inv_omega2_sq`) (`LevelTenTheta`).

3. **Modular equations of degree three and five (Section 4)**:
   - Legendre's degree-3 modular equation (`legendre_modular_eq_deg3`, Section 1).
   - Repaired Theorem 4.1 degree-5 modular equation (`modular_eq_deg5`) and joint intended-domain witness at $q = 1/2$ (`modular_eq_deg5_witness`) (`ModularEquation`).

4. **Level-10 and level-20 Eisenstein series identities via ${}_6\psi_6$ (Section 5)**:
   - Bailey's Weierstrass ${}_6\psi_6$ specialization (Eq. (22), `eq_B6p6_star`), Agarwal's bilateral difference identity (Eq. (23), `eq_RPA`), and level-10 theta-difference reduction (Eq. (24), `eq_4_1_1`).
   - Repaired Theorem 5.1 (`thm51`, witness `thm51_witness`) and repaired Theorem 5.2 (`thm52`, witness `thm52_witness`) via Lambert-Eisenstein bridges (`LambertEisenstein`, `EisensteinIdentities`).

## Module Map

### Paper Modules (`Papers.arxiv_2604_22267`)

| Module | Summary |
| :--- | :--- |
| [`Papers/arxiv_2604_22267.lean`](Papers/arxiv_2604_22267/) | Top-level module re-exporting all seven paper modules |
| [`ThetaDefs.lean`](Papers/arxiv_2604_22267/ThetaDefs.lean) | Definitions of $f(r,s)$, $\varphi, \psi, f_n, \chi, L, M, N, L_n, \Gamma_i, \Omega_i$; Eqs. (1)–(4), Remark 1, Lemma 2.3 |
| [`ThetaAddition.lean`](Papers/arxiv_2604_22267/ThetaAddition.lean) | Annulus Liouville lemma, Lemma 2.1, repaired Lemma 2.2 (Eqs. (9)–(12)), quadratic/quartic identities, Eq. (21), Eq. (19), `omega1_mul_omega2` |
| [`JacobiInversion.lean`](Papers/arxiv_2604_22267/JacobiInversion.lean) | `${}_{s+1}F_s$` convergence, Bernoulli–Eisenstein bridges, `HasModularDegree`, Jacobi inversion, complementary nome relation, Ramanujan $(z, \alpha)$ catalog |
| [`LevelTenTheta.lean`](Papers/arxiv_2604_22267/LevelTenTheta.lean) | Bilateral Lambert `${}_1\psi_1$`, Lemma 3.1, Theorems 3.1–3.3, repaired Harshitha et al. & Bhat et al., Section 2–3 counterexamples |
| [`ModularEquation.lean`](Papers/arxiv_2604_22267/ModularEquation.lean) | Legendre degree-3 modular equation, repaired Theorem 4.1 (`modular_eq_deg5`), witness, Lemma 2.2 & Theorem 4.1 counterexamples |
| [`LambertEisenstein.lean`](Papers/arxiv_2604_22267/LambertEisenstein.lean) | Lambert–Eisenstein bridges, bilateral mod-10 foldings, theta-shift identities, $\Omega_i \neq 0$, real $\varphi$ bounds |
| [`EisensteinIdentities.lean`](Papers/arxiv_2604_22267/EisensteinIdentities.lean) | Eqs. (22)–(24), repaired Theorems 5.1–5.2, witnesses, and all eight Section 5 counterexamples |
| [Formalization Notes](#formalization-notes) | Catalog of printed statement discrepancies, repairs, and compiling counterexamples |

### Reusable `PaperLib` Prerequisites

General paper-independent $q$-series summation infrastructure supporting Sections 3 and 5 was developed in `PaperLib.Analysis.QCalculus` (building on existing `RamanujanPsi11.lean` and `VeryWellPoised.lean`):

| Module | Summary |
| :--- | :--- |
| [`RamanujanPsi.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/RamanujanPsi.lean) | Algebraic integer-indexed $q$-Pochhammer `qPochhammerZ`, bilateral series `${}_r\psi_s$`, norm-summability, and `psi11_ramanujan` (Eq. (13)) bridged to `RamanujanPsi11` |
| [`BaileyPsi.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/BaileyPsi.lean) | Bailey's very-well-poised ${}_6\psi_6$ summand, summability over complete normed fields, and Bailey's ${}_6\psi_6$ summation over $\mathbb{C}$ (Eq. (8)) via `VeryWellPoised` |
| [`AgarwalDifference.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/AgarwalDifference.lean) | Weierstrass specialization ($P=xy, Q=R=x, S=T=y$) of ${}_6\psi_6$ and Agarwal's bilateral difference identity (Eq. (23)) |

## Building and Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_2604_22267
```

## Formalization Notes

This section catalogs statement discrepancies, omitted hypotheses, sign inversions, and printed typographical errors in the compiled TeX of Shruthi C. Bhat and B. R. Srivatsa Kumar, *"On a new modular equation of degree five and Eisenstein series identities of associated levels"*, `arXiv:2604.22267v1` (`ME_of_degree_5_ArXiv.tex`). For every mathematical discrepancy, the formalization proves the sharp corrected identity and commits a compiling counterexample on genuine domain carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All equation numbers below follow the sequential compiled numbering of `ME_of_degree_5_ArXiv.tex` (excluding the `%`-commented draft block at `L260–296`).

---

### 1. Section 1: Notation & Convergence Hypotheses (`L106`, `L142–145`, `L205`)

1. **Bernoulli number symbol (`L106` vs `L105, L108–109`)**:
   - **Printed text**: Prose on `L106` writes `$B_k$ is the Bernoulli number`, whereas the display equations on `L105` and `L108–109` write `\mathfrak{B}_k`.
   - **Formalization**: Both notations refer to the standard Bernoulli number `bernoulli k` (`Mathlib.NumberTheory.Bernoulli`).

2. **Omitted absolute value in Ramanujan's ${}_1\psi_1$ convergence condition (Eq. (13), `L205`)**:
   - **Printed text**: Eq. (13) states the side condition `b / a < |z| < 1` (`L205`), omitting absolute value bars around `b / a` (as well as `0 < |q| < 1`, `a ≠ 0`, `b ≠ 0`, and nonvanishing denominator factors).
   - **Discrepancy**: Even when `b / a ∈ ℝ` and satisfies `b / a < |z| < 1`, negative values `b / a ≤ -|z|` violate the true annulus condition `|b / a| < |z| < 1`, causing the bilateral series to diverge.
   - **Repair & counterexample**: `QCalculus.psi11_ramanujan` (`PaperLib/Analysis/QCalculus/RamanujanPsi.lean`) proves Eq. (13) under the exact annulus `‖b / a‖ < ‖z‖ < 1`. Theorem `Papers.arxiv_2604_22267.erratum_1sum_abs_omitted_false` ([`LevelTenTheta.lean`](Papers/arxiv_2604_22267/LevelTenTheta.lean)) constructs an explicit counterexample at `a = -1`, `b = 2`, `q = 1 / 4`, `z = 1 / 2`, where `b / a = -2 < |z| < 1` and all infinite products and denominators are nonzero, yet the bilateral ${}_1\psi_1$ series is not summable.

3. **Unstated convergence & parameter hypotheses in Bailey's ${}_6\psi_6$ (Eq. (8), `L142–145`) and Eqs. (22)–(23) (`L391–397`)**:
   - **Printed text**: Eq. (8) omits `|q| < 1`, `|q P^2 / (Q R S T)| < 1`, nonzero parameters, and nonvanishing denominator factors; Eqs. (22) and (23) write `\sqrt{xy}` without specifying a branch choice `u` with `u^2 = x y` and `u q^n, -u q^n ≠ 1`.
   - **Formalization**: All required convergence, nonvanishing, and square-root hypotheses are stated explicitly in `QCalculus.tsum_bailey_psi66_sq` (`BaileyPsi.lean`), `eq_B6p6_star`, and `eq_RPA` ([`EisensteinIdentities.lean`](Papers/arxiv_2604_22267/EisensteinIdentities.lean)).

---

### 2. Section 2: Lemma 2.2 (Eqs. (9)–(12), `L165–179`)

1. **Omitted `x y = q^{10}` specialization in Eq. (9) (`L168`) and Eq. (10) (`L171`)**:
   - **Printed text**: Lemma 2.2 states Eqs. (9) and (10) for general `x, y` without imposing `x y = q^{10}` (which arises in the proof on `L181` from substituting `z = w = q^5` into the hypothesis `x y = z w` of Lemma 2.1), nor `f(x, y) ≠ 0`, `φ(-q^5) ≠ 0`, or `q ≠ 0` (for Eq. (10)).
   - **Repair & counterexamples**: Proved with the exact hypotheses in `lemma22_i` and `lemma22_ii` ([`ThetaAddition.lean`](Papers/arxiv_2604_22267/ThetaAddition.lean)). Counterexamples to the unconstrained statements under `‖q‖ < 1`, `q ≠ 0`, `‖x * y‖ < 1`, `x ≠ 0`, `y ≠ 0`, and nonvanishing denominators are proved in `erratum_lemma22_i_false` (`q = 1 / 4`, `x = y = 3 / 4`) and `erratum_lemma22_ii_false` (`q = 1 / 4`, `x = 1 / 2`, `y = -1 / 1024`) ([`ModularEquation.lean`](Papers/arxiv_2604_22267/ModularEquation.lean)).

2. **Sign error in Eq. (11) (`L174`)**:
   - **Printed text**: Prints `2 x ψ(x^2 y^2) / φ(x y) - f(x^2, y^2) / f(y/x, x^3 y) = f(x, y)^2 / (φ(x y) f(y/x, x^3 y))`.
   - **Discrepancy**: Adding Lemma 2.1 (i) and (ii) at `z = x, w = y` yields `2 f(x, y)^2 = 2 f(x^2, y^2) φ(x y) + 4 x ψ(x^2 y^2) f(y/x, x^3 y)`, so the sign between the two LHS terms must be `+`, not `-`.
   - **Repair & counterexample**: Proved in `lemma22_iii` (`ThetaAddition.lean`); the printed `-` sign is disproved at `x = 1 / 2, y = 1 / 4` in `erratum_lemma22_iii_false` (`ModularEquation.lean`).

3. **Omitted `x y = z w` hypothesis in Eq. (12) (`L177`)**:
   - **Printed text**: States Eq. (12) without `x y = z w` (nor `x ≠ 0`, `n ≠ 0`, or nonvanishing denominator factors).
   - **Repair & counterexample**: Proved in `lemma22_iv` (`ThetaAddition.lean`); disproved when `x y ≠ z w` at `x = y = z = 1 / 4`, `w = -1 / 4`, `n = 1` in `erratum_lemma22_iv_false` (`ModularEquation.lean`).

---

### 3. Section 3: Level-10 Theta Identities (`L238`, `L315`, `L354–355`)

1. **Exponent typo `q^3` in Eq. (16) (`L238`, proof of Lemma 3.1)**:
   - **Printed text**: The first line of Eq. (16) prints `\psi^2(q^2) - q^2 \psi^2(q^{10}) = \sum_{k=0}^\infty \frac{q^k}{1 + q^{2k+1}} - q^3 \sum_{k=0}^\infty \frac{q^{5k}}{1 + q^{10k+5}}`, with `q^3` instead of `q^2` before the second sum (Lemma 3.1 on `L227` and the second line of Eq. (16) on `L239` use the correct `q^2`).
   - **Repair & counterexample**: The valid `L239` identity is proved in `psi_sq_two_sub_qpow_two_mul_psi_sq_ten`, and the printed `L238` expression with `q^3` is disproved at `q = 1 / 4` in `erratum_3_2a_printed_false` (`LevelTenTheta.lean`).

2. **Sign error in quoted identity of Harshitha et al. (3.19) (`L315`, proof of Theorem 3.1)**:
   - **Printed text**: Writes `\Gamma_1 - \Gamma_2 = \frac{\varphi^2(q) + \varphi^2(q^5)}{2 \varphi^2(-q^{10})}` with `+` in the numerator.
   - **Discrepancy**: The true numerator sign is `-` (notice that Theorem 3.1 on `L301` itself uses the `-` sign, yielding `- \varphi^2(q)\varphi^2(q^5)/(2\varphi^4(-q^{10}))`).
   - **Repair & counterexample**: Proved with `-` in `gamma1_sub_gamma2`, and the printed `+` sign is disproved at `q = 1 / 4` in `erratum_harshitha319_printed_false` (`LevelTenTheta.lean`).

3. **Domain restriction (`k` odd) and missing sign factor `(-1)^{(k-1)/2}` in quoted identity of Bhat et al. (`L354–355`, proof of Theorem 3.3)**:
   - **Printed text**: Quotes `\sum_{j=1}^{(k-1)/2} \frac{(-1)^{j-1}}{q^{j-1}} \frac{f(-q^{2j-1}, -q^{2k-2j+1})}{f(q^{k-2j+1}, q^{k+2j-1})} = \frac{\varphi^2(-q) - \varphi^2(-q^k)}{4 q^{(k-1)/2} \psi^2(-q^k)}` `"for any k ∈ ℕ"`.
   - **Discrepancy**: The identity holds only for odd `k` and requires an extra factor `(-1)^{(k-1)/2}` on the RHS. At `k = 5` (used on `L356`), `(-1)^{(5-1)/2} = +1`, so Theorem 3.3 itself is unaffected; however, for `k = 3`, `(-1)^1 = -1` and the printed RHS has the wrong sign.
   - **Repair & counterexample**: Proved for all odd `k` in `sum_bhat_odd` and `sum_bhat_odd_of_odd`, and the printed formula at `k = 3` is disproved at `q = -1 / 4` in `erratum_bhat_odd_printed_k3_false` (`LevelTenTheta.lean`).

---

### 4. Section 4: Degree-5 Modular Equation (`L365`)

1. **Two printed errors in Theorem 4.1 (`L365`)**:
   - **Printed text**:
     $$m^2 + 1 - 2m + 8 \left(\frac{(1-\beta)^5}{1-\alpha}\right)^{1/8} - 8(1-\alpha)^{1/2}(1-\beta)^{1/2} = m^2\alpha + \beta - 2m^2\alpha^{1/2}\beta^{1/2} + 8\left(\frac{\alpha\beta^3(1-\beta)^5}{1-\alpha}\right)^{1/8}.$$
   - **Discrepancy**: Expanding the theta-function identity in the proof of Theorem 4.1 (`deg5_theta_equation`) in terms of $(z_1, z_5, \alpha, \beta)$ and simplifying after clearing $(1-\beta)^{1/2}$ shows two printed discrepancies:
     1. The fifth term on the LHS prints `- 8(1-\alpha)^{1/2}(1-\beta)^{1/2}` instead of `- 8(1-\beta)`.
     2. The third term on the RHS prints `- 2 m^2 \alpha^{1/2} \beta^{1/2}` instead of `- 2 m \alpha^{1/2} \beta^{1/2}`.
   - **Repair & counterexample**: The true degree-5 modular equation is proved for all `HasModularDegree 5 α β` in `modular_eq_deg5` (with explicit witness `modular_eq_deg5_witness` at `q = 1 / 2`), and the printed equation is disproved in `erratum_thm41_printed_false` (`ModularEquation.lean`).

---

### 5. Section 5: Eisenstein Series Identities (`L406`, `L427`, `L439–471`)

All eight printed errors below are formally disproved at `q = 1 / 4 : ℂ` under `q ≠ 0 ∧ ‖q‖ < 1` in [`EisensteinIdentities.lean`](Papers/arxiv_2604_22267/EisensteinIdentities.lean).

1. **Theorem 5.1 (`L406`): factor `4` instead of `2` in third denominator**:
   - **Printed text**: Prints `-\varphi^2(q)\varphi^2(q^5) / (4\varphi^4(-q^{10}))` inside the parentheses on the RHS, inconsistent with Theorem 3.1 (`L301`) which has `2\varphi^4(-q^{10})`.
   - **Repair & counterexample**: Repaired in `thm51` (witness `thm51_witness`); printed equation disproved in `erratum_thm51_printed_false`.

2. **Proof of Theorem 5.1 (`L427`): dropped factor `n` in last two sums**:
   - **Printed text**: Writes `- 5 \sum_{n=1}^\infty \frac{q^{5n}}{1-q^{5n}} + 5 \sum_{n=1}^\infty \frac{q^{10n}}{1-q^{10n}}`, omitting `n` in the numerators.
   - **Repair & counterexample**: The corrected Eisenstein step is proved in `eisensteinL_thm51_step`; the printed display is disproved in `erratum_thm51_l427_printed_false`.

3. **Theorem 5.2 proof prose (`L446`): `"four"` instead of `"two"`**:
   - **Printed text**: Writes `"Replacing (x,y) by (-q^2,-q^5) and (-q^4,-q^5) in (24), and adding the four resultant identities"`, whereas only two specializations are added.

4. **Theorem 5.2 proof, Eq. (27) (`L449`): `-` instead of `+` between `1/\Omega_1^2` and `1/\Omega_2^2`**:
   - **Printed text**: Prints `-q^4 \psi^4(-q^5) (1/\Omega_1^2 - 1/\Omega_2^2)` instead of `-q^4 \psi^4(-q^5) (1/\Omega_1^2 + 1/\Omega_2^2)`.
   - **Repair & counterexample**: Repaired in `eq_T4_2_1`; printed display disproved in `erratum_t421_printed_false`.

5. **Theorem 5.2 proof, Eq. (28) (`L453`): missing minus sign on RHS**:
   - **Printed text**: Prints `+\varphi^4(-q^5)/4` instead of `-\varphi^4(-q^5)/4`.
   - **Repair & counterexample**: Repaired in `eq_T4_2_2`; printed display disproved in `erratum_t422_printed_false`.

6. **Theorem 5.2 proof, Eq. (29) (`L457–458`): missing `-1/2` and flipped sign on `\varphi^4(-q^5)/2`**:
   - **Printed text**: Prints `-\varphi^4(-q^5)/2 - q^4\psi^4(-q^5)(1/\Omega_1^2 + 1/\Omega_2^2)` instead of `-1/2 + \varphi^4(-q^5)/2 - q^4\psi^4(-q^5)(1/\Omega_1^2 + 1/\Omega_2^2)`. Note that subtracting `2` times Eq. (28) from Eq. (27) splits out the `n = 0` term of `2 \sum_{n=-\infty}^\infty q^{10n}/(1+q^{10n})^2`, which equals `2 * (1 / 4) = 1 / 2`.
   - **Repair & counterexample**: Repaired in `eq_T4_2_3`; printed display disproved in `erratum_t423_printed_false`.

7. **Theorem 5.2 proof (`L466`): miscomputed coefficients, omitted `n`, and erroneous RHS**:
   - **Printed text**: Prints `-\sum \frac{nq^{2n}}{1-q^{2n}} + 4\sum \frac{nq^{4n}}{1-q^{4n}} + 9\sum \frac{q^{10n}}{1-q^{10n}} - 20\sum \frac{q^{20n}}{1-q^{20n}} = -\frac{\varphi^4(-q^5)}{2} - q^4\psi^4(-q^5)(\frac{1}{\Omega_1^2} + \frac{1}{\Omega_2^2})` (the correct LHS coefficients in `- L_2/24 + ...` have `-5 \sum \frac{n q^{10n}}{1-q^{10n}} + 20 \sum \frac{n q^{20n}}{1-q^{20n}}`, plus the `-1/2` and `+\varphi^4(-q^5)/2` corrections on the RHS).
   - **Counterexample**: Disproved in `erratum_t423_l466_printed_false`.

8. **Theorem 5.2 proof (`L471`): spurious `1/2` and wrong sign on `\varphi^4(-q^5)/2`**:
   - **Printed text**: Prints `\frac{1}{2} - \frac{\varphi^4(-q^5)}{2} - q^4\psi^4(-q^5)(\frac{1}{\Omega_1^2}+\frac{1}{\Omega_2^2})` instead of `+\frac{\varphi^4(-q^5)}{2} - q^4\psi^4(-q^5)(\frac{1}{\Omega_1^2}+\frac{1}{\Omega_2^2})` (the `-1/2` in Eq. (29) and `+1/2` from converting Lambert sums to $L_n$ cancel).
   - **Repair & counterexample**: Repaired in `eisensteinL_thm52_step`; printed display disproved in `erratum_t423_l471_printed_false`.

9. **Theorem 5.2 (`L439–441`): spurious leading `8`, wrong sign on `8\varphi^4(-q^5)`, and omitted `16q^4` in second denominator**:
   - **Printed text**: Prints `8 - 8\varphi^4(-q^5)` before `-16q^4\psi^4(-q^5)(\dots)` and writes `+\frac{\varphi^4(-q^5)}{\psi^4(-q^5)}` instead of `+\frac{\varphi^4(-q^5)}{16q^4\psi^4(-q^5)}` inside the parentheses (inconsistent with Theorem 3.3, `L343`).
   - **Repair & counterexample**: Repaired in `thm52` (with witness `thm52_witness`); printed theorem disproved in `erratum_thm52_printed_false`.
