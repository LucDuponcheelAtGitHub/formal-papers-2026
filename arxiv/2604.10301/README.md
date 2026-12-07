# The Second and Third Hankel Determinants for Certain Convex Subclass of Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Vasudevarao Allu and Shobhit Kumar, *"The second and third Hankel determinants for certain convex subclass of functions"* (compiled TeX title: *"The second and third Hankel determinants for certain classes of functions"*), `arXiv:2604.10301v1` (`math.CV`, submitted 2026-04-11).

## Formalization Notes

All main results of Vasudevarao Allu and Shobhit Kumar, *"The second and third Hankel determinants for certain convex subclass of functions"* (`arXiv:2604.10301v1`, `Bern_Con_quad.tex`), hold as stated. Only the following two typographical transcription discrepancies in the cited auxiliary Lemma 3.2(ii) were encountered during formalization.

### 1. Lemma 3.2(ii) (`Bern_Con_quad.tex`, lines 501–518, `arXiv:2604.10301v1`)

Lemma 3.2 quotes Lemma 2.3 of J. H. Choi, Y. C. Kim, and T. Sugawa, *"A general approach to the Fekete–Szegő problem"*, *J. Math. Soc. Japan* **59**(3) (2007), 707–727 (p. 712), giving the closed-form maximum

$$
  Y(A, B, C) := \max_{z \in \overline{\mathbb{D}}} \bigl(|A + B z + C z^2| + 1 - |z|^2\bigr)
$$

for $A, B, C \in \mathbb{R}$. Part (i) ($A C \ge 0$) is stated accurately and is the only case invoked in the proof of Theorem 3.1 (`Bern_Con_quad.tex`, lines 706–736, where $\widetilde{A}\widetilde{C} \ge 0$), while Theorem 3.2 does not invoke Lemma 3.2; consequently, all downstream proofs and sharp Hankel bounds in `arXiv:2604.10301v1` are unaffected.

In part (ii) ($A C < 0$), two typographical slips appear relative to Choi–Kim–Sugawa (2007, Lemma 2.3, p. 712):

1. **Exponent in the branch threshold (`Bern_Con_quad.tex`, lines 505–506)**: The first two branch conditions of $Y(A, B, C)$ print $-4 A C (C^2 - 1)$ in place of $-4 A C (C^{-2} - 1) = -\frac{4 A}{C}(1 - C^2)$.
   - **Concrete counterexample (`Papers.arxiv_2604_10301.counterexample_lemma2_ii_exponent`)**: Take $(A, B, C) = (1, 1/2, -1/2)$, so $A C = -1/2 < 0$, $-4 A C (C^2 - 1) = -3/2 \le 1/4 = B^2$, and $|B| = 1/2 < 1 = 2(1 - |C|)$. The printed first branch yields $1 - |A| + \frac{B^2}{4(1 - |C|)} = \frac{1}{8}$, whereas at $z = 0 \in \overline{\mathbb{D}}$ the objective already takes the value $|A| + 1 = 2$, and the true maximum is $Y(1, 1/2, -1/2) = \frac{49}{24}$.
2. **Sign of $|C|$ in the first branch of $R(A, B, C)$ (`Bern_Con_quad.tex`, line 514)**: Under $|C|(|B| + 4|A|) \le |A B|$, the first branch of $R(A, B, C)$ is printed as $|A| + |B| + |C|$ in place of $|A| + |B| - |C|$.
   - **Concrete counterexample (`Papers.arxiv_2604_10301.counterexample_lemma2_ii_sign_R`)**: Take $(A, B, C) = (2, 4, -1/2)$, so $A C = -1 < 0$. Neither of the first two quadratic branches of $Y(A, B, C)$ applies (under either $C^2 - 1$ or $C^{-2} - 1$, since $|B| = 4 \not< 1 = 2(1 - |C|)$ and $B^2 = 16 \not< 9 = 4(1 + |C|)^2$), and $|C|(|B| + 4|A|) = 6 \le 8 = |A B|$ holds. The printed formula gives $|A| + |B| + |C| = \frac{13}{2}$, whereas the true maximum on $\overline{\mathbb{D}}$ is $Y(2, 4, -1/2) = \frac{11}{2} = |A| + |B| - |C|$ (attained at $z = 1$).

- **Formalization**: `Papers.arxiv_2604_10301.choiKimSugawaR` and `Papers.arxiv_2604_10301.choiKimSugawaY_of_mul_neg` in `Papers/arxiv_2604_10301/ChoiKimSugawa.lean` formalize and prove the exact Choi–Kim–Sugawa formula across all five sub-branches of $A C < 0$.

## Source & Attribution

- **Title**: *The second and third Hankel determinants for certain convex subclass of functions*
- **Author(s)**: Vasudevarao Allu, Shobhit Kumar
- **Copyright**: Copyright © 2026 Vasudevarao Allu, Shobhit Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10301 (`arXiv:2604.10301v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, integral representations, bivariate Bernstein box bounds, and extremal sharpness constructions from `arXiv:2604.10301v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproved hypotheses. All paper-specific declarations reside inside `namespace Papers.arxiv_2604_10301` and build directly on complex-analytic univalent function classes on the open unit disc `Metric.ball (0 : ℂ) 1`.

## Mathematical Overview

Let $\mathcal{A}$ (`Complex.IsNormalizedAnalytic`) denote the class of holomorphic functions $f$ on the open unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ normalized by $f(0) = 0$ and $f'(0) = 1$, with Maclaurin expansion $f(z) = z + \sum_{n=2}^\infty a_n z^n$ (`a_n = Complex.taylorCoeffZero f n`). Associated with the quadratic Ma–Minda kernel

$$
  \varphi(z) := \left(1 + \frac{z}{2}\right)^2 = 1 + z + \frac{z^2}{4},
$$

the Ma–Minda convex subclass $\mathcal{C}(\varphi)$ (`Complex.IsMaMindaConvex Papers.arxiv_2604_10301.quadMaMinda`) consists of all $f \in \mathcal{A}$ with nonvanishing derivative on $\mathbb{D}$ satisfying the subordination

$$
  1 + \frac{z f''(z)}{f'(z)} \prec \varphi(z), \qquad z \in \mathbb{D}.
$$

The paper proves that $\varphi$ satisfies all Ma–Minda admissibility conditions, establishes the radial integral representation for $\mathcal{C}(\varphi)$, and determines the sharp upper bounds on the second and third Hankel determinants

$$
  |H_2(2)| = |a_2 a_4 - a_3^2| \le \frac{1}{36}, \qquad
  |H_3(1)| = \left|\det \begin{pmatrix} 1 & a_2 & a_3 \\ a_2 & a_3 & a_4 \\ a_3 & a_4 & a_5 \end{pmatrix}\right| \le \frac{1}{144},
$$

attained by the extremal functions in $\mathcal{C}(\varphi)$ associated with the Schwarz maps $\omega(z) = z^2$ and $\omega(z) = z^3$, respectively.

## Module Structure & Source Mapping

| Paper section (`Bern_Con_quad.tex`) | Module | Key formalized contents |
|:--- |:--- |:--- |
| Sections 1 & 2 (Eqs. (2.1)–(2.7), lines 186–435) & rotational symmetry (lines 539–547) | `Papers/arxiv_2604_10301/MaMindaClass.lean` | `quadMaMinda`, closed-disc bounds $1/4 \le \lvert\varphi(z)\rvert \le 9/4$, univalence on $\overline{\mathbb{D}}$ and $\mathbb{D}$, real-axis symmetry, starlikeness with respect to $1$, $\mathrm{Re}\,\varphi(z) > 1/4$, convexity and univalence of $\mathcal{C}(\varphi)$, rotational invariance `rotateNormalized`, and radial integral representations `quadConvexFromSchwarz` and `distinguishedQuadConvex`. |
| Section 3 (Eqs. (3.1)–(3.3), Lemma 3.1, Lemma 3.3, lines 437–485, 809–834) | `Papers/arxiv_2604_10301/SchurCaratheodory.lean` | General $q$-th Hankel matrix and determinant `hankelMatrix` / `hankelDet`, `secondHankelDet` ($H_2(2)$), `thirdHankelDet` ($H_3(1)$), rotational scaling laws, Prokhorov–Szynal fourth-order Schur parameterization (`exists_schur_fourth_order_of_im_zero`), and Libera–Złotkiewicz / Kwon–Lecko–Sim fourth-order Carathéodory parameterization (`exists_caratheodory_fourth_order_of_im_zero`). |
| Section 3 (Lemma 3.2, lines 486–520) | `Papers/arxiv_2604_10301/ChoiKimSugawa.lean` | Choi–Kim–Sugawa closed-disc quadratic modulus maximum `choiKimSugawaY` across both $A C \ge 0$ (`choiKimSugawaY_of_mul_nonneg`) and $A C < 0$ (`choiKimSugawaY_of_mul_neg`), plus concrete counterexamples for the two typographical slips in the printed transcription of Lemma 3.2(ii). |
| Section 3 (Theorem 3.1, Eqs. (3.5)–(3.17), lines 521–808) | `Papers/arxiv_2604_10301/SecondHankel.lean` | Carathéodory coefficient formulas (`taylorCoeffZero_of_quadMaMinda_caratheodory`, `mul_secondHankelDet_eq_of_caratheodory`), sharp bound `norm_secondHankelDet_le` ($\lvert H_2(2)\rvert \le 1/36$), extremal function `extremalSecondHankel` ($\omega(z) = z^2$, $H_2(2) = -1/36$), and `sharp_secondHankelDet_quadMaMinda`. |
| Section 3 (Theorem 3.2, Eqs. (3.18)–(3.24), lines 836–1343) | `Papers/arxiv_2604_10301/ThirdHankel.lean` | Schwarz coefficient formulas (`taylorCoeffZero_of_quadMaMinda_schwarz`, `mul_thirdHankelDet_eq_of_schwarz`), cuboid reductions $H \le H_1 \le \max(G_1, G_2)$, dyadic bivariate Bernstein box bounds on $Q_1, \dots, Q_4$ and $Q_{11}, \dots, Q_{14}$, Taylor-remainder lower bound on $Q_{11} = [0, 1/4]^2$, sharp bound `norm_thirdHankelDet_le` ($\lvert H_3(1)\rvert \le 1/144$), extremal function `extremalThirdHankel` ($\omega(z) = z^3$, $H_3(1) = -1/144$), and `sharp_thirdHankelDet_quadMaMinda`. |
