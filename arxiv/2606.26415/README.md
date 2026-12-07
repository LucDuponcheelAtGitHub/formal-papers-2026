# A Finitely Generated Module Representation of the Bickley–Naylor Functions (`arXiv:2606.26415v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, unconditional Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of every definition, equation, lemma, remark, theorem, and corollary in `arXiv:2606.26415v1`.

## Formalization Notes

All statements below refer to the compiled LaTeX source `sn-article.tex` of Anthony A. Ruffa and Bourama Toni, *"A Finitely Generated Module Representation of the Bickley-Naylor Functions"* (`arXiv:2606.26415v1`, 2026-06-24). Standing domain conventions of the paper ($x \in \mathbb{R}^+ = (0, \infty)$) are made explicit quietly in theorem signatures and are not listed below.

---

### 1. Lemma 2, Eq. (7) (lines 151–167) and Eq. (9) in the Proof of Theorem 1 (lines 186–202): Variable-Name Collision in Triple Integral

- **Compiled source text (`arXiv:2606.26415v1`, `sn-article.tex`, lines 151–167 & 186–202)**:
  $$I = \int_0^\infty \int_0^\infty \int_0^\infty e^{-\frac{x^2}{4}(x^2 + y + z)} \cdot e^{-(y + z)^{-1}}\, dx\, dy\, dz = \frac{8\sqrt{\pi}}{x^3}\, K_2(x).$$
- **Note**:
  The symbol $x$ is used simultaneously for the free parameter $x > 0$ on the right-hand side (and in the factor $-\frac{x^2}{4}$) and for the first integration variable $dx$ (inside $(x^2 + y + z)\,dx$). As confirmed by the substitution step on lines 204–209 leading to Eq. (10) ($w = \sqrt{y + z}\,u_1$, $dw = \sqrt{y + z}\,du_1$, yielding $e^{-\frac{1}{4} z x^2 (1 + u_1^2)(1 + u_2)}$), only the inner quadratic term and differential are integrated over $(0, \infty)$, while $-\frac{x^2}{4}$ carries the external parameter $x > 0$. Read literally with $x$ bound by $dx$, the triple integral is a single constant real number independent of $x$, whereas $x \mapsto \frac{8\sqrt{\pi}}{x^3} K_2(x)$ is strictly decreasing on $(0, \infty)$ (for instance, its value at $x = 2$ is strictly smaller than its value at $x = 1$).
- **Lean counterexample on genuine positive domain (`TripleIntegral.lean`)**:
  `Papers.arxiv_2606_26415.bickleyTripleIntegralLiteral` (`TripleIntegral.lean`) evaluates the literal closed triple integral, and `Papers.arxiv_2606_26415.bickleyTripleIntegralLiteral_not_forall_eq` proves:
  ```lean
  ¬ ∀ x : ℝ, 0 < x → bickleyTripleIntegralLiteral = 8 * √π / x ^ 3 * besselK 2 x
  ```
- **Sharp amended statement (`TripleIntegral.lean`)**:
  Renaming the first dummy integration variable to $w$ (`Papers.arxiv_2606_26415.bickleyTripleIntegral`), `Papers.arxiv_2606_26415.bickleyTripleIntegral_eq_besselK_two` proves under standard Lean axioms that for all $x > 0$,
  $$\int_0^\infty \int_0^\infty \int_0^\infty e^{-\frac{x^2}{4}(w^2 + y + z)} \cdot e^{-(y + z)^{-1}}\, dw\, dy\, dz = \frac{8\sqrt{\pi}}{x^3}\, K_2(x).$$

---

### 2. Corollary 1, Eq. (15) (`sn-article.tex`, line 303): Denominator of $Q_3(x)$ Written as $2$ Instead of $4$

- **Compiled source text (`arXiv:2606.26415v1`, `sn-article.tex`, lines 292–303)**:
  Eq. (15) (lines 294–299) states
  $$Ki_3(x) = \frac{\pi(1 + x^2)}{4} + \frac{x}{2} K_0(x) - \frac{x^2}{2} K_1(x) - \frac{\pi x(1 + x^2)}{4}\bigl[K_0(x)\mathbf{L}_{-1}(x) + K_1(x)\mathbf{L}_0(x)\bigr] = P_3(x) K_1(x) + R_3(x) K_0(x) + Q_3(x) A(x) + C_3(x),$$
  followed on line 303 by:
  $$\text{where } P_3(x) = -\frac{x^2}{2};\; R_3(x) = \frac{x}{2};\; Q_3(x) = -\frac{\pi x(1 + x^2)}{2};\; C_3(x) = \frac{\pi(1 + x^2)}{4}.$$
- **Note**:
  The explicit closed form in Eq. (15) (line 297) is exact (with denominator $4$ on the $A(x)$ coefficient), whereas line 303 writes denominator $2$ in $Q_3(x) = -\frac{\pi x(1 + x^2)}{2}$. Because $K_0(x), K_1(x), \mathbf{L}_{-1}(x), \mathbf{L}_0(x) > 0$ for every $x > 0$, we have $A(x) > 0$ on $(0, \infty)$, so substituting $Q_3^{\mathrm{lit}}(x) = -\frac{\pi x(1 + x^2)}{2}$ into Eq. (15) differs from $Ki_3(x)$ by $-\frac{\pi x(1 + x^2)}{4} A(x) < 0$ for every $x > 0$.
- **Lean counterexample on genuine positive domain (`LinearSystem.lean`)**:
  `Papers.arxiv_2606_26415.bickleyNaylor_three_ne_literal_Q3` (for all $x > 0$) and `Papers.arxiv_2606_26415.bickleyNaylor_three_ne_literal_Q3_at_one` (at $x = 1 > 0$) prove that `Papers.arxiv_2606_26415.bickleyPolyQ3Literal` ($-\frac{\pi x(1 + x^2)}{2}$) violates the polynomial identity in Eq. (15).
- **Sharp amended statement (`LinearSystem.lean`)**:
  `Papers.arxiv_2606_26415.bickleyNaylor_three` proves the explicit closed form of Eq. (15) verbatim, and `Papers.arxiv_2606_26415.bickleyNaylor_three_eq_poly` proves the polynomial form with `Papers.arxiv_2606_26415.bickleyPolyQ3` defined as $Q_3(x) = -\frac{\pi x(1 + x^2)}{4}$ matching line 297 (and independently recovered from the three-term recurrence in `Papers.arxiv_2606_26415.bickleyCoeffQ_three`).

---

### 3. Corollary 1, Eq. (16) (`sn-article.tex`, line 316): Factor $\pi$ Written Instead of $x$ in $P_4(x)$

- **Compiled source text (`arXiv:2606.26415v1`, `sn-article.tex`, lines 307–316)**:
  Eq. (16) (lines 309–313) states
  $$Ki_4(x) = -\frac{\pi x(3 + x^2)}{12} - \frac{x^2}{6} K_0(x) + \frac{x(4 + x^2)}{6} K_1(x) + \frac{\pi x^2(3 + x^2)}{12}\bigl[K_0(x)\mathbf{L}_{-1}(x) + K_1(x)\mathbf{L}_0(x)\bigr] = P_4(x) K_1(x) + R_4(x) K_0(x) + Q_4(x) A(x) + C_4(x),$$
  followed on line 316 by:
  $$\text{where } P_4(x) = \frac{\pi(4 + x^2)}{6};\; Q_4(x) = \frac{\pi x^2(3 + x^2)}{12};\; R_4(x) = -\frac{x^2}{6};\; C_4(x) = -\frac{\pi x(3 + x^2)}{12}.$$
- **Note**:
  The explicit closed form in Eq. (16) (line 310) is exact (with coefficient $\frac{x(4 + x^2)}{6}$ on $K_1(x)$), whereas line 316 writes $\pi$ in place of $x$ in $P_4(x) = \frac{\pi(4 + x^2)}{6}$. Since $K_1(x) > 0$ and $4 + x^2 > 0$ for all $x > 0$, substituting $P_4^{\mathrm{lit}}(x) = \frac{\pi(4 + x^2)}{6}$ into Eq. (16) differs from $Ki_4(x)$ by $\frac{(\pi - x)(4 + x^2)}{6} K_1(x) \neq 0$ for every $x \in (0, \infty) \setminus \{\pi\}$.
- **Lean counterexample on genuine positive domain (`LinearSystem.lean`)**:
  `Papers.arxiv_2606_26415.bickleyNaylor_four_ne_literal_P4` (for all $x > 0$ with $x \neq \pi$) and `Papers.arxiv_2606_26415.bickleyNaylor_four_ne_literal_P4_at_one` (at $x = 1 > 0$) prove that `Papers.arxiv_2606_26415.bickleyPolyP4Literal` ($\frac{\pi(4 + x^2)}{6}$) violates the polynomial identity in Eq. (16).
- **Sharp amended statement (`LinearSystem.lean`)**:
  `Papers.arxiv_2606_26415.bickleyNaylor_four` proves the explicit closed form of Eq. (16) verbatim, and `Papers.arxiv_2606_26415.bickleyNaylor_four_eq_poly` proves the polynomial form with `Papers.arxiv_2606_26415.bickleyPolyP4` defined as $P_4(x) = \frac{x(4 + x^2)}{6}$ matching line 310 (and independently recovered from the three-term recurrence in `Papers.arxiv_2606_26415.bickleyCoeffP_four`).

---

### 4. Proof of Theorem 2 (`sn-article.tex`, line 348): Inline Omission of $x$ Before $Ki_{n-2}$ in Recurrence

- **Compiled source text (`arXiv:2606.26415v1`, `sn-article.tex`, lines 347–349)**:
  Step 1 lists base memberships $Ki_0 = K_0 \in \mathbb{M}, Ki_1 \in \mathbb{M}$, and Step 2 writes: *"From the recurrence relation $n Ki_{n+1} = -x Ki_n + (n - 1) Ki_{n-1} + Ki_{n-2}$, and the fact that $\mathbb{M}$ is a $\mathbb{R}[x]$-module, we derive $x Ki_n, Ki_{n-1}, x Ki_{n-2} \in \mathbb{M}$."*
- **Note**:
  In restating Eq. (3) (line 106), the factor $x$ in front of $Ki_{n-2}$ is omitted in the inline equation (though immediately used in the next clause $x Ki_{n-2} \in \mathbb{M}$). At $n = 2$, $2 Ki_3(x) - (-x Ki_2(x) + Ki_1(x) + Ki_0(x)) = (x - 1) K_0(x) \neq 0$ for all $x \in (0, \infty) \setminus \{1\}$. In addition, because the three-term recurrence starts at $n \ge 2$ (determining $Ki_3$ from $Ki_0, Ki_1, Ki_2$), the three-step strong induction also uses $Ki_2 \in \mathbb{M}$ established just prior in Corollary 1 (Eq. (14) and Eq. (17), line 322).
- **Lean counterexample on genuine positive domain (`PosRealModule.lean`)**:
  `Papers.arxiv_2606_26415.two_mul_bickleyNaylor_three_ne_missing_x` (for $x > 0, x \neq 1$), `Papers.arxiv_2606_26415.two_mul_bickleyNaylor_three_two_ne_missing_x` (at $x = 2 > 0$), and the $\mathbb{R}[X]$-module inequality `Papers.arxiv_2606_26415.two_smul_bickleyNaylorElem_three_ne_missing_x`.
- **Sharp amended statement (`PosRealModule.lean`, `FiniteGeneration.lean`)**:
  `Papers.arxiv_2606_26415.natCast_smul_bickleyNaylorElem_succ` proves the exact $\mathbb{R}[X]$-module recurrence $(n : \mathbb{R}) \cdot Ki_{n+1} = -X \cdot Ki_n + (n - 1) \cdot Ki_{n-1} + X \cdot Ki_{n-2}$ for $n \ge 2$, and `Papers.arxiv_2606_26415.bickleyNaylorElem_mem_besselStruveModule` / `Papers.arxiv_2606_26415.range_bickleyNaylorElem_subset_besselStruveModule` prove Theorem 2 unconditionally from $Ki_0, Ki_1, Ki_2 \in \mathbb{M}$.

## Source & Attribution

- **Title**: *A Finitely Generated Module Representation of the Bickley-Naylor Functions*
- **Authors**: Anthony A. Ruffa and Bourama Toni
- **Source**: [https://arxiv.org/abs/2606.26415v1](https://arxiv.org/abs/2606.26415v1) (`arXiv:2606.26415v1`, 2026-06-24; staged LaTeX source `sn-article.tex`)
- **Copyright**: Copyright © 2026 Anthony A. Ruffa and Bourama Toni, retained under the Creative Commons Attribution 4.0 International license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) and full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original preprint is provided "as-is" without warranties or conditions of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2606_26415/` (and `Papers/arxiv_2606_26415.lean`) together with `README.md` constitute an AI-generated formalization adapted from `arXiv:2606.26415v1`, translating the paper's mathematical definitions, identities, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

- **Unconditional verification under standard Lean axioms**: Every result in the paper — including the cited modified Bessel–Struve representation of $Ki_1(x)$ (Lemma 1, Eq. (5)) and the three-dimensional exponential kernel integral evaluation (Lemma 2, Eq. (7), originally obtained in the paper via *Mathematica*) — is proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external pillar axioms/megatheorems, and zero open-conjecture hypotheses.
- **Special-function prerequisites**: Built over `Mathlib`, `TauCeti`, Macdonald's modified Bessel functions $K_\nu$ in `PaperLib.Analysis.SpecialFunctions.ModifiedBessel`, and the NIST DLMF §11.2–11.5 theory of modified Struve functions $\mathbf{L}_\nu$ in `PaperLib.Analysis.SpecialFunctions.ModifiedStruve` (power series, Poisson hyperbolic integrals, differentiation ladders, contiguous recurrences, inhomogeneous modified Struve ODE, and Bessel–Struve primitives of $K_0$).

## Section-to-Module Mapping

| Paper Section & Items (`sn-article.tex`, `arXiv:2606.26415v1`) | Lean Module | Key Declarations (in `namespace Papers.arxiv_2606_26415`) |
|:--- |:--- |:--- |
| **§1 Introduction** (lines 82–118): Eqs. (1)–(4), equivalent hyperbolic, secant–cosine, repeated-integral, and Cauchy $K_0$-integral formulas for $Ki_n(x)$, three-term recurrence (Eq. (3)), smoothness, and exponential decay | `Papers/arxiv_2606_26415/Defs.lean` | `bickleyNaylor`, `BickleyNaylorIntegrable`, `bickleyNaylorIntegrable_iff`, `bickleyNaylor_zero`, `bickleyNaylor_eq_trig_integral`, `bickleyNaylor_succ_eq_integral_Ioi`, `mul_bickleyNaylor_succ`, `bickleyNaylor_eq_cauchy_integral_besselK_zero`, `bickleyNaylor_le_sqrt_pi_div_two_mul_exp_neg`, `tendsto_pow_mul_bickleyNaylor_atTop` |
| **§1 Lemma 1 & Remark 1** (lines 119–144, Eqs. (5)–(6)): closed form of $Ki_1(x)$ via $K_0, K_1, \mathbf{L}_{-1}, \mathbf{L}_0$ and combined function $A(x)$ | `Papers/arxiv_2606_26415/LinearSystem.lean` | `besselStruveA`, `besselStruveA_pos`, `bickleyNaylor_one`, `bickleyNaylor_one_eq_trig_and_besselStruve`, `bickleyNaylor_one_eq_besselStruveA`, `bickleyNaylor_one_eq_poly` |
| **§2 A System of Equations — Part I** (lines 145–233): Lemma 2 (Eq. (7)), Eq. (9), multivariate power & trigonometric substitutions (Eqs. (10)–(11)), and Theorem 1 (Eq. (8)) | `Papers/arxiv_2606_26415/TripleIntegral.lean` | `bickleyTripleIntegral`, `integrable_bickleyTripleIntegrand`, `bickleyTripleIntegral_eq_besselK_two`, `bickleyTripleIntegral_eq_power_subst`, `bickleyTripleIntegral_eq_u1_integral`, `bickleyTripleIntegral_eq_trig_integral`, `sq_mul_bickleyNaylor_two_add` |
| **§2 A System of Equations — Part II** (lines 235–319): $3 \times 3$ matrix system (Eqs. (12)–(13), $\det = 12$) and Corollary 1 closed forms & polynomials for $Ki_2, Ki_3, Ki_4$ (Eqs. (14)–(16)) | `Papers/arxiv_2606_26415/LinearSystem.lean` | `bickleyNaylor_system_eqs`, `bickleySystemMatrix`, `det_bickleySystemMatrix`, `bickleySystemMatrix_mulVec_eq_besselStruveA`, `bickleyNaylor_two`, `bickleyNaylor_three`, `bickleyNaylor_four`, `bickleyNaylor_two_eq_poly`, `bickleyNaylor_three_eq_poly`, `bickleyNaylor_four_eq_poly` |
| **§2–§4 Finite-Generation Theorem & Module Structure** (lines 320–375): $\mathbb{R}[X]$-module of functions on $(0, \infty)$, Eq. (17), Theorem 2 (`Finite-Generation Theorem`, Eq. (18)), recursive polynomial coefficients, and strict inclusion $\{Ki_n \mid n \ge 0\} \subsetneq \mathbb{M}$ | `Papers/arxiv_2606_26415/PosRealModule.lean`, `Papers/arxiv_2606_26415/FiniteGeneration.lean` | `PosRealFunModule`, `besselStruveModule`, `fg_besselStruveModule`, `bickleyNaylorElem_mem_besselStruveModule`, `range_bickleyNaylorElem_subset_besselStruveModule`, `bickleyNaylor_eq_eval_bickleyCoeffs`, `genOne_notMem_span_bickleyNaylorElem`, `range_bickleyNaylorElem_ssubset_besselStruveModule`, `span_range_bickleyNaylorElem_lt_besselStruveModule` |
| **Umbrella export** | `Papers/arxiv_2606_26415.lean` | Re-exports all five modules above |
