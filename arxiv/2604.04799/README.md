# On a $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper (`arXiv:2604.04799v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cetin Hakimoglu-Brown, *"On a $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper"* (`arXiv:2604.04799v2`).

## Formalization Notes

The following minor typographical discrepancy in `main.tex` (`arXiv:2604.04799v2`) was noted during formalization and is paired with amended theorems and a verified counterexample under standard Lean axioms.

### 1. Prefactor $2^{-a}$ in Kummer's Summation Theorem (`main.tex`, Eq. (7), lines 124–131)

- **Printed statement** (`arXiv:2604.04799v2`, Section 1, Eq. (7), lines 124–131, citing Slater 1966, §1.7):
  $${}_2F_1\!\left(a, b; 1 + a - b \,\middle|\, -1\right) = 2^{-a}\,\frac{\Gamma(1 + a - b)\,\Gamma(1 + a/2)}{\Gamma(1 + a)\,\Gamma(1 + a/2 - b)}.$$
- **Note**: Kummer's summation theorem admits two standard forms related by Legendre's Gamma duplication formula $\Gamma(1 + a) = 2^a \pi^{-1/2} \Gamma(\tfrac{1}{2} + \tfrac{a}{2}) \Gamma(1 + \tfrac{a}{2})$:
  $${}_2F_1\!\left(a, b; 1 + a - b \,\middle|\, -1\right) = \frac{\Gamma(1 + a - b)\,\Gamma(1 + a/2)}{\Gamma(1 + a)\,\Gamma(1 + a/2 - b)} = 2^{-a}\,\frac{\Gamma(1 + a - b)\,\Gamma(1/2)}{\Gamma(\tfrac{1}{2} + a/2)\,\Gamma(1 + a/2 - b)}.$$
  Eq. (7) retains the factor $2^{-a}$ alongside the already duplicated ratio $\Gamma(1 + a/2) / \Gamma(1 + a)$. At $a = 2, b = 0$ (where $1 + a - b = 3 \notin \mathbb{Z}_{\le 0}$ and the series terminates at $n = 0$), ${}_2F_1(2, 0; 3 \mid -1) = 1$, while the printed right-hand side evaluates to $2^{-2} \cdot \frac{\Gamma(3)\Gamma(2)}{\Gamma(3)\Gamma(2)} = \frac{1}{4} \neq 1$. (Both valid classical forms are provided in `PaperLib.Analysis.SpecialFunctions.Hypergeometric.ClassicalValues` as `Real.ordinaryHypergeometric_kummer` and `Real.ordinaryHypergeometric_kummer_dupl`.)
- **Lean declarations** (`Papers/arxiv-2604.04799/BackgroundIdentities.lean`):
  - Repaired summation identities: `Papers.arxiv_2604_04799.kummer_summation_repaired` and
    `Papers.arxiv_2604_04799.kummer_summation_repaired_complex`
  - Verified counterexample at $a = 2, b = 0$: `Papers.arxiv_2604_04799.kummer_printed_formula_counterexample`

## Source & Attribution

- **Title**: *On a $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper*
- **Author(s)**: Cetin Hakimoglu-Brown
- **Copyright**: Copyright © 2026 Cetin Hakimoglu-Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04799 (`arXiv:2604.04799v2`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv-2604.04799/` live inside `namespace Papers.arxiv_2604_04799`, are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ordinaryHypergeometric` / `₂F₁`, `Real.Gamma`, `Complex.Gamma`, `ProbabilityTheory.beta`, `Complex.betaIntegral`, `TauCeti.Real.legendreK`, `ascPochhammer`), and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture hypotheses.

Every theorem and displayed mathematical equation in `main.tex` (`arXiv:2604.04799v2`) is formalized:

1. **Gosper's ${}_2F_1(1/4)$-identity (Section 3, Theorem 1, Eq. (13))**:
   - The paper's integral proof on the Beta-convergence window $b \in (1/2, 5/6)$ via Euler's transformation, Euler's integral representation, the rational substitution $t = 4u/(1+u)^2$, the cyclotomic factorization $(1-u)(1+u+u^2) = 1 - u^3$, the cubic substitution $v = u^3$, Euler's reflection formula for $\Delta = \mathrm{B}(5/6 - b, 2b - 1) - \mathrm{B}(7/6 - b, 2b - 1)$, Legendre duplication, and Gauss's Gamma triplication (`gosper_hypergeometric_quarter_of_mem_Ioo`).
   - Full complex analytic continuation (`theorem_gosper_complex`, `theorem_gosper_real`) across the open preconnected non-pole domain $\{b \in \mathbb{C} : \forall n \in \mathbb{N},\, (5/2 - 2b) + n \neq 0\}$, together with unconditional series convergence at $z = 1/4$.
2. **Degree-12 transformation and strange ${}_2F_1$-evaluation (Subsections 1.1 & 3.1, Eq. (11), Eq. (15))**:
   - Sequential quadratic transformations (`gosper_first_quadratic_transform`, `gosper_second_quadratic_transform`), Goursat's cubic transformation, the resulting degree-12 hypergeometric identity (`gosper_degree_twelve_transform`), specialization at $b = 5/8$ and $z = 1/4$ (`gosper_five_eighths_quarter`), and the motivating evaluation
     $${}_2F_1\!\left(\frac{7}{48}, \frac{31}{48}; \frac{9}{8} \,\middle|\, \left(\frac{172872}{185039}\right)^2\right) = \frac{185039^{7/24}\,\Gamma^3(1/8)\,\Gamma(5/8)}{672\,(1+\sqrt{2})\,3^{1/8}\,\pi^2}$$
     (`strange_hypergeometric_evaluation`).
3. **Section 4 evaluation (`conclusion_hypergeometric_neg_one_third`)**:
   - Evaluation of ${}_2F_1(1/2, 3/2; 13/6 \mid -1/3)$ via Pfaff's transformation, Gauss's lower-parameter contiguous relation, Campbell–Levrie's closed form (Eq. (12)), and Gosper's identity (Theorem 1) at $b = 2/3$.
4. **Section 2 special evaluations, Campbell–Levrie's closed form, Gosper's strange series, and Apagodu–Zeilberger's identity (Eq. (12), Subsection 2.1)**:
   - Cyclotomic Beta evaluation ${}_2F_1(1/2, 1/3; 5/6 \mid 1/4) = 2^{5/3}/3$ (`hypergeometric_half_one_third_five_sixths_quarter`) and Campbell–Levrie's closed form ${}_2F_1(1/2, 2/3; 1/6 \mid 1/4) = \frac{4}{3} 2^{1/3}$ (`campbell_levrie_hypergeometric_quarter`).
   - All four Joyce–Zucker algebraic values:
     - ${}_2F_1(1/8, 3/8; 1/2 \mid 2400/2401) = \frac{2}{3}\sqrt{7}$ (`joyce_zucker_2400_div_2401`)
     - ${}_2F_1(1/6, 1/3; 1/2 \mid 25/27) = \frac{3}{4}\sqrt{3}$ (`joyce_zucker_25_div_27`)
     - ${}_2F_1(1/6, 1/2; 2/3 \mid 125/128) = \frac{4}{3} 2^{1/6}$ (`joyce_zucker_125_div_128`)
     - ${}_2F_1(1/12, 5/12; 1/2 \mid 1323/1331) = \frac{3}{4} 11^{1/4}$ (`joyce_zucker_1323_div_1331`)
   - Apagodu–Zeilberger's terminating $z = 1/5$ identity (`apagodu_zeilberger_one_fifth`) and Gosper's strange series ${}_2F_1(1-a, b; b+2 \mid b/(a+b)) = (b+1)(a/(a+b))^a$ for $a, b > 0$ (`gosper_strange_series`).
5. **Classical hypergeometric, Gamma, Beta, and elliptic identities (Sections 1–3, over `ℝ` and `ℂ`)**:
   - Euler's Gamma and hypergeometric integrals (`gamma_euler_integral`, `gamma_euler_integral_complex`, `euler_integral_identity`, `euler_integral_identity_complex`), Beta–Gamma relations (`beta_integral_eq`, `beta_integral_eq_complex`, `beta_eq_gamma_div`, `beta_eq_gamma_div_complex`), Gauss's first and second summation theorems (`gauss_first_summation`, `gauss_first_summation_complex`, `gauss_second_summation`, `gauss_second_summation_complex`), Bailey's and Kummer's summation theorems (`bailey_summation`, `bailey_summation_complex`, `kummer_summation_repaired`, `kummer_summation_repaired_complex`; see `## Formalization Notes` regarding the printed $2^{-a}$ factor), Maclaurin expansions for $\arcsin$ and $\mathbf{K}$ (`arcsin_hypergeometric_expansion`, `elliptic_legendreK_hypergeometric_expansion`, `legendreK_integral_eq`), and the Zucker–Joyce transformation (`zucker_joyce_transform`, `zucker_joyce_transform_complex`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2604.04799.lean` | Top-level umbrella exporting all formalization modules |
| `Papers/arxiv-2604.04799/GosperIntegral.lean` | Section 3 integral and cyclotomic proof of Gosper's ${}_2F_1(1/4)$-identity on $b \in (1/2, 5/6)$ |
| `Papers/arxiv-2604.04799/GosperTheorem.lean` | Unconditional series convergence at $z = 1/4$ and complex/real analytic continuation of Theorem 1 |
| `Papers/arxiv-2604.04799/StrangeEvaluation.lean` | Subsections 1.1 & 3.1 quadratic/cubic/degree-12 transformations and headline evaluation at $(172872/185039)^2$ |
| `Papers/arxiv-2604.04799/ConclusionEvaluation.lean` | Joyce–Zucker values (`125/128`, `25/27`), Campbell–Levrie's closed form, and Section 4 evaluation at $-1/3$ |
| `Papers/arxiv-2604.04799/JoyceZuckerWronskian.lean` | Joyce–Zucker evaluation at `2400/2401` and Abel's Wronskian identity for ${}_2F_1(a, 1 - a; 1; x)$ |
| `Papers/arxiv-2604.04799/JoyceZuckerExtra.lean` | Joyce–Zucker evaluation at `1323/1331` via degree-6 modular transformation and Wronskian comparison |
| `Papers/arxiv-2604.04799/ApagoduZeilberger.lean` | Wilf–Zeilberger telescoping proof of Apagodu–Zeilberger's terminating ${}_2F_1(1/5)$ identity |
| `Papers/arxiv-2604.04799/BackgroundIdentities.lean` | Classical Gamma/Beta/hypergeometric/elliptic identities (`ℝ` and `ℂ`) and Gosper's strange series |

See `## Formalization Notes` for the minor statement discrepancy in Eq. (7) noted during formalization (accompanied by a verified counterexample).
