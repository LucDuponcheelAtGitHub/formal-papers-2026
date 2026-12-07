# On a Diophantine Equation with Jacobsthal and Fibonacci Numbers (`arXiv:2607.20763v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daeyeoul Kim, Zekiye Pinar Cihan, Zeynep Demirkol Ozkaya, and Ilker Inam, *"On a Diophantine Equation with Jacobsthal and Fibonacci Numbers"* (`arXiv:2607.20763v1`, DOI: `10.15672/hujms.1823402`, compiled source `Hjms-arxiv.tex`), establishing that $(k, l, m, n) = (5, 7, 8, 12)$ is the unique positive-integer solution to

$$F_k F_l F_m = J_n$$

for $2 < k < l < m$, together with the complete classification of all positive-integer solutions $(k, l, m, n) \ge 1$.

## Formalization Notes

Formalization notes for Daeyeoul Kim, Zekiye Pinar Cihan, Zeynep Demirkol Ozkaya, and Ilker Inam, *"On a Diophantine Equation with Jacobsthal and Fibonacci Numbers"* (`arXiv:2607.20763v1`, DOI: `10.15672/hujms.1823402`, compiled source `Hjms-arxiv.tex`).

Theorem 2.1, Lemma 3.2, Lemma 3.3, Lemma 4.1, and Lemma 4.2 hold as stated. The discrepancies recorded below comprise typographical omissions in Section 3's height and Matveev linear-form definitions (`Hjms-arxiv.tex`, line 105) and intermediate algebraic, numerical, and sign discrepancies in Section 4 (`Hjms-arxiv.tex`, lines 105, 108–109). Every Lean counterexample below compiles strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without invoking `PaperLib.NumberField.matveev_linearForm_log`.

---

### 1. Section 3 Height Definitions (Eq. (3.1) and Rational Height, `Hjms-arxiv.tex`, line 105)

- **Printed text**:
  1. Equation `(3.1)` defines the logarithmic height of an algebraic number $\alpha$ of degree $d$ with minimal polynomial leading coefficient $c_0 > 0$ and conjugates $\alpha^{(i)}$ by
     $$h(\alpha) := \frac{1}{d}\Big(\log c_0 + \sum_{i=1}^{d}\log(\max\{\alpha^{(i)}, 1\})\Big).$$
  2. Immediately afterward, for rational $\alpha = p/q$ with $\gcd(p, q) = 1$ and $q \ne 0$, the text writes
     $$h(\alpha) = \log\max\{|p|, q\}.$$
- **Discrepancy & repair**:
  1. Equation `(3.1)` omits absolute-value bars $|\cdot|$ around the conjugates $\alpha^{(i)}$ (yielding $0$ instead of $\log 2$ at $\alpha = -2$, and undefined order comparisons for non-real conjugates).
  2. The rational height specialization omits $|\cdot|$ around $q$ (yielding $0$ instead of $\log 2$ at $p = 1, q = -2$).
  - **Formalization**: The formalization uses Mathlib's `NumberField.absLogHeight₁` and TauCeti's `Rat.mulHeight₁_intCast_div_*` in [`Preliminaries.lean`](Papers/arxiv_2607_20763/Preliminaries.lean).
- **Lean witnesses** ([`MainTheorem.lean`](Papers/arxiv_2607_20763/MainTheorem.lean)):
  - `Papers.arxiv_2607_20763.erratum_height_missing_abs_conjugate`: proves $(1)^{-1}(\log 1 + \log\max\{-2, 1\}) = 0 \ne \mathrm{absLogHeight}_1(-2) = \log 2$.
  - `Papers.arxiv_2607_20763.erratum_rat_height_missing_abs_denom`: proves $\gcd(1, -2) = 1$, $-2 \ne 0$, and $\log\max\{|1|, -2\} = 0 \ne \mathrm{absLogHeight}_1(1/(-2)) = \log 2$.

---

### 2. Theorem 3.1 Missing `- 1` in $\Lambda$ (`Hjms-arxiv.tex`, line 105)

- **Printed text**: Theorem 3.1 defines $\Lambda := \alpha_1^{b_1}\cdots\alpha_t^{b_t}$ and asserts
  $$\log |\Lambda| > -1.4 \times 30^{t+3} \times t^{4.5} \times D^2(1 + \log D)(1 + \log B) A_1 \cdots A_t.$$
- **Discrepancy & repair**: The definition of $\Lambda$ omits `- 1` (it should read $\Lambda := \alpha_1^{b_1}\cdots\alpha_t^{b_t} - 1$). Without `- 1`, taking $t = 1$, $\mathbb{K} = \mathbb{Q}$ ($D = 1$), $\alpha_1 = 2$, $b_1 = -10^{10}$, $B = 10^{10}$, and $A_1 = 2 \ge \max\{D h(2), |\log 2|, 0.16\}$ yields $\log|\Lambda| = -10^{10}\log 2 < -6.93 \times 10^9$, violating Matveev's lower bound ($> -5.7 \times 10^7$).
  - **Formalization**: [`MatveevBounds.lean`](Papers/arxiv_2607_20763/MatveevBounds.lean) invokes the pre-registered allowlisted theorem `PaperLib.NumberField.matveev_linearForm_log` (`PaperLib.NumberTheory.DiophantineApproximation.Matveev`) via `PaperLib.Real.mul_log_sub_log_lt_of_matveev` (`PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`), which defines $\Lambda$ via `PaperLib.Real.mulLinearFormSubOne` (with `- 1`).
- **Lean witness** ([`MainTheorem.lean`](Papers/arxiv_2607_20763/MainTheorem.lean)): `Papers.arxiv_2607_20763.erratum_matveev_missing_sub_one`.

---

### 3. Fibonacci Characteristic Polynomial Sign (`Hjms-arxiv.tex`, line 105)

- **Printed text**: Section 4 writes the Fibonacci characteristic polynomial as $\Psi(X) = X^2 - X + 1 = 0$, followed by its roots $\{\alpha, \beta\} = \{\frac{1+\sqrt{5}}{2}, \frac{1-\sqrt{5}}{2}\}$.
- **Discrepancy & repair**: The true characteristic polynomial is $X^2 - X - 1$. Since the roots $\alpha, \beta$ and splitting field $\mathbb{K} = \mathbb{Q}(\sqrt{5})$ are unaffected, downstream arguments remain valid.
- **Lean witness** ([`FiniteCheck.lean`](Papers/arxiv_2607_20763/FiniteCheck.lean)): `Papers.arxiv_2607_20763.goldenRatio_not_root_charPoly_typo` proves $\varphi^2 - \varphi + 1 \ne 0$.

---

### 4. Step 2 Height Typo and Step 3 Matveev Prefactor (`Hjms-arxiv.tex`, lines 108–109)

- **Printed text**:
  1. In Step 2 (line 108), $h(3F_k / 5)$ is bounded by $\log(3) + \log(5) + (k - l)\log \alpha$, then $\le \log(15) + k \log \alpha$.
  2. In Step 3 (line 109), the text sets $A_1'' = 1.39$, $A_2'' = 0.49$, and $A_3'' = 4.25 \times 10^{24}(1 + \log(3m))^2$, then substitutes $4.23 \times 10^{24}$ inside Matveev's product and concludes $\log |\Lambda_3| > -2.794 \times 10^{36}(1 + \log(3m))^3$.
- **Discrepancy & repair**:
  1. From $F_k \le \alpha^{k-1}$ ($k \ge 1$), the exponent is $(k - 1)\log \alpha$, not $(k - l)\log \alpha$ (which underestimates $h(3F_k/5)$ whenever $l > k$ with sufficiently large $l$, e.g. $k = 5, l = 10$; proved sharply in `two_mul_absLogHeight₁_three_fib_div_five` in [`Preliminaries.lean`](Papers/arxiv_2607_20763/Preliminaries.lean)). The subsequent bound $\log(15) + k\log\alpha$ holds.
  2. Evaluating Matveev's prefactor with $A_1'' = 1.39$, $A_2'' = 0.49$, and $A_3'' = 4.25 \times 10^{24}(1 + \log(3m))^2$ yields a coefficient strictly larger than $2.8 \times 10^{36}$ (not $< 2.794 \times 10^{36}$). Replacing $A_1'', A_2''$ by the admissible sharper bounds $A_1'' = 1.3863$ ($> 2\log 2$) and $A_2'' = 0.4813$ ($> \log \varphi$) yields $< 2.794 \times 10^{36}$ and establishes $m \log \varphi < 2.8 \times 10^{36}(1 + \log(3m))^3$ (`stepThree_fib_index_bound` in [`MatveevBounds.lean`](Papers/arxiv_2607_20763/MatveevBounds.lean)).
- **Lean witnesses** ([`MainTheorem.lean`](Papers/arxiv_2607_20763/MainTheorem.lean)):
  - `Papers.arxiv_2607_20763.erratum_stepTwo_height_exponent_typo`: proves $1 \le 5 < 10$ and $\log 3 + \log 5 + (5 - 10)\log \varphi < h(3F_5/5)$.
  - `Papers.arxiv_2607_20763.erratum_stepThree_matveev_coeff_gt`: proves $2.8 \times 10^{36} < 1.4 \cdot 30^6 \cdot 3^{4.5} \cdot 4(1 + \log 2)(1.39 \cdot 0.49 \cdot 4.25 \times 10^{24})$.

---

### 5. Step 1 Linear-Form Displays, Lemma 3.2 Bound, $M_1 = 6.13 \times 10^{43}$, and $\varepsilon_1$ (`Hjms-arxiv.tex`, line 109)

- **Printed text**:
  1. For $\Gamma_1 := n\log 2 - (k + l + m)\log\alpha + \log(5\sqrt{5}/3)$:
     - If $\Gamma_1 > 0$, prints $0 < \Gamma_1 \le 1 - e^{\Gamma_1} = |e^{\Gamma_1} - 1| = |\Lambda_1| < 10.73\,\alpha^{-2k}$.
     - If $\Gamma_1 < 0$, prints $e^{\Gamma_1} - 1 = |e^{\Gamma_1} - 1| = |\Lambda_1| < 1/2$ and $0 < |\Gamma_1| < e^{|\Gamma_1|} - 1 < 1/2$.
     - Combines both cases as $0 < |\Gamma_1| < 2|e^{\Gamma_1} - 1| < 1.5 \cdot 10.73\,\alpha^{-2k}$.
  2. From $3m < 2^3 \cdot (17.46 \times 10^{36})(\log 3m)^3$, applies Lemma 3.2 and asserts $m < 2.94 \times 10^{43}$.
  3. Sets $M = 6.13 \times 10^{43}$ and evaluates Lemma 3.3 at $p_{92}/q_{92}$ ($0$-based `p91`/`q91`, with $q_{91} = 76717122954194627742532516113798302944300109$), claiming $q_{91} > 6M$ and $\varepsilon = 0.284374 > 0$.
- **Discrepancy & repair**:
  1. In the $\Gamma_1$ displays: (a) for $\Gamma_1 > 0$ (which holds on $(5, 7, 8, 12)$), $1 - e^{\Gamma_1} < 0 < \Gamma_1$ (the true inequality uses $e^{\Gamma_1} - 1$); (b) for $\Gamma_1 < 0$, $e^{\Gamma_1} - 1 < 0 \ne |e^{\Gamma_1} - 1|$, $|\Lambda_1| < 1/2$ is unverified for $k \le 3$, and $|e^{\Gamma_1} - 1| < 1/2$ does not imply $e^{|\Gamma_1|} - 1 < 1/2$ or $|\Gamma_1| < 1/2$ (false e.g. at $\Gamma_1 = \log(3/5)$); (c) $|e^{\Gamma_1} - 1| < 10.73\,\alpha^{-2k}$ does not imply $2|e^{\Gamma_1} - 1| < 1.5 \cdot 10.73\,\alpha^{-2k}$ (e.g. at $k = 5$, $\Gamma_1 = \log(1 + 9\varphi^{-10})$).
  2. Applying Lemma 3.2 ($l = 3$) to $H = 2^3 \cdot (17.46 \times 10^{36}) = 1.3968 \times 10^{38}$ yields $3m < 2^3 H (\log H)^3$, i.e. $m < 2.53 \times 10^{44}$, strictly larger than $2.94 \times 10^{43}$ (the printed $2.94 \times 10^{43} \approx \frac{1}{3} \cdot 2^3(17.46 \times 10^{36})(\log(17.46 \times 10^{36}))^3$ omits $2^3$ inside $H$).
  3. With $M = 6.13 \times 10^{43}$, $q_{91} > 6M$ fails ($6M = 3.678 \times 10^{44} > q_{91}$) and $\varepsilon = \|\mu_1 q_{91}\| - M \|\tau q_{91}\| < 0.2$ (whereas $0.284374 \approx \|\mu_1 q_{91}\|$ omits $-M \|\tau q_{91}\|$).
  - **Formalization**: [`Reduction.lean`](Papers/arxiv_2607_20763/Reduction.lean) proves $|\Gamma_1| < 1.5 |e^{\Gamma_1} - 1|$ cleanly whenever $|e^{\Gamma_1} - 1| < 1/3$ ($4 \le k$, handling $k \le 3$ directly), and derives $M_1 = 1.2351 \times 10^{43}$ directly from Lemma 4.2 ($m < 5.93 \times 10^{42}$) and Lemma 4.1 (`linearFormOne_pos_and_lt`, `stepOne_eps_gt`, `reduced_k_le_of_le`), yielding $6M_1 < q_{91}$, $\varepsilon_1 > 0.26$, and $k \le 110$.
- **Lean witnesses** ([`MainTheorem.lean`](Papers/arxiv_2607_20763/MainTheorem.lean)):
  - `Papers.arxiv_2607_20763.erratum_stepOne_gammaOne_main_gt`
  - `Papers.arxiv_2607_20763.erratum_stepOne_exp_abs_half`
  - `Papers.arxiv_2607_20763.erratum_stepOne_two_mul_abs_lambdaOne_gt`
  - `Papers.arxiv_2607_20763.erratum_stepOne_guzman_bound_gt`
  - `Papers.arxiv_2607_20763.erratum_stepOne_six_mul_paper_M_gt_q91`: `q91 < 6 * (613 * 10 ^ 41)`.
  - `Papers.arxiv_2607_20763.erratum_stepOne_paper_eps_lt`: `dujellaPethoEps (613 * 10 ^ 41) tau muOne q91 < 0.2`.

---

### 6. Step 2 $\Gamma_2$ Bound, Dropped $l$, and Negative $\varepsilon_2$ at $k \in \{9, 55, 98, 99\}$ (`Hjms-arxiv.tex`, line 109)

- **Printed text**:
  1. For $\Gamma_2 < 0$ with $|\Lambda_2| < 1/2$ and $|\Lambda_2| < 3.84\,\alpha^{-2l}$, writes $0 < |\Lambda_2| < e^{|\Gamma_2|} - 1 = e^{|\Gamma_2|}|\Lambda_2| < 3.84\,\alpha^{-2l}$, and then divides $|\Gamma_2| < 5.76\,\alpha^{-2l}$ by $\log\alpha$ to write $0 < |n\tau - m + \mu| < 11.97\,\alpha^{-2l}$.
  2. For $k \le 110$ and $M = 8.24 \times 10^{42}$, evaluates Dujella–Pethő at $p_{92}/q_{92}$ ($0$-based `q91`) and states $\varepsilon = 0.00120395 > 0$, concluding $l \le 114$.
- **Discrepancy & repair**:
  1. While $0 < |\Lambda_2| < e^{|\Gamma_2|} - 1$ holds for $\Gamma_2 < 0$, the next inequality $e^{|\Gamma_2|}|\Lambda_2| < 3.84\,\alpha^{-2l}$ fails whenever $e^{-|\Gamma_2|} \cdot 3.84\,\alpha^{-2l} \le |\Lambda_2| < 3.84\,\alpha^{-2l}$ because $e^{|\Gamma_2|} > 1$ (witnessed at $l = 3$, $g = \log(1 - 3.8\,\varphi^{-6})$). Moreover, the display $0 < |n\tau - m + \mu| < 11.97\,\alpha^{-2l}$ drops $l$ from $l + m$ and fails on $(5, 7, 8, 12)$.
  2. At `q91` with $M_2 = 8.24 \times 10^{42}$, $\varepsilon > 0.0012$ holds for 106 values of $k \in [1, 110]$ (`stepTwo_eps_gt_q91`), but $\varepsilon < 0$ at $k \in \{9, 55, 98, 99\}$.
  - **Formalization**: `linearFormTwo_pos_and_lt` retains $l + m$ (`12.63 * φ^(-(2*l))` via `abs_lt_one_point_five_mul_of_abs_exp_sub_one_lt` for $3 \le l \le m$) and `reduced_l_le_of_le` switches to `q92` (1-based $q_{93}$, giving $\varepsilon > 0.17$, `stepTwo_eps_gt_q92`) for $k \in \{9, 55, 98, 99\}$, proving $l \le 114$ across all $1 \le k \le 110$.
- **Lean witnesses** ([`MainTheorem.lean`](Papers/arxiv_2607_20763/MainTheorem.lean)):
  - `Papers.arxiv_2607_20763.erratum_stepTwo_exp_abs_gt`
  - `Papers.arxiv_2607_20763.erratum_stepTwo_dropped_l_main`
  - `Papers.arxiv_2607_20763.erratum_stepTwo_k9_eps_neg`: `dujellaPethoEps (824 * 10 ^ 40) tau (muTwo 9) q91 < 0`.

---

### 7. Step 3 $\Gamma_3$ Sign Assumption, $M_3 = 2.04107 \times 10^{43}$, and Negative $\varepsilon_3$ at `q92` (`Hjms-arxiv.tex`, line 109)

- **Printed text**:
  1. For $\Gamma_3 := n\log 2 - m\log\alpha + \log(\frac{\sqrt{5}}{3 F_k F_l})$, asserts $0 < \Gamma_3 \le e^{\Gamma_3} - 1 = |1 - e^{\Gamma_3}| = |\Lambda_3| < 1.125\,\alpha^{-m}$ without treating $\Gamma_3 < 0$.
  2. For $k \le 110$ and $l \le 114$, writes $(110 + 114 + 5.93 \times 10^{42})\frac{\log \alpha}{\log 2} - 0.08 \le 2.04107 \times 10^{43}$ and evaluates Lemma 3.3 at $p_{93}/q_{93}$ ($0$-based `p92`/`q92`, with $q_{92} = 464653241314711922144310025276040504720880720$), stating $\varepsilon = 0.0000751663 > 0$ and concluding $m \le 236$.
- **Discrepancy & repair**:
  1. On both $(5, 7, 8, 12)$ and $(1, 1, 4, 3)$, $\Gamma_3 < 0$, giving a counterexample to the blanket assertion $0 < \Gamma_3$.
  2. $(110 + 114 + 5.93 \times 10^{42})\frac{\log \varphi}{\log 2} - 0.08 < 4.12 \times 10^{42}$ (the printed $2.04107 \times 10^{43}$ uses the inflated bound $2.94 \times 10^{43}$ from Step 1), and at `q92`, $\varepsilon < 0$ on multiple pairs $(k, l)$ with $1 \le k \le l \le 114$—both under $M = 2.04107 \times 10^{43}$ (e.g. $(1, 42)$) and under $M_3 = 4.12 \times 10^{42}$ (e.g. $(1, 81)$).
  - **Formalization**: [`Reduction.lean`](Papers/arxiv_2607_20763/Reduction.lean) bounds $|\Gamma_3|$ for both signs of $\Gamma_3$ (`linearFormThree_pos_and_lt`) and pairs $M_3 = 4.12 \times 10^{42}$ with `q93` (1-based $q_{94}$, $\varepsilon > 0.00019$, `stepThree_eps_gt_q93`) outside six exceptional pairs $\{(7, 109), (27, 55), (29, 31), (30, 39), (42, 106), (75, 108)\}$, on which `q92` gives $\varepsilon > 0.035$ (`stepThree_eps_gt_q92`), proving $m \le 236$ (`reduced_m_le_of_le`).
- **Lean witnesses** ([`MainTheorem.lean`](Papers/arxiv_2607_20763/MainTheorem.lean)):
  - `Papers.arxiv_2607_20763.erratum_stepThree_gammaThree_main_neg`
  - `Papers.arxiv_2607_20763.erratum_stepThree_paper_M_k1_l42_eps_neg`: `dujellaPethoEps (204107 * 10 ^ 38) tau (muThree 1 42) q92 < 0`.
  - `Papers.arxiv_2607_20763.erratum_stepThree_k1_l81_eps_neg`: `dujellaPethoEps (412 * 10 ^ 40) tau (muThree 1 81) q92 < 0`.

---

### 8. Reversed Inequality Signs in Dujella–Pethő Conclusions (`Hjms-arxiv.tex`, line 109)

- **Printed text**: After applying Lemma 3.3, each of the three steps prints a reversed inequality sign: $2k \ge \frac{\log(\dots)}{\log \alpha}$, $2l \ge \frac{\log(\dots)}{\log \alpha}$, and $m \ge \frac{\log((3.51)q/\varepsilon)}{\log \alpha} \ge 236.073$.
- **Discrepancy & repair**: Lemma 3.3 rules out solutions with $w \ge \frac{\log(Aq/\varepsilon)}{\log B}$, forcing the strict opposite inequalities $2k < \dots$, $2l < \dots$, and $m < 236.073$, from which $k \le 110$, $l \le 114$, and $m \le 236$ follow (formalized directly in [`Reduction.lean`](Papers/arxiv_2607_20763/Reduction.lean)).
- **Lean witness** ([`MainTheorem.lean`](Papers/arxiv_2607_20763/MainTheorem.lean)): `Papers.arxiv_2607_20763.erratum_dujellaPetho_reversed_signs` verifies on $(5, 7, 8, 12)$ ($2 < 5 < 7 < 8$) that $2k$, $2l$, and $m$ are strictly below all printed lower bounds.

## Source & Attribution

- **Title**: *On a Diophantine Equation with Jacobsthal and Fibonacci Numbers*
- **Author(s)**: Daeyeoul Kim, Zekiye Pinar Cihan, Zeynep Demirkol Ozkaya, Ilker Inam
- **Copyright**: Copyright © 2026 Daeyeoul Kim, Zekiye Pinar Cihan, Zeynep Demirkol Ozkaya, Ilker Inam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20763 (`arXiv:2607.20763v1`); DOI: https://doi.org/10.15672/hujms.1823402; Published (math.NT, DOI 10.15672/hujms.1823402)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

All compiled mathematical statements and Section 4 reduction arguments in `Hjms-arxiv.tex` are formalized inside `namespace Papers.arxiv_2607_20763` with zero `sorry`s on top of canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Nat.fib`, `Nat.jacobsthal`, `Real.goldenRatio`, `Real.goldenConj`, `IntermediateField.adjoin ℚ {Real.goldenRatio}`, `NumberField.absLogHeight₁`, `dujellaPethoEps`).

- **Standard-Lean-axiom components**: All foundational preliminaries, Binet/growth/height bounds, Guzmán Sánchez–Luca elimination (`guzmanSanchezLuca_bound`), Dujella–Pethő lemma (`dujellaPetho_convergent_bound`), certified logarithm and convergent bounds (`LogBounds.lean`), finite search up to $m \le 236$ (`FiniteCheck.lean`), $\Lambda_i$ Binet bounds and nonvanishing (`abs_lambda*`, `lambda*_ne_zero`), reduced linear-form and $\varepsilon$ bounds (`linearForm*_pos_and_lt`, `step*_eps_gt*`), concrete solution witnesses (`isFibProdJacobsthal_5_7_8_12`, `fib_five_mul_fib_seven_mul_fib_eight_eq_jacobsthal_twelve`), and all Sections 3–4 formalization notes counterexamples (`goldenRatio_not_root_charPoly_typo` and `erratum_*`) use strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) or fewer.
- **Section 3–4 formalization notes & repairs**: Typographical omissions in the printed height definitions (`Eq. (3.1)` and $h(p/q)$) and Theorem 3.1 (missing `- 1` in $\Lambda$), as well as intermediate displayed bounds, continued-fraction convergent choices, and reversed inequality signs in Section 4 of `Hjms-arxiv.tex`, are amended in the formalization while leaving Theorem 2.1, Lemma 3.2, Lemma 3.3, Lemma 4.1, and Lemma 4.2 intact; see [Formalization Notes](#formalization-notes) for details and verified counterexamples.

## Module Map & Paper Correspondence

Modules directory: [`Papers/arxiv_2607_20763/`](Papers/arxiv_2607_20763/) (`Papers.arxiv_2607_20763.*`).

| Module | Key Declarations | Source Correspondence (`Hjms-arxiv.tex`) |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2607_20763/Preliminaries.lean) | `fib_eq_binet`, `jacobsthal_eq_closed_form`, `IsFibProdJacobsthal`, `goldenRatio_zpow_sub_two_le_fib_cast`, `fib_cast_le_goldenRatio_zpow_sub_one`, `two_zpow_sub_two_le_jacobsthal_cast`, `jacobsthal_cast_le_two_zpow_sub_one`, `index_linear_bounds`, `index_lt_three_mul`, `guzmanSanchezLuca_bound`, `dujellaPetho_convergent_bound`, `goldenField`, `finrank_goldenField`, `two_mul_absLogHeight₁_*` | Eq. `(1.1)`, Eq. `(1.2)`, Eq. `(2.1)`, Eqs. `(3.1)`–`(3.4)` (applied via Mathlib/TauCeti `NumberField.absLogHeight₁` inside `two_mul_absLogHeight₁_*`, repairing missing absolute values in Eq. `(3.1)` and $h(p/q)$), Lemma 3.2, Lemma 3.3, `(4.3)`–`(4.6)`, Lemma 4.1 (Eqs. `(4.7)`–`(4.11)`), and $n < 3m$ |
| [`MatveevBounds.lean`](Papers/arxiv_2607_20763/MatveevBounds.lean) | `lambdaOne`, `lambdaTwo`, `lambdaThree`, `abs_lambdaOne_le`, `abs_lambdaTwo_lt`, `abs_lambdaThree_lt`, `lambdaOne_ne_zero`, `lambdaTwo_ne_zero`, `lambdaThree_ne_zero`, `stepOne_fib_index_bound`, `stepTwo_fib_index_bound`, `stepThree_fib_index_bound`, `max_index_lt_bound_of_le`, `max_index_lt_bound` | Theorem 3.1 (repairing missing `- 1` in $\Lambda$ via `PaperLib.Real.mulLinearFormSubOne`), Eqs. `(4.1)`–`(4.2)` and `(4.12)`–`(4.22)`, and Lemma 4.2 ($m < 5.93 \times 10^{42}$) |
| [`LogBounds.lean`](Papers/arxiv_2607_20763/LogBounds.lean) | `log2Hi`, `log3Hi`, `log5Hi`, `logPhiHi`, `abs_log_*_sub_hi`, `p91`, `q91`, `p92`, `q92`, `p93`, `q93`, `distInt_tau_q91_lt`, `distInt_tau_q92_lt`, `distInt_tau_q93_lt`, `fibLogApprox`, `fibLogTable`, `abs_log_fib_sub_le` | Certified $10^{-100}$ logarithm bounds, continued-fraction convergents of $\tau = \log 2 / \log \varphi$, and $10^{-60}$ approximations to $\log F_k$ ($1 \le k \le 114$) |
| [`FiniteCheck.lean`](Papers/arxiv_2607_20763/FiniteCheck.lean) | `isFibProdJacobsthal_iff_of_ordered_le_236`, `unique_strict_of_le_236`, `goldenRatio_not_root_charPoly_typo` | Section 4 bounded search ($1 \le k \le l \le m \le 236$) and Section 4 characteristic-polynomial misprint witness |
| [`Reduction.lean`](Papers/arxiv_2607_20763/Reduction.lean) | `tau`, `muOne`, `muTwo`, `muThree`, `gammaOne`, `gammaTwo`, `gammaThree`, `linearFormOne_pos_and_lt`, `linearFormTwo_pos_and_lt`, `linearFormThree_pos_and_lt`, `stepOne_eps_gt`, `stepTwo_eps_gt_q91`, `stepTwo_eps_gt_q92`, `stepThree_eps_gt_q93`, `stepThree_eps_gt_q92`, `reduced_k_le_of_le`, `reduced_l_le_of_le`, `reduced_m_le_of_le`, `reduced_m_le` | Section 4 Dujella–Pethő reduction ($k \le 110$, Eq. `(4.23)`, $l \le 114$, $m \le 236$) |
| [`MainTheorem.lean`](Papers/arxiv_2607_20763/MainTheorem.lean) | `isFibProdJacobsthal_5_7_8_12`, `fib_five_mul_fib_seven_mul_fib_eight_eq_jacobsthal_twelve`, `main_theorem`, `existsUnique_main_theorem`, `fib_mul_fib_mul_fib_eq_jacobsthal_iff`, `isFibProdJacobsthal_iff_of_ordered`, `isFibProdJacobsthal_iff_all`, `erratum_*` | Theorem 2.1, complete positive-integer solution classification (18 ordered / 58 unordered tuples), and Sections 3–4 formalization notes counterexamples |
