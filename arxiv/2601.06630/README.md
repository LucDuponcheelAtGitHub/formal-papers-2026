# Formalization of `arXiv:2601.06630v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Molla Basir Ahamed, Sujoy Majumder, and Nabadwip Sarkar,
*"Sharp Bohr-Rogosinski radii for Schwarz functions and Euler operators in $\mathbb{C}^n$"*
(`arXiv:2601.06630v1`).

> **Scope and Refuted Claims Notice**: All five main multidimensional Bohr-type inequalities
> (Theorems 2.1--2.5), Corollary 2.1, all four Remarks, all five Key Lemmas (Lemmas 3.1--3.5), and
> the six one-dimensional background theorems (Theorems A--F) are proved under standard Lean axioms
> on the intended unit polydisc $\mathbb{D}^n = \mathbb{P}\Delta(0; 1_n)$ (and with the repaired
> convex factor $t$ in Theorem 2.3 and $\alpha \neq 0$ in Lemmas 3.2, 3.3, and 3.5). However,
> several **sharpness claims** and literal statement formulations in `arXiv:2601.06630v1` are
> not valid under the stated hypotheses — notably the sharpness claims for $n \ge 2$ in Theorems 2.1--2.5
> and Corollary 2.1, the sharpness claims for $N \ge 2$ in Theorem 2.2 / Corollary 2.1, for
> $\lambda \in (0, 1/2)$ in Theorem 2.4 / Theorem E, and for $t \in (0, 1)$ in Theorem 2.5, as well
> as the literal domain hypothesis $|f(z)| \le 1$ on $\mathbb{P}\Delta(0; 1/n)$ and the omitted
> factor $t$ in Theorem 2.3. Machine-checked disproofs under standard Lean axioms are provided in
> `Papers/arxiv_2601_06630/ErrataCounterexamples.lean` and summarized in
> [Refuted Sharpness Claims and Formalization Notes](#refuted-sharpness-claims-and-formalization-notes)
> below and in [Formalization Notes](#formalization-notes).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`Ahamed+Majumder+Sarkar_6.tex` of
Molla Basir Ahamed, Sujoy Majumder, and Nabadwip Sarkar, *"Sharp Bohr-Rogosinski radii for
Schwarz functions and Euler operators in $\mathbb{C}^n$"* (`arXiv:2601.06630v1`).
Every discrepancy below is accompanied by a machine-checked counterexample or disproof theorem in
`Papers/arxiv_2601_06630/ErrataCounterexamples.lean` proved under standard Lean axioms, together
with the non-degenerate joint standing-hypothesis witness
`Papers.arxiv_2601_06630.standing_hypotheses_nonvacuous` for all dimensions $n \ge 1$ and
vanishing orders $m \ge 1$.

---

### 1. Missing $\alpha \neq 0$ hypothesis in Lemmas 3.2, 3.3, and 3.5

* **Location**: `Ahamed+Majumder+Sarkar_6.tex:374-379` (Lemma 3.2),
  `Ahamed+Majumder+Sarkar_6.tex:382-387` (Lemma 3.3), and
  `Ahamed+Majumder+Sarkar_6.tex:397-402` (Lemma 3.5), `arXiv:2601.06630v1`.
* **Note**: Lemmas 3.2 and 3.5 are stated for an arbitrary multi-index
  $\alpha = (\alpha_1, \dots, \alpha_n)$ without requiring $\alpha \neq 0$, and Lemma 3.3 states
  $|a_\alpha| \le 1 - |a_0|^2$ without restricting to $|\alpha| \ge 1$. For $\alpha = 0$, the
  constant function $f(z) \equiv 3/4$ satisfies $|f(z)| < 1$ on $\mathbb{P}\Delta(0; 1_n)$, yet
  $|a_0| = |\partial^0 f(0)| = 3/4 > 7/16 = 1 - (3/4)^2$.
* **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2601_06630.erratum_lem3_alpha_zero_false` and
    `Papers.arxiv_2601_06630.erratum_lem3_alpha_zero`
  - `Papers.arxiv_2601_06630.erratum_lem2_lem5_alpha_zero`
* **Formalization**: Adding the intended hypothesis $\alpha \neq 0$ (`α ≠ 0`) makes all three estimates
  true on the unit polydisc $\mathbb{P}\Delta(0; 1_n)$; they are proved in
  `Complex.IsPolydiscSchur.norm_holomorphicTaylorCoeff_le`,
  `Complex.IsPolydiscSchur.norm_partialDerivVec_le`, and
  `Complex.IsPolydiscStrictSchur.norm_partialDerivVec_le` in
  `PaperLib/Analysis/SeveralComplexVariables/PolydiscSchwarz.lean`.

---

### 2. Domain scaling mismatch in Section 2 statements (`|f(z)| ≤ 1` on $\mathbb{P}\Delta(0; 1/n)$ vs $\mathbb{P}\Delta(0; 1_n)$)

* **Location**: `Ahamed+Majumder+Sarkar_6.tex:259` (Theorem 2.1),
  `Ahamed+Majumder+Sarkar_6.tex:270` (Theorem 2.2),
  `Ahamed+Majumder+Sarkar_6.tex:295` (Corollary 2.1, TeX label `Cor-4.1`),
  `Ahamed+Majumder+Sarkar_6.tex:307` (Theorem 2.3),
  `Ahamed+Majumder+Sarkar_6.tex:323` (Theorem 2.4), and
  `Ahamed+Majumder+Sarkar_6.tex:346` (Theorem 2.5), `arXiv:2601.06630v1`.
* **Note**: Each theorem in Section 2 assumes $f$ is holomorphic on $\mathbb{P}\Delta(0; 1_n)$
  and assumes only $|f(z)| \le 1$ on the smaller polydisc $\mathbb{P}\Delta(0; 1/n)$, whereas the
  proofs in Section 4 invoke Lemmas 3.1--3.5, which require $|f(z)| \le 1$ on the full unit polydisc
  $\mathbb{P}\Delta(0; 1_n)$. Under the literal hypothesis $|f(z)| \le 1$ on
  $\mathbb{P}\Delta(0; 1/n)$, the conclusions of Lemma 3.3, Theorem 2.1, and Corollary 2.1 fail
  for $n \ge 2$:
  - For $n = 2$, $f(z) = 2 z_0$ satisfies $|f(z)| \le 1$ on $\mathbb{P}\Delta(0; 1/2)$, yet
    $|a_{(1,0)}| = 2 > 1 = 1 - |f(0)|^2$.
  - For $n = 200$, a normalized $100 \times 100$ DFT bilinear form $f$ satisfies $|f(z)| \le 1$ on
    $\mathbb{P}\Delta(0; 1/200)$, yet at $z = (1/600, \dots, 1/600)$ (where $\|z\|_\infty = 1/(3n)$),
    its Bohr sum equals $\sqrt{100}/9 = 10/9 > 1$.
  - For $n = 2, m = 1, N = 1$, a degree-$30$ truncation of the rescaled Möbius extremal
    $z \mapsto \varphi_{4/5}(2 z_0)$ satisfies $|f(z)| \le 1$ on $\mathbb{P}\Delta(0; 1/2)$, yet its
    Bohr--Rogosinski sum exceeds $1$ at $z = (-0.137, 0)$ with $\|z\|_\infty = 0.137 < R_{1,2,1}$.
* **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2601_06630.erratum_domain_lem3_false` and
    `Papers.arxiv_2601_06630.erratum_domain_lem3`
  - `Papers.arxiv_2601_06630.erratum_domain_th21`
  - `Papers.arxiv_2601_06630.erratum_domain_cor41`
* **Formalization**: Replacing $|f(z)| \le 1$ on $\mathbb{P}\Delta(0; 1/n)$ by the intended unit-polydisc
  Schur hypothesis $|f(z)| \le 1$ on $\mathbb{P}\Delta(0; 1_n)$ (`Complex.IsPolydiscSchur n f`), as
  used throughout Section 3 and Section 4, makes all five main inequalities and Corollary 2.1 valid;
  all of them are proved in `Papers/arxiv_2601_06630/`.

---

### 3. Sharpness claims for $n \ge 2$ in Theorems 2.1--2.5 and Corollary 2.1

* **Location**: `Ahamed+Majumder+Sarkar_6.tex:259-265` (Theorem 2.1),
  `Ahamed+Majumder+Sarkar_6.tex:270-285` (Theorem 2.2),
  `Ahamed+Majumder+Sarkar_6.tex:295-305` (Corollary 2.1, TeX label `Cor-4.1`),
  `Ahamed+Majumder+Sarkar_6.tex:307-317` (Theorem 2.3),
  `Ahamed+Majumder+Sarkar_6.tex:323-344` (Theorem 2.4),
  `Ahamed+Majumder+Sarkar_6.tex:346-363` (Theorem 2.5), and the extremal
  construction at `Ahamed+Majumder+Sarkar_6.tex:429` (Equation (4.5)), `arXiv:2601.06630v1`.
* **Note**: For $n \ge 2$, the paper claims that the $1/n$-scaled radii in Theorems 2.1--2.5
  and Corollary 2.1 are sharp, using the test function
  $f_a(z) = (a - \sum_{i=1}^n z_i)/(1 - a \sum_{i=1}^n z_i)$ (Equation (4.5)). However, for $n \ge 2$,
  $f_a$ is not bounded by $1$ on $\mathbb{P}\Delta(0; 1_n)$ (and in fact has poles inside
  $\mathbb{P}\Delta(0; 1_n)$ whenever $a > 1/n$). Moreover, by the Boas--Khavinson $L^2$ Parseval
  estimate $\sum_{|\alpha|=k} |a_\alpha|^2 \le (1 - |a_0|^2)^2$, Cauchy--Schwarz yields a strictly
  stronger $1/\sqrt{n}$ degree-slice bound than the $1/n$ bound used in Section 4, so every one of
  the five radii can be strictly improved for all $n \ge 2$:
  - Theorem 2.1: $1/(3n) < 1/(3\sqrt{n})$ holds for all $n \ge 2$.
  - Theorem 2.2 / Corollary 2.1: for $n \ge 2$, there is $R > R_{m,n,N}$ (and even $R$ strictly
    above $R_{m,n,N}/n$) on which the Bohr--Rogosinski inequality holds for all polydisc Schur maps.
  - Theorem 2.3: for $n \ge 2$ and $t \in [0, 1)$, there is $R > R_{m,n,t}$ such that the repaired
    convex Bohr--Rogosinski inequality holds on $n \|z\|_\infty \le R$.
  - Theorem 2.4: for $n \ge 2$ and $\lambda > 0$, there is $R > r_\lambda$ such that the Euler
    operator Bohr inequality holds on $n \|z\|_\infty \le R$.
  - Theorem 2.5: for $n \ge 2$ and $t \in (0, 1]$, there is $R > \tilde{R}_t$ such that the
    area--Bohr inequality holds on $n \|z\|_\infty \le R$.
* **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2601_06630.erratum_th21_sharpness_false` and
    `Papers.arxiv_2601_06630.erratum_th21_not_sharp`
  - `Papers.arxiv_2601_06630.erratum_th22_sharpness_false` and
    `Papers.arxiv_2601_06630.erratum_th22_cor41_not_sharp`
  - `Papers.arxiv_2601_06630.erratum_th23_sharpness_false` and
    `Papers.arxiv_2601_06630.erratum_th23_not_sharp`
  - `Papers.arxiv_2601_06630.erratum_th24_sharpness_false` and
    `Papers.arxiv_2601_06630.erratum_th24_not_sharp`
  - `Papers.arxiv_2601_06630.erratum_th25_sharpness_false` and
    `Papers.arxiv_2601_06630.erratum_th25_not_sharp`
* **Scope of valid sharpness**: Sharpness at $n = 1$ is proved wherever it holds (Theorem 2.1 at
  $n = 1$; Theorem 2.2 / Corollary 2.1 at $n = 1, N = 1$ and for the full tail $\sum_{k \ge N}$
  at $n = 1$; amended Theorem 2.3 at $n = 1, t \in [0, 1)$; Theorem 2.4 at $n = 1, \lambda \ge 1/2$;
  Theorem 2.5 at $n = 1, t = 1$). The stronger $\sqrt{n}$-scaled multidimensional upper bounds are
  also proved in `Basic.lean`, `BohrRogosinski.lean`, `EulerOperatorBohr.lean`, and `AreaBohr.lean`.

---

### 4. Sharpness of $R_{m,n,N}$ for $N \ge 2$ in Theorem 2.2 and Corollary 2.1 (even at $n = 1$)

* **Location**: `Ahamed+Majumder+Sarkar_6.tex:270-285` (Theorem 2.2) and
  `Ahamed+Majumder+Sarkar_6.tex:295-305` (Corollary 2.1, TeX label `Cor-4.1`), `arXiv:2601.06630v1`.
* **Note**: In Equations (2.1) and (2.2), the tail is summed only over degrees $|\alpha| = i N$
  ($i \ge 1$), i.e., multiples of $N$, rather than over all degrees $|\alpha| \ge N$. The radius
  $R_{m,n,N}$ is derived by majorizing the sparser multiple-of-$N$ sum by the full tail
  $\sum_{k \ge N} |a_k| r^k$. When $N \ge 2$, even at $n = 1$, the multiple-of-$N$ geometric ratio
  is $r^N$ instead of $r$, so the inequality holds strictly beyond $R_{m,1,N}$. In particular, at
  $m = 1, n = 1, N = 2$, $R_{1,1,2} < 2/5$, yet the multiple-of-$2$ Bohr--Rogosinski sum is
  $\le 1$ on $|z| \le 2/5$ for all $f \in \mathcal{B}$ and $\omega \in \mathcal{B}_{1,1}$.
* **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2601_06630.erratum_th22_multiple_of_N`
  - `Papers.arxiv_2601_06630.erratum_th22_multiple_of_N_witness`
* **Repair / valid sharpness**: For the full tail sum $\sum_{k \ge N}$ (`bohrRogosinskiTailSum`),
  the inequality holds up to $R_{m,n,N}$ (`bohrRogosinskiTailSum_le_one`) and is genuinely sharp at
  $n = 1$ for all $m, N \ge 1$ (`exists_isPolydiscStrictSchur_one_lt_bohrRogosinskiTailSum_finOne`
  and `theoremC_finOne_sharp`). For the multiple-of-$N$ sum (`bohrRogosinskiSum`), sharpness holds
  at $n = 1, N = 1$ (`exists_isPolydiscStrictSchur_one_lt_bohrRogosinskiSum_finOne_of_N_eq_one`).

---

### 5. Theorem 2.3 missing factor $t$, `t = 1` root-in-$(0, 1)$ claim, and $\rho(1)$ sign discrepancy

* **Location**: `Ahamed+Majumder+Sarkar_6.tex:309` (Theorem 2.3 statement),
  `Ahamed+Majumder+Sarkar_6.tex:600` (Descartes-rule root claim), and
  `Ahamed+Majumder+Sarkar_6.tex:642` (formula for $\rho(1)$), `arXiv:2601.06630v1`.
* **Discrepancies**:
  1. Line 309 omits the factor $t$ in front of $|f(\omega(z))|$, writing
     $|f(\omega(z))| + (1 - t) \sum |a_\alpha| r^\alpha \le 1$ instead of
     $t |f(\omega(z))| + (1 - t) \sum |a_\alpha| r^\alpha \le 1$ (which is what the proof in
     Equation (4.12) at line 611 actually proves). Without the factor $t$, the constant function
     $f \equiv 3/4$, $\omega(z) = z$, $t = 1/2$, $z = 0$ gives $3/4 + (1/2)(3/4) = 9/8 > 1$.
  2. Line 600 claims that $Q_t(\rho)$ has a unique root $R_{m,n,t} \in (0, 1)$ for all
     $t \in [0, 1]$ (including $t = 1$). At $t = 1$, $Q_1(\rho) = (1 - \rho)(n^{m-1} - \rho^m) > 0$
     on all of $(0, 1)$, so its root is $1 \notin (0, 1)$.
  3. Line 642 writes the constant term inside the brackets of $\rho(1)$ as $-n^{m-1}$ instead of
     $+n^{m-1}$ (which is opposite in sign to $-Q_t(n\mathbf{r})$); at $m = n = 1, t = 0,
     \rho = 1/2 > 1/3$, the printed formula gives $-9/4 < 0$ whereas $-Q_0(1/2) = +3/4 > 0$.
* **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2601_06630.erratum_th23_missing_t`
  - `Papers.arxiv_2601_06630.erratum_th23_t_eq_one_no_root_in_Ioo`
  - `Papers.arxiv_2601_06630.erratum_th23_rho_one_sign`
* **Formalization**: With the convex combination $t |f(\omega(z))| + (1 - t) \sum |a_\alpha| r^\alpha$
  (`convexBohrRogosinskiSum`), the inequality holds for all $t \in [0, 1]$
  (`convexBohrRogosinskiSum_le_one`), $R_{m,n,t} \in (0, 1)$ for $t \in [0, 1)$ and
  $R_{m,n,1} = 1$, and sharpness holds at $n = 1$ for all $t \in [0, 1)$
  (`exists_isPolydiscStrictSchur_one_lt_convexBohrRogosinskiSum_finOne`, `theoremD_sharp_finOne`).

---

### 6. Sharpness of $r_*$ for $\lambda \in (0, 1/2)$ in Theorem 2.4 and Theorem E (even at $n = 1$)

* **Location**: `Ahamed+Majumder+Sarkar_6.tex:179` (Theorem E), `Ahamed+Majumder+Sarkar_6.tex:332`
  (Theorem 2.4), and `Ahamed+Majumder+Sarkar_6.tex:776` (limit claim in Case 2 of
  the proof of Theorem 2.4), `arXiv:2601.06630v1`.
* **Note**: For $\lambda \in (0, 1/2)$, Theorem 2.4 and Theorem E cap the radius at the
  constant $r_* \approx 0.3191$ (the root of $w(\rho) = \rho^4 + \rho^3 + 3\rho - 1 = 0$) and claim
  sharpness using $\lim_{a \to 1^-} K(a, \lambda, n\mathbf{r}) = w(n\mathbf{r})$ (line 776). In
  reality, $\lim_{a \to 1^-} K(a, \lambda, \rho) = \xi(\lambda, \rho) < w(\rho)$ whenever
  $\lambda < 1/2$, and the actual inequality holds up to the strictly larger root $r_\lambda$ of
  $\xi(\lambda, \rho) = 0$. For example, at $\lambda = 1/4$ and $n = 1$,
  $r_* < 7/20 < r_{1/4}$, and the inequality holds for all unit-disc self-maps on $|z| \le 7/20$.
* **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2601_06630.erratum_th24_not_sharp_lt_half`
  - `Papers.arxiv_2601_06630.not_sharp_eulerStarRadius_of_lt_half`
* **Repair / valid sharpness**: The unified upper bound holds for all $\lambda > 0$ up to
  $n \|z\|_\infty \le r_\lambda$ (`eulerBohrSum_le_one`, `theoremE_finOne`), which strictly
  strengthens the paper's piecewise radius `eulerBohrRadiusPaper` when $\lambda \in (0, 1/2)$
  (`eulerBohrSum_le_one_of_le_paper`). Sharpness of $r_\lambda$ at $n = 1$ is proved for all
  $\lambda > 0$ (`exists_isPolydiscStrictSchur_one_lt_eulerBohrSum_finOne`,
  `exists_isUnitDiscSelfMap_one_lt_theoremE_finOne`), and sharpness of the paper's piecewise radius
  at $n = 1$ is proved for $\lambda \ge 1/2$ (`theoremE_finOne_sharp_of_half_le`).

---

### 7. Sharpness of $\tilde{R}_t$ for $t \in (0, 1)$ in Theorem 2.5 (even at $n = 1$)

* **Location**: `Ahamed+Majumder+Sarkar_6.tex:346-363` (Theorem 2.5),
  `arXiv:2601.06630v1`.
* **Note**: For every $t \in (0, 1)$, the area--Bohr functional
  $\mathcal{E}(z, r) = t \sum_{k=0}^\infty \sum_{|\alpha|=k} |a_\alpha| r^\alpha +
  (1 - t) \sum_{k=1}^\infty k \sum_{|\alpha|=k} |a_\alpha|^2 r^{2\alpha}$
  is strictly less than $1$ for all polydisc Schur maps $f$ when $n \|z\|_\infty = \tilde{R}_t$
  (because the coefficient $|a_0| \to 1^-$ limit gives $t < 1$ while the Wiener majorant is bounded
  strictly away from $1$ on compact subsets of $[0, 1)$). Hence, even at $n = 1$, there exists
  $R \in (\tilde{R}_t, 1)$ such that $\mathcal{E}(z, r) \le 1$ on $n \|z\|_\infty \le R$.
* **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2601_06630.erratum_th25_not_sharp_lt_one`
* **Valid sharpness**: Sharpness at $n = 1$ holds at $t = 1$ (where $\tilde{R}_1 = 1/3$ reduces to
  the classical Bohr radius), proved in
  `exists_isPolydiscStrictSchur_one_lt_areaBohrSum_finOne_one` and
  `exists_isUnitDiscSelfMap_one_lt_theoremF_finOne_one`.

---

### 8. Scaling typos and proof algebra typos in Theorems 2.2 and 2.5

* **Locations**:
  - `Ahamed+Majumder+Sarkar_6.tex:273` (Theorem 2.2 displays $n\mathbf{r} \le R_{m,n,N}$, whereas
    the defining equation (2.1) uses $n\mathbf{r}^m$ and $n\mathbf{r}$ so the radius is
    $\mathbf{r} \le R_{m,n,N}$).
  - `Ahamed+Majumder+Sarkar_6.tex:355` (Theorem 2.5 displays $1/(3n)$ in the piecewise definition
    of $\tilde{R}_{n,t}$ while simultaneously stating $n\mathbf{r} \le \tilde{R}_{n,t}$, applying
    the factor $1/n$ twice).
  - `Ahamed+Majumder+Sarkar_6.tex:787, 796` (the proof of Theorem 2.5 writes denominator
    $(1 - n\mathbf{r})^2$ instead of $(1 - (n\mathbf{r})^2)^2$ when summing
    $\sum_{k=1}^\infty k (n\mathbf{r})^{2k} = (n\mathbf{r})^2 / (1 - (n\mathbf{r})^2)^2$, though
    line 804 uses the correct $(1 - (n\mathbf{r})^2)^2$ in $\varphi(x)$).
  - `Ahamed+Majumder+Sarkar_6.tex:827, 831, 842` (the proof of Theorem 2.5 writes
    $\psi(1/3) = 4/3 - (17/27) t$ instead of $4/3 - (68/27) t = (4/27)(9 - 17t)$, which changes
    sign at $t = 9/17$ as intended).
* **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2601_06630.erratum_th22_scaling_typo`
  - `Papers.arxiv_2601_06630.erratum_th25_scaling_typo`
  - `Papers.arxiv_2601_06630.erratum_th25_series_denom_typo`
  - `Papers.arxiv_2601_06630.erratum_th25_psi_one_third_typo`

---

### 9. Section 1 Theorem B misquotation (`1 - r^2` vs `(1 - r)^2`)

* **Location**: `Ahamed+Majumder+Sarkar_6.tex:126` and `Ahamed+Majumder+Sarkar_6.tex:130`
  (Theorem B), `arXiv:2601.06630v1`.
* **Note**: In quoting Kayumov--Khammatova--Ponnusamy (2021), lines 126 and 130 print
  $2(1 + r) r^N - (1 - r^2) = 0$ and $(1 + r) r^N - (1 - r^2) = 0$ instead of
  $2(1 + r) r^N - (1 - r)^2 = 0$ and $(1 + r) r^N - (1 - r)^2 = 0$. The misquoted equations give
  larger roots than the actual Bohr--Rogosinski radii: at $N = 1$, $r = 3/10$ makes
  $2(1 + r) r - (1 - r^2) = -13/100 < 0$ yet exceeds $R_{1,1,1}$, and $r = 2/5$ makes
  $(1 + r) r - (1 - r^2) = -7/25 < 0$ yet exceeds the sharp squared radius $1/3$.
* **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2601_06630.erratum_theoremB_partOne`
  - `Papers.arxiv_2601_06630.erratum_theoremB_partTwo`
* **Formalization**: Both parts of Theorem B and their sharp optimality are proved with the correct
  equations $(1 - r)^2$ in `theoremB_partOne_finOne`, `theoremB_partOne_finOne_sharp`,
  `theoremB_partTwo_finOne`, and `theoremB_partTwo_finOne_sharp` in
  `Papers/arxiv_2601_06630/BohrRogosinski.lean`.

## Source & Attribution

- **Title**: *Sharp Bohr-Rogosinski radii for Schwarz functions and Euler operators in C^n*
- **Author(s)**: Molla Basir Ahamed, Sujoy Majumder, Nabadwip Sarkar
- **Copyright**: Copyright © 2026 Molla Basir Ahamed, Sujoy Majumder, Nabadwip Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06630 (`arXiv:2601.06630v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `PaperLib/Analysis/SeveralComplexVariables/PolydiscSchwarz.lean` | Reusable polydisc Schur classes (`Complex.IsPolydiscSchur`, `Complex.IsPolydiscStrictSchur`), radial Euler derivative `Complex.eulerDeriv`, origin Schwarz--Pick bound (Lemma 3.1), higher-order zero Schwarz lemma (Lemma 3.4), multidimensional Wiener coefficient bound (Lemma 3.3, $\alpha \neq 0$), Liu--Chen higher-order partial derivative bound (Lemmas 3.2, 3.5, $\alpha \neq 0$), and Euler derivative bound. |
| `Papers/arxiv_2601_06630/Basic.lean` | Multidimensional Schwarz class `IsPolydiscSchwarzClass` ($\mathcal{B}_{n,m}$), the five Bohr-type functionals (`bohrSum`, `bohrRogosinskiSum`, `convexBohrRogosinskiSum`, `eulerBohrSum`, `areaBohrSum`), degree-slice Wiener majorant bounds, Boas--Khavinson $L^2$ Parseval coefficient and $\sqrt{n}$-scaled Bohr tail bounds, `multidimBohrExtremal`, and $n = 1$ reduction lemmas. |
| `Papers/arxiv_2601_06630/BohrRogosinski.lean` | Theorems 2.1 and 2.2, Corollary 2.1, Remarks on classical Bohr and $m \to \infty$ / $N \to \infty$ limits, Theorems A, B, and C, $n = 1$ sharpness, and non-sharpness for $n \ge 2$ or $N \ge 2$. |
| `Papers/arxiv_2601_06630/ConvexBohrRogosinski.lean` | Theorem 2.3 (repaired convex combination), Remark at $t = 0$, Theorem D, $n = 1$ sharpness for $t \in [0, 1)$, and non-sharpness for $n \ge 2$. |
| `Papers/arxiv_2601_06630/EulerOperatorBohr.lean` | Theorem 2.4 (both the unified $r_\lambda$ bound for all $\lambda > 0$ and the paper's piecewise bound), Theorem E, $n = 1$ sharpness for $\lambda \ge 1/2$, and non-sharpness for $\lambda \in (0, 1/2)$ or $n \ge 2$. |
| `Papers/arxiv_2601_06630/AreaBohr.lean` | Theorem 2.5 (both the corrected $n$-scaled bound and the paper's doubly scaled formula), Remark at $t = 1$, Theorem F, $n = 1$ sharpness at $t = 1$, and non-sharpness for $t \in (0, 1)$ or $n \ge 2$. |
| `Papers/arxiv_2601_06630/ErrataCounterexamples.lean` | Machine-checked counterexamples and disproofs for all source discrepancies documented in [Formalization Notes](#formalization-notes). |
| `Papers/arxiv_2601_06630.lean` | Root umbrella importing and exporting all six paper modules. |

## Paper-to-Lean Correspondence

| Paper Claim (`Ahamed+Majumder+Sarkar_6.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Theorem A (`L107`) | `Papers.arxiv_2601_06630.classicalBohr_finOne`, `exists_isPolydiscStrictSchur_one_lt_bohrSum_finOne` | Classical 1D Bohr radius $1/3$ + sharpness. |
| Theorem B (`L121`) | `Papers.arxiv_2601_06630.theoremB_partOne_finOne`, `theoremB_partOne_finOne_sharp`, `theoremB_partTwo_finOne`, `theoremB_partTwo_finOne_sharp` | Repaired `(1 - r)^2` equations; literal `(1 - r^2)` misquotation disproved in `ErrataCounterexamples.lean`. |
| Theorem C (`L132`) | `Papers.arxiv_2601_06630.theoremC_finOne`, `theoremC_finOne_sharp` | Sharp 1D Bohr--Rogosinski inequality for full tail $\sum_{k \ge N}$. |
| Theorem D (`L150`) | `Papers.arxiv_2601_06630.theoremD_finOne`, `theoremD_sharp_finOne`, `convexBohrRadius_one_one` | 1D convex Bohr--Rogosinski inequality + closed-form radius + sharpness. |
| Theorem E (`L168`) | `Papers.arxiv_2601_06630.theoremE_finOne`, `theoremE_finOne_of_le_paper`, `theoremE_finOne_sharp_of_half_le` | Unified bound up to $r_\lambda$; $r_*$ sharpness fails for $\lambda \in (0, 1/2)$ (see below). |
| Theorem F (`L193`) | `Papers.arxiv_2601_06630.theoremF_finOne`, `exists_isUnitDiscSelfMap_one_lt_theoremF_finOne_one` | 1D area--Bohr inequality; sharpness holds at $t = 1$ and fails for $t \in (0, 1)$. |
| Lemma 3.1 (`L370`) | `Complex.IsPolydiscSchur.norm_le_add_div_one_add_mul` | Multidimensional Schwarz--Pick origin bound. |
| Lemmas 3.2 & 3.5 (`L374`, `L397`) | `Complex.IsPolydiscSchur.norm_partialDerivVec_le`, `Complex.IsPolydiscStrictSchur.norm_partialDerivVec_le` | Proved for $\alpha \neq 0$; $\alpha = 0$ disproved in `erratum_lem2_lem5_alpha_zero`. |
| Lemma 3.3 (`L382`) | `Complex.IsPolydiscSchur.norm_holomorphicTaylorCoeff_le` | Proved for $\alpha \neq 0$; $\alpha = 0$ disproved in `erratum_lem3_alpha_zero`. |
| Lemma 3.4 (`L390`) | `Complex.IsPolydiscSchur.norm_le_pow_of_vanish` | Higher-order zero Schwarz lemma on $\mathbb{D}^n$. |
| Theorem 2.1 (`L259`) | `Papers.arxiv_2601_06630.bohrSum_le_one_of_norm_le`, `bohrSum_le_one_of_sqrt_norm_le`, `exists_isPolydiscStrictSchur_one_lt_bohrSum_finOne` | Proved on $\mathbb{D}^n$ (plus $\sqrt{n}$ strengthening); $n \ge 2$ sharpness disproved. |
| Theorem 2.2 (`L270`) & Remark (`L287`) | `Papers.arxiv_2601_06630.bohrRogosinskiSum_le_one`, `bohrRogosinskiTailSum_le_one`, `tendsto_bohrRogosinskiRadius_atTop_N`, `tendsto_bohrRogosinskiRadius_atTop_m`, `bohrRogosinskiLimitRadius_one` | Upper bound, $N \to \infty$ and $m \to \infty$ limits, and $n = 1$ sharpness for full tail / $N = 1$ (Remark (a) at `L289` prints "Theorem E" as a cross-reference typo for Theorem C); $n \ge 2$ and $N \ge 2$ sharpness disproved. |
| Corollary 2.1 (TeX label `Cor-4.1`, `L295`) | `Papers.arxiv_2601_06630.bohrRogosinskiSum_pow_le_one` | Specialization $\omega(z) = (z_1^m, \dots, z_n^m)$ on $\mathbb{D}^n$. |
| Theorem 2.3 (`L307`) & Remark (`L319`) | `Papers.arxiv_2601_06630.convexBohrRogosinskiSum_le_one`, `convexBohrRadius_zero`, `exists_isPolydiscStrictSchur_one_lt_convexBohrRogosinskiSum_finOne` | Repaired with factor $t$ on $|f(\omega(z))|$; $n = 1$ sharpness for $t \in [0, 1)$; $n \ge 2$ sharpness and literal missing-$t$ form disproved. |
| Theorem 2.4 (`L323`) | `Papers.arxiv_2601_06630.eulerBohrSum_le_one`, `eulerBohrSum_le_one_of_le_paper`, `eulerBohrSum_le_one_of_sqrt_mul_norm_le`, `exists_isPolydiscStrictSchur_one_lt_eulerBohrSum_finOne` | Unified $r_\lambda$ bound + $\sqrt{n}$ strengthening + $n = 1$ sharpness; $n \ge 2$ and $\lambda \in (0, 1/2)$ sharpness of $r_*$ disproved. |
| Theorem 2.5 (`L346`) & Remark (`L365`) | `Papers.arxiv_2601_06630.areaBohrSum_le_one`, `areaBohrSum_le_one_of_le_paper`, `areaBohrSum_le_one_of_sqrt_mul_norm_le`, `bohrSum_le_one_of_areaBohr`, `exists_isPolydiscStrictSchur_one_lt_areaBohrSum_finOne_one` | Upper bound + $\sqrt{n}$ strengthening + $t = 1$ reduction and $n = 1, t = 1$ sharpness; $n \ge 2$ and $t \in (0, 1)$ sharpness disproved. |

## Refuted Sharpness Claims and Formalization Notes

Every refuted claim below is proved false under standard Lean axioms in
`Papers/arxiv_2601_06630/ErrataCounterexamples.lean` (see [Formalization Notes](#formalization-notes) for full
details). Joint non-vacuity of the standing polydisc hypotheses (`Complex.IsPolydiscStrictSchur n`,
`Complex.IsPolydiscSchur n`, and `IsPolydiscSchwarzClass n m`) on concrete non-constant maps for
every $n \ge 1, m \ge 1$ is witnessed by
`Papers.arxiv_2601_06630.standing_hypotheses_nonvacuous`:

* **Theorem 2.1 sharpness for $n \ge 2$** (`Ahamed+Majumder+Sarkar_6.tex:259-265`, `arXiv:2601.06630v1`): disproved by `Papers.arxiv_2601_06630.erratum_th21_sharpness_false`, `Papers.arxiv_2601_06630.erratum_th21_not_sharp`, and `Papers.arxiv_2601_06630.not_sharp_one_div_three_mul_nat`.
* **Theorem 2.2 & Corollary 2.1 sharpness for $n \ge 2$ and for $N \ge 2$** (`Ahamed+Majumder+Sarkar_6.tex:270-285, 295-305`, `arXiv:2601.06630v1`): disproved by `Papers.arxiv_2601_06630.erratum_th22_sharpness_false`, `Papers.arxiv_2601_06630.erratum_th22_cor41_not_sharp`, `Papers.arxiv_2601_06630.erratum_th22_multiple_of_N`, and `Papers.arxiv_2601_06630.erratum_th22_multiple_of_N_witness`.
* **Theorem 2.3 literal missing-$t$ statement, $t = 1$ root-in-$(0,1)$ claim, $\rho(1)$ sign, and sharpness for $n \ge 2$** (`Ahamed+Majumder+Sarkar_6.tex:307-317, 600, 642`, `arXiv:2601.06630v1`): disproved by `Papers.arxiv_2601_06630.erratum_th23_sharpness_false`, `Papers.arxiv_2601_06630.erratum_th23_missing_t`, `Papers.arxiv_2601_06630.erratum_th23_t_eq_one_no_root_in_Ioo`, `Papers.arxiv_2601_06630.erratum_th23_rho_one_sign`, and `Papers.arxiv_2601_06630.erratum_th23_not_sharp`.
* **Theorem 2.4 & Theorem E sharpness for $n \ge 2$ and for $\lambda \in (0, 1/2)$** (`Ahamed+Majumder+Sarkar_6.tex:179, 323-344, 776`, `arXiv:2601.06630v1`): disproved by `Papers.arxiv_2601_06630.erratum_th24_sharpness_false`, `Papers.arxiv_2601_06630.erratum_th24_not_sharp`, and `Papers.arxiv_2601_06630.erratum_th24_not_sharp_lt_half`.
* **Theorem 2.5 sharpness for $n \ge 2$ and for $t \in (0, 1)$** (`Ahamed+Majumder+Sarkar_6.tex:346-363`, `arXiv:2601.06630v1`): disproved by `Papers.arxiv_2601_06630.erratum_th25_sharpness_false`, `Papers.arxiv_2601_06630.erratum_th25_not_sharp`, and `Papers.arxiv_2601_06630.erratum_th25_not_sharp_lt_one`.
* **Literal $\mathbb{P}\Delta(0; 1/n)$ domain hypothesis in Section 2** (`Ahamed+Majumder+Sarkar_6.tex:259, 270, 295, 307, 323, 346`, `arXiv:2601.06630v1`): disproved by `Papers.arxiv_2601_06630.erratum_domain_lem3_false`, `Papers.arxiv_2601_06630.erratum_domain_lem3`, `Papers.arxiv_2601_06630.erratum_domain_th21`, and `Papers.arxiv_2601_06630.erratum_domain_cor41`.
* **Missing $\alpha \neq 0$ in Lemmas 3.2, 3.3, 3.5; scaling/algebra typos; Theorem B misquotation** (`Ahamed+Majumder+Sarkar_6.tex:126, 130, 273, 355, 374, 382, 397, 787, 827`, `arXiv:2601.06630v1`): disproved by `Papers.arxiv_2601_06630.erratum_lem3_alpha_zero_false`, `Papers.arxiv_2601_06630.erratum_lem3_alpha_zero`, `Papers.arxiv_2601_06630.erratum_lem2_lem5_alpha_zero`, `Papers.arxiv_2601_06630.erratum_th22_scaling_typo`, `Papers.arxiv_2601_06630.erratum_th25_scaling_typo`, `Papers.arxiv_2601_06630.erratum_th25_series_denom_typo`, `Papers.arxiv_2601_06630.erratum_th25_psi_one_third_typo`, `Papers.arxiv_2601_06630.erratum_theoremB_partOne`, and `Papers.arxiv_2601_06630.erratum_theoremB_partTwo`.

Downstream results not formalized (depend on refuted sharpness claims): none of the five main
inequalities themselves are omitted — all five inequalities and Corollary 2.1 are proved on the
intended unit polydisc $\mathbb{D}^n$, and only the refuted sharpness claims listed above are
replaced by their machine-checked disproofs.
