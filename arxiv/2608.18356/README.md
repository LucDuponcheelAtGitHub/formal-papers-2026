# Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ataleshvara Bhargava, *Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem* (`arXiv:2608.18356v1`).

## Formalization Notes

Source: Ataleshvara Bhargava, *Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem*, `arXiv:2608.18356` (`arXiv:2608.18356v1`, 2026-08-18; `MeanValEstimates.tex`).

All main theorems and corollaries of the paper (Theorem 1.1, Theorem 1.2, Corollary 1.1, Corollary 1.2, and Lemmas 2.2, 2.3, 2.4, 3.1, 3.2, 3.3) hold as stated under the paper's standing assumptions. During formalization of the preliminary linear-inequality counting lemma (Lemma 2.1, inherited by Remark 2.1), two boundary hypotheses omitted from the printed statement of Lemma 2.1 were identified; neither affects Remark 2.1's parameter regime $\gamma = n^{-1}$ ($2 \le n \le \lfloor \theta \rfloor$) as applied in Lemma 3.3 (where $t = r_0 \ge 1$ and $\theta < r$).

---

### 1. Lemma 2.1 (`MeanValEstimates.tex`, lines 158–169): lower bound $\theta \le r$

- **Printed statement**: Let $\theta > 1$, $0 \le \gamma \le 1/2$, $m \in \mathbb{Z}$ with $m \ge \theta(1 - \gamma)^{-1}$, and let $r$ be the unique integer satisfying $\theta(1 - \gamma)^{-1} - 1 < r \le \theta(1 - \gamma)^{-1}$, with $s_0 = \lfloor \gamma^{-1} - 1 \rfloor$. Then for $P > 0$ sufficiently large and $t > 0$, the number $\mathcal{L}(P)$ of integer tuples $(x_1, \ldots, x_m)$ with $|x_i| \ll_{i,\theta} t P^{\gamma i}$ and $|b_1 P^{\theta - 1} x_1 + \cdots + b_m P^{\theta - m} x_m| \le t$ satisfies
  $$\mathcal{L}(P) \ll_\theta t^m P^{\frac{\gamma}{2} m(m + 1) - \theta + \Upsilon}.$$
- **Note**: When $\gamma > 0$ is small enough relative to the fractional part of $\theta$ that $r = \lfloor \theta(1 - \gamma)^{-1} \rfloor = \lfloor \theta \rfloor < \theta$, the proof on line 186 bounds the number of integer choices for $x_r$ in an interval of length $\ll t P^{r - \theta}$ by $t P^{r - \theta}$ rather than $t P^{r - \theta} + 1$. When $r < \theta$ and $m$ is close to $\theta(1 - \gamma)^{-1}$, the resulting total exponent of $P$ can be strictly negative while $x = (0, \ldots, 0)$ is always counted in $\mathcal{L}(P)$, so $\mathcal{L}(P) \ge 1$ for all $P > 0$.
  Explicitly, at the non-integer exponent $\theta = 7/2 > 3$ with $\gamma = 1/100 \in (0, 1/2]$, $m = 4 \ge (7/2)(99/100)^{-1} = 350/99$, $r = 3$, $t = 1$, and coordinate bounds $|x_i| \le t P^{\gamma i}$, one has $s_0 = 99$, $s_0 + 1 = 100 \ge r$, $\Upsilon = -(1/200)\cdot 3 \cdot 4 + 3 = 147/50$, and exponent
  $$\frac{\gamma}{2} m(m + 1) - \theta + \Upsilon = \frac{1}{10} - \frac{7}{2} + \frac{147}{50} = -\frac{23}{50} < 0,$$
  so $C t^m P^{-23/50} \to 0$ as $P \to \infty$, contradicting $\mathcal{L}(P) \ge 1$.
- **Compiling counterexample**: `Papers.arxiv_2608_18356.not_arkhipovZhitkov_raw_of_r_lt_theta` in `Papers/arxiv-2608.18356/ArkhipovZhitkov.lean`.
- **Repair and downstream impact**: Adding the hypothesis $\theta \le r$ ensures $r - \theta \ge 0$ so the $i = r$ fiber bound $2 R_r + 1 \ll t P^{r - \theta}$ holds (`Papers.arxiv_2608_18356.arkhipovZhitkov_card_le`). In Remark 2.1 (lines 201–206), where $\gamma = n^{-1}$ for an integer $2 \le n \le \lfloor \theta \rfloor$, one automatically has $\theta < \theta(1 - n^{-1})^{-1} - 1 < r$ (`Papers.arxiv_2608_18356.arkhipovZhitkovUpsilon_inv_nat`), so $\theta \le r$ holds unconditionally in Remark 2.1 and in Lemma 3.3.

---

### 2. Lemma 2.1 (`MeanValEstimates.tex`, lines 158–169, inherited by Remark 2.1, lines 201–206): lower bound $t \ge 1$

- **Printed statement**: Line 161 states the bound *"for any positive real number $t$"* without a positive lower bound on $t$.
- **Note**: For any fixed $\theta > 1$, $0 \le \gamma \le 1/2$, $m \ge \theta(1 - \gamma)^{-1}$ (so $m \ge 2$), $r \in \mathbb{N}$, positive box constants $c_i > 0$, and any fixed $P \ge P_0 > 0$, the zero tuple $x = (0, \ldots, 0)$ satisfies $|x_i| = 0 \le c_i t P^{\gamma i}$ and $|\mathcal{H}| = 0 \le t$ for every $t > 0$, giving $\mathcal{L}(P) \ge 1$. Meanwhile $C t^m P^{\frac{\gamma}{2} m(m + 1) - \theta + \Upsilon} \to 0$ as $t \to 0^+$, because the interval lattice-point count $2 R_i + 1$ on lines 178 and 186 is $O(R_i)$ only when $t$ is bounded away from $0$.
- **Compiling counterexample**: `Papers.arxiv_2608_18356.not_arkhipovZhitkov_raw_of_small_t` in `Papers/arxiv-2608.18356/ArkhipovZhitkov.lean`.
- **Repair and downstream impact**: Restricting to $t \ge 1$ (equivalently $t \ge t_0 > 0$, absorbing $t_0^{-m}$ into the implied constant) restores the bound uniformly across all $P \ge P_0$ and $t \ge 1$ in `Papers.arxiv_2608_18356.arkhipovZhitkov_card_le` and `Papers.arxiv_2608_18356.arkhipovZhitkov_card_le_inv_nat`. The sole downstream application in the paper is Lemma 3.3 (line 669), which invokes Remark 2.1 at $t = r_0 \ge 1$.

## Source & Attribution

- **Title**: *Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem*
- **Author(s)**: Ataleshvara Bhargava
- **Copyright**: Copyright © 2026 Ataleshvara Bhargava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18356 (`arXiv:2608.18356`, `arXiv:2608.18356v1`, 2026-08-18); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, preliminary lemmas, iterative compression lemmas, main mean value theorems, Waring asymptotic corollaries, and Section 4 conditional results from `MeanValEstimates.tex` (`arXiv:2608.18356v1`) are formalized in `namespace Papers.arxiv_2608_18356` and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external `megatheorem` declarations:

- **Unconditional main results (under standard Lean axioms)**:
  - **Theorem 1.1** (lines 95–97) and sharper secondary-term bounds (lines 99–104): `Papers.arxiv_2608_18356.meanValue_main`, `Papers.arxiv_2608_18356.meanValue_sharp_gt_three`, `Papers.arxiv_2608_18356.meanValue_sharp_gt_four`, `Papers.arxiv_2608_18356.meanValue_main_of_ge`, and `Papers.arxiv_2608_18356.meanValue_main_real` (proved for all real $\theta > 3$, generalizing the non-integer hypothesis of Theorem 1.1).
  - **Theorem 1.2** (lines 118–121): `Papers.arxiv_2608_18356.meanValue_general` and `Papers.arxiv_2608_18356.meanValue_general_of_ge`.
  - **Corollary 1.1** (lines 130–132): `Papers.arxiv_2608_18356.hasIneqWaringAsymptotic_of_le` and `Papers.arxiv_2608_18356.minVarsIneqWaring_le` ($\widetilde{G}_0(\theta) \le \theta^2 + 9\theta^{3/2} + 1$ for non-integer $\theta > 3$, via the Davenport–Heilbronn circle method).
  - **Corollary 1.2** (lines 142–144): `Papers.arxiv_2608_18356.hasFloorWaringAsymptotic_of_le` and `Papers.arxiv_2608_18356.minVarsFloorWaring_le` ($\widetilde{G}_1(\theta) \le \theta^2 + 9\theta^{3/2} + 1$ for non-integer $\theta > 3$, via Vaaler trigonometric polynomial approximation and the circle method).
- **Open conjecture & conditional results (Section 4)**:
  - **Conjecture 4.1** (lines 729–736) is defined as the `Prop` predicate `Papers.arxiv_2608_18356.DiophantinePairConjecture` (via `Papers.arxiv_2608_18356.DiophantinePairThreeTermBound`), proved unconditionally for $m = 0$, $k = 2$, $(m, k) = (2, 3)$, and all $m \ge k(k - 1)/2$ ($k \ge 3$), and passed explicitly as `(hconj : DiophantinePairConjecture)` in the conditional $C = 8 < 9$ improvements `Papers.arxiv_2608_18356.meanValue_main_of_conjecture`, `Papers.arxiv_2608_18356.minVarsIneqWaring_le_of_conjecture`, and `Papers.arxiv_2608_18356.minVarsFloorWaring_le_of_conjecture` (line 742).

## Module Map

| Module | Contents | Source Reference (`MeanValEstimates.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv-2608.18356.lean` | Umbrella module re-exporting all submodules | Whole paper |
| `Papers/arxiv-2608.18356/Defs.lean` | Exponential sums $g(\alpha; X)$, $H(\alpha, \boldsymbol{\beta}; I)$, $H_{\mathcal{S}}$, real binomials $\binom{\theta}{i}$, admissible Diophantine pairs (`IsAdmissibleDiophantinePair`), mixed moment counts $V_{r,h}^n$, nested subintervals, Waring counts $R_{s,\theta,\tau}(\Lambda)$ and $R_{s,\theta}(N)$, and thresholds $\widetilde{G}_0(\theta)$, $\widetilde{G}_1(\theta)$ | Sec. 1–3 (Definition 1.1, eqs. (1.3), (2.1), lines 105–148, 156, 209–229, 339–348) |
| `Papers/arxiv-2608.18356/ArkhipovZhitkov.lean` | Arkhipov–Zhitkov linear-inequality counting lemma, $\gamma = n^{-1}$ specialization, and boundary counterexamples | Sec. 2, Lemma 2.1 & Remark 2.1 (lines 158–206) |
| `Papers/arxiv-2608.18356/CountingIntegral.lean` | Fejér–sinc counting-to-integral and integral-to-counting bounds for $V_{r,h}^n$ | Sec. 2, Lemma 2.2 (lines 231–279) |
| `Papers/arxiv-2608.18356/DiophantinePairs.lean` | Admissibility from Vinogradov's mean value theorem, skew-quartic bilinear divisor bound, admissibility of $(2, 3)$, and non-admissibility of $(1, 3)$ | Sec. 2, Lemma 2.3 & Lemma 2.4 (lines 282–323) |
| `Papers/arxiv-2608.18356/Compression.lean` | Subinterval grid covers, symmetric Taylor expansion, translation-invariant power sums, Hölder argmax selection, first-level $X^{1/2}$ compression, and degree slicing | Sec. 3 (lines 339–391, 474–491, 557–573) |
| `Papers/arxiv-2608.18356/IterativeCompression.lean` | Base ($n = 3$) and general inductive subinterval compression lemmas | Sec. 3, Lemma 3.1 & Lemma 3.2 (lines 353–617) |
| `Papers/arxiv-2608.18356/TaylorBound.lean` | Subinterval Taylor-series mean value bound for mixed exponential polynomials | Sec. 3, Lemma 3.3 (lines 627–674) |
| `Papers/arxiv-2608.18356/MeanValue.lean` | General and main mean value theorems, sharper bounds for $\theta > 3$ and $\theta > 4$, $\kappa \ge c$ relaxation, real-exponent interpolation, and dyadic full-prefix bounds | Sec. 1 & 3, Theorem 1.1 & Theorem 1.2 (lines 95–121, 678–714) |
| `Papers/arxiv-2608.18356/SingularIntegral.lean` | Euler–Maclaurin major-arc approximation, oscillatory integral decay, $s$-fold Dirichlet Beta convolution, and Fourier-inversion singular integral limits | Major-arc & singular-integral inputs for Corollaries 1.1–1.2 (lines 123–145) |
| `Papers/arxiv-2608.18356/WaringInequality.lean` | Davenport–Heilbronn circle-method asymptotic for $R_{s,\theta,\tau}(\Lambda)$ and $\widetilde{G}_0(\theta) \le \theta^2 + 9\theta^{3/2} + 1$, plus $s = 1$ and integer-exponent obstructions | Sec. 1, Corollary 1.1 (lines 123–135) |
| `Papers/arxiv-2608.18356/WaringFloor.lean` | Vaaler circle-method asymptotic for $R_{s,\theta}(N)$ and $\widetilde{G}_1(\theta) \le \theta^2 + 9\theta^{3/2} + 1$, plus $s = 1$ obstruction | Sec. 1, Corollary 1.2 (lines 136–144) |
| `Papers/arxiv-2608.18356/DiophantineConjecture.lean` | Conjecture 4.1 (`DiophantinePairConjecture`), generalized $\delta$-system, unconditional special cases, and conditional $C = 8 < 9$ bounds | Sec. 4, Conjecture 4.1 (lines 724–743) |

Shared upstream background modules added in `PaperLib/`:

- `PaperLib.Analysis.Fourier.SincKernel`: Fejér–sinc kernel, unit tent function, and trapezoidal cubic-decay Davenport–Heilbronn window.
- `PaperLib.NumberTheory.ExponentialSum.KthDerivative` and `PaperLib.NumberTheory.ExponentialSum.PowerPhase`: van der Corput's $k$-th derivative test ($k \ge 2$) and power-saving bounds for non-integer monomial phases $\alpha x^\theta$.
- `PaperLib.NumberTheory.Analytic.VinogradovMeanValue.Defs` and `PaperLib.NumberTheory.Analytic.VinogradovMeanValue.Theorem`: Finset-based Tarry–Vinogradov counts, orthogonality, translation invariance, base cases, and the supercritical Bourgain–Demeter–Guth / Wooley Vinogradov mean value theorem proved via `PaperLib.Analysis.NonlinearKineticDecoupling.VinogradovMeanValue`.
