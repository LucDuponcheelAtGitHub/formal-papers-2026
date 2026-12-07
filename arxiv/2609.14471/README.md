# An explicit power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH (`arxiv-2609.14471`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Qijun (Davey) Gu and Minh Quang Nguyên,
*"An explicit power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH"*
(`arXiv:2609.14471v2`, `conditional_paper_v4.tex`). All conditional
statements (`*_of_grh`) and unconditional results compile under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with explicit
`(hGRH : GeneralizedRiemannHypothesis)` hypotheses, and each GRH-dependent headline theorem is
also unconditionalized via the registered Dirichlet GRH megatheorem
`PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero` (through
`PaperLib.DirichletCharacter.generalizedRiemannHypothesis` in
[`PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/LSeries/GeneralizedRiemannHypothesis.lean)).

## Source & Attribution

- **Title**: *An explicit power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH*
- **Author(s)**: Qijun Gu, Minh Quang Nguyên (authored in `conditional_paper_v4.tex` as
  Qijun (Davey) Gu, Minh Quang Nguyên)
- **Copyright**: Copyright © 2026 Qijun Gu, Minh Quang Nguyên (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14471 (`arXiv:2609.14471v2`,
  `conditional_paper_v4.tex`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the
  source preprint. Mathematical statements and proofs were translated and formalized in Lean 4,
  including explicit counterexamples and repaired bounds documented in [Formalization Notes](#formalization-notes).
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Axiom Dependencies (RH / GRH)

Every GRH-dependent claim in `conditional_paper_v4.tex` is formalized in two forms: an explicit
`(hGRH : GeneralizedRiemannHypothesis)` theorem (`*_of_grh`) proved strictly under standard Lean
axioms, and a headline theorem unconditionalized via
`PaperLib.DirichletCharacter.generalizedRiemannHypothesis` (`Dirichlet GRH`):

- `Papers.arxiv_2609_14471.shifted_primes_sarkozy_bound` (unconditionalized from `Papers.arxiv_2609_14471.shifted_primes_sarkozy_bound_of_grh` via `Dirichlet GRH`) — Theorem 1.1 (`conditional_paper_v4.tex`, line 122): assuming the Generalised Riemann Hypothesis, if $A\subseteq \{1,2,\dots,N\}$ and the difference set $A - A$ does not contain $p+1$ for any prime $p$, then $|A| \ll N^{\frac{89}{90}+o(1)}$.
- `Papers.arxiv_2609_14471.sarkozy_shifted_primes_of_exponents` (unconditionalized from `Papers.arxiv_2609_14471.sarkozy_shifted_primes_of_exponents_of_grh` via `Dirichlet GRH`) — Theorem 1.1 exponent-optimization step (`conditional_paper_v4.tex`, line 262): proof of Theorem 1.1 assuming Propositions 2.1, 2.2, 2.3, and 2.4.
- `Papers.arxiv_2609_14471.norm_trigPoly_proofF_sub_proofG_fejerWeight_le` (unconditionalized from `Papers.arxiv_2609_14471.norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_grh` via `Dirichlet GRH`) — Proposition 2.1 (`conditional_paper_v4.tex`, line 226): assuming GRH, for $R\ll N^{1/5}$, there is a constant $\delta_0>0$ such that $\|\widehat{f}-\widehat{gw}\|_\infty \ll N^{1+o(1)}(R^{-1/2} + R^4/N^{1/2})QT^3 \ll N^{1-\delta_0+o(1)}$.
- `Papers.arxiv_2609_14471.norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_le` (unconditionalized from `Papers.arxiv_2609_14471.norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_le_of_grh` via `Dirichlet GRH`) — Proposition 2.1 (`conditional_paper_v4.tex`, line 226): single-log specialization of the Fourier-closeness bound for $Q \le N$ assuming GRH.
- `Papers.arxiv_2609_14471.re_fourierHat_proofF_ge_near_zero` (unconditionalized from `Papers.arxiv_2609_14471.re_fourierHat_proofF_ge_near_zero_of_grh` via `Dirichlet GRH`) — Proposition 2.4 (`conditional_paper_v4.tex`, line 254): under the same conditions as Proposition 2.1, for all $\alpha\in(-\eta/N,\eta/N)$, $\operatorname{Re}(\widehat{f}(\alpha)) \gg N$.
- `Papers.arxiv_2609_14471.norm_fourier_addConvFn_vonMangoldt_majorArcKernel_sub_le` (unconditionalized from `Papers.arxiv_2609_14471.norm_fourier_addConvFn_vonMangoldt_majorArcKernel_sub_le_of_grh` via `Dirichlet GRH`) — Lemma 3.1 (`conditional_paper_v4.tex`, line 343): assuming GRH, $\|\widehat{\Lambda*b_R}-\widehat{\Lambda_R}\|_\infty \ll N^{1+o(1)}(R^{-1} + R^4 N^{-1/2})$.
- `Papers.arxiv_2609_14471.norm_trigPoly_vonMangoldtPrime_sub_heathBrownLambda_le` (unconditionalized from `Papers.arxiv_2609_14471.norm_trigPoly_vonMangoldtPrime_sub_heathBrownLambda_le_of_grh` via `Dirichlet GRH`) — Corollary 3.2 (`conditional_paper_v4.tex`, line 480): assuming GRH, for $R\ll N^{1/5}$, $\|\widehat{\Lambda'}-\widehat{\Lambda_R}\|_\infty \ll N^{1+o(1)}(R^{-1/2} + R^4 N^{-1/2})$.
- `Papers.arxiv_2609_14471.exists_psiCharTwist_bound` (unconditionalized from `Papers.arxiv_2609_14471.exists_psiCharTwist_bound_of_grh` via `Dirichlet GRH`) — Lemma A.6 (`conditional_paper_v4.tex`, line 1577): character-twisted von Mangoldt sum bound assuming GRH.
- `Papers.arxiv_2609_14471.exists_psiCharTwist_bound_nonneg` (unconditionalized from `Papers.arxiv_2609_14471.exists_psiCharTwist_bound_nonneg_of_grh` via `Dirichlet GRH`) — Lemma A.6 (`conditional_paper_v4.tex`, line 1577): all-$X \ge 0$ variant of the character-twisted von Mangoldt sum bound assuming GRH.

## Mathematical Scope

This formalization covers all definitions, analytic estimates, multiplicative divisor-sum
decompositions, and proofs of `arXiv:2609.14471v2`:

- **Main theorem (`MainTheorem.lean`)**:
  - `shifted_primes_sarkozy_bound` (and standard-axiom companion `shifted_primes_sarkozy_bound_of_grh`):
    for every $\varepsilon > 0$ there exists $C > 0$ such that any $N \ge 1$ and
    $A \subseteq \{1, \dots, N\}$ with $(A - A) \cap \{p + 1 : p \text{ prime}\} = \emptyset$
    satisfies $|A| \le C N^{89/90 + \varepsilon}$.
  - `sarkozy_shifted_primes_of_exponents` (and `sarkozy_shifted_primes_of_exponents_of_grh`):
    general exponent-optimization theorem yielding $|A| \le C N^{1 - \delta + \varepsilon}$ for
    admissible scale exponents $w, x, y$.
  - `intervalIntegral_norm_sq_indicator_mul_fourierHat_proofF_eq_zero`: the circle-method
    convolution vanishing identity.
  - `mainTheorem_scales_and_witness_jointly_satisfiable`: joint satisfiability witness verifying
    non-vacuity of the optimal scale parameters $R = N^{1/9}$, $Q = T = N^{1/90}$ alongside a
    nontrivial shifted-prime-free subset $A \subseteq [1, N]$.
- **Repaired manuscript discrepancies**: Five statement or proof discrepancies identified in
  `conditional_paper_v4.tex` are disproved on the original paper definitions and replaced by sharp
  repaired versions in the formalization chain; see [Formalization Notes](#formalization-notes).

## Module Map

Module directory: [`Papers/arxiv_2609_14471/`](Papers/arxiv_2609_14471/)

- [`Defs.lean`](Papers/arxiv_2609_14471/Defs.lean): Major/minor arcs (`majorArc`, `minorArcs`), exponential sums
  (`CircleMethod.fourierSum`, `CircleMethod.trigPoly`), Ramanujan sums, $\Lambda'$, $\tau_{4,T}$,
  Heath-Brown's $\Lambda_X$, Fejér weight $w$, $f$, $g$, $b_R$, $\lambda_X$, $\rho_T$, and CRT
  solution sets.
- [`Appendix.lean`](Papers/arxiv_2609_14471/Appendix.lean): Integral symmetry/reality, minor-arc rational approximation,
  Chebyshev bounds, Ramanujan sum identity, Fejér min-sum counterexample (`sum_min_counterexample`)
  and repaired bound (`sum_min_repaired`).
- [`FejerKernel.lean`](Papers/arxiv_2609_14471/FejerKernel.lean): Fejér kernel identity and $\ge -1/2$ lower bound,
  lower-cutoff counterexample (`fejer_avg_cutoff_counterexample`), triple geometric tail identity,
  and squarefree divisor-moment logarithmic bound.
- [`CharacterSum.lean`](Papers/arxiv_2609_14471/CharacterSum.lean): Conditional and Dirichlet-GRH twisted von Mangoldt
  character-sum estimates (`exists_psiCharTwist_bound_of_grh`, `exists_psiCharTwist_bound`).
- [`MajorArcKernel.lean`](Papers/arxiv_2609_14471/MajorArcKernel.lean): Major-arc kernel $b_R$ Fourier extraction and
  additive-convolution approximation
  (`norm_fourier_addConvFn_vonMangoldt_majorArcKernel_sub_le_of_grh`,
  `norm_fourier_addConvFn_vonMangoldt_majorArcKernel_sub_le`,
  `norm_trigPoly_sub_addConvFn_majorArcKernel_le`).
- [`FourierCloseness.lean`](Papers/arxiv_2609_14471/FourierCloseness.lean): $L^\infty$ Fourier-closeness bound between
  $\widehat{f}$ and $\widehat{gw}$ (`norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_grh`,
  `norm_trigPoly_proofF_sub_proofG_fejerWeight_le`).
- [`MinorArcs.lean`](Papers/arxiv_2609_14471/MinorArcs.lean): Divisor-moment bounds and minor-arc estimate for
  $\widehat{gw}$ (`minorArc_proofG_fejerWeight_bound`).
- [`GammaApprox.lean`](Papers/arxiv_2609_14471/GammaApprox.lean): $\lambda_X$ divisor sum, truncated coprime harmonic sum,
  triple-divisor sum $\gamma(\kappa)$, and Euler product approximation $\widetilde{\gamma}(\kappa)$
  (`gammaSum_sub_gammaApprox_abs_le`).
- [`CoprimeHarmonic.lean`](Papers/arxiv_2609_14471/CoprimeHarmonic.lean): Coprime harmonic product formula for
  $\widetilde{\gamma}(\kappa)$ and bounds on $\Theta_\ell(p)$ (`localFactorTheta_one_two_eq_seven`,
  `localFactorTheta_le`).
- [`CoeffDefs.lean`](Papers/arxiv_2609_14471/CoeffDefs.lean): Coefficient functions $S^{(i)}$, main terms $S_{\mathrm{main}}^{(i)}$,
  error terms $E_1^{(i)}, E_2^{(i)}$, and Euler constant $C(q)$.
- [`CoeffEuler.lean`](Papers/arxiv_2609_14471/CoeffEuler.lean): Euler-product evaluations for $S_{\mathrm{main}}^{(1)}$
  and $S_{\mathrm{main}}^{(2)}$.
- [`CoeffErrOne.lean`](Papers/arxiv_2609_14471/CoeffErrOne.lean): Upper bounds on $|E_1^{(1)}|$ and $|E_1^{(2)}|$.
- [`CoeffBounds.lean`](Papers/arxiv_2609_14471/CoeffBounds.lean): Rankin-trick bounds on $|E_2^{(1)}|$ and $|E_2^{(2)}|$
  using the repaired $q^\varepsilon$ factor (`abs_coeffSErrTwo_le`, `abs_coeffSErrTwoTwo_le`).
- [`CoeffErrTwoCounterexample.lean`](Papers/arxiv_2609_14471/CoeffErrTwoCounterexample.lean): Counterexamples disproving
  the $q_3^\varepsilon$ bound claimed in Proposition 6.4 (`coeffSErrTwo_bound_counterexample`,
  `coeffSErrTwoTwo_bound_counterexample`).
- [`ShortIntervalExpSum.lean`](Papers/arxiv_2609_14471/ShortIntervalExpSum.lean): Reduction of $H^{(i)}(q, a)$ to
  coprime reduced triples and alternative divisor forms for $S^{(i)}$.
- [`ShortIntervalReduction.lean`](Papers/arxiv_2609_14471/ShortIntervalReduction.lean): Short-interval reduction for
  $\widehat{gw}$ incorporating the lower-cutoff boundary term
  (`norm_fourierHat_proofG_fejerWeight_sub_shortIntervalH_le`).
- [`ShortIntervalError.lean`](Papers/arxiv_2609_14471/ShortIntervalError.lean): Boundary counterexample at $t = 1$
  (`shortIntervalH_boundary_counterexample`), interior decomposition of $H_{q,a}(t)$, and
  Fejér-weighted error-sum estimate (`norm_sum_shortIntervalE_fejerWeight_le`).
- [`ShortIntervalMultSum.lean`](Papers/arxiv_2609_14471/ShortIntervalMultSum.lean): Multiplicative evaluation of exponential
  phase sums over reduced triples and definition of $H_0(q, a)$.
- [`ShortIntervalDecomp.lean`](Papers/arxiv_2609_14471/ShortIntervalDecomp.lean): Upper/lower bounds on $H_0(q, a)$ and
  approximation error $\|H(q, a) - H_0(q, a)\|$ (`norm_shortIntervalMainH_sub_mainHZero_le_of_le`).
- [`MajorArcs.lean`](Papers/arxiv_2609_14471/MajorArcs.lean): Major-arc lower bound on $\mathrm{Re}(\widehat{gw}(\alpha))$
  (`re_fourierHat_proofG_fejerWeight_ge_of_mem_majorArc`) and origin lower bounds on
  $\mathrm{Re}(\widehat{gw}(\alpha))$ and $\mathrm{Re}(\widehat{f}(\alpha))$
  (`re_fourierHat_proofF_ge_near_zero_of_grh`, `re_fourierHat_proofF_ge_near_zero`).
- [`MainTheorem.lean`](Papers/arxiv_2609_14471/MainTheorem.lean): Key integral vanishing identity, general exponent theorem,
  explicit $N^{89/90 + \varepsilon}$ Sárközy bound, and joint non-vacuity check.
- [`DirichletGRHBounds.lean`](Papers/arxiv_2609_14471/DirichletGRHBounds.lean): Headline Dirichlet-GRH specializations
  (`shifted_primes_sarkozy_bound`, etc.) via
  `PaperLib.DirichletCharacter.generalizedRiemannHypothesis`.

## Building & Checking

```bash
lake build
lake exe axioms --root Papers
```

## Formalization Notes

Formalization notes for Qijun (Davey) Gu and Minh Quang Nguyên,
*"An explicit power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH"*
(`arXiv:2609.14471v2`, `conditional_paper_v4.tex`).

Five localized discrepancies in `conditional_paper_v4.tex` are resolved below with explicit Lean 4
counterexamples satisfying all standing assumptions and sharp repaired statements. None affects the
final bound $|A| \ll_\varepsilon N^{89/90 + \varepsilon}$ in Theorem 1.1 once the repaired bounds
are carried through Sections 4–6.

---

### 1. Missing `+ X` term in Lemma A.2

- **Compiled location**: `conditional_paper_v4.tex`, Appendix A, Lemma A.2 (lines 1502–1519).
- **Source statement**: For $|\alpha - a/q| \le q^{-2}$, $\gcd(a, q) = 1$, and $X, q \ge 1$,
  $x > 1$, the lemma states
  $$\sum_{l \le X} \min\!\left\{\frac{x}{l},\, \frac{1}{\|l\alpha\|_{\mathbb{Z}}}\right\} \ll \left(\frac{x}{q} + q\right) \log(2Xq).$$
- **Mathematical note**: On lines 1515–1518, the contribution from $h \ge 1$ is bounded by
  $\sum_{0 \le h \le X/q} \sum_{1 \le r \le q} \frac{x}{(h+1)q}$, which equals $\sum_{0 \le h \le X/q} \frac{x}{h+1} \asymp x \log(X/q)$ rather than $\frac{x}{q}\log X$ unless the second argument $1/\|l\alpha\|_{\mathbb{Z}}$ is used; summing $1/\|l\alpha\|_{\mathbb{Z}}$ across each block of length $q$ contributes $O((X/q) \cdot q \log q) = O(X \log q)$. Taking $q = k$, $a = 1$, $\alpha = 1/k$, and $x = X = k^2$ gives at least $k^2 - k$ terms (even omitting all $k \mid l$ where $\|l\alpha\|_{\mathbb{Z}} = 0$) each at least $1$, yielding a lower bound $k^2 - k$ against $(x/q + q)\log(2Xq) = 2k\log(2k^3)$.
- **Formalized counterexample**: `Papers.arxiv_2609_14471.sum_min_counterexample` in
  [`Appendix.lean`](Papers/arxiv_2609_14471/Appendix.lean).
- **Repaired statement**: Adding $+ X$ on the right-hand side yields the sharp bound
  $$\sum_{1 \le l \le X} \min\!\left\{\frac{x}{l},\, \frac{1}{\|l\alpha\|_{\mathbb{Z}}}\right\} \le 128\left(\frac{x}{q} + X + q\right)\log(2Xq),$$
  formalized in `Papers.arxiv_2609_14471.sum_min_repaired` ([`Appendix.lean`](Papers/arxiv_2609_14471/Appendix.lean)).

---

### 2. Lower cutoff at $t \le 0$ in the proof of Lemma 5.1

- **Compiled location**: `conditional_paper_v4.tex`, Section 5, proof of Lemma 5.1 (line 718).
- **Source assertion**: Line 718 states *"Note that $\Phi(t) = \widetilde{\Phi}(t)$ for all
  $t \le N$, and so $\Phi_{\mathrm{avg}}(n) = \widetilde{\Phi}_{\mathrm{avg}}(n)$ for all
  $n \le N - L$,"* where $\Phi(t) = w(t)e(\beta t)$ and $\widetilde{\Phi}(t) = (1 - t/N)e(\beta t)$.
- **Mathematical note**: Because $w(t) = 0$ for $t \le 0$ whereas $\widetilde{w}(t) = 1 - t/N \ge 1$
  for $t \le 0$, $\Phi(t) \ne \widetilde{\Phi}(t)$ at every $t \le 0$, so
  $\Phi_{\mathrm{avg}}(n) \ne \widetilde{\Phi}_{\mathrm{avg}}(n)$ for $1 \le n \le L$. For example,
  at $N = 4$, $Q = 2$, $L = \lfloor N/Q^2 \rfloor = 1$, $n = 1 \le N - L = 3$, and $\beta = 0$, one
  has $\Phi(0) = 0 \ne 1 = \widetilde{\Phi}(0)$ and $\Phi_{\mathrm{avg}}(1) = 5/12 \ne 3/4 = \widetilde{\Phi}_{\mathrm{avg}}(1)$.
- **Formalized counterexample**: `Papers.arxiv_2609_14471.fejer_avg_cutoff_counterexample` in
  [`FejerKernel.lean`](Papers/arxiv_2609_14471/FejerKernel.lean).
- **Repaired statement**: Keeping the $1 \le n \le \min(N, L)$ boundary contribution gives error
  $42 Q^{-2} \|g\|_1 + 2 \sum_{1 \le n \le L} |g(n)|$ (`norm_fourierHat_fejerWeight_sub_shortInterval_general_le` in [`ShortIntervalReduction.lean`](Papers/arxiv_2609_14471/ShortIntervalReduction.lean)). For $g(n) = \Lambda_R(n-1)\tau_{4,T}(n)\Lambda_Q(n+1)$, when $T > 1$ the term $n = 1$ vanishes and the remaining sum over $2 \le n \le L$ contributes $O_\varepsilon(L N^\varepsilon) \ll_\varepsilon N^{1+\varepsilon} Q^{-2}$; when $R Q^2 \le N$ the $n = 1$ boundary point satisfies $|g(1)| \ll_\varepsilon R^\varepsilon Q^\varepsilon \le N^{1+\varepsilon} Q^{-2}$ (`norm_fourierHat_proofG_fejerWeight_sub_shortIntervalH_le`).

---

### 3. Left and right boundary intervals in Lemma 5.2

- **Compiled location**: `conditional_paper_v4.tex`, Section 5, Lemma 5.2 (lines 726–772).
- **Source statement**: For any $q \in \mathbb{N}$ and $a \in \mathbb{Z}$, lines 729–740 state
  $H_{q,a}(t) = H(q,a) + E(t)$ with $|E(t)| \ll q \frac{Q R T^3}{L} N^{o(1)}$, and the proof
  rewrites $\sum_{|n-t| \le L} g(n) e_q(an)$ by replacing $g(n)$ with its triple-divisor expansion on
  every $n \in [t - L, t + L]$.
- **Mathematical note**: Since $g(n)$ is supported on $[1, N]$ (and in fact $g(n) = 0$ at $n = 1$ when
  $T > 1$, or more generally $g(n) = 0$ for all $n \le 0$ and all $n > N$), the short interval
  $[t - L, t + L]$ overflows $[1, N]$ when $t \le L$ or $t > N - L$, and meets $n = 1$ (where
  $\Lambda_R(0) = \sum_{\ell \le R} \mu(\ell) \ne \Lambda_R^{\mathrm{conv}}(0)$) when $t = L + 1$.
  At $t = 1$ with $R = Q = 2$, $T = 1$, $q = 1$, $a = 0$ ($\gcd(0,1) = 1$), and $N \ge 80$, we have
  $Q = R = 2 \le N^{1/5}$ while $\|H_{1,0}(1) - H(1,0)\| \ge 5$ (even though the claimed error
  scale $Q R T^3 / L = 4 / \lfloor N/4 \rfloor \to 0$).
- **Formalized counterexample**: `Papers.arxiv_2609_14471.shortIntervalH_boundary_counterexample` in
  [`ShortIntervalError.lean`](Papers/arxiv_2609_14471/ShortIntervalError.lean).
- **Repaired statement**: The pointwise bound holds for all interior centers $L + 2 \le t \le N - L$
  (`norm_shortIntervalH_sub_mainH_le_of_interior` in [`ShortIntervalError.lean`](Papers/arxiv_2609_14471/ShortIntervalError.lean)),
  while the $O(L)$ boundary points $t \le L + 1$ and $t > N - L$ satisfy the trivial bound
  $|H_{q,a}(t) - H(q,a)| \ll_\varepsilon N^\varepsilon$ and contribute $O_\varepsilon(L N^\varepsilon) = O_\varepsilon(N^{1+\varepsilon} Q^{-2})$ to the Fejér-weighted sum $\sum_{1 \le t \le N} (H_{q,a}(t) - H(q,a)) w(t) e(\beta t)$ (`norm_sum_shortIntervalE_fejerWeight_le`).

---

### 4. Missing constant factor in $\Theta_\ell(p) \le \ell^2$ (proof of Proposition 5.1)

- **Compiled location**: `conditional_paper_v4.tex`, Section 6, proof of Proposition 5.1 (line 1430).
- **Source assertion**: Line 1430 bounds the local Euler factor $\Theta_\ell(p) = \binom{\ell+2}{2} + \frac{\ell+2}{p-1} + \frac{1}{(p-1)^2}$ by $\Theta_\ell(p) \le \ell^2$.
- **Mathematical note**: At $\ell = 1$ and $p = 2$, $\Theta_1(2) = \binom{3}{2} + \frac{3}{1} + \frac{1}{1} = 7 > 1^2$.
- **Formalized evaluation**: `Papers.arxiv_2609_14471.localFactorTheta_one_two_eq_seven` in
  [`CoprimeHarmonic.lean`](Papers/arxiv_2609_14471/CoprimeHarmonic.lean).
- **Repaired bound**: $\Theta_\ell(p) \le 7\ell^2$ holds for all $\ell \ge 1$ and $p \ge 2$
  (`localFactorTheta_le` in [`CoprimeHarmonic.lean`](Papers/arxiv_2609_14471/CoprimeHarmonic.lean)), yielding
  $7^{\omega(q)} \tau(q)^2 \le \tau(q)^5 \ll_\varepsilon q^\varepsilon$ and preserving the claimed
  upper bound $H_0(q, a) \ll_\varepsilon q^{-1 + \varepsilon}$
  (`shortIntervalMainHZero_le_rpow` in [`ShortIntervalDecomp.lean`](Papers/arxiv_2609_14471/ShortIntervalDecomp.lean)).

---

### 5. Missing prime factors of $q_1 q_2$ in the $q_3^\varepsilon$ factor of Proposition 6.4

- **Compiled location**: `conditional_paper_v4.tex`, Section 6, Proposition 6.4 (lines 1243–1251).
- **Source statement**: For $Q \ll R$, $\varepsilon > 0$, $0 < \theta < 1$, and $q = q_1 q_2 q_3$ with
  $q_1, q_2$ squarefree (and $q$ odd for $i = 2$), the proposition claims
  $$|E_2^{(i)}(q_1, q_2, q_3)| \ll_{\theta, \varepsilon} \frac{q_3^\varepsilon}{q}\left(\left(\frac{q_1}{R}\right)^\theta + \left(\frac{q_2}{Q}\right)^\theta\right) \ll \frac{q^\varepsilon}{q}\left(\frac{q}{Q}\right)^\theta.$$
- **Mathematical note**: In the Euler product over primes, discarding primes dividing $q_1 q_2$
  leaves local factors at $p \mid q_1 q_2$ that grow exponentially in $\omega(q_1 q_2)$ (or create
  an order-$1$ mismatch between $\varphi(q_1)/q_1$ and $(\varphi(q_1)/q_1)^2$) rather than
  $O_\varepsilon(q_3^\varepsilon)$. Specifically, because $\sum_{p > K} 1/p$ diverges, for any
  sufficiently large $K \ge 2$ one can choose a squarefree odd integer $q_1$ supported on primes
  $p > K$ such that $\alpha := \varphi(q_1)/q_1 \in (2/5, 3/5)$ and $C(q_1) \approx C(1)$.
  Taking $q_2 = q_3 = 1$, $Q = a_i K$, and $R = a_i K q_1$ ($a_1 = 1$, $a_2 = 2$; with $c_1 = 1$,
  $c_2 = 1/14$) gives
  $$|E_2^{(i)}(q_1, 1, 1)| = \frac{1}{q_1} \left|\alpha^2 T_i(K) - \alpha c_i C(q_1)\right| \ge \frac{c_i C(1)}{10\,q_1},$$
  since $\alpha - \alpha^2 \ge 1/10$, whereas the claimed upper bound with $q_3^\varepsilon = 1^\varepsilon = 1$
  is $\le \frac{2C}{K^\theta q_1}$, which fails once $K^\theta > 20 C / (c_i C(1))$.
- **Formalized counterexamples**: `Papers.arxiv_2609_14471.coeffSErrTwo_bound_counterexample` and
  `Papers.arxiv_2609_14471.coeffSErrTwoTwo_bound_counterexample` in
  [`CoeffErrTwoCounterexample.lean`](Papers/arxiv_2609_14471/CoeffErrTwoCounterexample.lean).
- **Repaired statement**: Replacing $q_3^\varepsilon$ by $q^\varepsilon = (q_1 q_2 q_3)^\varepsilon$
  yields
  $$|E_2^{(i)}(q_1, q_2, q_3)| \ll_{\theta, \varepsilon} \frac{q^\varepsilon}{q}\left(\left(\frac{q_1}{R}\right)^\theta + \left(\frac{q_2}{Q}\right)^\theta\right) \ll \frac{q^\varepsilon}{q}\left(\frac{q}{Q}\right)^\theta,$$
  formalized in `abs_coeffSErrTwo_le`, `abs_coeffSErrTwo_le_of_le`, `abs_coeffSErrTwoTwo_le`, and
  `abs_coeffSErrTwoTwo_le_of_le` ([`CoeffBounds.lean`](Papers/arxiv_2609_14471/CoeffBounds.lean)), preserving the
  paper's subsequent bound $\frac{q^\varepsilon}{q}(q/Q)^\theta$.
