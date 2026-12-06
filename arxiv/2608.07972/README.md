# Analytic Continuation of Local Zeta Functions to a Slit Complex Plane: The One-Dimensional Case (`arXiv:2608.07972v1`)

Lean 4 formalization of the mathematical definitions, valid analytic reductions, smooth-case continuations, Section 4 regularity comparisons, and machine-checked counterexamples to the continuous-case continuation claims in `arXiv:2608.07972v1` (`KMN260808.tex`).

## Formalization Notes

Source: Joe Kamimoto, Hiromichi Mizuno, and Toshihiro Nose, *"Analytic continuation of local zeta functions to a slit complex plane: the one-dimensional case"*, `arXiv:2608.07972v1` (`KMN260808.tex`).

All counterexample and disproof theorems listed below are machine-checked in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the shared canonical carriers of `Papers.arxiv_2608_07972`.

---

### 1. Refuted Key Results (Section 2, Section 3, and Section 1)

### 1.1 Lemma 2.4 (`KMN260808.tex:481-485`) and Theorem 2.2 (`KMN260808.tex:429-436`)

- **Compiled statement**: Let $\psi : (0, \infty) \to \mathbb{R}$ be continuous with support contained in $(0, R)$ for some $R \in (0, 1)$, and suppose $\lim_{x \to +0} \psi(x)/x^a$ exists in $\mathbb{R}$. Lemma 2.4 (`KMN260808.tex:481-485`) asserts that for every $s_0$ with $\mathrm{Re}(s_0) > -a$, the Taylor series of $F(s) = \mathcal{M}[\psi](s)$ at $s_0$ has radius of convergence at least $|s_0 + a|$. Theorem 2.2 (`KMN260808.tex:429-436`) deduces that $\mathcal{M}[\psi](s)$ admits a holomorphic continuation to $\mathbb{C} \setminus (-\infty, -a]$.
- **Origin of discrepancy (`KMN260808.tex:766-805`)**: The first part of the proof (`KMN260808.tex:522-762`) establishes the Cauchy–Hadamard estimate when $\psi$ extends real-analytically near $0$, using a sectorial contour deformation where $M = \max_{z \in C} |\Psi(e^{-z})|$ is finite off the real axis. In the passage to general continuous $\psi$ on $[0, R)$ (`KMN260808.tex:766-805`), Weierstrass approximation is invoked for each $\epsilon > 0$ and $k \in \mathbb{N}$ to choose a polynomial $P$ with $|\psi(x) - P(x)| < (\mathrm{Re}(s_0))^{k+1} \epsilon^k$ on $[0, R]$, and the real-analytic estimate $\limsup_{k \to \infty} |G^{(k)}(s_0)/k!|^{1/k} \le 1/|s_0|$ is then applied to $G = \mathcal{M}[P]$ as though $P$ were independent of $k$. Because $P = P_k$ depends on $k$, its complex-domain bound $M_k = \max_{z \in C} |P_k(e^{-z})|$ can grow rapidly with $k$; conversely, for a $k$-independent polynomial $P$ with $\|\psi - P\|_{C([0, R])} < \eta$, the remainder bound yields $k$-th root limit $1/\mathrm{Re}(s_0)$ rather than $1/|s_0|$.
- **Explicit counterexample (`not_lemma_2_4`, `not_theorem_2_2` in `Papers/arxiv_2608_07972/Mellin.lean`)**: Take $a = 0$, $R = 1/2 \in (0, 1)$, and $r = 1/4$, and define (`oscillatingMellinKernel`)
  $$\psi(x) = x^{1/2} \cos(\log x) \left(1 - \frac{x}{r}\right) \quad \text{for } x \in (0, r), \qquad \psi(x) = 0 \quad \text{otherwise.}$$
  Then $\psi$ is continuous on $\mathbb{R}$ (hence on $(0, \infty)$), its topological support on $(0, \infty)$ is $(0, 1/4] \subset (0, 1/2)$, and $\lim_{x \to +0} \psi(x)/x^0 = 0$ exists. For real $t > 0$, direct integration gives
  $$\mathcal{M}[\psi](t) = \frac{r^{t + 1/2 + i}}{2(t + 1/2 + i)(t + 3/2 + i)} + \frac{r^{t + 1/2 - i}}{2(t + 1/2 - i)(t + 3/2 - i)},$$
  which has simple poles at $s = -\frac{1}{2} \pm i \in \mathbb{C} \setminus (-\infty, 0]$:
  - `Papers.arxiv_2608_07972.not_theorem_2_2` proves that `realMellin ψ` admits no holomorphic continuation to $\mathbb{C} \setminus (-\infty, 0]$.
  - `Papers.arxiv_2608_07972.not_lemma_2_4` proves that at $s_0 = 1 + 2i \in \mathrm{rightHalfPlane}\;0$ ($|s_0| = \sqrt{5}$), since $|(-\frac{1}{2} + i) - s_0| = \frac{\sqrt{13}}{2} < \sqrt{5}$, the Taylor series `taylorPowerSeries (realMellin ψ) s₀` has radius of convergence strictly less than $|s_0 + a|$.
- **Valid smooth counterpart**: When $\psi(x) = x^a u(x)$ with $u \in C^\infty(\mathbb{R})$ vanishing on $[R, \infty)$, holomorphic continuation to $\mathbb{C} \setminus (-\infty, -a]$ holds and is proved in `Papers.arxiv_2608_07972.slitContinuable_realMellin_of_smooth`.

### 1.2 Theorem 3.1 (`KMN260808.tex:828-834`) and Theorem 1.2 (`KMN260808.tex:278-307`)

- **Compiled statements**: Let $\delta > 0$ and let $f, \phi$ be real-valued continuous functions near $0$ with $f(0) = 0$, $f \in C^1((-\delta, \delta) \setminus \{0\})$, $f'(x) \neq 0$ for $x \neq 0$, and finite limits $\lim_{x \to \pm 0} f(x)/f'(x)$. Theorem 3.1 (`KMN260808.tex:828-834`) asserts that if $\mathrm{supp}(\phi)$ is sufficiently small, then $\mathcal{Z}(s) = \int_0^\infty |f(x)|^s \phi(x)\,dx$ admits a holomorphic continuation to $\mathbb{C} \setminus (-\infty, -c_0(f)]$, and Theorem 1.2 (`KMN260808.tex:278-307`) asserts the same for $Z_\phi(s; f) = \int_{\mathbb{R}} |f(x)|^s \phi(x)\,dx$.
- **Origin of discrepancy (`KMN260808.tex:861-863`)**: The change-of-variables reduction $\mathcal{Z}(s) = \mathcal{M}[\tilde{\phi}](s)$ with $\tilde{\phi}(u) = u (f^{-1})'(u) \phi(f^{-1}(u))$ and $\lim_{u \to +0} \tilde{\phi}(u) = 0$ (`KMN260808.tex:838-860`) is valid and formalized in `Papers.arxiv_2608_07972.oneSidedLocalZeta_eq_realMellin_pullback`, while the two-sided splitting (`KMN260808.tex:868-872`) is formalized in `Papers.arxiv_2608_07972.localZeta_eq_oneSided_add_neg`. However, the final step invokes Theorem 2.2 on the merely continuous function $\tilde{\phi}$.
- **Explicit counterexample (`not_theorem_3_1`, `not_theorem_1_2` in `Papers/arxiv_2608_07972/LocalZeta.lean`)**: Take $\delta = 1$ and $f(x) = x$, which satisfies all standing and local conditions (`Papers.arxiv_2608_07972.logDerivQuotientRegular_id`) and has $c_0(f) = 1$ (`Papers.arxiv_2608_07972.logCanonicalThreshold_id`). For any $r_0 > 0$, set $r = \min(r_0/2, 1/4) > 0$ and define (`localZetaBumpCounterexample`)
  $$\phi_r(x) = \max\!\left(0, 1 - \frac{|x|}{r}\right) + \psi_r(|x|).$$
  Then $\phi_r$ is continuous on $\mathbb{R}$, nonnegative everywhere with $\phi_r(0) = 1 > 0$, and compactly supported in $[-r, r] \subset (-r_0, r_0)$. Yet both $\mathcal{Z}(s)$ and $Z_{\phi_r}(s; f) = 2\mathcal{Z}(s)$ have simple poles at $s = -\frac{3}{2} \pm i \in \mathbb{C} \setminus (-\infty, -1]$, giving a counterexample to both Theorem 3.1 (`Papers.arxiv_2608_07972.not_theorem_3_1`) and Theorem 1.2 (`Papers.arxiv_2608_07972.not_theorem_1_2`). When $\phi$ is additionally $C^\infty$-smooth, continuation for $f(x) = x$ holds and is proved in `Papers.arxiv_2608_07972.slitContinuableENN_localZeta_id_of_smooth`.

---

### 2. Minor Statement Discrepancies Repaired Locally

### 2.1 Sign Factor in Smooth Mellin Integration by Parts (Eq. `(2.2)`, `KMN260808.tex:405-410`)

- **Compiled display**: Equation `(2.2)` writes $(-1)^k$ in front of $\frac{1}{(s+a)(s+a+1)\cdots(s+a+k)} \int_0^\infty x^{s+a+k} u^{(k+1)}(x)\,dx$.
- **Formalization note**: Performing $k + 1$ integrations by parts from $\int_0^\infty x^{s+a-1} u(x)\,dx$ introduces $k + 1$ sign flips, yielding $(-1)^{k+1}$ (for $k = 0$, $\int_0^\infty x^{s+a-1} u(x)\,dx = \frac{-1}{s+a} \int_0^\infty x^{s+a} u'(x)\,dx$). The exact $(-1)^{k+1}$ identity is proved for all $\mathrm{Re}(s) > -a$ in `Papers.arxiv_2608_07972.realMellin_smooth_ibp`.

### 2.2 Positivity Branch in Condition `(D) ⇒ (C)` (`KMN260808.tex:956-966`)

- **Compiled display**: Section 4 defines `(C)` as $f \in C^2((0, \delta))$, $f'(x) > 0$, and $f''(x) \ge 0$ on $(0, \delta)$, and `(D)` as $f \in C^2((0, \delta))$ and $f''(x) > 0$ on $(0, \delta)$ without repeating $f'(x) > 0$ or $f(x) > 0$, and states `(D) ⇒ (C)`.
- **Counterexample and adjusted formulation (`Papers/arxiv_2608_07972/Assumptions.lean`)**:
  - `Papers.arxiv_2608_07972.not_originCondD_imp_originCondC` verifies that $f(x) = x^2 - x$ on $(-1/2, 1/2)$ satisfies all Section 4 standing assumptions ($f \in C^1((-\delta, \delta) \setminus \{0\})$, continuous, $f(0) = 0$, and even $f'(x) \neq 0$) together with literal `OriginCondD f (1/2)` ($f''(x) = 2 > 0$), while $f'(x) = 2x - 1 < 0$ violates `OriginCondC f (1/2)`.
  - `Papers.arxiv_2608_07972.originCondD_imp_originCondC_of_pos` proves the intended positive-branch implication: if $f$ is continuous on $[0, \delta)$ with $f(0) = 0$ and $f(x) > 0$ on $(0, \delta)$, then `OriginCondD f δ` implies `OriginCondC f δ`.

## Source & Attribution

- **Title**: *Analytic continuation of local zeta functions to a slit complex plane: the one-dimensional case*
- **Author(s)**: Joe Kamimoto, Hiromichi Mizuno, Toshihiro Nose
- **Copyright**: Copyright © 2026 Joe Kamimoto, Hiromichi Mizuno, Toshihiro Nose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07972v1 (`arXiv:2608.07972v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

Every declaration in this package is proved under standard Lean axioms with zero external megatheorems and zero open-conjecture assumptions.

During formalization of Section 2 (`KMN260808.tex:766-805`), we identified a quantifier-order gap in the Weierstrass polynomial approximation step of Lemma 2.4: the approximating polynomial $P_k$ depends on the derivative order $k$, so its off-axis complex supremum cannot be treated as independent of $k$ when taking $\limsup_{k \to \infty}$. In fact, all four numbered continuation claims in the preprint — Lemma 2.4, Theorem 2.2, Theorem 3.1, and Theorem 1.2 — fail for continuous $\psi$ / $\phi$: even for the real-analytic phase $f(x) = x$ ($c_0(f) = 1$), there exist nonnegative continuous test functions $\phi$ of arbitrarily small compact support around $0$ with $\phi(0) = 1$ whose local zeta functions have simple poles at $s = -\frac{3}{2} \pm i \in \mathbb{C} \setminus (-\infty, -1]$.

Accordingly, this package formalizes:
1. All canonical carriers ($Z_\phi(s; f)$, $\mathcal{Z}(s)$, $c_0(f)$, $\mathcal{M}[\psi](s)$, Taylor series, and slit complex planes) and all valid upstream results across Sections 1–4, including convergence half-plane holomorphy, entirety when $f(0) \neq 0$, smooth integration-by-parts slit-plane continuation, the Section 3 change-of-variables pullback $\mathcal{Z}(s) = \mathcal{M}[\tilde{\phi}](s)$ with $\lim_{u \to +0} \tilde{\phi}(u) = 0$, and the complete Section 4 analysis of conditions `(A)`–`(D)`, flat functions $e^{-1/|x|^\alpha}$, and reverse-implication counterexamples.
2. Public machine-checked disproofs under standard Lean axioms of Lemma 2.4, Theorem 2.2, Theorem 3.1, and Theorem 1.2 under all Section 1 and Section 2 standing and local hypotheses, paired with public joint non-vacuity witnesses (`Papers.arxiv_2608_07972.logDerivQuotientRegular_id` and `Papers.arxiv_2608_07972.logDerivQuotientRegular_flatModel`).

Open questions posed in the text (`Question` environments at `KMN260808.tex:262`, `389`, and `1102`) are motivating research questions rather than theorem claims.

## Refuted Key Results

- **Lemma 2.4** (`KMN260808.tex:481-485`, `arXiv:2608.07972v1`): Refuted under all Section 2 standing and local hypotheses by `Papers.arxiv_2608_07972.not_lemma_2_4` (see `## Formalization Notes` §1.1). Using $\psi(x) = x^{1/2}\cos(\log x)(1 - 4x)\mathbf{1}_{(0, 1/4)}(x)$ ($a = 0$, $R = 1/2$) and $s_0 = 1 + 2i$, the Taylor series of $\mathcal{M}[\psi]$ at $s_0$ has radius of convergence $\le \sqrt{13}/2 < \sqrt{5} = |s_0 + a|$.
  - Downstream results not formalized (depend on refuted Lemma 2.4): None omitted without direct refutation — Theorem 2.2, Theorem 3.1, and Theorem 1.2 are each directly refuted on their own full hypotheses below.
- **Theorem 2.2** (`KMN260808.tex:429-436`, `arXiv:2608.07972v1`): Refuted under all Section 2 standing and local hypotheses by `Papers.arxiv_2608_07972.not_theorem_2_2` (see `## Formalization Notes` §1.1). Smooth counterpart proved in `Papers.arxiv_2608_07972.slitContinuable_realMellin_of_smooth`.
  - Downstream results not formalized (depend on refuted Theorem 2.2): None omitted without direct refutation — Theorem 3.1 and Theorem 1.2 are directly refuted below.
- **Theorem 3.1** (`KMN260808.tex:828-834`, `arXiv:2608.07972v1`): Refuted under all Section 1 and Section 3 standing and local hypotheses by `Papers.arxiv_2608_07972.not_theorem_3_1`, with standing-hypothesis non-vacuity witnessed by `Papers.arxiv_2608_07972.logDerivQuotientRegular_id` and `Papers.arxiv_2608_07972.logDerivQuotientRegular_flatModel` (see `## Formalization Notes` §1.2).
  - Downstream results not formalized (depend on refuted Theorem 3.1): None omitted without direct refutation — Theorem 1.2 is directly refuted below.
- **Theorem 1.2** (`KMN260808.tex:278-307`, `arXiv:2608.07972v1`): Refuted under all Section 1 standing and local hypotheses by `Papers.arxiv_2608_07972.not_theorem_1_2` (for $f(x) = x$ with $c_0(f) = 1$, and every $r_0 > 0$, exhibiting a nonnegative continuous $\phi$ with $\mathrm{supp}(\phi) \subset (-r_0, r_0)$ and $\phi(0) = 1$ whose local zeta function has poles at $s = -\frac{3}{2} \pm i \in \mathbb{C} \setminus (-\infty, -1]$; see `## Formalization Notes` §1.2). Smooth counterpart proved in `Papers.arxiv_2608_07972.slitContinuableENN_localZeta_id_of_smooth`.
  - Downstream results not formalized (depend on refuted Theorem 1.2): None.

## Module Layout & TeX-to-Lean Correspondence

| TeX Item (`KMN260808.tex`) | Module | Lean Declaration(s) | Status |
|:--- |:--- |:--- |:--- |
| Eq. `(1.1)` (`L160-163`), local zeta $Z_\phi(s; f)$ | `Basic.lean` | `localZeta`, `localZetaND`, `localZeta_eq_localZetaND_one` | Proved |
| Threshold $c_0(f)$ (`L174-179`) & half-plane holomorphy (`L171-183`) | `Basic.lean` | `logCanonicalThreshold`, `logCanonicalThreshold_id`, `localZeta_differentiableOn_rightHalfPlane` | Proved |
| Nonvanishing origin $f(0) \neq 0 \Rightarrow c_0(f) = \infty$ & entire (`L206-208`) | `Basic.lean` | `logCanonicalThreshold_eq_top_of_ne_zero`, `localZeta_differentiable_of_ne_zero` | Proved |
| Theorem 1.2 (`L278-307`) | `LocalZeta.lean` | `not_theorem_1_2`, `logDerivQuotientRegular_id`, `slitContinuableENN_localZeta_id_of_smooth` | Refuted (smooth case proved) |
| Eq. `(2.1)` (`L370-373`) & $\psi = O(x^a)$ holomorphy (`L375-383`) | `Mellin.lean` | `realMellin`, `realMellin_differentiableOn_rightHalfPlane` | Proved |
| Eq. `(2.2)` & smooth Mellin continuation (`L396-424`) | `Mellin.lean` | `realMellin_smooth_ibp`, `slitContinuable_realMellin_of_smooth` | Proved (with `(-1)^(k+1)` sign) |
| Theorem 2.2 (`L429-436`) | `Mellin.lean` | `not_theorem_2_2`, `oscillatingMellinKernel` | Refuted |
| Section 2 Remark `(A) ↔ (B) ⇒ (C)` (`L438-455`) | `Mellin.lean` | `MellinCondA`, `MellinCondB`, `MellinCondC`, `mellinCondA_iff_mellinCondB`, `mellinCondB_imp_mellinCondC`, `exists_mellinCondC_not_mellinCondA` | Proved |
| Eq. `(2.3)` & radius $\ge a + \mathrm{Re}(s_0)$ (`L465-476`) | `Mellin.lean` | `taylorPowerSeries`, `le_radius_taylorPowerSeries_of_differentiableOn_rightHalfPlane` | Proved |
| Lemma 2.4 (`L481-485`) | `Mellin.lean` | `not_lemma_2_4` | Refuted |
| Eqs. `(2.5)` & `(2.6)` (`L510-520`) | `Mellin.lean` | `iteratedDeriv_realMellin_eq_log_integral`, `iteratedDeriv_realMellin_eq_exp_integral` | Proved |
| Eq. `(3.1)` (`L814-822`) & Eq. `(3.4)` (`L868-872`) | `Basic.lean` | `oneSidedLocalZeta`, `oneSidedLocalZeta_differentiableOn_rightHalfPlane`, `localZeta_eq_oneSided_add_neg` | Proved |
| Theorem 3.1 (`L828-834`) & Eqs. `(3.2)`–`(3.3)` (`L845-860`) | `LocalZeta.lean` | `not_theorem_3_1`, `pullbackMellinKernel`, `oneSidedLocalZeta_eq_realMellin_pullback`, `logDerivQuotientRegular_limit_pos_eq_zero` | Pullback proved; Thm 3.1 refuted |
| Non-flat $f(x) = x^m u(x)$ (`L890-905`) | `Assumptions.lean` | `nonflat_logDerivQuotientRegular` | Proved |
| Flat model Eq. `(4.1)` (`L924-936`, `971`) | `Assumptions.lean` | `flatModel`, `logDerivQuotientRegular_flatModel`, `logCanonicalThreshold_flatModel`, `originCondD_flatModel` | Proved |
| Section 4 Conditions `(A)`–`(D)` (`L945-966`) | `Assumptions.lean` | `OriginCondA`, `OriginCondB`, `OriginCondC`, `OriginCondD`, `originCondB_imp_originCondA`, `originCondC_imp_originCondB`, `not_originCondD_imp_originCondC`, `originCondD_imp_originCondC_of_pos` | Proved (`(D) ⇒ (C)` repaired with counterexample) |
| Section 4 Separations `(A) ⇏ (B)`, `(B) ⇏ (C)`, `(C) ⇏ (D)` (`L980-1096`) | `Assumptions.lean` | `exists_originCondA_not_originCondB`, `exists_originCondB_not_originCondC`, `exists_originCondC_not_originCondD` | Proved |
