# Inexact Proximal Point and Tseng Algorithms with Nonsummable Errors (`arXiv:2606.01536v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies found while formalizing `LMT2026.tex` (`arXiv:2606.01536v2`, submitted `2026-09-08`, updated `2026-09-09`). Each entry cites the exact compiled location, supplies a counterexample satisfying every standing assumption of the paper (formalized in `Papers/arxiv_2606_01536/Errata.lean`), and documents the amended Lean formulation.

---

### 1. Fixed-$\varepsilon$ inequality in Theorems 3 and 5 without $\varepsilon a \le \sigma$

- **Source location**: `LMT2026.tex`, Theorem 3 (Section 3) and Theorem 5 (Section 4).
- **Note**: For fixed parameters $\varepsilon, \delta > 0$, both theorems assume only local $R$-continuity of $A^{-1}$ (respectively, $(A+B)^{-1}$) at $0$—meaning there exists *some* $\sigma > 0$ such that the inclusion $\mathcal{A}(x) \subset \mathcal{A}(0) + \rho(\|x\|)\mathbb{B}$ holds for $\|x\| \le \sigma$—yet apply this inclusion at $x = -\varepsilon x^*$ without assuming $\varepsilon \|x^*\| \le \sigma$ or $\varepsilon a \le \sigma$ (where $a = \|\widetilde{x}\| = \|P_S(0)\|$), or global $R$-continuity at $0$. When $\varepsilon a > \sigma$ (even with $\delta = \varepsilon^2$), $\|-\varepsilon x^*\|$ can lie outside $[0, \sigma]$, in which case the fixed-$\varepsilon$ bound need not hold.
- **Counterexample (`Papers.arxiv_2606_01536.erratum_thm_prox_fixed_eps_counterexample` and `Papers.arxiv_2606_01536.erratum_thm_ita_fixed_eps_counterexample`)**:
  On $\mathcal{H} = \mathbb{R}$, define the continuous strictly increasing (hence maximally monotone) single-valued operator
  $$
    f(x):= \begin{cases}
      \frac{1}{99}x - \frac{2}{100}, & x \le \frac{99}{100}, \\
      x - 1, & x > \frac{99}{100}.
    \end{cases}
  $$
  Then $S = \mathrm{zer}(f) = \{1\}$ and $a = \|\widetilde{x}\| = 1$. On $[-\frac{1}{200}, \frac{1}{200}]$, $f(x) \in [-\frac{1}{200}, \frac{1}{200}]$ requires $x > \frac{99}{100}$, so $f^{-1}(u) = \{1 + u\}$ and $f^{-1}$ is $R$-Lipschitz at $0$ with radius $\sigma = \frac{1}{200}$ and modulus $\rho(r) = r$.
  - For IPPA with $A = f$, $\gamma = 1$, $\varepsilon = 0.03$, $\delta = \varepsilon^2 = 0.0009$, and exact steps $y_k = 0$, the Tikhonov zero solves $\frac{1}{99}x^* - 0.02 = -0.03 x^*$, giving $x^* = \frac{198}{397} \approx 0.49874 < \frac{1}{2}$, so $\limsup_{k\to\infty} d(x_k, S) = 1 - x^* > \frac{1}{2}$, whereas $\delta(1 + \gamma^{-1}\varepsilon^{-1}) + \rho(\varepsilon a) = 0.0009(1 + \frac{100}{3}) + 0.03 = 0.0609 < \frac{1}{2}$.
  - For ITA with $A = 0$, $B = f$ ($1$-Lipschitz and maximally monotone), $\gamma = \frac{1}{2}$, $\varepsilon = 0.03$, $\delta = \varepsilon^2$, and exact steps $t_k = 0$, we have $\gamma^2 L^2 = \frac{1}{4} \le 1 - 2\gamma\varepsilon = 0.97$ and the same $x^* < \frac{1}{2}$, giving $\limsup_{k\to\infty} d(x_k, S) > \frac{1}{2} > 0.0009(1 + \frac{400}{3}) + 0.03 = 0.1509$.
- **Formalized statement**: Require $\varepsilon a \le \sigma$ in `ippa_limsup_infDist_le` and `ita_limsup_infDist_le` (or global $R$-continuity in `ippa_limsup_infDist_le_of_globallyRContinuous` and `ita_limsup_infDist_le_of_globallyRContinuous`). For the $\varepsilon \to 0^+$ limit (`ippa_tendsto_zero_of_delta_sq` and `ita_tendsto_zero_of_delta_sq`), local $R$-continuity at $0$ suffices because $\varepsilon a \le \sigma$ holds eventually as $\varepsilon \to 0^+$.

---

### 2. Global Lipschitz continuity vs. star-contraction in Lemma 4

- **Source location**: `LMT2026.tex`, Lemma 4 (Section 4).
- **Note**: Lemma 4 states that the scalar map $x \mapsto \|T x - x^*\| : \mathcal{H} \to \mathbb{R}_+$ is $\kappa$-Lipschitz continuous with modulus $\kappa = \sqrt{1 - \gamma\varepsilon} < 1$, whereas its proof establishes only the star-contraction estimate $\|T x - x^*\| \le \kappa \|x - x^*\|$ relative to the unique fixed point $x^*$. Only this star-contraction inequality is used in the proof of Theorem 5.
- **Counterexample (`Papers.arxiv_2606_01536.erratum_lemma_ab_not_lipschitz`)**:
  On $\mathcal{H} = \mathbb{R}$, take $A \equiv 0$, $B(x) := \frac{1}{2}\max(x - 10, 0)$ (monotone and $L$-Lipschitz with $L = \frac{1}{2}$), $\gamma = 1$, and $\varepsilon = \frac{1}{4}$. Then $\gamma^2 L^2 = \frac{1}{4} \le \frac{1}{2} = 1 - 2\gamma\varepsilon$, $x^* = 0$ is the unique fixed point of $T$, and $\kappa = \sqrt{1 - \gamma\varepsilon} = \frac{\sqrt{3}}{2}$. Since $(I + \gamma\widetilde{A})^{-1} w = \frac{4}{5} w$, we obtain $T(10) = 8$ and $T(12) = \frac{49}{5}$, so
  $$
    \bigl|\|T(12) - x^*\| - \|T(10) - x^*\|\bigr| = \left|\frac{49}{5} - 8\right| = \frac{9}{5} > \sqrt{3} = \kappa |12 - 10|.
  $$
- **Formalized statement**: Formalize Lemma 4 in `norm_tsengOp_sub_le` as the star-contraction $\|T x - x^*\| \le \sqrt{1 - \gamma\varepsilon}\|x - x^*\|$ with $\sqrt{1 - \gamma\varepsilon} < 1$.

---

### 3. Omitted $\limsup_{k\to\infty}$ in the statement of Theorem 5

- **Source location**: `LMT2026.tex`, Theorem 5 (Section 4).
- **Note**: Unlike Theorem 3 and the conclusion of Theorem 5's own proof (which both conclude $\limsup_{k\to\infty} d(x_k, S) \le \dots$), the displayed estimates in the statement of Theorem 5 omit $\limsup_{k\to\infty}$ and write $d(x_k, S)$ unconditionally. At early indices such as $k = 0$, the initial distance $d(x_0, S)$ can be arbitrarily large.
- **Counterexample (`Papers.arxiv_2606_01536.erratum_thm_ita_no_limsup_counterexample`)**:
  On $\mathcal{H} = \mathbb{R}$, take $A \equiv 0$, $B = \mathrm{id}$ ($L = 1$, $S = \{0\}$, $(A+B)^{-1} = \mathrm{id}$ globally $R$-continuous at $0$), $\gamma = \frac{1}{2}$, $\varepsilon = \frac{1}{4}$, $\delta = \varepsilon^2 = \frac{1}{16}$, $t_k \equiv 0$, and $x_0 = 10$. All hypotheses hold, yet at $k = 0$, $d(x_0, S) = 10 > \frac{1}{16}(1 + 16) = \frac{17}{16}$.
- **Formalized statement**: Restore $\limsup_{k\to\infty}$ in `ita_limsup_infDist_le`, `ita_limsup_infDist_le_of_globallyRContinuous`, and `ita_tendsto_zero_of_delta_sq`.

## Source & Attribution

- **Title**: *Inexact Proximal Point and Tseng Algorithms with Nonsummable Errors to Solve Monotone Inclusions*
- **Author(s)**: Ba Khiet Le, Boris S. Mordukhovich, Michel A. Thera
- **Copyright**: Copyright © 2026 Ba Khiet Le, Boris S. Mordukhovich, Michel A. Thera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01536v2 (`arXiv:2606.01536v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers the definitions, theorems, lemmas, and finite-dimensional corollary in `LMT2026.tex` (`arXiv:2606.01536v2`, submitted `2026-09-08`, updated `2026-09-09`):

- **$R$-continuity and compact $R$-continuity (Section 2)**: explicit-modulus, $R$-Lipschitz, $R$-Hölder, compact $R$-continuity, Proposition 1, Theorem 1, Theorem 2, and the Tikhonov minimal-norm bound on real Hilbert spaces.
- **Inexact Proximal Point Algorithm (Section 3)**: the Tikhonov-regularized IPPA iteration `IsIPPASequence`, amended Theorem 3 for both fixed $(\varepsilon, \delta)$ (`ippa_limsup_infDist_le` requiring $\varepsilon a \le \sigma$, plus global-$R$-continuity variant `ippa_limsup_infDist_le_of_globallyRContinuous`) and $\delta = \varepsilon^2$ as $\varepsilon \to 0^+$ (`ippa_tendsto_zero_of_delta_sq`), and Remark 1(ii) (`ippa_finiteDimensional`).
- **Inexact Tseng Algorithm (Section 4)**: the regularized forward-backward-forward operator `tsengOp`, explicit resolvent-error vs. rewritten bounded-error formulations (`IsITASequence`, `IsITASequenceWithError`, `isITASequenceWithError_of_isITASequence`), amended Lemma 4 (`norm_tsengOp_sub_le`, star-contraction rather than global Lipschitz continuity), and amended Theorem 5 (`ita_limsup_infDist_le`, `ita_limsup_infDist_le_of_globallyRContinuous`, `ita_tendsto_zero_of_delta_sq`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or `sorry`. Concrete non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` verify that all main-theorem hypotheses are jointly consistent on nontrivial maximally monotone operators with nonzero minimal-norm solutions and nonsummable errors. Three mathematical statement discrepancies discovered during formalization (missing radius restriction $\varepsilon a \le \sigma$ in the fixed-$\varepsilon$ bounds of Theorems 3 and 5, global Lipschitz vs. star-contraction in Lemma 4, and omitted $\limsup_{k \to \infty}$ in Theorem 5) are amended in the main theorems and witnessed by compiling Lean counterexamples in `Papers/arxiv_2606_01536/Errata.lean` and `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2606_01536.lean` — Root export umbrella (`Papers.arxiv_2606_01536`).
- `Papers/arxiv_2606_01536/Preliminaries.lean` — Tikhonov operator $\widetilde{A} = A + \varepsilon I$, resolvent contraction, Tikhonov zero characterization, minimal-norm bound, and geometric `limsup` estimates.
- `Papers/arxiv_2606_01536/IPPA.lean` — Section 3 IPPA definitions, amended Theorem 3, Remark 1(ii), and `EuclideanSpace ℝ (Fin 2)` witness.
- `Papers/arxiv_2606_01536/ITA.lean` — Section 4 ITA definitions, rewriting bridge, amended Lemma 4, amended Theorem 5, and `EuclideanSpace ℝ (Fin 2)` witness.
- `Papers/arxiv_2606_01536/Errata.lean` — Compiling Lean 4 counterexamples for all statement discrepancies.
- `PaperLib/Optimization/PairMonotonicity/RContinuity.lean` — Existing reusable $R$-continuity and Theorem 1 infrastructure.
- `PaperLib/Optimization/PairMonotonicity/CompactRContinuity.lean` — Explicit-modulus $R$-continuity, compact $R$-continuity, Proposition 1, Theorem 2, and Tikhonov minimal-norm bound.
