# Exact Renewal Laws for Minimal Common-Denominator Profiles (`arXiv:2608.06299v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sanghoon Kwon, *Exact Renewal Laws for Minimal Common-Denominator Profiles in Simultaneous Laurent-Series Approximation* (`arXiv:2608.06299v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below record minor statement discrepancies observed while formalizing Sanghoon Kwon, *Exact Renewal Laws for Minimal Common-Denominator Profiles in Simultaneous Laurent-Series Approximation* (`arXiv:2608.06299v1`, August 6, 2026) in Lean 4 under standard Lean axioms. All numbered theorems, propositions, lemmas, and corollaries of `arXiv:2608.06299v1` hold without modification; the single discrepancy below concerns an unnumbered motivational display in Section 6.

### 1. Exact-Degree Guard in the Section 6 Kernel-Indexing Display (`arXiv:2608.06299v1`, Section 6, lines 1715–1729)

- **Source text (`arXiv:2608.06299v1`, Section 6, lines 1715–1729)**:
  After defining $\mathcal{L}_r(N)$ as the least integer $0 \le \ell \le N$ for which there exist $a_0, \dots, a_\ell \in \mathbb{F}_q$ with $a_\ell \neq 0$ satisfying $\sum_{k=0}^{\ell} a_k u_{j+k}^{(i)} = 0$ for all $1 \le i \le r$ and $1 \le j \le N - \ell$, the prose writes:
  > A recurrence polynomial of degree $\ell$ for the first $N$ vectors belongs to $\mathcal{K}_{\ell+1}^{(r)}(N-\ell)$, whereas every nonzero element of this kernel supplies a recurrence polynomial of degree at most $\ell$. Putting $d=\ell+1$ therefore gives the exact indexing relation
  > $$\mathcal{L}_r(N) = \min_{\substack{1 \le d \le N+1 \\ \mathcal{K}_d^{(r)}(N-d+1) \neq 0}} (d - 1).$$

- **Note**:
  Because $\mathcal{K}_d^{(r)}(N - d + 1) \subseteq V_d = \{Q \in \mathbb{F}_q[t] : \deg Q < d\}$ contains polynomials of degree strictly less than $d - 1$, a nonzero polynomial $Q \in \mathcal{K}_d^{(r)}(N - d + 1)$ with $k = \deg Q < d - 1$ cancels only the first $N - d + 1$ negative coefficients rather than the $N - k$ negative coefficients required for a degree-$k$ recurrence of the first $N$ vectors (and cannot serve as a degree-$(d - 1)$ recurrence because its $t^{d-1}$ coefficient vanishes, violating $a_\ell \neq 0$). Consequently, the unguarded minimum over $\mathcal{K}_d^{(r)}(N - d + 1) \neq 0$ can be strictly smaller than $\mathcal{L}_r(N)$ whenever a leading zero occurs in the prefix.

  Note that neither Proposition 6.1 (Profile correspondence), Proposition 6.2 (Exact record duality), nor Proposition 1.4 (Exact profile–complexity dualities) uses this unguarded display in its proof; all three propositions hold unconditionally as stated in `arXiv:2608.06299v1`.

- **Concrete counterexample on canonical carriers (`Papers/arxiv_2608_06299/JointComplexity.lean`)**:
  Take $q = 2$ ($\mathbb{F}_2 = \mathrm{ZMod}\ 2$), $r = 1$, $N = 2$, and the irrational fractional Laurent series
  $$\alpha = [0; t^2, t, t, \dots] \in \mathfrak{p} \subset \mathbb{F}_2(\!(t^{-1})\!)$$
  (`Papers.arxiv_2608_06299.counterexampleSeriesZModTwo`), which satisfies all standing paper assumptions ($\alpha \in \mathfrak{p}$ and $m_1(Q) < \infty$ for every nonzero $Q \in \mathbb{F}_2[t]$). Its first two negative-power coefficients are $u_1 = 0$ and $u_2 = 1$:
  - For $\ell = 0$, $(u_1, u_2) \neq (0, 0)$, so $\mathcal{L}_1(2) \neq 0$.
  - For $\ell = 1$, a polynomial $a_0 + a_1 t$ with $a_1 \neq 0$ must satisfy $a_0 u_1 + a_1 u_2 = a_1 = 0$, which is impossible; hence $\mathcal{L}_1(2) = 2$.
  - At $d = 2$, however, $N - d + 1 = 1$, and the constant polynomial $Q(t) = 1 \in V_2$ satisfies $[t^{-1}](1 \cdot \alpha) = u_1 = 0$, so $1 \in \mathcal{K}_2^{(1)}(1) \neq 0$, giving
    $$\min_{\substack{1 \le d \le 3 \\ \mathcal{K}_d^{(1)}(3 - d) \neq 0}} (d - 1) = 1 \neq 2 = \mathcal{L}_1(2).$$
  This counterexample is machine-checked in `Papers.arxiv_2608_06299.inline_kernel_min_counterexample`.

- **Amended kernel-indexing identity (`Papers/arxiv_2608_06299/JointComplexity.lean`)**:
  Restricting the kernel condition to nonzero polynomials of exact degree $d - 1$ (equivalently $\mathcal{K}_d^{(r)}(N - d + 1) \not\subseteq V_{d-1}$) restores the exact identity for all $N \ge 0$:
  $$\mathcal{L}_r(N) = \min\bigl\{d - 1 : 1 \le d \le N + 1,\ \exists\, Q \in \mathcal{K}_d^{(r)}(N + 1 - d),\ Q \neq 0 \wedge \deg Q = d - 1\bigr\},$$
  formalized in `Papers.arxiv_2608_06299.jointLinComplexity_eq_sInf_hankelKernel_exactDeg` and `Papers.arxiv_2608_06299.jointLinComplexity_eq_sInf_image_hankelKernel_exactDeg`.

## Source & Attribution

- **Title**: *Exact renewal laws for minimal common-denominator profiles in simultaneous Laurent-series approximation*
- **Author(s)**: Sanghoon Kwon
- **Copyright**: Copyright © 2026 Sanghoon Kwon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06299 (`arXiv:2608.06299v1`, 2026-08-06); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All results of `arXiv:2608.06299v1` (Sections 1–6: deterministic Hankel kernels, minimal common-denominator profiles, fixed-denominator cancellation, best-depth slope, one-series continued-fraction dictionary, stopping-time fresh-residual renewal, projective renewal marks and plateau lengths, shifted stopping times, positive-jump clock law and uniform tail bound, exact two-series clock, finite-time binomial law, strong law, central limit theorem, law of the iterated logarithm, attained-length density and spacing, joint linear-complexity dualities, and the explicit $\mathbb{F}_2$ example) are formalized on canonical shared carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Base field & Laurent series**: arbitrary finite field `(F : Type*) [Field F] [Fintype F]` ($q = |F|$), `LaurentSeries F` (`= HahnSeries ℤ F`), `LaurentSeries.FracIdeal F` ($\mathfrak{p} = t^{-1} F[\![t^{-1}]\!]$ with valuation topology and normalized additive Haar probability measure `LaurentSeries.haarFracIdeal F` in `PaperLib.RingTheory.LaurentSeries.ContinuedFractionMetric`), and `LaurentSeries.cfPartialQuot`/`cfDen`/`cfConv`/`cfLimit` (`PaperLib.RingTheory.LaurentSeries.{ContinuedFraction,ContinuedFractionAlg}`).
- **Projective spaces & probability**: `Polynomial.degreeLT F d`, `Projectivization F (Fin r → F)`, `MeasureTheory.Filtration`, `MeasureTheory.IsStoppingTime`, `MeasureTheory.condExp`, `ProbabilityTheory.bernoulliMeasure`, `ProbabilityTheory.binomial`, `ProbabilityTheory.gaussianReal 0 1`, and Khintchine/De Moivre–Laplace Bernoulli asymptotics (`PaperLib.Probability.Concentration.BernoulliLil`).

One unnumbered motivational display in Section 6 (characterizing $\mathcal{L}_r(N)$ via $\mathcal{K}_d^{(r)}(N - d + 1) \neq 0$ without an exact-degree condition) is refuted on an irrational $\mathbb{F}_2$ series and repaired with the exact-degree condition in `JointComplexity.lean`; see `## Formalization Notes`. Section 7 contains only open problems ("Further questions").

## Module Layout

| File | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2608_06299/Defs.lean) | Cancellation length, stacked Hankel matrices/kernels, $L_r(n)$, $M_D^{(r)}$, $Q_n$, $T_n$, $\rho_n^{(r)}$, $J_n^{(r)}$, $S_j$, $H_j$, $\Delta_n^{(r)}$, $\mathcal{S}_n^{(r)}$, $\tau_{n, j}$, $I_n$, $\mathcal{L}_r(N)$, $R_D^{(r)}$ |
| [Slope.lean](Papers/arxiv_2608_06299/Slope.lean) | Product Haar measure on $\mathfrak{p}^r$, fixed-denominator cancellation, a.s. finiteness, expected kernel counts, $\mathcal{S}_n^{(r)}$ tail bound, best-depth slope $M_D^{(r)} / D \to 1 / r$ |
| [OneSeries.lean](Papers/arxiv_2608_06299/OneSeries.lean) | $r = 1$ continued-fraction dictionary, Haar cylinder formula, i.i.d. geometric partial-quotient degrees, Khinchin spacing law |
| [Filtration.lean](Papers/arxiv_2608_06299/Filtration.lean) | Coefficient filtration $(\mathcal{F}_N)_{N \ge 0}$, stopping time $T_n$, $\mathcal{F}_{T_n}$-measurability of $Q_n$, fresh residual conditional uniformity |
| [Renewal.lean](Papers/arxiv_2608_06299/Renewal.lean) | Exact marked renewal: i.i.d. uniform $(\rho_n^{(r)})$, i.i.d. Bernoulli $(J_n^{(r)})$, conditional uniformity of $[\rho_n^{(r)}]$ given $J_n^{(r)} = 1$ |
| [Plateaux.lean](Papers/arxiv_2608_06299/Plateaux.lean) | Almost-sure finiteness of $S_j$, joint $(H_j, \Xi_j)$ cylinder factorization, i.i.d. geometric plateau lengths $H_j$, $\mathbb{E}[H_j] = 1 / (1 - q^{-r})$ |
| [RenewalMarks.lean](Papers/arxiv_2608_06299/RenewalMarks.lean) | I.i.d. uniform projective marks $\Xi_j \in \mathbb{P}^{r-1}(\mathbb{F}_q)$, full independence from $(H_j)_{j \ge 1}$, $r = 1$ projective space |
| [ShiftedStopping.lean](Papers/arxiv_2608_06299/ShiftedStopping.lean) | Shifted filtration $\mathcal{G}_{n, k} = \mathcal{F}_{T_n + k}$, freshness at shifted stopping times, kernel-growth stopping times $\tau_{n, j}$ |
| [JumpClock.lean](Papers/arxiv_2608_06299/JumpClock.lean) | Positive-jump clock law for $I_n$, uniform geometric jump tail bound, exact two-series ($r = 2$) clock specialization |
| [Density.lean](Papers/arxiv_2608_06299/Density.lean) | Exact $\mathrm{Bin}(N, 1 - q^{-r})$ law, SLLN, CLT, LIL for $C_N^{(r)}$, attained-length density $(1 - q^{-r}) / r$ and spacing, $\mathbb{F}_2$ joint non-vacuity |
| [JointComplexity.lean](Papers/arxiv_2608_06299/JointComplexity.lean) | Profile–complexity correspondence, Figure 3 shear and slope transfer, record-slack duality, exact-degree repair + $\mathbb{F}_2$ counterexample, short $\mathbb{F}_2$ marked profile |
| [../arxiv_2608_06299.lean](Papers/arxiv_2608_06299/) | Public umbrella module re-exporting all paper modules |

All modules compile inside `namespace Papers.arxiv_2608_06299`.
