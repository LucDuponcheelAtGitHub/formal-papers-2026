# Weak Inhomogeneous Poissonian Pair Correlation and Equidistribution (`arXiv:2607.10773`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Weak Inhomogeneous Poissonian Pair Correlation and Equidistribution*
- **Author(s)**: Zhiqin Tang, Qing-Long Zhou
- **Copyright**: Copyright © 2026 Zhiqin Tang, Qing-Long Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10773 (`arXiv:2607.10773v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This folder formalizes `WPPC-TZ.tex` in Lean 4 inside `namespace Papers.arxiv_2607_10773` on shared canonical carriers (`PaperLib.NumberTheory.Equidistribution.Basic`, `UnitAddCircle`, `Measure.infinitePi`, `PaperLib.Probability.Concentration.Bennett`, `PaperLib.Probability.Independence.BorelCantelli`, and `TauCeti.MeasureTheory.Function.Lp.Translation`).

- **Main results formalized**: Theorem 1.1 (`exists_hasWeakInhomPPC_and_not_hasInhomPPC`), Lemma 3.1 (`ae_tendsto_weakPairCorrFn_of_iIndep_dist`), Theorem 1.2 (`exists_hasWeakInhomPPC_and_not_isEquidistributedModOne`), Theorem 1.3 (`exists_hasWeakInhomPPC_and_not_hasWeakInhomPPC`), together with all supporting definitions, bridges, integral characterizations, grid discrepancy bounds, and $L^2$ autocorrelation results.
- **Figures & open questions**: Figure 1 and Figure 2 in `WPPC-TZ.tex` summarize prior literature relations (`[HZ24]`, `[HZ25]`, `[Ste17]`, `[Ste20]`, `[W22]`), Theorems 1.1–1.3, and two open questions marked `?` in Figure 2 and `WPPC-TZ.tex:213–214` (whether $\gamma$-PPC implies weak $\gamma$-PPC, and whether equidistribution implies weak $\gamma$-PPC).
- **Source discrepancies & repairs**: Three intermediate statement/proof discrepancies in `WPPC-TZ.tex` are witnessed by compiling counterexamples on genuine carriers and sharply repaired in full without affecting Theorems 1.1–1.3 or Lemma 3.1 (see [Formalization Notes](#formalization-notes)).

---

## Module Map

| Module | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2607_10773/Defs.lean) | §§1.1–1.2 (Eq. (1.1), Eq. (1.2)), §2 (Eq. (2.1)), §3 (Footnote 1) | `weakPairCorrFn`, `circleWeakPairCorrFn`, `HasInhomPPC`, `HasWeakInhomPPC`, `localCountFn`, `localCountIntegral`, `HasDistFunOnUnit`, `HasAsymptoticDistFun`, `IsAbsContDistFunWithDensity`, `periodicUnitExt` |
| [SubseqSandwich.lean](Papers/arxiv_2607_10773/SubseqSandwich.lean) | §3 (Proof of Lemma 3.1, subsequence step), §4 (Proof of Theorem 1.3, subsequence step) | `tendsto_circleWeakPairCorrFn_of_subseq`, `tendsto_weakPairCorrFn_of_subseq` |
| [IntegralCriterion.lean](Papers/arxiv_2607_10773/IntegralCriterion.lean) | §2, Lemma 2.1 (repaired) | `localCountIntegral_eq_sum`, `localCountIntegral_eq_integral_circleWeakPairCorrFn`, `tendsto_localCountIntegral_of_forall_Ioc`, `tendsto_circleWeakPairCorrFn_iff_tendsto_localCountIntegral` |
| [InterleavedDiscrepancy.lean](Papers/arxiv_2607_10773/InterleavedDiscrepancy.lean) | §2, interleaved sequence & Lemma 2.2 | `interleavedSeq`, `not_circleHasInhomPPC_interleavedSeq`, `gridInterval`, `gridMesh`, `gridPairs`, `ae_grid_discrepancy` |
| [WeakVsStrongPPC.lean](Papers/arxiv_2607_10773/WeakVsStrongPPC.lean) | §2, Lemmas 2.3–2.4 & Proof of Theorem 1.1 | `closedBall_grid_sandwich`, `ae_tendsto_iSup_localCountFn`, `ae_tendsto_localCountIntegral`, `ae_circleHasWeakInhomPPC_interleavedSeq`, `exists_hasWeakInhomPPC_and_not_hasInhomPPC` |
| [Autocorrelation.lean](Papers/arxiv_2607_10773/Autocorrelation.lean) | §3, $L^2$ lift, autocorrelation density & Eq. (3.1) | `circleLiftDensity`, `memLp_circleLiftDensity`, `circleAutocorr`, `continuous_circleAutocorr`, `unitDensityMeasure`, `map_eq_unitDensityMeasure_of_hasDistFunOnUnit`, `integral_weakPairCorrFn_eq`, `tendsto_integral_weakPairCorrFn` |
| [IIDPairCorr.lean](Papers/arxiv_2607_10773/IIDPairCorr.lean) | §3, Lemma 3.1 (repaired variance bound) | `variance_weakPairCorrFn_le_explicit`, `variance_weakPairCorrFn_le`, `ae_tendsto_weakPairCorrFn_of_iIndep_dist` |
| [NonEquidistributed.lean](Papers/arxiv_2607_10773/NonEquidistributed.lean) | §3, Cases 1–2 & Proof of Theorem 1.2 | `twoBoxDensity`, `case1Density`, `case2Density`, `twoBoxDensity_isAbsContDistFunWithDensity`, `exists_hasWeakInhomPPC_and_not_isEquidistributedModOne` |
| [ParameterIndependence.lean](Papers/arxiv_2607_10773/ParameterIndependence.lean) | §4, prefix-consistent `blockSeq` & Proof of Theorem 1.3 (Step 1) | `blockSeq`, `blockSeq_firstHalf`, `blockSeq_secondHalf`, `not_circleHasWeakInhomPPC_blockSeq` |
| [ParameterIndependenceMain.lean](Papers/arxiv_2607_10773/ParameterIndependenceMain.lean) | §4, Proof of Theorem 1.3 (Step 2) | `cumLen_sq_ratio_tendsto`, `ae_circleHasWeakInhomPPC_blockSeq`, `exists_hasWeakInhomPPC_and_not_hasWeakInhomPPC` |
| [Errata.lean](Papers/arxiv_2607_10773/Errata.lean) | Counterexamples for Lemma 2.1, Lemma 3.1 proof, §4 Eq. (4.1) | `erratum1_counterexample`, `erratum2_standing_hypotheses`, `erratum2_variance_ge`, `erratum2_variance_lower_bound`, `erratum3_block_prefix_incompatible` |
| [../arxiv-2607.10773.lean](Papers/arxiv_2607_10773/) | Top-level paper entry module | Publicly imports all 11 modules above |

## Formalization Notes

This document records three intermediate mathematical discrepancies identified while formalizing Zhiqin Tang and Qing-Long Zhou, *Weak Inhomogeneous Poissonian Pair Correlation and Equidistribution* (`arXiv:2607.10773`, `WPPC-TZ.tex`). Each discrepancy is witnessed by a compiling counterexample on the formalization's canonical carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [Errata.lean](Papers/arxiv_2607_10773/Errata.lean), paired with a sharp repair that preserves all main results of the paper (`Theorem 1.1`, `Theorem 1.2`, `Theorem 1.3`, and `Lemma 3.1`).

---

### 1. Fixed-$s$ Equivalence in Lemma 2.1 (`WPPC-TZ.tex:320–327`)

- **Source statement**: Lemma 2.1 states that for a sequence $(x_n)_{n \in \mathbb{N}} \subseteq \mathbb{T}$ and *fixed* $0 < \delta < 1$, $s > 0$, and $\gamma \in (0, 1/2]$,
  1. $\lim_{N \to \infty} R_N(\gamma, s, \delta) = 2s$, and
  2. $\lim_{N \to \infty} I_N(\gamma, s, \delta) = s^2$
  are equivalent.
- **Discrepancy**: Because $I_N(\gamma, s, \delta) = \int_0^s R_N(\gamma, u, \delta)\,du$ for all sufficiently large $N$, convergence of $R_N(\gamma, s, \delta) \to 2s$ at a single fixed $s > 0$ does not determine the integral $\int_0^s R_N(\gamma, u, \delta)\,du$ when $R_N(\gamma, u, \delta)$ stays larger on $(0, s]$ (and likewise convergence of $I_N(\gamma, s, \delta) \to s^2$ at a single $s > 0$ does not allow differentiating back to $R_N$).
- **Counterexample (`Papers.arxiv_2607_10773.erratum1_counterexample`)**: Define `erratum1Seq : ℕ → UnitAddCircle` by $x_n = 1/4$ when $n$ is a perfect square and $x_n = 0$ otherwise, with $\gamma = 1/4$, $\delta = 1/2$, and $s = 1/2$. Then for all $u \in (0, 1/2]$ and $N \ge 5$,
  $$R_N(1/4, u, 1/2) = \frac{\lfloor \sqrt{N} \rfloor (N - \lfloor \sqrt{N} \rfloor)}{N^{3/2}} \to 1 = 2 \cdot \frac{1}{2},$$
  whereas $I_N(1/4, 1/2, 1/2) = \int_0^{1/2} R_N(1/4, u, 1/2)\,du \to \frac{1}{2} \ne \left(\frac{1}{2}\right)^2$.
- **Sharp repair ([IntegralCriterion.lean](Papers/arxiv_2607_10773/IntegralCriterion.lean))**:
  - `Papers.arxiv_2607_10773.tendsto_localCountIntegral_of_forall_Ioc`: if $R_N(\gamma, u, \delta) \to 2u$ for every $u \in (0, s]$, then $I_N(\gamma, s, \delta) \to s^2$.
  - `Papers.arxiv_2607_10773.tendsto_circleWeakPairCorrFn_iff_tendsto_localCountIntegral`: over all $s > 0$ jointly, weak inhomogeneous $\gamma$-PPC (`∀ s > 0, R_N(γ, s, δ) → 2s`) is equivalent to `∀ s > 0, I_N(γ, s, δ) → s^2`.

---

### 2. Variance Decay Exponent in the Proof of Lemma 3.1 (`WPPC-TZ.tex:612–618`)

- **Source statement**: In the proof of Lemma 3.1, the variance of $R_N(\gamma, s, \delta)$ for i.i.d. random variables $(x_n)_{n \ge 1}$ with $L^2([0, 1])$ density $g$ is bounded as
  $$\mathrm{Var}\bigl(R_N(\gamma, s, \delta)\bigr) \ll \frac{1}{N^{2 - \delta}} \mathbb{E}\bigl[R_N(\gamma, s, \delta)\bigr] \ll \frac{1}{N^{2 - \delta}}.$$
- **Discrepancy**: For a uniform density $g \equiv 1$ on $[0, 1]$, disjoint pairs $(m, n)$ and $(i, j)$ are independent and overlapping three-index pairs $(i, m, n)$ have zero covariance because all marginals of $x_m - x_n$ are uniform on $\mathbb{T}$. For general non-uniform densities $g \in L^2([0, 1])$, however, the conditional hit probability $h(u) = \mathbb{P}(\|u - X - \gamma\| \le s / N^\delta)$ depends nontrivially on $u$, so for bounded non-uniform densities (such as `erratum2Density`) the $\Theta(N^3)$ overlapping three-index pairs contribute a positive Hájek-projection term of order $\Theta(N^3 \cdot (s / N^\delta)^2) / N^{4 - 2\delta} = \Theta(N^{-1}) = N^{1 - \delta} \cdot N^{-(2 - \delta)} \gg N^{-(2 - \delta)}$. For general $g \in L^2([0, 1])$, bounding overlapping covariances by $O(N^{-\delta})$ gives the upper bound $O(N^3 \cdot N^{-\delta}) / N^{4 - 2\delta} = O(N^{-(1 - \delta)})$.
- **Counterexample (`Papers.arxiv_2607_10773.erratum2_variance_ge`, `Papers.arxiv_2607_10773.erratum2_variance_lower_bound`)**: Take $g = 2 \cdot \mathbf{1}_{[0, 1/2)}$ (`erratum2Density`), $\gamma = 1/8$, $\delta = 1/2$, and $s = 1/32$. Theorem `erratum2_standing_hypotheses` verifies every hypothesis of Lemma 3.1, theorem `erratum2_variance_ge` proves via the Hájek projection that
  $$\mathrm{Var}\bigl[R_N(1/8, 1/32, 1/2); \mathbb{P}\bigr] \ge \frac{1}{8192\, N} \qquad \text{for all } N \ge 2,$$
  and theorem `erratum2_variance_lower_bound` proves that no constant $C \in \mathbb{R}$ satisfies $\mathrm{Var}[R_N; \mathbb{P}] \le C / N^{3/2}$ eventually as $N \to \infty$ (since $N^{-1} / N^{-(2 - \delta)} = N^{1 - \delta} \to \infty$ for $\delta = 1/2$).
- **Sharp repair ([IIDPairCorr.lean](Papers/arxiv_2607_10773/IIDPairCorr.lean))**:
  - `Papers.arxiv_2607_10773.variance_weakPairCorrFn_le`: proves the general $L^2([0, 1])$ variance upper bound $\mathrm{Var}[R_N(\gamma, s, \delta); \mathbb{P}] \le C / N^{1 - \delta}$ for all $N \ge 1$.
  - `Papers.arxiv_2607_10773.ae_tendsto_weakPairCorrFn_of_iIndep_dist`: replaces $N_m = m^2$ with the polynomial subsequence $M_m = (m + 1)^k$ where $k = \lceil 2 / (1 - \delta) \rceil + 1$, giving Chebyshev tail bounds $\ll m^{-2}$, Borel--Cantelli convergence along $M_m$, and full convergence via `tendsto_weakPairCorrFn_of_subseq` (`M_{m+1}/M_m \to 1`). Thus the statement of Lemma 3.1 holds in full.

---

### 3. Prefix Compatibility of Eq. (4.1) in Section 4 (`WPPC-TZ.tex:697–775`)

- **Source statement**: In Section 4 (Proof of Theorem 1.3), each level $N \ge 1$ defines $K_N = \lfloor N^{\delta/(1-\delta)} \rfloor$, $M_N = 2 N K_N$, sub-blocks $\mathcal{B}_{N,k}$ of $N$ copies of $x_k$ followed by $N$ copies of $x_k + \gamma_2$, and concatenations $B_N = (\mathcal{B}_{N,1}, \dots, \mathcal{B}_{N,K_N})$, claiming an infinite sequence $\mathcal{Y} = (y_n)_{n \ge 1}$ satisfying `(y_1, ..., y_{M_N}) = B_N` for all $N \ge 1$ (Eq. (4.1)).
- **Discrepancy**: The inductive extension inserts entries into the middle of earlier sub-blocks ($\mathcal{B}_{N,1}$ grows from $(x_1, x_1 + \gamma_2)$ at $N = 1$ to $(x_1, x_1, x_1 + \gamma_2, x_1 + \gamma_2)$ at $N = 2$), which shifts existing indices rather than extending by a tail. Already at $1$-based index $2$ (0-based index $1$), $B_1$ places $x_1 + \gamma_2$ whereas $B_2$ places $x_1$, which cannot both match $y_2$ since $\gamma_2 \in (0, 1/2]$ is nonzero in $\mathbb{T}$.
- **Counterexample (`Papers.arxiv_2607_10773.erratum3_block_prefix_incompatible`)**: Formalizes `paperLevelBlock δ γ₂ x N` literally from `WPPC-TZ.tex:697–709` and proves that for every $\delta \in (0, 1)$, $\gamma_2 \in (0, 1/2]$, and $x : \mathbb{N} \to \mathrm{UnitAddCircle}$, no sequence $y : \mathbb{N} \to \mathrm{UnitAddCircle}$ satisfies `y j = (paperLevelBlock δ (γ₂ : UnitAddCircle) x N)[j]` for all $N \ge 1$ and $j < M_N$.
- **Sharp repair ([ParameterIndependence.lean](Papers/arxiv_2607_10773/ParameterIndependence.lean) and [ParameterIndependenceMain.lean](Papers/arxiv_2607_10773/ParameterIndependenceMain.lean))**:
  - `Papers.arxiv_2607_10773.blockSeq`: defines a truly prefix-compatible infinite sequence by concatenating disjoint dyadic stages $j = 0, 1, 2, \dots$ sequentially, where stage $j$ consists of $K_j = \lfloor (2^j)^{\delta/(1-\delta)} \rfloor$ fresh sub-blocks, each containing $2^j$ copies of $x_b$ followed by $2^j$ copies of $x_b + \gamma_2$.
  - Step 1 (`not_circleHasWeakInhomPPC_blockSeq`) evaluates along stage boundaries $N^{(m)}$ where stage $m - 1$ occupies a constant positive fraction of $N^{(m)}$ and contributes $\asymp (N^{(m)})^{2-\delta}$ pairs with difference $\gamma_2$; Step 2 (`ae_circleHasWeakInhomPPC_blockSeq`) evaluates along quadratic sub-block indices $t_m = (m + 1)^2$ (`cumLen δ ((m + 1) ^ 2)`) using the $O(1 / t_m)$ off-block variance bound (`variance_offBlockPairCorr_le_div`), Chebyshev's inequality, Borel--Cantelli, and the dense-ratio sandwich lemma (`tendsto_circleWeakPairCorrFn_of_subseq`) to prove weak $\gamma_1$-PPC almost surely, establishing Theorem 1.3 (`exists_hasWeakInhomPPC_and_not_hasWeakInhomPPC`).
