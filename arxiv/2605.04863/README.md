# Update-Magnitude State Redistribution (UM-SRD): A Shut-off Extension of Weighted SRD for Cut-Cell Methods

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2605.04863v2` by Justo E. Karell.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing `arXiv:2605.04863v2` (`umsrd_draft_v1.tex`).

### 1. Normalization Weights in Steady-State Error Accumulation (Section 4.3, Corollary 1)

- **Source location**: `arXiv:2605.04863v2`, `umsrd_draft_v1.tex`, Section 4.3, proof of Proposition 3 (`\label{prop:srd-steady}`, lines 492–495) and statement and proof of Corollary 1 (`\label{cor:steady-accumulation}`, lines 504–522).
- **Statement in `arXiv:2605.04863v2`**:
  In the proof of Proposition 3, the neighborhood average over the merged two-cell stencil $\{j-1, j\}$ with cell widths $V_{j-1} = h$ and $V_j = \alpha h$ ($0 < \alpha < 1/2$) is written as
  \[
    \hat{Q}^* = \frac{h U_{j-1}^n + \alpha h U_j^n}{h + \alpha h} = (1 - \alpha) U_{j-1}^n + \alpha U_j^n.
  \]
  Corollary 1 then states that for initial discretization errors $\varepsilon_i = U_i^0 - u(x_i)$ of a smooth steady state, repeated application of SRD with zero flux updates yields
  \[
    U_{j-1}^N - u(x_{j-1}) = U_j^N - u(x_j) = (1 - \alpha)\varepsilon_{j-1} + \alpha \varepsilon_j.
  \]
- **Note**:
  1. *Conservative volume-weighted normalization*: For every $h > 0$ and $\alpha \in (0, 1/2)$, simplifying $h$ in the unweighted merged-cell average gives
     \[
       \frac{h U_{j-1}^n + \alpha h U_j^n}{h + \alpha h}
       = \frac{1}{1 + \alpha} U_{j-1}^n + \frac{\alpha}{1 + \alpha} U_j^n,
     \]
     which differs from $(1 - \alpha) U_{j-1}^n + \alpha U_j^n$ by $\frac{\alpha^2}{1 + \alpha}(U_{j-1}^n - U_j^n) \ne 0$ whenever $U_{j-1}^n \ne U_j^n$. Notably, Experiment 6 in Section 5.6 (lines 666–670) uses the exact denominator $1 + \alpha$: for $\alpha = 0.2$, $U_{j-1}^0 = 1.5$, and $U_j^0 = 2.5$, Experiment 6 reports $\hat{Q}^* = 1.6\overline{6} = 5/3 = (1.5 + 0.2 \times 2.5) / 1.2$, whereas $(1 - \alpha) U_{j-1}^0 + \alpha U_j^0 = 1.7 = 17/10$. More generally, no volume-conservative operator on cells of volumes $(h, \alpha h)$ can assign both cells the common value $(1 - \alpha) U_{j-1}^0 + \alpha U_j^0$ when $U_{j-1}^0 \ne U_j^0$, since doing so alters the neighborhood mass $h U_{j-1} + \alpha h U_j$ by $h \alpha^2 (U_j^0 - U_{j-1}^0)$.
     Under Berger–Giuliani monotone-weight overlapping SRD (`w_{-1,-1} = α` as in Lemma 1, where $\hat{Q}_j = (1 - \alpha) U_{j-1}^n + \alpha U_j^n$), cell $j - 1$ receives $\alpha U_{j-1}^n + (1 - \alpha)\hat{Q}_j$ rather than $\hat{Q}_j$, so $U_j^N - U_{j-1}^N = \alpha^{2N}(U_j^0 - U_{j-1}^0) \ne 0$ at every finite step $N \ge 1$, and as $N \to \infty$ both cells again converge to $\frac{1}{1 + \alpha} U_{j-1}^0 + \frac{\alpha}{1 + \alpha} U_j^0$.
     (Proposition 3's theorem statement itself — that $U^* = U^n$ and $U_{j-1}^n \ne U_j^n$ imply $U^{n+1} \ne U^n$ — remains valid under both SRD formulations.)
  2. *Reference steady-state values*: Subtracting $u(x_i)$ from equal cell values $U_{j-1}^N = U_j^N$ gives equal errors $U_{j-1}^N - u(x_{j-1}) = U_j^N - u(x_j)$ when $u(x_{j-1}) = u(x_j)$. Under the 1D model PDE $u_t + a u_x = 0$ ($a > 0$), every differentiable steady state satisfies $a u'(x) = 0$ and is globally constant, so $u(x_{j-1}) = u(x_j)$ holds automatically; for a general non-constant reference profile with $u(x_{j-1}) \ne u(x_j)$, an explicit jump term proportional to $u(x_j) - u(x_{j-1})$ appears.
- **Lean counterexamples (`Papers/arxiv_2605_04863/AccuracySteadyState.lean`)**:
  - `Papers.arxiv_2605_04863.no_conservative_equal_state_one_sub_alpha`: proves that for any $h > 0$, $\alpha > 0$, and $u_{\mathrm{left}} \ne u_{\mathrm{cut}}$, setting both cells to $(1 - \alpha) u_{\mathrm{left}} + \alpha u_{\mathrm{cut}}$ violates two-cell conservation.
  - `Papers.arxiv_2605_04863.counterexample_cor_steady_accumulation_disjoint`: exhibits Experiment 6's parameters ($N = 50$, $h = 1/50$, $\alpha = 1/5 \in (0, 1/2)$, $a = 1 > 0$, $\Delta t = 1/100$ with $a \Delta t / h \le 1$, smooth steady state $u \equiv 0$, $U_{24}^0 = 3/2$, $U_{25}^0 = 5/2$) satisfying all standing 1D model assumptions, where repeated disjoint-neighborhood SRD yields $5/3 \ne 17/10$ for every step $k \ge 1$.
  - `Papers.arxiv_2605_04863.counterexample_cor_steady_accumulation_monotone`: under the same standing assumptions, proves that repeated Berger–Giuliani monotone-weight SRD leaves $U_{24}^k \ne U_{25}^k$ and $U_{24}^k - u(x_{24}) \ne (1 - \alpha)\varepsilon_{24} + \alpha \varepsilon_{25}$ for every $k \ge 1$.
- **Amended Lean theorems (`Papers/arxiv_2605_04863/AccuracySteadyState.lean`)**:
  - `Papers.arxiv_2605_04863.eq_of_advection_steady_state`: proves that every differentiable steady state of $u_t + a u_x = 0$ ($a \ne 0$) is constant.
  - `Papers.arxiv_2605_04863.srdDisjointLeftOp_iterate_error_steady` and `Papers.arxiv_2605_04863.srdDisjointLeftOp_iterate_error_general`: prove the exact $k$-step ($k \ge 1$) error identity
    \[
      U_{j-1}^k - u(x_{j-1}) = U_j^k - u(x_j) = \frac{1}{1 + \alpha}\varepsilon_{j-1} + \frac{\alpha}{1 + \alpha}\varepsilon_j
    \]
    when $u(x_{j-1}) = u(x_j)$, together with the general jump-corrected formula for arbitrary profiles $u$.
  - `Papers.arxiv_2605_04863.srdMonotoneLeftOp_iterate_apply` and `Papers.arxiv_2605_04863.tendsto_srdMonotoneLeftOp_iterate_error_steady`: establish the exact closed-form $k$-step iterates for Berger–Giuliani monotone-weight SRD and prove that both cell errors converge geometrically as $k \to \infty$ to $\frac{1}{1 + \alpha}\varepsilon_{j-1} + \frac{\alpha}{1 + \alpha}\varepsilon_j$.

## Source & Attribution

- **Title**: Update-Magnitude State Redistribution (UM-SRD): A Shut-off Extension of Weighted SRD for Cut-Cell Methods
- **Author**: Justo E. Karell (Department of Computer Science, Stevens Institute of Technology, Hoboken, NJ, USA)
- **Copyright**: Copyright © 2026 Justo E. Karell, retained under CC BY 4.0
- **Source**: https://arxiv.org/abs/2605.04863 (`arXiv:2605.04863v2`, `math.NA`, May 24, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2605_04863.lean` and `Papers/arxiv_2605_04863/`, together with `README.md`, are an AI-generated mathematical formalization adapted from `arXiv:2605.04863v2` by translating and formalizing the paper's definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, equations, propositions, lemmas, theorems, corollaries, remarks, algorithmic update (Algorithm 1), and exact rational steady-state contrast (Experiment 6) of `arXiv:2605.04863v2` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero imported megatheorems, and zero open-conjecture hypotheses:

1. **Dimension-independent UM-SRD formulation and conservation (Sections 3 and 6)**:
   - Explicit finite-volume face-flux updates (`baseFVUpdate`), Berger–Giuliani weighted neighborhood volumes and averages (`weightedNeighborhoodVol`, `neighborhoodAvg`, `stateRedistribute`), and localized SRD operators (`localSRDOp`) over general real vector spaces and normed spaces.
   - Neighborhood maximum update magnitude $\Delta U_{\max,j} = \max_{i \in M_j} \|U^*_i - U^n_i\|$ (`maxUpdateMag`), normalized indicator $\eta_j = \Delta U_{\max,j} / (\varepsilon + \Delta U_{\max,j})$ (`normUpdateIndicator`, `neighborhoodIndicator`), and shut-off blending parameter $s_j = \eta_j^p / (\eta_j^p + \tau^p)$ (`shutoffBlend`, `neighborhoodBlend`), including $[0, 1)$ bounds, exact zero-update characterizations, strict monotonicity, $C^\infty$ smoothness (`contDiffOn_shutoffBlend_nat`, `contDiffOn_shutoffBlend_Ioc`), and singular limits as $\varepsilon \to 0^+$ and $\tau \to 0^+$.
   - Local and global blended redistribution operators $R_j(s_j) = (1 - s_j)\,\mathrm{Id} + s_j S_j$ (`localBlendedRedistOp`, `globalBlendedRedistOp`), local discrete conservation (Proposition 1, proved both for disjoint single-neighborhood stencils and for closed overlapping weighted SRD clusters), global mesh conservation, and Algorithm 1 (`umsrdAlgorithmStep`).
2. **One-dimensional TVD stability (Section 4.1)**:
   - Periodic backward-difference operator and total variation $TV(U) = \sum_{i=0}^{N-1} |U_i - U_{i-1}| = \|D U\|_1$ (`firstDiffPeriodic`, `periodicTV`, `periodicTV_eq_l1_norm`) on `ZMod N → ℝ`, alongside bi-infinite total variation (`discreteTotalVariation`) on `ℤ → ℝ`.
   - Unconditional TVD bounds for 1D single-small-cell left-merging SRD (Lemma 1, for both Berger–Giuliani monotone weights $w_{-1,-1} = \alpha$ and unweighted two-cell merging), merged-mesh first-order upwind updates under the full-mesh CFL condition $a \Delta t / h \le 1$ (Lemma 2), blended redistribution $R_j(s_j)$ for $s_j \in [0, 1]$ (Lemma 3), and single-step and $n$-step iterated UM-SRD updates $R_j(s_j^n) \circ B \circ P$ (Theorem 1).
3. **Local truncation accuracy and steady-state preservation (Sections 4.2, 4.3, and 5.6)**:
   - Exact 1D cut-cell interval partitions on $\mathbb{R}$ and Lebesgue cell averages (`cutCellLeftEdge`, `cutCellRightEdge`, `cutCellAvg`), $\mathcal{O}(h)$ $\ell^\infty(\mathbb{Z})$ local truncation error perturbation bounds under the normalized indicator (Proposition 2), and $\mathcal{O}(h^{p+1})$ bounds under unnormalized blending schedules $|s(h)| \le C_s h^p$ (Remark 1).
   - Non-preservation of non-constant steady states by standard SRD (Proposition 3), exact single-step and $k$-step steady-state preservation by UM-SRD when updates vanish, Experiment 6's exact rational comparison on a 50-cell mesh (`exp6_steady_state_contrast`), and repaired exact and asymptotic steady-state error accumulation theorems for Corollary 1 (documented in `## Formalization Notes`).

The floating-point convergence tables and empirical simulation plots in Section 5 (Experiments 1–5 and 7–9) are numerical illustrations outside deductive theorem scope.

## Section-to-Module Mapping

| Source section (`umsrd_draft_v1.tex`) | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Sections 1 & 3, Proposition 1 | Base FV update, weighted SRD, $\Delta U_{\max,j}$, $\eta_j$, $s_j$, blended operator $R_j(s_j)$, local & global discrete conservation, 1D left-merging SRD realizations | `Papers/arxiv_2605_04863/Framework.lean` |
| Section 4.1, Lemmas 1–3, Theorem 1 | Periodic & integer-grid total variation, TVD proofs for SRD, merged-mesh upwind, blended redistribution, and full 1D UM-SRD time stepping | `Papers/arxiv_2605_04863/OneDimTVD.lean` |
| Section 4.2, Proposition 2, Remark 1 | Cut-cell interval averages on $\mathbb{R}$, $\mathcal{O}(h)$ normalized and $\mathcal{O}(h^{p+1})$ unnormalized $\ell^\infty(\mathbb{Z})$ truncation-error perturbation estimates | `Papers/arxiv_2605_04863/AccuracySteadyState.lean` |
| Section 4.3 & Section 5.6, Proposition 3, Corollary 1 | Steady-state perturbation under SRD, exact steady-state preservation under UM-SRD, Experiment 6 contrast, and Corollary 1 statement discrepancy & amended formulas | `Papers/arxiv_2605_04863/AccuracySteadyState.lean` |
| Section 6, Algorithm 1 | Complete single-step UM-SRD algorithm, conservation, zero-update reduction, and zero-flux steady-state preservation | `Papers/arxiv_2605_04863/Framework.lean` |
