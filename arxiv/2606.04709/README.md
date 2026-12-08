# Lean 4 Formalization of `arXiv:2606.04709`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All formalizations are verified against `journal_paper.tex` (`arXiv:2606.04709`, submitted 2026-06-03). Two minor technical discrepancies in Section 4.2 required adjusted asymptotic statements in Lean; both are documented below alongside compiling counterexamples and verified amended theorems.

### 1. Saturation Limits of $\Phi_i(\mathbf{u})$ (Corollary 3, items (ii)–(iii))

- **Source location**: `journal_paper.tex` (`arXiv:2606.04709`), Corollary 3 (`journal_paper.tex:1445–1464`, Eq. (29)).
- **Note**: Corollary 3 states that $f_i^{\mathrm{prod}}(\mathbf{x}) = f_i^{\mathrm{wgt,bc}}(\mathbf{x})$ if and only if
  $$\Phi_i(\mathbf{u}) := \sum_{T \in \mathcal{T}_i} \bigl(e^{u_T} - 1\bigr) = 0$$
  (where $\mathcal{T}_i$ denotes the $2^{m_i} - 2$ proper non-empty subsets of $[m_i]$), and lists among configurations satisfying this condition:
  - (ii) *"Joint saturation, $u_j \to +\infty$ all: $\Phi_i \to 0$ asymptotically"*;
  - (iii) *"Joint saturation, $u_j \to -\infty$ all: likewise $\Phi_i \to 0$ asymptotically."*

  In fact, for any $m_i \ge 2$ (so $\mathcal{T}_i$ is non-empty with $|\mathcal{T}_i| = 2^{m_i} - 2 \ge 2$):
  - As $u_j \to +\infty$ for every $j$, each summand $e^{u_T} - 1 \to +\infty$, so $\Phi_i(\mathbf{u}) \to +\infty$ rather than $0$.
  - As $u_j \to -\infty$ for every $j$, each $e^{u_T} \to 0$, so $\Phi_i(\mathbf{u}) \to -(2^{m_i} - 2) < 0$ rather than $0$.

  In both saturation regimes it is the full regulatory discrepancy $f_i^{\mathrm{prod}}(\mathbf{x}) - f_i^{\mathrm{wgt,bc}}(\mathbf{x})$ (established in Theorem 2(c) and Lemma 2(b)–(c)) that tends to $0$, due to the prefactor $e^{U_i} / \bigl(\prod_{j \in [m_i]}(1 + e^{u_j})\,[(2^{m_i}-1) + e^{U_i}]\bigr)$ in Eq. (27).
- **Formalized counterexamples and general saturation limits** (`Papers/arxiv_2606_04709/Discrepancy.lean`):
  - `Papers.arxiv_2606_04709.discrepancyPhiVec_atTop_counterexample`: for every $m \ge 2$, along the diagonal $u_j = t$, $\Phi_m(t, \dots, t) \to +\infty$ as $t \to +\infty$ and $\neg\,\mathrm{Tendsto}(\dots, \mathrm{atTop}, \mathcal{N}(0))$.
  - `Papers.arxiv_2606_04709.discrepancyPhiVec_atBot_counterexample`: for every $m \ge 2$, along $u_j = t$, $\Phi_m(t, \dots, t) \to -(2^m - 2) < 0$ as $t \to -\infty$ and $\neg\,\mathrm{Tendsto}(\dots, \mathrm{atBot}, \mathcal{N}(0))$.
  - `Papers.arxiv_2606_04709.discrepancyPhi_tendsto_atTop` and `Papers.arxiv_2606_04709.discrepancyPhi_tendsto_atBot`: prove the same divergence to $+\infty$ and convergence to $-(2^{|s|} - 2) < 0$ for arbitrary finite index sets $|s| \ge 2$ and general filters with $u_j \to +\infty$ or $-\infty$.
- **Verified behavior of the discrepancy**: `Papers.arxiv_2606_04709.RegulatoryNetwork.tendsto_prodReg_sub_bcwReg_of_tendsto_atTop`, `Papers.arxiv_2606_04709.RegulatoryNetwork.tendsto_prodReg_sub_bcwReg_of_tendsto_atBot`, and `Papers.arxiv_2606_04709.RegulatoryNetwork.thm_three_point` (Section 4.1, `Discrepancy.lean`) prove that $f_i^{\mathrm{prod}} - f_i^{\mathrm{wgt,bc}} \to 0$ (with both tending to $1$, resp. $0$) under joint positive (resp. negative) saturation, while `isAnalyticSubmanifold_discrepancyPhiVec_zero` verifies that $\Phi_m^{-1}(0)$ is an embedded $(m - 1)$-dimensional real-analytic submanifold of $\mathbb{R}^m$ avoiding both non-zero orthants.

### 2. Remainder Order in the Non-Symmetric Positive-Saturation Expansion

- **Source location**: `journal_paper.tex` (`arXiv:2606.04709`), Proposition 3, Eq. (32) (`journal_paper.tex:1567–1574`).
- **Note**: After establishing the symmetric asymptotics $f_i^{\mathrm{prod}} - f_i^{\mathrm{wgt,bc}} \sim -m_i e^{-u}$ ($u \to +\infty$, where $2u = \min_{l \neq l'}(u_l + u_{l'})$), Proposition 3 states for general (non-symmetric) $u_j \to +\infty$ (Eq. (32)):
  $$f_i^{\mathrm{prod}}(\mathbf{x}) - f_i^{\mathrm{wgt,bc}}(\mathbf{x}) = -\Bigl(\sum_{l \in [m_i]} e^{-u_l}\Bigr) + O\Bigl(e^{-\min_{l \neq l'}(u_l + u_{l'})}\Bigr).$$
  While the $O(e^{-\min_{l \neq l'}(u_l + u_{l'})})$ bound accounts for the $(m_i - 2)$-element subsets in the numerator of Eq. (27) and for pairwise products $e^{-u_l} e^{-u_{l'}}$ ($l \neq l'$), expanding each individual factor $\sigma(u_l) = (1 + e^{-u_l})^{-1} = 1 - e^{-u_l} + e^{-2u_l}/(1 + e^{-u_l})$ also introduces the diagonal second-order terms $e^{-2u_l}$. When the coordinates diverge at different rates (for example, $m_i = 2$ with $u_1(t) = t$ and $u_2(t) = 3t$ as $t \to +\infty$), the leading correction has magnitude $\Theta(e^{-2\min_j u_j}) = \Theta(e^{-2t})$, which strictly dominates $e^{-(u_1 + u_2)} = e^{-4t}$.
- **Formalized counterexamples** (`Papers/arxiv_2606_04709/Asymptotics.lean`):
  - `Papers.arxiv_2606_04709.asymptotic_general_pair_sum_counterexample` and `Papers.arxiv_2606_04709.RegulatoryNetwork.asymptotic_general_pair_sum_counterexample`: for $m = 2$ and $u(t) = (t, 3t)$ (so $u_0(t), u_1(t) \to +\infty$),
    $$\sigma(t)\sigma(3t) - \sigma(4t - \log 3) + e^{-t} + e^{-3t} \ge \frac{1}{4} e^{-2t} \qquad (t \ge 0),$$
    refuting $O(e^{-(u_0 + u_1)}) = O(e^{-4t})$ as $t \to +\infty$ both in raw sigmoid form and for a concrete positive-parameter unit-magnitude `RegulatoryNetwork`.
- **Repaired sharp theorem** (`Papers/arxiv_2606_04709/Asymptotics.lean`):
  - `Papers.arxiv_2606_04709.prodSigmoid_sub_bcw_add_sum_exp_bound` and `Papers.arxiv_2606_04709.prodSigmoid_sub_bcw_asymptotic_repaired` (with `RegulatoryNetwork` lifting `RegulatoryNetwork.prodReg_sub_bcwReg_asymptotic_repaired`) prove the sharp remainder estimate for all $m_i \ge 2$ and $u_j \to +\infty$:
    $$f_i^{\mathrm{prod}}(\mathbf{x}) - f_i^{\mathrm{wgt,bc}}(\mathbf{x}) = -\Bigl(\sum_{l \in [m_i]} e^{-u_l}\Bigr) + O\Bigl(e^{-2\min_{j \in [m_i]} u_j}\Bigr),$$
    with explicit non-asymptotic constant $|s|^2 + |s| + 2^{|s|} - 1$. In the symmetric specialization $u_j = u$, $2\min_j u_j = 2u$ recovers Eq. (31) verbatim.

## Source & Attribution

- **Title**: *A Bias-Corrected Weighted Logistic Model for Gene Regulatory Networks: Functional Equivalence with the Product-of-Logistics and Comparison with Weighted-Sum Formulations*
- **Author(s)**: Ismail Belgacem
- **Copyright**: Copyright © 2026 Ismail Belgacem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04709 (`arXiv:2606.04709v1`, submitted 2026-06-03); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical theory developed in `journal_paper.tex` (`arXiv:2606.04709`) strictly inside `namespace Papers.arxiv_2606_04709` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Covered mathematical scope**: Every definition, construction, lemma, proposition, theorem, corollary, and worked example across Sections 2–6 and the analytical equilibrium, Jacobian, eigenvalue, Hopf-threshold, Hurwitz dichotomy, Poincaré–Lyapunov local exponential convergence, and benchmark-parameter verification results of Section 7.
- **Scoped exclusions**: Empirical numerical optimizations (`max_u |f^{prod} - f^{wgt,bc}|` in Section 4.2 / Figure 1) and numerical ODE solver trajectories (LSODA integration on `[0, 300]` in Section 7.5 / Figure 2) are outside the scope of this formalization.
- **Source-statement notes**: Two minor technical discrepancies in Section 4.2 (Corollary 3 items (ii)–(iii) and Proposition 3, Eq. (32)) are repaired with compiling counterexamples and verified corrected statements documented in `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2606_04709/Defs.lean) | §§2.1–2.5 | `RegulatoryNetwork`, `RegExpr`, `logisticAct`, `logisticRep`, `prodReg`, `samuilikReg`, `wgtReg`, `bcwBias`, `bcwReg`, vector fields |
| [`Formulation.lean`](Papers/arxiv_2606_04709/Formulation.lean) | §§2.2, 2.4 | Boolean-to-logistic consistency, De Morgan OR bounds, weighted embedding (Proposition 1), magnitude rescaling (Remark 3) |
| [`BiasCanonicity.lean`](Papers/arxiv_2606_04709/BiasCanonicity.lean) | §2.5 | Critical-point values (Lemma 1), low-steepness and saturation limits (Lemma 2), bias canonicity (Proposition 2) |
| [`WellPosedness.lean`](Papers/arxiv_2606_04709/WellPosedness.lean) | §2.6 | Global `C^∞` existence, Lipschitz bound `M`, positively invariant box `∏ [0, κ_i/γ_i]` (Theorem 1), no expression shutdown (Corollary 1) |
| [`Comparison.lean`](Papers/arxiv_2606_04709/Comparison.lean) | §§3, 5 | Samuilik negative-midpoint repression pathology, mixed two-regulator inflection collapse (§3); positive-weight rescaling and non-identifiability (Proposition 9, Remark 7) |
| [`Discrepancy.lean`](Papers/arxiv_2606_04709/Discrepancy.lean) | §§4.1–4.2 | Three-point matching (Theorem 2), exact algebraic discrepancy identity (Theorem 3, Eq. (27)), ratio form (Corollary 2, Eq. (28)), real-analytic vanishing submanifold (Corollary 3, Eq. (29)) + saturation counterexamples and discrepancy limits |
| [`Asymptotics.lean`](Papers/arxiv_2606_04709/Asymptotics.lean) | §4.2 | Symmetric discrepancy formula (Corollary 4, Eq. (30)), pointwise sign (Corollary 5), sharp symmetric decay rates (Proposition 3, Eq. (31)), general-input counterexamples and `O(exp(-2 min_j u_j))` repair for Eq. (32) |
| [`Sensitivity.lean`](Papers/arxiv_2606_04709/Sensitivity.lean) | §§4.3–4.4 | Critical-point slope ratio `2 - 2^{1 - m_i}` (Proposition 4), three-way slope comparison (Remark 5), curvature mismatch (Proposition 5) |
| [`StructuralLimits.lean`](Papers/arxiv_2606_04709/StructuralLimits.lean) | §4.5 | No global constant equivalence (Proposition 6), mean-field log-odds (Proposition 7), affine impossibility (Proposition 8), heterogeneous steepness (Remark 6) |
| [`Equilibrium.lean`](Papers/arxiv_2606_04709/Equilibrium.lean) | §6.1 | Shared critical-point equilibrium (Theorem 4), global `ℓ^∞` contraction and uniqueness (Corollary 6) |
| [`Robustness.lean`](Papers/arxiv_2606_04709/Robustness.lean) | §6.1 | Parameter-Jacobian rescaling `Ψ^{bcw} = D Ψ^{prod}`, operator bound `‖D‖ ≤ 2`, Implicit Function Theorem expansion (Proposition 10) |
| [`Linearisation.lean`](Papers/arxiv_2606_04709/Linearisation.lean) | §6.2 | Jacobian transformation `J^{bcw} = D(J^{prod} + Γ) - Γ` (Proposition 11), stability dichotomy (Corollary 7), 3-node repressilator-with-activator spectrum (Example 1) |
| [`Oscillator.lean`](Papers/arxiv_2606_04709/Oscillator.lean) | §7 | Two-gene oscillator topology, four explicit ODE formulations, equilibrium comparison, `2 × 2` Jacobians, complex eigenvalues, Hopf thresholds (`2/3` ratio and `3/2` frequency amplification), Hurwitz dichotomy, benchmark `(1, 1.1, 1, 6.5)` |

## Upstream Carriers & Foundations

Built on canonical types and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Gene regulatory network carriers, logistic blocks, and standard GRN models**: `Papers.arxiv_2606_04709.Prerequisites.Dynamics.Ergodic.RegulatoryNetwork.Basic` (`Dynamics.RegulatoryNetwork`, `Dynamics.RegExpr`, `Dynamics.logisticAct`, `Dynamics.logisticRep`, `Dynamics.deMorganOr`, `Dynamics.RegulatoryNetwork.prodReg`, `Dynamics.RegulatoryNetwork.wgtReg`).
- **Sigmoid & log-odds analysis**: `Mathlib.Analysis.SpecialFunctions.Sigmoid` (`Real.sigmoid`) and `TauCeti.Analysis.SpecialFunctions.Sigmoid` (logit inversion, `log_1 + exp` calculus).
- **Global ODE well-posedness & regularity**: `TauCeti.Analysis.ODE.GlobalSolution` and `TauCeti.Analysis.ODE.Regularity`.
- **Real-analytic level submanifolds**: `TauCeti.Geometry.Manifold.RegularValue.Level` and `TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport`.
- **Implicit Function Theorem & Gronwall/contraction tools**: `Mathlib.Analysis.Calculus.ImplicitContDiff` (`ContDiffAt.implicitFunction`).
- **Planar Routh–Hurwitz & Poincaré–Lyapunov stability**: `PaperLib.Analysis.ODE.PlanarStability` (`ODE.forall_re_neg_of_charpoly_finTwo_iff`) and `PaperLib.Analysis.ODE.LocalStability` (`Matrix.IsHurwitzStable`, `ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable`).
