# Formalization of `arXiv:2609.13738v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line references below refer to the compiled LaTeX source `Sum-LiangZhang.tex` (`arXiv:2609.13738v1`, 2026-09-12). Machine-checked Lean witnesses and counterexamples for Sections 1, 3, 4, 6, and 8 below are collected in `RegularityAndMaxPrinciple.lean` and `ErrataCounterexamples.lean`.

### 1. Missing Boundary Hypothesis and Unnecessary `L^∞` Drift Bound in `lem:maxi-pric` (TeX lines 775–805, 997)

- **Source issue**: Lemma `lem:maxi-pric` (TeX lines 775–778) states that if $\mathcal{L}_\alpha(z) < 0$ in $\Omega_A^+ = \{x \in \Omega : z(x) > A\}$ on a domain $\Omega \subset \mathbb{R}^N$, then $z \le A$ in $\Omega$, omitting any boundary hypothesis on $\partial\Omega$. Without $z \le A$ on $\partial\Omega$, the statement is false: take $z(x) = \|x\|^2 + 2 > A = 1$ on $B_1(0) \subset \mathbb{R}^2$, which has $-\Delta z = -4 < 0$ everywhere on $\Omega_1^+ = B_1(0)$ yet $z(0) = 2 > 1$ (formalized in `RegularityAndMaxPrinciple.not_max_principle_without_boundary`). In addition, TeX lines 786 and 997 assume $\vec{b} \in L^\infty(\Omega_A^+)$ by checking boundedness of $|\nabla u|^{q-1}$ on $Q$.
- **Resolution**: `RegularityAndMaxPrinciple.max_principle_superlevel` formalizes the corrected classical maximum principle on `closedBall x₀ R'` assuming `hz_bdry : ∀ x ∈ sphere x₀ R', z x ≤ A` (satisfied because `η = 0` on `sphere x₀ (3*R/4)`), and drops the unneeded `L^∞` bound on the drift field `b` altogether.

### 2. Explicit Cut-Off Function `dfi-eta` (TeX lines 525–536, 1001, 1372)

- **Source issue**: TeX line 526 states $\eta \equiv 1$ in $B_{R/2}$, whereas line 533 defines $\eta = \rho^k$ via $\rho(x) = 1 - R'^{-2}|x - x_0|^2$ on $B_{R'}$ ($R' = 3R/4$), which is strictly less than $1$ on $B_{R/2} \setminus \{x_0\}$ and lacks $\max(\cdot, 0)$ truncation outside $B_{R'}$. Note also that a weak solution in $\Omega$ with $B_{3R/4}(x_0) \subseteq \Omega$ is only $C^1$ on $\Omega$ (not necessarily continuous up to $\partial B_{3R/4}(x_0)$ when $\partial B_{3R/4}(x_0)$ meets $\partial\Omega$, or when working on closed sub-balls).
- **Resolution**: `Cutoff.etaCutoff` uses the explicit polynomial cut-off $\eta(x) = \max(1 - (3R/4)^{-2} \|x - x_0\|^2, 0)^k$, which satisfies $\eta(x_0) = 1$ (`etaCutoff_self`), $\eta \ge (5/9)^k$ on `closedBall x₀ (R/2)` (`etaCutoff_ge_of_mem_closedBall`), and `(dfi-eta)` (`etaCutoff_bounds`). In `CriticalG6.prop_G6_criti_ball`, where the estimate is stated uniformly on `closedBall x₀ (R/2)` under `ball x₀ (3*R/4) ⊆ Ω`, we apply `etaCutoff x₀ (8*R/9) 4` on `closedBall x₀ (2*R/3) ⊂ ball x₀ (3*R/4)`, giving $\eta \ge (7/16)^4$ on `closedBall x₀ (R/2)`.

### 3. Young Step at `γ = 1` in the Proof of `lem:e1` (TeX lines 677–687, 748–752)

- **Source issue**: The statement of Lemma `lem:e1` (TeX lines 677–687, $\gamma \ge 1$) is valid for all $\gamma \ge 1$, **but** the source proof's Young absorption step (TeX lines 748–752) bounds $-2\gamma\langle\nabla w, \nabla\eta\rangle$ against $\frac{\gamma(\gamma-1)}{4}w^{-1}|\nabla w|^2\eta$ (from $-\gamma(\gamma-1)w^{-1}|\nabla w|^2\eta$) to obtain $C(\gamma)\eta^{-3}|\nabla\eta|^4$. At $\gamma = 1$, $\gamma - 1 = 0$ annihilates $-(\gamma-1)w^{-1}|\nabla w|^2\eta$, so no constant $C$ makes the proof's intermediate inequality $-( \gamma - 1) w^{-1}|\nabla w|^2\eta - 2\gamma\langle\nabla w, \nabla\eta\rangle \le w^2\eta + C\eta^{-3}|\nabla\eta|^4$ hold across $C^3$ weak solutions (`ErrataCounterexamples.erratum_lem_e1_gamma_one` proves $\forall C \in \mathbb{R}$, there exists a smooth positive weak solution $u$ on $B_2(0) \supset B_1(0)$ violating TeX lines 748–752 at $\gamma = 1$).
- **Resolution**: `OrthogonalFrameIneq.lem_e1` formalizes `lem:e1` for all `1 ≤ γ` (`γ ≥ 1` matching TeX line 678): for `1 < γ` it uses the Young bound against `-(γ-1)w⁻¹‖∇w‖²η`, while at `γ = 1` it absorbs `-2⟪∇w, ∇η⟫` directly into the off-diagonal Hessian terms `-2∑_{j ≥ 2} v_{j1}² η` from `-2‖D²v‖²η` together with the extra `+2/(N-1) v₁₁² η` slack already present in the `v₁₁²` coefficient `2(4-N)/(N-1)`.

### 4. Subcritical Region `G_1`: Riccati Zero Denominator, `q = 1` Singularity, `q < 0` Sign, and `c_{N,p,q}` Quantifier (TeX lines 245–255, 829–976)

- **Source issues**:
  1. In TeX lines 920 and 935–938, replacing $2(f''/f')' + C(f''/f')^2 \le 0$ by the ODE $2\big[(f''/f')' + C(f''/f')^2\big] = 0$ ($\beta = 1 + 1/C$) is a valid upper bound when $C = \chi_q C_1(p, q) + 4N(q - (N+1)/N)^2 > 0$ (since it leaves $-C(f''/f')^2 \le 0$), **but** TeX line 935 breaks because $C = C(N, p, q) = 0$ whenever $q = (N+1)/N$ (which lies in $(1, 2p/(p+1)) \subset G_1$ for all $N \ge 2$ and $p \ge (N+3)/(N-1)$, since $\chi_q = 0$ for $q > 1$ and $C_2 = 0$), dividing by $0$ in $\beta = 1 + 1/C$.
  2. In TeX lines 890–895, 916, and 935, `C_1(p, q)` divides by $1 - q$, yet lines 916 and 935 set $\chi_q = 1$ for $q \le 1$, evaluating `C_1(p, q)` at $q = 1 \in G_1$ (both obstructions are verified in `ErrataCounterexamples.erratum_G1_C_zero_at_crit`). Also line 893 prints $\frac{1}{2-q}$ where line 919 uses $\frac{6p}{2-q}$.
  3. In TeX line 909, the term $-M \alpha (q - 1) |f'|^q u^{-1} w^{(q+2)/2} \eta$ is bounded using $|q - 1| \le 1$ from $q < 2$, which is false for every $q < 0$ (`ErrataCounterexamples.erratum_G1_abs_q_sub_one`).
  4. TeX lines 246–250 and 830–834 write "satisfying $u \le c_{N,p,q} M^{2/(2p-(p+1)q)}$ for some $c_{N,p,q} > 0$", whereas the proof (line 946) requires $c_{N,p,q} > 0$ sufficiently small depending on $(N, p, q)$.
- **Resolutions in `SubcriticalG1.lean`**:
  1. Set $C_{\mathrm{tot}} = C_1 + C_2 + 1 \ge 1 > 0$ (`g1Ctot`) and $\beta = 1 + 2 / C_{\mathrm{tot}}$ (`g1Beta`), avoiding the $C = 0$ division by zero and canceling $2(f''/f')' + C_{\mathrm{tot}}(f''/f')^2 = 0$.
  2. Set `g1C1 = 0` for $q \ge 1$ and handle $q = 1$ directly via $6p u^{p-1} w \le \frac{M^2}{4N} w$ when $6p c^{p-1} \le (4N)^{-1}$ (since $m^{p-1} = c^{p-1} M^2$).
  3. For all $q \le 1$, since $M > 0$, $\alpha < 0$, and $q - 1 \le 0$, we have $-M\alpha(q-1) \le 0$, so the $\alpha(q-1)$ term is nonpositive directly (`erratum_G1_abs_q_sub_one`) without applying Young's inequality (using Young only for $1 < q < 2p/(p+1)$).
  4. Formalized with `∃ c > 0` (`g1SmallConst N p q > 0`) rather than universal quantification over `c`.

### 5. Threshold Quantifier `c_{N,p,q}` in `G_2` (TeX lines 405–415, 1016–1071)

- **Source issue**: TeX lines 405–415 (`them:p>,q>`) write "satisfying $u \ge c_{N,p,q} M^{2/(2p-(p+1)q)}$ for some $c_{N,p,q} > 0$", whereas absorbing $C_1(N, p, q) M^{-4p/((p+1)q-2p)}$ into $-(2N)^{-1} u^{2p}$ requires $c = c(N, p, q) > 0$ sufficiently large (independent of $M$), while the resulting gradient bound constant $C(N, M, q)$ depends on $(N, M, q)$ independently of $p$.
- **Resolution in `G2G3.lean`**: `g2LargeConst N p q > 0` constructs the explicit $M$-independent threshold `(2 * N * g2CrossConst N p q + 1)^(1/(2p))`. `theorem_G2` uses `g2LargeConst N p q` in Part (i) (preserving `C(N, M, q)` independent of `p`) and quantifies `∃ c : ℝ, 0 < c` outside `∀ M` in Part (ii); `theorem_G2_per_pq` states both parts under `∃ c > 0` quantified outside `∀ M > 0`.

### 6. Cut-Off Exponent `a` in `G_2` and `G_4` when `1 < q < 2` (TeX lines 1057, 1190)

- **Source issue**: Both `them:p>,q>` (line 1057) and `them:p<=0,q>` (line 1190) choose $a = \max\{0, 2 - q\}$ in `(dfi-eta)`. Whenever $1 < q < 2$ (which occurs in both $G_2$ and $G_4$ for $N \ge 4$), the gradient error carries $\eta^{(q-3)/2}|\nabla\eta| \lesssim R^{-1}\eta^{(q-3)/2 + a} = R^{-1}\eta^{(1-q)/2}$, which has strictly negative exponent $(1-q)/2 < 0$ and blows up as $\eta \to 0^+$ (`ErrataCounterexamples.erratum_cutoff_exp_neg_of_one_lt_lt_two`).
- **Resolution**: `G2G3.lean` and `G4.lean` take $a = \max\{0, (3 - q)/2\} < 1$ (since $q > 1$), which makes both $(q - 3)/2 + a \ge 0$ and $q - 2 + a \ge (q - 1)/2 > 0$.

### 7. Explicit Bound Replacing `O(γ^{-1/2})` in `lem:ieqp<` and `G_5` Threshold (TeX lines 445–459, 1080, 1119–1124)

- **Source issues**:
  1. Lemma `lem:ieqp<` uses $O(\gamma^{-1/2})$ notation without a quantitative constant.
  2. In `G_5` (TeX lines 448–453), "for some $c_{N,p,q} > 0$" requires $c_{N,p,q} > 0$ sufficiently small when $q \le 2$ (in $u \le c_{N,p,q} M^{2/(2p-(p+1)q)}$, where the Young $u$-exponent $((p+1)q - 2p)/q > 0$ for $q < 2$ and $1 > 0$ for $q = 2$) and sufficiently large when $q > 2$ (in $u \ge c_{N,p,q} M^{2/(2p-(p+1)q)}$, where the Young $u$-exponent $(2p - (p+1)q)/q < 0$).
- **Resolutions**:
  1. `G2G3.lem_G3_ineq` proves the explicit uniform bound $p - \frac{N+3}{N-1} + \frac{3}{N-1}\gamma^{-1/2}$ valid for all $\gamma \ge (4(N-1)+4)^2$.
  2. `G5.lean` proves the `(N+1)/(N-1) ≤ q < 2`, `q = 2`, and `q > 2` Young bounds cleanly with `∃ c C > 0` independent of `M` matching each branch.

### 8. Uniformity in `(assum-g)` and Zero Gauge Points in `them:f-g` (TeX lines 498–515, 1401–1497)

- **Source issues**:
  1. TeX line 505 states `(assum-g)` as the fixed-ray directional limit $\lim_{s \to \infty} |s\xi|^{-2p/(p+1)} g(s\xi) = \mu$ for each $\xi \ne 0$, while lines 1468 and 1484–1488 evaluate $g$ along moving sequences $\bar{s}_k \nabla v_k(y)$ uniformly on $|y| \le k$ and allow $\nabla v_k(y) \to 0$. As formalized in `ErrataCounterexamples.erratum_directional_assum_g_not_cocompact`, directional convergence along every fixed nonzero ray does not imply uniform convergence at $\infty$ or even the bound $|z|^{-2p/(p+1)} g(z) \le 2\mu$ used on line 1469; moreover, `ErrataCounterexamples.erratum_them_fg_directional_counterexample` exhibits $(p, l, \mu, f, g)$ satisfying every literal hypothesis of `them:f-g` (i) with directional `(assum-g)` while violating the universal estimate `(uni-f+g)` for every constant $C$.
  2. In `them:f-g`, solutions $u \ge 0$ are only nonnegative, so $M_k(x) = u_k(x)^{(p-1)/2} + |\nabla u_k(x)|^{(p-1)/(p+1)}$ can vanish at points where $u_k(x) = 0$ and $\nabla u_k(x) = 0$, violating strict positivity $M_k > 0$ in `lem:doub`.
- **Resolutions in `UniversalEstimates.lean`**:
  1. `(assum-g)` is formalized as the uniform `cocompact` limit `Tendsto (fun z ↦ ‖z‖ ^ (-(2 * p / (p + 1))) * g z) (cocompact _) (𝓝 μ)`, and the resulting global growth bound $|g(z)| \le C_1(1 + \|z\|^{2p/(p+1)})$ handles both $\nabla v(y) \ne 0$ and $\nabla v(y) = 0$ uniformly under dominated convergence.
  2. The doubling argument uses the strictly positive shifted gauge $\widetilde{M}_k(x) = M_k(x) + 1 \ge 1$ (preserving $M_k(x_k) / \widetilde{M}_k(x_k) \ge 1/2$ for $k \ge 1$).

## Source & Attribution

- **Title**: *Gradient estimates and Liouville-type theorems for the semilinear elliptic equation involving the nonlinear gradient source*
- **Author(s)**: Wenguo Liang, Zhengce Zhang
- **Copyright**: Copyright © 2026 Wenguo Liang, Zhengce Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13738 (`arXiv:2609.13738`, v1, 2026-09-12, `Sum-LiangZhang.tex`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Wenguo Liang and Zhengce Zhang's paper on local gradient estimates, Liouville-type nonexistence theorems, and universal singularity bounds for positive $C^1$ weak solutions of
$$-\Delta u = u^p + M |\nabla u|^q \quad \text{in } \Omega \subseteq \mathbb{R}^N \ (N \ge 2,\ M > 0),$$
and nonnegative $C^1$ weak solutions of the general non-scale-invariant problem $-\Delta u = f(u) + g(\nabla u)$ across the full six-region partition $\mathbb{R}^2 = \bigcup_{i=1}^6 G_i$.

All paper-specific declarations live strictly inside `namespace Papers.arxiv_2609_13738` and rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Reusable metric and elliptic PDE prerequisites live in dedicated concept-named `PaperLib/` leaf modules:

- `PaperLib/Topology/MetricSpace/DoublingLemma.lean`: Poláčik–Quittner–Souplet metric doubling lemma (`lem:doub`) on complete metric spaces.
- `PaperLib/Analysis/EllipticPDE/WeakPoissonHolder.lean`: interior $C^{1,\alpha}$ regularity and uniform gradient estimates for distributional and energy solutions of $-\Delta u = F$ on balls.
- `PaperLib/Analysis/EllipticPDE/WeakPoissonRegularity.lean`: $C^2$/$C^3$ Schauder-type interior Poisson bootstrap.
- `PaperLib/Analysis/EllipticPDE/SemilinearRegularity.lean`: interior $C^3$ regularity bootstrap for $C^1$ solutions of $-\Delta u = G(x, u, \nabla u)$.
- `PaperLib/Analysis/EllipticPDE/WeakSuperharmonicLimit.lean`: $C^1_{\mathrm{loc}}$ Arzelà–Ascoli compactness and strong minimum principle for limits on exhausting balls.

## Lean Totalization & Representation Notes

- **Singular gradient power `q < 0` in `IsWeakSolutionEq1` (TeX lines 147–161)**: Equation `(1)` reads $-\Delta u = u^p + M |\nabla u|^q$, which has a singularity on the critical set $\Omega_0 = \{x \in \Omega : \nabla u(x) = 0\}$ when $q < 0$. Because Lean's `Real.rpow 0 q` totalizes `0 ^ q = 0` for `q < 0`, `Defs.IsWeakSolutionEq1` explicitly includes `q < 0 → volume (gradLevelSet u Ω 0) = 0` alongside `LocallyIntegrableOn (fun x ↦ ‖∇ u x‖ ^ q) Ω volume` so that `‖∇u‖^q` is finite almost everywhere (consistent with the source paper's requirement that $|\nabla u|^q \in L^1_{\mathrm{loc}}(\Omega)$ as a genuine extended-real Lebesgue function). On $\Omega \setminus \Omega_0$, `contDiffOn_three_compl_gradZero` bootstraps $u$ to $C^3$.
- **Boundary distance on $\Omega = \mathbb{R}^N$ in `them:f-g`**: Because `Metric.infDist x ∅ = 0` in Lean, `theorem_fg_i` and `theorem_fg_ii` separate proper domains (`Ω ≠ ⊤`) from the whole-space case (`Ω = ⊤`, giving the global bound `u x + ‖∇ u x‖^{2/(p+1)} ≤ 2 * C`).
- **Non-vacuity witnesses**: `ErrataCounterexamples.nonvacuous_IsWeakSolutionEq1_G4` and `ErrataCounterexamples.nonvacuous_IsWeakSolutionFG_cocompact` construct explicit non-constant smooth weak solutions on $B_1(0) \subset \mathbb{R}^2$ satisfying all hypotheses of `IsWeakSolutionEq1` (in $G_4$) and `theorem_fg_i` (with uniform `cocompact` `(assum-g)`).

## Module Architecture

- `Papers/arxiv_2609_13738/Defs.lean`: weak solution structures (`IsWeakSolutionEq1`, `IsWeakSolutionFG`), scaling invariance (`scaleSol`, `scaleSol_isWeakSolutionEq1`, `scaleSol_invariant_iff`), parameter partition `inG1`–`inG6` (`fig:parameter_space`), and critical constant `critM0`.
- `Papers/arxiv_2609_13738/Cutoff.lean`: polynomial cut-off `etaCutoff` (`dfi-eta`) and gradient/Hessian decay bounds `etaCutoff_bounds`.
- `Papers/arxiv_2609_13738/RegularityAndMaxPrinciple.lean`: $C^3$ regularity on $\Omega \setminus \Omega_0$, superlevel maximum principle `max_principle_superlevel` (`lem:maxi-pric`) with counterexample `not_max_principle_without_boundary`, and Liouville ball reduction helpers.
- `Papers/arxiv_2609_13738/DifferentialInequalities.lean`: `hessNorm`, `driftVec` (`defin-H`), `ellipticOp` (`Lalpha-2`), Bochner identity, transformed equations (`(v-w)`, `(eq_w)`), and `lem_L_wueta` (`lem:L(wueta)`).
- `Papers/arxiv_2609_13738/OrthogonalFrameIneq.lean`: orthogonal-frame differential inequality `lem_e1` (`lem:e1`).
- `Papers/arxiv_2609_13738/SubcriticalG1.lean`: `lem_G1_ineq` (`lem:p>N+3,q<2p/(p+1)`) and `theorem_G1` (`theorem:p>N+3,q<1`).
- `Papers/arxiv_2609_13738/G2G3.lean`: `g2CrossConst`, `g2LargeConst`, `lem_G2_ineq` (`lem:q>2p/(p+1)`), `theorem_G2`, `theorem_G2_per_pq` (`them:p>,q>`), `lem_G3_ineq` (`lem:ieqp<`), and `theorem_G3` (`them:p,q<n+3,n+1`).
- `Papers/arxiv_2609_13738/G4.lean`: `theorem_G4` (`them:p<=0,q>`).
- `Papers/arxiv_2609_13738/G5.lean`: `theorem_G5` (`them:0<p<,q>`).
- `Papers/arxiv_2609_13738/CriticalG6.lean`: `prop_G6_criti_ball` (`pro:q=criti`), `theorem_uni_esti_ii` (`them:uni-esti` (ii)), and `cor_G6_liouville_bounded` (`corol-u-bound`).
- `Papers/arxiv_2609_13738/UniversalEstimates.lean`: `theorem_uni_esti_i`, `theorem_uni_esti`, `theorem_fg_i`, `theorem_fg_ii`, and `theorem_fg`.
- `Papers/arxiv_2609_13738/ErrataCounterexamples.lean`: machine-checked Lean counterexamples for `lem:e1`, `G_1`, the `G_2`/`G_4` cut-off exponent when $1 < q < 2$, and the directional formulation of `(assum-g)` (including `erratum_them_fg_directional_counterexample`), plus non-vacuity witnesses (`nonvacuous_IsWeakSolutionEq1_G4`, `nonvacuous_IsWeakSolutionFG_cocompact`).

## Fidelity Table

| Source item | Lean FQN | Module | TeX lines | Statement fidelity | Proof fidelity | Axioms |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Eq. `(1.1)` (`eq1`) / weak sol. | `Papers.arxiv_2609_13738.IsWeakSolutionEq1` | `Defs.lean` | 147–161 | Faithful (`C¹`, `\|∇u\|^q ∈ L¹_loc`, null `Ω_0` if `q<0`; totalization note above) | — | standard Lean axioms |
| Eq. `(1.14)` (`eq-f+g`) | `Papers.arxiv_2609_13738.IsWeakSolutionFG` | `Defs.lean` | 493–506 | Exact (`C¹` nonnegative weak solution) | — | standard Lean axioms |
| Scaling (TeX lines 178–186) | `Papers.arxiv_2609_13738.scaleSol_isWeakSolutionEq1`, `scaleSol_invariant_iff` | `Defs.lean` | 178–186 | Exact | Faithful | standard Lean axioms |
| Regions `G₁`–`G₆`, `fig:parameter_space` | `Papers.arxiv_2609_13738.inG1`..`inG6`, `mem_region_partition` | `Defs.lean` | 236–241, 273–401 | Exact | Faithful | standard Lean axioms |
| Cut-off `dfi-eta` | `Papers.arxiv_2609_13738.etaCutoff`, `etaCutoff_bounds` | `Cutoff.lean` | 525–536 | Explicit `(5/9)^k` lower bound on `B_{R/2}` (`## Formalization Notes` §2) | Faithful | standard Lean axioms |
| `Ω \ Ω_0` regularity | `Papers.arxiv_2609_13738.contDiffOn_three_compl_gradZero` | `RegularityAndMaxPrinciple.lean` | 540–545 | Exact (`C³` bootstrap on `Ω \ Ω_0`) | Faithful | standard Lean axioms |
| `lem:maxi-pric` | `Papers.arxiv_2609_13738.max_principle_superlevel`, `not_max_principle_without_boundary` | `RegularityAndMaxPrinciple.lean` | 775–805 | Repaired (`z ≤ A` on `∂B_{R'}` added, `L^∞` drift dropped; `## Formalization Notes` §1) | Repaired | standard Lean axioms |
| Bochner, `(v-w)`, `(eq_w)` | `laplacian_norm_sq_gradient_eq`, `neg_laplacian_transformed_eq`, `neg_laplacian_w_eq` | `DifferentialInequalities.lean` | 546–565 | Exact | Faithful | standard Lean axioms |
| `lem:L(wueta)` | `Papers.arxiv_2609_13738.lem_L_wueta` | `DifferentialInequalities.lean` | 572–676 | Exact | Faithful | standard Lean axioms |
| `lem:e1` | `Papers.arxiv_2609_13738.lem_e1`, `erratum_lem_e1_gamma_one` | `OrthogonalFrameIneq.lean`, `ErrataCounterexamples.lean` | 677–774 | Exact (`1 ≤ γ` matching TeX line 678) | Repaired (`γ = 1` handled directly via Hessian frame instead of TeX lines 748–752; `## Formalization Notes` §3) | standard Lean axioms |
| `lem:p>N+3,q<2p/(p+1)` | `Papers.arxiv_2609_13738.lem_G1_ineq`, `erratum_G1_C_zero_at_crit`, `erratum_G1_abs_q_sub_one` | `SubcriticalG1.lean`, `ErrataCounterexamples.lean` | 829–976 | Repaired (`C_tot = C_1 + C_2 + 1`, `q = 1` & `q ≤ 1` sign fixes, `∃ c > 0`; `## Formalization Notes` §4) | Repaired | standard Lean axioms |
| `theorem:p>N+3,q<1` | `Papers.arxiv_2609_13738.theorem_G1`, `theorem_G1_estimate`, `theorem_G1_liouville` | `SubcriticalG1.lean` | 245–255, 980–1011 | `∃ c > 0`, exact `G_1` estimate & Liouville (`## Formalization Notes` §4) | Repaired | standard Lean axioms |
| `lem:q>2p/(p+1)` | `Papers.arxiv_2609_13738.lem_G2_ineq`, `g2CrossConst` | `G2G3.lean` | 1016–1049 | Exact (`C₁ = g2CrossConst N p q` independent of `M`, `C₂(N, M, q)` independent of `p`) | Faithful | standard Lean axioms |
| `them:p>,q>` | `Papers.arxiv_2609_13738.theorem_G2`, `theorem_G2_per_pq`, `g2LargeConst` | `G2G3.lean`, `ErrataCounterexamples.lean` | 405–415, 1051–1071 | Repaired (`c = g2LargeConst N p q > 0` independent of `M`, `C(N, M, q)` independent of `p`, `a = max 0 ((3-q)/2)`; `## Formalization Notes` §§5–6) | Repaired | standard Lean axioms |
| `lem:ieqp<` | `Papers.arxiv_2609_13738.lem_G3_ineq` | `G2G3.lean` | 1076–1126 | Explicit `3/(N-1) γ^{-1/2}` replacing `O(γ^{-1/2})` (`## Formalization Notes` §7) | Faithful | standard Lean axioms |
| `them:p,q<n+3,n+1` | `Papers.arxiv_2609_13738.theorem_G3` | `G2G3.lean` | 419–425, 1128–1167 | Exact (`C(N, p, q)` independent of `M`) | Faithful | standard Lean axioms |
| `them:p<=0,q>` | `Papers.arxiv_2609_13738.theorem_G4`, `theorem_G4_estimate`, `theorem_G4_liouville` | `G4.lean`, `ErrataCounterexamples.lean` | 435–441, 1169–1203 | Repaired (`C(N, M, q)` independent of `p`, `a = max 0 ((3-q)/2)`; `## Formalization Notes` §6) | Repaired | standard Lean axioms |
| `them:0<p<,q>` | `Papers.arxiv_2609_13738.theorem_G5`, `theorem_G5_estimate`, `theorem_G5_liouville` | `G5.lean` | 445–459, 1205–1261 | `∃ c C > 0` independent of `M` (`## Formalization Notes` §7) | Repaired | standard Lean axioms |
| `pro:q=criti` | `Papers.arxiv_2609_13738.prop_G6_criti_ball` | `CriticalG6.lean` | 1267–1377 | Exact (`C(N, p)` on `closedBall x₀ (R/2)`, `M ≥ M_0`) | Faithful (via Young) | standard Lean axioms |
| `corol-u-bound` | `Papers.arxiv_2609_13738.cor_G6_liouville_bounded` | `CriticalG6.lean` | 1381–1383 | Exact | Faithful | standard Lean axioms |
| `lem:doub` | `Metric.exists_doubling_point_of_lt_mul_infDist_compl` | `PaperLib/Topology/MetricSpace/DoublingLemma.lean` | 1386–1399 | Exact (complete metric spaces) | Faithful | standard Lean axioms |
| `them:uni-esti` (i) & combined | `Papers.arxiv_2609_13738.theorem_uni_esti_i`, `theorem_uni_esti` | `UniversalEstimates.lean` | 465–482, 1401–1479 | Exact (`Ω ≠ ⊤` estimate + `ℝ^N` Liouville for `M ≥ M_0`; `(ii)` generalized) | Faithful | standard Lean axioms |
| `them:uni-esti` (ii) | `Papers.arxiv_2609_13738.theorem_uni_esti_ii` | `CriticalG6.lean` | 465–482 | Generalizes (`C(N, p)` proved independent of `M ≥ critM0 N p`, stronger than source's `C(N, M, p)`) | Faithful | standard Lean axioms |
| `them:f-g` | `Papers.arxiv_2609_13738.theorem_fg`, `theorem_fg_i`, `theorem_fg_ii` | `UniversalEstimates.lean`, `ErrataCounterexamples.lean` | 498–515, 1401–1497 | Repaired (uniform `cocompact` `(assum-g)`, shifted gauge, explicit `Ω = ⊤` `≤ 2C`; `## Formalization Notes` §8) | Repaired | standard Lean axioms |
