# Childcare Waitlists (`arXiv:2610.12732v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Childcare Waitlists"* by Yueyang Zhong, Jun Li, and Senthil Veeraraghavan (`arXiv:2610.12732v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2610_12732`.

## Formalization Notes

The notes below record two boundary discrepancies between summary prose in Section 5 of *"Childcare Waitlists"* (`arXiv:2610.12732v1`, `sec5-pooling.tex`) and the corresponding appendix derivations (`A5-pooling.tex`), together with the refined statements formalized in `namespace Papers.arxiv_2610_12732` and the concrete rational counterexamples verified under standard Lean axioms in `Papers/arxiv_2610_12732/Errata.lean`.

---

### 1. Boundary Saturation of External Toddler Acceptance in Lemma 6(ii)

- **Source location**: `arXiv:2610.12732v1`, `sec5-pooling.tex`, lines 50–65 (Lemma 6, specifically line 63), compared with `A5-pooling.tex`, lines 58–79.
- **Informal statement in `sec5-pooling.tex`**:
  > "As the move-up rate into the toddler classroom $g$ increases, its average acceptance probability $\alpha_T^*$ strictly decreases and slot utilization $U_T$ strictly increases."
- **Mathematical note**:
  Move-ups occupy $g / \delta_T$ toddler slots on average, leaving effective capacity $K_T - g / \delta_T$ for external toddler applicants, so feasible move-up rates lie in $[0, K_T \delta_T]$. As shown in `A5-pooling.tex` (lines 35–46 and 78), the critical move-up threshold for finite external toddler waiting time is
  $$g_c := \delta_T \left(K_T - \frac{\lambda_T}{\gamma}\right) < K_T \delta_T.$$
  Whenever $g \in [\max(0, g_c), K_T \delta_T]$, the external toddler waitlist is overloaded ($\mathbb{W}_T(\alpha_T^*) = \infty$) and $\alpha_T^*(g) = 0$ identically. Since $g_c < K_T \delta_T$ for all $\delta_T, \gamma, \lambda_T > 0$, the interval $[\max(0, g_c), K_T \delta_T]$ always has strictly positive length on which $\alpha_T^*(g)$ is constant at $0$ rather than strictly decreasing (whereas toddler utilization $U_T(g) = (g + \lambda_T \alpha_T^*(g)) / (K_T \delta_T)$ strictly increases across the entire feasible interval $[0, K_T \delta_T]$).
- **Formalized statement**:
  In `Papers/arxiv_2610_12732/Transition.lean` (`lemma_transition` and `lemma_transition_center`), `toddlerAlpha` is proved:
  - `AntitoneOn` on the full feasible interval `[0, κ_T * δ_T]`,
  - `StrictAntiOn` on `[0, max 0 (toddlerCriticalGrad κ_T δ_T γ λ_T)]`, and
  - identically `0` on `[max 0 (toddlerCriticalGrad κ_T δ_T γ λ_T), κ_T * δ_T]`,
  while `toddlerUtilAt` is proved `StrictMonoOn` on all of `[0, κ_T * δ_T]`.
- **Counterexample**:
  `Papers.arxiv_2610_12732.erratum_lemma_transition_not_strictAntiOn` (`Papers/arxiv_2610_12732/Errata.lean`) instantiates the paper's Michigan toddler classroom parameters ($K_T = 20$, $\delta_T = 1/18$, $\gamma = 4$, $\lambda_T = 1/2$, $p_0 = 19/50$, $\theta = 3/40$, where $g_c = 265/240 \approx 1.1042$ and $K_T \delta_T = 10/9 \approx 1.1111$) at $g_1 = 221/200 = 1.105$ and $g_2 = 111/100 = 1.11$, verifying $0 \le g_1 < g_2 \le K_T \delta_T$, $\alpha_T^*(g_1) = \alpha_T^*(g_2) = 0$, and `¬ StrictAntiOn (toddlerAlpha ...) (Set.Icc 0 (20 * (1 / 18)))`.

---

### 2. Branch Switching of the Global Minimizer in Proposition 4(ii)

- **Source location**: `arXiv:2610.12732v1`, `sec5-pooling.tex`, lines 116–127 (Proposition 4, specifically line 124), compared with `A5-pooling.tex`, lines 155–190.
- **Informal statement in `sec5-pooling.tex`**:
  > "When $f^* > 0$, the optimal conversion toward infants $f^*$ is higher when the wasted-offer cost $s$ increases, the idle-slot cost $r$ increases, and the marginal flexibility cost $C'$ decreases."
- **Mathematical note**:
  In `A5-pooling.tex` (lines 155–161), the total cost $\mathrm{TC}(f)$ on $[-\check{f}, \hat{f}]$ is strictly increasing on $[-\check{f}, 0]$ and strictly convex on $[0, \hat{f}]$ with unique forward-branch minimizer $f_+ \in [0, \hat{f}]$, so every global minimizer $f^*$ equals either $-\check{f} < 0$ or $f_+$. The appendix proof of part (ii) (`A5-pooling.tex`, lines 177–190) establishes monotonicity on $[0, \hat{f}]$ for the forward-branch minimizer $f_+$, showing that $f_+$ is nondecreasing in $s$ and $r$ and nonincreasing in marginal flexibility cost $C'$.
  However, comparing the two candidate global optima $-\check{f}$ and $f_+$ across parameter changes reveals that an increase in $r$ or $s$ also lowers $\mathrm{TC}(-\check{f})$ relative to $\mathrm{TC}(0)$ by expanding toddler capacity to $K_T + \check{f}$. When external toddler enrollments respond more strongly per slot on $[-\check{f}, 0]$ (for instance when toddler turnover $\delta_T$ is small relative to $\delta_I$ for $r$, or when $\delta_T$ is large relative to $\delta_I$ for $s$), increasing $r$ or $s$ from $(r_1, s_1)$ to $(r_2, s_2)$ can cause $\mathrm{TC}(-\check{f})$ to fall below $\mathrm{TC}(f_+)$, shifting the unique global minimizer from $f^*(r_1) = f_+(r_1) > 0$ down to $f^*(r_2) = -\check{f} < 0$. (By contrast, when $C_2 - C_1$ is nondecreasing on $[-\check{f}, \hat{f}]$ and $f_2^* > 0$ is globally optimal under $C_2$, `exists_poolingGlobalMin_anti_costDiff_of_pos` shows $f_+(C_1) \ge f_2^* > 0$ remains a positive global minimizer under $C_1$, with $-\check{f}$ excluded for all global minimizers whenever either $\mathrm{TC}_{C_2}(f_2^*) < \mathrm{TC}_{C_2}(-\check{f})$ or $(C_2 - C_1)(-\check{f}) < (C_2 - C_1)(f_2^*)$.)
- **Formalized statement**:
  In `Papers/arxiv_2610_12732/PoolingRightMin.lean` and `Papers/arxiv_2610_12732/PoolingOptimal.lean` (`prop_optimal_pooling` and `prop_optimal_pooling_center`), we prove:
  - unconditional monotonicity of the forward-branch minimizer `poolingRightMin` (`f_+`) in `s`, `r`, and `C₂ - C₁` (plus strict interior monotonicity in `poolingRightMin_strictMono_s`, `poolingRightMin_strictMono_r`, and `poolingRightMin_strictAnti_costDiff`),
  - monotonicity `f₁* ≤ f₂*` across any pair of positive global minimizers (`poolingGlobalMin_mono_of_pos`, `poolingGlobalMin_anti_costDiff_of_both_pos`), and
  - preservation of a positive global minimizer `f₁* ≥ f₂* > 0` when marginal flexibility cost decreases (`exists_poolingGlobalMin_anti_costDiff_of_pos`, `poolingGlobalMin_anti_costDiff_of_pos`).
- **Verified counterexamples**:
  In `Papers/arxiv_2610_12732/Errata.lean` with smooth strictly increasing and strictly convex quadratic flexibility cost $C(f) = (2f + f^2/2)/100$ (`erratumFlexCost`, satisfying $C(0) = 0$, $C'(f) = (2 + f)/100 > 0$, and $C''(f) = 1/100 > 0$ across all of $[-\check{f}, \hat{f}]$), $\gamma = 1$, $p_0 = 1/2$, $\theta = 1$, and interior retention probability $\sigma = 1/100 \in (0, 1)$:
  1. **Sign flip under increasing $r$ (`erratum_prop_optimal_pooling_r_sign_flip`)**: With $K_I = K_T = 1$, $\delta_I = 10$, $\delta_T = 1/10$, $\lambda_I = \lambda_T = 4/5$, and $s = 100$, all standing hypotheses of `prop_optimal_pooling` (and strict monotonicity and strict convexity of $C$ on $[-\check{f}, \hat{f}]$) hold; at $r_1 = 1/100$ every global minimizer satisfies $f_1^* > 0$ ($\mathrm{TC}_1(4/5) < \mathrm{TC}_1(-\check{f})$), whereas at $r_2 = 100 > r_1$ the unique global minimizer is $-\check{f} < 0$, so $f_2^* < 0 < f_1^*$.
  2. **Sign flip under increasing $s$ (`erratum_prop_optimal_pooling_s_sign_flip`)**: With $K_I = K_T = 1$, $\delta_I = 1/10$, $\delta_T = 10$, $\lambda_I = \lambda_T = 4/5$, and $r = 100$, all standing hypotheses of `prop_optimal_pooling` (and strict monotonicity and strict convexity of $C$ on $[-\check{f}, \hat{f}]$) hold; at $s_1 = 1/100$ every global minimizer satisfies $f_1^* > 0$ ($\mathrm{TC}_1(4/5) < \mathrm{TC}_1(-\check{f})$), whereas at $s_2 = 1000 > s_1$ the unique global minimizer is $-\check{f} < 0$, so $f_2^* < 0 < f_1^*$.

## Source & Attribution

- **Title**: *Childcare Waitlists*
- **Author(s)**: Yueyang Zhong, Jun Li, Senthil Veeraraghavan
- **Copyright**: Copyright © 2026 Yueyang Zhong, Jun Li, Senthil Veeraraghavan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12732 (`arXiv:2610.12732v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Refined boundary statements**: All 14 numbered lemmas, propositions, and theorems in the compiled source (`sec3-paradox.tex`, `sec4-verification.tex`, `sec5-pooling.tex`, and `A3-paradox.tex`–`A5-pooling.tex`) are formalized. Two statements in Section 5 require boundary refinements matching the appendix derivations in `A5-pooling.tex`:
  1. In Lemma 6(ii), external toddler acceptance $\alpha_T^*(g)$ is antitone on the full feasible move-up interval $[0, K_T \delta_T]$, strictly decreasing on the active external regime $[0, \max(0, g_c)]$, and identically $0$ on $[\max(0, g_c), K_T \delta_T]$ once move-ups saturate external waitlist clearance.
  2. In Proposition 4(ii), comparative statics in wasted-offer cost $s$, idle-slot cost $r$, and marginal flexibility cost $C'$ hold unconditionally for the positive-branch minimizer $f_+ \in [0, \hat{f}]$ (`poolingRightMin`), and hold for global minimizers $f^* \in [-\check{f}, \hat{f}]$ whenever the optimum remains on the positive branch (or under strict cost dominance over $-\check{f}$ when reducing $C'$), whereas a sufficiently large increase in $s$ or $r$ can lower total cost at the reverse-pooling boundary $-\check{f}$ faster than on $[0, \hat{f}]$ and switch the global optimum from $f^* > 0$ to $-\check{f} < 0$.
  Both boundary refinements are paired with concrete rational counterexamples on strictly positive parameters in `Papers/arxiv_2610_12732/Errata.lean` and documented in `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_12732/Defs.lean` | Domain structures (`ChildcareClassroom`, `VerificationPolicy`, `MixedAgeCenter`), probability laws (`enrollmentLaw`, `offerResolutionLaw`, `wastedOfferCountLaw`, `hasLaw_min_enrollment_clocks`), `acceptanceDecay`, `openShare`, `effectiveClearanceRate`, `slotUtilization`, `expectedEmptySlots` |
| `Papers/arxiv_2610_12732/WaitlistDefs.lean` | Extended-real waiting time `expectedWait`, exponential waiting law `waitlistTimeLaw`, integral fixed-point operator `acceptanceOp`, inverse capacity `eqCapacity`, verification closed forms, and mixed-age classroom expressions |
| `Papers/arxiv_2610_12732/Paradox.lean` | Constant-$p$ underenrollment and waiting times (`lemma_paradox`), Phantom Paradox (`prop_phantom_paradox`), stable offer-rate neutrality (`lemma_comp_statics`), wait-dependent utilization/wait (`lemma_alpha_u_wait`), unique impatience fixed point (`alphaStar`, `thm_fixed_point`), regime dichotomy (`lemma_alpha_star`), Amplified Phantom Paradox (`prop_amplified_paradox`), and `ChildcareClassroom` specializations |
| `Papers/arxiv_2610_12732/ParadoxStatics.lean` | Calculus and strict convexity of `eqCapacity`, strict monotonicity/concavity/continuity of `alphaStar` in capacity, and comparative statics (`lemma_alpha_cs`, `lemma_alpha_cs_classroom`) |
| `Papers/arxiv_2610_12732/Verification.lean` | Capacity-balance residual `psiVerify` and equilibrium definitions (`waitVerify`, `alphaVerify`, `verifyActiveQueueAt`, `verifyPhantomQueueAt`, `verifyUtilizationAt`, `verifyThroughputAt`, `verifyTotalCostAt`, `optVerifyThroughput`, `optVerifyFreq`) |
| `Papers/arxiv_2610_12732/VerificationComposition.lean` | Equilibrium acceptance under verification (`thm_alpha_nu`, `thm_alpha_nu_policy`), waitlist composition and slot utilization (`lemma_reverify_composition`, `lemma_reverify_composition_policy`), and bijective throughput reparameterization (`verifyThroughputAt_bijOn`) |
| `Papers/arxiv_2610_12732/VerificationOptimal.lean` | Throughput cost convexity, divergence at capacity limit, accuracy threshold `phiMin`, and optimal verification frequency (`prop_optimal_review`, `prop_optimal_review_policy`) |
| `Papers/arxiv_2610_12732/Transition.lean` | Infant move-up rate `infantGrad`, external toddler equilibrium `toddlerAlpha`, opening share `moveUpShareAt`, toddler utilization `toddlerUtilAt`, regularity/concavity, and move-up transition (`lemma_transition`, `lemma_transition_center`) |
| `Papers/arxiv_2610_12732/PoolingEquilibrium.lean` | Mixed-age equilibrium functions, unique maximal flexible capacity `poolingMaxFlex` (`\hat{f}`), finite toddler wait propagation, and capacity-relief / move-up comparative statics (`lemma_pooling_alpha`, `lemma_pooling_alpha_center`) |
| `Papers/arxiv_2610_12732/PoolingCosts.lean` | Reverse-pooling capacity `poolingMaxReverse` (`\check{f}`), full-domain cost `poolingTotalCost`, marginal threshold `poolingThresholdLHS`, reverse-branch strict monotonicity, and forward-branch strict convexity |
| `Papers/arxiv_2610_12732/PoolingRightMin.lean` | Unique forward-branch minimizer `poolingRightMin` (`f_+`), global minimizer dichotomy on `[-\check{f}, \hat{f}]`, threshold characterization at $f = 0$, and forward-branch comparative statics |
| `Papers/arxiv_2610_12732/PoolingOptimal.lean` | Global-minimizer comparative statics and bundled optimal flexible-slot theorem (`prop_optimal_pooling`, `prop_optimal_pooling_center`) |
| `Papers/arxiv_2610_12732/Witnesses.lean` | Calibrated Michigan infant classroom, verification policy, and mixed-age center instances verifying joint satisfiability of all main-theorem hypotheses |
| `Papers/arxiv_2610_12732/Errata.lean` | Concrete rational counterexamples for the boundary discrepancies in Lemma 6(ii) and Proposition 4(ii) |

## Source Correspondence

| Source Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Lemma 1 (`sec3-paradox.tex:11`) | `lemma_paradox`, `lemma_paradox_classroom`, `lemma_paradox_stochastic` | `Paradox.lean` |
| Proposition 1 (`sec3-paradox.tex:35`) | `prop_phantom_paradox`, `prop_phantom_paradox_classroom` | `Paradox.lean` |
| Lemma 2 (`sec3-paradox.tex:57`) | `lemma_comp_statics`, `lemma_comp_statics_classroom` | `Paradox.lean` |
| Lemma 3 (`sec3-paradox.tex:95`) | `lemma_alpha_u_wait`, `lemma_alpha_u_wait_classroom` | `Paradox.lean` |
| Theorem 1 (`sec3-paradox.tex:117`) | `thm_fixed_point`, `thm_fixed_point_classroom` | `Paradox.lean` |
| Lemma 8 (`A3-paradox.tex:290`) | `lemma_alpha_star` | `Paradox.lean` |
| Proposition 2 (`sec3-paradox.tex:128`) | `prop_amplified_paradox`, `prop_amplified_paradox_classroom` | `Paradox.lean` |
| Lemma 4 (`sec3-paradox.tex:200`) | `lemma_alpha_cs`, `lemma_alpha_cs_classroom` | `ParadoxStatics.lean` |
| Theorem 2 (`sec4-verification.tex:27`) | `thm_alpha_nu`, `thm_alpha_nu_policy` | `VerificationComposition.lean` |
| Lemma 5 (`sec4-verification.tex:46`) | `lemma_reverify_composition`, `lemma_reverify_composition_policy` | `VerificationComposition.lean` |
| Proposition 3 (`sec4-verification.tex:79`) | `prop_optimal_review`, `prop_optimal_review_policy` | `VerificationOptimal.lean` |
| Lemma 6 (`sec5-pooling.tex:50`) | `lemma_transition`, `lemma_transition_center` | `Transition.lean` |
| Lemma 7 (`sec5-pooling.tex:85`) | `lemma_pooling_alpha`, `lemma_pooling_alpha_center` | `PoolingEquilibrium.lean` |
| Proposition 4 (`sec5-pooling.tex:116`) | `prop_optimal_pooling`, `prop_optimal_pooling_center` | `PoolingOptimal.lean` |
