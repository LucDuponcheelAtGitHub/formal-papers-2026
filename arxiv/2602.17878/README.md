# Formalization of `arXiv:2602.17878v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthew X. Burns and Jiaming Liang, *"Improved Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact Proximal Point Frameworks"* (`arXiv:2602.17878v1`, 2026-02-19, pinned to `cleaned_arxiv_2.19.26.tex` and `def.tex`).

## Scope and Verification Summary

- **Axioms**: Every declaration in `Papers.arxiv_2602_17878` and its companion reusable `PaperLib` modules is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical coverage**: All compiled definitions, assumptions, algorithms, lemmas, propositions, theorems, corollaries, examples, and mathematical remarks in Sections 1–5 and Appendices B–E (up to the end of the compiled document at line 2772 of `cleaned_arxiv_2.19.26.tex`) are formalized on canonical Hilbert-space and extended-real convex-analysis carriers (`Mathlib`, `TauCeti`, and `PaperLib`).
- **Formalization notes and repairs**: Three compiled statement/proof-inequality discrepancies (Proposition B.2, Proposition 5.3, and Corollary 3.5) are documented in [Formalization Notes](#formalization-notes), each accompanied by formal standard-Lean-axioms counterexamples on genuine Hilbert-space instances satisfying all standing assumptions together with sharp amended theorems preserving all downstream complexity bounds. In the proof of Corollary 3.2 (Appendix E.1), the terminating multiplier norm bound at iterate `k + 1` adds at most `ρ ‖A x_{k+1} - b‖ ≤ 1 ≤ D` to the step-`k` LOrA distance bound, replacing `2 R_Λ + (1 + ζ) D` by `2 R_Λ + (2 + ζ) D` while keeping the stated asymptotic complexity of Corollary 3.2 unchanged.
- **Empirical content**: Section 6, Section 7, and Appendix A contain empirical experiments (Figures 1–2) and concluding remarks with no formal mathematical claims.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2602_17878`)

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2602_17878.lean` | Root umbrella module re-exporting all 15 paper submodules |
| `Papers/arxiv_2602_17878/Defs.lean` | Solution predicates (eqs. (4)–(5)), Appendix B gradient-mapping and primal-dual gap results (Lemma B.1, Proposition B.2, Lemma B.3), and Note 1 counterexample |
| `Papers/arxiv_2602_17878/LoraFramework.lean` | LOrA framework (Subsection 4.1 & Appendix C.1): the LOrA algorithm, Proposition 4.1, PGM and MPB Examples 4.2–4.3, Lemma C.1, and Theorem 4.4 |
| `Papers/arxiv_2602_17878/FloraFramework.lean` | FLOrA framework scalars, error series, and trajectories (Subsection 4.2 & Appendix C.2): the FLOrA algorithm and Lemma C.2 |
| `Papers/arxiv_2602_17878/FloraComplexity.lean` | FLOrA estimating sequences, linearization, and uniform distance bounds (Subsection 4.2 & Appendix C.2): Lemmas C.3–C.6 and Theorem 4.5 |
| `Papers/arxiv_2602_17878/Acg.lean` | Accelerated Composite Gradient variant (Subsection 2.1 & Appendix D.1): Algorithm 1, Lemmas D.1–D.5, Lemma 2.1, Lemma 2.2, and non-vacuity witness |
| `Papers/arxiv_2602_17878/RestartedAcg.lean` | Restarted ACG (Subsection 2.2, 5.1 & Appendix D.2): Algorithm 2, Lemma 5.1, Proposition 5.2, and amended Proposition 5.3 |
| `Papers/arxiv_2602_17878/RestartedAcgCounterexample.lean` | Note 2 counterexample to the printed inner-iteration bound in Proposition 5.3 and nontrivial LASSO witness for Algorithm 2 |
| `Papers/arxiv_2602_17878/RestartedAcgComplexity.lean` | Theorem 2.3(a)–(b) total complexity for Restarted ACG in both convex (`μ_f = 0`) and strongly convex (`μ_f > 0`) regimes, plus nontrivial LASSO complexity witness |
| `Papers/arxiv_2602_17878/InexactAlm.lean` | Inexact ALM (Subsection 3.1, 5.2 & Appendix E.1): Algorithm 3, Proposition 5.4, Lemma 5.5, Proposition 5.6, and witness |
| `Papers/arxiv_2602_17878/InexactAlmComplexity.lean` | Theorem 3.1, Corollary 3.2, and nontrivial LCQP complexity witness |
| `Papers/arxiv_2602_17878/PerturbedDual.lean` | Symmetrically perturbed primal-dual problem (Subsection 3.2, 5.3 & Appendix E.2): Lemma 3.3, Lemma 5.7, continuity of `perturbedDualOpt`, and intermediate-value existence of Theorem 3.4 parameters `(γ_d, α)` |
| `Papers/arxiv_2602_17878/FastInexactAlm.lean` | Inexact Fast ALM (Subsection 3.2, 5.3 & Appendix E.2): Algorithm 4, Proposition 5.8, Lemma 5.9, and Proposition 5.10 |
| `Papers/arxiv_2602_17878/FastInexactAlmComplexity.lean` | Theorem 3.4, uniform perturbed-dual radius bound `ifalmRCalUpper`, and objective-rescaling Remark (`cleaned_arxiv_2.19.26.tex:852`) |
| `Papers/arxiv_2602_17878/FastInexactAlmErrata.lean` | Note 3 Mode A and Mode B counterexamples refuting the unadjusted statement and proof inequality of Corollary 3.5 (Appendix E.2) |
| `Papers/arxiv_2602_17878/FastInexactAlmPrimal.lean` | Amended Corollary 3.5, large-`ε_g` rescaling Remark (`cleaned_arxiv_2.19.26.tex:881–884`), and nontrivial 2D LCQP complexity witness |

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Optimization/FirstOrder/StrongConvexComposite.lean`: Extensions on `Optimization.ProxMoreau.IsClosedProperConvex`, `μ`-strongly convex extended-real functionals (`Optimization.IsClosedProperStrongConvex`), composite subdifferential sum rule, quadratic-perturbation calculus, and Hilbert-space minimizer existence and closest-minimizer projections.
- `PaperLib/Optimization/NonlinearProgramming/CompositeSlaterDuality.lean`: Linearly constrained composite convex programs (`Optimization.HasLinearCompositeSlater`, `Optimization.linearCompositePrimalVal`, `Optimization.linearCompositeDualObj`), smoothness of the linear augmented Lagrangian, compact-domain Weierstrass attainment, Slater strong duality via Hahn–Banach separation and Banach's open mapping theorem, and unique closest dual maximizers.

## Main Result Correspondence

| Paper Item (`cleaned_arxiv_2.19.26.tex`) | Lean Declaration (`Papers.arxiv_2602_17878`) | Status |
|:--- |:--- |:--- |
| Lemma 2.1 (L411) | `acg_primal_gap_le`, `acg_gradMapping_norm_le` (`Acg.lean`) | Faithful |
| Lemma 2.2 (L421) | `exists_isMinOn_acgTheta_succ`, `acgS_mem_subdifferential`, `acg_psi_sub_aggTheta_min_le`, `acgS_norm_le` (`Acg.lean`) | Faithful |
| Theorem 2.3(a)–(b) (L517) | `restartedAcg_total_complexity_convex`, `restartedAcg_total_complexity_strongConvex` (`RestartedAcgComplexity.lean`) | Faithful (via repaired Proposition 5.3) |
| Theorem 3.1 (L656) | `inexactAlm_total_complexity` (`InexactAlmComplexity.lean`) | Faithful |
| Corollary 3.2 (L670) | `inexactAlm_primal_complexity` (`InexactAlmComplexity.lean`) | Faithful (proof constant adjusted from `1 + ζ` to `2 + ζ`) |
| Lemma 3.3 (L755) | `exists_mem_subdifferential_linearLagrangian_of_perturbed`, `isEpsPrimalDualSol_of_perturbed` (`PerturbedDual.lean`) | Faithful |
| Theorem 3.4 (L816) | `fastInexactAlm_total_complexity` (`FastInexactAlmComplexity.lean`) | Faithful |
| Corollary 3.5 (L839) | Counterexamples `exists_counterexample_cor_aalm_complexity_pd_literal_precond`, `exists_counterexample_cor_aalm_complexity_pd_proof_bound` (`FastInexactAlmErrata.lean`); repair `fastInexactAlm_primal_complexity` (`FastInexactAlmPrimal.lean`) | Discrepancy repaired (`## Formalization Notes` §3) |
| Rescaling Remarks (L852, L881) | `ifalm_rescaled_total_complexity` (`FastInexactAlmComplexity.lean`), `ifalm_rescaled_primal_complexity` (`FastInexactAlmPrimal.lean`) | Faithful |
| Proposition 4.1 (L956) | `lora_prox_subproblem_gap_le` (`LoraFramework.lean`) | Faithful |
| Examples 4.2–4.3 (PGM & MPB, L971, L1007) | `isLoraTrajectory_proxGradIter`, `isLoraTrajectory_mpb` (`LoraFramework.lean`) | Faithful |
| Theorem 4.4 (L1043) | `lora_min_step_norm_le`, `lora_min_obj_gap_le` (`LoraFramework.lean`) | Faithful |
| Theorem 4.5 (L1108) | `flora_obj_gap_le`, `flora_step_norm_le`, `flora_min_step_norm_le` (`FloraComplexity.lean`) | Faithful |
| Proposition 5.2 (L1157) | `restartedAcg_obj_gap_le_of_prefix` (`RestartedAcg.lean`) | Faithful |
| Proposition 5.3 (L1168) | Counterexample `exists_counterexample_prop_inner_to_outer_unrepaired` (`RestartedAcgCounterexample.lean`); repair `restartedAcg_innerStop_of_ge_innerBound` (`RestartedAcg.lean`) | Discrepancy repaired (`## Formalization Notes` §2) |
| Proposition 5.4 (L1211) | `isAlmStep_of_acg_ge_almInnerBound`, `almInnerBound_le` (`InexactAlm.lean`) | Faithful |
| Lemma 5.5 (L1232) | `almDualGamma_le_neg_dual`, `alm_next_lam_isMin_dualGamma` (`InexactAlm.lean`) | Faithful |
| Proposition 5.6 (L1252) | `alm_step_lora_or_stop`, `isLoraPrefix_of_isAlmPrefix_not_stop` (`InexactAlm.lean`) | Faithful |
| Lemma 5.7 (L1346) | `perturbedDualOpt_dist_le`, `max_one_perturbedDualOpt_dist_le` (`PerturbedDual.lean`) | Faithful |
| Proposition 5.8 (L1355) | `acgTildeX_norm_gradMapping_le_of_ifalmInnerBound`, `ifalmInnerBound_le` (`FastInexactAlm.lean`) | Faithful |
| Lemma 5.9 (L1388) | `ifalmDualGamma_le`, `ifalmHatLam_isMin_ifalmDualGamma`, `ifalmDualGamma_at_ifalmHatLam`, `ifalmNextNu_eq_floraNextX`, `floraConstC_le_of_le_nine_tenths` (`FastInexactAlm.lean`) | Faithful |
| Proposition 5.10 (L1426) | `isFloraPrefix_or_exists_isEpsPrimalDualSol_of_ifalmPrefix` (`FastInexactAlm.lean`), `isFloraPrefix_or_exists_isIfalmStop_of_ifalmPrefix`, `isFloraPrefix_of_ifalmPrefix_not_stop` (`FastInexactAlmComplexity.lean`) | Faithful |
| Lemma B.1 (L1716) | `gradMapping_sub_optimal_gap`, `exists_mem_subdifferential_of_norm_gradMapping_le`, `norm_gradMapping_add_quad_sub_le` (`Defs.lean`) | Faithful |
| Proposition B.2 (L1773) | Counterexample `exists_counterexample_prop_lag_subgradient_unrepaired`; repair `exists_mem_subdifferential_linearLagrangian_of_norm_gradMapping_le` (`Defs.lean`) | Discrepancy repaired (`## Formalization Notes` §1) |
| Lemma B.3 (L1831) | `abs_compositeObj_sub_primalVal_le_of_isEpsPrimalDualSol` (`Defs.lean`) | Faithful |

## Formalization Notes

This section records compiled statement and proof-inequality discrepancies identified while formalizing Matthew X. Burns and Jiaming Liang, *"Improved Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact Proximal Point Frameworks"* (`arXiv:2602.17878v1`, compiled source `cleaned_arxiv_2.19.26.tex`). Each item is paired with a formal counterexample and an adjusted formulation proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine Hilbert-space instances satisfying all standing and local assumptions of the paper.

---

### 1. Step size in `x^+` in Proposition B.2 (`cleaned_arxiv_2.19.26.tex:1773–1780`)

- **Location**: Appendix B, Proposition B.2, `cleaned_arxiv_2.19.26.tex:1773–1780` (`arXiv:2602.17878v1`).
- **Printed statement**: Under Assumption 2, for `η ≤ M_ρ⁻¹` and `‖G^η_{L_ρ(·, λ)}(x̃)‖ ≤ ε / 2`, the proposition defines
  $$x^+ = \tilde{x} - M_\rho^{-1}\mathcal{G}^\eta_{\mathcal{L}_\rho(\cdot,\lambda)}(\tilde{x}), \qquad \lambda^+ = \lambda + \rho(Ax^+ - b),$$
  and claims there exists `v ∈ ∂L(·, λ^+)(x^+)` with `‖v‖ ≤ ε`.
- **Note**: The proof invokes Lemma B.1(b) with gradient-mapping step size `η`, which yields a subgradient at `x^+ = x̃ - η G^η_{L_ρ(·, λ)}(x̃) = prox_{η h}(x̃ - η ∇L_ρ(x̃, λ)) ∈ dom h`. When `η < M_ρ⁻¹`, replacing `η` by `M_ρ⁻¹` in the update for `x^+` can push `x^+` outside `dom h`, where `∂L(·, λ^+)(x^+)` is empty.
- **Formal counterexample**: `Papers.arxiv_2602_17878.exists_counterexample_prop_lag_subgradient_unrepaired` (`Papers/arxiv_2602_17878/Defs.lean`), constructed on `EuclideanSpace ℝ (Fin 1)` with `f(x) = -10 x`, `h = ι_{[-1, 1]}`, `A = id`, `b = 0`, `L_f = 1`, `D = 2`, `ρ = 1`, `M_ρ = 2`, `η = 1/4 < 1/2`, `λ = 0`, `x̃ = 1/2`, `ε = 4`, where `x^+ = 3/2 ∉ [-1, 1]` and `∂L(·, λ^+)(x^+) = ∅`.
- **Formalization**: Setting `x^+ = proxGradStep (∇L_ρ(·, λ)) h η x̃ = x̃ - η G^η_{L_ρ(·, λ)}(x̃)` (matching Lemma B.1(b) and every downstream call in Algorithms 3 and 4) yields `v ∈ ∂L(·, λ^+)(x^+)` with `‖v‖ ≤ ε`. Proved in `Papers.arxiv_2602_17878.exists_mem_subdifferential_linearLagrangian_of_norm_gradMapping_le` (`Papers/arxiv_2602_17878/Defs.lean`).

---

### 2. Spurious `1/2` factor in the logarithmic inner-iteration bound of Proposition 5.3 (`cleaned_arxiv_2.19.26.tex:1168–1174`)

- **Location**: Subsection 5.1, Proposition 5.3, `cleaned_arxiv_2.19.26.tex:1168–1174` (`arXiv:2602.17878v1`), and its proof in Appendix D.2 (`cleaned_arxiv_2.19.26.tex:2562–2591`).
- **Printed statement**: Assuming `λ ≥ 1 / (L_f - μ_f)`, each ACG call in Step 2 of Algorithm 2 is claimed to satisfy the inner termination condition (29) after at most
  $$1 + \left\lceil \min\left\{ 2\sqrt{10\sigma^{-1}\lambda(L_f - \mu_f)},\; \left(\frac{1}{4} + \frac{1}{2}\sqrt{\frac{2\lambda(L_f - \mu_f)}{1 + \lambda\mu_f}}\right)\ln\bigl(10\sigma^{-1}\lambda(L_f - \mu_f)\bigr) \right\} \right\rceil$$
  ACG iterations.
- **Note**: In the exponential-growth branch, the growth rate of the ACG weight sequence `A_j` satisfies `A_j ≥ (1 + 1 / (2 √(2 κ)))^{2 j}` rather than a base with half the radical, so solving `A_j ≥ 10 σ⁻¹ λ (L_f - μ_f)` for `j` gives a logarithmic coefficient of `1/4 + √(2 λ (L_f - μ_f) / (1 + λ μ_f))` rather than `1/4 + (1/2) √(2 λ (L_f - μ_f) / (1 + λ μ_f))`.
- **Formal counterexample**: `Papers.arxiv_2602_17878.exists_counterexample_prop_inner_to_outer_unrepaired` (`Papers/arxiv_2602_17878/RestartedAcgCounterexample.lean`), constructed on `H = ℝ` with `f(x) = x^2`, `h = 0`, `L_f = 2`, `μ_f = 1`, `λ = 100`, `σ = 7/10`, `ṽ = 1`, satisfying all hypotheses of Assumption 1 and Proposition 5.3: the printed formula evaluates to `8`, whereas the inner stopping criterion (29) fails for every `1 ≤ j ≤ 8`.
- **Formalization**: Removing the factor `1/2` in front of the radical defines `restartedAcgInnerBound`, which guarantees termination in `Papers.arxiv_2602_17878.restartedAcg_innerStop_of_ge_innerBound` (`Papers/arxiv_2602_17878/RestartedAcg.lean`) and preserves the exact asymptotic complexity of Theorem 2.3 (proved in `Papers/arxiv_2602_17878/RestartedAcgComplexity.lean`).

---

### 3. Parameter scaling and dual-radius inequality in Corollary 3.5 (`cleaned_arxiv_2.19.26.tex:839–848` and `2727–2751`)

- **Location**: Subsection 3.2, Corollary 3.5 (`cleaned_arxiv_2.19.26.tex:839–848`) and Appendix E.2 (proof of Corollary 3.5, `cleaned_arxiv_2.19.26.tex:2727–2751`) (`arXiv:2602.17878v1`).
- **Printed statement and proof**: Under `ε_g ≤ 2 ‖A‖^2 (D + R) / L_f`, Corollary 3.5 sets `ε = ε_g / (2 (D + R̂_Λ))` in the statement (line 840) and `ε = ε_g / (2 (D + R))` in the proof (line 2750), asserting at line 2748 that `R_Λ ≤ D + ρ ‖Ax_k - b‖ + 2 R` in order to convert an `ε`-primal-dual solution from Theorem 3.4 into an `ε_g`-primal solution via Lemma B.3.
- **Discrepancy (two distinct failure modes)**:
  1. **Mode A (literal statement parameter `ε = ε_g / (2 (D + R̂_Λ))`, line 840)**: Because `R ≥ (2 / √(3/4) + 1) max{1, ‖λ̃_*‖} > 3`, taking `ε_g` up to `2 ‖A‖^2 (D + R) / L_f` with `ε = ε_g / (2 (D + R̂_Λ))` can violate Theorem 3.4's required precondition `ε ≤ ‖A‖^2 / L_f` (equivalently `4 σ ρ ε ≤ 1`).
     - Formal counterexample: `Papers.arxiv_2602_17878.exists_counterexample_cor_aalm_complexity_pd_literal_precond` (`Papers/arxiv_2602_17878/FastInexactAlmErrata.lean`), on `EuclideanSpace ℝ (Fin 1)` with `f(x) = ‖x‖^2 / 2`, `h = ι_{[-1, 1]}`, `A = id`, `b = 0`, `L_f = 1`, `D = 2`, `x_0 = 0`, `λ_* = 0`, `ε_g = 9`, where `ε_g ≤ 2 ‖A‖^2 (D + R) / L_f` holds for every `γ_d, α ≥ 0` while `ε = 3/2 > 1 = ‖A‖^2 / L_f`.
  2. **Mode B (proof parameter `ε = ε_g / (2 (D + R))` and inequality `R_Λ ≤ D + ρ ‖Ax_k - b‖ + 2 R`, lines 2746–2750)**: The dual regularizer `-(γ_d / 2) ‖λ‖^2` in `d̃` shrinks `‖λ̃_*‖` relative to `R_Λ = ‖λ_*‖`. When `‖A‖` is large (so `ε = ‖A‖^2 / L_f` and `γ_d` are large), `‖λ̃_*‖` can remain bounded by `1` while `‖λ_*‖` is arbitrarily large, causing `R_Λ ≤ D + ρ ‖Ax_k - b‖ + 2 R` to fail and allowing Algorithm 4 to terminate at an `ε`-primal-dual solution whose primal gap exceeds `ε_g`.
     - Formal counterexample: `Papers.arxiv_2602_17878.exists_counterexample_cor_aalm_complexity_pd_proof_bound` (`Papers/arxiv_2602_17878/FastInexactAlmErrata.lean`), on `EuclideanSpace ℝ (Fin 1)` with `f(x) = -10^{16} x`, `h = ι_{[-1, 1]}`, `A = 10^5 · id`, `b = 0`, `L_f = 1`, `D = 2`, `x_0 = 1`, satisfying every standing assumption (Assumption 2), all Theorem 3.4 parameter conditions (`γ_d, α`), and `ε_g = 2 (D + R) ε ≤ 2 ‖A‖^2 (D + R) / L_f`, where `‖λ_*‖ = 10^{11} > 4539 ≥ D + ρ ‖A x_1 - b‖ + 2 R` and Algorithm 4 halts at `k = 0` at an `ε`-primal-dual solution failing `IsEpsPrimalSol` at `ε_g`.
- **Formalization**: Using the uniform upper bound `R_hi := ifalmRCalUpper (max 1 ‖λ_*‖) D = 20575296 (R̂_Λ + D)` (proved in `FastInexactAlmComplexity.lean` to satisfy both `R ≤ R_hi` and `R_Λ ≤ R̂_Λ ≤ R_hi`), setting `ε = ε_g / (2 (D + R_hi))` under `ε_g ≤ 2 ‖A‖^2 (D + R_hi) / L_f` ensures both `ε ≤ ‖A‖^2 / L_f` and `max {‖λ_*‖, ‖λ_{k+1}‖ + D} ≤ 2 (D + R_hi)`. This yields an `ε_g`-primal solution with the exact asymptotic complexity stated in Corollary 3.5 in `(R̂_Λ, D, L_f, ‖A‖, ε_g)`, proved in `Papers.arxiv_2602_17878.fastInexactAlm_primal_complexity` together with the large-`ε_g` rescaling remark `Papers.arxiv_2602_17878.ifalm_rescaled_primal_complexity` and a nontrivial 2D LCQP witness `Papers.arxiv_2602_17878.exists_nontrivial_ifalm_complexity_witness` (`Papers/arxiv_2602_17878/FastInexactAlmPrimal.lean`).

## Source & Attribution

- **Title**: *Improved Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact Proximal Point Frameworks*
- **Author(s)**: Matthew X. Burns, Jiaming Liang
- **Copyright**: Copyright © 2026 Matthew X. Burns, Jiaming Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.17878 (`arXiv:2602.17878v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
