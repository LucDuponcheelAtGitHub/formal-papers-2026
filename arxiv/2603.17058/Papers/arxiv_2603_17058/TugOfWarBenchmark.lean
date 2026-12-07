module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdis Rabbani, Navid Mojahed, Shima
   Nazari, "Asymmetric Nash Seeking via Best Response Maps: Global Linear Convergence and
   Robustness to Inexact Reaction Models", arXiv:2603.17058 (v1),
   https://arxiv.org/abs/2603.17058v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17058.Robustness
public import Papers.arxiv_2603_17058.TugOfWarExample

/-!
# Concrete Five-Step Tug-of-War Cart Benchmark Instantiation

This module instantiates all main theoretical guarantees of `arXiv:2603.17058v1`—equilibrium
existence, uniqueness, global linear convergence under exact best response, and $O(\varepsilon)$
neighborhood robustness under both first-order Taylor and constant-perturbation inexact reaction
models—on the concrete five-step ($N = 5$) tug-of-war cart game on `EuclideanSpace ℝ (Fin 5)` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_17058.benchmarkX₁`, `Papers.arxiv_2603_17058.benchmarkX₂`,
  `Papers.arxiv_2603_17058.benchmarkCost`, `Papers.arxiv_2603_17058.benchmarkBR₂`,
  `Papers.arxiv_2603_17058.benchmarkApproxBR₂`: five-step tug-of-war cart benchmark objects.
- `Papers.arxiv_2603_17058.norm_benchmarkStateHessian_lt`,
  `Papers.arxiv_2603_17058.benchmark_coupling_dominance`,
  `Papers.arxiv_2603_17058.benchmark_maxStepsize_pos`: certified rational spectral-trace and
  dominance bounds.
- `Papers.arxiv_2603_17058.benchmark_exists_isNashEquilibrium`,
  `Papers.arxiv_2603_17058.benchmark_existsUnique_isNashEquilibrium`,
  `Papers.arxiv_2603_17058.benchmark_linear_convergence`,
  `Papers.arxiv_2603_17058.benchmark_joint_instantiation`: exact-game existence, uniqueness, and
  global linear convergence on `EuclideanSpace ℝ (Fin 5)`.
- `Papers.arxiv_2603_17058.abs_benchmarkStageTaylor_sub_le`,
  `Papers.arxiv_2603_17058.benchmark_robust_inexact_taylor`,
  `Papers.arxiv_2603_17058.benchmark_robust_inexact_add_const`: certified Taylor-surrogate and
  additive-perturbation $O(\varepsilon)$ robustness guarantees on `EuclideanSpace ℝ (Fin 5)`.

## Source correspondence

Anchored to `root.tex` (`arXiv:2603.17058v1`, Section VI, `root.tex:1255–1453`): the concrete
$N = 5$ parameter set and $O(\varepsilon)$ scaling envelopes $R_u(\varepsilon), R_v(\varepsilon)$
(`root.tex:1336–1453`). `benchmarkIter₁_def` and `benchmarkInexactIter₁_def` provide unfolding
interfaces for the benchmark iterate sequences.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2603_17058

section ConcreteBenchmark

/-- Five-step horizon $N = 5$ of the concrete tug-of-war cart benchmark. -/
abbrev benchmarkHorizon : ℕ := 5

/-- Player 1 lower force bound $u_{\min} = -3$. -/
def benchmarkUMin : ℝ := -3

/-- Player 1 upper force bound $u_{\max} = 3$. -/
def benchmarkUMax : ℝ := 3

/-- Sampling period $\Delta t = 1 / 5$. -/
noncomputable def benchmarkDt : ℝ := 1 / 5

/-- Cart mass $m = 1$. -/
def benchmarkMCart : ℝ := 1

/-- Viscous drag coefficient $b = 3 / 5$. -/
noncomputable def benchmarkBDrag : ℝ := 3 / 5

/-- Control effort penalty weight $q_u = 7 / 20$. -/
noncomputable def benchmarkQU : ℝ := 7 / 20

/-- Predicted position penalty weight $q_{\mathrm{pos}} = 8 / 25$. -/
noncomputable def benchmarkQPos : ℝ := 8 / 25

/-- Predicted velocity penalty weight $q_{\mathrm{vel}} = 1 / 100$. -/
noncomputable def benchmarkQVel : ℝ := 1 / 100

/-- Forward displacement pull reward $r_{\mathrm{pull}} = 27 / 5$. -/
noncomputable def benchmarkRPull : ℝ := 27 / 5

/-- Bilinear action-coupling coefficient $\gamma = 1 / 100$. -/
noncomputable def benchmarkGamma : ℝ := 1 / 100

/-- Player 2 saturation limit $v_{\max} = 9 / 5$. -/
noncomputable def benchmarkVMax : ℝ := 9 / 5

/-- Player 2 reaction steepness $\kappa = 3 / 5$. -/
noncomputable def benchmarkKappa : ℝ := 3 / 5

/-- Player 2 nominal bias $v_{\mathrm{bar}} = 9 / 10$. -/
noncomputable def benchmarkVBar : ℝ := 9 / 10

/-- Player 2 reaction sensitivity $c_{\mathrm{react}} = 9 / 10$. -/
noncomputable def benchmarkCReact : ℝ := 9 / 10

/-- Player 1 feasible box $[-3, 3]^5 \subseteq \mathbb{R}^5$ in the benchmark game. -/
def benchmarkX₁ : Set (EuclideanSpace ℝ (Fin 5)) :=
  boxControlSet 5 benchmarkUMin benchmarkUMax

/-- Player 2 feasible $\ell_\infty$-ball $\{v \in \mathbb{R}^5 \mid \|v\|_\infty \le 9 / 5\}$. -/
noncomputable def benchmarkX₂ : Set (EuclideanSpace ℝ (Fin 5)) :=
  linfBallSet 5 benchmarkVMax

/-- Player 1 stacked cost $J_1$ for the five-step tug-of-war cart benchmark. -/
noncomputable def benchmarkCost :
    EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) → ℝ :=
  tugOfWarCost benchmarkDt benchmarkMCart benchmarkBDrag benchmarkQU benchmarkQPos benchmarkQVel
    benchmarkRPull benchmarkGamma

/-- Player 2 exact stagewise `tanh` reaction map $\mathrm{BR}_2$ for the five-step benchmark. -/
noncomputable def benchmarkBR₂ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  tugOfWarBR₂ 5 benchmarkVMax benchmarkKappa benchmarkVBar benchmarkCReact

/-- Player 2 first-order Taylor approximate reaction map $\widehat{\mathrm{BR}}_2$ for the
five-step benchmark. -/
noncomputable def benchmarkApproxBR₂ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  tugOfWarApproxBR₂ 5 benchmarkVMax benchmarkKappa benchmarkVBar benchmarkCReact

/-- Certified strong convexity modulus $\mu = 7 / 20$ on the five-step benchmark. -/
noncomputable def benchmarkMu : ℝ := 7 / 20

/-- Certified rational own-gradient Lipschitz bound $L_1 = 3 / 8$ on the five-step benchmark. -/
noncomputable def benchmarkL₁ : ℝ := 3 / 8

/-- Certified rational cross-gradient Lipschitz bound $L_{12} = 7 / 200$ on the benchmark. -/
noncomputable def benchmarkL₁₂ : ℝ := 7 / 200

/-- Exact stagewise reaction Lipschitz modulus $L_2 = 243 / 250$ on the benchmark. -/
noncomputable def benchmarkL₂ : ℝ := 243 / 250

/-- Certified rational upper bound $1629 / 250$ on the stagewise Taylor approximation error over
$[-3, 3]$. -/
noncomputable def benchmarkTaylorStageBound : ℝ := 1629 / 250

/-- On the five-step benchmark, $\|M\| < 1 / 40$. -/
theorem norm_benchmarkStateHessian_lt :
    ‖tugOfWarStateHessian 5 benchmarkDt benchmarkMCart benchmarkBDrag
        benchmarkQPos benchmarkQVel‖ < 1 / 40 := by
  have hle := norm_tugOfWarStateHessian_le_trace (N := 5)
    (dt := benchmarkDt) (mCart := benchmarkMCart) (bDrag := benchmarkBDrag)
    (qPos := benchmarkQPos) (qVel := benchmarkQVel)
    (by norm_num [benchmarkQPos]) (by norm_num [benchmarkQVel])
  refine lt_of_le_of_lt hle ?_
  rw [tugOfWarStateTrace_def]
  simp only [Fin.sum_univ_five, cartImpulseState_apply, cartState_succ,
    EuclideanSpace.single, PiLp.zero_apply,
    benchmarkDt, benchmarkMCart, benchmarkBDrag, benchmarkQPos, benchmarkQVel]
  norm_num

/-- Nonempty, convex, compact feasibility of `benchmarkX₁`. -/
theorem isCompactConvexFeasible_benchmarkX₁ : IsCompactConvexFeasible benchmarkX₁ :=
  isCompactConvexFeasible_boxControlSet (by norm_num [benchmarkUMin, benchmarkUMax])

/-- `benchmarkX₁` contains at least two distinct control trajectories. -/
theorem nontrivial_benchmarkX₁ : benchmarkX₁.Nontrivial :=
  nontrivial_boxControlSet (by decide) (by norm_num [benchmarkUMin, benchmarkUMax])

/-- Nonempty, convex, compact feasibility of `benchmarkX₂`. -/
theorem isCompactConvexFeasible_benchmarkX₂ : IsCompactConvexFeasible benchmarkX₂ :=
  isCompactConvexFeasible_linfBallSet (by norm_num [benchmarkVMax])

/-- Strong convexity and differentiability of `benchmarkCost` on `benchmarkX₁` for any $X_2$. -/
theorem isStronglyConvexDiffCostOn_benchmarkCost (X₂ : Set (EuclideanSpace ℝ (Fin 5))) :
    IsStronglyConvexDiffCostOn benchmarkX₁ X₂ benchmarkMu benchmarkCost :=
  isStronglyConvexDiffCostOn_boxControlSet_tugOfWarCost
    (by norm_num [benchmarkQU, benchmarkMu])
    (by norm_num [benchmarkQPos])
    (by norm_num [benchmarkQVel])

/-- Own-gradient $L_1$-smoothness of `benchmarkCost` with $L_1 = 3 / 8$ on any $X_2$. -/
theorem isOwnGradLipschitzOn_benchmarkCost (X₂ : Set (EuclideanSpace ℝ (Fin 5))) :
    IsOwnGradLipschitzOn benchmarkX₁ X₂ benchmarkL₁ benchmarkCost := by
  refine isOwnGradLipschitzOn_tugOfWarCost ?_
  have hM := norm_benchmarkStateHessian_lt
  have hqU : |benchmarkQU| = 7 / 20 := by norm_num [benchmarkQU]
  rw [hqU, benchmarkL₁]
  linarith

/-- Cross-gradient $L_{12}$-Lipschitz continuity of `benchmarkCost` with $L_{12} = 7 / 200$ on
any opponent set $X_2$ (including `benchmarkX₂` and `Set.univ`). -/
theorem isCrossGradLipschitzOn_benchmarkCost (X₂ : Set (EuclideanSpace ℝ (Fin 5))) :
    IsCrossGradLipschitzOn benchmarkX₁ X₂ benchmarkL₁₂ benchmarkCost := by
  refine isCrossGradLipschitzOn_tugOfWarCost ?_
  have hM := norm_benchmarkStateHessian_lt
  have hγ : |benchmarkGamma| = 1 / 100 := by norm_num [benchmarkGamma]
  rw [hγ, benchmarkL₁₂]
  linarith

/-- Single-valued Lipschitz reaction regularity of `benchmarkBR₂` with $L_2 = 243 / 250$. -/
theorem isLipschitzBestResponseMapOn_benchmarkBR₂ :
    IsLipschitzBestResponseMapOn benchmarkX₁ benchmarkX₂ benchmarkL₂ benchmarkBR₂ := by
  change IsLipschitzBestResponseMapOn (boxControlSet 5 benchmarkUMin benchmarkUMax)
    (linfBallSet 5 benchmarkVMax) benchmarkL₂
    (tugOfWarBR₂ 5 benchmarkVMax benchmarkKappa benchmarkVBar benchmarkCReact)
  have h := isLipschitzBestResponseMapOn_tugOfWarBR₂ (N := 5)
    (uMin := benchmarkUMin) (uMax := benchmarkUMax) (vMax := benchmarkVMax)
    (κ := benchmarkKappa) (vBar := benchmarkVBar) (cReact := benchmarkCReact)
    (by norm_num [benchmarkVMax])
  have hL₂ : benchmarkVMax * |benchmarkKappa * benchmarkCReact| = benchmarkL₂ := by
    norm_num [benchmarkVMax, benchmarkKappa, benchmarkCReact, benchmarkL₂]
  rwa [hL₂] at h

/-- Strict coupling dominance $L_{12} L_2 < \mu$ on the concrete five-step benchmark. -/
theorem benchmark_coupling_dominance : benchmarkL₁₂ * benchmarkL₂ < benchmarkMu := by
  norm_num [benchmarkL₁₂, benchmarkL₂, benchmarkMu]

/-- Strict positivity of the stepsize threshold $\alpha_{\max} > 0$ on the benchmark. -/
theorem benchmark_maxStepsize_pos :
    0 < maxStepsize benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ :=
  maxStepsize_pos benchmark_coupling_dominance <| monotonicityMargin_le_effectiveLipschitzConst
    (by norm_num [benchmarkMu, benchmarkL₁]) (by norm_num [benchmarkL₁₂])
    (by norm_num [benchmarkL₂])

/-- Player 1 exact projected gradient--best response iterate sequence on the benchmark. -/
noncomputable def benchmarkIter₁ (α : ℝ) (u₀ : EuclideanSpace ℝ (Fin 5)) :
    ℕ → EuclideanSpace ℝ (Fin 5) :=
  pgBrIter₁ benchmarkX₁
    (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).1
    (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).2.2.isComplete
    (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).2.1
    benchmarkCost benchmarkBR₂ α u₀

/-- Definitional unfolding of `benchmarkIter₁`. -/
lemma benchmarkIter₁_def (α : ℝ) (u₀ : EuclideanSpace ℝ (Fin 5)) :
    benchmarkIter₁ α u₀ = pgBrIter₁ benchmarkX₁
      (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).1
      (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).2.2.isComplete
      (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).2.1
      benchmarkCost benchmarkBR₂ α u₀ := by rfl

/-- Player 1 inexact projected gradient--best response iterate sequence on the benchmark for an
arbitrary reaction surrogate `approxBR₂`. -/
noncomputable def benchmarkInexactIter₁ (approxBR₂ : EuclideanSpace ℝ (Fin 5) →
    EuclideanSpace ℝ (Fin 5)) (α : ℝ) (u₀ : EuclideanSpace ℝ (Fin 5)) :
    ℕ → EuclideanSpace ℝ (Fin 5) :=
  pgBrIter₁ benchmarkX₁
    (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).1
    (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).2.2.isComplete
    (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).2.1
    benchmarkCost approxBR₂ α u₀

/-- Definitional unfolding of `benchmarkInexactIter₁`. -/
lemma benchmarkInexactIter₁_def (approxBR₂ : EuclideanSpace ℝ (Fin 5) →
    EuclideanSpace ℝ (Fin 5)) (α : ℝ) (u₀ : EuclideanSpace ℝ (Fin 5)) :
    benchmarkInexactIter₁ approxBR₂ α u₀ = pgBrIter₁ benchmarkX₁
      (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).1
      (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).2.2.isComplete
      (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).2.1
      benchmarkCost approxBR₂ α u₀ := by rfl

/-- Instantiation of equilibrium existence (`exists_isNashEquilibrium`) on the concrete five-step
tug-of-war cart game. -/
theorem benchmark_exists_isNashEquilibrium :
    ∃ p, IsNashEquilibrium benchmarkX₁ benchmarkX₂ benchmarkCost
      (singletonCorrespondence benchmarkBR₂) p :=
  exists_isNashEquilibrium isCompactConvexFeasible_benchmarkX₁ isCompactConvexFeasible_benchmarkX₂
    (isStronglyConvexDiffCostOn_benchmarkCost benchmarkX₂).isContConvexCostOn
    isLipschitzBestResponseMapOn_benchmarkBR₂.isRegularBestResponseOn

/-- Instantiation of equilibrium uniqueness
(`existsUnique_isNashEquilibrium_singletonCorrespondence`) on the concrete five-step tug-of-war
cart game. -/
theorem benchmark_existsUnique_isNashEquilibrium :
    ∃! p, IsNashEquilibrium benchmarkX₁ benchmarkX₂ benchmarkCost
      (singletonCorrespondence benchmarkBR₂) p :=
  existsUnique_isNashEquilibrium_singletonCorrespondence
    isCompactConvexFeasible_benchmarkX₁ isCompactConvexFeasible_benchmarkX₂
    (isStronglyConvexDiffCostOn_benchmarkCost benchmarkX₂)
    (isCrossGradLipschitzOn_benchmarkCost benchmarkX₂)
    isLipschitzBestResponseMapOn_benchmarkBR₂ benchmark_coupling_dominance

/-- Instantiation of global linear convergence (`linear_convergence`) on the concrete five-step
tug-of-war cart game for every admissible stepsize $\alpha \in (0, \alpha_{\max})$ and initial
point $u^0 \in \text{`benchmarkX₁`}$. -/
theorem benchmark_linear_convergence {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (maxStepsize benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂))
    {u₀ : EuclideanSpace ℝ (Fin 5)} (hu₀ : u₀ ∈ benchmarkX₁)
    {pStar : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)}
    (hpStar : IsNashEquilibrium benchmarkX₁ benchmarkX₂ benchmarkCost
      (singletonCorrespondence benchmarkBR₂) pStar) :
    contractionFactor benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α ∈ Set.Ico 0 1 ∧
      (∀ k, ‖benchmarkIter₁ α u₀ k - pStar.1‖ ≤
        contractionFactor benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α ^ k *
          ‖u₀ - pStar.1‖) ∧
      (∀ k, ‖pgBrIter₂ benchmarkBR₂ (benchmarkIter₁ α u₀) k - pStar.2‖ ≤
        benchmarkL₂ * contractionFactor benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α ^ k *
          ‖u₀ - pStar.1‖) ∧
      Tendsto (benchmarkIter₁ α u₀) atTop (𝓝 pStar.1) ∧
      Tendsto (pgBrIter₂ benchmarkBR₂ (benchmarkIter₁ α u₀)) atTop (𝓝 pStar.2) := by
  rw [benchmarkIter₁_def]
  exact linear_convergence isCompactConvexFeasible_benchmarkX₁ nontrivial_benchmarkX₁
    isCompactConvexFeasible_benchmarkX₂ (isStronglyConvexDiffCostOn_benchmarkCost benchmarkX₂)
    (isCrossGradLipschitzOn_benchmarkCost benchmarkX₂) isLipschitzBestResponseMapOn_benchmarkBR₂
    (isOwnGradLipschitzOn_benchmarkCost benchmarkX₂) benchmark_coupling_dominance hα hu₀ hpStar

/-- Joint instantiation of equilibrium existence, uniqueness, and global linear convergence at the
midpoint stepsize $\alpha = \frac{1}{2} \alpha_{\max} \in (0, \alpha_{\max})$ on the concrete
five-step tug-of-war cart benchmark on `EuclideanSpace ℝ (Fin 5)`. -/
theorem benchmark_joint_instantiation :
    let α := maxStepsize benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ / 2
    α ∈ Set.Ioo 0 (maxStepsize benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂) ∧
      contractionFactor benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α ∈ Set.Ico 0 1 ∧
      ∃! pStar, IsNashEquilibrium benchmarkX₁ benchmarkX₂ benchmarkCost
          (singletonCorrespondence benchmarkBR₂) pStar ∧
        ∀ u₀ ∈ benchmarkX₁,
          (∀ k, ‖benchmarkIter₁ α u₀ k - pStar.1‖ ≤
            contractionFactor benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α ^ k *
              ‖u₀ - pStar.1‖) ∧
          (∀ k, ‖pgBrIter₂ benchmarkBR₂ (benchmarkIter₁ α u₀) k - pStar.2‖ ≤
            benchmarkL₂ *
              contractionFactor benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α ^ k *
              ‖u₀ - pStar.1‖) ∧
          Tendsto (benchmarkIter₁ α u₀) atTop (𝓝 pStar.1) ∧
          Tendsto (pgBrIter₂ benchmarkBR₂ (benchmarkIter₁ α u₀)) atTop (𝓝 pStar.2) := by
  intro α
  have hα : α ∈ Set.Ioo 0 (maxStepsize benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂) :=
    ⟨half_pos benchmark_maxStepsize_pos, half_lt_self benchmark_maxStepsize_pos⟩
  have hmain := existsUnique_nash_and_linear_convergence
    isCompactConvexFeasible_benchmarkX₁ nontrivial_benchmarkX₁ isCompactConvexFeasible_benchmarkX₂
    (isStronglyConvexDiffCostOn_benchmarkCost benchmarkX₂)
    (isCrossGradLipschitzOn_benchmarkCost benchmarkX₂)
    isLipschitzBestResponseMapOn_benchmarkBR₂ (isOwnGradLipschitzOn_benchmarkCost benchmarkX₂)
    benchmark_coupling_dominance hα
  simpa only [← benchmarkIter₁_def] using And.intro hα hmain

/-- Unconditional stagewise error bound over $[-3, 3]$ for the benchmark's first-order Taylor
reaction approximation: $|\widehat{b}(x) - b(x)| \le 1629 / 250$. -/
theorem abs_benchmarkStageTaylor_sub_le {x : ℝ}
    (hx : x ∈ Set.Icc benchmarkUMin benchmarkUMax) :
    |tugOfWarStageTaylor benchmarkVMax benchmarkKappa benchmarkVBar benchmarkCReact x -
        tugOfWarStageBR benchmarkVMax benchmarkKappa benchmarkVBar benchmarkCReact x| ≤
      benchmarkTaylorStageBound := by
  rw [tugOfWarStageTaylor_def, tugOfWarStageBR_def]
  have hx_abs : |x| ≤ 3 := abs_le.mpr ⟨by linarith [hx.1, show benchmarkUMin = -3 from rfl],
    by linarith [hx.2, show benchmarkUMax = 3 from rfl]⟩
  have ht₁ : |Real.tanh (benchmarkKappa * benchmarkVBar)| ≤ 1 := abs_tanh_le_one _
  have ht₂ : |Real.tanh (benchmarkKappa * (benchmarkVBar + benchmarkCReact * x))| ≤ 1 :=
    abs_tanh_le_one _
  have hcosh : 1 ≤ Real.cosh (benchmarkKappa * benchmarkVBar) ^ 2 := by
    nlinarith [Real.one_le_cosh (benchmarkKappa * benchmarkVBar)]
  have hsech : 0 ≤ 1 / Real.cosh (benchmarkKappa * benchmarkVBar) ^ 2 ∧
      1 / Real.cosh (benchmarkKappa * benchmarkVBar) ^ 2 ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ hcosh (by positivity)⟩
  have hvMax : benchmarkVMax = 9 / 5 := rfl
  have hkc : benchmarkVMax * (benchmarkKappa * benchmarkCReact) = 243 / 250 := by
    norm_num [benchmarkVMax, benchmarkKappa, benchmarkCReact]
  have hterm₁ : |benchmarkVMax * Real.tanh (benchmarkKappa * benchmarkVBar)| ≤ 9 / 5 := by
    rw [abs_mul, hvMax, abs_of_pos (by norm_num)]
    nlinarith
  have hterm₂ : |benchmarkVMax * Real.tanh (benchmarkKappa *
      (benchmarkVBar + benchmarkCReact * x))| ≤ 9 / 5 := by
    rw [abs_mul, hvMax, abs_of_pos (by norm_num)]
    nlinarith
  have hterm₃ : |benchmarkVMax * (benchmarkKappa * benchmarkCReact) *
      (1 / Real.cosh (benchmarkKappa * benchmarkVBar) ^ 2) * x| ≤ 729 / 250 := by
    rw [hkc, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hsech.1]
    nlinarith [abs_nonneg x]
  calc |benchmarkVMax * Real.tanh (benchmarkKappa * benchmarkVBar) +
          benchmarkVMax * (benchmarkKappa * benchmarkCReact) *
            (1 / Real.cosh (benchmarkKappa * benchmarkVBar) ^ 2) * x -
          benchmarkVMax * Real.tanh (benchmarkKappa * (benchmarkVBar + benchmarkCReact * x))|
      ≤ |benchmarkVMax * Real.tanh (benchmarkKappa * benchmarkVBar) +
          benchmarkVMax * (benchmarkKappa * benchmarkCReact) *
            (1 / Real.cosh (benchmarkKappa * benchmarkVBar) ^ 2) * x| +
        |benchmarkVMax * Real.tanh (benchmarkKappa * (benchmarkVBar + benchmarkCReact * x))| :=
        abs_sub _ _
    _ ≤ |benchmarkVMax * Real.tanh (benchmarkKappa * benchmarkVBar)| +
        |benchmarkVMax * (benchmarkKappa * benchmarkCReact) *
          (1 / Real.cosh (benchmarkKappa * benchmarkVBar) ^ 2) * x| +
        |benchmarkVMax * Real.tanh (benchmarkKappa * (benchmarkVBar + benchmarkCReact * x))| :=
        add_le_add_left (abs_add_le _ _) _
    _ ≤ 1629 / 250 := by linarith
    _ = benchmarkTaylorStageBound := rfl

/-- Instantiation of inexact best-response robustness (`robust_inexact_univ`) on the concrete
five-step tug-of-war cart game under the first-order Taylor surrogate `benchmarkApproxBR₂` for any
stagewise bound $\varepsilon_{\mathrm{stage}} \ge 0$ on $[-3, 3]$ (in particular
`benchmarkTaylorStageBound` via `abs_benchmarkStageTaylor_sub_le`), with $\ell_2$ radius
$\varepsilon = \sqrt{5}\,\varepsilon_{\mathrm{stage}}$. -/
theorem benchmark_robust_inexact_taylor {εStage α : ℝ} (hε : 0 ≤ εStage)
    (hstage : ∀ x ∈ Set.Icc benchmarkUMin benchmarkUMax,
      |tugOfWarStageTaylor benchmarkVMax benchmarkKappa benchmarkVBar benchmarkCReact x -
        tugOfWarStageBR benchmarkVMax benchmarkKappa benchmarkVBar benchmarkCReact x| ≤ εStage)
    (hα : α ∈ Set.Ioo 0 (maxStepsize benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂))
    {u₀ : EuclideanSpace ℝ (Fin 5)} (hu₀ : u₀ ∈ benchmarkX₁)
    {pStar : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)}
    (hpStar : IsNashEquilibrium benchmarkX₁ benchmarkX₂ benchmarkCost
      (singletonCorrespondence benchmarkBR₂) pStar) :
    let ε := Real.sqrt 5 * εStage
    let uSeq := benchmarkInexactIter₁ benchmarkApproxBR₂ α u₀
    contractionFactor benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α ∈ Set.Ico 0 1 ∧
      (∀ k, ‖uSeq (k + 1) - pStar.1‖ ≤
        contractionFactor benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α *
          ‖uSeq k - pStar.1‖ + α * benchmarkL₁₂ * ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      limsup (fun k ↦ ‖uSeq k - pStar.1‖) atTop ≤
        inexactRadius₁ benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α ε ∧
      (∀ k, ‖pgBrIter₂ benchmarkApproxBR₂ uSeq k - pStar.2‖ ≤
        benchmarkL₂ * ‖uSeq k - pStar.1‖ + ε) ∧
      IsBoundedUnder (· ≤ ·) atTop
        (fun k ↦ ‖pgBrIter₂ benchmarkApproxBR₂ uSeq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun k ↦ ‖pgBrIter₂ benchmarkApproxBR₂ uSeq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop
        (fun k ↦ ‖pgBrIter₂ benchmarkApproxBR₂ uSeq k - pStar.2‖) ∧
      limsup (fun k ↦ ‖pgBrIter₂ benchmarkApproxBR₂ uSeq k - pStar.2‖) atTop ≤
        inexactRadius₂ benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α ε := by
  have herr : ∀ u ∈ benchmarkX₁, ‖benchmarkApproxBR₂ u - benchmarkBR₂ u‖ ≤
      Real.sqrt 5 * εStage := fun u hu ↦ by
    change ‖tugOfWarApproxBR₂ 5 benchmarkVMax benchmarkKappa benchmarkVBar benchmarkCReact u -
        tugOfWarBR₂ 5 benchmarkVMax benchmarkKappa benchmarkVBar benchmarkCReact u‖ ≤
      Real.sqrt 5 * εStage
    simpa only [Nat.cast_ofNat] using
      norm_tugOfWarApproxBR₂_sub_le (N := 5) hε hstage hu
  simpa only [← benchmarkInexactIter₁_def] using
    robust_inexact_univ
      (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).1
      (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).2.2.isComplete
      (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₁).2.1
      nontrivial_benchmarkX₁
      (isCompactConvexFeasible_iff.mp isCompactConvexFeasible_benchmarkX₂).1
      (isStronglyConvexDiffCostOn_benchmarkCost benchmarkX₂)
      (isCrossGradLipschitzOn_benchmarkCost Set.univ)
      isLipschitzBestResponseMapOn_benchmarkBR₂
      (isOwnGradLipschitzOn_benchmarkCost benchmarkX₂)
      benchmark_coupling_dominance hα herr hu₀ hpStar

/-- Instantiation of additive-perturbation $O(\varepsilon)$ scaling (`robust_inexact_add_const`) on
the concrete five-step tug-of-war cart benchmark for $\widehat{\mathrm{BR}}_2(u) = \mathrm{BR}_2(u)
+ d$ with $\|d\|_2 \le \varepsilon$, establishing the theoretical steady-state envelopes
$R_u(\varepsilon) = \text{`inexactRadius₁`}$ and $R_v(\varepsilon) = \text{`inexactRadius₂`}$. -/
theorem benchmark_robust_inexact_add_const {d : EuclideanSpace ℝ (Fin 5)} {ε α : ℝ}
    (hd : ‖d‖ ≤ ε)
    (hα : α ∈ Set.Ioo 0 (maxStepsize benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂))
    {u₀ : EuclideanSpace ℝ (Fin 5)} (hu₀ : u₀ ∈ benchmarkX₁)
    {pStar : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)}
    (hpStar : IsNashEquilibrium benchmarkX₁ benchmarkX₂ benchmarkCost
      (singletonCorrespondence benchmarkBR₂) pStar) :
    let uSeq := benchmarkInexactIter₁ (fun u ↦ benchmarkBR₂ u + d) α u₀
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      limsup (fun k ↦ ‖uSeq k - pStar.1‖) atTop ≤
        inexactRadius₁ benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α ε ∧
      IsBoundedUnder (· ≤ ·) atTop
        (fun k ↦ ‖pgBrIter₂ (fun u ↦ benchmarkBR₂ u + d) uSeq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun k ↦ ‖pgBrIter₂ (fun u ↦ benchmarkBR₂ u + d) uSeq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop
        (fun k ↦ ‖pgBrIter₂ (fun u ↦ benchmarkBR₂ u + d) uSeq k - pStar.2‖) ∧
      limsup (fun k ↦ ‖pgBrIter₂ (fun u ↦ benchmarkBR₂ u + d) uSeq k - pStar.2‖) atTop ≤
        inexactRadius₂ benchmarkMu benchmarkL₁ benchmarkL₁₂ benchmarkL₂ α ε := by
  simpa only [← benchmarkInexactIter₁_def] using
    robust_inexact_add_const
      isCompactConvexFeasible_benchmarkX₁ nontrivial_benchmarkX₁
      isCompactConvexFeasible_benchmarkX₂
      (isStronglyConvexDiffCostOn_benchmarkCost benchmarkX₂)
      (isCrossGradLipschitzOn_benchmarkCost Set.univ)
      isLipschitzBestResponseMapOn_benchmarkBR₂
      (isOwnGradLipschitzOn_benchmarkCost benchmarkX₂)
      benchmark_coupling_dominance hα hd hu₀ hpStar

end ConcreteBenchmark

end Papers.arxiv_2603_17058
