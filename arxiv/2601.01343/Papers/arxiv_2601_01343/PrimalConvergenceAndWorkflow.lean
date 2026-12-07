module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenjie Zhong, Zhipeng Li, Shangzhi Xu,
   Xiaohu Li, Luodan Zhang, Jianjun Yuan, "A Globally Convergent Variational Framework for Mode
   Number Detection via Spectral Cutting Curves", arXiv:2601.01343 (v3),
   https://arxiv.org/abs/2601.01343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01343.DiscreteAndThreshold
public import Papers.arxiv_2601_01343.DualWeightedRepair
public import Papers.arxiv_2601_01343.SmoothExtrapolation
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Primal Convergence (Theorem 3), Workflow Integration, and Non-Constant Witness

Formalizes the primal convergence analysis (`Section 2.3.4`, Theorem 3, `main.tex:548–553`),
end-to-end Algorithm 1+2 workflow (`alg:workflow`, `main.tex:658–675`), and a non-constant
intended-domain witness of `arXiv:2601.01343v3`:

- **Primal sequence and coercivity–duality gap (`primalSeq`, `primal_coercivity_le_dualGap`)**:
  for every nonnegative multiplier `z ∈ nonnegCone a b`, the clamped quadratic minimizer
  `g(z) = dualSubproblemSol z` obeys the unconditional strong coercivity bound
  `α₀ * wirtingerCoercivityConst a b * ‖g(z) - g*‖² ≤ O(g*) - G(z)` via zero-trace
  Wirtinger coercivity and weak saddle bounds—requiring neither `dualOptSet.Nonempty` nor `L²`
  dual optimizers.
- **Theorem 3 (`tendsto_primalSeq`, `tendsto_primalSeq_unequal`)**: unconditional strong `H²(a, b)`
  convergence `g_k → g*`, uniform `C¹([a, b])` convergence (`tendstoUniformly_h2RepL_primalSeq`,
  `tendstoUniformly_h2DerivRepL_primalSeq`), `L²(a, b)` convergence (`tendsto_h2ValL_primalSeq`),
  explicit `O(1 / √k)` rates `primalSeq_sub_norm_le_inv_sqrt`, and vanishing successive increments
  `tendsto_primalSeq_succ_sub_zero`.
- **Stopping criterion (`tendsto_stopping_ratio_zero`, `exists_stopping_ratio_lt`)**: justifies the
  Algorithm 1 / Algorithm 2 relative-change stopping rule `‖g_{k+1} - g_k‖² / ‖g_{k+1}‖² < ε`.
- **Full Algorithm 1+2 workflow (`workflow_global_convergence_and_threshold`)** and **non-constant
  intended-domain witness (`demoSignalBaseline`, `demoSignal_convergence_and_extrapolation`)**:
  verifies all Theorem 3 and smooth-extrapolation hypotheses jointly on non-constant smooth data
  `f(x) = 1 + 16 x² (1 - x)²`, `α(x) = 1 + x`, `β(x) = 1 + 2 x` on `(0, 1)`.

## Main declarations

* `Papers.arxiv_2601_01343.VariationalBaseline.primalSeq`,
  `Papers.arxiv_2601_01343.VariationalBaseline.primal_coercivity_le_dualGap`: primal iterates
  and unconditional coercivity–duality bound.
* `Papers.arxiv_2601_01343.VariationalBaseline.tendsto_primalSeq`,
  `Papers.arxiv_2601_01343.VariationalBaseline.tendsto_primalSeq_unequal`,
  `Papers.arxiv_2601_01343.VariationalBaseline.primalSeq_sub_norm_le_inv_sqrt`: Theorem 3
  convergence and `O(1 / √k)` rates.
* `Papers.arxiv_2601_01343.VariationalBaseline.tendstoUniformly_h2RepL_primalSeq`,
  `Papers.arxiv_2601_01343.VariationalBaseline.tendsto_stopping_ratio_zero`,
  `Papers.arxiv_2601_01343.VariationalBaseline.exists_stopping_ratio_lt`: uniform `C¹([a, b])`
  convergence and stopping criterion.
* `Papers.arxiv_2601_01343.VariationalBaseline.workflow_global_convergence_and_threshold`:
  end-to-end Algorithm 1+2 theorem.
* `Papers.arxiv_2601_01343.demoSignalBaseline`,
  `Papers.arxiv_2601_01343.demoSignal_convergence_and_extrapolation`,
  `Papers.arxiv_2601_01343.demoSignal_workflow`: non-constant smooth
  intended-domain witness and workflow instantiation.

## Source correspondence

* `main.tex` (`arXiv:2601.01343v3`):
  * Theorem 3 (lines 548–553): `primal_coercivity_le_dualGap`, `tendsto_primalSeq`,
    `tendsto_primalSeq_unequal`, `tendstoUniformly_h2RepL_primalSeq`, `tendsto_h2ValL_primalSeq`.
  * Algorithm 1 line 12 (`\label{alg:algorithm}`, line 223) and Algorithm 2 (`\label{alg:workflow}`,
    lines 658–675): `tendsto_stopping_ratio_zero`, `exists_stopping_ratio_lt`,
    `workflow_global_convergence_and_threshold`.

## Formalization Notes

Theorem 3 is proved unconditionally without assuming dual optimizer attainment (`P.dualOptSet = ∅`
can happen cleanly, see `DualNonAttainment`), using only `G(z_k) → O(g*)` and clamped Wirtinger
coercivity.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_01343

namespace VariationalBaseline

section PrimalConvergence

variable {a b : ℝ} (P : VariationalBaseline a b)

/-- Primal iterate sequence `g_k = argmin_{g ∈ clampedSet} L(g, z_k)` generated by Algorithm 1
from initial multiplier pair `z₀`. -/
def primalSeq (θ γ : ℝ) (z₀ : DualSpace a b) (k : ℕ) : H2Interval a b :=
  P.dualSubproblemSol (P.dualAscentSeq θ γ z₀ k)

/-- Defining formula for `primalSeq`. -/
theorem primalSeq_def (θ γ : ℝ) (z₀ : DualSpace a b) (k : ℕ) :
    P.primalSeq θ γ z₀ k = P.dualSubproblemSol (P.dualAscentSeq θ γ z₀ k) :=
  rfl

/-- Every iterate `P.primalSeq θ γ z₀ k` satisfies the clamped boundary conditions `P.bc`. -/
theorem primalSeq_mem_clampedSet (θ γ : ℝ) (z₀ : DualSpace a b) (k : ℕ) :
    P.primalSeq θ γ z₀ k ∈ clampedSet P.hab P.bc :=
  P.clampedQuadraticMin_mem_clampedSet (P.dualTilt (P.dualAscentSeq θ γ z₀ k))

/-- **Coercivity–duality gap inequality**: for every nonnegative multiplier pair
`z ∈ nonnegCone a b`,
`P.α₀ * wirtingerCoercivityConst a b * ‖P.dualSubproblemSol z - P.primalMinimizer‖ ^ 2 ≤
  P.primalObj P.primalMinimizer - P.dualFun z`.
Requires neither `P.dualOptSet.Nonempty` nor dual optimizer attainment. -/
theorem primal_coercivity_le_dualGap {z : DualSpace a b} (hz : z ∈ nonnegCone a b) :
    P.α₀ * wirtingerCoercivityConst a b * ‖P.dualSubproblemSol z - P.primalMinimizer‖ ^ 2 ≤
      P.primalObj P.primalMinimizer - P.dualFun z := by
  set gStar := P.primalMinimizer
  set gz := P.dualSubproblemSol z
  have hgStar := P.primalMinimizer_mem_feasibleSet
  have hgz : h2ClampedTraceL P.hab gz = P.bc :=
    (mem_clampedSet_iff P.hab P.bc).1 (P.clampedQuadraticMin_mem_clampedSet (P.dualTilt z))
  have htrace : h2ClampedTraceL P.hab (gz - gStar) = ((0, 0), (0, 0)) := by
    have hg1 := (mem_clampedSet_iff P.hab P.bc).1 hgStar.1
    rw [map_sub, hgz, hg1, sub_self]
    rfl
  have hwirt := wirtinger_mul_norm_sq_le_h2D2L_sq P.hab htrace
  have hlo := (P.curvatureBilin_bounds (gz - gStar)).1
  have hcoerc : P.α₀ * wirtingerCoercivityConst a b * ‖gz - gStar‖ ^ 2 ≤
      P.curvatureBilin (gz - gStar) (gz - gStar) := by
    have hm := mul_le_mul_of_nonneg_left hwirt P.hα₀.le
    linarith
  have hsym : P.curvatureBilin (gStar - gz) (gStar - gz) =
      P.curvatureBilin (gz - gStar) (gz - gStar) := by
    have hneg : gStar - gz = (-1 : ℝ) • (gz - gStar) := by module
    rw [hneg, P.curvatureBilin_smul_left, P.curvatureBilin_smul_right]
    ring
  have hquad := P.clampedQuadratic_sub_min_eq (P.dualTilt z) hgStar.1
  have hlag_sub : P.lagrangian gStar z - P.dualFun z =
      P.curvatureBilin (gStar - gz) (gStar - gz) := by
    rw [P.lagrangian_eq_clampedQuadratic, P.dualFun_def, P.lagrangian_eq_clampedQuadratic]
    change P.clampedQuadratic (P.dualTilt z) gStar - ⟪(WithLp.ofLp z).1, P.f⟫ -
        (P.clampedQuadratic (P.dualTilt z) gz - ⟪(WithLp.ofLp z).1, P.f⟫) = _
    change P.clampedQuadratic (P.dualTilt z) gStar -
        P.clampedQuadratic (P.dualTilt z) (P.clampedQuadraticMin (P.dualTilt z)) = _ at hquad
    have hgz_eq : gz = P.clampedQuadraticMin (P.dualTilt z) := rfl
    rw [← hgz_eq] at hquad
    linarith
  have hsaddle : P.lagrangian gStar z ≤ P.primalObj gStar :=
    P.lagrangian_le_primalObj_of_feasible hgStar hz
  linarith

/-- Iterate form of `primal_coercivity_le_dualGap` along `P.primalSeq θ γ z₀ k` (`1 ≤ k`). -/
theorem primalSeq_sub_norm_sq_le_dualGap (θ γ : ℝ) (z₀ : DualSpace a b) {k : ℕ} (hk : 1 ≤ k) :
    P.α₀ * wirtingerCoercivityConst a b * ‖P.primalSeq θ γ z₀ k - P.primalMinimizer‖ ^ 2 ≤
      P.primalObj P.primalMinimizer - P.dualFun (P.dualAscentSeq θ γ z₀ k) :=
  P.primal_coercivity_le_dualGap (P.dualAscentSeq_mem_nonnegCone θ γ z₀ hk)

private lemma tendsto_primalSeq_of_tendsto_dualFun {θ γ : ℝ} {z₀ : DualSpace a b}
    (htend_dual : Tendsto (fun k ↦ P.dualFun (P.dualAscentSeq θ γ z₀ k)) atTop
      (𝓝 (P.primalObj P.primalMinimizer))) :
    Tendsto (P.primalSeq θ γ z₀) atTop (𝓝 P.primalMinimizer) := by
  set τ : ℝ := P.α₀ * wirtingerCoercivityConst a b
  have hτ : 0 < τ := mul_pos P.hα₀ (wirtingerCoercivityConst_pos a b)
  have hgap0 : Tendsto (fun k ↦ (P.primalObj P.primalMinimizer -
      P.dualFun (P.dualAscentSeq θ γ z₀ k)) / τ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ P.primalObj P.primalMinimizer -
        P.dualFun (P.dualAscentSeq θ γ z₀ k)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := P.primalObj P.primalMinimizer)).sub htend_dual
    simpa only [zero_div] using hsub.div_const τ
  have hnorm_sq0 :
      Tendsto (fun k ↦ ‖P.primalSeq θ γ z₀ k - P.primalMinimizer‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap0
      (Eventually.of_forall fun k ↦ sq_nonneg _) ?_
    rw [eventually_atTop]
    refine ⟨1, fun k hk ↦ ?_⟩
    rw [le_div_iff₀ hτ]
    have hle := P.primalSeq_sub_norm_sq_le_dualGap θ γ z₀ hk
    linarith
  have hnorm0 : Tendsto (fun k ↦ ‖P.primalSeq θ γ z₀ k - P.primalMinimizer‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq0
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm0

/-- **Theorem 3 (`main.tex:548–553`, equal stepsizes)**: for `0 < η ≤ 1 / L_G` and ANY
initial multiplier pair `z₀ : DualSpace a b`, the primal iterates `P.primalSeq η η z₀ k`
converge strongly in `H²(a, b)` to `P.primalMinimizer` without requiring dual attainment. -/
theorem tendsto_primalSeq {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) :
    Tendsto (P.primalSeq η η z₀) atTop (𝓝 P.primalMinimizer) :=
  P.tendsto_primalSeq_of_tendsto_dualFun (P.tendsto_dualFun_dualAscentSeq hη hηL z₀)

/-- **Theorem 3 (`main.tex:548–553`, unequal stepsizes)**: for arbitrary stepsizes
`0 < θ, γ ≤ 1 / L_G` and ANY `z₀ : DualSpace a b`, `P.primalSeq θ γ z₀ k → P.primalMinimizer`
strongly in `H²(a, b)` unconditionally. -/
theorem tendsto_primalSeq_unequal {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) :
    Tendsto (P.primalSeq θ γ z₀) atTop (𝓝 P.primalMinimizer) :=
  P.tendsto_primalSeq_of_tendsto_dualFun
    (P.tendsto_dualFun_dualAscentSeq_unequal hθ hγ hθL hγL z₀)

/-- Explicit general-`w ∈ nonnegCone` `H²(a, b)` error bound for unequal stepsizes
`0 < θ, γ ≤ 1 / L_G` (valid even when `P.dualOptSet = ∅`). -/
theorem primalSeq_sub_norm_sq_le_of_mem_nonnegCone {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) {w : DualSpace a b} (hw : w ∈ nonnegCone a b) {k : ℕ} (hk : 1 ≤ k) :
    ‖P.primalSeq θ γ z₀ k - P.primalMinimizer‖ ^ 2 ≤
      (P.primalObj P.primalMinimizer - P.dualFun w + weightedNormSq θ γ (z₀ - w) / (2 * k)) /
        (P.α₀ * wirtingerCoercivityConst a b) := by
  have hτ : 0 < P.α₀ * wirtingerCoercivityConst a b :=
    mul_pos P.hα₀ (wirtingerCoercivityConst_pos a b)
  have hcoerc := P.primalSeq_sub_norm_sq_le_dualGap θ γ z₀ hk
  have hrate := (P.weighted_dualFun_sub_dualAscentSeq_le hθ hγ hθL hγL z₀ hw hk).2
  rw [le_div_iff₀ hτ]
  linarith

/-- **Explicit `O(1 / √k)` primal convergence rate**: when a dual optimum `z* ∈ P.dualOptSet`
exists and `0 < θ, γ ≤ 1 / L_G`, for all `1 ≤ k`,
`‖g_k - g*‖ ≤ Real.sqrt (weightedNormSq θ γ (z₀ - z*) / (2 * α₀ * c_W * k))`. -/
theorem primalSeq_sub_norm_le_inv_sqrt {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) {zStar : DualSpace a b} (hz : zStar ∈ P.dualOptSet)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖P.primalSeq θ γ z₀ k - P.primalMinimizer‖ ≤
      Real.sqrt (weightedNormSq θ γ (z₀ - zStar) /
        (2 * P.α₀ * wirtingerCoercivityConst a b * k)) := by
  rw [P.mem_dualOptSet_iff] at hz
  have hsq := P.primalSeq_sub_norm_sq_le_of_mem_nonnegCone hθ hγ hθL hγL z₀ hz.1 hk
  rw [hz.2, sub_self, zero_add] at hsq
  have heq : (weightedNormSq θ γ (z₀ - zStar) / (2 * k)) /
      (P.α₀ * wirtingerCoercivityConst a b) =
      weightedNormSq θ γ (z₀ - zStar) / (2 * P.α₀ * wirtingerCoercivityConst a b * k) := by
    ring
  rw [heq] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- **Theorem 3 uniform value convergence on `[a, b]`**: `h2RepL P.hab (P.primalSeq θ γ z₀ k)`
converges uniformly on `[a, b]` to `h2RepL P.hab P.primalMinimizer`. -/
theorem tendstoUniformly_h2RepL_primalSeq {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) :
    TendstoUniformly (fun k ↦ ⇑(h2RepL P.hab (P.primalSeq θ γ z₀ k)))
      (⇑(h2RepL P.hab P.primalMinimizer)) atTop := by
  have hcont : Tendsto (fun k ↦ h2RepL P.hab (P.primalSeq θ γ z₀ k)) atTop
      (𝓝 (h2RepL P.hab P.primalMinimizer)) :=
    ((h2RepL P.hab).continuous.tendsto _).comp
      (P.tendsto_primalSeq_unequal hθ hγ hθL hγL z₀)
  exact ContinuousMap.tendsto_iff_tendstoUniformly.1 hcont

/-- **Theorem 3 uniform derivative convergence on `[a, b]`**:
`h2DerivRepL P.hab (P.primalSeq θ γ z₀ k)` converges uniformly on `[a, b]` to
`h2DerivRepL P.hab P.primalMinimizer`. -/
theorem tendstoUniformly_h2DerivRepL_primalSeq {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) :
    TendstoUniformly (fun k ↦ ⇑(h2DerivRepL P.hab (P.primalSeq θ γ z₀ k)))
      (⇑(h2DerivRepL P.hab P.primalMinimizer)) atTop := by
  have hcont : Tendsto (fun k ↦ h2DerivRepL P.hab (P.primalSeq θ γ z₀ k)) atTop
      (𝓝 (h2DerivRepL P.hab P.primalMinimizer)) :=
    ((h2DerivRepL P.hab).continuous.tendsto _).comp
      (P.tendsto_primalSeq_unequal hθ hγ hθL hγL z₀)
  exact ContinuousMap.tendsto_iff_tendstoUniformly.1 hcont

/-- **Theorem 3 `L²(a, b)` convergence**: `h2ValL a b (P.primalSeq θ γ z₀ k)` converges strongly
in `L²(a, b)` to `h2ValL a b P.primalMinimizer`. -/
theorem tendsto_h2ValL_primalSeq {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) :
    Tendsto (fun k ↦ h2ValL a b (P.primalSeq θ γ z₀ k)) atTop
      (𝓝 (h2ValL a b P.primalMinimizer)) :=
  ((h2ValL a b).continuous.tendsto _).comp (P.tendsto_primalSeq_unequal hθ hγ hθL hγL z₀)

private lemma norm_dualTilt_sub_le (z₁ z₂ : DualSpace a b) :
    ‖P.dualTilt z₁ - P.dualTilt z₂‖ ≤ Real.sqrt 2 * ‖z₁ - z₂‖ := by
  have hsub : P.dualTilt z₁ - P.dualTilt z₂ =
      ((WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1) - ((WithLp.ofLp z₂).2 - (WithLp.ofLp z₁).2) := by
    rw [P.dualTilt_def, P.dualTilt_def]
    abel
  have htri : ‖P.dualTilt z₁ - P.dualTilt z₂‖ ≤
      ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ + ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ := by
    rw [hsub]
    calc ‖((WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1) -
            ((WithLp.ofLp z₂).2 - (WithLp.ofLp z₁).2)‖
        ≤ ‖(WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1‖ +
            ‖(WithLp.ofLp z₂).2 - (WithLp.ofLp z₁).2‖ := norm_sub_le _ _
      _ = ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ +
            ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ := by
          rw [norm_sub_rev (WithLp.ofLp z₂).1, norm_sub_rev (WithLp.ofLp z₂).2]
  have hprod : ‖z₁ - z₂‖ ^ 2 =
      ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ ^ 2 +
        ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_sq]
  have hsq : ‖P.dualTilt z₁ - P.dualTilt z₂‖ ^ 2 ≤ (Real.sqrt 2 * ‖z₁ - z₂‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith [sq_nonneg (‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ -
      ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] using hsqrt

/-- **Theorem 3 Case II (`max θ γ < 2 / L_G`)**: successive primal increments vanish in `H²(a, b)`:
`‖P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k‖ → 0`. -/
theorem tendsto_primalSeq_succ_sub_zero {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hstep : max θ γ < 2 / P.dualSmoothnessConst) (z₀ : DualSpace a b) :
    Tendsto (fun k ↦ ‖P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k‖) atTop (𝓝 0) := by
  have hwc := wirtingerCoercivityConst_pos a b
  have hα0 := P.hα₀
  set C : ℝ := Real.sqrt (wirtingerCoercivityConst a b)⁻¹ * (2 * P.α₀)⁻¹ *
      ((b - a) / Real.pi) ^ 2 * Real.sqrt 2
  have hC : 0 ≤ C := by positivity
  have hdual0 := (P.dualFun_monotone_and_summable_step_sq hθ hγ hstep z₀).2.2
  have hrhs0 : Tendsto (fun k ↦
      C * ‖P.dualAscentSeq θ γ z₀ (k + 1) - P.dualAscentSeq θ γ z₀ k‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hdual0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
    (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
  have hlip := P.norm_clampedQuadraticMin_sub_le
    (P.dualTilt (P.dualAscentSeq θ γ z₀ (k + 1)))
    (P.dualTilt (P.dualAscentSeq θ γ z₀ k))
  have htilt := P.norm_dualTilt_sub_le (P.dualAscentSeq θ γ z₀ (k + 1))
    (P.dualAscentSeq θ γ z₀ k)
  have hcoef : 0 ≤ Real.sqrt (wirtingerCoercivityConst a b)⁻¹ * (2 * P.α₀)⁻¹ *
      ((b - a) / Real.pi) ^ 2 := by positivity
  calc ‖P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k‖
      ≤ Real.sqrt (wirtingerCoercivityConst a b)⁻¹ * (2 * P.α₀)⁻¹ *
          ((b - a) / Real.pi) ^ 2 *
          ‖P.dualTilt (P.dualAscentSeq θ γ z₀ (k + 1)) -
            P.dualTilt (P.dualAscentSeq θ γ z₀ k)‖ := hlip
    _ ≤ Real.sqrt (wirtingerCoercivityConst a b)⁻¹ * (2 * P.α₀)⁻¹ *
          ((b - a) / Real.pi) ^ 2 *
          (Real.sqrt 2 * ‖P.dualAscentSeq θ γ z₀ (k + 1) - P.dualAscentSeq θ γ z₀ k‖) :=
        mul_le_mul_of_nonneg_left htilt hcoef
    _ = C * ‖P.dualAscentSeq θ γ z₀ (k + 1) - P.dualAscentSeq θ γ z₀ k‖ := by ring

/-- **Stopping criterion (`Alg. 1` line 12, `Alg. 2` line 6)**: for `0 < θ, γ ≤ 1 / L_G`,
the relative successive-iterate ratio vanishes asymptotically in both `H²(a, b)` (when
`P.primalMinimizer ≠ 0`) and `L²(a, b)` (when `h2ValL a b P.primalMinimizer ≠ 0`). -/
theorem tendsto_stopping_ratio_zero {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) :
    (P.primalMinimizer ≠ 0 →
      Tendsto (fun k ↦ ‖P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k‖ ^ 2 /
        ‖P.primalSeq θ γ z₀ (k + 1)‖ ^ 2) atTop (𝓝 0)) ∧
    (h2ValL a b P.primalMinimizer ≠ 0 →
      Tendsto (fun k ↦ ‖h2ValL a b (P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k)‖ ^ 2 /
        ‖h2ValL a b (P.primalSeq θ γ z₀ (k + 1))‖ ^ 2) atTop (𝓝 0)) := by
  have htend := P.tendsto_primalSeq_unequal hθ hγ hθL hγL z₀
  have htend_succ : Tendsto (fun k ↦ P.primalSeq θ γ z₀ (k + 1)) atTop (𝓝 P.primalMinimizer) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hdiff0 : Tendsto (fun k ↦ P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k)
      atTop (𝓝 0) := by
    simpa only [sub_self] using htend_succ.sub htend
  refine ⟨fun hne ↦ ?_, fun hneL2 ↦ ?_⟩
  · have hnum :
        Tendsto (fun k ↦ ‖P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hdiff0.norm.pow 2)
    have hden : Tendsto (fun k ↦ ‖P.primalSeq θ γ z₀ (k + 1)‖ ^ 2) atTop
        (𝓝 (‖P.primalMinimizer‖ ^ 2)) :=
      htend_succ.norm.pow 2
    have hden_ne : ‖P.primalMinimizer‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
    have hdiv : Tendsto (fun k ↦ ‖P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k‖ ^ 2 /
        ‖P.primalSeq θ γ z₀ (k + 1)‖ ^ 2) atTop (𝓝 (0 / ‖P.primalMinimizer‖ ^ 2)) :=
      hnum.div hden hden_ne
    rwa [zero_div] at hdiv
  · have hval_diff0 :
        Tendsto (fun k ↦ h2ValL a b (P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k))
          atTop (𝓝 0) := by
      have hc := ((h2ValL a b).continuous.tendsto (0 : H2Interval a b)).comp hdiff0
      simpa only [Function.comp_def, map_zero] using hc
    have hnum :
        Tendsto (fun k ↦ ‖h2ValL a b (P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k)‖ ^ 2)
          atTop (𝓝 0) := by
      simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hval_diff0.norm.pow 2)
    have hval_succ : Tendsto (fun k ↦ h2ValL a b (P.primalSeq θ γ z₀ (k + 1))) atTop
        (𝓝 (h2ValL a b P.primalMinimizer)) :=
      ((h2ValL a b).continuous.tendsto P.primalMinimizer).comp htend_succ
    have hden : Tendsto (fun k ↦ ‖h2ValL a b (P.primalSeq θ γ z₀ (k + 1))‖ ^ 2) atTop
        (𝓝 (‖h2ValL a b P.primalMinimizer‖ ^ 2)) :=
      hval_succ.norm.pow 2
    have hden_ne : ‖h2ValL a b P.primalMinimizer‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.2 hneL2)
    have hdiv : Tendsto
        (fun k ↦ ‖h2ValL a b (P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k)‖ ^ 2 /
          ‖h2ValL a b (P.primalSeq θ γ z₀ (k + 1))‖ ^ 2)
        atTop (𝓝 (0 / ‖h2ValL a b P.primalMinimizer‖ ^ 2)) :=
      hnum.div hden hden_ne
    rwa [zero_div] at hdiv

/-- Finite-iteration stopping guarantee for Algorithm 1 (`Alg. 1` line 12, `Alg. 2` line 6):
for any tolerance `ε > 0`, the relative stopping criterion drops below `ε` for all sufficiently
large `k` (hence for some finite `k`). -/
theorem exists_stopping_ratio_lt {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / P.dualSmoothnessConst) (hγL : γ ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) {ε : ℝ} (hε : 0 < ε) :
    (P.primalMinimizer ≠ 0 →
      ∃ k : ℕ, ‖P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k‖ ^ 2 /
        ‖P.primalSeq θ γ z₀ (k + 1)‖ ^ 2 < ε) ∧
    (h2ValL a b P.primalMinimizer ≠ 0 →
      ∃ k : ℕ, ‖h2ValL a b (P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k)‖ ^ 2 /
        ‖h2ValL a b (P.primalSeq θ γ z₀ (k + 1))‖ ^ 2 < ε) := by
  obtain ⟨hH2, hL2⟩ := P.tendsto_stopping_ratio_zero hθ hγ hθL hγL z₀
  refine ⟨fun hne ↦ ?_, fun hneL2 ↦ ?_⟩
  · obtain ⟨k, hk⟩ := eventually_atTop.1 ((hH2 hne).eventually (Iio_mem_nhds hε))
    exact ⟨k, hk k le_rfl⟩
  · obtain ⟨k, hk⟩ := eventually_atTop.1 ((hL2 hneL2).eventually (Iio_mem_nhds hε))
    exact ⟨k, hk k le_rfl⟩

end PrimalConvergence

section WorkflowTheorem

private lemma h2RepL_nonneg_of_h2ValL_nonneg {a b : ℝ} (hab : a < b) {u : H2Interval a b}
    (hu : 0 ≤ h2ValL a b u) (x : Icc a b) : 0 ≤ h2RepL hab u x := by
  by_contra hlt
  have hlt' : h2RepL hab u x < 0 := lt_of_not_ge hlt
  let φ : ℝ → ℝ := fun t ↦ h2RepL hab u (projIcc a b hab.le t)
  have hcont : Continuous φ := (h2RepL hab u).continuous.comp continuous_projIcc
  have hopen : IsOpen (Ioo a b ∩ {t | φ t < 0}) :=
    isOpen_Ioo.inter (isOpen_lt hcont continuous_const)
  have hne : (Ioo a b ∩ {t | φ t < 0}).Nonempty := by
    have hφx : φ x.1 < 0 := by simpa only [φ, projIcc_of_mem hab.le x.2] using hlt'
    have hnhds : {t | φ t < 0} ∈ 𝓝 x.1 := (isOpen_lt hcont continuous_const).mem_nhds hφx
    have hx_clo : x.1 ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact x.2
    obtain ⟨t, ht1, ht2⟩ := mem_closure_iff_nhds.1 hx_clo _ hnhds
    exact ⟨t, ht2, ht1⟩
  have hpos : 0 < volume (Ioo a b ∩ {t | φ t < 0}) := hopen.measure_pos volume hne
  have hae : φ =ᵐ[volume.restrict (Ioo a b)] (h2ValL a b u : ℝ → ℝ) :=
    (h2ValL_ae_eq_h2RepL hab u).symm
  have hnn_ae : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ φ t := by
    filter_upwards [hae, (Lp.coeFn_le _ _).2 hu,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with t ht1 ht2 hzt
    rw [ht1]
    exact hzt.symm.trans_le ht2
  have hzero : volume (Ioo a b ∩ {t | φ t < 0}) = 0 := by
    have hvol : ∀ᵐ t ∂volume.restrict (Ioo a b), ¬ (φ t < 0) := by
      filter_upwards [hnn_ae] with t ht
      exact not_lt.2 ht
    have hmeas : (volume.restrict (Ioo a b)) {t | φ t < 0} = 0 := by
      simpa only [not_not] using ae_iff.1 hvol
    rwa [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at hmeas
  exact hpos.ne' hzero

/-- **End-to-end Algorithm 1+2 Theorem (`alg:workflow`, `main.tex:658–675`)**: combines smooth
cubic-Hermite boundary extrapolation on `(a - δ, b + δ)`, nonsingularity of the symmetric
divergence-form spatial matrix (`divFormMatrix`) evaluated at interior grid samples of `P_ext.α`,
unconditional strong duality and primal convergence (`Theorem 3`), finite-step relative stopping
(`Alg. 1` L12 / `Alg. 2` L6), and Gaussian KDE threshold maximization on the sampled residual
`f_ext - g*` with mode isolation on the extended continuous representatives (`Section 3.3`). -/
theorem workflow_global_convergence_and_threshold {a b : ℝ} (P : VariationalBaseline a b)
    (f : H2Interval a b) (hf : h2ValL a b f = P.f) {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : 0 ≤ c)
    (hf_ge : ∀ x : Icc a b, c ≤ h2RepL P.hab f x)
    (hslopeL : δ * h2DerivRepL P.hab f ⟨a, left_mem_Icc.2 P.hab.le⟩ ≤
      3 * (h2RepL P.hab f ⟨a, left_mem_Icc.2 P.hab.le⟩ - c))
    (hslopeR : -δ * h2DerivRepL P.hab f ⟨b, right_mem_Icc.2 P.hab.le⟩ ≤
      3 * (h2RepL P.hab f ⟨b, right_mem_Icc.2 P.hab.le⟩ - c))
    (hα_pos : ∀ x ∈ Ioo a b, 0 < P.α x)
    {N m : ℕ} (hN : 2 ≤ N) (hm : 0 < m) {h : ℝ} (hh : 0 < h)
    {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hθL : θ ≤ 1 / (P.smoothExtendBaseline f hδ hc hf_ge hslopeL hslopeR).dualSmoothnessConst)
    (hγL : γ ≤ 1 / (P.smoothExtendBaseline f hδ hc hf_ge hslopeL hslopeR).dualSmoothnessConst)
    (z₀ : DualSpace (a - δ) (b + δ)) {ε : ℝ} (hε : 0 < ε) :
    let P_ext := P.smoothExtendBaseline f hδ hc hf_ge hslopeL hslopeR
    let f_ext := smoothExtendH2 P.hab f hδ c
    let xGrid : Fin (N - 1) → ℝ :=
      fun j ↦ (a - δ) + ((j.val + 1 : ℝ) / N) * ((b + δ) - (a - δ))
    let α_vec : Fin (N - 1) → ℝ := fun j ↦ P_ext.α (xGrid j)
    let f_raw : ℝ → ℝ :=
      fun x ↦ h2RepL P_ext.hab f_ext (projIcc (a - δ) (b + δ) P_ext.hab.le x)
    let g_star : ℝ → ℝ :=
      fun x ↦ h2RepL P_ext.hab P_ext.primalMinimizer (projIcc (a - δ) (b + δ) P_ext.hab.le x)
    let sGrid : Fin m → ℝ :=
      fun j ↦ (a - δ) + ((j.val : ℝ) / m) * ((b + δ) - (a - δ))
    let r : Fin m → ℝ := fun j ↦ f_raw (sGrid j) - g_star (sGrid j)
    (P_ext.bc = ((c, c), (0, 0)) ∧
      (∀ x ∈ Ioo a b, P_ext.α x = P.α x) ∧
      ((P_ext.f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (P.f : ℝ → ℝ))) ∧
    (IsUnit (divFormMatrix N α_vec) ∧ 0 < (divFormMatrix N α_vec).det) ∧
    (sSup (P_ext.dualFun '' nonnegCone (a - δ) (b + δ)) =
      P_ext.primalObj P_ext.primalMinimizer) ∧
    (Tendsto (P_ext.primalSeq θ γ z₀) atTop (𝓝 P_ext.primalMinimizer) ∧
      TendstoUniformly (fun k ↦ ⇑(h2RepL P_ext.hab (P_ext.primalSeq θ γ z₀ k)))
        (⇑(h2RepL P_ext.hab P_ext.primalMinimizer)) atTop) ∧
    (P_ext.primalMinimizer ≠ 0 →
      ∃ k : ℕ, ‖P_ext.primalSeq θ γ z₀ (k + 1) - P_ext.primalSeq θ γ z₀ k‖ ^ 2 /
        ‖P_ext.primalSeq θ γ z₀ (k + 1)‖ ^ 2 < ε) ∧
    (∃ tStar : ℝ, IsMaxOn (kdeDensity h r) univ tStar ∧
      (∀ x ∈ Icc (a - δ) (b + δ), 0 ≤ f_raw x - g_star x) ∧
      (∀ x : ℝ, 0 < modeProtrusion f_raw g_star tStar x ↔
        x ∈ modeSupport f_raw g_star tStar)) := by
  intro P_ext f_ext xGrid α_vec f_raw g_star sGrid r
  have hbc := P.smoothExtendBaseline_bc_and_eqOn f hf hδ hc hf_ge hslopeL hslopeR
  dsimp only at hbc
  have hα_vec : ∀ j : Fin (N - 1), 0 < α_vec j := by
    intro j
    dsimp only [α_vec]
    change 0 < (if xGrid j ∈ Ioo a b then P.α (xGrid j) else P.α₀)
    by_cases hx : xGrid j ∈ Ioo a b
    · simp only [hx, ↓reduceIte]; exact hα_pos _ hx
    · simp only [hx, ↓reduceIte]; exact P.hα₀
  have hmat := isUnit_divFormMatrix hN hα_vec
  have hdual := P_ext.strongDuality_dualFun.2
  have hprimal := P_ext.tendsto_primalSeq_unequal hθ hγ hθL hγL z₀
  have hunif := P_ext.tendstoUniformly_h2RepL_primalSeq hθ hγ hθL hγL z₀
  have hstop := (P_ext.exists_stopping_ratio_lt hθ hγ hθL hγL z₀ hε).1
  obtain ⟨tStar, htStar⟩ := exists_isMaxOn_kdeDensity hm hh r
  have hdiff_nn : 0 ≤ h2ValL (a - δ) (b + δ) (f_ext - P_ext.primalMinimizer) := by
    rw [map_sub, sub_nonneg]
    exact P_ext.primalMinimizer_mem_feasibleSet.2.2
  have hres_nn : ∀ x ∈ Icc (a - δ) (b + δ), 0 ≤ f_raw x - g_star x := by
    intro x hx
    dsimp only [f_raw, g_star]
    rw [projIcc_of_mem P_ext.hab.le hx]
    have hsub : h2RepL P_ext.hab f_ext ⟨x, hx⟩ -
        h2RepL P_ext.hab P_ext.primalMinimizer ⟨x, hx⟩ =
        h2RepL P_ext.hab (f_ext - P_ext.primalMinimizer) ⟨x, hx⟩ := by
      rw [map_sub]
      rfl
    rw [hsub]
    exact h2RepL_nonneg_of_h2ValL_nonneg P_ext.hab hdiff_nn ⟨x, hx⟩
  exact ⟨hbc, hmat, hdual, ⟨hprimal, hunif⟩, hstop,
    ⟨tStar, htStar, hres_nn, fun x ↦ modeProtrusion_pos_iff f_raw g_star tStar x⟩⟩

end WorkflowTheorem

end VariationalBaseline

/-! ### Non-constant smooth intended-domain witness on `(0, 1)` -/

section NonConstantWitness

private def demoF (x : ℝ) : ℝ := 1 + 16 * x ^ 2 * (1 - x) ^ 2
private def demoF1 (x : ℝ) : ℝ := 16 * (4 * x ^ 3 - 6 * x ^ 2 + 2 * x)
private def demoF2 (x : ℝ) : ℝ := 16 * (12 * x ^ 2 - 12 * x + 2)

private lemma demoF_deriv (x : ℝ) :
    HasDerivAt demoF (demoF1 x) x ∧ HasDerivAt demoF1 (demoF2 x) x := by
  have hpow : demoF = fun t : ℝ ↦ 1 + 16 * (t ^ 4 - 2 * t ^ 3 + t ^ 2) := by
    ext t; dsimp only [demoF]; ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + 16 * (t ^ 4 - 2 * t ^ 3 + t ^ 2)) (demoF1 x) x := by
    have h0 := (hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 2) |>.add
      (hasDerivAt_pow 2 x)
    exact ((hasDerivAt_const x (1 : ℝ)).add (h0.const_mul 16)).congr_deriv
      (by dsimp only [demoF1]; ring)
  have hd2 : HasDerivAt demoF1 (demoF2 x) x := by
    have h0 := ((hasDerivAt_pow 3 x).const_mul 4).sub ((hasDerivAt_pow 2 x).const_mul 6) |>.add
      ((hasDerivAt_id x).const_mul 2)
    exact (h0.const_mul 16).congr_deriv (by dsimp only [demoF2]; ring)
  exact ⟨hd1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ congrFun hpow t), hd2⟩

/-- Existence of the `H²(0, 1)` lift of the smooth non-constant spectrum
`f(x) = 1 + 16 x² (1 - x)²` with exact value and derivative representatives on `[0, 1]`. -/
theorem exists_demoF_h2 :
    ∃ f_sob : H2Interval 0 1,
      (h2ValL 0 1 f_sob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun x ↦ 1 + 16 * x ^ 2 * (1 - x) ^ 2) ∧
      (∀ x : Icc (0 : ℝ) 1, h2RepL zero_lt_one f_sob x = 1 + 16 * x.1 ^ 2 * (1 - x.1) ^ 2) ∧
      (∀ x : Icc (0 : ℝ) 1,
        h2DerivRepL zero_lt_one f_sob x = 16 * (4 * x.1 ^ 3 - 6 * x.1 ^ 2 + 2 * x.1)) := by
  have hc0 : Continuous demoF := by unfold demoF; fun_prop
  have hc1 : Continuous demoF1 := by unfold demoF1; fun_prop
  have hc2 : Continuous demoF2 := by unfold demoF2; fun_prop
  have hw0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ demoF demoF1 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hc0.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (hc1.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (demoF_deriv x).1.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hw1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ demoF1 demoF2 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hc1.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (hc2.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (demoF_deriv x).2.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hm0 : MemLp demoF 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hc0.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hm1 : MemLp demoF1 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hc1.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hm2 : MemLp demoF2 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hc2.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨f_sob, hv0, hv1, -⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hm0 hm1 hm2 hw0 hw1
  have hv0' : (h2ValL 0 1 f_sob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] demoF := by
    rw [h2ValL_apply]; exact hv0
  let c0 : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Icc (0 : ℝ) 1 ↦ demoF x.1, hc0.comp continuous_subtype_val⟩
  let c1 : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Icc (0 : ℝ) 1 ↦ demoF1 x.1, hc1.comp continuous_subtype_val⟩
  have hrep0 : ∀ x : Icc (0 : ℝ) 1, h2RepL zero_lt_one f_sob x = demoF x := by
    let f1_w1 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
      TauCeti.Wkp.lowerOrderL 1 f_sob
    have heq : TauCeti.W1p.intervalRepresentativeL zero_lt_one f1_w1 = c0 := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
      have hval1 : TauCeti.W1p.value f1_w1 = TauCeti.Wkp.value 2 f_sob := by
        dsimp only [f1_w1]
        rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.value_lowerOrder_one]
      rw [hval1]
      refine hv0.trans ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]
      rfl
    intro x
    have hrep0' : h2RepL zero_lt_one f_sob =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one f1_w1 := rfl
    rw [hrep0', heq]
    rfl
  have hrep1 : ∀ x : Icc (0 : ℝ) 1, h2DerivRepL zero_lt_one f_sob x = demoF1 x := by
    have heq : TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.derivW1pL 0 1 2 f_sob) = c1 := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.Wkp.value_derivW1pL]
      refine hv1.trans ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]
      rfl
    intro x
    have hdef : h2DerivRepL zero_lt_one f_sob =
        TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.derivW1pL 0 1 2 f_sob) :=
      TauCeti.Wkp.derivIntervalRepresentativeL_def zero_lt_one f_sob
    rw [hdef, heq]
    rfl
  exact ⟨f_sob, hv0', hrep0, hrep1⟩

/-- Canonical `H²(0, 1)` lift of the non-constant smooth spectrum `f(x) = 1 + 16 x² (1 - x)²`. -/
def demoSignalH2 : H2Interval 0 1 :=
  exists_demoF_h2.choose

/-- Non-constant smooth intended-domain `VariationalBaseline 0 1` instance with:
- `f(x) = 1 + 16 x² (1 - x)²` (`f(0) = f(1) = 1`, `f(1 / 2) = 2`, `bc = ((1, 1), (0, 0))`);
- spatially varying curvature weight `α(x) = 1 + x ∈ [1, 2]`;
- spatially varying area weight `β(x) = 1 + 2 x ∈ (1, 3)`. -/
def demoSignalBaseline : VariationalBaseline 0 1 :=
  let hβ_mem : MemLp (fun x : ℝ ↦ 1 + 2 * x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (Continuous.continuousOn (s := Icc (0 : ℝ) 1) (by fun_prop))
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  VariationalBaseline.ofH2Spectrum zero_lt_one demoSignalH2
    (by
      have hs := exists_demoF_h2.choose_spec
      rw [← Lp.coeFn_nonneg]
      filter_upwards [hs.1] with x hx
      have hx' : h2ValL 0 1 demoSignalH2 x = 1 + 16 * x ^ 2 * (1 - x) ^ 2 := hx
      rw [hx', Pi.zero_apply]
      positivity)
    (fun x ↦ 1 + x) 1 2 zero_lt_one
    (by fun_prop : Continuous (fun x : ℝ ↦ 1 + x)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (hβ_mem.toLp (fun x : ℝ ↦ 1 + 2 * x))
    (by
      filter_upwards [hβ_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx]
      linarith [hxI.1])

/-- **Intended-domain witness verification**: `demoSignalBaseline` is genuinely non-constant with
nonzero `L²`/`H²` primal minimizer, satisfies unconditional Theorem 3 convergence and finite-step
stopping criterion for every admissible `(θ, γ)` and `ε > 0`, and lifts via smooth cubic-Hermite
extrapolation (`δ = 1, c = 0`) to a homogeneous clamped problem `bc = ((0, 0), (0, 0))` that also
converges globally. -/
theorem demoSignal_convergence_and_extrapolation :
    let P := demoSignalBaseline
    let hs := exists_demoF_h2.choose_spec
    let hf_ge : ∀ x : Icc (0 : ℝ) 1, 0 ≤ h2RepL P.hab demoSignalH2 x := fun x ↦ by
      have hrep0 : ∀ y : Icc (0 : ℝ) 1,
          h2RepL zero_lt_one demoSignalH2 y = 1 + 16 * y.1 ^ 2 * (1 - y.1) ^ 2 := hs.2.1
      change 0 ≤ h2RepL zero_lt_one demoSignalH2 x
      rw [hrep0 x]
      positivity
    let hslopeL :
        (1 : ℝ) * h2DerivRepL P.hab demoSignalH2 ⟨0, left_mem_Icc.2 P.hab.le⟩ ≤
          3 * (h2RepL P.hab demoSignalH2 ⟨0, left_mem_Icc.2 P.hab.le⟩ - 0) := by
      have hrep0 : ∀ y : Icc (0 : ℝ) 1,
          h2RepL zero_lt_one demoSignalH2 y = 1 + 16 * y.1 ^ 2 * (1 - y.1) ^ 2 := hs.2.1
      have hrep1 : ∀ y : Icc (0 : ℝ) 1,
          h2DerivRepL zero_lt_one demoSignalH2 y =
            16 * (4 * y.1 ^ 3 - 6 * y.1 ^ 2 + 2 * y.1) := hs.2.2
      change (1 : ℝ) * h2DerivRepL zero_lt_one demoSignalH2 ⟨0, by norm_num⟩ ≤
        3 * (h2RepL zero_lt_one demoSignalH2 ⟨0, by norm_num⟩ - 0)
      rw [hrep0, hrep1]
      norm_num
    let hslopeR :
        -(1 : ℝ) * h2DerivRepL P.hab demoSignalH2 ⟨1, right_mem_Icc.2 P.hab.le⟩ ≤
          3 * (h2RepL P.hab demoSignalH2 ⟨1, right_mem_Icc.2 P.hab.le⟩ - 0) := by
      have hrep0 : ∀ y : Icc (0 : ℝ) 1,
          h2RepL zero_lt_one demoSignalH2 y = 1 + 16 * y.1 ^ 2 * (1 - y.1) ^ 2 := hs.2.1
      have hrep1 : ∀ y : Icc (0 : ℝ) 1,
          h2DerivRepL zero_lt_one demoSignalH2 y =
            16 * (4 * y.1 ^ 3 - 6 * y.1 ^ 2 + 2 * y.1) := hs.2.2
      change -(1 : ℝ) * h2DerivRepL zero_lt_one demoSignalH2 ⟨1, by norm_num⟩ ≤
        3 * (h2RepL zero_lt_one demoSignalH2 ⟨1, by norm_num⟩ - 0)
      rw [hrep0, hrep1]
      norm_num
    let P_ext := P.smoothExtendBaseline demoSignalH2 (by norm_num) le_rfl hf_ge hslopeL hslopeR
    (P.α 0 ≠ P.α (1 / 2) ∧ P.bc = ((1, 1), (0, 0))) ∧
      (h2ValL 0 1 P.primalMinimizer ≠ 0 ∧ P.primalMinimizer ≠ 0) ∧
      (∀ {θ γ : ℝ}, 0 < θ → 0 < γ →
        θ ≤ 1 / P.dualSmoothnessConst → γ ≤ 1 / P.dualSmoothnessConst →
        ∀ z₀ : DualSpace 0 1, ∀ {ε : ℝ}, 0 < ε →
          Tendsto (P.primalSeq θ γ z₀) atTop (𝓝 P.primalMinimizer) ∧
          ∃ k : ℕ, ‖P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k‖ ^ 2 /
            ‖P.primalSeq θ γ z₀ (k + 1)‖ ^ 2 < ε) ∧
      (P_ext.bc = ((0, 0), (0, 0)) ∧
        ((P_ext.f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (P.f : ℝ → ℝ)) ∧
        Tendsto (P_ext.primalSeq (1 / P_ext.dualSmoothnessConst) (1 / P_ext.dualSmoothnessConst) 0)
          atTop (𝓝 P_ext.primalMinimizer)) := by
  intro P hs hf_ge hslopeL hslopeR P_ext
  have hrep0 : ∀ y : Icc (0 : ℝ) 1,
      h2RepL zero_lt_one demoSignalH2 y = 1 + 16 * y.1 ^ 2 * (1 - y.1) ^ 2 := hs.2.1
  have hrep1 : ∀ y : Icc (0 : ℝ) 1,
      h2DerivRepL zero_lt_one demoSignalH2 y =
        16 * (4 * y.1 ^ 3 - 6 * y.1 ^ 2 + 2 * y.1) := hs.2.2
  have hα_ne : P.α 0 ≠ P.α (1 / 2) := by
    change (1 : ℝ) + 0 ≠ 1 + 1 / 2
    norm_num
  have hbc1 : P.bc = ((1, 1), (0, 0)) := by
    change h2ClampedTraceL zero_lt_one demoSignalH2 = ((1, 1), (0, 0))
    rw [h2ClampedTraceL_apply, h2TraceValL_eq_pair, h2TraceDerivL_eq_pair,
      hrep0, hrep0, hrep1, hrep1]
    norm_num
  have hval_ne : h2ValL 0 1 P.primalMinimizer ≠ 0 := by
    intro h0
    have htr : h2ClampedTraceL zero_lt_one P.primalMinimizer = ((1, 1), (0, 0)) := by
      have hcl := (mem_clampedSet_iff P.hab P.bc).1 P.primalMinimizer_mem_feasibleSet.1
      simpa only [hbc1] using hcl
    have hga : h2RepL zero_lt_one P.primalMinimizer ⟨0, by norm_num⟩ = 1 := by
      have hval := congrArg (fun p ↦ p.1.1) htr
      rw [h2ClampedTraceL_apply, h2TraceValL_eq_pair] at hval
      exact hval
    have hae :
        (fun t ↦ h2RepL zero_lt_one P.primalMinimizer (projIcc 0 1 zero_le_one t)) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ (0 : C(Icc (0 : ℝ) 1, ℝ)) (projIcc 0 1 zero_le_one t) := by
      filter_upwards [(h2ValL_ae_eq_h2RepL zero_lt_one P.primalMinimizer).symm,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with t ht1 ht2
      have h0t : (h2ValL 0 1 P.primalMinimizer : ℝ → ℝ) t = (0 : L2Interval 0 1) t := by rw [h0]
      rw [ht1, h0t, ht2]
      rfl
    have hzero := VariationalBaseline.continuousMap_eq_of_ae_eq_Ioo zero_lt_one hae
    have hbad : h2RepL zero_lt_one P.primalMinimizer ⟨0, by norm_num⟩ = 0 := by
      rw [hzero]
      rfl
    linarith
  have hne : P.primalMinimizer ≠ 0 := fun h0 ↦ hval_ne (by rw [h0, map_zero])
  have hconv : ∀ {θ γ : ℝ}, 0 < θ → 0 < γ →
      θ ≤ 1 / P.dualSmoothnessConst → γ ≤ 1 / P.dualSmoothnessConst →
      ∀ z₀ : DualSpace 0 1, ∀ {ε : ℝ}, 0 < ε →
        Tendsto (P.primalSeq θ γ z₀) atTop (𝓝 P.primalMinimizer) ∧
        ∃ k : ℕ, ‖P.primalSeq θ γ z₀ (k + 1) - P.primalSeq θ γ z₀ k‖ ^ 2 /
          ‖P.primalSeq θ γ z₀ (k + 1)‖ ^ 2 < ε := by
    intro θ γ hθ hγ hθL hγL z₀ ε hε
    exact ⟨P.tendsto_primalSeq_unequal hθ hγ hθL hγL z₀,
      (P.exists_stopping_ratio_lt hθ hγ hθL hγL z₀ hε).1 hne⟩
  have hext := P.smoothExtendBaseline_bc_and_eqOn demoSignalH2 rfl (by norm_num) le_rfl
    hf_ge hslopeL hslopeR
  dsimp only at hext
  have hη_pos : 0 < 1 / P_ext.dualSmoothnessConst :=
    one_div_pos.2 P_ext.dualSmoothnessConst_pos
  exact ⟨⟨hα_ne, hbc1⟩, ⟨hval_ne, hne⟩, hconv,
    ⟨hext.1, hext.2.2, P_ext.tendsto_primalSeq hη_pos le_rfl 0⟩⟩

/-- Concrete joint instantiation of `workflow_global_convergence_and_threshold` on
`demoSignalBaseline` (`δ = 1`, `c = 0`, `N = 4`, `m = 8`, `h = 1`, `ε = 1 / 100`). -/
theorem demoSignal_workflow :
    let P := demoSignalBaseline
    let hs := exists_demoF_h2.choose_spec
    let hf_ge : ∀ x : Icc (0 : ℝ) 1, 0 ≤ h2RepL P.hab demoSignalH2 x := fun x ↦ by
      have hrep0 : ∀ y : Icc (0 : ℝ) 1,
          h2RepL zero_lt_one demoSignalH2 y = 1 + 16 * y.1 ^ 2 * (1 - y.1) ^ 2 := hs.2.1
      change 0 ≤ h2RepL zero_lt_one demoSignalH2 x
      rw [hrep0 x]
      positivity
    let hslopeL :
        (1 : ℝ) * h2DerivRepL P.hab demoSignalH2 ⟨0, left_mem_Icc.2 P.hab.le⟩ ≤
          3 * (h2RepL P.hab demoSignalH2 ⟨0, left_mem_Icc.2 P.hab.le⟩ - 0) := by
      have hrep0 : ∀ y : Icc (0 : ℝ) 1,
          h2RepL zero_lt_one demoSignalH2 y = 1 + 16 * y.1 ^ 2 * (1 - y.1) ^ 2 := hs.2.1
      have hrep1 : ∀ y : Icc (0 : ℝ) 1,
          h2DerivRepL zero_lt_one demoSignalH2 y =
            16 * (4 * y.1 ^ 3 - 6 * y.1 ^ 2 + 2 * y.1) := hs.2.2
      change (1 : ℝ) * h2DerivRepL zero_lt_one demoSignalH2 ⟨0, by norm_num⟩ ≤
        3 * (h2RepL zero_lt_one demoSignalH2 ⟨0, by norm_num⟩ - 0)
      rw [hrep0, hrep1]
      norm_num
    let hslopeR :
        -(1 : ℝ) * h2DerivRepL P.hab demoSignalH2 ⟨1, right_mem_Icc.2 P.hab.le⟩ ≤
          3 * (h2RepL P.hab demoSignalH2 ⟨1, right_mem_Icc.2 P.hab.le⟩ - 0) := by
      have hrep0 : ∀ y : Icc (0 : ℝ) 1,
          h2RepL zero_lt_one demoSignalH2 y = 1 + 16 * y.1 ^ 2 * (1 - y.1) ^ 2 := hs.2.1
      have hrep1 : ∀ y : Icc (0 : ℝ) 1,
          h2DerivRepL zero_lt_one demoSignalH2 y =
            16 * (4 * y.1 ^ 3 - 6 * y.1 ^ 2 + 2 * y.1) := hs.2.2
      change -(1 : ℝ) * h2DerivRepL zero_lt_one demoSignalH2 ⟨1, by norm_num⟩ ≤
        3 * (h2RepL zero_lt_one demoSignalH2 ⟨1, by norm_num⟩ - 0)
      rw [hrep0, hrep1]
      norm_num
    let P_ext := P.smoothExtendBaseline demoSignalH2 (by norm_num) le_rfl hf_ge hslopeL hslopeR
    let f_ext := smoothExtendH2 P.hab demoSignalH2 (by norm_num) 0
    let xGrid : Fin (4 - 1) → ℝ :=
      fun j ↦ ((0 : ℝ) - 1) + ((j.val + 1 : ℝ) / (4 : ℕ)) * (((1 : ℝ) + 1) - (0 - 1))
    let α_vec : Fin (4 - 1) → ℝ := fun j ↦ P_ext.α (xGrid j)
    let f_raw : ℝ → ℝ :=
      fun x ↦ h2RepL P_ext.hab f_ext (projIcc ((0 : ℝ) - 1) ((1 : ℝ) + 1) P_ext.hab.le x)
    let g_star : ℝ → ℝ :=
      fun x ↦ h2RepL P_ext.hab P_ext.primalMinimizer
        (projIcc ((0 : ℝ) - 1) ((1 : ℝ) + 1) P_ext.hab.le x)
    let sGrid : Fin 8 → ℝ :=
      fun j ↦ ((0 : ℝ) - 1) + ((j.val : ℝ) / (8 : ℕ)) * (((1 : ℝ) + 1) - (0 - 1))
    let r : Fin 8 → ℝ := fun j ↦ f_raw (sGrid j) - g_star (sGrid j)
    let η := 1 / P_ext.dualSmoothnessConst
    (P_ext.bc = ((0, 0), (0, 0)) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, P_ext.α x = P.α x) ∧
      ((P_ext.f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (P.f : ℝ → ℝ))) ∧
    (IsUnit (divFormMatrix 4 α_vec) ∧ 0 < (divFormMatrix 4 α_vec).det) ∧
    (sSup (P_ext.dualFun '' nonnegCone ((0 : ℝ) - 1) ((1 : ℝ) + 1)) =
      P_ext.primalObj P_ext.primalMinimizer) ∧
    (Tendsto (P_ext.primalSeq η η 0) atTop (𝓝 P_ext.primalMinimizer) ∧
      TendstoUniformly (fun k ↦ ⇑(h2RepL P_ext.hab (P_ext.primalSeq η η 0 k)))
        (⇑(h2RepL P_ext.hab P_ext.primalMinimizer)) atTop) ∧
    (P_ext.primalMinimizer ≠ 0 →
      ∃ k : ℕ, ‖P_ext.primalSeq η η 0 (k + 1) - P_ext.primalSeq η η 0 k‖ ^ 2 /
        ‖P_ext.primalSeq η η 0 (k + 1)‖ ^ 2 < (1 / 100 : ℝ)) ∧
    (∃ tStar : ℝ, IsMaxOn (kdeDensity 1 r) univ tStar ∧
      (∀ x ∈ Icc ((0 : ℝ) - 1) ((1 : ℝ) + 1), 0 ≤ f_raw x - g_star x) ∧
      (∀ x : ℝ, 0 < modeProtrusion f_raw g_star tStar x ↔
        x ∈ modeSupport f_raw g_star tStar)) := by
  intro P hs hf_ge hslopeL hslopeR P_ext f_ext xGrid α_vec f_raw g_star sGrid r η
  have hα_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < P.α x := by
    intro x hx
    change 0 < (1 : ℝ) + x
    linarith [hx.1]
  have hη : 0 < η := one_div_pos.2 P_ext.dualSmoothnessConst_pos
  exact P.workflow_global_convergence_and_threshold demoSignalH2 rfl (by norm_num) le_rfl hf_ge
    hslopeL hslopeR hα_pos (by norm_num : 2 ≤ 4) (by norm_num : 0 < 8) (by norm_num : (0 : ℝ) < 1)
    hη hη le_rfl le_rfl 0 (by norm_num : (0 : ℝ) < 1 / 100)

end NonConstantWitness

end Papers.arxiv_2601_01343
