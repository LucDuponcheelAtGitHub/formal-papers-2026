module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Muon Converges under
   Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization", arXiv:2603.15059
   (v2), https://arxiv.org/abs/2603.15059. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Independence.CondExp

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Matrix.Basis

/-!
# Shared Definitions and Carrier API for `arXiv:2603.15059v2`

Foundational definitions, canonical-carrier bridges, and stochastic sequence infrastructure for
Hideaki Iiduka's *"Muon Converges under Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk
Minimization"* (`arXiv:2603.15059v2`):

- **Empirical risk minimization (ERM)** (`erm`, `ermGrad`) on `Matrix m n ℝ` equipped with the
  Frobenius inner product (`TauCeti.Analysis.Matrix.Frobenius`), together with Hölder smoothness
  and lower boundedness assumptions (`HolderErmAssumption`, `StochasticGradAssumption`,
  `pVariance`, `miniBatchGrad`).
- **Generalized descent lemma bridge**: using `Optimization.HasHolderGradOn.hasHolderCurvatureOn`
  from `PaperLib.Optimization.FirstOrder.HolderSmoothness`, proves the per-loss and averaged
  generalized descent inequalities (`holder_descent_ineq`, `erm_hasHolderGradOn`,
  `erm_descent_ineq`), plus the gradient-norm coercive bound (`ermGrad_norm_sq_le`) and convex
  subgradient bound (`HolderErmAssumption.inner_grad_sub_le_of_convexOn`).
- **Stiefel metric projection & nuclear-norm identity**: proves that for any matrix
  `O ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) G` (under `|n| ≤ |m|`),
  `⟪G, O⟫_ℝ = Matrix.nuclearNorm G` and `‖O‖ = √(Fintype.card n)`, plus the Frobenius–nuclear
  norm sandwich `‖X‖ ≤ Matrix.nuclearNorm X ≤ √(Fintype.card n) * ‖X‖`.
- **Stochastic process & local convexity setup**: discrete-time stochastic optimization context
  (`StochasticBatchProcess`, past σ-algebra `pastSigma`, conditional expectation freezing and
  product-law integrability bridges) and local convexity / descent baseline assumption
  (`LocalConvexDescentAssumption`).

## Main declarations

- `frobeniusContinuousENorm`, `frobenius_inner_smul_left`, `frobenius_inner_smul_right`
- `erm`, `ermGrad`, `erm_apply`, `ermGrad_apply`, `pVariance`, `miniBatchGrad`,
  `miniBatchGrad_apply`
- `HolderErmAssumption`, `StochasticGradAssumption`, `erm_hasHolderGradOn`,
  `holder_descent_ineq`, `erm_descent_ineq`, `ermGrad_norm_sq_le`
- `norm_eq_sqrt_of_mem_stiefelMatrixSet`, `frobenius_inner_eq_nuclearNorm_of_mem_metricProjSet`,
  `nuclearNorm_le_sqrt_card_mul_norm`
- `StochasticBatchProcess`, `pastSigma`, `stronglyMeasurable_of_measurable_matrix`,
  `LocalConvexDescentAssumption`

## Source correspondence

- `\eqref{erm}`, `\eqref{g_descent_lemma}`, `\eqref{g_descent_lemma_sum}`,
  `\eqref{mini_batch}`, `\label{assum:2}` in `iiduka2026_v1.tex`
  (`arXiv:2603.15059v2`).

## Formalization Notes

- For `LocalConvexDescentAssumption` (Assumption 3.1(A4)), the infimum over `{t | t ≥ t₂}` of
  `𝔼[f(W_{t₂})] - 𝔼[f(W_t)]` contains `0` at `t = t₂`, forcing `C₄ = 0` when `C₄ ≥ 0` (recorded
  in `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2603_15059

/-- Frobenius `ContinuousENorm` aligned with `Matrix`'s product topology, scoped to
`Papers.arxiv_2603_15059`. -/
@[instance_reducible]
def frobeniusContinuousENorm {m n E : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] : ContinuousENorm (Matrix m n E) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n E)
    Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
      Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup)

attribute [scoped instance] frobeniusContinuousENorm

/-- Left scalar multiplication under the Frobenius inner product for real matrices. -/
theorem frobenius_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa only [RCLike.conj_to_real] using Matrix.frobenius_inner_smul_left c A B

/-- Right scalar multiplication under the Frobenius inner product for real matrices. -/
theorem frobenius_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, real_inner_comm]

private theorem frobenius_smul_eq {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (X : Matrix m n ℝ) :
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      (@instHSMul ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toModule.toSMul) c X =
      c • X := by
  let s : Matrix m n ℝ := @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
    (@instHSMul ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toModule.toSMul) c X
  have hs_inner : ∀ Y : Matrix m n ℝ, ⟪s, Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := fun Y ↦ by
    simpa only [s] using
      (@real_inner_smul_left (Matrix m n ℝ) _ Matrix.frobeniusInnerProductSpace X Y c)
  have hm_inner : ∀ Y : Matrix m n ℝ, ⟪c • X, Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := fun Y ↦
    frobenius_inner_smul_left c X Y
  have hdiff : ⟪s - c • X, s - c • X⟫_ℝ = 0 := by
    rw [inner_sub_left, hs_inner, hm_inner, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)

/-! ### Empirical risk, Hölder smoothness, and generalized descent lemma -/

section EmpiricalRisk

/-- Empirical risk function $f(W) = \frac{1}{N} \sum_{i=1}^N f_i(W)$ on `Matrix m n ℝ`
(`\eqref{erm}`). -/
def erm {m n : Type*} {N : ℕ} (f : Fin N → Matrix m n ℝ → ℝ) (W : Matrix m n ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, f i W

/-- Definitional unfolding of `erm`. -/
theorem erm_def {m n : Type*} {N : ℕ} (f : Fin N → Matrix m n ℝ → ℝ) :
    erm f = fun W ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, f i W :=
  rfl

/-- Evaluation of `erm`. -/
@[simp, grind =]
theorem erm_apply {m n : Type*} {N : ℕ} (f : Fin N → Matrix m n ℝ → ℝ) (W : Matrix m n ℝ) :
    erm f W = (N : ℝ)⁻¹ * ∑ i : Fin N, f i W :=
  rfl

/-- Empirical risk gradient $\nabla f(W) = \frac{1}{N} \sum_{i=1}^N \nabla f_i(W)$. -/
def ermGrad {m n : Type*} {N : ℕ} (grad : Fin N → Matrix m n ℝ → Matrix m n ℝ)
    (W : Matrix m n ℝ) : Matrix m n ℝ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, grad i W

/-- Definitional unfolding of `ermGrad`. -/
theorem ermGrad_def {m n : Type*} {N : ℕ} (grad : Fin N → Matrix m n ℝ → Matrix m n ℝ) :
    ermGrad grad = fun W ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, grad i W :=
  rfl

/-- Evaluation of `ermGrad`. -/
@[simp, grind =]
theorem ermGrad_apply {m n : Type*} {N : ℕ} (grad : Fin N → Matrix m n ℝ → Matrix m n ℝ)
    (W : Matrix m n ℝ) :
    ermGrad grad W = (N : ℝ)⁻¹ • ∑ i : Fin N, grad i W :=
  rfl

/-- Average Hölder smoothness constant $L = \frac{1}{N} \sum_{i=1}^N L_i$. -/
def avgHolderConst {N : ℕ} (L : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, L i

/-- Definitional unfolding of `avgHolderConst`. -/
theorem avgHolderConst_def {N : ℕ} (L : Fin N → ℝ) :
    avgHolderConst L = (N : ℝ)⁻¹ * ∑ i : Fin N, L i :=
  rfl

/-- Evaluation of `avgHolderConst`. -/
@[simp, grind =]
theorem avgHolderConst_apply {N : ℕ} (L : Fin N → ℝ) :
    avgHolderConst L = (N : ℝ)⁻¹ * ∑ i : Fin N, L i :=
  rfl

/-- Average lower bound $f^\star = \frac{1}{N} \sum_{i=1}^N f_i^\star$ for ERM. -/
def avgLowerBound {N : ℕ} (fStar : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, fStar i

/-- Definitional unfolding of `avgLowerBound`. -/
theorem avgLowerBound_def {N : ℕ} (fStar : Fin N → ℝ) :
    avgLowerBound fStar = (N : ℝ)⁻¹ * ∑ i : Fin N, fStar i :=
  rfl

/-- Evaluation of `avgLowerBound`. -/
@[simp, grind =]
theorem avgLowerBound_apply {N : ℕ} (fStar : Fin N → ℝ) :
    avgLowerBound fStar = (N : ℝ)⁻¹ * ∑ i : Fin N, fStar i :=
  rfl

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Assumption 2.1(A1)**: `N ≥ 1`, `ν ∈ (0, 1]`, positive per-sample Hölder
constants `L i > 0`, `(ν, L i)`-Hölder smoothness of `f i` with gradient `grad i`, and finite
infimal lower bounds `fStar i`. -/
structure HolderErmAssumption {N : ℕ} (ν : ℝ) (L : Fin N → ℝ)
    (f : Fin N → Matrix m n ℝ → ℝ) (grad : Fin N → Matrix m n ℝ → Matrix m n ℝ)
    (fStar : Fin N → ℝ) : Prop where
  /-- Positive sample count `N > 0`. -/
  N_pos : 0 < N
  /-- Strictly positive Hölder exponent `ν > 0`. -/
  nu_pos : 0 < ν
  /-- Hölder exponent upper bound `ν ≤ 1`. -/
  nu_le_one : ν ≤ 1
  /-- Positive Hölder constant for each component loss. -/
  L_pos : ∀ i : Fin N, 0 < L i
  /-- Global `(ν, L i)`-Hölder smoothness of each component loss `f i` with gradient `grad i`. -/
  holder_grad : ∀ i : Fin N, Optimization.HasHolderGradOn ν (L i) (f i) (grad i) Set.univ
  /-- Global lower bound `fStar i ≤ f i W` for each component loss. -/
  lower_bound : ∀ i : Fin N, ∀ W : Matrix m n ℝ, fStar i ≤ f i W

/-- Positivity of the average Hölder constant `avgHolderConst L` under `HolderErmAssumption`. -/
theorem HolderErmAssumption.avgHolderConst_pos {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} (hA : HolderErmAssumption ν L f grad fStar) :
    0 < avgHolderConst L := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hA.N_pos
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hA.N_pos
  rw [avgHolderConst_apply]
  exact mul_pos (inv_pos.mpr hN) (Finset.sum_pos (fun i _ ↦ hA.L_pos i) Finset.univ_nonempty)

/-- Global lower bound `avgLowerBound fStar ≤ erm f W` under `HolderErmAssumption`. -/
theorem HolderErmAssumption.avgLowerBound_le {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} (hA : HolderErmAssumption ν L f grad fStar) (W : Matrix m n ℝ) :
    avgLowerBound fStar ≤ erm f W := by
  have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  rw [avgLowerBound_apply, erm_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ hA.lower_bound i W) hN

private theorem holderCurvature_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν M : ℝ} {f : E → ℝ} {g : E → E} (h : Optimization.HasHolderGradOn ν M f g Set.univ) :
    Optimization.HasHolderCurvatureOn ν M f g Set.univ :=
  h.hasHolderCurvatureOn convex_univ

private theorem hasHolderGradOn_avg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {ν : ℝ} {L : Fin N → ℝ} {f : Fin N → E → ℝ} {g : Fin N → E → E}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hL : 0 ≤ avgHolderConst L)
    (hf : ∀ i : Fin N, Optimization.HasHolderGradOn ν (L i) (f i) (g i) Set.univ) :
    Optimization.HasHolderGradOn ν (avgHolderConst L)
      (fun W ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, f i W)
      (fun W ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, g i W) Set.univ := by
  have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  refine (Optimization.hasHolderGradOn_iff).2 ⟨hν0, hν1, hL, fun W _ ↦ ?_, fun W₁ _ W₂ _ ↦ ?_⟩
  · have hsum : HasFDerivAt (fun X ↦ ∑ i : Fin N, f i X) (∑ i : Fin N, innerSL ℝ (g i W)) W :=
      HasFDerivAt.fun_sum fun i _ ↦ (hf i).hasFDerivAt (Set.mem_univ W)
    have hclm : innerSL ℝ ((N : ℝ)⁻¹ • ∑ i : Fin N, g i W) =
        (N : ℝ)⁻¹ • ∑ i : Fin N, innerSL ℝ (g i W) := by
      ext H
      simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
        innerSL_apply_apply, real_inner_smul_left, sum_inner, smul_eq_mul]
    rw [hclm]
    exact hsum.const_smul (N : ℝ)⁻¹
  · calc ‖(N : ℝ)⁻¹ • ∑ i : Fin N, g i W₂ - (N : ℝ)⁻¹ • ∑ i : Fin N, g i W₁‖
        = ‖(N : ℝ)⁻¹ • ∑ i : Fin N, (g i W₂ - g i W₁)‖ := by
            simp only [← smul_sub, ← Finset.sum_sub_distrib]
      _ = (N : ℝ)⁻¹ * ‖∑ i : Fin N, (g i W₂ - g i W₁)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hN]
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖g i W₂ - g i W₁‖ := by
            gcongr; exact norm_sum_le _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, L i * ‖W₂ - W₁‖ ^ ν := by
            gcongr with i
            exact (hf i).norm_sub_le (Set.mem_univ W₁) (Set.mem_univ W₂)
      _ = avgHolderConst L * ‖W₂ - W₁‖ ^ ν := by
            rw [← Finset.sum_mul, ← mul_assoc, avgHolderConst_apply]

private theorem continuous_of_hasHolderGradOn_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν M : ℝ} {f : E → ℝ} {g : E → E}
    (h : Optimization.HasHolderGradOn ν M f g Set.univ) : Continuous f :=
  continuous_iff_continuousAt.mpr fun W ↦ (h.hasFDerivAt (Set.mem_univ W)).continuousAt

private theorem hasDerivAt_line_of_hasHolderGradOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν M : ℝ} {f : E → ℝ} {g : E → E}
    (h : Optimization.HasHolderGradOn ν M f g Set.univ) (W₂ V : E) :
    HasDerivAt (fun t : ℝ ↦ f (W₂ + t • V)) ⟪g W₂, V⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ W₂ + t • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add W₂
  have hfderiv : HasFDerivAt f (innerSL ℝ (g W₂)) (W₂ + (0 : ℝ) • V) := by
    simpa only [zero_smul, add_zero] using h.hasFDerivAt (Set.mem_univ W₂)
  simpa only [Function.comp_def, innerSL_apply_apply] using hfderiv.comp_hasDerivAt 0 hline

/-- Generalized descent lemma (`\eqref{g_descent_lemma}`) for each component loss `f i` via
`Optimization.HasHolderGradOn.hasHolderCurvatureOn`. -/
theorem holder_descent_ineq {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} (hA : HolderErmAssumption ν L f grad fStar)
    (i : Fin N) (W₁ W₂ : Matrix m n ℝ) :
    f i W₁ ≤ f i W₂ + ⟪grad i W₂, W₁ - W₂⟫_ℝ + (L i / (1 + ν)) * ‖W₁ - W₂‖ ^ (1 + ν) := by
  have hcurv := holderCurvature_univ (hA.holder_grad i)
  simpa only [norm_sub_rev] using hcurv.apply_le (Set.mem_univ W₂) (Set.mem_univ W₁)

/-- The empirical risk `erm f` with gradient `ermGrad grad` is globally
`(ν, avgHolderConst L)`-Hölder smooth. -/
theorem erm_hasHolderGradOn {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} (hA : HolderErmAssumption ν L f grad fStar) :
    Optimization.HasHolderGradOn ν (avgHolderConst L) (erm f) (ermGrad grad) Set.univ := by
  have hraw := hasHolderGradOn_avg (E := Matrix m n ℝ)
    hA.nu_pos.le hA.nu_le_one hA.avgHolderConst_pos.le hA.holder_grad
  have hgrad_eq : (fun W : Matrix m n ℝ ↦
      @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
        (@instHSMul ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toModule.toSMul)
        (N : ℝ)⁻¹ (∑ i : Fin N, grad i W)) = ermGrad grad := by
    funext W
    rw [frobenius_smul_eq, ermGrad_apply]
  simpa only [erm_def, hgrad_eq] using hraw

/-- Averaged generalized descent lemma (`\eqref{g_descent_lemma_sum}`) for the empirical risk
`erm f`. -/
theorem erm_descent_ineq {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} (hA : HolderErmAssumption ν L f grad fStar)
    (W₁ W₂ : Matrix m n ℝ) :
    erm f W₁ ≤
      erm f W₂ + ⟪ermGrad grad W₂, W₁ - W₂⟫_ℝ +
        (avgHolderConst L / (1 + ν)) * ‖W₁ - W₂‖ ^ (1 + ν) := by
  have hcurv := holderCurvature_univ (erm_hasHolderGradOn hA)
  simpa only [norm_sub_rev] using hcurv.apply_le (Set.mem_univ W₂) (Set.mem_univ W₁)

/-- Coercive bound on `‖ermGrad grad W‖ ^ ((1 + ν) / ν)` in terms of the optimality gap
`erm f W - avgLowerBound fStar` under `HolderErmAssumption`. -/
theorem ermGrad_norm_rpow_le {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} (hA : HolderErmAssumption ν L f grad fStar) (W : Matrix m n ℝ) :
    (ν / (1 + ν)) * (avgHolderConst L) ^ (-(1 / ν)) * ‖ermGrad grad W‖ ^ ((1 + ν) / ν) ≤
      erm f W - avgLowerBound fStar := by
  set gW := ermGrad grad W
  set Lbar := avgHolderConst L
  have hν_pos : 0 < ν := hA.nu_pos
  have h1ν_pos : 0 < 1 + ν := by linarith
  have hL_pos : 0 < Lbar := hA.avgHolderConst_pos
  by_cases hg : gW = 0
  · rw [hg, norm_zero, Real.zero_rpow (div_ne_zero h1ν_pos.ne' hν_pos.ne')]
    simp only [mul_zero, sub_nonneg]
    exact hA.avgLowerBound_le W
  · have hr_pos : 0 < ‖gW‖ := norm_pos_iff.mpr hg
    set α : ℝ := (‖gW‖ ^ (1 - ν) / Lbar) ^ (1 / ν)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hr_pos _) hL_pos) _
    have hα_nu : α ^ ν = ‖gW‖ ^ (1 - ν) / Lbar := by
      rw [← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hr_pos.le _) hL_pos.le),
        one_div_mul_cancel hν_pos.ne', Real.rpow_one]
    have hdesc := erm_descent_ineq hA (W - α • gW) W
    have hsub : (W - α • gW) - W = (-α) • gW := by
      rw [sub_sub_cancel_left, neg_smul]
    have hinner : ⟪gW, (W - α • gW) - W⟫_ℝ = -(α * ‖gW‖ ^ 2) := by
      rw [hsub, frobenius_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hnorm : ‖(W - α • gW) - W‖ ^ (1 + ν) = α ^ (1 + ν) * ‖gW‖ ^ (1 + ν) := by
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos,
        Real.mul_rpow hα_pos.le hr_pos.le]
    have hcurv : (Lbar / (1 + ν)) * (α ^ (1 + ν) * ‖gW‖ ^ (1 + ν)) =
        (1 / (1 + ν)) * (α * ‖gW‖ ^ 2) := by
      have hα1 : α ^ (1 + ν) = α * α ^ ν := by
        rw [Real.rpow_add hα_pos, Real.rpow_one]
      have hr2 : ‖gW‖ ^ (1 - ν) * ‖gW‖ ^ (1 + ν) = ‖gW‖ ^ 2 := by
        rw [← Real.rpow_add hr_pos, show (1 - ν) + (1 + ν) = (2 : ℝ) by ring, Real.rpow_two]
      rw [hα1, hα_nu]
      calc (Lbar / (1 + ν)) * (α * (‖gW‖ ^ (1 - ν) / Lbar) * ‖gW‖ ^ (1 + ν))
          = (1 / (1 + ν)) * α * (‖gW‖ ^ (1 - ν) * ‖gW‖ ^ (1 + ν)) * (Lbar / Lbar) := by ring
        _ = (1 / (1 + ν)) * (α * ‖gW‖ ^ 2) := by
            rw [hr2, div_self hL_pos.ne', mul_one]; ring
    have hprod : α * ‖gW‖ ^ 2 = Lbar ^ (-(1 / ν)) * ‖gW‖ ^ ((1 + ν) / ν) := by
      have hα_eq : α = Lbar ^ (-(1 / ν)) * ‖gW‖ ^ ((1 - ν) / ν) := by
        rw [show α = (‖gW‖ ^ (1 - ν) / Lbar) ^ (1 / ν) from rfl,
          div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) (inv_nonneg.mpr hL_pos.le),
          ← Real.rpow_mul hr_pos.le, Real.inv_rpow hL_pos.le, ← Real.rpow_neg hL_pos.le]
        ring_nf
      rw [hα_eq, mul_assoc, ← Real.rpow_natCast ‖gW‖ 2, ← Real.rpow_add hr_pos]
      congr 2
      field_simp [hν_pos.ne']
      ring
    have hlow : avgLowerBound fStar ≤ erm f (W - α • gW) := hA.avgLowerBound_le _
    rw [hinner, hnorm, hcurv] at hdesc
    have hgap : (ν / (1 + ν)) * (α * ‖gW‖ ^ 2) ≤ erm f W - avgLowerBound fStar := by
      have h0 : (ν / (1 + ν)) * (α * ‖gW‖ ^ 2) =
          α * ‖gW‖ ^ 2 - (1 / (1 + ν)) * (α * ‖gW‖ ^ 2) := by
        field_simp [h1ν_pos.ne']
        ring
      linarith
    rwa [hprod, ← mul_assoc] at hgap

/-- Quadratic gradient-norm bound `‖ermGrad grad W‖ ^ 2 ≤ 1 + C * (erm f W - avgLowerBound fStar)`
under `HolderErmAssumption`. -/
theorem ermGrad_norm_sq_le {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} (hA : HolderErmAssumption ν L f grad fStar) (W : Matrix m n ℝ) :
    ‖ermGrad grad W‖ ^ 2 ≤
      1 + ((1 + ν) / ν) * (avgHolderConst L) ^ (1 / ν) * (erm f W - avgLowerBound fStar) := by
  have hν_pos : 0 < ν := hA.nu_pos
  have hν_le : ν ≤ 1 := hA.nu_le_one
  have h1ν_pos : 0 < 1 + ν := by linarith
  have hL_pos : 0 < avgHolderConst L := hA.avgHolderConst_pos
  have hexp : (2 : ℝ) ≤ (1 + ν) / ν := by
    rw [le_div_iff₀ hν_pos]
    linarith
  have hrpow_le : ‖ermGrad grad W‖ ^ 2 ≤ 1 + ‖ermGrad grad W‖ ^ ((1 + ν) / ν) := by
    by_cases hr1 : ‖ermGrad grad W‖ ≤ 1
    · have hsq : ‖ermGrad grad W‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ermGrad grad W)]
      linarith [Real.rpow_nonneg (norm_nonneg (ermGrad grad W)) ((1 + ν) / ν)]
    · have h1r : 1 ≤ ‖ermGrad grad W‖ := le_of_not_ge hr1
      have hle : ‖ermGrad grad W‖ ^ (2 : ℝ) ≤ ‖ermGrad grad W‖ ^ ((1 + ν) / ν) :=
        Real.rpow_le_rpow_of_exponent_le h1r hexp
      rw [Real.rpow_two] at hle
      linarith
  have hcoerc := ermGrad_norm_rpow_le hA W
  have hC : 0 ≤ ((1 + ν) / ν) * (avgHolderConst L) ^ (1 / ν) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcoerc hC
  have hid : ((1 + ν) / ν) * (avgHolderConst L) ^ (1 / ν) *
      ((ν / (1 + ν)) * (avgHolderConst L) ^ (-(1 / ν)) *
        ‖ermGrad grad W‖ ^ ((1 + ν) / ν)) = ‖ermGrad grad W‖ ^ ((1 + ν) / ν) := by
    have hLinv : (avgHolderConst L) ^ (1 / ν) * (avgHolderConst L) ^ (-(1 / ν)) = 1 := by
      rw [← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero]
    calc ((1 + ν) / ν) * (avgHolderConst L) ^ (1 / ν) *
          ((ν / (1 + ν)) * (avgHolderConst L) ^ (-(1 / ν)) * ‖ermGrad grad W‖ ^ ((1 + ν) / ν))
        = (((1 + ν) / ν) * (ν / (1 + ν))) *
            ((avgHolderConst L) ^ (1 / ν) * (avgHolderConst L) ^ (-(1 / ν))) *
            ‖ermGrad grad W‖ ^ ((1 + ν) / ν) := by ring
      _ = ‖ermGrad grad W‖ ^ ((1 + ν) / ν) := by
            rw [hLinv]; field_simp [hν_pos.ne', h1ν_pos.ne']
  linarith

/-- Continuity of `erm f` from global Hölder smoothness. -/
theorem HolderErmAssumption.continuous_erm {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} (hA : HolderErmAssumption ν L f grad fStar) :
    Continuous (erm f) :=
  continuous_of_hasHolderGradOn_univ (erm_hasHolderGradOn hA)

/-- Continuity of `ermGrad grad` from global `(ν, avgHolderConst L)`-Hölder smoothness (`ν > 0`).
-/
theorem HolderErmAssumption.continuous_ermGrad {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} (hA : HolderErmAssumption ν L f grad fStar) :
    Continuous (ermGrad grad) :=
  continuousOn_univ.mp ((erm_hasHolderGradOn hA).continuousOn_grad hA.nu_pos)

/-- First-order convexity inequality on a convex set `s`: if `erm f` is convex on `s` under
`HolderErmAssumption`, then `erm f W₁ ≥ erm f W₂ + ⟪ermGrad grad W₂, W₁ - W₂⟫_ℝ` for `W₁, W₂ ∈ s`.
-/
theorem HolderErmAssumption.inner_grad_sub_le_of_convexOn {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} (hA : HolderErmAssumption ν L f grad fStar)
    {s : Set (Matrix m n ℝ)} (hs : ConvexOn ℝ s (erm f))
    {W₁ W₂ : Matrix m n ℝ} (hW₁ : W₁ ∈ s) (hW₂ : W₂ ∈ s) :
    erm f W₂ + ⟪ermGrad grad W₂, W₁ - W₂⟫_ℝ ≤ erm f W₁ := by
  let φ : ℝ → ℝ := fun t ↦ erm f (W₂ + t • (W₁ - W₂))
  have hconv_seg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    refine ⟨convex_Icc (0 : ℝ) 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hpt1 : W₂ + t₁ • (W₁ - W₂) ∈ s := by
      have heq : W₂ + t₁ • (W₁ - W₂) = (1 - t₁) • W₂ + t₁ • W₁ := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact hs.1 hW₂ hW₁ (sub_nonneg.mpr ht₁.2) ht₁.1 (by ring)
    have hpt2 : W₂ + t₂ • (W₁ - W₂) ∈ s := by
      have heq : W₂ + t₂ • (W₁ - W₂) = (1 - t₂) • W₂ + t₂ • W₁ := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact hs.1 hW₂ hW₁ (sub_nonneg.mpr ht₂.2) ht₂.1 (by ring)
    have hcomb : W₂ + (a * t₁ + b * t₂) • (W₁ - W₂) =
        a • (W₂ + t₁ • (W₁ - W₂)) + b • (W₂ + t₂ • (W₁ - W₂)) := by
      have hW2 : W₂ = (a + b) • W₂ := by rw [hab, one_smul]
      calc W₂ + (a * t₁ + b * t₂) • (W₁ - W₂)
          = (a + b) • W₂ + (a * t₁) • (W₁ - W₂) + (b * t₂) • (W₁ - W₂) := by
              rw [← hW2, add_smul, add_assoc]
        _ = (a • W₂ + a • (t₁ • (W₁ - W₂))) + (b • W₂ + b • (t₂ • (W₁ - W₂))) := by
              rw [add_smul, mul_smul, mul_smul]; abel
        _ = a • (W₂ + t₁ • (W₁ - W₂)) + b • (W₂ + t₂ • (W₁ - W₂)) := by
              rw [smul_add, smul_add]
    simpa only [φ, smul_eq_mul, hcomb] using hs.2 hpt1 hpt2 ha hb hab
  have hderiv : HasDerivAt φ ⟪ermGrad grad W₂, W₁ - W₂⟫_ℝ 0 := by
    simpa only [φ, frobenius_smul_eq] using
      hasDerivAt_line_of_hasHolderGradOn (erm_hasHolderGradOn hA) W₂ (W₁ - W₂)
  have hslope := hconv_seg.le_slope_of_hasDerivAt
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv
  simp only [φ, slope_def_field, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero,
    div_one] at hslope
  linarith

end EmpiricalRisk

/-! ### `p`-variance, Assumption 2.1(A2), and mini-batch gradient -/

section StochasticGradient

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n]

/-- The `p`-variance $\mathbb{V}_\xi^{\mathfrak{p}}[X(\xi)] = \mathbb{E}_\xi[\|X(\xi) -
\mathbb{E}_\xi[X(\xi)]\|_F^{\mathfrak{p}}]$ of a random matrix `X : Ω → Matrix m n ℝ` under
measure `μ`. -/
def pVariance {mΩ : MeasurableSpace Ω} (p : ℝ) (μ : Measure Ω)
    (X : Ω → Matrix m n ℝ) : ℝ :=
  ∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ p ∂μ

/-- Definitional unfolding of `pVariance`. -/
theorem pVariance_def {mΩ : MeasurableSpace Ω} (p : ℝ) (μ : Measure Ω)
    (X : Ω → Matrix m n ℝ) :
    pVariance p μ X = ∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ p ∂μ :=
  rfl

/-- Evaluation of `pVariance`. -/
@[simp, grind =]
theorem pVariance_apply {mΩ : MeasurableSpace Ω} (p : ℝ) (μ : Measure Ω)
    (X : Ω → Matrix m n ℝ) :
    pVariance p μ X = ∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ p ∂μ :=
  rfl

/-- Nonnegativity of `pVariance`. -/
theorem pVariance_nonneg {mΩ : MeasurableSpace Ω} (p : ℝ) (μ : Measure Ω)
    (X : Ω → Matrix m n ℝ) :
    0 ≤ pVariance p μ X :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- **Assumption 2.1(A2)**: stochastic gradient map `g : Ξ → Matrix m n ℝ →
Matrix m n ℝ` on a probability space `(Ω, mΩ, μ)` with sample variable `ξ : Ω → Ξ` satisfying
unbiasedness, `p`-integrability, and `p`-variance bounded by `σ ^ p`. -/
structure StochasticGradAssumption {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (μ : Measure Ω) (p σ : ℝ) (gradF : Matrix m n ℝ → Matrix m n ℝ)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (ξ : Ω → Ξ) : Prop where
  /-- Probability measure on `Ω`. -/
  isProb : IsProbabilityMeasure μ
  /-- Noise moment exponent lower bound `1 < p`. -/
  one_lt_p : 1 < p
  /-- Noise moment exponent upper bound `p ≤ 2`. -/
  p_le_two : p ≤ 2
  /-- Nonnegative noise scale `0 ≤ σ`. -/
  sigma_nonneg : 0 ≤ σ
  /-- Measurability of the sample `ξ`. -/
  measurable_xi : Measurable ξ
  /-- Measurability of `x ↦ g x W` for every parameter matrix `W`. -/
  measurable_g : ∀ W : Matrix m n ℝ, Measurable (fun x ↦ g x W)
  /-- `L¹` integrability of `ω ↦ g (ξ ω) W` for every parameter matrix `W`. -/
  integrable_g : ∀ W : Matrix m n ℝ, Integrable (fun ω ↦ g (ξ ω) W) μ
  /-- `Lᵖ` moment integrability of `ω ↦ ‖g (ξ ω) W - gradF W‖ ^ p`. -/
  integrable_noise_rpow : ∀ W : Matrix m n ℝ,
    Integrable (fun ω ↦ ‖g (ξ ω) W - gradF W‖ ^ p) μ
  /-- Unbiasedness: `𝔼[g (ξ ω) W] = gradF W`. -/
  unbiased : ∀ W : Matrix m n ℝ, (∫ ω, g (ξ ω) W ∂μ) = gradF W
  /-- Bounded `p`-variance: `𝔼[‖g (ξ ω) W - gradF W‖ ^ p] ≤ σ ^ p`. -/
  pVariance_le : ∀ W : Matrix m n ℝ, pVariance p μ (fun ω ↦ g (ξ ω) W) ≤ σ ^ p

/-- Under `StochasticGradAssumption`, `pVariance p μ (fun ω ↦ g (ξ ω) W)` equals
`∫ ω, ‖g (ξ ω) W - gradF W‖ ^ p ∂μ`. -/
theorem StochasticGradAssumption.pVariance_eq_integral {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} {p σ : ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {ξ : Ω → Ξ}
    (hS : StochasticGradAssumption μ p σ gradF g ξ) (W : Matrix m n ℝ) :
    pVariance p μ (fun ω ↦ g (ξ ω) W) = ∫ ω, ‖g (ξ ω) W - gradF W‖ ^ p ∂μ := by
  simp only [pVariance_apply, hS.unbiased W]

/-- Under `StochasticGradAssumption`, the first-moment noise `‖g (ξ ω) W - gradF W‖` is
integrable. -/
theorem StochasticGradAssumption.integrable_noise_norm {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} {p σ : ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {ξ : Ω → Ξ}
    (hS : StochasticGradAssumption μ p σ gradF g ξ) (W : Matrix m n ℝ) :
    Integrable (fun ω ↦ ‖g (ξ ω) W - gradF W‖) μ := by
  have := hS.isProb
  exact ((hS.integrable_g W).sub (integrable_const (gradF W))).norm

omit [Fintype m] [Fintype n] in
/-- Mini-batch gradient `\eqref{mini_batch}`:
$\nabla f_{\bm{\xi}}(W) = \frac{1}{b} \sum_{i=1}^b g(\xi_i, W)$. -/
def miniBatchGrad (b : ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (ξ : Fin b → Ξ) (W : Matrix m n ℝ) : Matrix m n ℝ :=
  (b : ℝ)⁻¹ • ∑ i : Fin b, g (ξ i) W

omit [Fintype m] [Fintype n] in
/-- Definitional unfolding of `miniBatchGrad`. -/
theorem miniBatchGrad_def (b : ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) :
    miniBatchGrad (m := m) (n := n) b g =
      fun ξ W ↦ (b : ℝ)⁻¹ • ∑ i : Fin b, g (ξ i) W :=
  rfl

omit [Fintype m] [Fintype n] in
/-- Evaluation of `miniBatchGrad`. -/
@[simp, grind =]
theorem miniBatchGrad_apply (b : ℕ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (ξ : Fin b → Ξ) (W : Matrix m n ℝ) :
    miniBatchGrad b g ξ W = (b : ℝ)⁻¹ • ∑ i : Fin b, g (ξ i) W :=
  rfl

end StochasticGradient

/-! ### Stiefel manifold projection and nuclear norm optimality -/

section StiefelProjection

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Every matrix in `Matrix.stiefelMatrixSet m n` has squared Frobenius norm `Fintype.card n`. -/
theorem norm_sq_eq_card_of_mem_stiefelMatrixSet {O : Matrix m n ℝ}
    (hO : O ∈ Matrix.stiefelMatrixSet m n) :
    ‖O‖ ^ 2 = (Fintype.card n : ℝ) :=
  Matrix.frobenius_norm_sq_of_mem_unitColNormSet
    (Matrix.stiefelMatrixSet_subset_unitColNormSet m n hO)

/-- Every matrix in `Matrix.stiefelMatrixSet m n` has Frobenius norm `√(Fintype.card n)`. -/
theorem norm_eq_sqrt_of_mem_stiefelMatrixSet {O : Matrix m n ℝ}
    (hO : O ∈ Matrix.stiefelMatrixSet m n) :
    ‖O‖ = Real.sqrt (Fintype.card n) := by
  rw [← Real.sqrt_sq (norm_nonneg O), norm_sq_eq_card_of_mem_stiefelMatrixSet hO]

omit [DecidableEq n] in
private theorem trace_transpose_mul_thinSVD_eq {r : Type*} [Fintype r] [DecidableEq r]
    (O : Matrix m n ℝ) {G : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    (hG : G = U * Matrix.diagonal σ * Vᵀ) :
    (Oᵀ * G).trace =
      ∑ k : r, σ k * ∑ i : m, (O *ᵥ V.col k) i * U.col k i := by
  have h1 : Oᵀ * G = (Oᵀ * U * Matrix.diagonal σ) * Vᵀ := by
    rw [hG]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm (Oᵀ * U * Matrix.diagonal σ) Vᵀ]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hentry : (Vᵀ * (Oᵀ * U * Matrix.diagonal σ)) k k =
      σ k * ∑ i : m, (O *ᵥ V.col k) i * U.col k i := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact hentry

/-- For any `O ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) G` (assuming
`Fintype.card n ≤ Fintype.card m`), the Frobenius inner product `⟪G, O⟫_ℝ` attains the nuclear
norm `Matrix.nuclearNorm G`. -/
theorem frobenius_inner_eq_nuclearNorm_of_mem_metricProjSet
    (hcard : Fintype.card n ≤ Fintype.card m) {G O : Matrix m n ℝ}
    (hO : O ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) G) :
    ⟪G, O⟫_ℝ = Matrix.nuclearNorm G := by
  obtain ⟨U, V, hU_orth, hV_orth, hVVt, hG_svd, _⟩ :=
    Matrix.exists_thinSVD_of_card_le hcard G
  set σ : Fin (Fintype.card n) → ℝ := fun k ↦ G.toEuclideanLin.singularValues k
  have hσ_nonneg : ∀ k, 0 ≤ σ k := fun k ↦ G.toEuclideanLin.singularValues_nonneg k
  have hmem := (Matrix.mem_metricProjSet_stiefelMatrixSet_iff_of_thinSVD hU_orth hV_orth hVVt
    hσ_nonneg hG_svd).mp hO
  have hU_mul : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU_orth
  have hV_mul : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV_orth
  have hinner : ⟪G, O⟫_ℝ = (Oᵀ * G).trace := by
    rw [real_inner_comm]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul O G
  have hnuc : Matrix.nuclearNorm G = ∑ k : Fin (Fintype.card n), σ k := by
    conv_lhs => rw [show G = U * Matrix.diagonal σ * Vᵀ from hG_svd]
    exact Matrix.nuclearNorm_of_svd hU_mul hV_mul hσ_nonneg
  rw [hinner, trace_transpose_mul_thinSVD_eq O hG_svd, hnuc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hpos : 0 < σ k
  · have hcol : O *ᵥ V.col k = U.col k := hmem.2 k hpos
    have hsum : ∑ i : m, (O *ᵥ V.col k) i * U.col k i = 1 := by
      rw [hcol]
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, Matrix.one_apply,
        ↓reduceIte] using congr_fun (congr_fun hU_mul k) k
    rw [hsum, mul_one]
  · have hzero : σ k = 0 := le_antisymm (not_lt.mp hpos) (hσ_nonneg k)
    rw [hzero, zero_mul]

/-- Frobenius-nuclear norm sandwich `‖X‖ ≤ Matrix.nuclearNorm X ≤ √(Fintype.card n) * ‖X‖`. -/
theorem nuclearNorm_le_sqrt_card_mul_norm (X : Matrix m n ℝ) :
    Matrix.nuclearNorm X ≤ Real.sqrt (Fintype.card n) * ‖X‖ := by
  refine (Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius X).trans ?_
  gcongr
  exact_mod_cast X.rank_le_card_width

end StiefelProjection

/-! ### Stochastic optimization sequence, filtration, and conditional expectation bridges -/

section StochasticProcess

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n]

/-- Clean, canonical stochastic mini-batch sequence model for Sections 3–5: a probability space
`(Ω, mΩ, μ)` with filtration `ℱ`, batch sizes `b t ≥ 1`, stochastic sample arrays `ξ t : Ω →
Fin (b t) → Ξ`, deterministic `W₀` and adapted iterates `W t` (`W (t + 1)` is `ℱ t`-measurable),
such that within each mini-batch `t`, `ξ t · i` are i.i.d. satisfying `StochasticGradAssumption`,
and `ξ (t + 1)` is independent of `ℱ t`. -/
structure StochasticBatchProcess {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (p σ : ℝ) (b : ℕ → ℕ)
    (gradF : Matrix m n ℝ → Matrix m n ℝ) (g : Ξ → Matrix m n ℝ → Matrix m n ℝ)
    (W : ℕ → Ω → Matrix m n ℝ) (ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ) : Prop where
  /-- Probability measure on `Ω`. -/
  isProb : IsProbabilityMeasure μ
  /-- Positive batch sizes `0 < b t` for every `t`. -/
  b_pos : ∀ t : ℕ, 0 < b t
  /-- Joint measurability of `(x, W) ↦ g x W` on `Ξ × Matrix m n ℝ`. -/
  measurable_g_uncurry : Measurable (fun q : Ξ × Matrix m n ℝ ↦ g q.1 q.2)
  /-- Continuity of `gradF`. -/
  continuous_gradF : Continuous gradF
  /-- Measurability of `ξ t` with respect to `ℱ t`. -/
  measurable_xi : ∀ t : ℕ, Measurable[ℱ t] (ξ t)
  /-- Deterministic initial iterate `W 0 ω = W₀`. -/
  W_zero_const : ∃ W₀ : Matrix m n ℝ, ∀ ω : Ω, W 0 ω = W₀
  /-- `ℱ t`-measurability of `W (t + 1)`. -/
  W_succ_measurable : ∀ t : ℕ, Measurable[ℱ t] (W (t + 1))
  /-- For every step `t`, the coordinates `i ↦ (fun ω ↦ ξ t ω i)` are mutually independent. -/
  xi_iIndepFun : ∀ t : ℕ, iIndepFun (fun i ω ↦ ξ t ω i) μ
  /-- Identical distribution across coordinates `i : Fin (b t)` at each step `t`. -/
  xi_identDistrib : ∀ t : ℕ, ∀ i : Fin (b t),
    μ.map (fun ω ↦ ξ t ω i) = μ.map (fun ω ↦ ξ t ω ⟨0, b_pos t⟩)
  /-- Assumption 2.1(A2) holds for the canonical coordinate `ξ t · ⟨0, _⟩` at every step `t`. -/
  coord_assum : ∀ t : ℕ, StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ t ω ⟨0, b_pos t⟩)
  /-- Independence of future mini-batch `ξ (t + 1)` from past σ-algebra `ℱ t`. -/
  xi_indep_past : ∀ t : ℕ, Indep (MeasurableSpace.comap (ξ (t + 1)) inferInstance) (ℱ t) μ

/-- For a `StochasticBatchProcess`, `W t` is `mΩ`-measurable at every step `t`. -/
theorem StochasticBatchProcess.measurable_W {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) :
    ∀ t : ℕ, Measurable (W t) := by
  intro t
  cases t with
  | zero =>
    obtain ⟨W₀, hW₀⟩ := hP.W_zero_const
    rw [show W 0 = fun _ ↦ W₀ from funext hW₀]
    exact measurable_const
  | succ t =>
    exact (hP.W_succ_measurable t).mono (ℱ.le t) le_rfl

/-- For a `StochasticBatchProcess`, `ξ t` is `mΩ`-measurable at every step `t`. -/
theorem StochasticBatchProcess.measurable_xi_amb {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) :
    Measurable (ξ t) :=
  (hP.measurable_xi t).mono (ℱ.le t) le_rfl

omit [Fintype m] [Fintype n] in
/-- Past σ-algebra `pastSigma ℱ t` equals `⊥` for `t = 0` and `ℱ (t - 1)` for `t ≥ 1`. -/
@[instance_reducible]
def pastSigma {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) : ℕ → MeasurableSpace Ω
  | 0 => ⊥
  | t + 1 => ℱ t

omit [Fintype m] [Fintype n] in
/-- Definitional unfolding of `pastSigma` at `0`. -/
@[simp, grind =]
theorem pastSigma_zero {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) :
    pastSigma ℱ 0 = ⊥ :=
  rfl

omit [Fintype m] [Fintype n] in
/-- Definitional unfolding of `pastSigma` at `t + 1`. -/
@[simp, grind =]
theorem pastSigma_succ {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (t : ℕ) :
    pastSigma ℱ (t + 1) = ℱ t :=
  rfl

omit [Fintype m] [Fintype n] in
/-- Sub-σ-algebra inclusion `pastSigma ℱ t ≤ mΩ`. -/
theorem pastSigma_le {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (t : ℕ) :
    pastSigma ℱ t ≤ mΩ := by
  cases t with
  | zero => exact bot_le
  | succ t => exact ℱ.le t

omit [Fintype m] [Fintype n] in
/-- Sub-σ-algebra inclusion `pastSigma ℱ t ≤ ℱ t`. -/
theorem pastSigma_le_filtration {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (t : ℕ) :
    pastSigma ℱ t ≤ ℱ t := by
  cases t with
  | zero => exact bot_le
  | succ t => exact ℱ.mono (Nat.le_succ t)

/-- `W t` is measurable with respect to `pastSigma ℱ t` for every `t : ℕ`. -/
theorem StochasticBatchProcess.measurable_W_past {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) :
    Measurable[pastSigma ℱ t] (W t) := by
  cases t with
  | zero =>
    obtain ⟨W₀, hW₀⟩ := hP.W_zero_const
    rw [show W 0 = fun _ ↦ W₀ from funext hW₀]
    exact measurable_const
  | succ t =>
    exact hP.W_succ_measurable t

/-- `ξ t` is independent of `pastSigma ℱ t` for every `t : ℕ`. -/
theorem StochasticBatchProcess.xi_indep_pastSigma {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) :
    Indep (MeasurableSpace.comap (ξ t) inferInstance) (pastSigma ℱ t) μ := by
  cases t with
  | zero =>
    have := hP.isProb
    exact indep_bot_right _
  | succ t =>
    exact hP.xi_indep_past t

omit [Fintype m] [Fintype n] in
/-- Any measurable map into `Matrix m n ℝ` (with finite index types `m, n`) is strongly
measurable with respect to the Frobenius norm topology. -/
theorem stronglyMeasurable_of_measurable_matrix [Finite m] [Finite n]
    {α : Type*} {mα : MeasurableSpace α} {φ : α → Matrix m n ℝ}
    (hφ : Measurable[mα] φ) : StronglyMeasurable[mα] φ := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have hexp : φ = fun x ↦ ∑ i : m, ∑ j : n, (φ x i j) • Matrix.single i j (1 : ℝ) := by
    funext x
    refine Matrix.ext fun a b ↦ ?_
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hexp]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (hφ.eval_matrix (i := i) (j := j)).stronglyMeasurable.smul_const
        (Matrix.single i j (1 : ℝ))

/-- For a `StochasticBatchProcess`, `W t` is strongly measurable at every step `t`. -/
theorem StochasticBatchProcess.stronglyMeasurable_W {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) :
    StronglyMeasurable (W t) :=
  stronglyMeasurable_of_measurable_matrix (hP.measurable_W t)

/-- For a `StochasticBatchProcess`, `W t` is `pastSigma ℱ t`-strongly measurable at every step
`t`. -/
theorem StochasticBatchProcess.stronglyMeasurable_W_past {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) :
    StronglyMeasurable[pastSigma ℱ t] (W t) :=
  stronglyMeasurable_of_measurable_matrix (hP.measurable_W_past t)

/-- Measurability of `ω ↦ miniBatchGrad (b t) g (Y ω) (X ω)` with respect to any σ-algebra `m'`
for which both `Y : Ω → Fin (b t) → Ξ` and `X : Ω → Matrix m n ℝ` are measurable. -/
theorem StochasticBatchProcess.measurable_miniBatchGrad_of_measurable {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ)
    {m' : MeasurableSpace Ω} {Y : Ω → Fin (b t) → Ξ} {X : Ω → Matrix m n ℝ}
    (hY : Measurable[m'] Y) (hX : Measurable[m'] X) :
    Measurable[m'] (fun ω ↦ miniBatchGrad (b t) g (Y ω) (X ω)) := by
  refine @Measurable.of_eval_matrix m n ℝ _ Ω m' _ fun a b' ↦ ?_
  have heq : (fun ω ↦ miniBatchGrad (b t) g (Y ω) (X ω) a b') =
      fun ω ↦ (b t : ℝ)⁻¹ * ∑ i : Fin (b t), g (Y ω i) (X ω) a b' := by
    ext ω
    simp [miniBatchGrad_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [heq]
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦ ?_)
  have hg_comp : Measurable[m'] (fun ω ↦ g (Y ω i) (X ω)) :=
    hP.measurable_g_uncurry.comp (((measurable_pi_apply i).comp hY).prodMk hX)
  exact hg_comp.eval_matrix

/-- For any `t` and coordinate `i : Fin (b t)`, `StochasticGradAssumption` transfers from
coordinate `0` to coordinate `i` by identical distribution. -/
theorem StochasticBatchProcess.coord_assum_of_idx {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) (i : Fin (b t)) :
    StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ t ω i) := by
  have h0 := hP.coord_assum t
  have hmap := hP.xi_identDistrib t i
  have hmi : Measurable (fun ω ↦ ξ t ω i) := (measurable_pi_apply i).comp (hP.measurable_xi_amb t)
  have hm0 : Measurable (fun ω ↦ ξ t ω ⟨0, hP.b_pos t⟩) := h0.measurable_xi
  have hsm_g : ∀ W₀ : Matrix m n ℝ, StronglyMeasurable (fun x ↦ g x W₀) := fun W₀ ↦
    stronglyMeasurable_of_measurable_matrix (h0.measurable_g W₀)
  have hsm_rpow : ∀ W₀ : Matrix m n ℝ,
      StronglyMeasurable (fun x ↦ ‖g x W₀ - gradF W₀‖ ^ p) := by
    intro W₀
    have hsub : StronglyMeasurable (fun x ↦ g x W₀ - gradF W₀) :=
      (hsm_g W₀).sub stronglyMeasurable_const
    exact (hsub.norm.measurable.pow_const p).stronglyMeasurable
  have hint_g : ∀ W₀ : Matrix m n ℝ, Integrable (fun ω ↦ g (ξ t ω i) W₀) μ := by
    intro W₀
    have h2 : Integrable (fun x ↦ g x W₀) (μ.map (fun ω ↦ ξ t ω ⟨0, hP.b_pos t⟩)) :=
      (integrable_map_measure (hsm_g W₀).aestronglyMeasurable hm0.aemeasurable).2
        (h0.integrable_g W₀)
    rw [← hmap] at h2
    exact (integrable_map_measure (hsm_g W₀).aestronglyMeasurable hmi.aemeasurable).1 h2
  have hint_rpow : ∀ W₀ : Matrix m n ℝ, Integrable (fun ω ↦ ‖g (ξ t ω i) W₀ - gradF W₀‖ ^ p) μ := by
    intro W₀
    have h2 : Integrable (fun x ↦ ‖g x W₀ - gradF W₀‖ ^ p)
        (μ.map (fun ω ↦ ξ t ω ⟨0, hP.b_pos t⟩)) :=
      (integrable_map_measure (hsm_rpow W₀).aestronglyMeasurable hm0.aemeasurable).2
        (h0.integrable_noise_rpow W₀)
    rw [← hmap] at h2
    exact (integrable_map_measure (hsm_rpow W₀).aestronglyMeasurable hmi.aemeasurable).1 h2
  have hunb : ∀ W₀ : Matrix m n ℝ, (∫ ω, g (ξ t ω i) W₀ ∂μ) = gradF W₀ := by
    intro W₀
    calc (∫ ω, g (ξ t ω i) W₀ ∂μ)
        = ∫ x, g x W₀ ∂(μ.map (fun ω ↦ ξ t ω i)) :=
            (integral_map hmi.aemeasurable (hsm_g W₀).aestronglyMeasurable).symm
      _ = ∫ x, g x W₀ ∂(μ.map (fun ω ↦ ξ t ω ⟨0, hP.b_pos t⟩)) := by rw [hmap]
      _ = ∫ ω, g (ξ t ω ⟨0, hP.b_pos t⟩) W₀ ∂μ :=
            integral_map hm0.aemeasurable (hsm_g W₀).aestronglyMeasurable
      _ = gradF W₀ := h0.unbiased W₀
  refine ⟨hP.isProb, h0.one_lt_p, h0.p_le_two, h0.sigma_nonneg, hmi, h0.measurable_g,
    hint_g, hint_rpow, hunb, fun W₀ ↦ ?_⟩
  rw [pVariance_apply, hunb W₀]
  calc (∫ ω, ‖g (ξ t ω i) W₀ - gradF W₀‖ ^ p ∂μ)
      = ∫ x, ‖g x W₀ - gradF W₀‖ ^ p ∂(μ.map (fun ω ↦ ξ t ω i)) :=
          (integral_map hmi.aemeasurable (hsm_rpow W₀).aestronglyMeasurable).symm
    _ = ∫ x, ‖g x W₀ - gradF W₀‖ ^ p ∂(μ.map (fun ω ↦ ξ t ω ⟨0, hP.b_pos t⟩)) := by rw [hmap]
    _ = ∫ ω, ‖g (ξ t ω ⟨0, hP.b_pos t⟩) W₀ - gradF W₀‖ ^ p ∂μ :=
          integral_map hm0.aemeasurable (hsm_rpow W₀).aestronglyMeasurable
    _ = pVariance p μ (fun ω ↦ g (ξ t ω ⟨0, hP.b_pos t⟩) W₀) := (h0.pVariance_eq_integral W₀).symm
    _ ≤ σ ^ p := h0.pVariance_le W₀

/-- Conditional expectation freezing bridge against `pastSigma ℱ t`: for any `pastSigma ℱ t`-
measurable `X : Ω → α` and strongly measurable `φ : α × (Fin (b t) → Ξ) → E`, conditioning
`φ (X ω, ξ t ω)` on `pastSigma ℱ t` integrates `ξ t` out against `μ`. -/
theorem StochasticBatchProcess.condExp_comp_past_ae_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ)
    {α : Type*} {mα : MeasurableSpace α} {X : Ω → α} (t : ℕ)
    (hX : Measurable[pastSigma ℱ t] X)
    {φ : α × (Fin (b t) → Ξ) → E} (hφ : StronglyMeasurable φ)
    (hint : Integrable (fun ω ↦ φ (X ω, ξ t ω)) μ) :
    μ[fun ω ↦ φ (X ω, ξ t ω) | pastSigma ℱ t] =ᵐ[μ]
      fun ω ↦ ∫ ω', φ (X ω, ξ t ω') ∂μ := by
  have := hP.isProb
  have hfrz := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (pastSigma_le ℱ t) hX (hP.measurable_xi_amb t) (hP.xi_indep_pastSigma t) hφ hint
  refine hfrz.trans (ae_of_all μ fun ω ↦ ?_)
  have hsm_slice : StronglyMeasurable (fun y : Fin (b t) → Ξ ↦ φ (X ω, y)) :=
    hφ.comp_measurable (measurable_const.prodMk measurable_id)
  exact integral_map (hP.measurable_xi_amb t).aemeasurable hsm_slice.aestronglyMeasurable

/-- Product-law integrability bridge against `pastSigma ℱ t`: if `X : Ω → α` is `pastSigma ℱ t`-
measurable, `φ (x, ξ t ·)` is integrable for every `x`, and `ω ↦ ∫ ω', ‖φ (X ω, ξ t ω')‖ ∂μ` is
integrable, then `ω ↦ φ (X ω, ξ t ω)` is integrable. -/
theorem StochasticBatchProcess.integrable_comp_past
    {E : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ)
    {α : Type*} {mα : MeasurableSpace α} {X : Ω → α} (t : ℕ)
    (hX : Measurable[pastSigma ℱ t] X)
    {φ : α × (Fin (b t) → Ξ) → E} (hφ : StronglyMeasurable φ)
    (hint_y : ∀ x : α, Integrable (fun ω' ↦ φ (x, ξ t ω')) μ)
    (hint_x : Integrable (fun ω ↦ ∫ ω', ‖φ (X ω, ξ t ω')‖ ∂μ) μ) :
    Integrable (fun ω ↦ φ (X ω, ξ t ω)) μ := by
  have hprob := hP.isProb
  have hX' : Measurable X := hX.mono (pastSigma_le ℱ t) le_rfl
  have hξ : Measurable (ξ t) := hP.measurable_xi_amb t
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX'.aemeasurable).mpr hprob
  have : IsProbabilityMeasure (μ.map (ξ t)) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr hprob
  have hprod : μ.map (fun ω ↦ (X ω, ξ t ω)) = (μ.map X).prod (μ.map (ξ t)) := by
    simpa only [Measure.restrict_univ] using
      TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep (pastSigma_le ℱ t) hX hξ
        (hP.xi_indep_pastSigma t) MeasurableSet.univ
  have hprod_int : Integrable φ ((μ.map X).prod (μ.map (ξ t))) := by
    rw [integrable_prod_iff hφ.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · have hsm : StronglyMeasurable (fun y : Fin (b t) → Ξ ↦ φ (x, y)) :=
        hφ.comp_measurable (measurable_const.prodMk measurable_id)
      exact (integrable_map_measure hsm.aestronglyMeasurable hξ.aemeasurable).2 (hint_y x)
    · let ψ : α → ℝ := fun x ↦ ∫ y, ‖φ (x, y)‖ ∂(μ.map (ξ t))
      have hψ_sm : StronglyMeasurable ψ := hφ.norm.integral_prod_right'
      have hψ_eq : (fun ω ↦ ψ (X ω)) = fun ω ↦ ∫ ω', ‖φ (X ω, ξ t ω')‖ ∂μ := by
        ext ω
        have hsm : StronglyMeasurable (fun y : Fin (b t) → Ξ ↦ ‖φ (X ω, y)‖) :=
          hφ.norm.comp_measurable (measurable_const.prodMk measurable_id)
        exact integral_map hξ.aemeasurable hsm.aestronglyMeasurable
      refine (integrable_map_measure hψ_sm.aestronglyMeasurable hX'.aemeasurable).2 ?_
      change Integrable (fun ω ↦ ψ (X ω)) μ
      rwa [hψ_eq]
  rw [← hprod] at hprod_int
  exact (integrable_map_measure hφ.aestronglyMeasurable (hX'.prodMk hξ).aemeasurable).1 hprod_int

/-- **Assumption 3.1**: local convexity of `f` on a closed ball
`Metric.closedBall WStar B` (`B > 0`) containing the iterates `W t` from index `t₂` onward (A3),
together with nonnegativity of
`C₄ := sInf {x | ∃ t ≥ t₂, x = ∫ ω, f (W t₂ ω) ∂μ - ∫ ω, f (W t ω) ∂μ}` (A4). -/
structure LocalConvexDescentAssumption {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (f : Matrix m n ℝ → ℝ) (W : ℕ → Ω → Matrix m n ℝ) (t₂ : ℕ) : Prop where
  /-- Local convexity on a closed ball `Metric.closedBall WStar B` (`B > 0`) containing `W t`
  almost surely for all `t ≥ t₂` (Assumption 3.1(A3)). -/
  local_convex : ∃ (WStar : Matrix m n ℝ) (B : ℝ), 0 < B ∧
    ConvexOn ℝ (Metric.closedBall WStar B) f ∧
    ∀ t : ℕ, t₂ ≤ t → ∀ᵐ ω ∂μ, W t ω ∈ Metric.closedBall WStar B
  /-- Boundedness below of the expected difference set
  `{E[f(W_{t₂})] - E[f(W_t)] | t ≥ t₂}`. -/
  diff_bddBelow : BddBelow
    {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧ x = (∫ ω, f (W t₂ ω) ∂μ) - (∫ ω, f (W t ω) ∂μ)}
  /-- Nonnegativity of `C₄ := sInf {E[f(W_{t₂})] - E[f(W_t)] | t ≥ t₂}` (Assumption 3.1(A4)). -/
  inf_diff_nonneg : 0 ≤ sInf
    {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧ x = (∫ ω, f (W t₂ ω) ∂μ) - (∫ ω, f (W t ω) ∂μ)}

/-- Under `LocalConvexDescentAssumption` (A4), the infimum `C₄` is forced to equal `0` because
`t = t₂` contributes `0` to the difference set. -/
theorem LocalConvexDescentAssumption.c4_eq_zero {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : Matrix m n ℝ → ℝ} {W : ℕ → Ω → Matrix m n ℝ} {t₂ : ℕ}
    (hL : LocalConvexDescentAssumption μ f W t₂) :
    sInf {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧ x = (∫ ω, f (W t₂ ω) ∂μ) - (∫ ω, f (W t ω) ∂μ)} = 0 := by
  have hle : sInf {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧ x = (∫ ω, f (W t₂ ω) ∂μ) - (∫ ω, f (W t ω) ∂μ)} ≤
      0 :=
    csInf_le hL.diff_bddBelow ⟨t₂, le_rfl, (sub_self _).symm⟩
  exact le_antisymm hle hL.inf_diff_nonneg

/-- Almost-everywhere convexity lower bound `erm f (W t ω) + ⟪ermGrad grad (W t ω), W (t + 1) ω -
W t ω⟫_ℝ ≤ erm f (W (t + 1) ω)` for all `t ≥ t₂` under `HolderErmAssumption` and
`LocalConvexDescentAssumption`. -/
theorem LocalConvexDescentAssumption.ae_erm_succ_ge {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {W : ℕ → Ω → Matrix m n ℝ} {t₂ : ℕ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hL : LocalConvexDescentAssumption μ (erm f) W t₂) {t : ℕ} (ht : t₂ ≤ t) :
    ∀ᵐ ω ∂μ, erm f (W t ω) + ⟪ermGrad grad (W t ω), W (t + 1) ω - W t ω⟫_ℝ ≤
      erm f (W (t + 1) ω) := by
  obtain ⟨_, _, _, hconv, hmem⟩ := hL.local_convex
  filter_upwards [hmem t ht, hmem (t + 1) (ht.trans (Nat.le_succ t))] with ω hWt hWt1
  exact hA.inner_grad_sub_le_of_convexOn hconv hWt1 hWt

end StochasticProcess

/-! ### Shifted past filtration and deterministic `liminf` subsequence extraction -/

section PastFiltrationAndLiminf

/-- Shifted filtration `0 ↦ ⊥, t + 1 ↦ ℱ t` generated by `pastSigma ℱ`, making the pre-sample
iterates `W t` adapted at index `t`. -/
def pastFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) :
    Filtration ℕ mΩ where
  seq := pastSigma ℱ
  mono' := monotone_nat_of_le_succ fun t ↦ by
    cases t with
    | zero => exact bot_le
    | succ s => exact ℱ.mono (Nat.le_succ s)
  le' := pastSigma_le ℱ

/-- Evaluation of `pastFiltration ℱ` at step `t`. -/
@[simp]
theorem pastFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (t : ℕ) : (pastFiltration ℱ) t = pastSigma ℱ t :=
  rfl

private theorem exists_index_lt_of_summable_mul {η u : ℕ → ℝ}
    (hη : ∀ t : ℕ, 0 < η t) (hnot_sum : ¬ Summable η)
    (hsum : Summable (fun t ↦ η t * u t)) :
    ∀ ε > 0, ∀ M : ℕ, ∃ t ≥ M, u t < ε := by
  intro ε hε M
  by_contra! hge
  have hshift_sum : Summable (fun k ↦ η (k + M) * u (k + M)) :=
    (summable_nat_add_iff M).mpr hsum
  have hη_shift : Summable (fun k ↦ η (k + M)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ (hη (k + M)).le) (fun k ↦ ?_)
      (hshift_sum.mul_left ε⁻¹)
    have huk : ε ≤ u (k + M) := hge (k + M) (Nat.le_add_left M k)
    have hmul := mul_le_mul_of_nonneg_left huk (hη (k + M)).le
    calc η (k + M) = ε⁻¹ * (η (k + M) * ε) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * (η (k + M) * u (k + M)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hε.le)
  exact hnot_sum ((summable_nat_add_iff M).mp hη_shift)

private def vanishingScalarSubseq {η u : ℕ → ℝ}
    (hη : ∀ t : ℕ, 0 < η t) (hnot_sum : ¬ Summable η)
    (hsum : Summable (fun t ↦ η t * u t)) : ℕ → ℕ
  | 0 => (exists_index_lt_of_summable_mul hη hnot_sum hsum 1 zero_lt_one 0).choose
  | k + 1 =>
      (exists_index_lt_of_summable_mul hη hnot_sum hsum (1 / ((k + 2 : ℕ) : ℝ))
        (by positivity) (vanishingScalarSubseq hη hnot_sum hsum k + 1)).choose

private theorem liminf_zero_of_inf_and_subseq {u : ℕ → ℝ} (hu : ∀ t : ℕ, 0 ≤ u t)
    (hinf : ∀ ε > 0, ∀ M : ℕ, ∃ t ≥ M, u t < ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hu_tendsto : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 0)) :
    Filter.liminf (fun t ↦ ENNReal.ofReal (u t)) atTop = 0 ∧
      Filter.IsCoboundedUnder (· ≥ ·) atTop u ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop u ∧
      Filter.liminf u atTop = 0 := by
  have hennreal_liminf : Filter.liminf (fun t ↦ ENNReal.ofReal (u t)) atTop = 0 := by
    have hsub : Tendsto (fun k ↦ ENNReal.ofReal (u (φ k))) atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hu_tendsto
      rwa [ENNReal.ofReal_zero] at hc
    have hle : Filter.liminf (fun t ↦ ENNReal.ofReal (u t)) atTop ≤
        Filter.liminf (fun k ↦ ENNReal.ofReal (u (φ k))) atTop :=
      Filter.liminf_le_liminf_of_le hφ.tendsto_atTop
    rw [hsub.liminf_eq] at hle
    exact le_bot_iff.mp hle
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall hu)⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop u := by
    refine ⟨1, fun a ha ↦ ?_⟩
    rw [Filter.eventually_map, Filter.eventually_atTop] at ha
    obtain ⟨M, hM⟩ := ha
    obtain ⟨t, htM, ht1⟩ := hinf 1 zero_lt_one M
    exact (hM t htM).trans ht1.le
  have hreal_liminf : Filter.liminf u atTop = 0 := by
    have hge0 : 0 ≤ Filter.liminf u atTop :=
      le_liminf_of_le hcobdd (Eventually.of_forall hu)
    have hle0 : Filter.liminf u atTop ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      refine liminf_le_of_frequently_le ?_ hbdd
      rw [Filter.frequently_atTop]
      intro M
      obtain ⟨t, htM, htε⟩ := hinf ε hε M
      exact ⟨t, htM, htε.le⟩
    exact le_antisymm hle0 hge0
  exact ⟨hennreal_liminf, hcobdd, hbdd, hreal_liminf⟩

/-- If `η t > 0` for all `t`, `¬ Summable η`, `0 ≤ u t` for all `t`, and `∑ η t * u t` converges,
then `liminf u = 0` (both in `ℝ≥0∞` and coboundedness-guarded `ℝ`) and `u` admits a strictly
monotone subsequence converging to `0`. -/
theorem liminf_and_subseq_zero_of_summable_mul {η u : ℕ → ℝ}
    (hη : ∀ t : ℕ, 0 < η t) (hnot_sum : ¬ Summable η) (hu : ∀ t : ℕ, 0 ≤ u t)
    (hsum : Summable (fun t ↦ η t * u t)) :
    Filter.liminf (fun t ↦ ENNReal.ofReal (u t)) atTop = 0 ∧
      (Filter.IsCoboundedUnder (· ≥ ·) atTop u ∧
        Filter.IsBoundedUnder (· ≥ ·) atTop u ∧
        Filter.liminf u atTop = 0) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ u (φ k)) atTop (𝓝 0)) := by
  have hinf := exists_index_lt_of_summable_mul hη hnot_sum hsum
  let φ : ℕ → ℕ := vanishingScalarSubseq hη hnot_sum hsum
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le
        (hinf (1 / ((k + 2 : ℕ) : ℝ)) (by positivity)
          (vanishingScalarSubseq hη hnot_sum hsum k + 1) |>.choose_spec.1)
  have hφ_bound : ∀ k : ℕ, u (φ k) ≤ 1 / ((k + 1 : ℕ) : ℝ) := fun k ↦ by
    cases k with
    | zero =>
      have h0 := (hinf 1 zero_lt_one 0).choose_spec.2.le
      simpa only [φ, vanishingScalarSubseq, Nat.zero_add, Nat.cast_one, div_one] using h0
    | succ k =>
      exact (hinf (1 / ((k + 2 : ℕ) : ℝ)) (by positivity)
        (vanishingScalarSubseq hη hnot_sum hsum k + 1)).choose_spec.2.le
  have hharm : Tendsto (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact h.congr fun k ↦ by push_cast; rfl
  have hu_tendsto : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hharm
      (fun k ↦ hu (φ k)) hφ_bound
  obtain ⟨h1, h2, h3, h4⟩ := liminf_zero_of_inf_and_subseq hu hinf hφ_strict hu_tendsto
  exact ⟨h1, ⟨h2, h3, h4⟩, ⟨φ, hφ_strict, hu_tendsto⟩⟩

/-- Vector specialization of `liminf_and_subseq_zero_of_summable_mul` when
`Summable (fun t ↦ η t * ‖X t‖)`. -/
theorem liminf_and_subseq_norm_zero_of_summable_mul {E : Type*} [NormedAddCommGroup E]
    {η : ℕ → ℝ} {X : ℕ → E} (hη : ∀ t : ℕ, 0 < η t) (hnot_sum : ¬ Summable η)
    (hsum : Summable (fun t ↦ η t * ‖X t‖)) :
    Filter.liminf (fun t ↦ ENNReal.ofReal ‖X t‖) atTop = 0 ∧
      (Filter.IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖X t‖) ∧
        Filter.IsBoundedUnder (· ≥ ·) atTop (fun t ↦ ‖X t‖) ∧
        Filter.liminf (fun t ↦ ‖X t‖) atTop = 0) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ X (φ k)) atTop (𝓝 0)) := by
  obtain ⟨h1, h2, ⟨φ, hφ, hnorm⟩⟩ :=
    liminf_and_subseq_zero_of_summable_mul hη hnot_sum (fun t ↦ norm_nonneg (X t)) hsum
  exact ⟨h1, h2, ⟨φ, hφ, tendsto_zero_iff_norm_tendsto_zero.mpr hnorm⟩⟩

/-- Vector specialization of `liminf_and_subseq_zero_of_summable_mul` when
`Summable (fun t ↦ η t * ‖X t‖ ^ 2)` (used for mini-batch SGD in Theorem 3.1). -/
theorem liminf_and_subseq_norm_zero_of_summable_mul_sq {E : Type*} [NormedAddCommGroup E]
    {η : ℕ → ℝ} {X : ℕ → E} (hη : ∀ t : ℕ, 0 < η t) (hnot_sum : ¬ Summable η)
    (hsum : Summable (fun t ↦ η t * ‖X t‖ ^ 2)) :
    Filter.liminf (fun t ↦ ENNReal.ofReal ‖X t‖) atTop = 0 ∧
      (Filter.IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖X t‖) ∧
        Filter.IsBoundedUnder (· ≥ ·) atTop (fun t ↦ ‖X t‖) ∧
        Filter.liminf (fun t ↦ ‖X t‖) atTop = 0) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ X (φ k)) atTop (𝓝 0)) := by
  have hinf_sq := exists_index_lt_of_summable_mul hη hnot_sum hsum
  have hinf_norm : ∀ ε > 0, ∀ M : ℕ, ∃ t ≥ M, ‖X t‖ < ε := fun ε hε M ↦ by
    obtain ⟨t, htM, hsq⟩ := hinf_sq (ε ^ 2) (sq_pos_of_pos hε) M
    refine ⟨t, htM, ?_⟩
    nlinarith [norm_nonneg (X t)]
  obtain ⟨_, _, ⟨φ, hφ, hsq_tend⟩⟩ :=
    liminf_and_subseq_zero_of_summable_mul hη hnot_sum (fun t ↦ sq_nonneg ‖X t‖) hsum
  have hnorm_tend : Tendsto (fun k ↦ ‖X (φ k)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (X (φ k)))
  obtain ⟨h1, h2, h3, h4⟩ :=
    liminf_zero_of_inf_and_subseq (fun t ↦ norm_nonneg (X t)) hinf_norm hφ hnorm_tend
  exact ⟨h1, ⟨h2, h3, h4⟩, ⟨φ, hφ, tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend⟩⟩

end PastFiltrationAndLiminf

end Papers.arxiv_2603_15059

end
