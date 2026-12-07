module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Bosca, Robert Ghrist, "Neural
   Networks as Local-to-Global Computations", arXiv:2603.14831,
   https://arxiv.org/abs/2603.14831v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cellular.GraphSheaf
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_14831.BatchProcessing
public import Papers.arxiv_2603_14831.Defs
public import Papers.arxiv_2603_14831.JointTraining
public import Papers.arxiv_2603_14831.Regularization

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Structural Stagnation Bound, Batch Norm Decomposition, and `β`-Scaling Corollary

Formalizes Section 5.3 (`subsec:timescale`) structural stagnation and batch-size scaling analysis
of `arXiv:2603.14831`:

1. **Structural stagnation bound (`eq:structural-stagnation`)**: `structural_stagnation_bound`
   proves exponential decay `‖r t‖ ≤ ‖r 0‖ * exp (-(α * λ_eff) * t)` and total parameter
   displacement `‖P T - P 0‖ ≤ (β * B_ω * ‖r 0‖) / (α * λ_eff)` along joint trajectories under
   standard Lean axioms.
2. **Explicit `k = 0` non-vacuity witness**: `exists_structural_stagnation_witness` constructs an
   analytical `k = 0` trajectory with strictly positive `α = 2`, `β = 3`, `λ_eff = 9 / 5`,
   nonvanishing initial discrepancy, and nonconstant `P(T) ≠ P(0)` satisfying every hypothesis of
   `structural_stagnation_bound`.
3. **Batch Frobenius bounds and `β ~ 1 / M` scaling (`eq:beta-scaling`)**:
   `norm_sq_batchEmbedState_free`, `norm_batchEmbedState_le`, `sqrt_discord_parallelBatchSheaf_le`,
   `beta_scaling_corollary`, and `batch_structural_stagnation_bound` establish the exact `√M` growth
   of `B_ω` and `‖δ₀ ω̄₀‖` and the resulting `β * M` scaling on `M`-sample coupled dynamics.

## Source correspondence

- `main.tex` (`arXiv:2603.14831`):
  `\label{subsec:timescale}`,
  `\label{subsec:batch}`.

## Formalization Notes

None.
-/

public section

open CellularSheaf Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2603_14831

section StagnationCore

private lemma norm_sq_residual_eq_two_mul_energy {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    ‖(neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState widths xIn yTarget ω)‖ ^ 2 =
      2 * jointTrainingEnergy xIn yTarget σ ω P := by
  have hd := Sheaf.discord_def (neuralSheaf P.toReLUNetwork σ LinearMap.id)
    (reducedEmbedState widths xIn yTarget ω)
  rw [jointTrainingEnergy_def, hd]; ring

private lemma ode_stagnation_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {e : ℝ → ℝ} {P : ℝ → E} {P' : ℝ → E} {α β lamEff T B r₀ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hlam : 0 < lamEff) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (he₀ : e 0 ≤ r₀ ^ 2) (hr₀ : 0 ≤ r₀)
    (he_deriv : ∀ t ∈ Set.Icc 0 T, ∃ e', HasDerivAt e e' t ∧ e' ≤ -(2 * α * lamEff) * e t)
    (hP_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt P (P' t) t)
    (hP_cont : ContinuousOn P' (Set.Icc 0 T))
    (hP_bound : ∀ t ∈ Set.Icc 0 T, ‖P' t‖ ≤ β * B * Real.sqrt (e t)) :
    (∀ t ∈ Set.Icc 0 T, Real.sqrt (e t) ≤ r₀ * Real.exp (-(α * lamEff) * t)) ∧
      ‖P T - P 0‖ ≤ (β * B * r₀) / (α * lamEff) := by
  let γ : ℝ := 2 * α * lamEff
  have hγ : 0 < γ := by positivity
  let g : ℝ → ℝ := fun t ↦ e t * Real.exp (γ * t)
  have hg_deriv : ∀ t ∈ Set.Icc 0 T, ∃ g', HasDerivAt g g' t ∧ g' ≤ 0 := by
    intro t ht
    obtain ⟨e', he', hele⟩ := he_deriv t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (γ * s)) (γ * Real.exp (γ * t)) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ γ * s) γ t := by
        simpa using (hasDerivAt_id t).const_mul γ
      simpa [mul_comm] using hm.exp
    refine ⟨e' * Real.exp (γ * t) + e t * (γ * Real.exp (γ * t)), he'.mul hexp, ?_⟩
    have hnonpos : e' + γ * e t ≤ 0 := by dsimp [γ]; linarith
    calc e' * Real.exp (γ * t) + e t * (γ * Real.exp (γ * t))
        = (e' + γ * e t) * Real.exp (γ * t) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnonpos (Real.exp_pos _).le
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := fun t ht ↦
    (hg_deriv t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hg_antitone : AntitoneOn g (Set.Icc 0 T) := by
    let g' : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc 0 T then (hg_deriv t ht).choose else 0
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc 0 T) hg_cont ?_ ?_
    · intro t ht
      have hmem : t ∈ Set.Icc 0 T := interior_subset ht
      have h_eq : g' t = (hg_deriv t hmem).choose := by dsimp only [g']; split_ifs; rfl
      rw [h_eq]
      exact (hg_deriv t hmem).choose_spec.1.hasDerivWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc 0 T := interior_subset ht
      have h_eq : g' t = (hg_deriv t hmem).choose := by dsimp only [g']; split_ifs; rfl
      rw [h_eq]
      exact (hg_deriv t hmem).choose_spec.2
  have hsqrt_le : ∀ t ∈ Set.Icc 0 T, Real.sqrt (e t) ≤ r₀ * Real.exp (-(α * lamEff) * t) := by
    intro t ht
    have hgt : g t ≤ g 0 := hg_antitone (left_mem_Icc.mpr hT) ht ht.1
    have hg0 : g 0 ≤ r₀ ^ 2 := by simpa [g] using he₀
    have het : e t ≤ r₀ ^ 2 * Real.exp (-(γ * t)) := by
      calc e t = g t * Real.exp (-(γ * t)) := by simp [g, Real.exp_neg]
        _ ≤ g 0 * Real.exp (-(γ * t)) := mul_le_mul_of_nonneg_right hgt (Real.exp_pos _).le
        _ ≤ r₀ ^ 2 * Real.exp (-(γ * t)) := mul_le_mul_of_nonneg_right hg0 (Real.exp_pos _).le
    have hsq : e t ≤ (r₀ * Real.exp (-(α * lamEff) * t)) ^ 2 := by
      refine het.trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; dsimp [γ]; ring
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hr₀ (Real.exp_pos _).le, hsq⟩
  refine ⟨hsqrt_le, ?_⟩
  have hint : IntervalIntegrable P' volume 0 T := hP_cont.intervalIntegrable_of_Icc hT
  have hftc : ∫ t in (0 : ℝ)..T, P' t = P T - P 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hP_deriv t (by simpa [Set.uIcc_of_le hT] using ht)) hint
  have hnorm_le : ‖P T - P 0‖ ≤ ∫ t in (0 : ℝ)..T, ‖P' t‖ := by
    rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm hT
  let c : ℝ := α * lamEff
  have hc : 0 < c := mul_pos hα hlam
  let M : ℝ := β * B * r₀
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hβ hB) hr₀
  have hcont_norm : IntervalIntegrable (fun t ↦ ‖P' t‖) volume 0 T :=
    (continuous_norm.comp_continuousOn hP_cont).intervalIntegrable_of_Icc hT
  have hcont_rhs : IntervalIntegrable (fun t ↦ M * Real.exp (-c * t)) volume 0 T :=
    (Continuous.intervalIntegrable (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))) 0 T
  have hmono : ∫ t in (0 : ℝ)..T, ‖P' t‖ ≤ ∫ t in (0 : ℝ)..T, M * Real.exp (-c * t) := by
    refine intervalIntegral.integral_mono_on hT hcont_norm hcont_rhs fun t ht ↦ ?_
    calc ‖P' t‖ ≤ β * B * Real.sqrt (e t) := hP_bound t ht
      _ ≤ β * B * (r₀ * Real.exp (-c * t)) :=
          mul_le_mul_of_nonneg_left (hsqrt_le t ht) (mul_nonneg hβ hB)
      _ = M * Real.exp (-c * t) := by dsimp [M]; ring
  have hexp_int : ∫ t in (0 : ℝ)..T, Real.exp (-c * t) = (1 - Real.exp (-c * T)) / c := by
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s ↦ -(Real.exp (-c * s) / c)) (Real.exp (-c * t)) t := fun t _ ↦ by
      have hm : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      have he : HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := hm.exp
      have hdiv : HasDerivAt (fun s ↦ -(Real.exp (-c * s) / c))
          (-(Real.exp (-c * t) * (-c) / c)) t := (he.div_const c).neg
      exact hdiv.congr_deriv (by field_simp [hc.ne'])
    have hint_e : IntervalIntegrable (fun t ↦ Real.exp (-c * t)) volume 0 T :=
      (Continuous.intervalIntegrable (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))) 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_e]
    simp [sub_div]; ring
  calc ‖P T - P 0‖ ≤ ∫ t in (0 : ℝ)..T, ‖P' t‖ := hnorm_le
    _ ≤ ∫ t in (0 : ℝ)..T, M * Real.exp (-c * t) := hmono
    _ = M * ∫ t in (0 : ℝ)..T, Real.exp (-c * t) := intervalIntegral.integral_const_mul _ _
    _ = M * ((1 - Real.exp (-c * T)) / c) := by rw [hexp_int]
    _ ≤ M * (1 / c) := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-c * T)]) hc.le
    _ = (β * B * r₀) / (α * lamEff) := by dsimp [M, c]; ring

private lemma continuous_piLp_of_apply {α ι : Type*} [TopologicalSpace α]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] {f : α → PiLp 2 β}
    (hf : ∀ i, Continuous fun a ↦ f a i) : Continuous f :=
  (PiLp.continuous_toLp 2 β).comp (continuous_pi hf)

private lemma norm_sq_trainableParams {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (X : TrainableParams widths) : ‖X‖ ^ 2 = inner ℝ X X := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]; rfl

private lemma inner_smul_right_trainableParams {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (s : ℝ) (G P : TrainableParams widths) :
    inner ℝ G (s • P) = s * inner ℝ G P := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [PiLp.smul_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.ofLp_smul,
    Prod.smul_fst, Prod.smul_snd, mul_add]
  congr 1
  · rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
  · exact real_inner_smul_right (G ℓ).ofLp.2 (P ℓ).ofLp.2 s

private lemma continuous_outerProd {ι κ : Type*} :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ outerProd p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ outerProd p.1 p.2 i j) =
      fun p ↦ p.1.ofLp i * p.2.ofLp j := funext fun p ↦ outerProd_apply p.1 p.2 i j
  rw [heq]
  exact ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j).comp continuous_snd)

private lemma continuous_trainableDeltaGrad {k : ℕ} {widths : Fin (k + 2) → ℕ} :
    Continuous (fun p : ZeroCochain (vertexStalk widths) × OneCochain (edgeStalk widths) ↦
      trainableDeltaGrad p.1 p.2) := by
  refine continuous_piLp_of_apply fun ℓ ↦ ?_
  induction ℓ using Fin.cases with
  | zero =>
      have h0 : (fun p : ZeroCochain (vertexStalk widths) × OneCochain (edgeStalk widths) ↦
          trainableDeltaGrad p.1 p.2 0) =
          fun p ↦ projTrainableWeightBias (outerProd (-p.2 (.ew 0)) (p.1 .vx)) :=
        funext fun p ↦ trainableDeltaGrad_zero p.1 p.2
      rw [h0]
      exact (projTrainableWeightBias.continuous).comp
        ((continuous_outerProd (ι := Fin (widths 1)) (κ := Fin (widths 0) ⊕ Fin (widths 1))).comp
          (((PiLp.continuous_apply 2 (fun e : NeuralEdge k ↦ edgeStalk widths e)
              (.ew 0)).comp continuous_snd).neg.prodMk
            ((PiLp.continuous_apply 2 (fun v : NeuralVertex k ↦ vertexStalk widths v) .vx).comp
              continuous_fst)))
  | succ j =>
      have hj : (fun p : ZeroCochain (vertexStalk widths) × OneCochain (edgeStalk widths) ↦
          trainableDeltaGrad p.1 p.2 j.succ) =
          fun p ↦ projTrainableWeightBias (outerProd (-p.2 (.ew j.succ)) (p.1 (.va j))) :=
        funext fun p ↦ trainableDeltaGrad_succ p.1 p.2 j
      rw [hj]
      exact (projTrainableWeightBias.continuous).comp
        ((continuous_outerProd (ι := Fin (widths j.succ.succ))
            (κ := Fin (widths j.castSucc.succ) ⊕ Fin (widths j.succ.succ))).comp
          (((PiLp.continuous_apply 2 (fun e : NeuralEdge k ↦ edgeStalk widths e)
              (.ew j.succ)).comp continuous_snd).neg.prodMk
            ((PiLp.continuous_apply 2 (fun v : NeuralVertex k ↦ vertexStalk widths v)
              (.va j)).comp continuous_fst)))

private lemma continuousOn_add_normed {α E : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup E] {f g : α → E} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ f t + g t) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hf hg ⊢
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun x ↦ ‖f x.1 - f a.1‖ + ‖g x.1 - g a.1‖) (𝓝 a) (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hf.continuousAt (x := a)).tendsto
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (hg.continuousAt (x := a)).tendsto
    simpa using h1.add h2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hsum
  calc ‖(f x.1 + g x.1) - (f a.1 + g a.1)‖
      = ‖(f x.1 - f a.1) + (g x.1 - g a.1)‖ := by congr 1; abel
    _ ≤ ‖f x.1 - f a.1‖ + ‖g x.1 - g a.1‖ := norm_add_le _ _

private lemma continuousOn_smul_trainableParams {α : Type*} [TopologicalSpace α]
    {k : ℕ} {widths : Fin (k + 2) → ℕ} (c : ℝ) {f : α → TrainableParams widths} {s : Set α}
    (hf : ContinuousOn f s) : ContinuousOn (fun t ↦ c • f t) s := by
  have : ContinuousSMul ℝ (TrainableParams widths) := instContinuousSMulTrainableParams widths
  exact (continuousOn_const (c := c)).smul hf

private lemma continuousOn_sum_normed {α ι E : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup E] [Fintype ι] (f : ι → α → E) (s : Set α)
    (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun t ↦ ∑ i : ι, f i t) s := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) (by simp [continuousOn_const])
    fun i S hi ih ↦ ?_
  simpa only [Finset.sum_insert hi] using continuousOn_add_normed (hf i) ih

/-- **Structural stagnation bound (`eq:structural-stagnation`)**: for any joint gradient-flow
trajectory `(ω(t), P(t))` on `[0, T]` with `0 < α`, `0 ≤ β`, `0 < λ_eff`, cochain norm bound
`‖reducedEmbedState xIn yTarget (ω t)‖ ≤ B_ω`, and projected-dissipation PL condition
`λ_eff ‖r t‖² ≤ ‖∇_ω Ψ(ω t, P t)‖²`, the discrepancy decays exponentially as
`‖r t‖ ≤ ‖r 0‖ exp(-α λ_eff t)` and the trainable parameter displacement satisfies
`‖P T - P 0‖ ≤ (β B_ω ‖r 0‖) / (α λ_eff)`. -/
theorem structural_stagnation_bound {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) {α β lamEff T Bω : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hlam : 0 < lamEff) (hT : 0 ≤ T)
    (ω : ℝ → ReducedFreeCoords widths) (P : ℝ → TrainableParams widths)
    (hω_flow : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt ω (-α • extractReducedFreeCoords widths
        ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian
          (reducedEmbedState widths xIn yTarget (ω t)))) t)
    (hP_flow : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt P (-β • trainableDeltaGrad (reducedEmbedState widths xIn yTarget (ω t))
        ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState widths xIn yTarget (ω t)))) t)
    (hBω : ∀ t ∈ Set.Icc 0 T, ‖reducedEmbedState widths xIn yTarget (ω t)‖ ≤ Bω)
    (hPL : ∀ t ∈ Set.Icc 0 T,
      lamEff * ‖(neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState widths xIn yTarget (ω t))‖ ^ 2 ≤
        ‖extractReducedFreeCoords widths
          ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian
            (reducedEmbedState widths xIn yTarget (ω t)))‖ ^ 2) :
    let r : ℝ → OneCochain (edgeStalk widths) := fun t ↦
      (neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState widths xIn yTarget (ω t))
    (∀ t ∈ Set.Icc 0 T, ‖r t‖ ≤ ‖r 0‖ * Real.exp (-(α * lamEff) * t)) ∧
      ‖P T - P 0‖ ≤ (β * Bω * ‖r 0‖) / (α * lamEff) := by
  intro r
  let x : ℝ → ZeroCochain (vertexStalk widths) := fun t ↦ reducedEmbedState widths xIn yTarget (ω t)
  let gω : ℝ → ReducedFreeCoords widths := fun t ↦
    extractReducedFreeCoords widths
      ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian (x t))
  let gP : ℝ → TrainableParams widths := fun t ↦ trainableDeltaGrad (x t) (r t)
  let e : ℝ → ℝ := fun t ↦ ‖r t‖ ^ 2
  have hB0 : 0 ≤ Bω := (norm_nonneg (x 0)).trans (hBω 0 (left_mem_Icc.mpr hT))
  have he_eq : e = fun t ↦ 2 * jointTrainingEnergy xIn yTarget σ (ω t) (P t) :=
    funext fun t ↦ norm_sq_residual_eq_two_mul_energy xIn yTarget σ (ω t) (P t)
  have he_deriv : ∀ t ∈ Set.Icc 0 T, ∃ e', HasDerivAt e e' t ∧ e' ≤ -(2 * α * lamEff) * e t := by
    intro t ht
    have hPsi := hasDerivAt_jointTrainingEnergy_comp xIn yTarget σ (hω_flow t ht) (hP_flow t ht)
    have hder : HasDerivAt e (2 * (inner ℝ (gω t) (-α • gω t) + inner ℝ (gP t) (-β • gP t))) t := by
      rw [he_eq]; exact hPsi.const_mul 2
    refine ⟨_, hder, ?_⟩
    rw [inner_smul_right, real_inner_self_eq_norm_sq,
      inner_smul_right_trainableParams, ← norm_sq_trainableParams]
    have hpl := hPL t ht
    have h1 : 0 ≤ β * ‖gP t‖ ^ 2 := mul_nonneg hβ (sq_nonneg _)
    have h2 : α * (lamEff * e t) ≤ α * ‖gω t‖ ^ 2 := mul_le_mul_of_nonneg_left hpl hα.le
    linarith
  have hω_cont : ContinuousOn ω (Set.Icc 0 T) := fun t ht ↦
    (hω_flow t ht).continuousAt.continuousWithinAt
  have hP_cont_traj : ContinuousOn P (Set.Icc 0 T) := fun t ht ↦
    (hP_flow t ht).continuousAt.continuousWithinAt
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := by
    have hx_eq : x = fun t ↦
        reducedBoundaryCochain widths xIn yTarget + reducedFreeInclude widths (ω t) :=
      funext fun t ↦ by ext v : 1; cases v <;> simp [x, ← extVec_add]
    rw [hx_eq]
    exact continuousOn_const.add ((reducedFreeInclude widths).continuous.comp_continuousOn hω_cont)
  have hr_cont : ContinuousOn r (Set.Icc 0 T) := by
    have hpair : ContinuousOn (fun t ↦ (ω t, P t)) (Set.Icc 0 T) := hω_cont.prodMk hP_cont_traj
    rw [continuousOn_iff_continuous_domRestrict] at hpair ⊢
    refine continuous_piLp_of_apply fun e' ↦ ?_
    exact (continuous_edgeResidual xIn yTarget σ e').comp hpair
  have hP'_cont : ContinuousOn (fun t ↦ -β • gP t) (Set.Icc 0 T) :=
    continuousOn_smul_trainableParams (-β)
      (continuous_trainableDeltaGrad.comp_continuousOn (hx_cont.prodMk hr_cont))
  have hcore := ode_stagnation_core (e := e) (r₀ := ‖r 0‖) hα hβ hlam hT hB0 le_rfl
    (norm_nonneg _) he_deriv hP_flow hP'_cont fun t ht ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hβ, Real.sqrt_sq (norm_nonneg _)]
      calc β * ‖gP t‖ ≤ β * (‖r t‖ * ‖x t‖) :=
            mul_le_mul_of_nonneg_left (norm_trainableDeltaGrad_le (x t) (r t)) hβ
        _ ≤ β * (‖r t‖ * Bω) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hBω t ht) (norm_nonneg _)) hβ
        _ = β * Bω * ‖r t‖ := by ring
  refine ⟨fun t ht ↦ ?_, hcore.2⟩
  simpa only [e, Real.sqrt_sq (norm_nonneg _)] using hcore.1 t ht

end StagnationCore

section StagnationWitness

private abbrev k0Widths : Fin 2 → ℕ := ![1, 1]

private noncomputable def mkK0Params (W : Matrix (Fin 1) (Fin 1) ℝ)
    (b : EuclideanSpace ℝ (Fin 1)) : TrainableParams k0Widths :=
  WithLp.toLp 2 fun ℓ ↦ match ℓ with | ⟨0, _⟩ => WithLp.toLp 2 (W, b)

@[simp] private lemma mkK0Params_zero (W : Matrix (Fin 1) (Fin 1) ℝ)
    (b : EuclideanSpace ℝ (Fin 1)) :
    mkK0Params W b 0 = WithLp.toLp 2 (W, b) := rfl

private noncomputable def mkK0Coords (z : EuclideanSpace ℝ (Fin 1)) :
    ReducedFreeCoords k0Widths :=
  mkReducedFreeCoords (fun ℓ ↦ match ℓ with | ⟨0, _⟩ => z) (fun ℓ ↦ Fin.elim0 ℓ)

@[simp] private lemma mkK0Coords_rw (z : EuclideanSpace ℝ (Fin 1)) :
    mkK0Coords z (.rw 0) = z := by
  simp only [mkK0Coords, mkReducedFreeCoords_rw]; rfl

private lemma hasDerivAt_exp_neg6 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-6 * s)) (-6 * Real.exp (-6 * t)) t := by
  have hm : HasDerivAt (fun s : ℝ ↦ -6 * s) (-6) t := by
    simpa using (hasDerivAt_id t).const_mul (-6 : ℝ)
  simpa [mul_comm] using hm.exp

private lemma hasDerivAt_constVec_mul_exp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-6 * s) • v) ((-6 * Real.exp (-6 * t)) • v) t :=
  (hasDerivAt_exp_neg6 t).smul_const v

private lemma laplacian_k0_apply (W : Matrix (Fin 1) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 1))
    (xIn yTarget z : EuclideanSpace ℝ (Fin 1)) (σ : ActPattern k0Widths) :
    let P : TrainableParams k0Widths := mkK0Params W b
    let ω : ReducedFreeCoords k0Widths := mkK0Coords z
    extractReducedFreeCoords k0Widths
        ((neuralSheaf P.toReLUNetwork σ LinearMap.id).laplacian
          (reducedEmbedState k0Widths xIn yTarget ω)) (.rw 0) =
      (2 : ℝ) • z - (WithLp.toLp 2 (W *ᵥ xIn.ofLp) + b + yTarget) := by
  intro P ω
  let N := P.toReLUNetwork
  let x := reducedEmbedState k0Widths xIn yTarget ω
  let δx : OneCochain (edgeStalk N.widths) := (neuralSheaf N σ LinearMap.id).coboundary x
  have hdelta_ew : (δx (.ew 0) : EuclideanSpace ℝ (Fin 1)) =
      z - (WithLp.toLp 2 (W *ᵥ xIn.ofLp) + b) := by
    refine (congrArg (fun c : ZeroCochain (vertexStalk k0Widths) ↦
      (((neuralSheaf N σ LinearMap.id).coboundary c) (.ew 0) : EuclideanSpace ℝ (Fin 1)))
      (reducedEmbedState_eq_embedState k0Widths xIn yTarget ω)).trans ?_
    refine (coboundary_neuralSheaf_embedState_ew_zero N σ LinearMap.id xIn
      (joinFreeCoords ω yTarget)).trans ?_
    refine congrArg₂ (· - ·) ((joinFreeCoords_ew ω yTarget 0).trans (mkK0Coords_rw z)) ?_
    exact congrArg₂ (· + ·) (congrArg (WithLp.toLp 2) (congrArg (· *ᵥ xIn.ofLp)
      (toReLUNetwork_weights P 0))) (toReLUNetwork_biases P 0)
  have hdelta_ey : (δx .ey : EuclideanSpace ℝ (Fin 1)) = yTarget - z := by
    refine (congrArg (fun c : ZeroCochain (vertexStalk k0Widths) ↦
      (((neuralSheaf N σ LinearMap.id).coboundary c) .ey : EuclideanSpace ℝ (Fin 1)))
      (reducedEmbedState_eq_embedState k0Widths xIn yTarget ω)).trans ?_
    refine (coboundary_neuralSheaf_embedState_ey N σ LinearMap.id xIn
      (joinFreeCoords ω yTarget)).trans ?_
    exact congrArg₂ (· - ·) (joinFreeCoords_ey ω yTarget)
      ((LinearMap.id_apply _).trans
        ((joinFreeCoords_ew ω yTarget (Fin.last 0)).trans (mkK0Coords_rw z)))
  have hlap := (neuralSheaf N σ LinearMap.id).laplacian_apply_of_isLoopless
    (neuralGraph_isLoopless 0) x (.vz 0)
  have hfil : Finset.univ.filter (fun e : NeuralEdge 0 ↦
      (neuralGraph 0).tgt e = .vz 0 ∨ (neuralGraph 0).src e = .vz 0) = {.ew 0, .ey} := by
    ext e; cases e with
    | ew ℓ => fin_cases ℓ; simp
    | ea ℓ => exact Fin.elim0 ℓ
    | ey => simp
  have htgt : (neuralGraph 0).tgt (.ew 0) = .vz 0 := rfl
  have hsrc : (neuralGraph 0).tgt .ey ≠ .vz 0 := by simp
  have htgtMap : ((neuralSheaf N σ LinearMap.id).tgtIncMap (.vz 0) (.ew 0)).adjoint =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    have h1 : (neuralSheaf N σ LinearMap.id).tgtIncMap ((neuralGraph 0).tgt (.ew 0)) (.ew 0) =
        ((neuralSheaf N σ LinearMap.id).tgtMap (.ew 0)).toContinuousLinearMap :=
      Sheaf.tgtIncMap_tgt _ _
    have h2 : (neuralSheaf N σ LinearMap.id).tgtMap (.ew 0) = LinearMap.id :=
      neuralSheaf_ew_tgtMap N σ LinearMap.id 0
    change ((neuralSheaf N σ LinearMap.id).tgtIncMap ((neuralGraph 0).tgt (.ew 0)) (.ew 0)).adjoint
      = _
    rw [h1, h2]
    exact ContinuousLinearMap.adjoint_id
  have hsrcMap : ((neuralSheaf N σ LinearMap.id).srcIncMap (.vz 0) .ey).adjoint =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    have h1 : (neuralSheaf N σ LinearMap.id).srcIncMap ((neuralGraph 0).src .ey) .ey =
        ((neuralSheaf N σ LinearMap.id).srcMap .ey).toContinuousLinearMap :=
      Sheaf.srcIncMap_src _ _
    have h2 : (neuralSheaf N σ LinearMap.id).srcMap .ey = LinearMap.id :=
      neuralSheaf_ey_srcMap N σ LinearMap.id
    change ((neuralSheaf N σ LinearMap.id).srcIncMap ((neuralGraph 0).src .ey) .ey).adjoint = _
    rw [h1, h2]
    exact ContinuousLinearMap.adjoint_id
  refine (extractReducedFreeCoords_rw k0Widths _ 0).trans ?_
  rw [hlap, hfil, Finset.sum_pair (by intro h; cases h)]
  simp only [htgt, hsrc, ↓reduceIte, htgtMap, hsrcMap]
  have hterm1 : ((neuralSheaf N σ LinearMap.id).tgtIncMap (.vz 0) (.ew 0) (x (.vz 0)) -
      (neuralSheaf N σ LinearMap.id).srcMap (.ew 0) (x ((neuralGraph 0).src (.ew 0))) :
      EuclideanSpace ℝ (Fin 1)) = (δx (.ew 0) : EuclideanSpace ℝ (Fin 1)) := by
    change (neuralSheaf N σ LinearMap.id).tgtIncMap ((neuralGraph 0).tgt (.ew 0)) (.ew 0)
        (x ((neuralGraph 0).tgt (.ew 0))) - _ = _
    rw [Sheaf.tgtIncMap_tgt]; exact (Sheaf.coboundary_apply _ _ _).symm
  have hterm2 : ((neuralSheaf N σ LinearMap.id).srcIncMap (.vz 0) .ey (x (.vz 0)) -
      (neuralSheaf N σ LinearMap.id).tgtMap .ey (x ((neuralGraph 0).tgt .ey)) :
      EuclideanSpace ℝ (Fin 1)) = -(δx .ey : EuclideanSpace ℝ (Fin 1)) := by
    change (neuralSheaf N σ LinearMap.id).srcIncMap ((neuralGraph 0).src .ey) .ey
        (x ((neuralGraph 0).src .ey)) - _ = _
    rw [Sheaf.srcIncMap_src]
    have hcb : (δx .ey : EuclideanSpace ℝ (Fin 1)) =
        (neuralSheaf N σ LinearMap.id).tgtMap .ey (x ((neuralGraph 0).tgt .ey)) -
        (neuralSheaf N σ LinearMap.id).srcMap .ey (x ((neuralGraph 0).src .ey)) :=
      Sheaf.coboundary_apply _ _ _
    rw [hcb]
    simp only [LinearMap.coe_toContinuousLinearMap']
    abel
  rw [hterm1, hterm2, hdelta_ew, hdelta_ey]
  ext i
  change (z.ofLp i - ((WithLp.toLp 2 (W *ᵥ xIn.ofLp)).ofLp i + b.ofLp i)) +
      -(yTarget.ofLp i - z.ofLp i) =
    2 * z.ofLp i - ((WithLp.toLp 2 (W *ᵥ xIn.ofLp)).ofLp i + b.ofLp i + yTarget.ofLp i)
  ring

/-- **Non-vacuity witness for `structural_stagnation_bound`**: an explicit `k = 0` trajectory on
`widths = ![1, 1]` with `α = 2`, `β = 3`, `λ_eff = 9 / 5`, `T = 1`, `B_ω = 2`, nonvanishing initial
residual `‖r 0‖² = 5`, and genuine parameter displacement `P 1 ≠ P 0`, satisfying every hypothesis
and conclusion of `structural_stagnation_bound` under standard Lean axioms. -/
theorem exists_structural_stagnation_witness :
    ∃ (widths : Fin 2 → ℕ)
      (xIn : EuclideanSpace ℝ (Fin (widths 0)))
      (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last 1))))
      (σ : ActPattern widths) (α β lamEff T Bω : ℝ)
      (ω : ℝ → ReducedFreeCoords widths) (P : ℝ → TrainableParams widths),
      0 < α ∧ 0 < β ∧ 0 < lamEff ∧ 0 < T ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivAt ω (-α • extractReducedFreeCoords widths
          ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian
            (reducedEmbedState widths xIn yTarget (ω t)))) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivAt P (-β • trainableDeltaGrad (reducedEmbedState widths xIn yTarget (ω t))
          ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget (ω t)))) t) ∧
      (∀ t ∈ Set.Icc 0 T, ‖reducedEmbedState widths xIn yTarget (ω t)‖ ≤ Bω) ∧
      (∀ t ∈ Set.Icc 0 T,
        lamEff * ‖(neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget (ω t))‖ ^ 2 ≤
          ‖extractReducedFreeCoords widths
            ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian
              (reducedEmbedState widths xIn yTarget (ω t)))‖ ^ 2) ∧
      (0 < ‖(neuralSheaf (P 0).toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState widths xIn yTarget (ω 0))‖ ∧
        P T ≠ P 0) ∧
      (∀ t ∈ Set.Icc 0 T,
        ‖(neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget (ω t))‖ ≤
          ‖(neuralSheaf (P 0).toReLUNetwork σ LinearMap.id).coboundary
              (reducedEmbedState widths xIn yTarget (ω 0))‖ *
            Real.exp (-(α * lamEff) * t)) ∧
      ‖P T - P 0‖ ≤
        (β * Bω * ‖(neuralSheaf (P 0).toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget (ω 0))‖) / (α * lamEff) := by
  let xIn : EuclideanSpace ℝ (Fin (k0Widths 0)) := 0
  let yTarget : EuclideanSpace ℝ (Fin (k0Widths (Fin.last 1))) := 0
  let σ : ActPattern k0Widths := fun ℓ ↦ Fin.elim0 ℓ
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let ω₀ : ReducedFreeCoords k0Widths := mkK0Coords e₁
  let P₀ : TrainableParams k0Widths := mkK0Params 0 (-e₁)
  let ω : ℝ → ReducedFreeCoords k0Widths := fun t ↦ Real.exp (-6 * t) • ω₀
  let P : ℝ → TrainableParams k0Widths := fun t ↦ Real.exp (-6 * t) • P₀
  have hω_eval : ∀ t, ((ω t) (.rw 0) : EuclideanSpace ℝ (Fin 1)) = Real.exp (-6 * t) • e₁ :=
    fun t ↦ by simp only [ω, ω₀, PiLp.smul_apply, mkK0Coords_rw]; rfl
  have hP_W : ∀ t, ((P t 0).ofLp.1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := fun t ↦ by
    change Real.exp (-6 * t) • (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0; simp
  have hP_b : ∀ t, ((P t 0).ofLp.2 : EuclideanSpace ℝ (Fin 1)) = -(Real.exp (-6 * t) • e₁) :=
    fun t ↦ by change Real.exp (-6 * t) • (-e₁) = _; simp [smul_neg]
  have hr_ew : ∀ t, (((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
      (reducedEmbedState k0Widths xIn yTarget (ω t))) (.ew 0) : EuclideanSpace ℝ (Fin 1)) =
      (2 * Real.exp (-6 * t)) • e₁ := fun t ↦ by
    refine (congrArg (fun c : ZeroCochain (vertexStalk k0Widths) ↦
      (((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary c) (.ew 0) :
        EuclideanSpace ℝ (Fin 1)))
      (reducedEmbedState_eq_embedState k0Widths xIn yTarget (ω t))).trans ?_
    refine (coboundary_neuralSheaf_embedState_ew_zero (P t).toReLUNetwork σ LinearMap.id xIn
      (joinFreeCoords (ω t) yTarget)).trans ?_
    have hr2 : (WithLp.toLp 2 ((P t).toReLUNetwork.weights 0 *ᵥ xIn.ofLp) +
        (P t).toReLUNetwork.biases 0 : EuclideanSpace ℝ (Fin 1)) =
        WithLp.toLp 2 ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ xIn.ofLp) +
          -(Real.exp (-6 * t) • e₁) :=
      congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 1) ↦ a + b)
        (congrArg (WithLp.toLp 2) (congrArg (· *ᵥ xIn.ofLp)
          ((toReLUNetwork_weights (P t) 0).trans (hP_W t))))
        ((toReLUNetwork_biases (P t) 0).trans (hP_b t))
    refine (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 1) ↦ a - b)
      ((joinFreeCoords_ew (ω t) yTarget 0).trans (hω_eval t)) hr2).trans ?_
    ext i
    have h0 : ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ xIn.ofLp) i = 0 := by
      simp [Matrix.zero_mulVec]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, h0]
    ring
  have hr_ey : ∀ t, (((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
      (reducedEmbedState k0Widths xIn yTarget (ω t))) .ey : EuclideanSpace ℝ (Fin 1)) =
      -(Real.exp (-6 * t) • e₁) := fun t ↦ by
    refine (congrArg (fun c : ZeroCochain (vertexStalk k0Widths) ↦
      (((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary c) .ey :
        EuclideanSpace ℝ (Fin 1)))
      (reducedEmbedState_eq_embedState k0Widths xIn yTarget (ω t))).trans ?_
    refine (coboundary_neuralSheaf_embedState_ey (P t).toReLUNetwork σ LinearMap.id xIn
      (joinFreeCoords (ω t) yTarget)).trans ?_
    refine (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 1) ↦ a - b)
      (joinFreeCoords_ey (ω t) yTarget)
      ((joinFreeCoords_ew (ω t) yTarget (Fin.last 0)).trans (hω_eval t))).trans ?_
    exact zero_sub _
  have hgω : ∀ t, extractReducedFreeCoords k0Widths
      ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian
        (reducedEmbedState k0Widths xIn yTarget (ω t))) =
      (3 * Real.exp (-6 * t)) • ω₀ := fun t ↦ by
    ext e : 1; cases e with
    | rw ℓ =>
        obtain rfl : ℓ = 0 := Fin.eq_zero ℓ
        have hl := laplacian_k0_apply ((P t) 0).ofLp.1 ((P t) 0).ofLp.2 xIn yTarget
          ((ω t) (.rw 0)) σ
        have hP_eq : mkK0Params ((P t) 0).ofLp.1 ((P t) 0).ofLp.2 = P t := by
          ext ℓ' : 1; obtain rfl : ℓ' = 0 := Fin.eq_zero ℓ'; rfl
        have hω_eq : mkK0Coords ((ω t) (.rw 0)) = ω t := by
          ext e' : 1; cases e' with
          | rw ℓ' => obtain rfl : ℓ' = 0 := Fin.eq_zero ℓ'; exact mkK0Coords_rw _
          | ra ℓ' => exact Fin.elim0 ℓ'
        dsimp only at hl
        rw [hP_eq, hω_eq] at hl
        refine hl.trans ?_
        rw [hω_eval t, hP_W t, hP_b t]
        have hrhs : (((3 * Real.exp (-6 * t)) • ω₀).ofLp (.rw 0) : EuclideanSpace ℝ (Fin 1)) =
            (3 * Real.exp (-6 * t)) • e₁ := by
          change (3 * Real.exp (-6 * t)) •
            ((mkK0Coords e₁).ofLp (.rw 0) : EuclideanSpace ℝ (Fin 1)) = _
          rw [mkK0Coords_rw]; rfl
        rw [hrhs]
        ext i
        have h0 : ((WithLp.toLp 2 ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ xIn.ofLp) :
            EuclideanSpace ℝ (Fin 1)).ofLp i) = 0 := by simp [Matrix.zero_mulVec]
        change (2 : ℝ) * (Real.exp (-6 * t) * e₁.ofLp i) -
            (((WithLp.toLp 2 ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ xIn.ofLp) :
              EuclideanSpace ℝ (Fin 1)).ofLp i) + -(Real.exp (-6 * t) * e₁.ofLp i) + 0) =
          (3 * Real.exp (-6 * t)) * e₁.ofLp i
        rw [h0]
        ring
    | ra ℓ => exact Fin.elim0 ℓ
  have hgP : ∀ t, trainableDeltaGrad (reducedEmbedState k0Widths xIn yTarget (ω t))
      ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState k0Widths xIn yTarget (ω t))) = (2 * Real.exp (-6 * t)) • P₀ := fun t ↦ by
    ext ℓ : 1; obtain rfl : ℓ = 0 := Fin.eq_zero ℓ
    have htd := trainableDeltaGrad_zero (reducedEmbedState k0Widths xIn yTarget (ω t))
      ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState k0Widths xIn yTarget (ω t)))
    refine htd.trans ?_
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · ext i j
      refine (projTrainableWeightBias_fst _ i j).trans ?_
      rw [outerProd_apply, reducedEmbedState_vx, extVec_inl]
      have hx : xIn.ofLp j = 0 := rfl
      rw [hx, mul_zero]
      change (0 : ℝ) = (2 * Real.exp (-6 * t)) * 0
      ring
    · ext i
      have hew_i : ((((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState k0Widths xIn yTarget (ω t))) (.ew 0) :
          EuclideanSpace ℝ (Fin 1)).ofLp i) = 2 * Real.exp (-6 * t) * e₁.ofLp i :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp i) (hr_ew t)
      refine (projTrainableWeightBias_snd _ i).trans ?_
      rw [outerProd_apply, reducedEmbedState_vx]
      have h1 : (((2 * Real.exp (-6 * t)) • P₀) 0).ofLp.2.ofLp i =
          -(2 * Real.exp (-6 * t) * e₁.ofLp i) := by
        change (2 * Real.exp (-6 * t)) * -(e₁.ofLp i) = _
        ring
      rw [h1]
      simp only [PiLp.neg_apply, extVec_inr, hew_i, onesVec_apply, mul_one]
  have hω_flow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ω (-(2 : ℝ) • extractReducedFreeCoords k0Widths
        ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian
          (reducedEmbedState k0Widths xIn yTarget (ω t)))) t := fun t _ ↦ by
    rw [hgω t, smul_smul]
    have hd : HasDerivAt ω ((-6 * Real.exp (-6 * t)) • ω₀) t :=
      (hasDerivAt_exp_neg6 t).smul_const ω₀
    refine hd.congr_deriv ?_; ext e'; cases e' with
    | rw ℓ =>
        obtain rfl : ℓ = 0 := Fin.eq_zero ℓ
        simp only [ω₀, PiLp.smul_apply, smul_eq_mul]; ring
    | ra ℓ => exact Fin.elim0 ℓ
  have hP_flow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt P (-(3 : ℝ) • trainableDeltaGrad (reducedEmbedState k0Widths xIn yTarget (ω t))
        ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState k0Widths xIn yTarget (ω t)))) t := fun t _ ↦ by
    rw [hgP t, smul_smul]
    have : ContinuousSMul ℝ (TrainableParams k0Widths) := instContinuousSMulTrainableParams k0Widths
    have hd := (hasDerivAt_exp_neg6 t).smul_const P₀
    refine hd.congr_deriv ?_
    congr 1; ring
  have he₁_norm : ‖e₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e₁]
  have hBω : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖reducedEmbedState k0Widths xIn yTarget (ω t)‖ ≤ (2 : ℝ) := fun t ht ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [ZeroCochain.norm_sq_eq_sum]
    have hvsum : ∑ v : NeuralVertex 0,
        ‖reducedEmbedState k0Widths xIn yTarget (ω t) v‖ ^ 2 =
        ‖extVec xIn (onesVec (k0Widths 1))‖ ^ 2 + ‖(ω t) (.rw 0)‖ ^ 2 + ‖yTarget‖ ^ 2 := by
      have hsub : (Finset.univ : Finset (NeuralVertex 0)) = {.vx, .vz 0, .vy} := by
        ext v; cases v with
        | vx => simp | vz ℓ => fin_cases ℓ; simp | va ℓ => exact Fin.elim0 ℓ | vy => simp
      rw [hsub]
      simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, reducedEmbedState_vx, reducedEmbedState_vz,
        reducedEmbedState_vy]
      ring
    have hω_sq : ‖(ω t) (.rw 0)‖ ^ 2 = Real.exp (-6 * t) ^ 2 := by
      refine (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) (hω_eval t)).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, he₁_norm, mul_one]
    rw [hvsum, norm_sq_extVec, hω_sq]
    have hx0 : ‖xIn‖ ^ 2 = 0 := by
      rw [show xIn = (0 : EuclideanSpace ℝ (Fin (k0Widths 0))) from rfl, norm_zero,
        zero_pow two_ne_zero]
    have hy0 : ‖yTarget‖ ^ 2 = 0 := by
      rw [show yTarget = (0 : EuclideanSpace ℝ (Fin (k0Widths (Fin.last 1)))) from rfl, norm_zero,
        zero_pow two_ne_zero]
    have ho1 : ‖onesVec (k0Widths 1)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [k0Widths]; rfl
    have hexp : Real.exp (-6 * t) ^ 2 ≤ 1 := by
      have hle : Real.exp (-6 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      nlinarith [Real.exp_pos (-6 * t)]
    rw [hx0, hy0, ho1]
    nlinarith
  have hPL : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (9 / 5 : ℝ) * ‖(neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState k0Widths xIn yTarget (ω t))‖ ^ 2 ≤
        ‖extractReducedFreeCoords k0Widths
          ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian
            (reducedEmbedState k0Widths xIn yTarget (ω t)))‖ ^ 2 := fun t _ ↦ by
    have hnorm_ew : ‖((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState k0Widths xIn yTarget (ω t))) (.ew 0)‖ ^ 2 =
        4 * Real.exp (-6 * t) ^ 2 := by
      refine (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) (hr_ew t)).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, he₁_norm]; ring
    have hnorm_ey : ‖((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState k0Widths xIn yTarget (ω t))) .ey‖ ^ 2 =
        Real.exp (-6 * t) ^ 2 := by
      refine (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) (hr_ey t)).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, he₁_norm, mul_one]
    have hr2 : ‖(neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState k0Widths xIn yTarget (ω t))‖ ^ 2 = 5 * Real.exp (-6 * t) ^ 2 := by
      rw [OneCochain.norm_sq_eq_sum]
      have hesum : (Finset.univ : Finset (NeuralEdge 0)) = {.ew 0, .ey} := by
        ext e; cases e with
        | ew ℓ => fin_cases ℓ; simp | ea ℓ => exact Fin.elim0 ℓ | ey => simp
      rw [hesum, Finset.sum_pair (by intro h; cases h)]
      change ‖((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState k0Widths xIn yTarget (ω t))) (.ew 0)‖ ^ 2 +
        ‖((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState k0Widths xIn yTarget (ω t))) .ey‖ ^ 2 = _
      rw [hnorm_ew, hnorm_ey]; ring
    have hg2 : ‖extractReducedFreeCoords k0Widths
        ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian
          (reducedEmbedState k0Widths xIn yTarget (ω t)))‖ ^ 2 = 9 * Real.exp (-6 * t) ^ 2 := by
      rw [hgω t, PiLp.norm_sq_eq_of_L2]
      have hrsum : (Finset.univ : Finset (ReducedEdge 0)) = {.rw 0} := by
        ext e; cases e with | rw ℓ => fin_cases ℓ; simp | ra ℓ => exact Fin.elim0 ℓ
      rw [hrsum, Finset.sum_singleton, PiLp.smul_apply, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow]
      have hrw : ((ω₀ (.rw 0)) : EuclideanSpace ℝ (Fin 1)) = e₁ := mkK0Coords_rw e₁
      have hsq1 : ‖ω₀ (.rw 0)‖ ^ 2 = 1 :=
        (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) hrw).trans he₁_norm
      rw [hsq1]; ring
    rw [hr2, hg2]; ring_nf; exact le_rfl
  have hr0_pos : 0 < ‖(neuralSheaf (P 0).toReLUNetwork σ LinearMap.id).coboundary
      (reducedEmbedState k0Widths xIn yTarget (ω 0))‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hew : (((neuralSheaf (P 0).toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState k0Widths xIn yTarget (ω 0))) (.ew 0) : EuclideanSpace ℝ (Fin 1)) = 0 :=
      congrArg (fun c : OneCochain (edgeStalk k0Widths) ↦ (c (.ew 0) : EuclideanSpace ℝ (Fin 1))) h0
    have hnorm2 : ‖(2 * Real.exp (-6 * (0 : ℝ))) • e₁‖ ^ 2 = 0 := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) (hr_ew 0)
      have h2 : ‖(((neuralSheaf (P 0).toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState k0Widths xIn yTarget (ω 0))) (.ew 0) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
          0 := (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) hew).trans
            (show ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 0 by simp)
      exact h1.symm.trans h2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, he₁_norm] at hnorm2
    norm_num at hnorm2
  have hP_ne : P 1 ≠ P 0 := fun heq ↦ by
    have hb := congrArg (fun q : TrainableParams k0Widths ↦
      ‖((q 0).ofLp.2 : EuclideanSpace ℝ (Fin 1))‖) heq
    have he1 : ‖e₁‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg e₁), he₁_norm, Real.sqrt_one]
    have hb1 : ‖((P 1 0).ofLp.2 : EuclideanSpace ℝ (Fin 1))‖ = Real.exp (-6 : ℝ) := by
      refine (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖) (hP_b 1)).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he1]
      simp
    have hb0 : ‖((P 0 0).ofLp.2 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      refine (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖) (hP_b 0)).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he1]
      simp
    rw [hb1, hb0] at hb
    have hlt : Real.exp (-6 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hbound := structural_stagnation_bound xIn yTarget σ (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 9 / 5) (by norm_num : (0 : ℝ) ≤ 1)
    ω P hω_flow hP_flow hBω hPL
  exact ⟨k0Widths, xIn, yTarget, σ, 2, 3, 9 / 5, 1, 2, ω, P,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hω_flow, hP_flow, hBω, hPL, ⟨hr0_pos, hP_ne⟩, hbound.1, hbound.2⟩

end StagnationWitness

section BatchStagnationAndBetaScaling

/-- Exact batch norm decomposition: the squared norm of `batchEmbedState widths X S` equals the
sum of single-sample `embedState` squared norms across columns `m : Fin M`. -/
theorem norm_sq_batchEmbedState_free {k M : ℕ} (widths : Fin (k + 2) → ℕ)
    (X : Matrix (Fin (widths 0)) (Fin M) ℝ) (S : BatchState widths M) :
    ‖batchEmbedState widths X S‖ ^ 2 =
      ∑ m : Fin M, ‖embedState widths (matCol X m) (S.colFree m)‖ ^ 2 := by
  rw [ZeroCochain.norm_sq_eq_sum]
  conv_rhs =>
    arg 2; ext m
    rw [ZeroCochain.norm_sq_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases v with
  | vx =>
      rw [batchEmbedState_vx, norm_matToEuclid, frobenius_norm_sq_eq_sum_matCol]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [embedState_vx, matCol_batchExtMat, matCol_onesMat]
  | vz ℓ =>
      rw [batchEmbedState_vz, norm_matToEuclid, frobenius_norm_sq_eq_sum_matCol]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [embedState_vz, S.colFree_ew]
  | va ℓ =>
      rw [batchEmbedState_va, norm_matToEuclid, frobenius_norm_sq_eq_sum_matCol]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [embedState_va, S.colFree_ea, matCol_batchExtMat, matCol_onesMat]
  | vy =>
      rw [batchEmbedState_vy, norm_matToEuclid, frobenius_norm_sq_eq_sum_matCol]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [embedState_vy, S.colFree_ey]

/-- If each sample's embedded state has norm at most `C_x`, then
`‖batchEmbedState widths X S‖ ≤ C_x * Real.sqrt M` (`B_ω ~ √M` in `eq:beta-scaling`). -/
theorem norm_batchEmbedState_le {k M : ℕ} (widths : Fin (k + 2) → ℕ)
    (X : Matrix (Fin (widths 0)) (Fin M) ℝ) (S : BatchState widths M) {Cx : ℝ} (hCx : 0 ≤ Cx)
    (hcol : ∀ m : Fin M, ‖embedState widths (matCol X m) (S.colFree m)‖ ≤ Cx) :
    ‖batchEmbedState widths X S‖ ≤ Cx * Real.sqrt M := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hCx (Real.sqrt_nonneg M))
  rw [norm_sq_batchEmbedState_free, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  calc ∑ m : Fin M, ‖embedState widths (matCol X m) (S.colFree m)‖ ^ 2
      ≤ ∑ _m : Fin M, Cx ^ 2 := Finset.sum_le_sum fun m _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hcol m) 2
    _ = Cx ^ 2 * M := by simp [mul_comm]

/-- If each sample's coboundary discrepancy norm is at most `C_r`, then the `M`-parallel-edge
batch coboundary norm is at most `C_r * Real.sqrt M` (`‖δ₀ ω̄₀‖ ~ √M`). -/
theorem sqrt_discord_parallelBatchSheaf_le {k M : ℕ} (N : ReLUNetwork k)
    (σBatch : Fin M → ActPattern N.widths)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (X : Matrix (Fin (N.widths 0)) (Fin M) ℝ) (S : BatchState N.widths M) {Cr : ℝ} (hCr : 0 ≤ Cr)
    (hcol : ∀ m : Fin M, ‖(neuralSheaf N (σBatch m) φOut).coboundary
        (embedState N.widths (matCol X m) (S.colFree m))‖ ≤ Cr) :
    Real.sqrt ((parallelBatchSheaf N σBatch φOut).discord (batchEmbedState N.widths X S)) ≤
      Cr * Real.sqrt M := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hCr (Real.sqrt_nonneg M), ?_⟩
  rw [parallelBatchSheaf_discord_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  calc ∑ m : Fin M, (neuralSheaf N (σBatch m) φOut).discord
        (embedState N.widths (matCol X m) (S.colFree m))
      ≤ ∑ _m : Fin M, Cr ^ 2 := Finset.sum_le_sum fun m _ ↦ by
          rw [Sheaf.discord_def]
          exact pow_le_pow_left₀ (norm_nonneg _) (hcol m) 2
    _ = Cr ^ 2 * M := by simp [mul_comm]

/-- Algebraic `β`-scaling identity (`eq:beta-scaling`): substituting `B_ω = C_x √M` and
`‖δ₀ ω̄₀‖ = C_r √M` into `(β B_ω ‖δ₀ ω̄₀‖) / (α λ_eff)` produces `β * M * ((C_x C_r) / (α λ_eff))`.
-/
theorem beta_scaling_corollary {M : ℕ} {α β lamEff Cx Cr : ℝ} :
    ((β * (Cx * Real.sqrt M)) * (Cr * Real.sqrt M)) / (α * lamEff) =
      β * (M : ℝ) * ((Cx * Cr) / (α * lamEff)) := by
  have hsq : Real.sqrt M * Real.sqrt M = (M : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg M)
  calc ((β * (Cx * Real.sqrt M)) * (Cr * Real.sqrt M)) / (α * lamEff)
      = (β * (Real.sqrt M * Real.sqrt M) * (Cx * Cr)) / (α * lamEff) := by ring
    _ = (β * (M : ℝ) * (Cx * Cr)) / (α * lamEff) := by rw [hsq]
    _ = β * (M : ℝ) * ((Cx * Cr) / (α * lamEff)) := by ring

/-- **Batch structural stagnation bound (`eq:structural-stagnation` + `eq:beta-scaling`)**:
for an `M`-sample coupled trajectory `(ω_m(t), P(t))` solving the minibatch joint gradient flow
`dω_m/dt = -α ∇_{ω_m} Ψ_m` and `dP/dt = -β ∑_m ∇_P Ψ_m` on `[0, T]` with uniform per-sample
cochain norm bound `C_x`, initial per-sample discrepancy bound `C_r`, and batch PL gap `λ_eff > 0`,
the batch discrepancy energy `e(t) = ∑ m, ‖r_m(t)‖²` satisfies
`√(e t) ≤ C_r √M exp(-α λ_eff t)` and the shared parameter drift satisfies the linear-in-`M`
bound `‖P T - P 0‖ ≤ (β M C_x C_r) / (α λ_eff)`. -/
theorem batch_structural_stagnation_bound {k M : ℕ} {widths : Fin (k + 2) → ℕ}
    (X : Matrix (Fin (widths 0)) (Fin M) ℝ)
    (YTarget : Matrix (Fin (widths (Fin.last (k + 1)))) (Fin M) ℝ)
    (σBatch : Fin M → ActPattern widths) {α β lamEff T Cx Cr : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hlam : 0 < lamEff) (hT : 0 ≤ T) (hCx : 0 ≤ Cx) (hCr : 0 ≤ Cr)
    (ω : Fin M → ℝ → ReducedFreeCoords widths) (P : ℝ → TrainableParams widths)
    (hω_flow : ∀ m : Fin M, ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (ω m) (-α • extractReducedFreeCoords widths
        ((neuralSheaf (P t).toReLUNetwork (σBatch m) LinearMap.id).laplacian
          (reducedEmbedState widths (matCol X m) (matCol YTarget m) (ω m t)))) t)
    (hP_flow : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt P (-β • ∑ m : Fin M, trainableDeltaGrad
        (reducedEmbedState widths (matCol X m) (matCol YTarget m) (ω m t))
        ((neuralSheaf (P t).toReLUNetwork (σBatch m) LinearMap.id).coboundary
          (reducedEmbedState widths (matCol X m) (matCol YTarget m) (ω m t)))) t)
    (hCx_bound : ∀ m : Fin M, ∀ t ∈ Set.Icc 0 T,
      ‖reducedEmbedState widths (matCol X m) (matCol YTarget m) (ω m t)‖ ≤ Cx)
    (hCr_init : ∀ m : Fin M,
      ‖(neuralSheaf (P 0).toReLUNetwork (σBatch m) LinearMap.id).coboundary
          (reducedEmbedState widths (matCol X m) (matCol YTarget m) (ω m 0))‖ ≤ Cr)
    (hPL : ∀ t ∈ Set.Icc 0 T,
      lamEff * (∑ m : Fin M, ‖(neuralSheaf (P t).toReLUNetwork (σBatch m) LinearMap.id).coboundary
          (reducedEmbedState widths (matCol X m) (matCol YTarget m) (ω m t))‖ ^ 2) ≤
        ∑ m : Fin M, ‖extractReducedFreeCoords widths
          ((neuralSheaf (P t).toReLUNetwork (σBatch m) LinearMap.id).laplacian
            (reducedEmbedState widths (matCol X m) (matCol YTarget m) (ω m t)))‖ ^ 2) :
    let r : Fin M → ℝ → OneCochain (edgeStalk widths) := fun m t ↦
      (neuralSheaf (P t).toReLUNetwork (σBatch m) LinearMap.id).coboundary
        (reducedEmbedState widths (matCol X m) (matCol YTarget m) (ω m t))
    (∀ t ∈ Set.Icc 0 T,
        Real.sqrt (∑ m : Fin M, ‖r m t‖ ^ 2) ≤ Cr * Real.sqrt M * Real.exp (-(α * lamEff) * t)) ∧
      ‖P T - P 0‖ ≤ β * (M : ℝ) * ((Cx * Cr) / (α * lamEff)) := by
  intro r
  have : ContinuousSMul ℝ (TrainableParams widths) := instContinuousSMulTrainableParams widths
  let x : Fin M → ℝ → ZeroCochain (vertexStalk widths) := fun m t ↦
    reducedEmbedState widths (matCol X m) (matCol YTarget m) (ω m t)
  let gω : Fin M → ℝ → ReducedFreeCoords widths := fun m t ↦
    extractReducedFreeCoords widths
      ((neuralSheaf (P t).toReLUNetwork (σBatch m) LinearMap.id).laplacian (x m t))
  let gP : Fin M → ℝ → TrainableParams widths := fun m t ↦
    trainableDeltaGrad (x m t) (r m t)
  let gP_sum : ℝ → TrainableParams widths := fun t ↦ ∑ m : Fin M, gP m t
  let e : ℝ → ℝ := fun t ↦ ∑ m : Fin M, ‖r m t‖ ^ 2
  have hB : 0 ≤ Cx * Real.sqrt M := mul_nonneg hCx (Real.sqrt_nonneg M)
  have hr₀ : 0 ≤ Cr * Real.sqrt M := mul_nonneg hCr (Real.sqrt_nonneg M)
  have he₀ : e 0 ≤ (Cr * Real.sqrt M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    calc ∑ m : Fin M, ‖r m 0‖ ^ 2
        ≤ ∑ _m : Fin M, Cr ^ 2 := Finset.sum_le_sum fun m _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hCr_init m) 2
      _ = Cr ^ 2 * M := by simp [mul_comm]
  have he_eq : e = fun t ↦
      2 * ∑ m : Fin M, jointTrainingEnergy (matCol X m) (matCol YTarget m) (σBatch m) (ω m t)
        (P t) := by
    funext t; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦
      norm_sq_residual_eq_two_mul_energy (matCol X m) (matCol YTarget m) (σBatch m) (ω m t) (P t)
  have he_deriv : ∀ t ∈ Set.Icc 0 T, ∃ e', HasDerivAt e e' t ∧ e' ≤ -(2 * α * lamEff) * e t := by
    intro t ht
    have hPsi : HasDerivAt (fun s ↦ ∑ m : Fin M,
        jointTrainingEnergy (matCol X m) (matCol YTarget m) (σBatch m) (ω m s) (P s))
        (∑ m : Fin M, (inner ℝ (gω m t) (-α • gω m t) +
          inner ℝ (gP m t) (-β • gP_sum t))) t :=
      HasDerivAt.fun_sum fun m _ ↦
        hasDerivAt_jointTrainingEnergy_comp (matCol X m) (matCol YTarget m) (σBatch m)
          (hω_flow m t ht) (hP_flow t ht)
    have hder : HasDerivAt e (2 * ∑ m : Fin M,
        (inner ℝ (gω m t) (-α • gω m t) + inner ℝ (gP m t) (-β • gP_sum t))) t := by
      rw [he_eq]; exact hPsi.const_mul 2
    refine ⟨_, hder, ?_⟩
    have hsum_P : (∑ m : Fin M, inner ℝ (gP m t) (-β • gP_sum t)) = -β * ‖gP_sum t‖ ^ 2 := by
      rw [← sum_inner]
      change inner ℝ (gP_sum t) (-β • gP_sum t) = -β * ‖gP_sum t‖ ^ 2
      rw [inner_smul_right_trainableParams, ← norm_sq_trainableParams]
    have hsum_ω : (∑ m : Fin M, inner ℝ (gω m t) (-α • gω m t)) =
        -α * ∑ m : Fin M, ‖gω m t‖ ^ 2 := by
      simp_rw [inner_smul_right, real_inner_self_eq_norm_sq, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib, hsum_ω, hsum_P]
    have hpl := hPL t ht
    have h1 : 0 ≤ β * ‖gP_sum t‖ ^ 2 := mul_nonneg hβ (sq_nonneg _)
    have h2 : α * (lamEff * e t) ≤ α * ∑ m : Fin M, ‖gω m t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hpl hα.le
    linarith
  have hω_cont : ∀ m, ContinuousOn (ω m) (Set.Icc 0 T) := fun m t ht ↦
    (hω_flow m t ht).continuousAt.continuousWithinAt
  have hP_cont_traj : ContinuousOn P (Set.Icc 0 T) := fun t ht ↦
    (hP_flow t ht).continuousAt.continuousWithinAt
  have hx_cont : ∀ m, ContinuousOn (x m) (Set.Icc 0 T) := fun m ↦ by
    have hx_eq : x m = fun t ↦
        reducedBoundaryCochain widths (matCol X m) (matCol YTarget m) +
          reducedFreeInclude widths (ω m t) :=
      funext fun t ↦ by ext v : 1; cases v <;> simp [x, ← extVec_add]
    rw [hx_eq]
    exact continuousOn_const.add
      ((reducedFreeInclude widths).continuous.comp_continuousOn (hω_cont m))
  have hr_cont : ∀ m, ContinuousOn (r m) (Set.Icc 0 T) := fun m ↦ by
    have hpair : ContinuousOn (fun t ↦ (ω m t, P t)) (Set.Icc 0 T) :=
      (hω_cont m).prodMk hP_cont_traj
    rw [continuousOn_iff_continuous_domRestrict] at hpair ⊢
    refine continuous_piLp_of_apply fun e' ↦ ?_
    exact (continuous_edgeResidual (matCol X m) (matCol YTarget m) (σBatch m) e').comp hpair
  have hP'_sum_cont : ContinuousOn gP_sum (Set.Icc 0 T) :=
    continuousOn_sum_normed gP (Set.Icc 0 T) fun m ↦
      continuous_trainableDeltaGrad.comp_continuousOn ((hx_cont m).prodMk (hr_cont m))
  have hP'_cont : ContinuousOn (fun t ↦ -β • gP_sum t) (Set.Icc 0 T) :=
    continuousOn_smul_trainableParams (-β) hP'_sum_cont
  have hP'_bound : ∀ t ∈ Set.Icc 0 T,
      ‖-β • gP_sum t‖ ≤ β * (Cx * Real.sqrt M) * Real.sqrt (e t) := fun t ht ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hβ]
    have hsum_norm : ‖gP_sum t‖ ≤ ∑ m : Fin M, Cx * ‖r m t‖ := by
      calc ‖∑ m : Fin M, gP m t‖ ≤ ∑ m : Fin M, ‖gP m t‖ := norm_sum_le _ _
        _ ≤ ∑ m : Fin M, ‖r m t‖ * ‖x m t‖ := Finset.sum_le_sum fun m _ ↦
            norm_trainableDeltaGrad_le (x m t) (r m t)
        _ ≤ ∑ m : Fin M, Cx * ‖r m t‖ := Finset.sum_le_sum fun m _ ↦
            (mul_le_mul_of_nonneg_left (hCx_bound m t ht) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hcs : ∑ m : Fin M, Cx * ‖r m t‖ ≤ Cx * Real.sqrt M * Real.sqrt (e t) := by
      rw [← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCx
      have hsq : (∑ m : Fin M, (1 : ℝ) * ‖r m t‖) ^ 2 ≤
          (∑ _m : Fin M, (1 : ℝ) ^ 2) * ∑ m : Fin M, ‖r m t‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun m ↦ ‖r m t‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hsq
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg M) (Real.sqrt_nonneg (e t)))
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M),
        Real.sq_sqrt (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)]
    calc β * ‖gP_sum t‖ ≤ β * ∑ m : Fin M, Cx * ‖r m t‖ := mul_le_mul_of_nonneg_left hsum_norm hβ
      _ ≤ β * (Cx * Real.sqrt M * Real.sqrt (e t)) := mul_le_mul_of_nonneg_left hcs hβ
      _ = β * (Cx * Real.sqrt M) * Real.sqrt (e t) := by ring
  have hcore := ode_stagnation_core hα hβ hlam hT hB he₀ hr₀ he_deriv hP_flow hP'_cont hP'_bound
  refine ⟨hcore.1, hcore.2.trans_eq ?_⟩
  exact beta_scaling_corollary

end BatchStagnationAndBetaScaling

end Papers.arxiv_2603_14831
