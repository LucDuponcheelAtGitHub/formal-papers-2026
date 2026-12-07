module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Herrera-Marín, "Memory compression
   and physical state augmentation favor different AMOC prediction tasks", arXiv:2607.28468
   (v1), https://arxiv.org/abs/2607.28468. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2607_28468.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Optimization.Control.Controllability.ContinuousGramian

/-!
# Continuous-Time Hidden-Variable Elimination and Integrated Memory Feedback

Formalization of the continuous-time Mori--Zwanzig elimination of a hidden state `s ∈ ℝ^m`
from a coupled linear system `dq/dt = A_c q + B_c s`, `ds/dt = C_c q + D_c s`, yielding the exact
Volterra integro-differential equation
`dq/dt(t) = A_c q(t) + ∫_0^t B_c exp(D_c (t - τ)) C_c q(τ) dτ + B_c exp(D_c t) s(0)`
and convergence of the integrated memory kernel `∫_0^T B_c exp(u D_c) C_c du` to the
static feedback renormalization `𝒳_0 = -B_c D_c⁻¹ C_c` as `T → +∞` for Hurwitz-stable `D_c`.

## Main declarations

* `Papers.arxiv_2607_28468.IsCoupledContinuousTrajectory` and
  `Papers.arxiv_2607_28468.isCoupledContinuousTrajectory_iff_blockJacobian`: coupled
  continuous-time linear state-space system and its block-Jacobian equivalence.
* `Papers.arxiv_2607_28468.continuousMemoryKernel`: continuous matrix memory kernel
  `K_c(u) = B_c exp(u D_c) C_c`.
* `Papers.arxiv_2607_28468.hiddenState_variationOfConstants` and
  `Papers.arxiv_2607_28468.continuous_volterra_elimination`: variation-of-constants
  representation of `s(t)` and the exact Volterra equation (`Eq. (8)`).
* `Papers.arxiv_2607_28468.isUnit_of_isHurwitzStable`,
  `Papers.arxiv_2607_28468.integral_continuousMemoryKernel_eq`, and
  `Papers.arxiv_2607_28468.tendsto_integral_continuousMemoryKernel`: finite-horizon and
  infinite-horizon integrated continuous memory feedback `𝒳_0 = -B_c D_c⁻¹ C_c`.

## Source correspondence

* `manuscript_AMOC_MZ_npjCAS.tex`, Methods
  (`Continuous and sampled hidden-variable elimination`, Eqs. `(7)`--`(8)`).
-/

public section

namespace Papers.arxiv_2607_28468

open Filter MeasureTheory Topology Matrix
open scoped Matrix.Norms.L2Operator

section ContinuousElimination

/-- Coupled continuous-time linear state-space system
`dq/dt = A_c q(t) + B_c s(t)`, `ds/dt = C_c q(t) + D_c s(t)` on `ℝ`. -/
def IsCoupledContinuousTrajectory {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A_c : Matrix ι₁ ι₁ ℝ) (B_c : Matrix ι₁ ι₂ ℝ)
    (C_c : Matrix ι₂ ι₁ ℝ) (D_c : Matrix ι₂ ι₂ ℝ)
    (q : ℝ → ι₁ → ℝ) (s : ℝ → ι₂ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt q (A_c *ᵥ q t + B_c *ᵥ s t) t ∧
    HasDerivAt s (C_c *ᵥ q t + D_c *ᵥ s t) t

/-- Definitional unfolding of `IsCoupledContinuousTrajectory`. -/
theorem isCoupledContinuousTrajectory_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A_c : Matrix ι₁ ι₁ ℝ) (B_c : Matrix ι₁ ι₂ ℝ)
    (C_c : Matrix ι₂ ι₁ ℝ) (D_c : Matrix ι₂ ι₂ ℝ)
    (q : ℝ → ι₁ → ℝ) (s : ℝ → ι₂ → ℝ) :
    IsCoupledContinuousTrajectory A_c B_c C_c D_c q s =
      ∀ t : ℝ, HasDerivAt q (A_c *ᵥ q t + B_c *ᵥ s t) t ∧
        HasDerivAt s (C_c *ᵥ q t + D_c *ᵥ s t) t := by rfl

/-- Equivalence between `IsCoupledContinuousTrajectory` and the joint block ODE
`d/dt [q; s] = J_c [q; s]` (`Eq. (7)`). -/
theorem isCoupledContinuousTrajectory_iff_blockJacobian {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂]
    (A_c : Matrix ι₁ ι₁ ℝ) (B_c : Matrix ι₁ ι₂ ℝ)
    (C_c : Matrix ι₂ ι₁ ℝ) (D_c : Matrix ι₂ ι₂ ℝ)
    (q : ℝ → ι₁ → ℝ) (s : ℝ → ι₂ → ℝ) :
    IsCoupledContinuousTrajectory A_c B_c C_c D_c q s ↔
      ∀ t : ℝ, HasDerivAt (fun τ ↦ Sum.elim (q τ) (s τ))
        (blockJacobian A_c B_c C_c D_c *ᵥ Sum.elim (q t) (s t)) t := by
  let inlCLM : (ι₁ → ℝ) →L[ℝ] (ι₁ ⊕ ι₂ → ℝ) :=
    ({ toFun := fun v ↦ Sum.elim v 0
       map_add' := fun v₁ v₂ ↦ by ext x; cases x <;> simp
       map_smul' := fun c v ↦ by ext x; cases x <;> simp } :
      (ι₁ → ℝ) →ₗ[ℝ] (ι₁ ⊕ ι₂ → ℝ)).toContinuousLinearMap
  let inrCLM : (ι₂ → ℝ) →L[ℝ] (ι₁ ⊕ ι₂ → ℝ) :=
    ({ toFun := fun w ↦ Sum.elim 0 w
       map_add' := fun w₁ w₂ ↦ by ext x; cases x <;> simp
       map_smul' := fun c w ↦ by ext x; cases x <;> simp } :
      (ι₂ → ℝ) →ₗ[ℝ] (ι₁ ⊕ ι₂ → ℝ)).toContinuousLinearMap
  let projL : (ι₁ ⊕ ι₂ → ℝ) →L[ℝ] (ι₁ → ℝ) :=
    ({ toFun := fun f ↦ f ∘ Sum.inl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (ι₁ ⊕ ι₂ → ℝ) →ₗ[ℝ] (ι₁ → ℝ)).toContinuousLinearMap
  let projR : (ι₁ ⊕ ι₂ → ℝ) →L[ℝ] (ι₂ → ℝ) :=
    ({ toFun := fun f ↦ f ∘ Sum.inr
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (ι₁ ⊕ ι₂ → ℝ) →ₗ[ℝ] (ι₂ → ℝ)).toContinuousLinearMap
  have helim : (fun τ ↦ Sum.elim (q τ) (s τ)) = fun τ ↦ inlCLM (q τ) + inrCLM (s τ) := by
    ext τ x
    cases x <;> simp [inlCLM, inrCLM]
  constructor
  · intro h t
    rcases h t with ⟨hq, hs⟩
    rw [helim]
    have hd := (inlCLM.hasFDerivAt.comp_hasDerivAt t hq).add
      (inrCLM.hasFDerivAt.comp_hasDerivAt t hs)
    refine hd.congr_deriv ?_
    ext x
    cases x <;> simp [inlCLM, inrCLM]
  · intro h t
    have hL := projL.hasFDerivAt.comp_hasDerivAt t (h t)
    have hR := projR.hasFDerivAt.comp_hasDerivAt t (h t)
    refine ⟨hL.congr_deriv ?_, hR.congr_deriv ?_⟩
    · ext i; simp [projL]
    · ext j; simp [projR]

/-- Continuous-time matrix memory kernel `K_c(u) = B_c exp(u • D_c) C_c` generated by
eliminating the hidden coordinate in continuous time. -/
noncomputable def continuousMemoryKernel {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (B_c : Matrix ι₁ ι₂ ℝ) (C_c : Matrix ι₂ ι₁ ℝ) (D_c : Matrix ι₂ ι₂ ℝ) (u : ℝ) :
    Matrix ι₁ ι₁ ℝ :=
  B_c * NormedSpace.exp (u • D_c) * C_c

/-- Definitional unfolding of `continuousMemoryKernel`. -/
theorem continuousMemoryKernel_def {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (B_c : Matrix ι₁ ι₂ ℝ) (C_c : Matrix ι₂ ι₁ ℝ) (D_c : Matrix ι₂ ι₂ ℝ) (u : ℝ) :
    continuousMemoryKernel B_c C_c D_c u = B_c * NormedSpace.exp (u • D_c) * C_c := by rfl

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_exp_smul_mat {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    Continuous fun u : ℝ ↦ NormedSpace.exp (u • M) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private noncomputable def leftRightMulCLM {ι₁ ι₂ : Type*} [Fintype ι₂]
    (B_c : Matrix ι₁ ι₂ ℝ) (M : Matrix ι₂ ι₁ ℝ) :
    Matrix ι₂ ι₂ ℝ →L[ℝ] Matrix ι₁ ι₁ ℝ :=
  ({ toFun := fun X ↦ B_c * X * M
     map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
     map_smul' := fun c X ↦ by
       simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] } :
    Matrix ι₂ ι₂ ℝ →ₗ[ℝ] Matrix ι₁ ι₁ ℝ).toContinuousLinearMap

private lemma continuous_continuousMemoryKernel {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (B_c : Matrix ι₁ ι₂ ℝ) (C_c : Matrix ι₂ ι₁ ℝ) (D_c : Matrix ι₂ ι₂ ℝ) :
    Continuous fun u : ℝ ↦ leftRightMulCLM B_c C_c (NormedSpace.exp (u • D_c)) :=
  (leftRightMulCLM B_c C_c).continuous.comp (continuous_exp_smul_mat D_c)

/-- Variation-of-constants representation of the hidden state `s(t)` in terms of `s(0)` and
the resolved trajectory `q` on `[0, t]`. -/
theorem hiddenState_variationOfConstants {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A_c : Matrix ι₁ ι₁ ℝ} {B_c : Matrix ι₁ ι₂ ℝ}
    {C_c : Matrix ι₂ ι₁ ℝ} {D_c : Matrix ι₂ ι₂ ℝ}
    {q : ℝ → ι₁ → ℝ} {s : ℝ → ι₂ → ℝ}
    (htraj : IsCoupledContinuousTrajectory A_c B_c C_c D_c q s)
    {t : ℝ} (ht : 0 ≤ t) :
    s t = NormedSpace.exp (t • D_c) *ᵥ s 0 +
      ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • D_c) *ᵥ (C_c *ᵥ q τ) := by
  have hq_cont : Continuous q :=
    continuous_iff_continuousAt.mpr fun τ ↦ (htraj τ).1.continuousAt
  have hs_cont : ContinuousOn s (Set.Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun τ ↦ (htraj τ).2.continuousAt).continuousOn
  have hf_int : IntervalIntegrable (fun τ ↦ C_c *ᵥ q τ) volume 0 t :=
    (C_c.mulVecLin.toContinuousLinearMap.continuous.comp hq_cont).intervalIntegrable 0 t
  have hvoc := Matrix.eq_linearVariationOfConstants_of_hasDerivAt ht hs_cont hf_int
    (fun τ _ ↦ (htraj τ).2.congr_deriv (add_comm _ _)) t ⟨ht, le_rfl⟩
  simpa [Matrix.linearVariationOfConstants_def] using hvoc

/-- **Continuous-time Mori--Zwanzig Volterra elimination (`Eq. (8)`)**: for any coupled
continuous trajectory `(q, s)` and `t ≥ 0`, the resolved state satisfies the exact
integro-differential Volterra equation
`dq/dt(t) = A_c q(t) + ∫_0^t B_c exp((t - τ) D_c) C_c q(τ) dτ + B_c exp(t D_c) s(0)`. -/
theorem continuous_volterra_elimination {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A_c : Matrix ι₁ ι₁ ℝ} {B_c : Matrix ι₁ ι₂ ℝ}
    {C_c : Matrix ι₂ ι₁ ℝ} {D_c : Matrix ι₂ ι₂ ℝ}
    {q : ℝ → ι₁ → ℝ} {s : ℝ → ι₂ → ℝ}
    (htraj : IsCoupledContinuousTrajectory A_c B_c C_c D_c q s)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt q
      (A_c *ᵥ q t +
        (∫ τ in (0 : ℝ)..t, continuousMemoryKernel B_c C_c D_c (t - τ) *ᵥ q τ) +
        (B_c * NormedSpace.exp (t • D_c)) *ᵥ s 0) t := by
  have hq_cont : Continuous q :=
    continuous_iff_continuousAt.mpr fun τ ↦ (htraj τ).1.continuousAt
  have hexp_cont : Continuous fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • D_c) :=
    (continuous_exp_smul_mat D_c).comp (continuous_const.sub continuous_id)
  have hCq_cont : Continuous fun τ : ℝ ↦ C_c *ᵥ q τ :=
    C_c.mulVecLin.toContinuousLinearMap.continuous.comp hq_cont
  have hg_cont : Continuous fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • D_c) *ᵥ (C_c *ᵥ q τ) := by
    refine continuous_pi fun i ↦ ?_
    have hentry : ∀ j : ι₂, Continuous fun τ : ℝ ↦
        NormedSpace.exp ((t - τ) • D_c) i j * (C_c *ᵥ q τ) j := fun j ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hexp_cont)).mul
        ((continuous_apply j).comp hCq_cont)
    simpa [Matrix.mulVec, dotProduct] using
      continuous_finset_sum' (β := ℝ) Finset.univ fun j _ ↦ hentry j
  have hcomm :
      B_c *ᵥ (∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • D_c) *ᵥ (C_c *ᵥ q τ)) =
        ∫ τ in (0 : ℝ)..t, continuousMemoryKernel B_c C_c D_c (t - τ) *ᵥ q τ := by
    have hclm := B_c.mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable (μ := volume) 0 t)
    change B_c.mulVecLin.toContinuousLinearMap _ = _
    rw [← hclm]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [continuousMemoryKernel_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine (htraj t).1.congr_deriv ?_
  rw [hiddenState_variationOfConstants htraj ht, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    hcomm]
  abel

/-- Any Hurwitz-stable real matrix `D_c` is invertible (`IsUnit D_c`). -/
theorem isUnit_of_isHurwitzStable {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    {D_c : Matrix ι₂ ι₂ ℝ} (hD : D_c.IsHurwitzStable) : IsUnit D_c := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have heval0 : D_c.charpoly.eval 0 = 0 := by
    rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, hdet, mul_zero]
  have haeval0 : Polynomial.aeval (0 : ℂ) D_c.charpoly = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      heval0, map_zero]
  have hlt := Matrix.isHurwitzStable_iff.mp hD 0 haeval0
  norm_num at hlt

/-- Exact finite-horizon integral of the continuous-time memory kernel `K_c(u) = B_c exp(u D_c) C_c`
for invertible `D_c`:
`∫_0^T B_c exp(u D_c) C_c du = 𝒳_0 + B_c exp(T D_c) D_c⁻¹ C_c`. -/
theorem integral_continuousMemoryKernel_eq {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (B_c : Matrix ι₁ ι₂ ℝ) (C_c : Matrix ι₂ ι₁ ℝ) {D_c : Matrix ι₂ ι₂ ℝ}
    (hD : IsUnit D_c) (T : ℝ) :
    ∫ u in (0 : ℝ)..T, continuousMemoryKernel B_c C_c D_c u =
      continuousIntegratedFeedback B_c C_c D_c +
        B_c * NormedSpace.exp (T • D_c) * D_c⁻¹ * C_c := by
  have hdet : IsUnit D_c.det := (Matrix.isUnit_iff_isUnit_det D_c).mp hD
  let L : Matrix ι₂ ι₂ ℝ →L[ℝ] Matrix ι₁ ι₁ ℝ := leftRightMulCLM B_c (D_c⁻¹ * C_c)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ B_c * NormedSpace.exp (s • D_c) * D_c⁻¹ * C_c)
        (continuousMemoryKernel B_c C_c D_c u) u := by
    intro u _
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • D_c))
        (NormedSpace.exp (u • D_c) * D_c) u := by
      let : NormedAlgebra ℚ (Matrix ι₂ ι₂ ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const D_c u
    have hL := L.hasFDerivAt.comp_hasDerivAt u hexp
    have hfun : (L ∘ fun s : ℝ ↦ NormedSpace.exp (s • D_c)) =
        fun s : ℝ ↦ B_c * NormedSpace.exp (s • D_c) * D_c⁻¹ * C_c := by
      ext s i j
      simp [L, leftRightMulCLM, Matrix.mul_assoc]
    rw [hfun] at hL
    refine hL.congr_deriv ?_
    have hcancel : D_c * (D_c⁻¹ * C_c) = C_c := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv D_c hdet, Matrix.one_mul]
    simp [L, leftRightMulCLM, continuousMemoryKernel_def, Matrix.mul_assoc, hcancel]
  have hint : IntervalIntegrable (continuousMemoryKernel B_c C_c D_c) volume 0 T :=
    (continuous_continuousMemoryKernel B_c C_c D_c).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
    continuousIntegratedFeedback_def]
  abel

/-- For Hurwitz-stable `D_c`, the integrated continuous memory kernel converges to the static
feedback matrix `𝒳_0 = -B_c D_c⁻¹ C_c` as `T → +∞`. -/
theorem tendsto_integral_continuousMemoryKernel {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (B_c : Matrix ι₁ ι₂ ℝ) (C_c : Matrix ι₂ ι₁ ℝ) {D_c : Matrix ι₂ ι₂ ℝ}
    (hD : D_c.IsHurwitzStable) :
    Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..T, continuousMemoryKernel B_c C_c D_c u)
      atTop (𝓝 (continuousIntegratedFeedback B_c C_c D_c)) := by
  have hunit : IsUnit D_c := isUnit_of_isHurwitzStable hD
  have hexp : Tendsto (fun T : ℝ ↦ NormedSpace.exp (T • D_c)) atTop (𝓝 0) :=
    hD.tendsto_exp_smul_atTop_zero
  let L : Matrix ι₂ ι₂ ℝ →L[ℝ] Matrix ι₁ ι₁ ℝ := leftRightMulCLM B_c (D_c⁻¹ * C_c)
  have hrem : Tendsto (fun T : ℝ ↦ B_c * NormedSpace.exp (T • D_c) * D_c⁻¹ * C_c)
      atTop (𝓝 0) := by
    have h0 := (L.continuous.tendsto 0).comp hexp
    rw [map_zero] at h0
    refine h0.congr fun T ↦ ?_
    simp [L, leftRightMulCLM, Matrix.mul_assoc]
  have hsum : Tendsto
      (fun T : ℝ ↦ continuousIntegratedFeedback B_c C_c D_c +
        B_c * NormedSpace.exp (T • D_c) * D_c⁻¹ * C_c)
      atTop (𝓝 (continuousIntegratedFeedback B_c C_c D_c + 0)) :=
    tendsto_const_nhds.add hrem
  rw [add_zero] at hsum
  refine hsum.congr fun T ↦ (integral_continuousMemoryKernel_eq B_c C_c hunit T).symm

/-- Non-degenerate `2 + 1` coupled continuous-time trajectory witness for
`IsCoupledContinuousTrajectory` and `continuous_volterra_elimination` with nonzero couplings
`B_c, C_c` and Hurwitz-stable hidden block `D_c`. -/
theorem continuousCoupledTrajectory_witness :
    ∃ A_c : Matrix (Fin 2) (Fin 2) ℝ, ∃ B_c : Matrix (Fin 2) (Fin 1) ℝ,
      ∃ C_c : Matrix (Fin 1) (Fin 2) ℝ, ∃ D_c : Matrix (Fin 1) (Fin 1) ℝ,
      ∃ q : ℝ → Fin 2 → ℝ, ∃ s : ℝ → Fin 1 → ℝ,
        B_c ≠ 0 ∧ C_c ≠ 0 ∧ D_c ≠ 0 ∧ D_c.IsHurwitzStable ∧
          IsCoupledContinuousTrajectory A_c B_c C_c D_c q s ∧ q 0 ≠ q 1 := by
  let A_c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, -1], ![0, -2]]
  let B_c : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
  let C_c : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let D_c : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-4]]
  let q : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * Real.exp (-t), Real.exp (-t)]
  let s : ℝ → Fin 1 → ℝ := fun t ↦ ![Real.exp (-t)]
  refine ⟨A_c, B_c, C_c, D_c, q, s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg (fun M ↦ M 0 0) h; simp [B_c] at this
  · intro h; have := congrArg (fun M ↦ M 0 0) h; simp [C_c] at this
  · intro h; have := congrArg (fun M ↦ M 0 0) h; simp [D_c] at this
  · rw [Matrix.isHurwitzStable_iff]
    intro μ hμ
    have hcp : D_c.charpoly = Polynomial.X - Polynomial.C (-4 : ℝ) := by
      rw [Matrix.charpoly, Matrix.det_fin_one]
      simp [Matrix.charmatrix, D_c]
    rw [hcp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap] at hμ
    have hμ_eq : μ = (-4 : ℂ) := by
      have : μ - ((-4 : ℝ) : ℂ) = 0 := hμ
      push_cast at this; linear_combination this
    rw [hμ_eq]; norm_num
  · intro t
    constructor
    · rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · have hd : HasDerivAt (fun τ ↦ 2 * Real.exp (-τ)) (-2 * Real.exp (-t)) t := by
          simpa [mul_comm] using ((hasDerivAt_neg t).exp.const_mul (2 : ℝ))
        refine hd.congr_deriv ?_
        simp [A_c, B_c, q, s]
      · have hd : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        refine hd.congr_deriv ?_
        simp [A_c, B_c, q, s]; ring
    · rw [hasDerivAt_pi]
      intro i; fin_cases i
      have hd : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      refine hd.congr_deriv ?_
      simp [C_c, D_c, q, s]; ring
  · intro h
    have h0 := congrArg (fun f ↦ f 1) h
    simp [q] at h0
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end ContinuousElimination

end Papers.arxiv_2607_28468
