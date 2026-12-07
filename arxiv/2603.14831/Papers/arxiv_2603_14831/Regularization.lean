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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2603_14831.Defs
public import Papers.arxiv_2603_14831.JointTraining
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Regularized Joint Training Energy, Partial Gradients, Coercivity, and Compact Sublevel Sets

Formalizes Section 5.2.4 (`sssec:regularization`) and Appendix B.2 (`ap:regularization`) energy
coercivity results of `arXiv:2603.14831`:

1. Anchored `regAnchorTrainingEnergy` (`ℒ_{λ,μ}` around `(ω₀, P₀)`) and zero-anchored
   `regTrainingEnergy`.
2. Partial gradients `hasGradientAt_regAnchorTrainingEnergy_omega`,
   `hasGradientAt_regAnchorTrainingEnergy_params`, and zero-anchored specializations.
3. Joint Fréchet differentiability `differentiable_jointTrainingEnergy`, joint continuity, and
   chain-rule derivative `hasDerivAt_jointTrainingEnergy_comp`.
4. Quadratic coercivity `regAnchorTrainingEnergy_ge_quad`, `coercive_regAnchorTrainingEnergy`, and
   compactness of all sublevel sets (`isCompact_sublevel_regAnchorTrainingEnergy`,
   `isCompact_sublevel_regTrainingEnergy`).

## Source correspondence

- `main.tex` (`arXiv:2603.14831`):
  `\label{sssec:regularization}`,
  `\label{eq:regularized-general-dynamics}`.

## Formalization Notes

None.
-/

public section

open CellularSheaf Filter Function Metric Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2603_14831

section RegularizedEnergy

/-- Anchored regularized joint energy
`ℒ_{λ,μ}(ω, P) = Ψ(ω, P) + (λ / 2) ‖ω - ω₀‖² + (μ / 2) ‖P - P₀‖²` (`eq:regularized-general`).
-/
noncomputable def regAnchorTrainingEnergy {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (lam mu : ℝ)
    (ω₀ ω : ReducedFreeCoords widths) (P₀ P : TrainableParams widths) : ℝ :=
  jointTrainingEnergy xIn yTarget σ ω P +
    (lam / 2 : ℝ) * ‖ω - ω₀‖ ^ 2 + (mu / 2 : ℝ) * ‖P - P₀‖ ^ 2

theorem regAnchorTrainingEnergy_def {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (lam mu : ℝ)
    (ω₀ ω : ReducedFreeCoords widths) (P₀ P : TrainableParams widths) :
    regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ ω P₀ P =
      jointTrainingEnergy xIn yTarget σ ω P +
        (lam / 2 : ℝ) * ‖ω - ω₀‖ ^ 2 + (mu / 2 : ℝ) * ‖P - P₀‖ ^ 2 := by
  rfl

theorem regAnchorTrainingEnergy_nonneg {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (ω₀ ω : ReducedFreeCoords widths) (P₀ P : TrainableParams widths) :
    0 ≤ regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ ω P₀ P := by
  rw [regAnchorTrainingEnergy_def]
  have h1 := jointTrainingEnergy_nonneg xIn yTarget σ ω P
  have h2 : 0 ≤ (lam / 2 : ℝ) * ‖ω - ω₀‖ ^ 2 := by positivity
  have h3 : 0 ≤ (mu / 2 : ℝ) * ‖P - P₀‖ ^ 2 := by positivity
  linarith

/-- Zero-anchored `L²`-regularized joint training energy `ℒ_{λ,μ}(ω, P)`
(`eq:regularized-energy-training`). -/
noncomputable def regTrainingEnergy {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (lam mu : ℝ)
    (ω : ReducedFreeCoords widths) (P : TrainableParams widths) : ℝ :=
  regAnchorTrainingEnergy xIn yTarget σ lam mu 0 ω 0 P

theorem regTrainingEnergy_def {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (lam mu : ℝ)
    (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    regTrainingEnergy xIn yTarget σ lam mu ω P =
      regAnchorTrainingEnergy xIn yTarget σ lam mu 0 ω 0 P := by
  rfl

theorem regTrainingEnergy_eq {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (lam mu : ℝ)
    (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    regTrainingEnergy xIn yTarget σ lam mu ω P =
      jointTrainingEnergy xIn yTarget σ ω P +
        (lam / 2 : ℝ) * ‖ω‖ ^ 2 + (mu / 2 : ℝ) * ‖P‖ ^ 2 := by
  simp [regTrainingEnergy_def, regAnchorTrainingEnergy_def]

theorem regTrainingEnergy_nonneg {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    0 ≤ regTrainingEnergy xIn yTarget σ lam mu ω P :=
  regAnchorTrainingEnergy_nonneg xIn yTarget σ hlam hmu 0 ω 0 P

private lemma hasGradientAt_half_mul_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) (x₀ x : E) :
    HasGradientAt (fun y : E ↦ (c / 2 : ℝ) * ‖y - x₀‖ ^ 2) (c • (x - x₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hsq : HasFDerivAt (fun y : E ↦ (c / 2 : ℝ) * ‖y - x₀‖ ^ 2)
      ((c / 2 : ℝ) • (2 • ((innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ E)))) x :=
    hsub.norm_sq.const_mul (c / 2 : ℝ)
  refine hsq.congr_fderiv ?_; ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_id', id_eq, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    real_inner_smul_left]
  ring

/-- Partial gradient of `regAnchorTrainingEnergy` with respect to `ω`
(`eq:regularized-general-dynamics` line 1). -/
theorem hasGradientAt_regAnchorTrainingEnergy_omega {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (lam mu : ℝ)
    (ω₀ ω : ReducedFreeCoords widths) (P₀ P : TrainableParams widths) :
    HasGradientAt (fun ω' ↦ regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ ω' P₀ P)
      (extractReducedFreeCoords widths
        ((neuralSheaf P.toReLUNetwork σ LinearMap.id).laplacian
          (reducedEmbedState widths xIn yTarget ω)) + lam • (ω - ω₀))
      ω := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasGradientAt_jointTrainingEnergy_omega xIn yTarget σ ω P).hasFDerivAt
  have h2 := (hasGradientAt_half_mul_norm_sub_sq lam ω₀ ω).hasFDerivAt
  have hsum := (h1.add h2).add_const ((mu / 2 : ℝ) * ‖P - P₀‖ ^ 2)
  have hfun : (fun ω' ↦ regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ ω' P₀ P) =
      ((fun ω' ↦ jointTrainingEnergy xIn yTarget σ ω' P) +
        fun ω' ↦ (lam / 2 : ℝ) * ‖ω' - ω₀‖ ^ 2) +
        fun _ ↦ (mu / 2 : ℝ) * ‖P - P₀‖ ^ 2 := by
    ext ω'; exact regAnchorTrainingEnergy_def xIn yTarget σ lam mu ω₀ ω' P₀ P
  rw [hfun]
  refine hsum.congr_fderiv ?_; ext h
  simp only [add_apply, map_add]

/-- Partial gradient of `regAnchorTrainingEnergy` with respect to `P`
(`eq:regularized-general-dynamics` line 2). -/
theorem hasGradientAt_regAnchorTrainingEnergy_params {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (lam mu : ℝ)
    (ω₀ ω : ReducedFreeCoords widths) (P₀ P : TrainableParams widths) :
    HasGradientAt (fun P' ↦ regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ ω P₀ P')
      (trainableDeltaGrad (reducedEmbedState widths xIn yTarget ω)
        ((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState widths xIn yTarget ω)) + mu • (P - P₀))
      P := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  let g1 := trainableDeltaGrad (reducedEmbedState widths xIn yTarget ω)
    ((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
      (reducedEmbedState widths xIn yTarget ω))
  let g2 := mu • (P - P₀)
  change (fun H : TrainableParams widths ↦
      regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ ω P₀ (P + H) -
        regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ ω P₀ P -
        inner ℝ (g1 + g2) H) =o[𝓝 0] fun H ↦ H
  have h1 : (fun H : TrainableParams widths ↦
      jointTrainingEnergy xIn yTarget σ ω (P + H) -
        jointTrainingEnergy xIn yTarget σ ω P - inner ℝ g1 H) =o[𝓝 0] fun H ↦ H :=
    hasGradientAt_iff_isLittleO_nhds_zero.mp
      (hasGradientAt_jointTrainingEnergy_params xIn yTarget σ ω P)
  have hnorm_sq : ∀ X : TrainableParams widths, ‖X‖ ^ 2 = inner ℝ X X := by
    intro X
    rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]; rfl
  have h2 : (fun H : TrainableParams widths ↦
      (mu / 2 : ℝ) * ‖P + H - P₀‖ ^ 2 - (mu / 2 : ℝ) * ‖P - P₀‖ ^ 2 -
        inner ℝ g2 H) =o[𝓝 0] fun H ↦ H := by
    have hdiff : ∀ H : TrainableParams widths,
        (mu / 2 : ℝ) * ‖P + H - P₀‖ ^ 2 - (mu / 2 : ℝ) * ‖P - P₀‖ ^ 2 - inner ℝ g2 H =
          (mu / 2 : ℝ) * inner ℝ H H := fun H ↦ by
      have heq : P + H - P₀ = (P - P₀) + H := add_sub_right_comm P H P₀
      have hc : inner ℝ H (P - P₀) = inner ℝ (P - P₀) H := real_inner_comm (P - P₀) H
      have hsm : inner ℝ g2 H = mu * inner ℝ (P - P₀) H := by
        dsimp only [g2]
        rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [PiLp.smul_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.ofLp_smul,
          Prod.smul_fst, Prod.smul_snd, mul_add]
        congr 1
        · rw [Matrix.frobenius_inner_smul_left, conj_trivial]
        · exact real_inner_smul_left _ _ _
      rw [hnorm_sq, hnorm_sq, heq, inner_add_left, inner_add_right, inner_add_right, hc, hsm]
      ring
    simp_rw [hdiff]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let K : ℝ := |mu / 2| + 1
    have hK : 0 < K := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : TrainableParams widths) (div_pos hc hK)] with H hH
    have hh : ‖H‖ < c / K := by simpa [Metric.mem_ball, dist_eq_norm] using hH
    have hin_le : |inner ℝ H H| ≤ ‖H‖ * ‖H‖ := abs_real_inner_le_norm H H
    rw [Real.norm_eq_abs, abs_mul]
    calc |mu / 2| * |inner ℝ H H|
        ≤ |mu / 2| * (‖H‖ * ‖H‖) := mul_le_mul_of_nonneg_left hin_le (abs_nonneg _)
      _ ≤ (K * ‖H‖) * ‖H‖ := by dsimp [K]; nlinarith [sq_nonneg ‖H‖]
      _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hK).mp hh).le (norm_nonneg H)
  refine (h1.add h2).congr' (Filter.Eventually.of_forall fun H ↦ ?_) Filter.EventuallyEq.rfl
  have hin : inner ℝ (g1 + g2) H = inner ℝ g1 H + inner ℝ g2 H := by
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [PiLp.add_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
      WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    have hm : (∑ i, ∑ j, ((g1 ℓ).ofLp.1 + (g2 ℓ).ofLp.1) i j * (H ℓ).ofLp.1 i j) =
        (∑ i, ∑ j, (g1 ℓ).ofLp.1 i j * (H ℓ).ofLp.1 i j) +
          (∑ i, ∑ j, (g2 ℓ).ofLp.1 i j * (H ℓ).ofLp.1 i j) := by
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    have hv : (∑ i, inner ℝ (((g1 ℓ).ofLp.2 + (g2 ℓ).ofLp.2).ofLp i) ((H ℓ).ofLp.2.ofLp i)) =
        (∑ i, inner ℝ ((g1 ℓ).ofLp.2.ofLp i) ((H ℓ).ofLp.2.ofLp i)) +
          (∑ i, inner ℝ ((g2 ℓ).ofLp.2.ofLp i) ((H ℓ).ofLp.2.ofLp i)) := by
      simp only [PiLp.add_apply, RCLike.inner_apply, conj_trivial, mul_add, Finset.sum_add_distrib]
    rw [hm, hv]; ring
  simp only [regAnchorTrainingEnergy_def, hin]; ring

/-- Partial gradient of zero-anchored `regTrainingEnergy` with respect to `ω`
(`eq:regularized-joint` line 1). -/
theorem hasGradientAt_regTrainingEnergy_omega {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (lam mu : ℝ)
    (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    HasGradientAt (fun ω' ↦ regTrainingEnergy xIn yTarget σ lam mu ω' P)
      (extractReducedFreeCoords widths
        ((neuralSheaf P.toReLUNetwork σ LinearMap.id).laplacian
          (reducedEmbedState widths xIn yTarget ω)) + lam • ω)
      ω := by
  simpa only [regTrainingEnergy_def, sub_zero] using
    hasGradientAt_regAnchorTrainingEnergy_omega xIn yTarget σ lam mu 0 ω 0 P

/-- Partial gradient of zero-anchored `regTrainingEnergy` with respect to `P`
(`eq:regularized-joint` line 2). -/
theorem hasGradientAt_regTrainingEnergy_params {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (lam mu : ℝ)
    (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    HasGradientAt (fun P' ↦ regTrainingEnergy xIn yTarget σ lam mu ω P')
      (trainableDeltaGrad (reducedEmbedState widths xIn yTarget ω)
        ((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState widths xIn yTarget ω)) + mu • P)
      P := by
  simpa only [regTrainingEnergy_def, sub_zero] using
    hasGradientAt_regAnchorTrainingEnergy_params xIn yTarget σ lam mu 0 ω 0 P

private noncomputable def toEuclideanLinearCLM (m n : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦ (toEuclideanLinear W).toContinuousLinearMap
      map_add' := fun A B ↦ by
        ext v i; simp [toEuclideanLinear_apply, Matrix.add_mulVec]
      map_smul' := fun r A ↦ by
        ext v i; simp [toEuclideanLinear_apply, Matrix.smul_mulVec] }

private noncomputable def projParamWeightCLM {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ℓ : Fin (k + 1)) :
    (ReducedFreeCoords widths × TrainableParams widths) →L[ℝ]
      Matrix (Fin (widths ℓ.succ)) (Fin (widths ℓ.castSucc)) ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (WeightBiasLayer widths) ℓ).comp
        (ContinuousLinearMap.snd ℝ (ReducedFreeCoords widths) (TrainableParams widths))))

private noncomputable def projParamBiasCLM {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ℓ : Fin (k + 1)) :
    (ReducedFreeCoords widths × TrainableParams widths) →L[ℝ]
      EuclideanSpace ℝ (Fin (widths ℓ.succ)) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (WeightBiasLayer widths) ℓ).comp
        (ContinuousLinearMap.snd ℝ (ReducedFreeCoords widths) (TrainableParams widths))))

private noncomputable def projOmegaRwCLM {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ℓ : Fin (k + 1)) :
    (ReducedFreeCoords widths × TrainableParams widths) →L[ℝ]
      EuclideanSpace ℝ (Fin (widths ℓ.succ)) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun e : ReducedEdge k ↦ edgeStalk widths e.toNeuralEdge) (.rw ℓ)).comp
    (ContinuousLinearMap.fst ℝ (ReducedFreeCoords widths) (TrainableParams widths))

private noncomputable def projOmegaRaCLM {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ℓ : Fin k) :
    (ReducedFreeCoords widths × TrainableParams widths) →L[ℝ]
      EuclideanSpace ℝ (Fin (widths ℓ.castSucc.succ)) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun e : ReducedEdge k ↦ edgeStalk widths e.toNeuralEdge) (.ra ℓ)).comp
    (ContinuousLinearMap.fst ℝ (ReducedFreeCoords widths) (TrainableParams widths))

private noncomputable def layerInputAct {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0))) (ω : ReducedFreeCoords widths) :
    ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ (Fin (widths ℓ.castSucc)) :=
  Fin.cases xIn (fun j ↦ ω (.ra j))

private lemma coboundary_reducedEmbed_ew_aux {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths)
    (ℓ : Fin (k + 1)) :
    ((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState widths xIn yTarget ω)) (.ew ℓ) =
      ω (.rw ℓ) - extWeightLinear (P ℓ).ofLp.1 (P ℓ).ofLp.2
        (extVec (layerInputAct xIn ω ℓ) (onesVec (widths ℓ.succ))) := by
  induction ℓ using Fin.cases with
  | zero =>
      rw [coboundary_neuralSheaf_ew_zero P.toReLUNetwork σ LinearMap.id
        (reducedEmbedState widths xIn yTarget ω), reducedEmbedState_vz, reducedEmbedState_vx]; rfl
  | succ j =>
      rw [coboundary_neuralSheaf_ew_succ P.toReLUNetwork σ LinearMap.id
        (reducedEmbedState widths xIn yTarget ω) j, reducedEmbedState_vz, reducedEmbedState_va]; rfl

private lemma coboundary_reducedEmbed_ew' {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths)
    (ℓ : Fin (k + 1)) :
    ((((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState widths xIn yTarget ω)) (.ew ℓ)) : edgeStalk widths (.ew ℓ)) =
      ω (.rw ℓ) - (toEuclideanLinear (P ℓ).ofLp.1 (layerInputAct xIn ω ℓ) + (P ℓ).ofLp.2) := by
  refine (coboundary_reducedEmbed_ew_aux xIn yTarget σ ω P ℓ).trans ?_
  rw [extWeightLinear_extVec_ones]; ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, toEuclideanLinear_apply]

private lemma coboundary_reducedEmbed_ea' {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths)
    (ℓ : Fin k) :
    ((((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState widths xIn yTarget ω)) (.ea ℓ)) : edgeStalk widths (.ea ℓ)) =
      ω (.ra ℓ) - reluLinear (σ ℓ) (ω (.rw ℓ.castSucc)) := by
  have ha := coboundary_neuralSheaf_ea P.toReLUNetwork σ LinearMap.id
    (reducedEmbedState widths xIn yTarget ω) ℓ
  change ((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
      (reducedEmbedState widths xIn yTarget ω)) (.ea ℓ) = _
  refine ha.trans ?_
  change projFirstLinear ((reducedEmbedState widths xIn yTarget ω) (.va ℓ)) -
      reluLinear (σ ℓ) ((reducedEmbedState widths xIn yTarget ω) (.vz ℓ.castSucc)) = _
  rw [reducedEmbedState_va, reducedEmbedState_vz, projFirstLinear_extVec]

private lemma coboundary_reducedEmbed_ey' {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    ((((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState widths xIn yTarget ω)) .ey) : edgeStalk widths .ey) =
      yTarget -
        (show EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) from ω (.rw (Fin.last k))) := by
  refine (coboundary_neuralSheaf_ey P.toReLUNetwork σ LinearMap.id
    (reducedEmbedState widths xIn yTarget ω)).trans ?_
  rw [reducedEmbedState_vy, reducedEmbedState_vz]; rfl

private lemma jointTrainingEnergy_eq_sum_edges {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (ω : ReducedFreeCoords widths) (P : TrainableParams widths) :
    jointTrainingEnergy xIn yTarget σ ω P =
      (1 / 2 : ℝ) * ∑ e : NeuralEdge k,
        ‖(((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState widths xIn yTarget ω) e) : edgeStalk widths e)‖ ^ 2 := by
  rw [jointTrainingEnergy_def]
  exact congrArg ((1 / 2 : ℝ) * ·)
    ((neuralSheaf P.toReLUNetwork σ LinearMap.id).discord_eq_sum
      (reducedEmbedState widths xIn yTarget ω))

/-- Continuity of each edge residual map on `(ω, P)`. -/
theorem continuous_edgeResidual {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (e : NeuralEdge k) :
    Continuous (show ReducedFreeCoords widths × TrainableParams widths → edgeStalk widths e from
      fun p ↦ ((neuralSheaf p.2.toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState widths xIn yTarget p.1)) e) := by
  cases e with
  | ew ℓ =>
      have heq : (show ReducedFreeCoords widths × TrainableParams widths →
            edgeStalk widths (.ew ℓ) from
          fun p ↦ ((neuralSheaf p.2.toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget p.1)) (.ew ℓ)) =
          fun p ↦ projOmegaRwCLM widths ℓ p -
            ((toEuclideanLinearCLM (widths ℓ.castSucc) (widths ℓ.succ)).comp
              (projParamWeightCLM widths ℓ) p (Fin.cases (motive := fun ℓ : Fin (k + 1) ↦
                (ReducedFreeCoords widths × TrainableParams widths) →
                  EuclideanSpace ℝ (Fin (widths ℓ.castSucc)))
                (fun _ ↦ xIn) (fun j p ↦ projOmegaRaCLM widths j p) ℓ p) +
              projParamBiasCLM widths ℓ p) := by
        ext p i; rw [coboundary_reducedEmbed_ew']
        induction ℓ using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [heq]
      refine (projOmegaRwCLM widths ℓ).continuous.sub ?_
      refine Continuous.add ?_ (projParamBiasCLM widths ℓ).continuous
      have hact : Continuous
          (Fin.cases (motive := fun ℓ : Fin (k + 1) ↦
            (ReducedFreeCoords widths × TrainableParams widths) →
              EuclideanSpace ℝ (Fin (widths ℓ.castSucc)))
            (fun _ ↦ xIn) (fun j p ↦ projOmegaRaCLM widths j p) ℓ) := by
        induction ℓ using Fin.cases with
        | zero => exact continuous_const
        | succ j => exact (projOmegaRaCLM widths j).continuous
      exact ((toEuclideanLinearCLM (widths ℓ.castSucc) (widths ℓ.succ)).comp
        (projParamWeightCLM widths ℓ)).continuous.clm_apply hact
  | ea ℓ =>
      have heq : (show ReducedFreeCoords widths × TrainableParams widths →
            edgeStalk widths (.ea ℓ) from
          fun p ↦ ((neuralSheaf p.2.toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget p.1)) (.ea ℓ)) =
          fun p ↦ projOmegaRaCLM widths ℓ p -
            (reluLinear (σ ℓ)).toContinuousLinearMap (projOmegaRwCLM widths ℓ.castSucc p) := by
        ext p i; rw [coboundary_reducedEmbed_ea']; rfl
      rw [heq]
      exact (projOmegaRaCLM widths ℓ).continuous.sub
        (((reluLinear (σ ℓ)).toContinuousLinearMap.comp
          (projOmegaRwCLM widths ℓ.castSucc)).continuous)
  | ey =>
      have heq : (show ReducedFreeCoords widths × TrainableParams widths →
            edgeStalk widths .ey from
          fun p ↦ ((neuralSheaf p.2.toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget p.1)) .ey) =
          fun p ↦ yTarget - (show EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) from
            projOmegaRwCLM widths (Fin.last k) p) := by
        ext p i; rw [coboundary_reducedEmbed_ey']; rfl
      rw [heq]
      refine continuous_const.sub ?_
      change Continuous (fun p ↦ (projOmegaRwCLM widths (Fin.last k) p :
        EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))))
      exact (projOmegaRwCLM widths (Fin.last k)).continuous

/-- Differentiability of each edge residual map on `(ω, P)`. -/
theorem differentiable_edgeResidual {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (e : NeuralEdge k) :
    Differentiable ℝ (show ReducedFreeCoords widths × TrainableParams widths →
        edgeStalk widths e from
      fun p ↦ ((neuralSheaf p.2.toReLUNetwork σ LinearMap.id).coboundary
        (reducedEmbedState widths xIn yTarget p.1)) e) := by
  cases e with
  | ew ℓ =>
      have heq : (show ReducedFreeCoords widths × TrainableParams widths →
            edgeStalk widths (.ew ℓ) from
          fun p ↦ ((neuralSheaf p.2.toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget p.1)) (.ew ℓ)) =
          fun p ↦ projOmegaRwCLM widths ℓ p -
            ((toEuclideanLinearCLM (widths ℓ.castSucc) (widths ℓ.succ)).comp
              (projParamWeightCLM widths ℓ) p (Fin.cases (motive := fun ℓ : Fin (k + 1) ↦
                (ReducedFreeCoords widths × TrainableParams widths) →
                  EuclideanSpace ℝ (Fin (widths ℓ.castSucc)))
                (fun _ ↦ xIn) (fun j p ↦ projOmegaRaCLM widths j p) ℓ p) +
              projParamBiasCLM widths ℓ p) := by
        ext p i; rw [coboundary_reducedEmbed_ew']
        induction ℓ using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [heq]
      refine (projOmegaRwCLM widths ℓ).differentiable.sub ?_
      refine Differentiable.add ?_ (projParamBiasCLM widths ℓ).differentiable
      intro p
      have hact : DifferentiableAt ℝ
          (Fin.cases (motive := fun ℓ : Fin (k + 1) ↦
            (ReducedFreeCoords widths × TrainableParams widths) →
              EuclideanSpace ℝ (Fin (widths ℓ.castSucc)))
            (fun _ ↦ xIn) (fun j p ↦ projOmegaRaCLM widths j p) ℓ) p := by
        induction ℓ using Fin.cases with
        | zero => exact differentiableAt_const xIn
        | succ j => exact (projOmegaRaCLM widths j).differentiableAt
      exact (((toEuclideanLinearCLM (widths ℓ.castSucc) (widths ℓ.succ)).comp
        (projParamWeightCLM widths ℓ)).differentiableAt.hasFDerivAt.clm_apply
        hact.hasFDerivAt).differentiableAt
  | ea ℓ =>
      have heq : (show ReducedFreeCoords widths × TrainableParams widths →
            edgeStalk widths (.ea ℓ) from
          fun p ↦ ((neuralSheaf p.2.toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget p.1)) (.ea ℓ)) =
          fun p ↦ projOmegaRaCLM widths ℓ p -
            (reluLinear (σ ℓ)).toContinuousLinearMap (projOmegaRwCLM widths ℓ.castSucc p) := by
        ext p i; rw [coboundary_reducedEmbed_ea']; rfl
      rw [heq]
      exact (projOmegaRaCLM widths ℓ).differentiable.sub
        (((reluLinear (σ ℓ)).toContinuousLinearMap.comp
          (projOmegaRwCLM widths ℓ.castSucc)).differentiable)
  | ey =>
      have heq : (show ReducedFreeCoords widths × TrainableParams widths →
            edgeStalk widths .ey from
          fun p ↦ ((neuralSheaf p.2.toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget p.1)) .ey) =
          fun p ↦ yTarget - (show EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) from
            projOmegaRwCLM widths (Fin.last k) p) := by
        ext p i; rw [coboundary_reducedEmbed_ey']; rfl
      rw [heq]
      refine (differentiable_const yTarget).sub ?_
      change Differentiable ℝ (fun p ↦ (projOmegaRwCLM widths (Fin.last k) p :
        EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))))
      exact (projOmegaRwCLM widths (Fin.last k)).differentiable

/-- Joint Fréchet differentiability of `(ω, P) ↦ jointTrainingEnergy xIn yTarget σ ω P`. -/
theorem differentiable_jointTrainingEnergy {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) :
    Differentiable ℝ (fun p : ReducedFreeCoords widths × TrainableParams widths ↦
      jointTrainingEnergy xIn yTarget σ p.1 p.2) := by
  have heq : (fun p : ReducedFreeCoords widths × TrainableParams widths ↦
      jointTrainingEnergy xIn yTarget σ p.1 p.2) =
      fun p ↦ (1 / 2 : ℝ) * ∑ e : NeuralEdge k,
        ‖(show ReducedFreeCoords widths × TrainableParams widths → edgeStalk widths e from
          fun q ↦ ((neuralSheaf q.2.toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget q.1)) e) p‖ ^ 2 :=
    funext fun p ↦ jointTrainingEnergy_eq_sum_edges xIn yTarget σ p.1 p.2
  rw [heq]
  refine Differentiable.const_mul (Differentiable.fun_sum fun e _ ↦ ?_) (1 / 2 : ℝ)
  exact (differentiable_edgeResidual xIn yTarget σ e).norm_sq ℝ

/-- Joint continuity of `(ω, P) ↦ jointTrainingEnergy xIn yTarget σ ω P` on the product
Hilbert space `WithLp 2 (ReducedFreeCoords widths × TrainableParams widths)`. -/
theorem continuous_jointTrainingEnergy {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) :
    Continuous (fun p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) ↦
      jointTrainingEnergy xIn yTarget σ p.ofLp.1 p.ofLp.2) := by
  have heq : (fun p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) ↦
      jointTrainingEnergy xIn yTarget σ p.ofLp.1 p.ofLp.2) =
      fun p ↦ (1 / 2 : ℝ) * ∑ e : NeuralEdge k,
        ‖(show ReducedFreeCoords widths × TrainableParams widths → edgeStalk widths e from
          fun q ↦ ((neuralSheaf q.2.toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget q.1)) e) p.ofLp‖ ^ 2 :=
    funext fun p ↦ jointTrainingEnergy_eq_sum_edges xIn yTarget σ p.ofLp.1 p.ofLp.2
  rw [heq]
  refine continuous_const.mul ?_
  classical
  have hterm : ∀ e : NeuralEdge k, Continuous (fun p :
      WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) ↦
        ‖(show ReducedFreeCoords widths × TrainableParams widths → edgeStalk widths e from
          fun q ↦ ((neuralSheaf q.2.toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget q.1)) e) p.ofLp‖ ^ 2) :=
    fun e ↦ ((continuous_edgeResidual xIn yTarget σ e).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous).norm.pow 2
  refine Finset.induction_on (Finset.univ : Finset (NeuralEdge k))
    (by simp [continuous_const]) fun e s he ih ↦ ?_
  simp only [Finset.sum_insert he]
  exact ((hterm e).add ih).congr fun p ↦ rfl

/-- Joint continuity of `(ω, P) ↦ regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ ω P₀ P`. -/
theorem continuous_regAnchorTrainingEnergy {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (lam mu : ℝ)
    (ω₀ : ReducedFreeCoords widths) (P₀ : TrainableParams widths) :
    Continuous (fun p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) ↦
      regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ p.ofLp.1 P₀ p.ofLp.2) := by
  have h1 := continuous_jointTrainingEnergy xIn yTarget σ
  have h2 : Continuous (fun p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) ↦
      (lam / 2 : ℝ) * ‖p.ofLp.1 - ω₀‖ ^ 2) := by
    simp_rw [← dist_eq_norm]
    exact continuous_const.mul ((continuous_iff_continuousAt.mpr fun _ ↦
      ((continuous_id.dist continuous_const).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst).continuousAt).pow 2)
  have h3 : Continuous (fun p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) ↦
      (mu / 2 : ℝ) * ‖p.ofLp.2 - P₀‖ ^ 2) := by
    simp_rw [← dist_eq_norm]
    exact continuous_const.mul ((continuous_iff_continuousAt.mpr fun _ ↦
      ((continuous_id.dist continuous_const).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd).continuousAt).pow 2)
  exact (h1.add h2).add h3

scoped instance instContinuousSMulTrainableParams {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    ContinuousSMul ℝ (TrainableParams widths) :=
  IsBoundedSMul.continuousSMul

private lemma norm_smul_trainableParams {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (s : ℝ) (P : TrainableParams widths) : ‖s • P‖ = |s| * ‖P‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg s) (norm_nonneg P)) |>.mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, sq_abs, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [PiLp.smul_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  have h1 : ‖s • (P ℓ).ofLp.1‖ ^ 2 = s ^ 2 * ‖(P ℓ).ofLp.1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_inner_smul_left, real_inner_comm, Matrix.frobenius_inner_smul_left,
      conj_trivial]
    ring
  have h2 : ‖s • (P ℓ).ofLp.2‖ ^ 2 = s ^ 2 * ‖(P ℓ).ofLp.2‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  change ‖s • (P ℓ).ofLp.1‖ ^ 2 + ‖s • (P ℓ).ofLp.2‖ ^ 2 =
    s ^ 2 * ‖(P ℓ).ofLp.1‖ ^ 2 + s ^ 2 * ‖(P ℓ).ofLp.2‖ ^ 2
  rw [h1, h2]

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

/-- Chain rule for `t ↦ jointTrainingEnergy xIn yTarget σ (ω t) (P t)` along any differentiable
trajectory `(ω, P)`. -/
theorem hasDerivAt_jointTrainingEnergy_comp {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths)
    {ω : ℝ → ReducedFreeCoords widths} {P : ℝ → TrainableParams widths}
    {ω' : ReducedFreeCoords widths} {P' : TrainableParams widths} {t : ℝ}
    (hω : HasDerivAt ω ω' t) (hP : HasDerivAt P P' t) :
    HasDerivAt (fun s ↦ jointTrainingEnergy xIn yTarget σ (ω s) (P s))
      (inner ℝ (extractReducedFreeCoords widths
          ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian
            (reducedEmbedState widths xIn yTarget (ω t)))) ω' +
        inner ℝ (trainableDeltaGrad (reducedEmbedState widths xIn yTarget (ω t))
          ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget (ω t)))) P')
      t := by
  have hD := (differentiable_jointTrainingEnergy xIn yTarget σ (ω t, P t)).hasFDerivAt
  set D := fderiv ℝ (fun p : ReducedFreeCoords widths × TrainableParams widths ↦
    jointTrainingEnergy xIn yTarget σ p.1 p.2) (ω t, P t)
  have hω_line : HasDerivAt (fun s : ℝ ↦ ω t + s • ω') ω' 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h0 : (fun h : ℝ ↦ (ω t + (0 + h) • ω') - (ω t + (0 : ℝ) • ω') - h • ω') = 0 := by
      ext h i; simp
    rw [h0]; exact Asymptotics.isLittleO_zero _ _
  have hP_line : HasDerivAt (fun s : ℝ ↦ P t + s • P') P' 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine HasFDerivAt.of_isLittleOTVS ?_
    have h0 : (fun s : ℝ ↦ (P t + s • P') - (P t + (0 : ℝ) • P') -
        ContinuousLinearMap.toSpanSingleton ℝ P' (s - 0)) = 0 := by
      ext s ℓ : 3; simp
    rw [h0]; exact Asymptotics.IsLittleOTVS.zero _ _
  have hγ₁ : HasDerivAt (fun s : ℝ ↦ (ω t + s • ω', P t))
      (ω', (0 : TrainableParams widths)) 0 :=
    hω_line.prodMk (hasDerivAt_const (0 : ℝ) (P t))
  have hγ₂ : HasDerivAt (fun s : ℝ ↦ (ω t, P t + s • P'))
      ((0 : ReducedFreeCoords widths), P') 0 :=
    (hasDerivAt_const (0 : ℝ) (ω t)).prodMk hP_line
  have hD1 : HasFDerivAt (fun p : ReducedFreeCoords widths × TrainableParams widths ↦
      jointTrainingEnergy xIn yTarget σ p.1 p.2) D (ω t + (0 : ℝ) • ω', P t) := by
    simpa using hD
  have hD2 : HasFDerivAt (fun p : ReducedFreeCoords widths × TrainableParams widths ↦
      jointTrainingEnergy xIn yTarget σ p.1 p.2) D (ω t, P t + (0 : ℝ) • P') := by
    simpa using hD
  have hG1 : HasFDerivAt (fun ω₁ ↦ jointTrainingEnergy xIn yTarget σ ω₁ (P t))
      (InnerProductSpace.toDual ℝ (ReducedFreeCoords widths)
        (extractReducedFreeCoords widths
          ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian
            (reducedEmbedState widths xIn yTarget (ω t))))) (ω t + (0 : ℝ) • ω') := by
    simpa using (hasGradientAt_jointTrainingEnergy_omega xIn yTarget σ (ω t) (P t)).hasFDerivAt
  have hG1_d := hG1.comp_hasDerivAt 0 hω_line
  have h1_line := (hD1.comp_hasDerivAt 0 hγ₁).unique hG1_d
  have hG2_d : HasDerivAt (fun s : ℝ ↦ jointTrainingEnergy xIn yTarget σ (ω t) (P t + s • P'))
      (inner ℝ (trainableDeltaGrad (reducedEmbedState widths xIn yTarget (ω t))
        ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
          (reducedEmbedState widths xIn yTarget (ω t)))) P') 0 := by
    have hgrad := hasGradientAt_iff_isLittleO_nhds_zero.mp
      (hasGradientAt_jointTrainingEnergy_params xIn yTarget σ (ω t) (P t))
    have htend : Tendsto (fun s : ℝ ↦ s • P') (𝓝 0) (𝓝 (0 : TrainableParams widths)) := by
      have hc : Continuous (fun s : ℝ ↦ s • P') := continuous_id.smul continuous_const
      simpa using hc.tendsto 0
    have hbig : (fun s : ℝ ↦ s • P') =O[𝓝 (0 : ℝ)] (fun s : ℝ ↦ s) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖P'‖, Filter.Eventually.of_forall fun s ↦ ?_⟩
      rw [norm_smul_trainableParams, Real.norm_eq_abs, mul_comm]
    have hcomp := (hgrad.comp_tendsto htend).trans_isBigO hbig
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine hcomp.congr' (Filter.Eventually.of_forall fun s ↦ ?_) Filter.EventuallyEq.rfl
    simp only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul,
      inner_smul_right_trainableParams]
  have hD2_d := hD2.comp_hasDerivAt 0 hγ₂
  have h2_line := hD2_d.unique hG2_d
  have hD_val : D (ω', P') =
      inner ℝ (extractReducedFreeCoords widths
          ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).laplacian
            (reducedEmbedState widths xIn yTarget (ω t)))) ω' +
        inner ℝ (trainableDeltaGrad (reducedEmbedState widths xIn yTarget (ω t))
          ((neuralSheaf (P t).toReLUNetwork σ LinearMap.id).coboundary
            (reducedEmbedState widths xIn yTarget (ω t)))) P' := by
    have hsplit : (ω', P') = (ω', (0 : TrainableParams widths)) +
        ((0 : ReducedFreeCoords widths), P') := by
      ext <;> simp
    rw [hsplit, map_add]
    simp only [InnerProductSpace.toDual_apply_apply] at h1_line
    exact congrArg₂ (· + ·) h1_line h2_line
  have hγ := HasFDerivAt.prodMk hω.hasFDerivAt hP.hasFDerivAt
  exact (hD.comp t hγ).hasDerivAt.congr_deriv
    ((by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] :
      (D.comp ((ContinuousLinearMap.toSpanSingleton ℝ ω').prod
        (ContinuousLinearMap.toSpanSingleton ℝ P'))) 1 = D (ω', P')).trans hD_val)

/-- Quadratic coercivity lower bound for `regAnchorTrainingEnergy`. -/
theorem regAnchorTrainingEnergy_ge_quad {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (lam mu : ℝ)
    (ω₀ : ReducedFreeCoords widths) (P₀ : TrainableParams widths)
    (p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths)) :
    min (lam / 2 : ℝ) (mu / 2 : ℝ) * ‖p - WithLp.toLp 2 (ω₀, P₀)‖ ^ 2 ≤
      regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ p.ofLp.1 P₀ p.ofLp.2 := by
  have hnorm : ‖p - WithLp.toLp 2 (ω₀, P₀)‖ ^ 2 = ‖p.ofLp.1 - ω₀‖ ^ 2 + ‖p.ofLp.2 - P₀‖ ^ 2 := by
    simpa [WithLp.ofLp_sub] using WithLp.prod_norm_sq_eq_of_L2 (p - WithLp.toLp 2 (ω₀, P₀))
  have hc1 : min (lam / 2 : ℝ) (mu / 2 : ℝ) ≤ lam / 2 := min_le_left _ _
  have hc2 : min (lam / 2 : ℝ) (mu / 2 : ℝ) ≤ mu / 2 := min_le_right _ _
  have hq : min (lam / 2 : ℝ) (mu / 2 : ℝ) * ‖p - WithLp.toLp 2 (ω₀, P₀)‖ ^ 2 ≤
      (lam / 2 : ℝ) * ‖p.ofLp.1 - ω₀‖ ^ 2 + (mu / 2 : ℝ) * ‖p.ofLp.2 - P₀‖ ^ 2 := by
    rw [hnorm, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _))
  have hpsi := jointTrainingEnergy_nonneg xIn yTarget σ p.ofLp.1 p.ofLp.2
  rw [regAnchorTrainingEnergy_def]
  linarith

/-- Strict coercivity (`Tendsto ... (cocompact _) atTop`) of `regAnchorTrainingEnergy` for
`0 < lam` and `0 < mu` (`sssec:regularization`, `subsec:timescale`). -/
theorem coercive_regAnchorTrainingEnergy {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (ω₀ : ReducedFreeCoords widths) (P₀ : TrainableParams widths) :
    Tendsto (fun p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) ↦
        regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ p.ofLp.1 P₀ p.ofLp.2)
      (cocompact (WithLp 2 (ReducedFreeCoords widths × TrainableParams widths))) atTop := by
  let p₀ : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) := WithLp.toLp 2 (ω₀, P₀)
  let c : ℝ := min (lam / 2 : ℝ) (mu / 2 : ℝ)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hnorm : Tendsto (fun p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) ↦
      ‖p‖) (cocompact _) atTop := tendsto_norm_cocompact_atTop
  have hshift : Tendsto (fun p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) ↦
      ‖p - p₀‖) (cocompact _) atTop := by
    rw [Filter.tendsto_atTop] at hnorm ⊢
    intro b
    filter_upwards [hnorm (b + ‖p₀‖)] with p hp
    have htri : ‖p‖ - ‖p₀‖ ≤ ‖p - p₀‖ := norm_sub_norm_le p p₀
    linarith
  have hquad : Tendsto (fun p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) ↦
      c * ‖p - p₀‖ ^ 2) (cocompact _) atTop := by
    have hpow : Tendsto (fun r : ℝ ↦ c * r ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc
    exact hpow.comp hshift
  exact tendsto_atTop_mono
    (fun p ↦ regAnchorTrainingEnergy_ge_quad xIn yTarget σ lam mu ω₀ P₀ p) hquad

/-- Compactness of every sublevel set of `regAnchorTrainingEnergy` when `0 < lam` and `0 < mu`. -/
theorem isCompact_sublevel_regAnchorTrainingEnergy {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (ω₀ : ReducedFreeCoords widths) (P₀ : TrainableParams widths) (C : ℝ) :
    IsCompact {p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) |
      regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ p.ofLp.1 P₀ p.ofLp.2 ≤ C} := by
  let S : Set (WithLp 2 (ReducedFreeCoords widths × TrainableParams widths)) :=
    {p | regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ p.ofLp.1 P₀ p.ofLp.2 ≤ C}
  have hclosed : IsClosed S :=
    isClosed_le (continuous_regAnchorTrainingEnergy xIn yTarget σ lam mu ω₀ P₀) continuous_const
  let p₀ : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) := WithLp.toLp 2 (ω₀, P₀)
  let c : ℝ := min (lam / 2 : ℝ) (mu / 2 : ℝ)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let R : ℝ := Real.sqrt (max C 0 / c)
  have hsub : S ⊆ Metric.closedBall p₀ R := by
    intro p hp
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hq := regAnchorTrainingEnergy_ge_quad xIn yTarget σ lam mu ω₀ P₀ p
    have hle : c * ‖p - p₀‖ ^ 2 ≤ max C 0 := (hq.trans hp).trans (le_max_left C 0)
    have hsq : ‖p - p₀‖ ^ 2 ≤ max C 0 / c := (le_div_iff₀' hc).mpr hle
    exact Real.le_sqrt_of_sq_le hsq
  exact Metric.isCompact_of_isClosed_isBounded hclosed (Metric.isBounded_closedBall.subset hsub)

/-- Compactness of every sublevel set of zero-anchored `regTrainingEnergy` when `0 < lam` and
`0 < mu` (`sssec:regularization`, `subsec:timescale`). -/
theorem isCompact_sublevel_regTrainingEnergy {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (C : ℝ) :
    IsCompact {p : WithLp 2 (ReducedFreeCoords widths × TrainableParams widths) |
      regTrainingEnergy xIn yTarget σ lam mu p.ofLp.1 p.ofLp.2 ≤ C} :=
  isCompact_sublevel_regAnchorTrainingEnergy xIn yTarget σ hlam hmu 0 0 C

end RegularizedEnergy

end Papers.arxiv_2603_14831
