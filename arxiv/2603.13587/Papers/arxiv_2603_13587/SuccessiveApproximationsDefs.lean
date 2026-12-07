module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.UniformOmegaBounds
public import PaperLib.Optimization.Minimax.DanskinEnvelope

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Convex.Strong

/-!
# Method of Successive Approximations: Hamiltonian Concavity and Algorithm 1 (Section 4)

Well-posedness of the method of successive approximations (Algorithm 1)
and Step 1 of Theorem 4.1, proved under standard Lean axioms.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`):
Algorithm 1 (`main.tex:628-663`) and Theorem 4.1 Step 1 (`main.tex:671-709`).

## Formalization Notes

In `main.tex:691`, $\mathcal{H}^{(k)}(t, \cdot)$ is treated as twice differentiable on an open
neighborhood of $U$; under `SSMMainAssumption`, `C^2` regularity on open `V_U ⊇ U` holds
pointwise in `ω`, while uniform bounds on $D_u, D_u^2$ are given on `[0, T] × \tilde{\Omega} × U`.
Applying the second-order Taylor lower bound pointwise in `ω` on `S.U ⊆ V_U` and integrating over
`S.μ` yields `StrongConcaveOn S.U` and `HasFDerivWithinAt` on `S.U` without extra assumptions.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Strong Concavity Constant `constLambda` and Pointwise Calculus -/

section HamiltonianCalculus

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

/-- Strong concavity parameter $\lambda := 2 \beta - M_P (H_A M_X + H_B)$ (`main.tex:701`). -/
noncomputable def constLambda (M_out M_A M_B : ℝ) : ℝ :=
  2 * S.β - constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S)

theorem constLambda_def (M_out M_A M_B : ℝ) : constLambda S M_out M_A M_B =
    2 * S.β - constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) := by rfl

/-- Pointwise integrand of `ssmHamiltonian S x_t p_t u t` at `ω : ↥S.ΩSet`. -/
noncomputable def ssmHamIntegrand (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : ↥S.ΩSet) : ℝ :=
  ⟪p_t ω, matVec (S.A t ω.1 u) (x_t ω) + S.B t ω.1 u⟫_ℝ -
    S.α * ‖matVec S.C (x_t ω) - ssmTargetAt S ω.1 t‖ ^ 2 - S.β * ‖u‖ ^ 2

@[simp] theorem ssmHamIntegrand_apply (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : ↥S.ΩSet) : ssmHamIntegrand S x_t p_t u t ω =
      ⟪p_t ω, matVec (S.A t ω.1 u) (x_t ω) + S.B t ω.1 u⟫_ℝ -
        S.α * ‖matVec S.C (x_t ω) - ssmTargetAt S ω.1 t‖ ^ 2 - S.β * ‖u‖ ^ 2 := by rfl

theorem ssmHamiltonian_eq_integral_ssmHamIntegrand
    (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ssmHamiltonian S x_t p_t u t = ∫ ω : ↥S.ΩSet, ssmHamIntegrand S x_t p_t u t ω ∂S.μ := by
  rw [ssmHamiltonian_apply]; rfl

/-- Pointwise `u`-gradient integrand of `ssmHamiltonian` at `ω : ↥S.ΩSet`. -/
noncomputable def ssmHamGradIntegrand (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : ↥S.ΩSet) : EuclideanSpace ℝ (Fin m) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((innerSL ℝ (p_t ω)).comp
    ((matVecApplyCLM (x_t ω)).comp (fderiv ℝ (fun v ↦ S.A t ω.1 v) u) +
      fderiv ℝ (fun v ↦ S.B t ω.1 v) u)) - (2 * S.β) • u

theorem ssmHamGradIntegrand_def (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : ↥S.ΩSet) : ssmHamGradIntegrand S x_t p_t u t ω =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((innerSL ℝ (p_t ω)).comp
        ((matVecApplyCLM (x_t ω)).comp (fderiv ℝ (fun v ↦ S.A t ω.1 v) u) +
          fderiv ℝ (fun v ↦ S.B t ω.1 v) u)) - (2 * S.β) • u := by rfl

/-- Expectation gradient $\nabla_u H(x_t, p_t, u, t)$ of `ssmHamiltonian` wrt `u`. -/
noncomputable def gradUHamiltonian (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∫ ω : ↥S.ΩSet, ssmHamGradIntegrand S x_t p_t u t ω ∂S.μ

theorem gradUHamiltonian_def (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : gradUHamiltonian S x_t p_t t u =
      ∫ ω : ↥S.ΩSet, ssmHamGradIntegrand S x_t p_t u t ω ∂S.μ := by rfl

private lemma innerSL_ssmHamGradIntegrand {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} {t : ℝ} {ω : ↥S.ΩSet} :
    innerSL ℝ (ssmHamGradIntegrand S x_t p_t u t ω) =
      (innerSL ℝ (p_t ω)).comp ((matVecApplyCLM (x_t ω)).comp
        (fderiv ℝ (fun v ↦ S.A t ω.1 v) u) + fderiv ℝ (fun v ↦ S.B t ω.1 v) u) -
        (2 * S.β) • innerSL ℝ u := by
  ext w; simp only [ssmHamGradIntegrand_def, innerSL_apply_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, sub_apply, smul_apply, smul_eq_mul]
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m)),
    LinearIsometryEquiv.apply_symm_apply]

private lemma hasFDerivAt_fderiv_clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V : Set E} (hV : IsOpen V) (T : F →L[ℝ] G) {g : E → F} (hg : ContDiffOn ℝ 2 g V)
    {z : E} (hz : z ∈ V) : HasFDerivAt (fderiv ℝ (fun u ↦ T (g u)))
      ((ContinuousLinearMap.compL ℝ E F G T).comp (fderiv ℝ (fderiv ℝ g) z)) z := by
  have hev : fderiv ℝ (fun u ↦ T (g u)) =ᶠ[𝓝 z] fun u ↦ T.comp (fderiv ℝ g u) := by
    filter_upwards [hV.mem_nhds hz] with u hu
    exact (T.hasFDerivAt.comp u ((hg.differentiableOn (by decide) u hu).differentiableAt
      (hV.mem_nhds hu)).hasFDerivAt).fderiv
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) z := ((hg.contDiffAt
    (hV.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.compL ℝ E F G T).hasFDerivAt.comp z
    hdg.hasFDerivAt).congr_of_eventuallyEq hev

/-- `u ↦ ssmHamIntegrand S x_t p_t u t ω` is `C^2` on `V_U` when `A, B` are `C^2` on `V_U`. -/
theorem contDiffOn_ssmHamIntegrand {V_U : Set (EuclideanSpace ℝ (Fin m))}
    (t : ℝ) (ω : ↥S.ΩSet) (hA : ContDiffOn ℝ 2 (fun u ↦ S.A t ω.1 u) V_U)
    (hB : ContDiffOn ℝ 2 (fun u ↦ S.B t ω.1 u) V_U)
    (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ 2 (fun u ↦ ssmHamIntegrand S x_t p_t u t ω) V_U := by
  have h1 := (innerSL ℝ (p_t ω)).contDiff.comp_contDiffOn
    (((matVecApplyCLM (x_t ω)).contDiff.comp_contDiffOn hA).add hB)
  rw [show (fun u ↦ ssmHamIntegrand S x_t p_t u t ω) = fun u ↦ (innerSL ℝ (p_t ω))
      (matVecApplyCLM (x_t ω) (S.A t ω.1 u) + S.B t ω.1 u) -
        S.α * ‖matVec S.C (x_t ω) - ssmTargetAt S ω.1 t‖ ^ 2 - S.β * ‖u‖ ^ 2 from
    funext fun u ↦ by simp [ssmHamIntegrand_apply, matVecApplyCLM_apply]]
  exact (h1.sub contDiffOn_const).sub (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn

private lemma hasFDerivAt_beta_norm_sq (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) ↦ c * ‖v‖ ^ 2) ((2 * c) • innerSL ℝ u) u := by
  rw [show (fun v : EuclideanSpace ℝ (Fin m) ↦ c * ‖v‖ ^ 2) = fun v ↦ c * ⟪v, v⟫_ℝ from
    funext fun v ↦ by rw [real_inner_self_eq_norm_sq]]
  exact (((hasFDerivAt_id (𝕜 := ℝ) u).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) u)).const_mul
    c).congr_fderiv (by ext w; simp [fderivInnerCLM_apply, real_inner_comm w u]; ring)

/-- Exact first Fr\'echet derivative of `ssmHamIntegrand` wrt `u` on `V_U`. -/
theorem hasFDerivAt_ssmHamIntegrand {V_U : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V_U)
    (t : ℝ) (ω : ↥S.ΩSet) (hA : ContDiffOn ℝ 2 (fun u ↦ S.A t ω.1 u) V_U)
    (hB : ContDiffOn ℝ 2 (fun u ↦ S.B t ω.1 u) V_U)
    (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ V_U) : HasFDerivAt (fun v ↦ ssmHamIntegrand S x_t p_t v t ω)
      (innerSL ℝ (ssmHamGradIntegrand S x_t p_t u t ω)) u := by
  have h1 := (innerSL ℝ (p_t ω)).hasFDerivAt.comp u (((matVecApplyCLM (x_t ω)).hasFDerivAt.comp u
    ((hA.differentiableOn (by decide) u hu).differentiableAt (hV.mem_nhds hu)).hasFDerivAt).add
    ((hB.differentiableOn (by decide) u hu).differentiableAt (hV.mem_nhds hu)).hasFDerivAt)
  rw [show (fun v ↦ ssmHamIntegrand S x_t p_t v t ω) =
      ((fun v ↦ (innerSL ℝ (p_t ω)) (matVecApplyCLM (x_t ω) (S.A t ω.1 v) + S.B t ω.1 v)) -
        fun _ ↦ S.α * ‖matVec S.C (x_t ω) - ssmTargetAt S ω.1 t‖ ^ 2) -
        fun v ↦ S.β * ‖v‖ ^ 2 from by ext v; simp [ssmHamIntegrand_apply, matVecApplyCLM_apply]]
  refine ((h1.sub (hasFDerivAt_const _ u)).sub (hasFDerivAt_beta_norm_sq S.β u)).congr_fderiv ?_
  rw [innerSL_ssmHamGradIntegrand]; ext w; simp

/-- Second Fr\'echet derivative of `-ssmHamIntegrand` wrt `u` on `V_U` at `(v, w)`. -/
theorem fderiv_fderiv_neg_ssmHamIntegrand {V_U : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V_U)
    (t : ℝ) (ω : ↥S.ΩSet) (hA : ContDiffOn ℝ 2 (fun u ↦ S.A t ω.1 u) V_U)
    (hB : ContDiffOn ℝ 2 (fun u ↦ S.B t ω.1 u) V_U)
    (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ V_U) (v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ -ssmHamIntegrand S x_t p_t z t ω)) u v w =
      2 * S.β * ⟪v, w⟫_ℝ - ⟪p_t ω,
        matVec (fderiv ℝ (fderiv ℝ (fun z ↦ S.A t ω.1 z)) u v w) (x_t ω) +
          fderiv ℝ (fderiv ℝ (fun z ↦ S.B t ω.1 z)) u v w⟫_ℝ := by
  let L_A := -(innerSL ℝ (p_t ω)).comp (matVecApplyCLM (x_t ω))
  let L_B := -(innerSL ℝ (p_t ω))
  let c₀ := S.α * ‖matVec S.C (x_t ω) - ssmTargetAt S ω.1 t‖ ^ 2
  have h1 : ∀ᶠ z in 𝓝 u, fderiv ℝ (fun y ↦ -ssmHamIntegrand S x_t p_t y t ω) z =
      fderiv ℝ (fun y ↦ L_A (S.A t ω.1 y)) z + fderiv ℝ (fun y ↦ L_B (S.B t ω.1 y)) z +
        (2 * S.β) • innerSL ℝ z := by
    filter_upwards [hV.mem_nhds hu] with z hz
    have hLA := L_A.hasFDerivAt.comp z
      ((hA.differentiableOn (by decide) z hz).differentiableAt (hV.mem_nhds hz)).hasFDerivAt
    have hLB := L_B.hasFDerivAt.comp z
      ((hB.differentiableOn (by decide) z hz).differentiableAt (hV.mem_nhds hz)).hasFDerivAt
    have hsum := (((hLA.add hLB).add_const c₀).add (hasFDerivAt_beta_norm_sq S.β z))
    rw [show (fun y ↦ -ssmHamIntegrand S x_t p_t y t ω) =
        ((fun x ↦ ((L_A ∘ fun u ↦ S.A t ω.1 u) + (L_B ∘ fun u ↦ S.B t ω.1 u)) x + c₀) +
          fun v ↦ S.β * ‖v‖ ^ 2) from
      funext fun y ↦ by simp [L_A, L_B, c₀, inner_add_right]; ring,
      hsum.fderiv, ← hLA.fderiv, ← hLB.fderiv]; rfl
  have hd2 := ((hasFDerivAt_fderiv_clm_comp hV L_A hA hu).add
    (hasFDerivAt_fderiv_clm_comp hV L_B hB hu)).add ((2 * S.β) • innerSL ℝ).hasFDerivAt
  rw [(hd2.congr_of_eventuallyEq h1).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    smul_apply, smul_eq_mul, L_A, L_B, neg_apply, matVecApplyCLM_apply, inner_add_right]
  rw [innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply]; ring

end HamiltonianCalculus

/-! ### 2. Strong Concavity and Domain-Restricted Derivative of `ssmHamiltonian` -/

section StrongConcavityHamiltonian

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

private lemma norm_fderiv_fderiv_apply_apply_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (z v w : E) :
    ‖fderiv ℝ (fderiv ℝ g) z v w‖ ≤ ‖iteratedFDeriv ℝ 2 g z‖ * ‖v‖ * ‖w‖ := by
  rw [show fderiv ℝ (fderiv ℝ g) z v w = iteratedFDeriv ℝ 2 g z ![v, w] from
    by rw [iteratedFDeriv_two_apply]; rfl]
  exact ((iteratedFDeriv ℝ 2 g z).le_opNorm ![v, w]).trans_eq
    (by simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc])

private lemma abs_inner_hessian_ssmHam_le (h : SSMRepairedAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) (ω : ↥S.ΩSet)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_bd : ∀ η, ‖x_t η‖ ≤ constMX S M_A M_B) (hp_bd : ∀ η, ‖p_t η‖ ≤ constMP S M_out M_A M_B)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) (v w : EuclideanSpace ℝ (Fin m)) :
    |⟪p_t ω, matVec (fderiv ℝ (fderiv ℝ (fun z ↦ S.A t ω.1 z)) u v w) (x_t ω) +
        fderiv ℝ (fderiv ℝ (fun z ↦ S.B t ω.1 z)) u v w⟫_ℝ| ≤
      constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) * ‖v‖ * ‖w‖ := by
  have hA2 := (norm_fderiv_fderiv_apply_apply_le (fun z ↦ S.A t ω.1 z) u v w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h.norm_iteratedFDeriv_two_A_le ht (S.hΩ_sub ω.prop) hu) (norm_nonneg v)) (norm_nonneg w))
  have hB2 := (norm_fderiv_fderiv_apply_apply_le (fun z ↦ S.B t ω.1 z) u v w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h.norm_iteratedFDeriv_two_B_le ht (S.hΩ_sub ω.prop) hu) (norm_nonneg v)) (norm_nonneg w))
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hp_bd ω) ((norm_add_le _ _).trans
    (add_le_add ((norm_matVec_le _ _).trans (mul_le_mul hA2 (hx_bd ω) (norm_nonneg _)
      (mul_nonneg (mul_nonneg h.constHA_nonneg (norm_nonneg _)) (norm_nonneg _)))) hB2))
    (norm_nonneg _) h.constMP_nonneg).trans_eq (by ring))

/-- Pointwise Hessian coercivity of `-ssmHamIntegrand` on `S.U`. -/
theorem constLambda_mul_norm_sq_le_fderiv_fderiv_neg_ssmHamIntegrand
    (h : SSMRepairedAssumption S M_out M_A M_B) {V_U : Set (EuclideanSpace ℝ (Fin m))}
    (hV : IsOpen V_U) (hUV : S.U ⊆ V_U) {t : ℝ} (ht : t ∈ Icc 0 S.T) (ω : ↥S.ΩSet)
    (hA : ContDiffOn ℝ 2 (fun u ↦ S.A t ω.1 u) V_U)
    (hB : ContDiffOn ℝ 2 (fun u ↦ S.B t ω.1 u) V_U)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_bd : ∀ η, ‖x_t η‖ ≤ constMX S M_A M_B) (hp_bd : ∀ η, ‖p_t η‖ ≤ constMP S M_out M_A M_B)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) (v : EuclideanSpace ℝ (Fin m)) :
    constLambda S M_out M_A M_B * ‖v‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (fun z ↦ -ssmHamIntegrand S x_t p_t z t ω)) u v v := by
  rw [fderiv_fderiv_neg_ssmHamIntegrand S hV t ω hA hB x_t p_t (hUV hu) v v,
    real_inner_self_eq_norm_sq, constLambda_def]
  linarith [(abs_le.1 (abs_inner_hessian_ssmHam_le S h ht ω hx_bd hp_bd hu v v)).2]

private lemma norm_fderiv_fderiv_ssmHamIntegrand_le
    (h : SSMRepairedAssumption S M_out M_A M_B) {V_U : Set (EuclideanSpace ℝ (Fin m))}
    (hV : IsOpen V_U) (hUV : S.U ⊆ V_U) {t : ℝ} (ht : t ∈ Icc 0 S.T) (ω : ↥S.ΩSet)
    (hA : ContDiffOn ℝ 2 (fun u ↦ S.A t ω.1 u) V_U)
    (hB : ContDiffOn ℝ 2 (fun u ↦ S.B t ω.1 u) V_U)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_bd : ∀ η, ‖x_t η‖ ≤ constMX S M_A M_B) (hp_bd : ∀ η, ‖p_t η‖ ≤ constMP S M_out M_A M_B)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ ssmHamIntegrand S x_t p_t z t ω)) u‖ ≤
      2 * S.β + constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) := by
  let M := 2 * S.β + constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S)
  have hM : 0 ≤ M := add_nonneg (mul_nonneg zero_le_two S.hβ.le) (mul_nonneg h.constMP_nonneg
    (add_nonneg (mul_nonneg h.constHA_nonneg h.constMX_pos.le) h.constHB_nonneg))
  have hfn : fderiv ℝ (fun z ↦ ssmHamIntegrand S x_t p_t z t ω) =
      -fderiv ℝ (fun z ↦ -ssmHamIntegrand S x_t p_t z t ω) := funext fun z ↦
    neg_eq_iff_eq_neg.mp (fderiv_neg (f := fun y ↦ ssmHamIntegrand S x_t p_t y t ω)).symm
  rw [hfn, fderiv_neg, norm_neg]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg v)) fun w ↦ ?_
  rw [fderiv_fderiv_neg_ssmHamIntegrand S hV t ω hA hB x_t p_t (hUV hu) v w, Real.norm_eq_abs]
  have hvw : |2 * S.β * ⟪v, w⟫_ℝ| ≤ 2 * S.β * ‖v‖ * ‖w‖ := by
    rw [abs_mul, abs_of_nonneg (by linarith [S.hβ])]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w)
      (by linarith [S.hβ])).trans_eq (by ring)
  exact (abs_sub _ _).trans ((add_le_add hvw
    (abs_inner_hessian_ssmHam_le S h ht ω hx_bd hp_bd hu v w)).trans_eq (by ring))

/-- Any continuous function on compact `↥S.ΩSet` is `AEStronglyMeasurable` wrt `S.μ`. -/
lemma aesm_of_continuous_omega (h : SSMRepairedAssumption S M_out M_A M_B)
    {E : Type*} [NormedAddCommGroup E] {g : ↥S.ΩSet → E} (hg : Continuous g) :
    AEStronglyMeasurable g S.μ := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  have : CompactSpace ↥S.ΩSet := isCompact_iff_compactSpace.mp h.isCompact_omega
  exact aestronglyMeasurable_iff_aemeasurable_separable.mpr
    ⟨hg.measurable.aemeasurable, range g, image_univ ▸ (isCompact_univ.image hg).isSeparable,
      Eventually.of_forall fun ω ↦ mem_range_self ω⟩

lemma integrable_ssmHamIntegrand (h : SSMRepairedAssumption S M_out M_A M_B)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_m : AEStronglyMeasurable x_t S.μ) (hp_m : AEStronglyMeasurable p_t S.μ)
    (hx_bd : ∀ ω, ‖x_t ω‖ ≤ constMX S M_A M_B) (hp_bd : ∀ ω, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    Integrable (fun ω : ↥S.ΩSet ↦ ssmHamIntegrand S x_t p_t u t ω) S.μ := by
  have : IsProbabilityMeasure S.μ := S.isProb
  have hp_c : Continuous fun ω : ↥S.ΩSet ↦ (t, ω.1, u) :=
    continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const)
  have hCx : AEStronglyMeasurable (fun ω : ↥S.ΩSet ↦ matVec S.C (x_t ω)) S.μ := by
    simp_rw [matVec_def]; exact (matVecLI S.C).continuous.comp_aestronglyMeasurable hx_m
  have hAm := aesm_of_continuous_omega S h (h.continuous_A.comp_continuous hp_c
    fun ω ↦ ⟨ht, S.hΩ_sub ω.prop, hu⟩)
  have hBm := aesm_of_continuous_omega S h (h.continuous_B.comp_continuous hp_c
    fun ω ↦ ⟨ht, S.hΩ_sub ω.prop, hu⟩)
  have hFm := aesm_of_continuous_omega S h ((continuousOn_ssmTargetAt_prod h).comp_continuous
    (continuous_const.prodMk continuous_subtype_val) fun ω ↦ ⟨ht, S.hΩ_sub ω.prop⟩)
  refine Integrable.of_bound ((((continuous_inner (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n))).comp_aestronglyMeasurable (hp_m.prodMk
      (((continuous_matVec (p := n) (q := n)).comp_aestronglyMeasurable (hAm.prodMk hx_m)).add
        hBm))).sub (((continuous_norm.comp_aestronglyMeasurable (hCx.sub hFm)).pow 2).const_mul
      S.α)).sub aestronglyMeasurable_const) (constMP S M_out M_A M_B *
        (M_A * constMX S M_A M_B + M_B) + S.α * (‖S.C‖ * constMX S M_A M_B + M_out) ^ 2 +
      S.β * ‖u‖ ^ 2) (Eventually.of_forall fun ω ↦ ?_)
  have hω := S.hΩ_sub ω.prop
  have hF : ‖ssmTargetAt S ω.1 t‖ ≤ M_out := by
    rw [ssmTargetAt_of_mem S ω.1 ht]
    exact (ContinuousMap.norm_coe_le_norm (S.FTarget ω.1) ⟨t, ht⟩).trans
      (h.bound_out (S.FTarget ω.1) (S.hF_maps hω))
  have h1 := (abs_real_inner_le_norm _ _).trans (mul_le_mul (hp_bd ω) ((norm_add_le _ _).trans
    (add_le_add ((norm_matVec_le _ _).trans (mul_le_mul (h.bound_A t ht ω.1 hω u hu) (hx_bd ω)
      (norm_nonneg _) h.hM_A_pos.le)) (h.bound_B t ht ω.1 hω u hu)))
    (norm_nonneg _) h.constMP_nonneg)
  have h2 : |S.α * ‖matVec S.C (x_t ω) - ssmTargetAt S ω.1 t‖ ^ 2| ≤
      S.α * (‖S.C‖ * constMX S M_A M_B + M_out) ^ 2 :=
    (abs_of_nonneg (mul_nonneg S.hα.le (sq_nonneg _))).symm ▸ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ((norm_matVec_le _
        _).trans (mul_le_mul_of_nonneg_left (hx_bd ω) (norm_nonneg _))) hF)) 2) S.hα.le
  rw [ssmHamIntegrand_apply, Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2))
    (le_of_eq (abs_of_nonneg (mul_nonneg S.hβ.le (sq_nonneg _)))))

theorem norm_ssmHamGradIntegrand_le (h : SSMRepairedAssumption S M_out M_A M_B)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_bd : ∀ ω, ‖x_t ω‖ ≤ constMX S M_A M_B) (hp_bd : ∀ ω, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U)
    (ω : ↥S.ΩSet) : ‖ssmHamGradIntegrand S x_t p_t u t ω‖ ≤
      constMP S M_out M_A M_B * (constMX S M_A M_B * constGA S + constGB S) + 2 * S.β * ‖u‖ := by
  have hω := S.hΩ_sub ω.prop
  have hp_sl : ‖innerSL ℝ (p_t ω)‖ ≤ constMP S M_out M_A M_B :=
    (((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).le_opNorm (p_t ω)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ))).trans (hp_bd ω)
  have hdual : ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      ((innerSL ℝ (p_t ω)).comp ((matVecApplyCLM (x_t ω)).comp
        (fderiv ℝ (fun v ↦ S.A t ω.1 v) u) + fderiv ℝ (fun v ↦ S.B t ω.1 v) u))‖ ≤
      constMP S M_out M_A M_B * (constMX S M_A M_B * constGA S + constGB S) := by
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hp_sl ((norm_add_le _ _).trans
      (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        ((norm_matVecApplyCLM_le _).trans (hx_bd ω)) (h.norm_fderiv_A_le ht hω hu)
        (norm_nonneg _) h.constMX_pos.le)) (h.norm_fderiv_B_le ht hω hu)))
      (norm_nonneg _) h.constMP_nonneg)
  rw [ssmHamGradIntegrand_def]; exact (norm_sub_le _ _).trans (add_le_add hdual
    (le_of_eq (by rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hβ])])))

lemma integrable_ssmHamGradIntegrand (h : SSMRepairedAssumption S M_out M_A M_B)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_m : AEStronglyMeasurable x_t S.μ) (hp_m : AEStronglyMeasurable p_t S.μ)
    (hx_bd : ∀ ω, ‖x_t ω‖ ≤ constMX S M_A M_B) (hp_bd : ∀ ω, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    Integrable (fun ω : ↥S.ΩSet ↦ ssmHamGradIntegrand S x_t p_t u t ω) S.μ := by
  have : IsProbabilityMeasure S.μ := S.isProb
  have hp_c : Continuous fun ω : ↥S.ΩSet ↦ (t, ω.1, u) :=
    continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const)
  let cL₁ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
    (Matrix (Fin n) (Fin n) ℝ) (EuclideanSpace ℝ (Fin n))
  let cL₂ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) ℝ
  have hduA := aesm_of_continuous_omega S h (h.continuous_duA.comp_continuous hp_c
    fun ω ↦ ⟨ht, S.hΩ_sub ω.prop, hu⟩)
  have hduB := aesm_of_continuous_omega S h (h.continuous_duB.comp_continuous hp_c
    fun ω ↦ ⟨ht, S.hΩ_sub ω.prop, hu⟩)
  have hcomp1 := cL₁.continuous₂.comp_aestronglyMeasurable
    (((matVecApplyCLM (p := n) (q := n)).continuous.comp_aestronglyMeasurable hx_m).prodMk hduA)
  have hcomp2 := cL₂.continuous₂.comp_aestronglyMeasurable
    (((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp_aestronglyMeasurable
      hp_m).prodMk (hcomp1.add hduB))
  exact Integrable.of_bound (((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin m))).symm.continuous.comp_aestronglyMeasurable hcomp2).sub
      aestronglyMeasurable_const)
    (constMP S M_out M_A M_B * (constMX S M_A M_B * constGA S + constGB S) + 2 * S.β * ‖u‖)
    (Eventually.of_forall fun ω ↦ norm_ssmHamGradIntegrand_le S h hx_bd hp_bd ht hu ω)

/-- Domain-restricted Fr\'echet derivative `HasFDerivWithinAt` of `ssmHamiltonian` on `S.U`. -/
theorem hasFDerivWithinAt_ssmHamiltonian (h : SSMRepairedAssumption S M_out M_A M_B)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_m : AEStronglyMeasurable x_t S.μ) (hp_m : AEStronglyMeasurable p_t S.μ)
    (hx_bd : ∀ ω, ‖x_t ω‖ ≤ constMX S M_A M_B) (hp_bd : ∀ ω, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    HasFDerivWithinAt (fun v ↦ ssmHamiltonian S x_t p_t v t)
      (innerSL ℝ (gradUHamiltonian S x_t p_t t u)) S.U u := by
  have : IsProbabilityMeasure S.μ := S.isProb
  obtain ⟨V_U, hV, hUV, hC2⟩ := h.exists_open_contDiff_u
  let M := 2 * S.β + constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S)
  have hM_nn : 0 ≤ M := by
    have := S.hβ.le; have := h.constMP_nonneg; have := h.constHA_nonneg
    have := h.constMX_pos.le; have := h.constHB_nonneg; positivity
  have hrem_bd : ∀ v ∈ S.U, ‖ssmHamiltonian S x_t p_t v t - ssmHamiltonian S x_t p_t u t -
      innerSL ℝ (gradUHamiltonian S x_t p_t t u) (v - u)‖ ≤ (M / 2) * ‖v - u‖ ^ 2 := fun v hv ↦ by
    have hv_i := integrable_ssmHamIntegrand S h hx_m hp_m hx_bd hp_bd ht hv
    have hu_i := integrable_ssmHamIntegrand S h hx_m hp_m hx_bd hp_bd ht hu
    have hg_i := integrable_ssmHamGradIntegrand S h hx_m hp_m hx_bd hp_bd ht hu
    have hlin_i : Integrable (fun ω ↦ ⟪ssmHamGradIntegrand S x_t p_t u t ω, v - u⟫_ℝ) S.μ := by
      simpa only [innerSL_apply_apply, real_inner_comm (v - u)] using
        (innerSL ℝ (v - u)).integrable_comp hg_i
    have hinner_eq : innerSL ℝ (gradUHamiltonian S x_t p_t t u) (v - u) =
        ∫ ω : ↥S.ΩSet, ⟪ssmHamGradIntegrand S x_t p_t u t ω, v - u⟫_ℝ ∂S.μ := by
      simpa only [gradUHamiltonian_def, innerSL_apply_apply, real_inner_comm] using
        ((innerSL ℝ (v - u)).integral_comp_comm hg_i).symm
    have hsub_i : Integrable (fun ω ↦ ssmHamIntegrand S x_t p_t v t ω -
        ssmHamIntegrand S x_t p_t u t ω) S.μ := hv_i.sub hu_i
    rw [ssmHamiltonian_eq_integral_ssmHamIntegrand, ssmHamiltonian_eq_integral_ssmHamIntegrand,
      hinner_eq, ← integral_sub hv_i hu_i, ← integral_sub hsub_i hlin_i]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa [integral_const, probReal_univ, one_smul] using integral_mono (hsub_i.sub hlin_i).norm
      (integrable_const ((M / 2) * ‖v - u‖ ^ 2)) fun ω ↦ by
        obtain ⟨hA, hB⟩ := hC2 t ht ω.1 (S.hΩ_sub ω.prop)
        have hte :=
          (hasFDerivAt_ssmHamIntegrand S hV t ω hA hB x_t p_t (hUV hu)).taylorRemainder_eq v
        simp only [innerSL_apply_apply] at hte; simp only [Pi.sub_apply] at hte ⊢; rw [← hte]
        exact Convex.norm_taylorRemainder_le_of_convex hV
          (contDiffOn_ssmHamIntegrand S t ω hA hB x_t p_t) h.convex_U hUV (fun z hz ↦
            norm_fderiv_fderiv_ssmHamIntegrand_le S h hV hUV ht ω hA hB hx_bd hp_bd hz) hv hu
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨2 * c / (M + 1), by positivity, fun v hv hvU ↦ (hrem_bd v hvU).trans ?_⟩
  have h1 : (M / 2) * ‖v - u‖ ≤ c := by
    have : ‖v - u‖ ≤ 2 * c / (M + 1) := (dist_eq_norm v u ▸ hv).le
    calc (M / 2) * ‖v - u‖ ≤ ((M + 1) / 2) * ‖v - u‖ := by gcongr; linarith
      _ ≤ ((M + 1) / 2) * (2 * c / (M + 1)) := by gcongr
      _ = c := by field_simp [show M + 1 ≠ 0 by linarith]
  calc (M / 2) * ‖v - u‖ ^ 2 = ((M / 2) * ‖v - u‖) * ‖v - u‖ := by ring
    _ ≤ c * ‖v - u‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Continuity of `u ↦ ssmHamiltonian S x_t p_t u t` on `S.U`. -/
theorem continuousOn_ssmHamiltonian (h : SSMRepairedAssumption S M_out M_A M_B)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_m : AEStronglyMeasurable x_t S.μ) (hp_m : AEStronglyMeasurable p_t S.μ)
    (hx_bd : ∀ ω, ‖x_t ω‖ ≤ constMX S M_A M_B) (hp_bd : ∀ ω, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) : ContinuousOn (fun v ↦ ssmHamiltonian S x_t p_t v t) S.U :=
  fun _ hu ↦ (hasFDerivWithinAt_ssmHamiltonian S h hx_m hp_m hx_bd hp_bd ht hu).continuousWithinAt

/-- Strong convexity of `-ssmHamiltonian S x_t p_t · t` on `S.U` with parameter `constLambda`. -/
theorem strongConvexOn_neg_ssmHamiltonian (h : SSMRepairedAssumption S M_out M_A M_B)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_m : AEStronglyMeasurable x_t S.μ) (hp_m : AEStronglyMeasurable p_t S.μ)
    (hx_bd : ∀ ω, ‖x_t ω‖ ≤ constMX S M_A M_B) (hp_bd : ∀ ω, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) : StrongConvexOn S.U (constLambda S M_out M_A M_B)
      (fun u ↦ -ssmHamiltonian S x_t p_t u t) := by
  have : IsProbabilityMeasure S.μ := S.isProb
  obtain ⟨V_U, hV, hUV, hC2⟩ := h.exists_open_contDiff_u
  refine ⟨h.convex_U, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y; have hzU := h.convex_U hx hy ha hb hab
  have hxz : x - z = b • (x - y) := by dsimp only [z]; rw [show a = 1 - b by linarith]; module
  have hyz : y - z = (-a) • (x - y) := by dsimp only [z]; rw [show b = 1 - a by linarith]; module
  let c := a * b * (constLambda S M_out M_A M_B / 2 * ‖x - y‖ ^ 2)
  have hpt : ∀ ω : ↥S.ΩSet, -ssmHamIntegrand S x_t p_t z t ω ≤
      a * -ssmHamIntegrand S x_t p_t x t ω + b * -ssmHamIntegrand S x_t p_t y t ω - c := fun ω ↦ by
    obtain ⟨hA, hB⟩ := hC2 t ht ω.1 (S.hΩ_sub ω.prop)
    let η : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ -ssmHamIntegrand S x_t p_t u t ω
    have hq w (hw : w ∈ S.U) := Convex.quadratic_le_taylorRemainder_of_convex hV
      ((contDiffOn_ssmHamIntegrand S t ω hA hB x_t p_t).neg) h.convex_U hUV
      (fun w hw v ↦ constLambda_mul_norm_sq_le_fderiv_fderiv_neg_ssmHamIntegrand S h hV hUV ht ω
        hA hB hx_bd hp_bd hw v) hw hzU
    have htx := hq x hx; have hty := hq y hy; rw [Convex.taylorRemainder_def] at htx hty
    have hsum : a * fderiv ℝ η z (x - z) + b * fderiv ℝ η z (y - z) = 0 := by
      simpa only [map_add, map_smul, smul_eq_mul, map_zero] using congrArg (fderiv ℝ η z)
        (show a • (x - z) + b • (y - z) = 0 by rw [hxz, hyz]; module)
    have hquad : a * (constLambda S M_out M_A M_B / 2 * ‖x - z‖ ^ 2) +
        b * (constLambda S M_out M_A M_B / 2 * ‖y - z‖ ^ 2) = c := by
      rw [hxz, hyz, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hb, abs_neg, abs_of_nonneg ha]
      calc _ = (a * b * (a + b)) * (constLambda S M_out M_A M_B / 2 * ‖x - y‖ ^ 2) := by ring
        _ = c := by rw [hab, mul_one]
    have hmul := add_le_add (mul_le_mul_of_nonneg_left htx ha) (mul_le_mul_of_nonneg_left hty hb)
    linarith [show a * η z + b * η z = η z by rw [← add_mul, hab, one_mul]]
  let I : ∀ {u}, u ∈ S.U → Integrable (fun ω ↦ -ssmHamIntegrand S x_t p_t u t ω) S.μ :=
    fun hu ↦ (integrable_ssmHamIntegrand S h hx_m hp_m hx_bd hp_bd ht hu).neg
  have hsum_i := ((I hx).const_mul a).add ((I hy).const_mul b)
  dsimp only
  rw [show -ssmHamiltonian S x_t p_t z t = ∫ ω, -ssmHamIntegrand S x_t p_t z t ω ∂S.μ by
    rw [ssmHamiltonian_eq_integral_ssmHamIntegrand, ← integral_neg]]
  refine (integral_mono (I hzU) (hsum_i.sub (integrable_const c)) hpt).trans_eq ?_
  simp only [Pi.sub_apply]; rw [integral_sub hsum_i (integrable_const c)]; simp only [Pi.add_apply]
  rw [integral_add ((I hx).const_mul a) ((I hy).const_mul b), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_neg, integral_neg,
    smul_eq_mul, smul_eq_mul, ← ssmHamiltonian_eq_integral_ssmHamIntegrand,
    ← ssmHamiltonian_eq_integral_ssmHamIntegrand]

/-- Strong concavity of `ssmHamiltonian S x_t p_t · t` on `S.U` with parameter `constLambda`. -/
theorem strongConcaveOn_ssmHamiltonian (h : SSMRepairedAssumption S M_out M_A M_B)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_meas : AEStronglyMeasurable x_t S.μ) (hp_meas : AEStronglyMeasurable p_t S.μ)
    (hx_bd : ∀ ω, ‖x_t ω‖ ≤ constMX S M_A M_B) (hp_bd : ∀ ω, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    StrongConcaveOn S.U (constLambda S M_out M_A M_B) (fun u ↦ ssmHamiltonian S x_t p_t u t) :=
  Optimization.strongConcaveOn_iff_strongConvexOn_neg.2
    (strongConvexOn_neg_ssmHamiltonian S h hx_meas hp_meas hx_bd hp_bd ht)

end StrongConcavityHamiltonian

/-! ### 3. Domain-Restricted Variational Inequality and Argmax Selection -/

section DomainVariationalAndArgmax

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

/-- First-order variational inequality for `HasFDerivWithinAt` on a convex set `C`. -/
theorem inner_sub_nonpos_of_isMaxOn_within {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC : Convex ℝ C) {f : E → ℝ} {u gu : E}
    (hmax : IsMaxOn f C u) (hu : u ∈ C) (hd : HasFDerivWithinAt f (innerSL ℝ gu) C u) :
    ∀ v ∈ C, ⟪gu, v - u⟫_ℝ ≤ 0 := fun v hv ↦ by
  have hφ : HasDerivWithinAt (fun t : ℝ ↦ f (u + t • (v - u))) ⟪gu, v - u⟫_ℝ (Icc 0 1) 0 := by
    have hpath : HasDerivWithinAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) (Icc 0 1) 0 := by
      simpa using (((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).smul_const (v - u)).const_add u)
    simpa [Function.comp_def] using (show HasFDerivWithinAt f (innerSL ℝ gu) C
      (u + (0 : ℝ) • (v - u)) by simpa using hd).comp_hasDerivWithinAt 0 hpath
      fun _ ht ↦ hC.add_smul_sub_mem hu hv ht
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hφ.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one))) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  simp only [slope_def_field, sub_zero, zero_smul, add_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2
    (hmax (hC.add_smul_sub_mem hu hv (Ioo_subset_Icc_self ht)))) ht.1.le

/-- First-order quadratic upper bound from `StrongConcaveOn` and `HasFDerivWithinAt`. -/
theorem le_add_inner_sub_half_of_strongConcaveOn_within {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {μ : ℝ} {f : E → ℝ}
    (hf : StrongConcaveOn C μ f) {x y gx : E} (hx : x ∈ C) (hy : y ∈ C)
    (hd : HasFDerivWithinAt f (innerSL ℝ gx) C x) :
    f y ≤ f x + ⟪gx, y - x⟫_ℝ - (μ / 2) * ‖y - x‖ ^ 2 := by
  have hle := (Optimization.strongConcaveOn_iff_strongConvexOn_neg.1
    hf).add_add_le_of_hasFDerivWithinAt hx hy hd.neg
  simp only [Pi.neg_apply, neg_apply, innerSL_apply_apply] at hle; linarith

/-- Strong antimonotonicity from `StrongConcaveOn` and `HasFDerivWithinAt`. -/
theorem mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn_within {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {μ : ℝ} {f : E → ℝ}
    (hf : StrongConcaveOn C μ f) {x y gx gy : E} (hx : x ∈ C) (hy : y ∈ C)
    (hdx : HasFDerivWithinAt f (innerSL ℝ gx) C x)
    (hdy : HasFDerivWithinAt f (innerSL ℝ gy) C y) :
    μ * ‖y - x‖ ^ 2 ≤ -⟪gy - gx, y - x⟫_ℝ := by
  have h1 := le_add_inner_sub_half_of_strongConcaveOn_within hf hx hy hdx
  have h2 := le_add_inner_sub_half_of_strongConcaveOn_within hf hy hx hdy
  rw [show x - y = -(y - x) by abel, inner_neg_right, norm_neg] at h2
  rw [inner_sub_left]; linarith

/-- Pairwise maximizer stability from `StrongConcaveOn` and `HasFDerivWithinAt`. -/
theorem norm_sub_le_of_isMaxOn_within {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {μ : ℝ} {f₁ f₂ : E → ℝ} (hμ : 0 < μ) (hf₁ : StrongConcaveOn C μ f₁)
    {u₁ u₂ g₁u₁ g₁u₂ g₂u₂ : E} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C)
    (hmax₁ : IsMaxOn f₁ C u₁) (hmax₂ : IsMaxOn f₂ C u₂)
    (hd₁ : HasFDerivWithinAt f₁ (innerSL ℝ g₁u₁) C u₁)
    (hd₁₂ : HasFDerivWithinAt f₁ (innerSL ℝ g₁u₂) C u₂)
    (hd₂ : HasFDerivWithinAt f₂ (innerSL ℝ g₂u₂) C u₂) : ‖u₁ - u₂‖ ≤ ‖g₁u₂ - g₂u₂‖ / μ := by
  rw [le_div_iff₀' hμ]; by_cases heq : u₁ = u₂
  · simp [heq]
  · have ham := mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn_within hf₁ hu₁ hu₂ hd₁ hd₁₂
    rw [norm_sub_rev u₂ u₁] at ham
    have h1 := inner_sub_nonpos_of_isMaxOn_within hf₁.1 hmax₁ hu₁ hd₁ u₂ hu₂
    have h2 := inner_sub_nonpos_of_isMaxOn_within hf₁.1 hmax₂ hu₂ hd₂ u₁ hu₁
    have hneg : -⟪g₁u₂ - g₁u₁, u₂ - u₁⟫_ℝ =
        ⟪g₁u₁, u₂ - u₁⟫_ℝ + ⟪g₁u₂ - g₂u₂, u₁ - u₂⟫_ℝ + ⟪g₂u₂, u₁ - u₂⟫_ℝ := by
      rw [show u₂ - u₁ = -(u₁ - u₂) by abel, inner_sub_left, inner_sub_left, inner_neg_right,
        inner_neg_right]; ring
    have hcs := real_inner_le_norm (g₁u₂ - g₂u₂) (u₁ - u₂)
    exact le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using show
      μ * ‖u₁ - u₂‖ ^ 2 ≤ ‖g₁u₂ - g₂u₂‖ * ‖u₁ - u₂‖ by linarith)
      (norm_pos_iff.2 (sub_ne_zero.2 heq))

/-- Existence and uniqueness of the maximizer of `ssmHamiltonian` over `S.U`. -/
theorem existsUnique_isMaxOn_ssmHamiltonian (h : SSMRepairedAssumption S M_out M_A M_B)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_meas : AEStronglyMeasurable x_t S.μ) (hp_meas : AEStronglyMeasurable p_t S.μ)
    (hx_bd : ∀ ω, ‖x_t ω‖ ≤ constMX S M_A M_B) (hp_bd : ∀ ω, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) (hlam : 0 < constLambda S M_out M_A M_B) :
    ∃! u, u ∈ S.U ∧ IsMaxOn (fun v ↦ ssmHamiltonian S x_t p_t v t) S.U u :=
  Optimization.existsUnique_isMaxOn_of_strongConcaveOn h.nonempty_U h.isCompact_U.isClosed
    (continuousOn_ssmHamiltonian S h hx_meas hp_meas hx_bd hp_bd ht)
    (strongConcaveOn_ssmHamiltonian S h hx_meas hp_meas hx_bd hp_bd ht) hlam

/-- Unique maximizer $\arg\max_{u \in U} H(x_t, p_t, u, t)$ via `Classical.epsilon`. -/
noncomputable def ssmHamiltonianArgmax (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  Classical.epsilon (fun u ↦ u ∈ S.U ∧ IsMaxOn (fun v ↦ ssmHamiltonian S x_t p_t v t) S.U u)

theorem ssmHamiltonianArgmax_def (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ssmHamiltonianArgmax S x_t p_t t = Classical.epsilon
      (fun u ↦ u ∈ S.U ∧ IsMaxOn (fun v ↦ ssmHamiltonian S x_t p_t v t) S.U u) := by rfl

theorem ssmHamiltonianArgmax_mem (h : SSMRepairedAssumption S M_out M_A M_B)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_m : AEStronglyMeasurable x_t S.μ) (hp_m : AEStronglyMeasurable p_t S.μ)
    (hx_bd : ∀ ω, ‖x_t ω‖ ≤ constMX S M_A M_B) (hp_bd : ∀ ω, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) (hlam : 0 < constLambda S M_out M_A M_B) :
    ssmHamiltonianArgmax S x_t p_t t ∈ S.U :=
  (Classical.epsilon_spec (existsUnique_isMaxOn_ssmHamiltonian S h hx_m hp_m hx_bd hp_bd ht
    hlam).exists).1

theorem isMaxOn_ssmHamiltonianArgmax (h : SSMRepairedAssumption S M_out M_A M_B)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_m : AEStronglyMeasurable x_t S.μ) (hp_m : AEStronglyMeasurable p_t S.μ)
    (hx_bd : ∀ ω, ‖x_t ω‖ ≤ constMX S M_A M_B) (hp_bd : ∀ ω, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) (hlam : 0 < constLambda S M_out M_A M_B) :
    IsMaxOn (fun v ↦ ssmHamiltonian S x_t p_t v t) S.U (ssmHamiltonianArgmax S x_t p_t t) :=
  (Classical.epsilon_spec (existsUnique_isMaxOn_ssmHamiltonian S h hx_m hp_m hx_bd hp_bd ht
    hlam).exists).2

theorem ssmHamiltonianArgmax_eq_of_isMaxOn (h : SSMRepairedAssumption S M_out M_A M_B)
    {x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_m : AEStronglyMeasurable x_t S.μ) (hp_m : AEStronglyMeasurable p_t S.μ)
    (hx_bd : ∀ ω, ‖x_t ω‖ ≤ constMX S M_A M_B) (hp_bd : ∀ ω, ‖p_t ω‖ ≤ constMP S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) (hlam : 0 < constLambda S M_out M_A M_B)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ S.U)
    (hmax : IsMaxOn (fun w ↦ ssmHamiltonian S x_t p_t w t) S.U v) :
    v = ssmHamiltonianArgmax S x_t p_t t :=
  (existsUnique_isMaxOn_ssmHamiltonian S h hx_m hp_m hx_bd hp_bd ht hlam).unique ⟨hv, hmax⟩
    ⟨ssmHamiltonianArgmax_mem S h hx_m hp_m hx_bd hp_bd ht hlam,
      isMaxOn_ssmHamiltonianArgmax S h hx_m hp_m hx_bd hp_bd ht hlam⟩

/-- Continuity of `t ↦ ssmHamiltonianArgmax S (x t) (p t) t` on `[0, T]`. -/
theorem continuousOn_ssmHamiltonianArgmax (h : SSMRepairedAssumption S M_out M_A M_B)
    {x p : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_m : ∀ t ∈ Icc 0 S.T, AEStronglyMeasurable (x t) S.μ)
    (hp_m : ∀ t ∈ Icc 0 S.T, AEStronglyMeasurable (p t) S.μ)
    (hx_bd : ∀ t ∈ Icc 0 S.T, ∀ ω, ‖x t ω‖ ≤ constMX S M_A M_B)
    (hp_bd : ∀ t ∈ Icc 0 S.T, ∀ ω, ‖p t ω‖ ≤ constMP S M_out M_A M_B)
    (hx_c : ∀ ω, ContinuousOn (fun t ↦ x t ω) (Icc 0 S.T))
    (hp_c : ∀ ω, ContinuousOn (fun t ↦ p t ω) (Icc 0 S.T))
    (hlam : 0 < constLambda S M_out M_A M_B) :
    ContinuousOn (fun t ↦ ssmHamiltonianArgmax S (x t) (p t) t) (Icc 0 S.T) := by
  have : IsProbabilityMeasure S.μ := S.isProb
  intro t₀ ht₀; let u₀ := ssmHamiltonianArgmax S (x t₀) (p t₀) t₀
  have hu₀ := ssmHamiltonianArgmax_mem S h (hx_m t₀ ht₀) (hp_m t₀ ht₀) (hx_bd t₀ ht₀)
    (hp_bd t₀ ht₀) ht₀ hlam
  let C_bd := constMP S M_out M_A M_B * (constMX S M_A M_B * constGA S + constGB S) +
    2 * S.β * ‖u₀‖
  have hg_cont : ContinuousWithinAt
      (fun t ↦ gradUHamiltonian S (x t) (p t) t u₀) (Icc 0 S.T) t₀ := by
    refine continuousWithinAt_of_dominated
      (F := fun t ω ↦ ssmHamGradIntegrand S (x t) (p t) u₀ t ω) (bound := fun _ ↦ C_bd)
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (integrable_ssmHamGradIntegrand S h
        (hx_m t ht) (hp_m t ht) (hx_bd t ht) (hp_bd t ht) ht hu₀).aestronglyMeasurable)
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦ Eventually.of_forall fun ω ↦
        norm_ssmHamGradIntegrand_le S h (hx_bd t ht) (hp_bd t ht) ht hu₀ ω)
      (integrable_const C_bd) (Eventually.of_forall fun ω ↦ ?_)
    have hmap : ContinuousWithinAt (fun t : ℝ ↦ (t, ω.1, u₀)) (Icc 0 S.T) t₀ :=
      (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousWithinAt
    let cL₁ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
      (Matrix (Fin n) (Fin n) ℝ) (EuclideanSpace ℝ (Fin n))
    let cL₂ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) ℝ
    have hcomp1 := cL₁.continuous₂.continuousAt.comp_continuousWithinAt
      (((matVecApplyCLM (p := n) (q := n)).continuous.continuousAt.comp_continuousWithinAt
        (hx_c ω t₀ ht₀)).prodMk ((h.continuous_duA _ ⟨ht₀, S.hΩ_sub ω.prop, hu₀⟩).comp hmap
          fun _ ht ↦ ⟨ht, S.hΩ_sub ω.prop, hu₀⟩))
    have hcomp2 := cL₂.continuous₂.continuousAt.comp_continuousWithinAt
      (((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.continuousAt.comp_continuousWithinAt
        (hp_c ω t₀ ht₀)).prodMk (hcomp1.add ((h.continuous_duB _
          ⟨ht₀, S.hΩ_sub ω.prop, hu₀⟩).comp hmap fun _ ht ↦ ⟨ht, S.hΩ_sub ω.prop, hu₀⟩)))
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.continuousAt
      |>.comp_continuousWithinAt hcomp2).sub continuousWithinAt_const
  have hd : ∀ t ∈ Icc 0 S.T, ∀ {u}, u ∈ S.U → HasFDerivWithinAt
      (fun v ↦ ssmHamiltonian S (x t) (p t) v t)
      (innerSL ℝ (gradUHamiltonian S (x t) (p t) t u)) S.U u := fun t ht {_} hu ↦
    hasFDerivWithinAt_ssmHamiltonian S h (hx_m t ht) (hp_m t ht) (hx_bd t ht) (hp_bd t ht) ht hu
  let hm t ht := isMaxOn_ssmHamiltonianArgmax S h (hx_m t ht) (hp_m t ht) (hx_bd t ht)
    (hp_bd t ht) ht hlam
  have hlim := ((hg_cont.tendsto.sub (tendsto_const_nhds
    (x := gradUHamiltonian S (x t₀) (p t₀) t₀ u₀))).norm).div_const (constLambda S M_out M_A M_B)
  simp only [sub_self, norm_zero, zero_div] at hlim
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) (Eventually.mono self_mem_nhdsWithin fun t ht ↦ ?_) hlim)
  have hut := ssmHamiltonianArgmax_mem S h (hx_m t ht) (hp_m t ht) (hx_bd t ht) (hp_bd t ht) ht
    hlam
  exact norm_sub_le_of_isMaxOn_within hlam (strongConcaveOn_ssmHamiltonian S h (hx_m t ht)
    (hp_m t ht) (hx_bd t ht) (hp_bd t ht) ht) hut hu₀ (hm t ht) (hm t₀ ht₀) (hd t ht hut)
    (hd t ht hu₀) (hd t₀ ht₀ hu₀)

end DomainVariationalAndArgmax

/-! ### 4. Algorithm 1: Recursive Definition and Basic Properties -/

section Algorithm1

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

/-- `ssmForwardSol` is continuous in `ω ∈ ↥S.ΩSet` and hence `AEStronglyMeasurable` wrt `S.μ`. -/
lemma aesm_ssmForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl S.toEnsembleProblem u)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    AEStronglyMeasurable (fun ω : ↥S.ΩSet ↦ ssmForwardSol S h u hu ω.val t) S.μ :=
  aesm_of_continuous_omega S h ((continuousOn_ssmForwardSol_prod S h hu).comp_continuous
    (continuous_const.prodMk continuous_subtype_val) fun ω ↦ ⟨ht, S.hΩ_sub ω.prop⟩)

/-- `ssmAdjointSol` is continuous in `ω ∈ ↥S.ΩSet` and hence `AEStronglyMeasurable` wrt `S.μ`. -/
lemma aesm_ssmAdjointSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : IsAdmissibleControl S.toEnsembleProblem u)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    AEStronglyMeasurable (fun ω : ↥S.ΩSet ↦ ssmAdjointSol S h u hu ω.val t) S.μ :=
  aesm_of_continuous_omega S h ((continuousOn_ssmAdjointSol_prod S h hu).comp_continuous
    (continuous_const.prodMk continuous_subtype_val) fun ω ↦ ⟨ht, S.hΩ_sub ω.prop⟩)

private abbrev AdmCtrl (S : SSMProblem n m d d') := { u : ℝ → EuclideanSpace ℝ (Fin m) //
  ContinuousOn u (Icc 0 S.T) ∧ ∀ t ∈ Icc 0 S.T, u t ∈ S.U }

private noncomputable def ssmIterStep (h : SSMRepairedAssumption S M_out M_A M_B)
    (hlam : 0 < constLambda S M_out M_A M_B) (c : AdmCtrl S) : AdmCtrl S :=
  let hu := isAdmissibleControl_of_continuousOn c.2.1 c.2.2
  let x : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n) := fun t ω ↦ ssmForwardSol S h c.1 hu ω.val t
  let p : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n) := fun t ω ↦ ssmAdjointSol S h c.1 hu ω.val t
  let q := Set.projIcc 0 S.T S.hT.le
  ⟨fun t ↦ ssmHamiltonianArgmax S (x (q t : ℝ)) (p (q t : ℝ)) (q t : ℝ),
    ((continuousOn_ssmHamiltonianArgmax S h (fun _ ↦ aesm_ssmForwardSol S h hu)
      (fun _ ↦ aesm_ssmAdjointSol S h hu)
      (fun _ ht ω ↦ norm_ssmForwardSol_le_constMX S h hu ω.prop _ ht)
      (fun _ ht ω ↦ norm_ssmAdjointSol_le_constMP S h hu ω.prop _ ht)
      (fun ω ↦ continuousOn_ssmForwardSol S h hu (S.hΩ_sub ω.prop))
      (fun ω ↦ continuousOn_ssmAdjointSol S h hu (S.hΩ_sub ω.prop)) hlam).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := S.hT.le))) fun t ↦ (q t).prop
    ).continuousOn, fun t _ ↦ ssmHamiltonianArgmax_mem S h (aesm_ssmForwardSol S h hu (q t).prop)
      (aesm_ssmAdjointSol S h hu (q t).prop)
      (fun ω ↦ norm_ssmForwardSol_le_constMX S h hu ω.prop _ (q t).prop)
      (fun ω ↦ norm_ssmAdjointSol_le_constMP S h hu ω.prop _ (q t).prop) (q t).prop hlam⟩

variable (h : SSMRepairedAssumption S M_out M_A M_B) (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
  (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
  (hlam : 0 < constLambda S M_out M_A M_B)

private noncomputable def ssmIterRec : ℕ → AdmCtrl S
  | 0 => ⟨u₀, hu₀_cont, hu₀_U⟩
  | k + 1 => ssmIterStep S h hlam (ssmIterRec k)

/-- Control sequence `{u^{(k)}}` produced by Algorithm 1. -/
noncomputable def ssmIterControl (k : ℕ) : ℝ → EuclideanSpace ℝ (Fin m) :=
  (ssmIterRec S h u₀ hu₀_cont hu₀_U hlam k).1

theorem ssmIterControl_zero : ssmIterControl S h u₀ hu₀_cont hu₀_U hlam 0 = u₀ := by rfl

theorem continuousOn_ssmIterControl (k : ℕ) :
    ContinuousOn (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) (Icc 0 S.T) :=
  (ssmIterRec S h u₀ hu₀_cont hu₀_U hlam k).2.1

theorem mem_U_ssmIterControl (k : ℕ) :
    ∀ t ∈ Icc 0 S.T, ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t ∈ S.U :=
  (ssmIterRec S h u₀ hu₀_cont hu₀_U hlam k).2.2

theorem isAdmissibleControl_ssmIterControl (k : ℕ) :
    IsAdmissibleControl S.toEnsembleProblem (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) :=
  isAdmissibleControl_of_continuousOn (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
    (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)

/-- State trajectory ensemble `{x^{(k)}}` corresponding to `u^{(k)}` in Algorithm 1. -/
noncomputable def ssmIterState (k : ℕ) : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n) := fun t ω ↦
  ssmForwardSol S h (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
    (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) ω.val t

@[simp] theorem ssmIterState_apply (k : ℕ) (t : ℝ) (ω : ↥S.ΩSet) :
    ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t ω =
      ssmForwardSol S h (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) ω.val t := by rfl

/-- Adjoint trajectory ensemble `{p^{(k)}}` for `(u^{(k)}, x^{(k)})` in Algorithm 1. -/
noncomputable def ssmIterAdjoint (k : ℕ) : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n) := fun t ω ↦
  ssmAdjointSol S h (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
    (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) ω.val t

@[simp] theorem ssmIterAdjoint_apply (k : ℕ) (t : ℝ) (ω : ↥S.ΩSet) :
    ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t ω =
      ssmAdjointSol S h (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k)
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) ω.val t := by rfl

theorem ssmIterControl_succ (k : ℕ) (t : ℝ) :
    ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t = ssmHamiltonianArgmax S
      (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k (Set.projIcc 0 S.T S.hT.le t : ℝ))
      (ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k (Set.projIcc 0 S.T S.hT.le t : ℝ))
      (Set.projIcc 0 S.T S.hT.le t : ℝ) := by rfl

theorem ssmIterControl_succ_eq (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t = ssmHamiltonianArgmax S
      (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t)
      (ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t) t := by
  rw [ssmIterControl_succ, Set.projIcc_of_mem S.hT.le ht]

theorem isMaxOn_ssmIterControl_succ (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    IsMaxOn (fun u ↦ ssmHamiltonian S (ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t)
      (ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t) u t) S.U
      (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (k + 1) t) := by
  rw [ssmIterControl_succ_eq S h u₀ hu₀_cont hu₀_U hlam k ht]
  let hu := isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k
  exact isMaxOn_ssmHamiltonianArgmax S h (aesm_ssmForwardSol S h hu ht)
    (aesm_ssmAdjointSol S h hu ht) (fun ω ↦ norm_ssmForwardSol_le_constMX S h hu ω.prop t ht)
    (fun ω ↦ norm_ssmAdjointSol_le_constMP S h hu ω.prop t ht) ht hlam

theorem norm_ssmIterState_le_constMX (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S.T) (ω : ↥S.ΩSet) :
    ‖ssmIterState S h u₀ hu₀_cont hu₀_U hlam k t ω‖ ≤ constMX S M_A M_B :=
  norm_ssmForwardSol_le_constMX S h
    (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) ω.prop t ht

theorem norm_ssmIterAdjoint_le_constMP (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S.T) (ω : ↥S.ΩSet) :
    ‖ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam k t ω‖ ≤ constMP S M_out M_A M_B :=
  norm_ssmAdjointSol_le_constMP S h
    (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k) ω.prop t ht

end Algorithm1
end Papers.arxiv_2603_13587
