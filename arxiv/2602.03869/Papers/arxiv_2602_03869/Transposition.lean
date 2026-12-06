module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "On the commutation of
   variation and differentiation in nonholonomic Systems: A Chetaev-based approach",
   arXiv:2602.03869 (v1), https://arxiv.org/abs/2602.03869. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Transposition Rule and Variational Regimes for Nonholonomic Constraints

Formalization of Section 1 and Section 1.1 of Federico Talamucci, *"On the commutation of variation
and differentiation in nonholonomic Systems: A Chetaev-based approach"* (`arXiv:2602.03869v1`).

## Main declarations

- **Coordinate variations and Lagrangian derivative (Section 1)**:
  `Papers.arxiv_2602_03869.TangentCoord`,
  `Papers.arxiv_2602_03869.coordPartial`,
  `Papers.arxiv_2602_03869.timePartial`,
  `Papers.arxiv_2602_03869.posPartial`,
  `Papers.arxiv_2602_03869.velPartial`,
  `Papers.arxiv_2602_03869.chetaevVariation`,
  `Papers.arxiv_2602_03869.totalVariation`,
  `Papers.arxiv_2602_03869.lagrangianDeriv`,
  `Papers.arxiv_2602_03869.augmentedLagrangian`.
- **Commutation, transposition rule, and variational regimes (Section 1 & Section 1.1)**:
  `Papers.arxiv_2602_03869.commutation_of_path_family`,
  `Papers.arxiv_2602_03869.transposition_rule`,
  `Papers.arxiv_2602_03869.transposition_rule_of_path_family`,
  `Papers.arxiv_2602_03869.vakonomic_augmented_lagrangianDeriv`,
  `Papers.arxiv_2602_03869.vakonomic_lagrangianDeriv_expanded`,
  `Papers.arxiv_2602_03869.suslov_action_integrand`,
  `Papers.arxiv_2602_03869.holder_vakonomic_variation`,
  `Papers.arxiv_2602_03869.vakonomic_variation`,
  `Papers.arxiv_2602_03869.suslov_variation_defect`,
  `Papers.arxiv_2602_03869.suslov_commutation_necessity`,
  `Papers.arxiv_2602_03869.suslov_commutation_not_sufficient`.

## Source correspondence

* `derlagrarxiv.tex` (`arXiv:2602.03869v1`):
  - Section 1 (`\label{commrel}`, Eq. 7):
    `commutation_of_path_family`, `augmentedLagrangian`, `vakonomic_augmented_lagrangianDeriv`,
    `vakonomic_lagrangianDeriv_expanded`, `suslov_action_integrand`.
  - Section 1.1 (`\label{dcdef}`–`\label{transpruledvdc0}`, Remark 1):
    `chetaevVariation`, `totalVariation`, `lagrangianDeriv`, `transposition_rule`,
    `transposition_rule_of_path_family`, `holder_vakonomic_variation`, `vakonomic_variation`,
    `suslov_variation_defect`, `suslov_commutation_necessity`, `suslov_commutation_not_sufficient`.

## Formalization Notes

None in Section 1; see `README.md#formalization-notes` for Section 3.1 (Example 1), Section
3.1.3 (Example 4), Section 5, and Appendix A (Remark 4).
-/

public section

namespace Papers.arxiv_2602_03869

open Filter
open scoped Topology

section Variations

variable {n : ℕ}

/-- Configuration tangent space `Tℝⁿ ≅ ℝⁿ × ℝⁿ` pairing generalized positions and velocities. -/
abbrev TangentCoord (n : ℕ) := TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace n

/-- First-order coordinate partial derivative `∂f/∂qᵢ` on `ℝⁿ`. -/
noncomputable def coordPartial (f : TauCeti.CoordinateSpace n → ℝ)
    (q : TauCeti.CoordinateSpace n) (i : Fin n) : ℝ :=
  TauCeti.coordinateDeriv [i] f q

/-- Definitional formula for `coordPartial`. -/
theorem coordPartial_def (f : TauCeti.CoordinateSpace n → ℝ)
    (q : TauCeti.CoordinateSpace n) :
    coordPartial f q = fun i ↦ TauCeti.coordinateDeriv [i] f q := by
  rfl

/-- Coordinate evaluation of `coordPartial`. -/
@[simp, grind =]
theorem coordPartial_apply (f : TauCeti.CoordinateSpace n → ℝ)
    (q : TauCeti.CoordinateSpace n) (i : Fin n) :
    coordPartial f q i = TauCeti.coordinateDeriv [i] f q := by
  rfl

/-- Symmetry of second-order coordinate partial derivatives for `C²` functions on `ℝⁿ`. -/
theorem coordPartial_comm {f : TauCeti.CoordinateSpace n → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin n) (q : TauCeti.CoordinateSpace n) :
    coordPartial (fun x ↦ coordPartial f x j) q i =
      coordPartial (fun x ↦ coordPartial f x i) q j := by
  have h1 : (fun x ↦ coordPartial f x j) = TauCeti.coordinateDeriv [j] f :=
    funext fun x ↦ coordPartial_apply f x j
  have h2 : (fun x ↦ coordPartial f x i) = TauCeti.coordinateDeriv [i] f :=
    funext fun x ↦ coordPartial_apply f x i
  rw [coordPartial_apply, h1, ← TauCeti.coordinateDeriv_append [i] [j] f,
    coordPartial_apply, h2, ← TauCeti.coordinateDeriv_append [j] [i] f]
  exact TauCeti.coordinateDeriv_pair_comm hf i j q

/-- Partial derivative `∂g/∂t(t, q, v)` with respect to time `t`. -/
noncomputable def timePartial (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v : TauCeti.CoordinateSpace n) : ℝ :=
  deriv (fun s ↦ g s (q, v)) t

/-- Definitional formula for `timePartial`. -/
theorem timePartial_def (g : ℝ → TangentCoord n → ℝ) :
    timePartial g = fun t q v ↦ deriv (fun s ↦ g s (q, v)) t := by
  rfl

/-- Evaluation of `timePartial` at `(t, q, v)`. -/
@[simp, grind =]
theorem timePartial_apply (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v : TauCeti.CoordinateSpace n) :
    timePartial g t q v = deriv (fun s ↦ g s (q, v)) t := by
  rfl

/-- Position partial derivative `∂g/∂qᵢ(t, q, v)` at `(t, q, v)`. -/
noncomputable def posPartial (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v : TauCeti.CoordinateSpace n) (i : Fin n) : ℝ :=
  coordPartial (fun x ↦ g t (x, v)) q i

/-- Definitional formula for `posPartial`. -/
theorem posPartial_def (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v : TauCeti.CoordinateSpace n) :
    posPartial g t q v = fun i ↦ coordPartial (fun x ↦ g t (x, v)) q i := by
  rfl

/-- Coordinate evaluation of `posPartial`. -/
@[simp, grind =]
theorem posPartial_apply (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v : TauCeti.CoordinateSpace n) (i : Fin n) :
    posPartial g t q v i = coordPartial (fun x ↦ g t (x, v)) q i := by
  rfl

/-- Generalized-velocity partial derivative `∂g/∂vᵢ(t, q, v)` at `(t, q, v)`. -/
noncomputable def velPartial (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v : TauCeti.CoordinateSpace n) (i : Fin n) : ℝ :=
  coordPartial (fun w ↦ g t (q, w)) v i

/-- Definitional formula for `velPartial`. -/
theorem velPartial_def (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v : TauCeti.CoordinateSpace n) :
    velPartial g t q v = fun i ↦ coordPartial (fun w ↦ g t (q, w)) v i := by
  rfl

/-- Coordinate evaluation of `velPartial`. -/
@[simp, grind =]
theorem velPartial_apply (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v : TauCeti.CoordinateSpace n) (i : Fin n) :
    velPartial g t q v i = coordPartial (fun w ↦ g t (q, w)) v i := by
  rfl

/-- Chetaev virtual variation `δ^(c) g(t, q, v; δq) = ∑ i, (∂g/∂vᵢ)(t, q, v) δqᵢ`. -/
noncomputable def chetaevVariation (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v δq : TauCeti.CoordinateSpace n) : ℝ :=
  ∑ i : Fin n, velPartial g t q v i * δq i

/-- Definitional formula for `chetaevVariation`. -/
theorem chetaevVariation_def (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v : TauCeti.CoordinateSpace n) :
    chetaevVariation g t q v = fun δq ↦ ∑ i : Fin n, velPartial g t q v i * δq i := by
  rfl

/-- Evaluation of `chetaevVariation` on a virtual displacement `δq`. -/
@[simp, grind =]
theorem chetaevVariation_apply (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v δq : TauCeti.CoordinateSpace n) :
    chetaevVariation g t q v δq = ∑ i : Fin n, velPartial g t q v i * δq i := by
  rfl

/-- Total kinematic variation `δ^(v) g(t, q, v; δq, δv) = ∑ i, (∂g/∂qᵢ) δqᵢ + ∑ i, (∂g/∂vᵢ) δvᵢ`. -/
noncomputable def totalVariation (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v δq δv : TauCeti.CoordinateSpace n) : ℝ :=
  ∑ i : Fin n, posPartial g t q v i * δq i + ∑ i : Fin n, velPartial g t q v i * δv i

/-- Definitional formula for `totalVariation`. -/
theorem totalVariation_def (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v : TauCeti.CoordinateSpace n) :
    totalVariation g t q v = fun δq δv ↦
      ∑ i : Fin n, posPartial g t q v i * δq i + ∑ i : Fin n, velPartial g t q v i * δv i := by
  rfl

/-- Evaluation of `totalVariation` on `(δq, δv)`. -/
@[simp, grind =]
theorem totalVariation_apply (g : ℝ → TangentCoord n → ℝ) (t : ℝ)
    (q v δq δv : TauCeti.CoordinateSpace n) :
    totalVariation g t q v δq δv =
      ∑ i : Fin n, posPartial g t q v i * δq i + ∑ i : Fin n, velPartial g t q v i * δv i := by
  rfl

/-- The `i`-th Lagrangian derivative `𝒟ᵢ g(q, v)(t) = d/dt((∂g/∂vᵢ)(s, q(s), v(s)))(t) - ∂g/∂qᵢ`. -/
noncomputable def lagrangianDeriv (g : ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (i : Fin n) : ℝ :=
  deriv (fun s ↦ velPartial g s (q s) (v s) i) t - posPartial g t (q t) (v t) i

/-- Definitional formula for `lagrangianDeriv`. -/
theorem lagrangianDeriv_def (g : ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) :
    lagrangianDeriv g q v t = fun i ↦
      deriv (fun s ↦ velPartial g s (q s) (v s) i) t - posPartial g t (q t) (v t) i := by
  rfl

/-- Coordinate evaluation of `lagrangianDeriv`. -/
@[simp, grind =]
theorem lagrangianDeriv_apply (g : ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (i : Fin n) :
    lagrangianDeriv g q v t i =
      deriv (fun s ↦ velPartial g s (q s) (v s) i) t - posPartial g t (q t) (v t) i := by
  rfl

private noncomputable def coordProj (n : ℕ) (i : Fin n) : TauCeti.CoordinateSpace n →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

private lemma coordProj_apply (x : TauCeti.CoordinateSpace n) (i : Fin n) :
    coordProj n i x = x i := by
  simp [coordProj, EuclideanSpace.inner_single_left]

private lemma coord_deriv_eq_deriv_coord {γ : ℝ → TauCeti.CoordinateSpace n} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (i : Fin n) :
    deriv γ t i = deriv (fun s ↦ γ s i) t := by
  have hd : HasDerivAt (fun s ↦ coordProj n i (γ s)) (coordProj n i (deriv γ t)) t :=
    (coordProj n i).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  rw [← coordProj_apply (deriv γ t) i, ← hd.deriv]
  simp only [coordProj_apply]

private lemma deriv_prodMk_right_eq {F : ℝ × ℝ → ℝ} {ε s : ℝ}
    (hF : DifferentiableAt ℝ F (ε, s)) :
    deriv (fun u ↦ F (ε, u)) s = fderiv ℝ F (ε, s) (0, 1) := by
  have hd := (hF.hasFDerivAt.comp s (hasFDerivAt_prodMk_right ε s)).hasDerivAt.deriv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using hd

private lemma deriv_prodMk_left_eq {F : ℝ × ℝ → ℝ} {ε s : ℝ}
    (hF : DifferentiableAt ℝ F (ε, s)) :
    deriv (fun u ↦ F (u, s)) ε = fderiv ℝ F (ε, s) (1, 0) := by
  have hd := (hF.hasFDerivAt.comp ε (hasFDerivAt_prodMk_left ε s)).hasDerivAt.deriv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply] using hd

private lemma hasDerivAt_fderiv_prodMk_left {F : ℝ × ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (0, t)) (w : ℝ × ℝ) :
    HasDerivAt (fun ε : ℝ ↦ fderiv ℝ F (ε, t) w)
      (fderiv ℝ (fderiv ℝ F) (0, t) (1, 0) w) 0 := by
  have hfd := (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun ε : ℝ ↦ fderiv ℝ F (ε, t)) _ 0 :=
    hfd.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (0 : ℝ) t)
  simpa using (h1.clm_apply (hasFDerivAt_const w (0 : ℝ))).hasDerivAt

private lemma hasDerivAt_fderiv_prodMk_right {F : ℝ × ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (0, t)) (w : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (0, s) w)
      (fderiv ℝ (fderiv ℝ F) (0, t) (0, 1) w) t := by
  have hfd := (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun s : ℝ ↦ fderiv ℝ F (0, s)) _ t :=
    hfd.hasFDerivAt.comp t (hasFDerivAt_prodMk_right (0 : ℝ) t)
  simpa using (h1.clm_apply (hasFDerivAt_const w t)).hasDerivAt

private lemma hasDerivAt_variation_of_contDiffAt (Q : ℝ × ℝ → TauCeti.CoordinateSpace n)
    (t : ℝ) (hQ : ContDiffAt ℝ 2 Q (0, t)) (i : Fin n) :
    HasDerivAt (fun s ↦ deriv (fun ε ↦ Q (ε, s)) 0 i)
      (fderiv ℝ (fderiv ℝ (fun p ↦ coordProj n i (Q p))) (0, t) (0, 1) (1, 0)) t := by
  let F : ℝ × ℝ → ℝ := fun p ↦ coordProj n i (Q p)
  have hF : ContDiffAt ℝ 2 F (0, t) := (coordProj n i).contDiff.contDiffAt.comp (0, t) hQ
  have hs_ev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 Q (0, s) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
      (hQ.eventually (by simp))
  have heq : (fun s ↦ deriv (fun ε ↦ Q (ε, s)) 0 i) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ F (0, s) (1, 0) := by
    filter_upwards [hs_ev] with s hs
    have hQs : DifferentiableAt ℝ (fun ε ↦ Q (ε, s)) 0 :=
      (hs.differentiableAt two_ne_zero).comp (0 : ℝ)
        (differentiableAt_id.prodMk (differentiableAt_const s))
    have hFs : DifferentiableAt ℝ F (0, s) :=
      (coordProj n i).differentiableAt.comp (0, s) (hs.differentiableAt two_ne_zero)
    rw [coord_deriv_eq_deriv_coord hQs i]
    simpa [F, coordProj_apply] using deriv_prodMk_left_eq hFs
  exact (hasDerivAt_fderiv_prodMk_right hF (1, 0)).congr_of_eventuallyEq heq

private lemma differentiableAt_param_variation (Q : ℝ × ℝ → TauCeti.CoordinateSpace n)
    (t : ℝ) (hQ : ContDiffAt ℝ 2 Q (0, t)) :
    DifferentiableAt ℝ (fun ε ↦ deriv (fun u ↦ Q (ε, u)) t) 0 := by
  have hε_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 Q (ε, t) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
      (hQ.eventually (by simp))
  have heq : (fun ε ↦ deriv (fun u ↦ Q (ε, u)) t) =ᶠ[𝓝 0]
      fun ε ↦ fderiv ℝ Q (ε, t) (0, 1) := by
    filter_upwards [hε_ev] with ε hε
    have hd : HasFDerivAt (fun u ↦ Q (ε, u))
        ((fderiv ℝ Q (ε, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) t :=
      (hε.differentiableAt two_ne_zero).hasFDerivAt.comp t (hasFDerivAt_prodMk_right ε t)
    simpa using hd.hasDerivAt.deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ Q) (0, t) :=
    (hQ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : DifferentiableAt ℝ (fun ε : ℝ ↦ fderiv ℝ Q (ε, t)) 0 :=
    hfd.comp (0 : ℝ) (differentiableAt_id.prodMk (differentiableAt_const t))
  exact (h1.clm_apply (differentiableAt_const (0, 1))).congr_of_eventuallyEq heq

/-- Symmetry of mixed variation and time derivatives (`δ dqᵢ/dt = d/dt δqᵢ`) for a synchronous `C²`
path family `Q : ℝ × ℝ → ℝⁿ` near `(0, t)`. -/
theorem commutation_of_path_family (Q : ℝ × ℝ → TauCeti.CoordinateSpace n)
    (t : ℝ) (hQ : ContDiffAt ℝ 2 Q (0, t)) (i : Fin n) :
    deriv (fun ε ↦ deriv (fun s ↦ Q (ε, s)) t i) 0 =
      deriv (fun s ↦ deriv (fun ε ↦ Q (ε, s)) 0 i) t := by
  let F : ℝ × ℝ → ℝ := fun p ↦ coordProj n i (Q p)
  have hF : ContDiffAt ℝ 2 F (0, t) := (coordProj n i).contDiff.contDiffAt.comp (0, t) hQ
  have hε_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 Q (ε, t) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
      (hQ.eventually (by simp))
  have heq_ε : (fun ε ↦ deriv (fun s ↦ Q (ε, s)) t i) =ᶠ[𝓝 0]
      fun ε ↦ fderiv ℝ F (ε, t) (0, 1) := by
    filter_upwards [hε_ev] with ε hε
    have hQε : DifferentiableAt ℝ (fun s ↦ Q (ε, s)) t :=
      (hε.differentiableAt two_ne_zero).comp t
        ((differentiableAt_const ε).prodMk differentiableAt_id)
    have hFε : DifferentiableAt ℝ F (ε, t) :=
      (coordProj n i).differentiableAt.comp (ε, t) (hε.differentiableAt two_ne_zero)
    rw [coord_deriv_eq_deriv_coord hQε i]
    simpa [F, coordProj_apply] using deriv_prodMk_right_eq hFε
  have hd_lhs : HasDerivAt (fun ε ↦ deriv (fun s ↦ Q (ε, s)) t i)
      (fderiv ℝ (fderiv ℝ F) (0, t) (1, 0) (0, 1)) 0 :=
    (hasDerivAt_fderiv_prodMk_left hF (0, 1)).congr_of_eventuallyEq heq_ε
  have hd_rhs : HasDerivAt (fun s ↦ deriv (fun ε ↦ Q (ε, s)) 0 i)
      (fderiv ℝ (fderiv ℝ F) (0, t) (0, 1) (1, 0)) t :=
    hasDerivAt_variation_of_contDiffAt Q t hQ i
  rw [hd_lhs.deriv, hd_rhs.deriv]
  exact (hF.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-- General transposition rule relating `δ^(v) g - d/dt (δ^(c) g)` to the commutation defect
`δvᵢ - d/dt (δqᵢ)` and the Lagrangian derivative `𝒟ᵢ g` along curves `q, v, δq, δv : ℝ → ℝⁿ`. -/
theorem transposition_rule (g : ℝ → TangentCoord n → ℝ)
    (q v δq δv : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (hvel : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ velPartial g s (q s) (v s) i) t)
    (hδq : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ δq s i) t) :
    totalVariation g t (q t) (v t) (δq t) (δv t) -
        deriv (fun s ↦ chetaevVariation g s (q s) (v s) (δq s)) t =
      ∑ i : Fin n, velPartial g t (q t) (v t) i * (δv t i - deriv (fun s ↦ δq s i) t) -
        ∑ i : Fin n, lagrangianDeriv g q v t i * δq t i := by
  have hderiv : deriv (fun s ↦ chetaevVariation g s (q s) (v s) (δq s)) t =
      ∑ i : Fin n, (deriv (fun s ↦ velPartial g s (q s) (v s) i) t * δq t i +
        velPartial g t (q t) (v t) i * deriv (fun s ↦ δq s i) t) := by
    simp only [chetaevVariation_apply]
    have hd := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hvel i).hasDerivAt.mul (hδq i).hasDerivAt).deriv
    have hfn : (∑ i : Fin n, (fun s ↦ velPartial g s (q s) (v s) i) * fun s ↦ δq s i) =
        fun s ↦ ∑ i : Fin n, velPartial g s (q s) (v s) i * δq s i := by
      ext s
      simp
    rwa [hfn] at hd
  rw [totalVariation_apply, hderiv]
  simp only [lagrangianDeriv_apply, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

private lemma sum_velPartial_defect_eq_zero (g : ℝ → TangentCoord n → ℝ)
    (q v δq δv : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (hcomm : ∀ i : Fin n, δv t i = deriv (fun s ↦ δq s i) t) :
    ∑ i : Fin n, velPartial g t (q t) (v t) i * (δv t i - deriv (fun s ↦ δq s i) t) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by rw [sub_eq_zero.mpr (hcomm i), mul_zero]

/-- Vanishing-defect transposition rule along a synchronous `C²` path family `Q : ℝ × ℝ → ℝⁿ` near
`(0, t)`. -/
theorem transposition_rule_of_path_family (g : ℝ → TangentCoord n → ℝ)
    (Q : ℝ × ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (hQ : ContDiffAt ℝ 2 Q (0, t))
    (hvel : ∀ i : Fin n, DifferentiableAt ℝ
      (fun s ↦ velPartial g s (Q (0, s)) (deriv (fun u ↦ Q (0, u)) s) i) t) :
    totalVariation g t (Q (0, t)) (deriv (fun u ↦ Q (0, u)) t)
        (deriv (fun ε ↦ Q (ε, t)) 0)
        (deriv (fun ε ↦ deriv (fun u ↦ Q (ε, u)) t) 0) -
      deriv (fun s ↦ chetaevVariation g s (Q (0, s)) (deriv (fun u ↦ Q (0, u)) s)
        (deriv (fun ε ↦ Q (ε, s)) 0)) t =
      - ∑ i : Fin n, lagrangianDeriv g (fun s ↦ Q (0, s))
          (fun s ↦ deriv (fun u ↦ Q (0, u)) s) t i *
          deriv (fun ε ↦ Q (ε, t)) 0 i := by
  let q : ℝ → TauCeti.CoordinateSpace n := fun s ↦ Q (0, s)
  let v : ℝ → TauCeti.CoordinateSpace n := fun s ↦ deriv (fun u ↦ Q (0, u)) s
  let δq : ℝ → TauCeti.CoordinateSpace n := fun s ↦ deriv (fun ε ↦ Q (ε, s)) 0
  let δv : ℝ → TauCeti.CoordinateSpace n := fun s ↦ deriv (fun ε ↦ deriv (fun u ↦ Q (ε, u)) s) 0
  have hδq : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ δq s i) t :=
    fun i ↦ (hasDerivAt_variation_of_contDiffAt Q t hQ i).differentiableAt
  have hdiff_v : DifferentiableAt ℝ (fun ε ↦ deriv (fun u ↦ Q (ε, u)) t) 0 :=
    differentiableAt_param_variation Q t hQ
  have hcomm : ∀ i : Fin n, δv t i = deriv (fun s ↦ δq s i) t := fun i ↦ by
    dsimp only [δv, δq]
    rw [coord_deriv_eq_deriv_coord hdiff_v i]
    exact commutation_of_path_family Q t hQ i
  rw [transposition_rule g q v δq δv t hvel hδq,
    sum_velPartial_defect_eq_zero g q v δq δv t hcomm, zero_sub]

/-- Hölder vakonomic variation identity: under commutation `δvᵢ(t) = d/dt(δqᵢ)(t)` and the Chetaev
condition `δ^(c) g = 0` near `t`, one has `δ^(v) g(t) = - ∑ᵢ 𝒟ᵢ g(q, v)(t) δqᵢ(t)`. -/
theorem holder_vakonomic_variation (g : ℝ → TangentCoord n → ℝ)
    (q v δq δv : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (hvel : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ velPartial g s (q s) (v s) i) t)
    (hδq : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ δq s i) t)
    (hcomm : ∀ i : Fin n, δv t i = deriv (fun s ↦ δq s i) t)
    (hchetaev : ∀ᶠ s in 𝓝 t, chetaevVariation g s (q s) (v s) (δq s) = 0) :
    totalVariation g t (q t) (v t) (δq t) (δv t) =
      - ∑ i : Fin n, lagrangianDeriv g q v t i * δq t i := by
  have htr := transposition_rule g q v δq δv t hvel hδq
  have hdc : deriv (fun s ↦ chetaevVariation g s (q s) (v s) (δq s)) t = 0 := by
    rw [EventuallyEq.deriv_eq hchetaev, deriv_const]
  have hdef := sum_velPartial_defect_eq_zero g q v δq δv t hcomm
  linarith

/-- Vakonomic variation identity: under commutation `δvᵢ(t) = d/dt(δqᵢ)(t)` and kinematic
admissibility `δ^(v) g(t) = 0`, one has `d/dt(δ^(c) g)(t) = ∑ᵢ 𝒟ᵢ g(q, v)(t) δqᵢ(t)`. -/
theorem vakonomic_variation (g : ℝ → TangentCoord n → ℝ)
    (q v δq δv : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (hvel : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ velPartial g s (q s) (v s) i) t)
    (hδq : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ δq s i) t)
    (hcomm : ∀ i : Fin n, δv t i = deriv (fun s ↦ δq s i) t)
    (htot : totalVariation g t (q t) (v t) (δq t) (δv t) = 0) :
    deriv (fun s ↦ chetaevVariation g s (q s) (v s) (δq s)) t =
      ∑ i : Fin n, lagrangianDeriv g q v t i * δq t i := by
  have htr := transposition_rule g q v δq δv t hvel hδq
  have hdef := sum_velPartial_defect_eq_zero g q v δq δv t hcomm
  linarith

/-- Suslov variation balance (Remark 1): when both `δ^(c) g = 0` near `t` and `δ^(v) g(t) = 0`
hold without assuming commutation, the commutation defect pairs against `∂g/∂vᵢ` to equal
`∑ᵢ 𝒟ᵢ g(q, v)(t) δqᵢ(t)`. -/
theorem suslov_variation_defect (g : ℝ → TangentCoord n → ℝ)
    (q v δq δv : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (hvel : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ velPartial g s (q s) (v s) i) t)
    (hδq : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ δq s i) t)
    (hchetaev : ∀ᶠ s in 𝓝 t, chetaevVariation g s (q s) (v s) (δq s) = 0)
    (htot : totalVariation g t (q t) (v t) (δq t) (δv t) = 0) :
    ∑ i : Fin n, velPartial g t (q t) (v t) i * (δv t i - deriv (fun s ↦ δq s i) t) =
      ∑ i : Fin n, lagrangianDeriv g q v t i * δq t i := by
  have htr := transposition_rule g q v δq δv t hvel hδq
  have hdc : deriv (fun s ↦ chetaevVariation g s (q s) (v s) (δq s)) t = 0 := by
    rw [EventuallyEq.deriv_eq hchetaev, deriv_const]
  rw [htot, hdc, sub_self] at htr
  linarith

/-- Necessary condition for commutation under Suslov variations (`δ^(c) g = 0` near `t` and
`δ^(v) g(t) = 0`): `∑ᵢ 𝒟ᵢ g(q, v)(t) δqᵢ(t) = 0`. -/
theorem suslov_commutation_necessity (g : ℝ → TangentCoord n → ℝ)
    (q v δq δv : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (hvel : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ velPartial g s (q s) (v s) i) t)
    (hδq : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ δq s i) t)
    (hcomm : ∀ i : Fin n, δv t i = deriv (fun s ↦ δq s i) t)
    (hchetaev : ∀ᶠ s in 𝓝 t, chetaevVariation g s (q s) (v s) (δq s) = 0)
    (htot : totalVariation g t (q t) (v t) (δq t) (δv t) = 0) :
    ∑ i : Fin n, lagrangianDeriv g q v t i * δq t i = 0 := by
  have hhv := holder_vakonomic_variation g q v δq δv t hvel hδq hcomm hchetaev
  linarith

/-- Non-sufficiency of `∑ᵢ 𝒟ᵢ g_ν δqᵢ = 0` for commutation under Suslov variations when `κ < n`:
for any system of `κ < n` constraints with `δ^(v) g_ν(t) = 0`, there exists a velocity-variation
curve `δv'` preserving `δ^(v) g_ν(t) = 0` (along with `δ^(c) g_ν` and `∑ᵢ 𝒟ᵢ g_ν δqᵢ`, which do
not depend on `δv'`) while violating commutation `δv'ᵢ(t) = d/dt(δqᵢ)(t)`. -/
theorem suslov_commutation_not_sufficient {κ : ℕ} (hκn : κ < n)
    (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (q v δq δv : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (htot : ∀ ν : Fin κ, totalVariation (g ν) t (q t) (v t) (δq t) (δv t) = 0) :
    ∃ δv' : ℝ → TauCeti.CoordinateSpace n,
      (∀ ν : Fin κ, totalVariation (g ν) t (q t) (v t) (δq t) (δv' t) = 0) ∧
      ¬ ∀ i : Fin n, δv' t i = deriv (fun s ↦ δq s i) t := by
  let S : Submodule ℝ (TauCeti.CoordinateSpace n) :=
    Submodule.span ℝ (Set.range fun ν : Fin κ ↦ WithLp.toLp 2 (velPartial (g ν) t (q t) (v t)))
  have hdimS : Module.finrank ℝ S ≤ κ := by
    classical
    calc Module.finrank ℝ S
        ≤ (Finset.univ.image fun ν : Fin κ ↦
            WithLp.toLp 2 (velPartial (g ν) t (q t) (v t))).card := by
          simpa [Set.range_eq_iff] using
            finrank_span_le_card (Set.range fun ν : Fin κ ↦
              WithLp.toLp 2 (velPartial (g ν) t (q t) (v t)))
      _ ≤ (Finset.univ : Finset (Fin κ)).card := Finset.card_image_le
      _ = κ := Fintype.card_fin κ
  have htot_dim : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = n := by
    simpa using Submodule.finrank_add_finrank_orthogonal S
  have hpos_orth : 0 < Module.finrank ℝ Sᗮ := by omega
  have hne : Sᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos_orth
    exact lt_irrefl 0 hpos_orth
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  classical
  let δv' : ℝ → TauCeti.CoordinateSpace n :=
    fun s ↦ if s = t then
      (if ∀ i : Fin n, δv t i = deriv (fun u ↦ δq u i) t then δv t + w else δv t)
      else δv s
  refine ⟨δv', fun ν ↦ ?_, ?_⟩
  · dsimp only [δv']
    rw [ite_eq_left rfl]
    by_cases hc : ∀ i : Fin n, δv t i = deriv (fun u ↦ δq u i) t
    · rw [ite_eq_left hc, totalVariation_apply]
      have hw0 : ∑ i : Fin n, velPartial (g ν) t (q t) (v t) i * w i = 0 := by
        have hin := (Submodule.mem_orthogonal S w).mp hw_mem
          (WithLp.toLp 2 (velPartial (g ν) t (q t) (v t))) (Submodule.subset_span ⟨ν, rfl⟩)
        simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hin
      have hsplit : ∑ i : Fin n, velPartial (g ν) t (q t) (v t) i * (δv t + w) i =
          ∑ i : Fin n, velPartial (g ν) t (q t) (v t) i * δv t i +
            ∑ i : Fin n, velPartial (g ν) t (q t) (v t) i * w i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_add]
      rw [hsplit, hw0, add_zero, ← totalVariation_apply]
      exact htot ν
    · rw [ite_eq_right hc]
      exact htot ν
  · intro hall
    by_cases hc : ∀ i : Fin n, δv t i = deriv (fun u ↦ δq u i) t
    · apply hw_ne
      ext i
      have hi := hall i
      dsimp only [δv'] at hi
      rw [ite_eq_left rfl, ite_eq_left hc] at hi
      change δv t i + w i = deriv (fun s ↦ δq s i) t at hi
      simp only [PiLp.zero_apply]
      linarith [hc i]
    · apply hc
      intro i
      have hi := hall i
      dsimp only [δv'] at hi
      rwa [ite_eq_left rfl, ite_eq_right hc] at hi

/-- Augmented Lagrangian functional `L_aug(t, p) = L(t, p) + ∑_ν λ_ν(t) g_ν(t, p)` incorporating
`κ` constraints via time-dependent multipliers `lam` (Section 1, L212). -/
def augmentedLagrangian {κ : ℕ} (L : ℝ → TangentCoord n → ℝ)
    (g : Fin κ → ℝ → TangentCoord n → ℝ) (lam : Fin κ → ℝ → ℝ)
    (t : ℝ) (p : TangentCoord n) : ℝ :=
  L t p + ∑ ν : Fin κ, lam ν t * g ν t p

/-- Definitional formula for `augmentedLagrangian`. -/
theorem augmentedLagrangian_def {κ : ℕ} (L : ℝ → TangentCoord n → ℝ)
    (g : Fin κ → ℝ → TangentCoord n → ℝ) (lam : Fin κ → ℝ → ℝ) (t : ℝ) :
    augmentedLagrangian L g lam t = fun p ↦ L t p + ∑ ν : Fin κ, lam ν t * g ν t p := by
  rfl

/-- Evaluation of `augmentedLagrangian` at `(t, p)`. -/
@[simp, grind =]
theorem augmentedLagrangian_apply {κ : ℕ} (L : ℝ → TangentCoord n → ℝ)
    (g : Fin κ → ℝ → TangentCoord n → ℝ) (lam : Fin κ → ℝ → ℝ)
    (t : ℝ) (p : TangentCoord n) :
    augmentedLagrangian L g lam t p = L t p + ∑ ν : Fin κ, lam ν t * g ν t p := by
  rfl

private lemma coordPartial_add_sum_mul {κ : ℕ} {f : TauCeti.CoordinateSpace n → ℝ}
    {h : Fin κ → TauCeti.CoordinateSpace n → ℝ} {c : Fin κ → ℝ} {x : TauCeti.CoordinateSpace n}
    (hf : DifferentiableAt ℝ f x) (hh : ∀ ν : Fin κ, DifferentiableAt ℝ (h ν) x) (i : Fin n) :
    coordPartial (fun y ↦ f y + ∑ ν : Fin κ, c ν * h ν y) x i =
      coordPartial f x i + ∑ ν : Fin κ, c ν * coordPartial (h ν) x i := by
  have hsum : HasFDerivAt (fun y ↦ f y + ∑ ν : Fin κ, c ν * h ν y)
      (fderiv ℝ f x + ∑ ν : Fin κ, c ν • fderiv ℝ (h ν) x) x :=
    hf.hasFDerivAt.add (HasFDerivAt.fun_sum fun ν _ ↦ (hh ν).hasFDerivAt.const_mul (c ν))
  simp only [coordPartial_apply, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [hsum.fderiv]
  simp

/-- Vakonomic Euler–Lagrange operator (`\label{eqvak}`, Section 1, L219–221): the `i`-th
Lagrangian derivative of the augmented Lagrangian `L + ∑_ν λ_ν g_ν` equals
`d/dt(∂L/∂vᵢ + ∑_ν λ_ν ∂g_ν/∂vᵢ) - (∂L/∂qᵢ + ∑_ν λ_ν ∂g_ν/∂qᵢ)`. -/
theorem vakonomic_augmented_lagrangianDeriv {κ : ℕ}
    (L : ℝ → TangentCoord n → ℝ) (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (lam : Fin κ → ℝ → ℝ) (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (i : Fin n)
    (hL_pos : DifferentiableAt ℝ (fun x ↦ L t (x, v t)) (q t))
    (hg_pos : ∀ ν : Fin κ, DifferentiableAt ℝ (fun x ↦ g ν t (x, v t)) (q t))
    (hL_vel : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun w ↦ L s (q s, w)) (v s))
    (hg_vel : ∀ ν : Fin κ, ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun w ↦ g ν s (q s, w)) (v s)) :
    lagrangianDeriv (augmentedLagrangian L g lam) q v t i =
      deriv (fun s ↦ velPartial L s (q s) (v s) i +
          ∑ ν : Fin κ, lam ν s * velPartial (g ν) s (q s) (v s) i) t -
        (posPartial L t (q t) (v t) i +
          ∑ ν : Fin κ, lam ν t * posPartial (g ν) t (q t) (v t) i) := by
  have hpos : posPartial (augmentedLagrangian L g lam) t (q t) (v t) i =
      posPartial L t (q t) (v t) i + ∑ ν : Fin κ, lam ν t * posPartial (g ν) t (q t) (v t) i := by
    simp only [posPartial_apply, augmentedLagrangian_apply]
    exact coordPartial_add_sum_mul hL_pos hg_pos i
  have hg_all : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, DifferentiableAt ℝ (fun w ↦ g ν s (q s, w)) (v s) :=
    eventually_all.mpr hg_vel
  have hvel_ev : (fun s ↦ velPartial (augmentedLagrangian L g lam) s (q s) (v s) i) =ᶠ[𝓝 t]
      fun s ↦ velPartial L s (q s) (v s) i +
        ∑ ν : Fin κ, lam ν s * velPartial (g ν) s (q s) (v s) i := by
    filter_upwards [hL_vel, hg_all] with s hLs hgs
    simp only [velPartial_apply, augmentedLagrangian_apply]
    exact coordPartial_add_sum_mul hLs hgs i
  rw [lagrangianDeriv_apply, hvel_ev.deriv_eq, hpos]

/-- Expanded vakonomic Euler–Lagrange operator (`\label{eqvak}`, Section 1, L218–222), exhibiting
both the multiplier time-derivative terms `(dλ_ν/dt) (∂g_ν/∂vᵢ)` and the constraint Lagrangian
derivatives `λ_ν 𝒟ᵢ g_ν`. -/
theorem vakonomic_lagrangianDeriv_expanded {κ : ℕ}
    (L : ℝ → TangentCoord n → ℝ) (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (lam : Fin κ → ℝ → ℝ) (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (i : Fin n)
    (hL_pos : DifferentiableAt ℝ (fun x ↦ L t (x, v t)) (q t))
    (hg_pos : ∀ ν : Fin κ, DifferentiableAt ℝ (fun x ↦ g ν t (x, v t)) (q t))
    (hL_vel : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun w ↦ L s (q s, w)) (v s))
    (hg_vel : ∀ ν : Fin κ, ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun w ↦ g ν s (q s, w)) (v s))
    (hdL : DifferentiableAt ℝ (fun s ↦ velPartial L s (q s) (v s) i) t)
    (hlam : ∀ ν : Fin κ, DifferentiableAt ℝ (lam ν) t)
    (hdg : ∀ ν : Fin κ, DifferentiableAt ℝ (fun s ↦ velPartial (g ν) s (q s) (v s) i) t) :
    lagrangianDeriv (augmentedLagrangian L g lam) q v t i =
      lagrangianDeriv L q v t i +
        ∑ ν : Fin κ, (deriv (lam ν) t * velPartial (g ν) t (q t) (v t) i +
          lam ν t * lagrangianDeriv (g ν) q v t i) := by
  rw [vakonomic_augmented_lagrangianDeriv L g lam q v t i hL_pos hg_pos hL_vel hg_vel]
  have hdsum : HasDerivAt
      (fun s ↦ velPartial L s (q s) (v s) i +
        ∑ ν : Fin κ, lam ν s * velPartial (g ν) s (q s) (v s) i)
      (deriv (fun s ↦ velPartial L s (q s) (v s) i) t +
        ∑ ν : Fin κ, (deriv (lam ν) t * velPartial (g ν) t (q t) (v t) i +
          lam ν t * deriv (fun s ↦ velPartial (g ν) s (q s) (v s) i) t)) t := by
    have hmul : HasDerivAt
        (∑ ν : Fin κ, fun s ↦ lam ν s * velPartial (g ν) s (q s) (v s) i)
        (∑ ν : Fin κ, (deriv (lam ν) t * velPartial (g ν) t (q t) (v t) i +
          lam ν t * deriv (fun s ↦ velPartial (g ν) s (q s) (v s) i) t)) t :=
      HasDerivAt.sum fun ν _ ↦ (hlam ν).hasDerivAt.mul (hdg ν).hasDerivAt
    have hfn : (∑ ν : Fin κ, fun s ↦ lam ν s * velPartial (g ν) s (q s) (v s) i) =
        fun s ↦ ∑ ν : Fin κ, lam ν s * velPartial (g ν) s (q s) (v s) i := by
      ext s; simp
    rw [hfn] at hmul
    exact hdL.hasDerivAt.add hmul
  rw [hdsum.deriv]
  simp only [lagrangianDeriv_apply, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Suslov stationary-action integrand identity (Section 1, Eq. 7, L228): adding the
non-commutation correction `∑ᵢ (∂L/∂vᵢ) (d/dt(δqᵢ) - δvᵢ)` to `δ^(v) L` cancels `δvᵢ` and
reduces the integrand to `d/dt(δ^(c) L) - ∑ᵢ 𝒟ᵢ L δqᵢ`. -/
theorem suslov_action_integrand (L : ℝ → TangentCoord n → ℝ)
    (q v δq δv : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (hvel : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ velPartial L s (q s) (v s) i) t)
    (hδq : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ δq s i) t) :
    totalVariation L t (q t) (v t) (δq t) (δv t) +
        ∑ i : Fin n, velPartial L t (q t) (v t) i * (deriv (fun s ↦ δq s i) t - δv t i) =
      deriv (fun s ↦ chetaevVariation L s (q s) (v s) (δq s)) t -
        ∑ i : Fin n, lagrangianDeriv L q v t i * δq t i := by
  have htr := transposition_rule L q v δq δv t hvel hδq
  have hneg : ∑ i : Fin n, velPartial L t (q t) (v t) i * (deriv (fun s ↦ δq s i) t - δv t i) =
      - ∑ i : Fin n, velPartial L t (q t) (v t) i * (δv t i - deriv (fun s ↦ δq s i) t) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

end Variations

end Papers.arxiv_2602_03869
