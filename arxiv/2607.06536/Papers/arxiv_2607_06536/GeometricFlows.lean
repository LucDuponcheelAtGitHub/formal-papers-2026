module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolf-Juergen Beyn, Michail E. Kavousanakis,
   Yannis G. Kevrekidis, "The Right Space for Dynamics: Numerics with Diffeomorphism
   Equivariance", arXiv:2607.06536 (v1), https://arxiv.org/abs/2607.06536. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2607_06536.ClosedCurves
public import Papers.arxiv_2607_06536.Reconstruction
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import PaperLib.Geometry.Riemannian.SphereLaplacian
import Papers.arxiv_2607_06536.VariationalPhase
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Tangent
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence

/-!
# Geometric Flow Applications: Curve Shortening, Vortex Filaments, and Mean Curvature Flow

Section 6 of Beyn, Kavousanakis, and Kevrekidis (`arXiv:2607.06536v1`) under standard Lean axioms:
1. **Curve shortening** on $\mathbb{R}$ and $S^1$, $\mathrm{Diff}^n$-equivariance ($n \ge 2$), and
   arclength reduction $P(c_s) c_t = c_{ss}$.
2. **Vortex filament motion** in $\mathbb{R}^3$, signed reparameterization laws,
   $\mathrm{Diff}^+(S^1)$-equivariance (including `reconstructionDiffeomorph`), counterexample to
   full $\mathrm{Diff}^\infty(S^1)$-equivariance, and $P(c_s) c_t = c_s \times c_{ss}$.
3. **Mean curvature flow** on smooth immersions $u : M \to \mathbb{R}^d$ via `laplaceBeltrami` on
   `WithMetric`, $\mathrm{Diff}^\infty(M)$-equivariance, Gramian positivity, and local divergence.

## Main declarations

* `orthoProjAway`, `circleDeriv`, `circleDeriv2`, `regularCurvesReal`, `regularCurvesCircle`,
  `curveShorteningReal`, `curveShorteningCircle`, `isDiffeoEquivariantOn_curveShorteningReal`,
  `isDiffeoEquivariantOn_curveShorteningCircle`, `arclengthParam`, `arclength_curveShortening_eq`.
* `euclidCross`, `vortexFilamentReal`, `vortexFilamentCircle`, `vortexFilamentReal_comp`,
  `vortexFilamentCircle_comp_diffeomorph`, `IsOrientationPreservingCircleDiffeo`,
  `isOrientationPreservingCircleDiffeo_reconstructionDiffeomorph`,
  `vortexFilamentCircle_diffeoAction_of_orientationPreserving`,
  `not_isDiffeoEquivariantOn_vortexFilamentCircle`, `arclength_vortexFilament_eq`.
* `smoothImmersions`, `inducedImmersionMetric`, `meanCurvatureFlowOp`, `immersionGramMatrix`,
  `isDiffeoEquivariantOn_meanCurvatureFlowOp`, `immersionGramianDet`, `posDef_immersionGramMatrix`,
  `immersionGramianDet_pos`, `chartVolumeDensity_mul_laplaceBeltrami_inducedImmersionMetric`,
  `intendedDomain_joint_nonvacuity`.

## Source correspondence

Section 6: curve shortening (Eqs. (6.1)–(6.2), `diffeoequivariance_new.tex:1648-1668`); vortex
filament (`diffeoequivariance_new.tex:1670-1677`); mean curvature flow (Eq. (6.3),
`diffeoequivariance_new.tex:1679-1695`).

## Formalization Notes

Section 6 (`diffeoequivariance_new.tex:1670-1674`): for $F(u) = |u_x|^{-3}(u_x \times u_{xx})$,
$(u \circ \gamma)_x \times (u \circ \gamma)_{xx}$ scales by $(\gamma_x)^3$ while
$|(u \circ \gamma)_x|^3$ scales by $|\gamma_x|^3$, so $F$ transforms by $\mathrm{sgn}(\gamma_x)$:
equivariant on $\mathrm{Diff}^+(S^1)$ and sign-reversing under orientation reversal
(`not_isDiffeoEquivariantOn_vortexFilamentCircle`).
-/

public section
namespace Papers.arxiv_2607_06536
open Bundle Filter MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "𝐈 " d:max => 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
local notation "ev₁" => ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
local notation "cJac " g:max x:max =>
  ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (mfderiv 𝓘(ℝ) 𝓘(ℝ) g x)
local notation "eSingle" => EuclideanSpace.single
local notation "ofWM" => WithMetric.ofWithMetric
local notation "toWM" => WithMetric.toWithMetric

/-! ### Curve shortening flow and arclength reduction -/
section CurveShortening
/-- Orthogonal projector $P(w) = I_d - |w|^{-2} w w^\top$ onto $w^\perp$ in $\mathbb{R}^d$. -/
noncomputable def orthoProjAway {d : ℕ} (w : Euc d) : Euc d →L[ℝ] Euc d :=
  ContinuousLinearMap.id ℝ _ - (‖w‖ ^ 2)⁻¹ • (innerSL ℝ w).smulRight w
theorem orthoProjAway_def {d : ℕ} (w : Euc d) : orthoProjAway w =
    ContinuousLinearMap.id ℝ _ - (‖w‖ ^ 2)⁻¹ • (innerSL ℝ w).smulRight w := by rfl
@[simp, grind =] theorem orthoProjAway_apply {d : ℕ} (w y : Euc d) :
    orthoProjAway w y = y - ((‖w‖ ^ 2)⁻¹ * inner ℝ w y) • w := by
  simp [orthoProjAway_def, mul_smul]
/-- `orthoProjAway w` annihilates `w`. -/
theorem orthoProjAway_self {d : ℕ} (w : Euc d) : orthoProjAway w w = 0 := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [orthoProjAway_apply, real_inner_self_eq_norm_sq,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)), one_smul, sub_self]
/-- Image of `orthoProjAway w` is orthogonal to `w`. -/
theorem inner_orthoProjAway_self {d : ℕ} (w y : Euc d) :
    inner ℝ w (orthoProjAway w y) = 0 := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hnorm : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rw [orthoProjAway_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm]; ring
@[simp] theorem orthoProjAway_comp_self {d : ℕ} (w : Euc d) :
    (orthoProjAway w).comp (orthoProjAway w) = orthoProjAway w :=
  ContinuousLinearMap.ext fun y ↦ by
    rw [ContinuousLinearMap.comp_apply, orthoProjAway_apply (w := w) (y := orthoProjAway w y),
      inner_orthoProjAway_self, mul_zero, zero_smul, sub_zero]
/-- `orthoProjAway` is invariant under nonzero scalar rescaling of the normal direction. -/
theorem orthoProjAway_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (w : Euc d) :
    orthoProjAway (c • w) = orthoProjAway w := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  rw [orthoProjAway_apply, orthoProjAway_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, smul_smul]; congr 2
  by_cases hw : w = 0
  · subst hw; simp
  · have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    field_simp [hc2, hw2]
section CircleDeriv
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- First spatial derivative along the unit tangent field on $\mathbb{R}/\mathbb{Z}$. -/
noncomputable def circleDeriv (u : S¹ → V) (x : S¹) : V := mvfderiv 𝓘(ℝ) u x (1 : ℝ)
theorem circleDeriv_def (u : S¹ → V) : circleDeriv u = fun x ↦ mvfderiv 𝓘(ℝ) u x (1 : ℝ) := by rfl
@[simp, grind =] theorem circleDeriv_apply (u : S¹ → V) (x : S¹) :
    circleDeriv u x = mvfderiv 𝓘(ℝ) u x (1 : ℝ) := by rfl
/-- Lift identity `circleDeriv u ↑t = deriv (u ∘ (↑)) t` on $\mathbb{R}/\mathbb{Z}$. -/
theorem circleDeriv_coe (u : S¹ → V) (t : ℝ) :
    circleDeriv u (t : S¹) = deriv (u ∘ (↑)) t := by
  rw [circleDeriv_apply]
  have h1 : mvfderiv 𝓘(ℝ) u (t : S¹) (1 : ℝ) =
      ContinuousLinearMap.apply ℝ V (1 : ℝ) (mfderiv 𝓘(ℝ) 𝓘(ℝ, V) u (t : S¹)) :=
    mvfderiv_apply_eq_mfderiv_apply u (t : S¹) (1 : ℝ)
  have h2 := congrArg (ContinuousLinearMap.apply ℝ V (1 : ℝ))
    (AddCircle.mfderiv_comp_coe (p := (1 : ℝ)) (I' := 𝓘(ℝ, V)) (g := u) (t := t)).symm
  have h3 : ContinuousLinearMap.apply ℝ V (1 : ℝ) (mfderiv 𝓘(ℝ) 𝓘(ℝ, V) (u ∘ ((↑) : ℝ → S¹)) t) =
      deriv (u ∘ ((↑) : ℝ → S¹)) t :=
    (mvfderiv_apply_eq_mfderiv_apply (u ∘ ((↑) : ℝ → S¹)) t (1 : ℝ)).symm.trans
      (TauCeti.mvfderiv_eq_fderiv_apply (u ∘ ((↑) : ℝ → S¹)) t (1 : ℝ))
  exact h1.trans (h2.trans h3)
/-- Second spatial derivative on $\mathbb{R}/\mathbb{Z}$. -/
noncomputable def circleDeriv2 (u : S¹ → V) (x : S¹) : V := circleDeriv (circleDeriv u) x
theorem circleDeriv2_def (u : S¹ → V) : circleDeriv2 u = circleDeriv (circleDeriv u) := by rfl
@[simp, grind =] theorem circleDeriv2_apply (u : S¹ → V) (x : S¹) :
    circleDeriv2 u x = circleDeriv (circleDeriv u) x := by rfl
/-- Lift identity `circleDeriv2 u ↑t = deriv (deriv (u ∘ (↑))) t` on $\mathbb{R}/\mathbb{Z}$. -/
theorem circleDeriv2_coe (u : S¹ → V) (t : ℝ) :
    circleDeriv2 u (t : S¹) = deriv (deriv (u ∘ (↑))) t := by
  rw [circleDeriv2_apply, circleDeriv_coe,
    show circleDeriv u ∘ ((↑) : ℝ → S¹) = deriv (u ∘ (↑)) from funext (circleDeriv_coe u)]
end CircleDeriv
private theorem clm_real_comp_apply_one (L₁ L₂ : ℝ →L[ℝ] ℝ) :
    (L₁.comp L₂) (1 : ℝ) = L₂ (1 : ℝ) * L₁ (1 : ℝ) := by
  rw [ContinuousLinearMap.comp_apply, show L₂ (1 : ℝ) = L₂ (1 : ℝ) • (1 : ℝ) by simp, L₁.map_smul]
  simp
private theorem deriv_chart_comp_coe_eq_cJac {g : S¹ → S¹} (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 g)
    {y₀ : S¹} {t : ℝ} (ht : g (t : S¹) ∈ (chartAt ℝ y₀).source) :
    deriv (fun s : ℝ ↦ (chartAt ℝ y₀ : S¹ → ℝ) (g (s : S¹))) t = cJac g (t : S¹) := by
  let c := chartAt ℝ y₀; let φ : ℝ → ℝ := fun s ↦ c (g (s : S¹))
  have hc_mdiff : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 2 c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ)) y₀)
  have hc_mfd : mfderiv 𝓘(ℝ) 𝓘(ℝ) c (g (t : S¹)) = ContinuousLinearMap.id ℝ ℝ :=
    AddCircle.mfderiv_of_coe_apply
      (fun z hz ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ y₀) hz) ht
  have hc_diff := (hc_mdiff.contMDiffAt (c.open_source.mem_nhds ht)).mdifferentiableAt (by decide)
  have hg_coe : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 (g ∘ ((↑) : ℝ → S¹)) :=
    hg.comp (AddCircle.contMDiff_coe (1 : ℝ) 2)
  have h1 : deriv φ t = ev₁ (mfderiv 𝓘(ℝ) 𝓘(ℝ) (c ∘ (g ∘ ((↑) : ℝ → S¹))) t) :=
    (TauCeti.mvfderiv_eq_fderiv_apply φ t (1 : ℝ)).symm.trans
      (mvfderiv_apply_eq_mfderiv_apply φ t (1 : ℝ))
  have hmfd := congrArg ev₁ (mfderiv_comp t hc_diff (hg_coe.mdifferentiable (by decide) t))
  have hprod : ev₁ (mfderiv 𝓘(ℝ) 𝓘(ℝ) (c ∘ (g ∘ ((↑) : ℝ → S¹))) t) =
      ev₁ (mfderiv 𝓘(ℝ) 𝓘(ℝ) (g ∘ ((↑) : ℝ → S¹)) t) * ev₁ (mfderiv 𝓘(ℝ) 𝓘(ℝ) c (g (t : S¹))) :=
    hmfd.trans (clm_real_comp_apply_one _ _)
  rw [h1, hprod, hc_mfd, AddCircle.mfderiv_comp_coe]; simp
private theorem deriv_diffeomorph_ne_zero {n : ℕ∞ω} (hn : n ≠ 0) (g : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)
    (x : ℝ) : deriv g x ≠ 0 := fun h0 ↦
  one_ne_zero (α := ℝ) ((g.isInvertible_mfderiv (x := x) hn).injective
    (((mvfderiv_apply_eq_mfderiv_apply g x (1 : ℝ)).symm.trans
      ((TauCeti.mvfderiv_eq_fderiv_apply g x (1 : ℝ)).trans h0)).trans (map_zero _).symm))
private theorem cJac_diffeomorph_ne_zero {n : ℕ∞ω} (hn : n ≠ 0)
    (g : S¹ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹) (x : S¹) : cJac g x ≠ 0 := fun h0 ↦
  one_ne_zero (α := ℝ)
    ((g.isInvertible_mfderiv (x := x) hn).injective (h0.trans (map_zero _).symm))
private theorem exists_realLift_comp_diffeomorph {d : ℕ} {n : ℕ∞ω} (hn : 2 ≤ n)
    (g : S¹ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹) (u : S¹ → Euc d) (t : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ t ∧ (φ t : S¹) = g (t : S¹) ∧
      deriv φ t = cJac g (t : S¹) ∧ deriv φ t ≠ 0 ∧
      deriv ((u ∘ g) ∘ (↑)) t = deriv ((u ∘ (↑)) ∘ φ) t ∧
      deriv (deriv ((u ∘ g) ∘ (↑))) t = deriv (deriv ((u ∘ (↑)) ∘ φ)) t := by
  let x₀ : S¹ := (t : S¹); let c := chartAt ℝ (g x₀); let φ : ℝ → ℝ := fun s ↦ c (g (s : S¹))
  have hg2 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 g := g.contMDiff.of_le hn
  have hg_coe : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 (g ∘ ((↑) : ℝ → S¹)) :=
    hg2.comp (AddCircle.contMDiff_coe (1 : ℝ) 2)
  have hU : (g ∘ ((↑) : ℝ → S¹)) ⁻¹' c.source ∈ 𝓝 t :=
    (c.open_source.preimage hg_coe.continuous).mem_nhds (mem_chart_source ℝ (g x₀))
  have hc_mdiff : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 2 c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ)) (g x₀))
  have hφ_cd : ContDiffAt ℝ 2 φ t := (contMDiffOn_iff_contDiffOn.mp
    (hc_mdiff.comp hg_coe.contMDiffOn fun _ hs ↦ hs)).contDiffAt hU
  have hev : (u ∘ g) ∘ ((↑) : ℝ → S¹) =ᶠ[𝓝 t] (u ∘ ((↑) : ℝ → S¹)) ∘ φ := Eventually.mono hU
    fun s hs ↦ congrArg u (AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ (g x₀)) hs).symm
  have hφ_d := deriv_chart_comp_coe_eq_cJac hg2 (mem_chart_source ℝ (g x₀))
  exact ⟨φ, hφ_cd, AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ (g x₀))
    (mem_chart_source ℝ (g x₀)), hφ_d, hφ_d.symm ▸ cJac_diffeomorph_ne_zero
    (ne_zero_of_lt (lt_of_lt_of_le (by decide : (0 : ℕ∞ω) < 2) hn)) g _,
    hev.deriv_eq, hev.deriv.deriv_eq⟩
/-- Regular $C^2$ curves $u : \mathbb{R} \to \mathbb{R}^d$ with nonvanishing velocity. -/
def regularCurvesReal (d : ℕ) : Set (ℝ → Euc d) := {u | ContDiff ℝ 2 u ∧ ∀ x, deriv u x ≠ 0}
theorem regularCurvesReal_def (d : ℕ) :
    regularCurvesReal d = {u | ContDiff ℝ 2 u ∧ ∀ x, deriv u x ≠ 0} := by rfl
@[grind =] theorem mem_regularCurvesReal_iff {d : ℕ} {u : ℝ → Euc d} :
    u ∈ regularCurvesReal d ↔ ContDiff ℝ 2 u ∧ ∀ x, deriv u x ≠ 0 := by rfl
/-- The $\mathrm{Diff}^n(\mathbb{R})$ action ($n \ge 2$) preserves `regularCurvesReal d`. -/
theorem diffeoAction_mem_regularCurvesReal {d : ℕ} {n : ℕ∞ω} (hn : 2 ≤ n)
    (g : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) {u : ℝ → Euc d} (hu : u ∈ regularCurvesReal d) :
    diffeoAction g u ∈ regularCurvesReal d := by
  rw [mem_regularCurvesReal_iff] at hu ⊢
  have hg2 : ContDiff ℝ 2 g.symm := contMDiff_iff_contDiff.mp (g.symm.contMDiff.of_le hn)
  refine ⟨hu.1.comp hg2, fun x ↦ ?_⟩; change deriv (u ∘ g.symm) x ≠ 0
  rw [((hu.1.differentiable (by decide) (g.symm x)).hasDerivAt.scomp x
    (hg2.differentiable (by decide) x).hasDerivAt).deriv]
  exact smul_ne_zero (deriv_diffeomorph_ne_zero
    (ne_zero_of_lt (lt_of_lt_of_le (by decide : (0 : ℕ∞ω) < 2) hn)) g.symm x) (hu.2 (g.symm x))
/-- Regular $C^2$ closed curves $u : \mathbb{R}/\mathbb{Z} \to \mathbb{R}^d$. -/
def regularCurvesCircle (d : ℕ) : Set (S¹ → Euc d) :=
  {u | ContMDiff 𝓘(ℝ) (𝐈 d) 2 u ∧ ∀ x, circleDeriv u x ≠ 0}
theorem regularCurvesCircle_def (d : ℕ) : regularCurvesCircle d =
    {u | ContMDiff 𝓘(ℝ) (𝐈 d) 2 u ∧ ∀ x, circleDeriv u x ≠ 0} := by rfl
@[grind =] theorem mem_regularCurvesCircle_iff {d : ℕ} {u : S¹ → Euc d} :
    u ∈ regularCurvesCircle d ↔ ContMDiff 𝓘(ℝ) (𝐈 d) 2 u ∧ ∀ x, circleDeriv u x ≠ 0 := by rfl
private theorem comp_coe_mem_regularCurvesReal {d : ℕ} {u : S¹ → Euc d}
    (hu : u ∈ regularCurvesCircle d) : u ∘ ((↑) : ℝ → S¹) ∈ regularCurvesReal d := by
  rw [mem_regularCurvesCircle_iff] at hu
  exact ⟨contMDiff_iff_contDiff.mp (hu.1.comp (AddCircle.contMDiff_coe (1 : ℝ) 2)),
    fun t ↦ (circleDeriv_coe u t) ▸ hu.2 (t : S¹)⟩
/-- The $\mathrm{Diff}^n(S^1)$ action ($n \ge 2$) preserves `regularCurvesCircle d`. -/
theorem diffeoAction_mem_regularCurvesCircle {d : ℕ} {n : ℕ∞ω} (hn : 2 ≤ n)
    (g : S¹ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹) {u : S¹ → Euc d} (hu : u ∈ regularCurvesCircle d) :
    diffeoAction g u ∈ regularCurvesCircle d := by
  have hu_r := (mem_regularCurvesReal_iff.mp (comp_coe_mem_regularCurvesReal hu)).1
  rw [mem_regularCurvesCircle_iff] at hu ⊢; refine ⟨contMDiff_diffeoAction hn g hu.1, fun x ↦ ?_⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨φ, hφ_cd, hφ_t, -, hφ', hd1, -⟩ := exists_realLift_comp_diffeomorph hn g.symm u t
  change circleDeriv (u ∘ g.symm) (t : S¹) ≠ 0
  rw [circleDeriv_coe, hd1, ((hu_r.differentiable (by decide) (φ t)).hasDerivAt.scomp t
    (hφ_cd.differentiableAt (by decide)).hasDerivAt).deriv, ← circleDeriv_coe, hφ_t]
  exact smul_ne_zero hφ' (hu.2 _)
/-- Coordinate-free curve shortening operator $F(u)(x) = |u_x(x)|^{-2} P(u_x(x)) u_{xx}(x)$
on $\mathbb{R}$. -/
noncomputable def curveShorteningReal {d : ℕ} (u : ℝ → Euc d) (x : ℝ) : Euc d :=
  (‖deriv u x‖ ^ 2)⁻¹ • orthoProjAway (deriv u x) (deriv (deriv u) x)
theorem curveShorteningReal_def {d : ℕ} (u : ℝ → Euc d) : curveShorteningReal u =
    fun x ↦ (‖deriv u x‖ ^ 2)⁻¹ • orthoProjAway (deriv u x) (deriv (deriv u) x) := by rfl
@[simp, grind =] theorem curveShorteningReal_apply {d : ℕ} (u : ℝ → Euc d) (x : ℝ) :
    curveShorteningReal u x =
      (‖deriv u x‖ ^ 2)⁻¹ • orthoProjAway (deriv u x) (deriv (deriv u) x) := by rfl
/-- Coordinate-free curve shortening operator on $\mathbb{R}/\mathbb{Z}$. -/
noncomputable def curveShorteningCircle {d : ℕ} (u : S¹ → Euc d) (x : S¹) : Euc d :=
  (‖circleDeriv u x‖ ^ 2)⁻¹ • orthoProjAway (circleDeriv u x) (circleDeriv2 u x)
theorem curveShorteningCircle_def {d : ℕ} (u : S¹ → Euc d) : curveShorteningCircle u = fun x ↦
    (‖circleDeriv u x‖ ^ 2)⁻¹ • orthoProjAway (circleDeriv u x) (circleDeriv2 u x) := by rfl
@[simp, grind =] theorem curveShorteningCircle_apply {d : ℕ} (u : S¹ → Euc d) (x : S¹) :
    curveShorteningCircle u x =
      (‖circleDeriv u x‖ ^ 2)⁻¹ • orthoProjAway (circleDeriv u x) (circleDeriv2 u x) := by rfl
/-- Lift identity `curveShorteningCircle u ↑t = curveShorteningReal (u ∘ (↑)) t`. -/
theorem curveShorteningCircle_coe {d : ℕ} (u : S¹ → Euc d) (t : ℝ) :
    curveShorteningCircle u (t : S¹) = curveShorteningReal (u ∘ (↑)) t := by
  rw [curveShorteningCircle_apply, curveShorteningReal_apply, circleDeriv_coe, circleDeriv2_coe]
private theorem deriv_and_deriv2_comp_real {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ → V} (hu : ContDiff ℝ 2 u) {γ : ℝ → ℝ} {x : ℝ} (hγ : ContDiffAt ℝ 2 γ x) :
    deriv (u ∘ γ) x = deriv γ x • deriv u (γ x) ∧ deriv (deriv (u ∘ γ)) x =
      deriv (deriv γ) x • deriv u (γ x) + (deriv γ x ^ 2) • deriv (deriv u) (γ x) := by
  have hu_split := contDiff_succ_iff_deriv (n := (1 : ℕ∞ω)).mp hu
  obtain ⟨f', ⟨U, hU, hf'⟩, hf'_cd⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hγ
  have hγ_ev : deriv γ =ᶠ[𝓝 x] fun y ↦ f' y 1 :=
    Eventually.mono hU fun y hy ↦ (hf' y hy).hasDerivAt.deriv
  have hd1_ev : deriv (u ∘ γ) =ᶠ[𝓝 x] fun y ↦ deriv γ y • deriv u (γ y) :=
    Eventually.mono hU fun y hy ↦ ((hu_split.1 (γ y)).hasDerivAt.scomp y
      ((hf' y hy).hasDerivAt.deriv ▸ (hf' y hy).hasDerivAt)).deriv
  have hdγ_diff : DifferentiableAt ℝ (deriv γ) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
      (hf'_cd.differentiableAt (by decide))).congr_of_eventuallyEq hγ_ev
  have hdu_comp : HasDerivAt (fun y ↦ deriv u (γ y)) (deriv γ x • deriv (deriv u) (γ x)) x :=
    ((hu_split.2.2.differentiable (by decide)) (γ x)).hasDerivAt.scomp x
      (hγ.differentiableAt (by decide)).hasDerivAt
  have hd2_eq : deriv (fun y ↦ deriv γ y • deriv u (γ y)) x =
      deriv γ x • (deriv γ x • deriv (deriv u) (γ x)) + deriv (deriv γ) x • deriv u (γ x) :=
    (hdγ_diff.hasDerivAt.smul hdu_comp).deriv
  exact ⟨hd1_ev.self_of_nhds, by rw [hd1_ev.deriv_eq, hd2_eq, add_comm, smul_smul, sq]⟩
private theorem curveShorteningReal_comp_at {d : ℕ} {u : ℝ → Euc d} (hu : ContDiff ℝ 2 u)
    {γ : ℝ → ℝ} {x : ℝ} (hγ : ContDiffAt ℝ 2 γ x) (hγ' : deriv γ x ≠ 0) :
    curveShorteningReal (u ∘ γ) x = curveShorteningReal u (γ x) := by
  obtain ⟨hd1, hd2⟩ := deriv_and_deriv2_comp_real hu hγ
  rw [curveShorteningReal_apply, curveShorteningReal_apply, hd1, hd2, orthoProjAway_smul hγ',
    map_add, map_smul, orthoProjAway_self, smul_zero, zero_add, map_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]; congr 1
  by_cases hux : deriv u (γ x) = 0
  · rw [hux, norm_zero]; simp
  · have hγ2 : deriv γ x ^ 2 ≠ 0 := pow_ne_zero 2 hγ'
    have hu2 : ‖deriv u (γ x)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hux)
    field_simp [hγ2, hu2]
/-- Parameterization invariance `curveShorteningReal (u ∘ γ) x = curveShorteningReal u (γ x)`. -/
theorem curveShorteningReal_comp {d : ℕ} {u : ℝ → Euc d} (hu : u ∈ regularCurvesReal d)
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) {x : ℝ} (hγ' : deriv γ x ≠ 0) :
    curveShorteningReal (u ∘ γ) x = curveShorteningReal u (γ x) :=
  curveShorteningReal_comp_at (mem_regularCurvesReal_iff.mp hu).1 hγ.contDiffAt hγ'
/-- **Full $\mathrm{Diff}^n(\mathbb{R})$-equivariance of curve shortening** ($n \ge 2$). -/
theorem isDiffeoEquivariantOn_curveShorteningReal (d : ℕ) {n : ℕ∞ω} (hn : 2 ≤ n) :
    IsDiffeoEquivariantOn 𝓘(ℝ) ℝ n (Euc d) (regularCurvesReal d) curveShorteningReal := by
  rw [isDiffeoEquivariantOn_iff]; exact fun g u hu ↦ funext fun x ↦ curveShorteningReal_comp hu
    (contMDiff_iff_contDiff.mp (g.symm.contMDiff.of_le hn))
    (deriv_diffeomorph_ne_zero
      (ne_zero_of_lt (lt_of_lt_of_le (by decide : (0 : ℕ∞ω) < 2) hn)) g.symm x)
/-- **Full $\mathrm{Diff}^n(S^1)$-equivariance of curve shortening** ($n \ge 2$). -/
theorem isDiffeoEquivariantOn_curveShorteningCircle (d : ℕ) {n : ℕ∞ω} (hn : 2 ≤ n) :
    IsDiffeoEquivariantOn 𝓘(ℝ) S¹ n (Euc d) (regularCurvesCircle d) curveShorteningCircle := by
  rw [isDiffeoEquivariantOn_iff]; intro g u hu; funext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨φ, hφ_cd, hφ_t, -, hφ', hd1, hd2⟩ := exists_realLift_comp_diffeomorph hn g.symm u t
  have hu_r := (mem_regularCurvesReal_iff.mp (comp_coe_mem_regularCurvesReal hu)).1
  change curveShorteningCircle (u ∘ g.symm) (t : S¹) = curveShorteningCircle u (g.symm (t : S¹))
  rw [curveShorteningCircle_coe, curveShorteningReal_apply, hd1, hd2, ← curveShorteningReal_apply,
    curveShorteningReal_comp_at hu_r hφ_cd hφ', ← curveShorteningCircle_coe, hφ_t]
private theorem inner_deriv_deriv2_eq_zero_of_unitSpeed {d : ℕ} {c : ℝ → Euc d}
    (hc : ContDiff ℝ 2 c) (hunit : ∀ s, ‖deriv c s‖ = 1) (s : ℝ) :
    inner ℝ (deriv c s) (deriv (deriv c) s) = 0 := by
  have hc2 := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω)).mp hc).2.2.differentiable (by decide) s
  have hd := hc2.hasDerivAt.inner ℝ hc2.hasDerivAt
  rw [show (fun r ↦ inner ℝ (deriv c r) (deriv c r)) = fun _ ↦ (1 : ℝ) from
    funext fun r ↦ by rw [real_inner_self_eq_norm_sq, hunit r, one_pow]] at hd
  have hzero := hd.unique (hasDerivAt_const s (1 : ℝ))
  have hsymm : inner ℝ (deriv (deriv c) s) (deriv c s) =
      inner ℝ (deriv c s) (deriv (deriv c) s) := real_inner_comm _ _
  linarith
/-- On unit-speed $C^2$ curves, `curveShorteningReal c s` simplifies to `deriv (deriv c) s`. -/
theorem curveShorteningReal_of_unitSpeed {d : ℕ} {c : ℝ → Euc d} (hc : ContDiff ℝ 2 c)
    (hunit : ∀ s, ‖deriv c s‖ = 1) (s : ℝ) : curveShorteningReal c s = deriv (deriv c) s := by
  rw [curveShorteningReal_apply, hunit s, one_pow, inv_one, one_smul, orthoProjAway_apply,
    inner_deriv_deriv2_eq_zero_of_unitSpeed hc hunit s, mul_zero, zero_smul, sub_zero]
/-- Arclength reparameterization $s(x) = \int_0^x |u_x(\xi)|\,d\xi$ on $\mathbb{R}$. -/
noncomputable def arclengthParam {d : ℕ} (u : ℝ → Euc d) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, ‖deriv u ξ‖
theorem arclengthParam_def {d : ℕ} (u : ℝ → Euc d) :
    arclengthParam u = fun x ↦ ∫ ξ in (0 : ℝ)..x, ‖deriv u ξ‖ := by rfl
@[simp, grind =] theorem arclengthParam_apply {d : ℕ} (u : ℝ → Euc d) (x : ℝ) :
    arclengthParam u x = ∫ ξ in (0 : ℝ)..x, ‖deriv u ξ‖ := by rfl
/-- Fundamental theorem of calculus for `arclengthParam`: derivative equals `‖deriv u x‖`. -/
theorem hasDerivAt_arclengthParam {d : ℕ} {u : ℝ → Euc d} (hu : ContDiff ℝ 1 u) (x : ℝ) :
    HasDerivAt (arclengthParam u) ‖deriv u x‖ x := by
  have hcont := ((contDiff_succ_iff_deriv (n := (0 : ℕ∞ω)).mp hu).2.2.continuous).norm
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
/-- Nonzero evaluation witness for `arclengthParam`: the unit Hopf circle orbit has
`arclengthParam hopfUnitCircleOrbit 1 = 1`. -/
theorem arclengthParam_hopfUnitCircleOrbit_one : arclengthParam hopfUnitCircleOrbit 1 = 1 := by
  rw [arclengthParam_apply]
  have hnorm : ∀ ξ : ℝ, ‖deriv hopfUnitCircleOrbit ξ‖ = 1 := fun ξ ↦ by
    rw [(hopfUnitCircleOrbit_properties.2.2 ξ).deriv]
    have hsq : ‖hopfNormalForm 1 (hopfUnitCircleOrbit ξ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, hopfNormalForm_apply_zero, hopfNormalForm_apply_one,
        hopfUnitCircleOrbit_apply_zero, hopfUnitCircleOrbit_apply_one]
    nlinarith [norm_nonneg (hopfNormalForm 1 (hopfUnitCircleOrbit ξ))]
  simp [hnorm]
private theorem contDiff_two_arclengthParam {d : ℕ} {u : ℝ → Euc d}
    (hu : u ∈ regularCurvesReal d) :
    ContDiff ℝ 2 (arclengthParam u) ∧ ∀ x, 0 < deriv (arclengthParam u) x := by
  rw [mem_regularCurvesReal_iff] at hu; have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by decide)
  have hderiv_eq : deriv (arclengthParam u) = fun x ↦ ‖deriv u x‖ :=
    funext fun x ↦ (hasDerivAt_arclengthParam hu1 x).deriv
  have hnorm_cd : ContDiff ℝ 1 (fun x ↦ ‖deriv u x‖) := contDiff_iff_contDiffAt.mpr fun x ↦
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω)).mp hu.1).2.2).contDiffAt.norm ℝ (hu.2 x)
  exact ⟨(contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mpr
    ⟨fun x ↦ (hasDerivAt_arclengthParam hu1 x).differentiableAt,
      ⟨fun h ↦ by simp at h, hderiv_eq ▸ hnorm_cd⟩⟩,
    fun x ↦ hderiv_eq ▸ norm_pos_iff.mpr (hu.2 x)⟩
private theorem orthoProjAway_c_t_of_reparam {d : ℕ} {c : ℝ → ℝ → Euc d} {σ : ℝ → ℝ}
    {t s_t : ℝ} {c_t rhs : Euc d} (hc_diff : DifferentiableAt ℝ (Function.uncurry c) (t, σ t))
    (hσ_t : HasDerivAt σ s_t t) (hc_t : HasDerivAt (fun τ ↦ c τ (σ t)) c_t t)
    (hut : HasDerivAt (fun τ ↦ c τ (σ τ)) rhs t) :
    orthoProjAway (deriv (c t) (σ t)) c_t = orthoProjAway (deriv (c t) (σ t)) rhs := by
  let L := fderiv ℝ (Function.uncurry c) (t, σ t)
  have hf : HasFDerivAt (Function.uncurry c) L (t, σ t) := hc_diff.hasFDerivAt
  have hL_fst : HasDerivAt (fun τ ↦ c τ (σ t)) (L (1, 0)) t := by
    have h := (HasFDerivAt.comp t hf ((hasFDerivAt_id t).prodMk
      (hasFDerivAt_const (σ t) t))).hasDerivAt; exact h.congr_deriv (by simp)
  have hL_snd : HasDerivAt (c t) (L (0, 1)) (σ t) := by
    have h := (HasFDerivAt.comp (σ t) hf ((hasFDerivAt_const t (σ t)).prodMk
      (hasFDerivAt_id (σ t)))).hasDerivAt; exact h.congr_deriv (by simp)
  have hcomp : HasDerivAt (fun τ ↦ c τ (σ τ)) (L (1, s_t)) t := by
    have h := (HasFDerivAt.comp t hf ((hasFDerivAt_id t).prodMk hσ_t.hasFDerivAt)).hasDerivAt
    exact h.congr_deriv (by simp)
  have hchain : HasDerivAt (fun τ ↦ c τ (σ τ)) (c_t + s_t • deriv (c t) (σ t)) t :=
    hcomp.congr_deriv (by
      rw [show ((1 : ℝ), s_t) = (1, 0) + s_t • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, hL_fst.unique hc_t, hL_snd.deriv])
  have hproj := congrArg (orthoProjAway (deriv (c t) (σ t))) (hchain.unique hut)
  rwa [map_add, map_smul, orthoProjAway_self, smul_zero, add_zero] at hproj
/-- **Arclength reduction of curve shortening**: $P(c_s) c_t = c_{ss}$. -/
theorem arclength_curveShortening_eq {d : ℕ} {u c : ℝ → ℝ → Euc d} {t x s_t : ℝ} {c_t : Euc d}
    (hu : u t ∈ regularCurvesReal d) (hc : ContDiff ℝ 2 (c t)) (hunit : ∀ r, ‖deriv (c t) r‖ = 1)
    (hc_diff : DifferentiableAt ℝ (Function.uncurry c) (t, arclengthParam (u t) x))
    (hs_t : HasDerivAt (fun τ ↦ arclengthParam (u τ) x) s_t t)
    (hc_t : HasDerivAt (fun τ ↦ c τ (arclengthParam (u t) x)) c_t t)
    (hrel : ∀ τ y, u τ y = c τ (arclengthParam (u τ) y))
    (hut : HasDerivAt (fun τ ↦ u τ x) (curveShorteningReal (u t) x) t) :
    orthoProjAway (deriv (c t) (arclengthParam (u t) x)) c_t =
      deriv (deriv (c t)) (arclengthParam (u t) x) := by
  set r₀ := arclengthParam (u t) x; obtain ⟨hs_cd, hs_pos⟩ := contDiff_two_arclengthParam hu
  have hut' : HasDerivAt (fun τ ↦ c τ (arclengthParam (u τ) x))
      (curveShorteningReal (u t) x) t := by simpa only [← hrel] using hut
  have hcs : curveShorteningReal (u t) x = deriv (deriv (c t)) r₀ := by
    rw [(funext (hrel t) : u t = (c t) ∘ arclengthParam (u t)),
      curveShorteningReal_comp_at hc hs_cd.contDiffAt (hs_pos x).ne',
      curveShorteningReal_of_unitSpeed hc hunit r₀]
  rw [orthoProjAway_c_t_of_reparam hc_diff hs_t hc_t hut', hcs, orthoProjAway_apply,
    inner_deriv_deriv2_eq_zero_of_unitSpeed hc hunit r₀, mul_zero, zero_smul, sub_zero]
end CurveShortening

/-! ### Vortex filament equation, orientation-preserving equivariance, and counterexample -/
section VortexFilament
/-- Standard Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def euclidCross (v w : Euc 3) : Euc 3 := WithLp.toLp 2 (crossProduct v.ofLp w.ofLp)
theorem euclidCross_def (v w : Euc 3) :
    euclidCross v w = WithLp.toLp 2 (crossProduct v.ofLp w.ofLp) := by rfl
@[simp, grind =] theorem euclidCross_apply (v w : Euc 3) :
    (euclidCross v w).ofLp = crossProduct v.ofLp w.ofLp := by rfl
@[simp] theorem euclidCross_self (v : Euc 3) : euclidCross v v = 0 := by
  ext i; simp [euclidCross_def, cross_self]
@[simp] theorem euclidCross_smul_left (c : ℝ) (v w : Euc 3) :
    euclidCross (c • v) w = c • euclidCross v w := by ext i; simp [euclidCross_def]
@[simp] theorem euclidCross_smul_right (c : ℝ) (v w : Euc 3) :
    euclidCross v (c • w) = c • euclidCross v w := by ext i; simp [euclidCross_def]
@[simp] theorem euclidCross_add_right (v w₁ w₂ : Euc 3) :
    euclidCross v (w₁ + w₂) = euclidCross v w₁ + euclidCross v w₂ := by
  ext i; simp [euclidCross_def]
@[simp] theorem inner_self_euclidCross (v w : Euc 3) : inner ℝ v (euclidCross v w) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, euclidCross_apply]
  exact dot_self_cross v.ofLp w.ofLp
/-- Coordinate-free vortex filament operator $F(u)(x) = |u_x(x)|^{-3} (u_x(x) \times u_{xx}(x))$
on $\mathbb{R}$. -/
noncomputable def vortexFilamentReal (u : ℝ → Euc 3) (x : ℝ) : Euc 3 :=
  (‖deriv u x‖ ^ 3)⁻¹ • euclidCross (deriv u x) (deriv (deriv u) x)
theorem vortexFilamentReal_def (u : ℝ → Euc 3) : vortexFilamentReal u =
    fun x ↦ (‖deriv u x‖ ^ 3)⁻¹ • euclidCross (deriv u x) (deriv (deriv u) x) := by rfl
@[simp, grind =] theorem vortexFilamentReal_apply (u : ℝ → Euc 3) (x : ℝ) :
    vortexFilamentReal u x =
      (‖deriv u x‖ ^ 3)⁻¹ • euclidCross (deriv u x) (deriv (deriv u) x) := by rfl
/-- Coordinate-free vortex filament operator on $\mathbb{R}/\mathbb{Z}$. -/
noncomputable def vortexFilamentCircle (u : S¹ → Euc 3) (x : S¹) : Euc 3 :=
  (‖circleDeriv u x‖ ^ 3)⁻¹ • euclidCross (circleDeriv u x) (circleDeriv2 u x)
theorem vortexFilamentCircle_def (u : S¹ → Euc 3) : vortexFilamentCircle u = fun x ↦
    (‖circleDeriv u x‖ ^ 3)⁻¹ • euclidCross (circleDeriv u x) (circleDeriv2 u x) := by rfl
@[simp, grind =] theorem vortexFilamentCircle_apply (u : S¹ → Euc 3) (x : S¹) :
    vortexFilamentCircle u x =
      (‖circleDeriv u x‖ ^ 3)⁻¹ • euclidCross (circleDeriv u x) (circleDeriv2 u x) := by rfl
/-- Lift identity `vortexFilamentCircle u ↑t = vortexFilamentReal (u ∘ (↑)) t`. -/
theorem vortexFilamentCircle_coe (u : S¹ → Euc 3) (t : ℝ) :
    vortexFilamentCircle u (t : S¹) = vortexFilamentReal (u ∘ (↑)) t := by
  rw [vortexFilamentCircle_apply, vortexFilamentReal_apply, circleDeriv_coe, circleDeriv2_coe]
private theorem inv_abs_pow_three_mul_pow_three {r : ℝ} (hr : r ≠ 0) :
    (|r| ^ 3)⁻¹ * r ^ 3 = Real.sign r := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg, show (-r) ^ 3 = -(r ^ 3) by ring, inv_neg,
      neg_mul, inv_mul_cancel₀ (pow_ne_zero 3 hr)]
  · exact (hr rfl).elim
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos, inv_mul_cancel₀ (pow_ne_zero 3 hr)]
private theorem vortexFilamentReal_comp_at {u : ℝ → Euc 3} (hu : ContDiff ℝ 2 u)
    {γ : ℝ → ℝ} {x : ℝ} (hγ : ContDiffAt ℝ 2 γ x) (hγ' : deriv γ x ≠ 0) :
    vortexFilamentReal (u ∘ γ) x = Real.sign (deriv γ x) • vortexFilamentReal u (γ x) := by
  obtain ⟨hd1, hd2⟩ := deriv_and_deriv2_comp_real hu hγ
  rw [vortexFilamentReal_apply, vortexFilamentReal_apply, hd1, hd2, euclidCross_add_right,
    euclidCross_smul_left, euclidCross_smul_right, euclidCross_self, smul_zero, smul_zero,
    zero_add, euclidCross_smul_left, euclidCross_smul_right, smul_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, smul_smul, smul_smul]
  congr 1; rw [mul_inv_rev, ← inv_abs_pow_three_mul_pow_three hγ']; ring
/-- **Signed transformation law for `vortexFilamentReal`**. -/
theorem vortexFilamentReal_comp {u : ℝ → Euc 3} (hu : u ∈ regularCurvesReal 3)
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) {x : ℝ} (hγ' : deriv γ x ≠ 0) :
    vortexFilamentReal (u ∘ γ) x = Real.sign (deriv γ x) • vortexFilamentReal u (γ x) :=
  vortexFilamentReal_comp_at (mem_regularCurvesReal_iff.mp hu).1 hγ.contDiffAt hγ'
/-- **Signed transformation law for `vortexFilamentCircle`** on $\mathrm{Diff}^n(S^1)$. -/
theorem vortexFilamentCircle_comp_diffeomorph {n : ℕ∞ω} (hn : 2 ≤ n) {u : S¹ → Euc 3}
    (hu : u ∈ regularCurvesCircle 3) (g : S¹ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹) (x : S¹) :
    vortexFilamentCircle (u ∘ g) x = Real.sign (cJac g x) • vortexFilamentCircle u (g x) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨φ, hφ_cd, hφ_t, hφ_d, hφ', hd1, hd2⟩ := exists_realLift_comp_diffeomorph hn g u t
  have hu_r := (mem_regularCurvesReal_iff.mp (comp_coe_mem_regularCurvesReal hu)).1
  rw [vortexFilamentCircle_coe, vortexFilamentReal_apply, hd1, hd2, ← vortexFilamentReal_apply,
    vortexFilamentReal_comp_at hu_r hφ_cd hφ', hφ_d, ← vortexFilamentCircle_coe, hφ_t]
/-- Orientation-preserving $C^n$ diffeomorphisms $\mathrm{Diff}^+(\mathbb{R}/\mathbb{Z})$. -/
def IsOrientationPreservingCircleDiffeo {n : ℕ∞ω} (g : S¹ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹) : Prop :=
  ∀ x : S¹, 0 < cJac g x
theorem isOrientationPreservingCircleDiffeo_def {n : ℕ∞ω} (g : S¹ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹) :
    IsOrientationPreservingCircleDiffeo g = ∀ x : S¹, 0 < cJac g x := by rfl
@[grind =] theorem isOrientationPreservingCircleDiffeo_iff {n : ℕ∞ω}
    {g : S¹ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹} :
    IsOrientationPreservingCircleDiffeo g ↔ ∀ x : S¹, 0 < cJac g x := by rfl
/-- The identity diffeomorphism on $S^1$ is orientation-preserving. -/
theorem isOrientationPreservingCircleDiffeo_one {n : ℕ∞ω} :
    IsOrientationPreservingCircleDiffeo (1 : S¹ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹) := fun x ↦ by
  rw [Diffeomorph.coe_one, mfderiv_id]; exact zero_lt_one
/-- Composition preserves orientation-preserving $C^n$ circle diffeomorphisms ($n \ne 0$). -/
theorem isOrientationPreservingCircleDiffeo_mul {n : ℕ∞ω} (hn : n ≠ 0)
    {g₁ g₂ : S¹ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹} (hg₁ : IsOrientationPreservingCircleDiffeo g₁)
    (hg₂ : IsOrientationPreservingCircleDiffeo g₂) :
    IsOrientationPreservingCircleDiffeo (g₁ * g₂) := by
  rw [isOrientationPreservingCircleDiffeo_iff] at hg₁ hg₂ ⊢; intro x
  have hmfd := congrArg ev₁
    (mfderiv_comp x (g₁.mdifferentiable hn (g₂ x)) (g₂.mdifferentiable hn x))
  have hmul : cJac (g₁ * g₂) x = cJac g₂ x * cJac g₁ (g₂ x) :=
    hmfd.trans (clm_real_comp_apply_one (mfderiv 𝓘(ℝ) 𝓘(ℝ) g₁ (g₂ x)) (mfderiv 𝓘(ℝ) 𝓘(ℝ) g₂ x))
  rw [hmul]; exact mul_pos (hg₂ x) (hg₁ (g₂ x))
/-- Inversion preserves orientation-preserving $C^n$ circle diffeomorphisms ($n \ne 0$). -/
theorem isOrientationPreservingCircleDiffeo_inv {n : ℕ∞ω} (hn : n ≠ 0)
    {g : S¹ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹} (hg : IsOrientationPreservingCircleDiffeo g) :
    IsOrientationPreservingCircleDiffeo g⁻¹ := by
  rw [isOrientationPreservingCircleDiffeo_iff] at hg ⊢; intro x; rw [Diffeomorph.inv_def]
  have hmfd := congrArg ev₁
    (mfderiv_comp x (g.mdifferentiable hn (g.symm x)) (g.symm.mdifferentiable hn x))
  rw [show ⇑g ∘ ⇑g.symm = id from funext g.apply_symm_apply, mfderiv_id] at hmfd
  exact pos_of_mul_pos_left
    ((hmfd.trans (clm_real_comp_apply_one _ _)) ▸ zero_lt_one) (hg (g.symm x)).le
/-- Every Freezing reconstruction diffeomorphism on $S^1$ is orientation-preserving. -/
theorem isOrientationPreservingCircleDiffeo_reconstructionDiffeomorph
    (μ : ℝ → (x : S¹) → TangentSpace 𝓘(ℝ) x)
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ)) (𝓘(ℝ)).tangent ∞
      (fun p : ℝ × S¹ ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle 𝓘(ℝ) S¹)))
    (t : ℝ) : IsOrientationPreservingCircleDiffeo (reconstructionDiffeomorph μ hμ t) := by
  rw [isOrientationPreservingCircleDiffeo_iff]; intro x
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  let φ : ℝ → ℝ := fun s ↦ cJac (reconstructionDiffeomorph μ hμ s) (t₀ : S¹)
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]; intro s₀
    let Ψ : ℝ × ℝ → S¹ := fun q ↦ reconstructionDiffeomorph μ hμ q.1 (q.2 : S¹)
    have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ Ψ := (contMDiff_reconstructionDiffeomorph μ hμ).comp
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff).prodMk
        ((AddCircle.contMDiff_coe (1 : ℝ) ∞).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff))
    let y₀ := Ψ (s₀, t₀); let c := chartAt ℝ y₀
    have hc_mdiff : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ c c.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ)) y₀)
    have hU_open : IsOpen (Ψ ⁻¹' c.source) := c.open_source.preimage hΨ.continuous
    have hp₀ : (s₀, t₀) ∈ Ψ ⁻¹' c.source := mem_chart_source ℝ y₀
    have hF_cd : ContDiffOn ℝ ∞ (c ∘ Ψ) (Ψ ⁻¹' c.source) :=
      contMDiffOn_iff_contDiffOn.mp (hc_mdiff.comp hΨ.contMDiffOn fun _ hq ↦ hq)
    have hpair : ContinuousAt (fun s ↦ (s, t₀)) s₀ := continuousAt_id.prodMk continuousAt_const
    refine (ContinuousAt.comp (f := fun s : ℝ ↦ (s, t₀))
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.continuousAt).comp
        ((hF_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)).continuousAt
          (hU_open.mem_nhds hp₀))) hpair).congr ?_
    filter_upwards [hpair.preimage_mem_nhds (hU_open.mem_nhds hp₀)] with s hs
    have hf_slice : HasFDerivAt
        (fun r : ℝ ↦ (c : S¹ → ℝ) (reconstructionDiffeomorph μ hμ s (r : S¹)))
        ((fderiv ℝ (c ∘ Ψ) (s, t₀)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) t₀ :=
      ((hF_cd.contDiffAt (hU_open.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt.comp t₀
        ((hasFDerivAt_const s t₀).prodMk (hasFDerivAt_id t₀))
    exact hf_slice.hasDerivAt.deriv.symm.trans (deriv_chart_comp_coe_eq_cJac
      ((reconstructionDiffeomorph μ hμ s).contMDiff.of_le (by decide)) hs)
  have hφ0 : φ 0 = 1 := by
    dsimp only [φ]; rw [reconstructionDiffeomorph_zero, Diffeomorph.coe_one, mfderiv_id]; rfl
  have hφ_ne : ∀ s, φ s ≠ 0 := fun s ↦
    cJac_diffeomorph_ne_zero (by simp) (reconstructionDiffeomorph μ hμ s) _
  by_contra hnot
  obtain ⟨s, -, hs0⟩ := intermediate_value_uIcc hφ_cont.continuousOn
    ⟨min_le_of_right_le (lt_of_le_of_ne (not_lt.mp hnot) (hφ_ne t)).le,
      le_max_of_le_left (hφ0 ▸ zero_le_one)⟩
  exact hφ_ne s hs0
/-- **Orientation-preserving equivariance of `vortexFilamentCircle`**. -/
theorem vortexFilamentCircle_diffeoAction_of_orientationPreserving {n : ℕ∞ω} (hn : 2 ≤ n)
    {g : S¹ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹} (hg : IsOrientationPreservingCircleDiffeo g)
    {u : S¹ → Euc 3} (hu : u ∈ regularCurvesCircle 3) :
    vortexFilamentCircle (diffeoAction g u) = diffeoAction g (vortexFilamentCircle u) := by
  have hn0 : n ≠ 0 := ne_zero_of_lt (lt_of_lt_of_le (by decide : (0 : ℕ∞ω) < 2) hn)
  have hginv := isOrientationPreservingCircleDiffeo_iff.mp
    (isOrientationPreservingCircleDiffeo_inv hn0 hg)
  funext x; have hpos : 0 < cJac g.symm x := by simpa only [Diffeomorph.inv_def] using hginv x
  change vortexFilamentCircle (u ∘ g.symm) x = vortexFilamentCircle u (g.symm x)
  rw [vortexFilamentCircle_comp_diffeomorph hn hu g.symm x, Real.sign_of_pos hpos, one_smul]
/-- Orientation-reversing negation diffeomorphism $\theta \mapsto -\theta$ on $S^1$. -/
noncomputable def negCircleDiffeomorph : S¹ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹ where
  toEquiv := Equiv.neg S¹
  contMDiff_toFun := contMDiff_neg 𝓘(ℝ) ∞
  contMDiff_invFun := contMDiff_neg 𝓘(ℝ) ∞
theorem negCircleDiffeomorph_def : (negCircleDiffeomorph : S¹ → S¹) = fun x ↦ -x := by rfl
@[simp, grind =] theorem negCircleDiffeomorph_apply (x : S¹) :
    negCircleDiffeomorph x = -x := by rfl
@[simp] theorem negCircleDiffeomorph_symm : negCircleDiffeomorph.symm = negCircleDiffeomorph := by
  ext x; rfl
section EquatorCounterexample
local notation "τ₂" => (2 * Real.pi)
/-- Unit-periodicity of the equatorial circle parameterization in $\mathbb{R}^3$. -/
theorem periodic_equatorCircle : Function.Periodic
    (fun t : ℝ ↦ WithLp.toLp 2 ![Real.cos (τ₂ * t), Real.sin (τ₂ * t), 0]) (1 : ℝ) := fun t ↦ by
  ext i; fin_cases i <;>
    simp [show τ₂ * (t + 1) = τ₂ * t + τ₂ by ring, Real.cos_add_two_pi, Real.sin_add_two_pi]
/-- Smooth regular equatorial circle curve $u : \mathbb{R}/\mathbb{Z} \to \mathbb{R}^3$. -/
noncomputable def equatorCircleCurve : S¹ → Euc 3 := periodic_equatorCircle.lift
theorem equatorCircleCurve_def : equatorCircleCurve = periodic_equatorCircle.lift := by rfl
@[simp, grind =] theorem equatorCircleCurve_coe (t : ℝ) :
    equatorCircleCurve (t : S¹) = WithLp.toLp 2 ![Real.cos (τ₂ * t), Real.sin (τ₂ * t), 0] :=
  periodic_equatorCircle.lift_coe t
private noncomputable def eqLift (t : ℝ) : Euc 3 :=
  Real.cos (τ₂ * t) • eSingle 0 1 + Real.sin (τ₂ * t) • eSingle 1 1
private theorem equatorCircleCurve_comp_coe : equatorCircleCurve ∘ ((↑) : ℝ → S¹) = eqLift := by
  ext t i; fin_cases i <;> simp [eqLift]
private theorem hasDerivAt_eqLift (t : ℝ) : HasDerivAt eqLift
    ((-τ₂ * Real.sin (τ₂ * t)) • eSingle 0 1 + (τ₂ * Real.cos (τ₂ * t)) • eSingle 1 1) t := by
  have hlin := ((hasDerivAt_id t).const_mul τ₂).congr_deriv (mul_one _)
  exact ((((Real.hasDerivAt_cos (τ₂ * t)).comp t hlin).congr_deriv (by ring)).smul_const _).add
    ((((Real.hasDerivAt_sin (τ₂ * t)).comp t hlin).congr_deriv (by ring)).smul_const _)
/-- `equatorCircleCurve` is a regular $C^2$ closed curve in $\mathbb{R}^3$. -/
theorem equatorCircleCurve_mem_regularCurvesCircle :
    equatorCircleCurve ∈ regularCurvesCircle 3 := by
  rw [mem_regularCurvesCircle_iff]
  have hcd : ContDiff ℝ ∞ eqLift :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)
  have hsmooth : ContMDiff 𝓘(ℝ) (𝐈 3) ∞ equatorCircleCurve := by
    rw [← (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
      QuotientAddGroup.mk_surjective le_rfl, equatorCircleCurve_comp_coe]
    exact contMDiff_iff_contDiff.mpr hcd
  refine ⟨hsmooth.of_le (by simp), fun x ↦ ?_⟩; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circleDeriv_coe, equatorCircleCurve_comp_coe, (hasDerivAt_eqLift t).deriv]; intro h0
  have hsin : Real.sin (τ₂ * t) = 0 := by
    simpa [Real.pi_ne_zero] using congrArg (fun v : Euc 3 ↦ v.ofLp 0) h0
  have hcos : Real.cos (τ₂ * t) = 0 := by
    simpa [Real.pi_ne_zero] using congrArg (fun v : Euc 3 ↦ v.ofLp 1) h0
  have hsq := Real.sin_sq_add_cos_sq (τ₂ * t); rw [hsin, hcos] at hsq; norm_num at hsq
/-- Pointwise equivariance failure of `vortexFilamentCircle` under `negCircleDiffeomorph`. -/
theorem vortexFilamentCircle_diffeoAction_negCircle_ne :
    vortexFilamentCircle (diffeoAction negCircleDiffeomorph equatorCircleCurve) 0 ≠
      diffeoAction negCircleDiffeomorph (vortexFilamentCircle equatorCircleCurve) 0 := by
  have hd1 : deriv eqLift = fun t ↦
      (-τ₂ * Real.sin (τ₂ * t)) • eSingle 0 1 + (τ₂ * Real.cos (τ₂ * t)) • eSingle 1 1 :=
    funext fun t ↦ (hasDerivAt_eqLift t).deriv
  have hd2_0 : HasDerivAt (deriv eqLift) ((-τ₂ ^ 2) • eSingle 0 1) 0 := by
    rw [hd1]; have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul τ₂).congr_deriv (mul_one _)
    have h0 : HasDerivAt (fun s ↦ -τ₂ * Real.sin (τ₂ * s)) (-τ₂ ^ 2) 0 :=
      (((Real.hasDerivAt_sin (τ₂ * 0)).comp 0 hlin).const_mul (-τ₂)).congr_deriv (by simp; ring)
    have h1 : HasDerivAt (fun s ↦ τ₂ * Real.cos (τ₂ * s)) 0 0 :=
      (((Real.hasDerivAt_cos (τ₂ * 0)).comp 0 hlin).const_mul τ₂).congr_deriv (by simp)
    exact ((h0.smul_const (eSingle (0 : Fin 3) (1 : ℝ))).add
      (h1.smul_const (eSingle (1 : Fin 3) (1 : ℝ)))).congr_deriv (by simp)
  have hv2 : (vortexFilamentCircle equatorCircleCurve 0).ofLp 2 ≠ 0 := by
    rw [show (0 : S¹) = ((0 : ℝ) : S¹) from (QuotientAddGroup.mk_zero _).symm,
      vortexFilamentCircle_coe, equatorCircleCurve_comp_coe, vortexFilamentReal_apply,
      hd2_0.deriv, hd1]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_smul, zero_add,
      euclidCross_smul_left, euclidCross_smul_right, WithLp.ofLp_smul, Pi.smul_apply,
      euclidCross_apply, cross_apply, smul_eq_mul, EuclideanSpace.single]
    have hpi : 0 < τ₂ := by positivity
    have hn : 0 < ‖τ₂ • (eSingle (1 : Fin 3) (1 : ℝ))‖ := norm_pos_iff.mpr (smul_ne_zero hpi.ne'
      fun he ↦ by simpa using congrArg (fun v : Euc 3 ↦ v.ofLp 1) he)
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero 3 hn.ne')) (by norm_num)
  have hmfd_neg : cJac negCircleDiffeomorph 0 = -1 := by
    rw [show (⇑negCircleDiffeomorph : S¹ → S¹) = fun y ↦ (-1 : ℤ) • y from
      funext fun y ↦ (neg_one_zsmul y).symm, AddCircle.mfderiv_zsmul]; simp
  have hlhs : vortexFilamentCircle (diffeoAction negCircleDiffeomorph equatorCircleCurve) 0 =
      -vortexFilamentCircle equatorCircleCurve 0 := by
    change vortexFilamentCircle (equatorCircleCurve ∘ negCircleDiffeomorph.symm) 0 = _
    rw [negCircleDiffeomorph_symm, vortexFilamentCircle_comp_diffeomorph (by simp)
      equatorCircleCurve_mem_regularCurvesCircle negCircleDiffeomorph 0, hmfd_neg,
      negCircleDiffeomorph_apply, neg_zero, Real.sign_neg, Real.sign_one, neg_one_smul]
  rw [hlhs, diffeoAction_apply, negCircleDiffeomorph_symm, negCircleDiffeomorph_apply, neg_zero]
  intro heq; have h2 := congrArg (fun v : Euc 3 ↦ v.ofLp 2) heq
  simp only [WithLp.ofLp_neg, Pi.neg_apply] at h2; exact hv2 (by linarith)
end EquatorCounterexample
/-- **Failure of full $\mathrm{Diff}^\infty(S^1)$-equivariance for `vortexFilamentCircle`**. -/
theorem not_isDiffeoEquivariantOn_vortexFilamentCircle :
    ¬ IsDiffeoEquivariantOn 𝓘(ℝ) S¹ ∞ (Euc 3) (regularCurvesCircle 3) vortexFilamentCircle := by
  rw [isDiffeoEquivariantOn_iff]; intro h
  exact vortexFilamentCircle_diffeoAction_negCircle_ne (congrFun
    (h negCircleDiffeomorph equatorCircleCurve equatorCircleCurve_mem_regularCurvesCircle) 0)
/-- On unit-speed curves in $\mathbb{R}^3$, `vortexFilamentReal c s` simplifies to
$c'(s) \times c''(s)$. -/
theorem vortexFilamentReal_of_unitSpeed {c : ℝ → Euc 3} (hunit : ∀ s, ‖deriv c s‖ = 1) (s : ℝ) :
    vortexFilamentReal c s = euclidCross (deriv c s) (deriv (deriv c) s) := by
  rw [vortexFilamentReal_apply, hunit s, one_pow, inv_one, one_smul]
/-- **Arclength reduction of the vortex filament equation**: $P(c_s) c_t = c_s \times c_{ss}$. -/
theorem arclength_vortexFilament_eq {u c : ℝ → ℝ → Euc 3} {t x s_t : ℝ} {c_t : Euc 3}
    (hu : u t ∈ regularCurvesReal 3) (hc : ContDiff ℝ 2 (c t)) (hunit : ∀ r, ‖deriv (c t) r‖ = 1)
    (hc_diff : DifferentiableAt ℝ (Function.uncurry c) (t, arclengthParam (u t) x))
    (hs_t : HasDerivAt (fun τ ↦ arclengthParam (u τ) x) s_t t)
    (hc_t : HasDerivAt (fun τ ↦ c τ (arclengthParam (u t) x)) c_t t)
    (hrel : ∀ τ y, u τ y = c τ (arclengthParam (u τ) y))
    (hut : HasDerivAt (fun τ ↦ u τ x) (vortexFilamentReal (u t) x) t) :
    orthoProjAway (deriv (c t) (arclengthParam (u t) x)) c_t =
      euclidCross (deriv (c t) (arclengthParam (u t) x))
        (deriv (deriv (c t)) (arclengthParam (u t) x)) := by
  set r₀ := arclengthParam (u t) x; obtain ⟨hs_cd, hs_pos⟩ := contDiff_two_arclengthParam hu
  have hut' : HasDerivAt (fun τ ↦ c τ (arclengthParam (u τ) x))
      (vortexFilamentReal (u t) x) t := by simpa only [← hrel] using hut
  have hvf : vortexFilamentReal (u t) x =
      euclidCross (deriv (c t) r₀) (deriv (deriv (c t)) r₀) := by
    rw [(funext (hrel t) : u t = (c t) ∘ arclengthParam (u t)),
      vortexFilamentReal_comp_at hc hs_cd.contDiffAt (hs_pos x).ne', Real.sign_of_pos (hs_pos x),
      one_smul, vortexFilamentReal_of_unitSpeed hunit r₀]
  rw [orthoProjAway_c_t_of_reparam hc_diff hs_t hc_t hut', hvf, orthoProjAway_apply,
    inner_self_euclidCross, mul_zero, zero_smul, sub_zero]
end VortexFilament

/-! ### Mean curvature flow, induced metric equivariance, and Gramian divergence formula -/
section MeanCurvatureFlow
section SmoothImmersions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
/-- Smooth immersions $u : M \to \mathbb{R}^d$ with everywhere injective manifold differential. -/
def smoothImmersions (d : ℕ) : Set (M → Euc d) :=
  {u | ContMDiff I (𝐈 d) ∞ u ∧ ∀ x, Function.Injective (mfderiv I (𝐈 d) u x)}
theorem smoothImmersions_def (d : ℕ) : smoothImmersions I M d =
    {u | ContMDiff I (𝐈 d) ∞ u ∧ ∀ x, Function.Injective (mfderiv I (𝐈 d) u x)} := by rfl
@[grind =] theorem mem_smoothImmersions_iff {d : ℕ} {u : M → Euc d} :
    u ∈ smoothImmersions I M d ↔
      ContMDiff I (𝐈 d) ∞ u ∧ ∀ x, Function.Injective (mfderiv I (𝐈 d) u x) := by rfl
/-- The $\mathrm{Diff}^\infty(M)$ action preserves `smoothImmersions I M d`. -/
theorem diffeoAction_mem_smoothImmersions {d : ℕ} (g : M ≃ₘ^∞⟮I, I⟯ M) {u : M → Euc d}
    (hu : u ∈ smoothImmersions I M d) : diffeoAction g u ∈ smoothImmersions I M d := by
  rw [mem_smoothImmersions_iff] at hu ⊢; refine ⟨contMDiff_diffeoAction le_rfl g hu.1, fun x ↦ ?_⟩
  change Function.Injective (mfderiv I (𝐈 d) (u ∘ g.symm) x)
  rw [mfderiv_comp x (hu.1.mdifferentiable (by simp) (g.symm x))
    (g.symm.mdifferentiable (by simp) x)]
  exact (hu.2 (g.symm x)).comp (g.symm.isInvertible_mfderiv (x := x) (by simp)).injective
end SmoothImmersions
section InducedMetricAndFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Induced $C^\infty$ Riemannian metric $u^* g_{\mathrm{Eucl}}$ along a smooth immersion. -/
noncomputable def inducedImmersionMetric {d : ℕ} (u : M → Euc d)
    (hu : u ∈ smoothImmersions I M d) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  ((riemannianMetricVectorSpace (Euc d)).ofLE (m := ∞) le_top).pullback u
    (by simpa using ((mem_smoothImmersions_iff I M).mp hu).1)
    ((mem_smoothImmersions_iff I M).mp hu).2
theorem inducedImmersionMetric_def {d : ℕ} (u : M → Euc d) (hu : u ∈ smoothImmersions I M d) :
    inducedImmersionMetric I u hu =
      ((riemannianMetricVectorSpace (Euc d)).ofLE (m := ∞) le_top).pullback u
        (by simpa using ((mem_smoothImmersions_iff I M).mp hu).1)
        ((mem_smoothImmersions_iff I M).mp hu).2 := by rfl
@[simp, grind =] theorem inducedImmersionMetric_inner {d : ℕ} (u : M → Euc d)
    (hu : u ∈ smoothImmersions I M d) (x : M) (v w : TangentSpace I x) :
    (inducedImmersionMetric I u hu).inner x v w =
      inner ℝ (mfderiv I (𝐈 d) u x v) (mfderiv I (𝐈 d) u x w) := by
  rw [inducedImmersionMetric_def, ContMDiffRiemannianMetric.pullback_inner,
    ContMDiffRiemannianMetric.ofLE_inner]; rfl
omit [FiniteDimensional ℝ E] in
local instance instIsManifoldOneOfTop : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
omit [FiniteDimensional ℝ E] in
local instance instIsManifoldTwoOfTop : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
local instance instIsContMDiffOneWithMetric
    (G : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric G ↦ TangentSpace I x) := by
  obtain ⟨b, hb, hinner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
    (IB := I) (n := ∞) (F := E) (E := fun x : WithMetric G ↦ TangentSpace I x)
  exact ⟨b, hb.of_le (by decide), hinner⟩
variable (M) in
/-- Mean curvature flow operator $F(u) = \Delta_{u^* g_{\mathrm{Eucl}}} u$ on $M$. -/
noncomputable def meanCurvatureFlowOp (d : ℕ) (u : M → Euc d) : M → Euc d := by
  classical
  exact if hu : u ∈ smoothImmersions I M d then fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
    laplaceBeltrami I ((fun y : M ↦ (u y).ofLp i) ∘ ofWM) (toWM (inducedImmersionMetric I u hu) x)
  else 0
theorem meanCurvatureFlowOp_def (d : ℕ) (u : M → Euc d) : meanCurvatureFlowOp I M d u =
    @dite _ (u ∈ smoothImmersions I M d) (Classical.propDecidable _)
      (fun hu x ↦ WithLp.toLp 2 fun i : Fin d ↦
        laplaceBeltrami I ((fun y : M ↦ (u y).ofLp i) ∘ ofWM)
          (toWM (inducedImmersionMetric I u hu) x)) (fun _ ↦ 0) := by rfl
@[simp, grind =] theorem meanCurvatureFlowOp_ofLp_of_mem {d : ℕ} {u : M → Euc d}
    (hu : u ∈ smoothImmersions I M d) (x : M) (i : Fin d) :
    (meanCurvatureFlowOp I M d u x).ofLp i =
      laplaceBeltrami I ((fun y : M ↦ (u y).ofLp i) ∘ ofWM)
        (toWM (inducedImmersionMetric I u hu) x) := by
  rw [meanCurvatureFlowOp_def, dite_eq_left_of_eq_true (eq_true hu)]
/-- **Full $\mathrm{Diff}^\infty(M)$-equivariance of mean curvature flow**. -/
theorem isDiffeoEquivariantOn_meanCurvatureFlowOp (d : ℕ) :
    IsDiffeoEquivariantOn I M ∞ (Euc d) (smoothImmersions I M d) (meanCurvatureFlowOp I M d) := by
  rw [isDiffeoEquivariantOn_iff]; intro g u hu
  have hu' := diffeoAction_mem_smoothImmersions I M g hu
  have hu_sm := ((mem_smoothImmersions_iff I M).mp hu).1
  let G' := inducedImmersionMetric I (diffeoAction g u) hu'
  let G := inducedImmersionMetric I u hu
  let Ψ : WithMetric G' ≃ₘ^∞⟮I, I⟯ WithMetric G :=
    (WithMetric.diffeomorph G' ∞).trans (g.symm.trans (WithMetric.diffeomorph G ∞).symm)
  let Φ : RiemannianIsometry I I (WithMetric G') (WithMetric G) :=
    { toDiffeomorph := Ψ, inner_mfderiv' := fun x' v w ↦ by
        rw [WithMetric.inner_def, WithMetric.inner_def, inducedImmersionMetric_inner,
          inducedImmersionMetric_inner]
        have hm : ∀ z : TangentSpace I x',
            mfderiv I (𝐈 d) u (Ψ x').ofWithMetric (mfderiv I I ofWM (Ψ x') (mfderiv I I Ψ x' z)) =
            mfderiv I (𝐈 d) (diffeoAction g u) x'.ofWithMetric (mfderiv I I ofWM x' z) := fun z ↦ by
          have h := congrArg (fun f ↦ mfderiv I (𝐈 d) f x' z)
            (show (u ∘ ofWM) ∘ ⇑Ψ = diffeoAction g u ∘ ofWM from
              funext fun y ↦ by simp [Ψ, diffeoAction_apply])
          rw [mfderiv_comp x'
            ((hu_sm.comp WithMetric.contMDiff_ofWithMetric).mdifferentiable (by simp) (Ψ x'))
            (Ψ.mdifferentiable (by simp) x'), ContinuousLinearMap.comp_apply,
            WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
            WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply] at h
          exact h
        rw [hm v, hm w]; rfl }
  have hΦ : (Φ : WithMetric G' → WithMetric G) = Ψ := rfl
  ext x i; rw [diffeoAction_apply, meanCurvatureFlowOp_ofLp_of_mem I hu',
    meanCurvatureFlowOp_ofLp_of_mem I hu]
  let f : WithMetric G → ℝ := (fun y : M ↦ (u y).ofLp i) ∘ ofWM
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f :=
    (((contMDiff_iff_contDiff.mpr (EuclideanSpace.proj i).contDiff).comp
      (hu_sm.comp WithMetric.contMDiff_ofWithMetric))).of_le (by decide)
  have hf_comp : ((fun y : M ↦ (diffeoAction g u y).ofLp i) ∘ ofWM : WithMetric G' → ℝ) = f ∘ Φ :=
    funext fun z ↦ by simp [f, hΦ, Ψ, diffeoAction_apply]
  let x₀ := toWM G' x; have hΦx : Φ x₀ = toWM G (g.symm x) := by ext; rw [hΦ]; simp [x₀, Ψ]
  let b := stdOrthonormalBasis ℝ (TangentSpace I x₀)
  rw [hf_comp, laplaceBeltrami_eq_sum_hessian I (f ∘ Φ) x₀ b, ← hΦx,
    laplaceBeltrami_eq_sum_hessian I f (Φ x₀) (b.map (Φ.mfderivToLinearIsometryEquiv x₀))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Φ.isLocalRiemannianIsometry.hessian_comp hf2.contMDiffAt (b k) (b k)]; simp
/-- **Local divergence-form Laplace-Beltrami identity** on
`WithMetric (inducedImmersionMetric I u hu)`. -/
theorem chartVolumeDensity_mul_laplaceBeltrami_inducedImmersionMetric {d : ℕ} {u : M → Euc d}
    (hu : u ∈ smoothImmersions I M d) (α : WithMetric (inducedImmersionMetric I u hu))
    {y : WithMetric (inducedImmersionMetric I u hu)}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    {f : WithMetric (inducedImmersionMetric I u hu) → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    chartVolumeDensity (I := I) α y * laplaceBeltrami I f y =
      ∑ k, mvfderiv I (fun z ↦ chartVolumeDensity (I := I) α z *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k z
          (mgradient I f z)) y (Riemannian.Tensor.chartLocalFrame (I := I) α k y) := by
  have : IsManifold I (1 + 1) (WithMetric (inducedImmersionMetric I u hu)) := by
    norm_num; infer_instance
  rw [laplaceBeltrami_def]; exact TauCeti.chartVolumeDensity_mul_divergence α hy
    (((contMDiff_mgradient (n := 1) hf) y).mdifferentiableAt one_ne_zero)
end InducedMetricAndFlow
/-- Immersion Gram matrix $(u_x^\top u_x)_{ij} = \langle \partial_i u(x), \partial_j u(x) \rangle$
for $u : \mathbb{R}^p \to \mathbb{R}^d$. -/
noncomputable def immersionGramMatrix {p d : ℕ} (u : Euc p → Euc d) (x : Euc p) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (fderiv ℝ u x (eSingle i 1)) (fderiv ℝ u x (eSingle j 1))
theorem immersionGramMatrix_def {p d : ℕ} (u : Euc p → Euc d) (x : Euc p) :
    immersionGramMatrix u x = Matrix.of fun i j ↦
      inner ℝ (fderiv ℝ u x (eSingle i 1)) (fderiv ℝ u x (eSingle j 1)) := by rfl
@[simp, grind =] theorem immersionGramMatrix_apply {p d : ℕ} (u : Euc p → Euc d) (x : Euc p)
    (i j : Fin p) : immersionGramMatrix u x i j =
      inner ℝ (fderiv ℝ u x (eSingle i 1)) (fderiv ℝ u x (eSingle j 1)) := by rfl
/-- Gramian determinant $\mathbf{g}(u)(x) = \sqrt{\det(u_x(x)^\top u_x(x))}$. -/
noncomputable def immersionGramianDet {p d : ℕ} (u : Euc p → Euc d) (x : Euc p) : ℝ :=
  Real.sqrt (immersionGramMatrix u x).det
theorem immersionGramianDet_def {p d : ℕ} (u : Euc p → Euc d) :
    immersionGramianDet u = fun x ↦ Real.sqrt (immersionGramMatrix u x).det := by rfl
@[simp, grind =] theorem immersionGramianDet_apply {p d : ℕ} (u : Euc p → Euc d) (x : Euc p) :
    immersionGramianDet u x = Real.sqrt (immersionGramMatrix u x).det := by rfl
/-- Whenever $du_x$ is injective, `immersionGramMatrix u x` is symmetric positive definite. -/
theorem posDef_immersionGramMatrix {p d : ℕ} {u : Euc p → Euc d} {x : Euc p}
    (hinj : Function.Injective (fderiv ℝ u x)) : (immersionGramMatrix u x).PosDef := by
  have hgram : immersionGramMatrix u x =
      Matrix.gram ℝ (fun i : Fin p ↦ fderiv ℝ u x (eSingle i 1)) := by
    ext i j; rw [immersionGramMatrix_apply, Matrix.gram_apply]
  have hb := (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.linearIndependent
  rw [show ⇑(EuclideanSpace.basisFun (Fin p) ℝ).toBasis = fun i : Fin p ↦ eSingle i (1 : ℝ) from
    funext fun i ↦ by rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]] at hb
  exact hgram ▸ Matrix.posDef_gram_of_linearIndependent
    (hb.map' (fderiv ℝ u x).toLinearMap (LinearMap.ker_eq_bot.mpr hinj))
/-- Whenever $du_x$ is injective, the Gramian determinant $\mathbf{g}(u)(x)$ is positive. -/
theorem immersionGramianDet_pos {p d : ℕ} {u : Euc p → Euc d} {x : Euc p}
    (hinj : Function.Injective (fderiv ℝ u x)) : 0 < immersionGramianDet u x := by
  rw [immersionGramianDet_apply]; exact Real.sqrt_pos.mpr (posDef_immersionGramMatrix hinj).det_pos
end MeanCurvatureFlow

/-! ### Intended-domain non-vacuity witnesses across main theorems -/
section IntendedDomainNonVacuity

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private noncomputable def unitHopfS1Map : S¹ → Euc 2 :=
  (Function.Periodic.lift
    (f := fun t : ℝ ↦ !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
    fun t ↦ by
      ext i; fin_cases i <;>
        simp [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.sin_add_two_pi])

private lemma unitHopfS1Map_coe (t : ℝ) :
    unitHopfS1Map (t : S¹) = !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] :=
  Function.Periodic.lift_coe _ t

private noncomputable def rotLift (t x : ℝ) : ℝ := x - t / (2 * Real.pi)

private lemma rotLift_qp (t x : ℝ) : rotLift t (x + 1) = rotLift t x + 1 := by
  simp only [rotLift]; ring

private lemma rotLift_contDiff (t : ℝ) : ContDiff ℝ ∞ (rotLift t) :=
  contDiff_id.sub contDiff_const

private noncomputable def rotInvLift (t x : ℝ) : ℝ := x + t / (2 * Real.pi)

private lemma rotInvLift_qp (t x : ℝ) : rotInvLift t (x + 1) = rotInvLift t x + 1 := by
  simp only [rotInvLift]; ring

private lemma rotInvLift_contDiff (t : ℝ) : ContDiff ℝ ∞ (rotInvLift t) :=
  contDiff_id.add contDiff_const

private noncomputable def rotCircleDiffeo (t : ℝ) : S¹ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹ :=
  quasiPeriodicCircleDiffeomorph (rotLift t) (rotInvLift t) (rotLift_qp t) (rotInvLift_qp t)
    (rotLift_contDiff t) (rotInvLift_contDiff t)
    (fun x ↦ by simp [rotLift, rotInvLift]) (fun x ↦ by simp [rotLift, rotInvLift])

private lemma rotCircleDiffeo_coe (t r : ℝ) : rotCircleDiffeo t (r : S¹) = (rotLift t r : S¹) := by
  dsimp only [rotCircleDiffeo]
  rw [quasiPeriodicCircleDiffeomorph_apply, quasiPeriodicCircleMap_coe]

private lemma unitHopfS1Map_contMDiff : ContMDiff 𝓘(ℝ) (𝐈 2) ∞ unitHopfS1Map := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  have hcomp : unitHopfS1Map ∘ ((↑) : ℝ → S¹) =
      fun t : ℝ ↦ Real.cos (2 * Real.pi * t) • eSingle 0 1 +
        Real.sin (2 * Real.pi * t) • eSingle 1 1 := by
    ext t i; fin_cases i <;> simp [unitHopfS1Map_coe]
  rw [hcomp]
  exact contMDiff_iff_contDiff.mpr
    (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const))

private lemma unitHopfS1Map_mvfderiv_one (x : S¹) :
    mvfderiv 𝓘(ℝ) unitHopfS1Map x ((tangentSpaceCastModel 𝓘(ℝ) x).symm 1) =
      (2 * Real.pi) • hopfNormalForm 1 (unitHopfS1Map x) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 : mvfderiv 𝓘(ℝ) unitHopfS1Map (t : S¹) ((tangentSpaceCastModel 𝓘(ℝ) (t : S¹)).symm 1) =
      circleDeriv unitHopfS1Map (t : S¹) := by
    rw [circleDeriv_apply]; rfl
  rw [h1, circleDeriv_coe]
  have hlin := ((hasDerivAt_id t).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
  have h0 : HasDerivAt (fun s ↦ Real.cos (2 * Real.pi * s))
      (-2 * Real.pi * Real.sin (2 * Real.pi * t)) t :=
    ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t :=
    ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin).congr_deriv (by ring)
  have hd : HasDerivAt (unitHopfS1Map ∘ ((↑) : ℝ → S¹))
      !₂[-2 * Real.pi * Real.sin (2 * Real.pi * t),
         2 * Real.pi * Real.cos (2 * Real.pi * t)] t := by
    have hsum := (h0.smul_const (eSingle (0 : Fin 2) (1 : ℝ))).add
      (h2.smul_const (eSingle (1 : Fin 2) (1 : ℝ)))
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · ext i; fin_cases i <;> simp [unitHopfS1Map_coe]
    · ext i; fin_cases i <;> simp
  rw [hd.deriv]; ext i; fin_cases i <;>
    simp [hopfNormalForm_apply_zero, hopfNormalForm_apply_one, unitHopfS1Map_coe,
      Real.cos_sq_add_sin_sq]

private lemma sphere_coe_laplaceBeltrami_eq (p : Metric.sphere (0 : Euc 2) 1) (i : Fin 2) :
    laplaceBeltrami (𝓡 1) (fun q : Metric.sphere (0 : Euc 2) 1 ↦ (q : Euc 2) i) p =
      -(p : Euc 2) i := by
  let L : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hfd : fderiv ℝ (L : Euc 2 → ℝ) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  have hΔ : Laplacian.laplacian (L : Euc 2 → ℝ) (p : Euc 2) = 0 := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (stdOrthonormalBasis ℝ (Euc 2))
      (by rw [hfd]
          exact differentiableAt_const (𝕜 := ℝ) (E := Euc 2) (x := (p : Euc 2)) L), hfd]
    simp
  simpa [L, Function.comp_def] using
    TauCeti.laplaceBeltrami_comp_coe_sphere_of_homogeneous_of_laplacian_eq_zero (n := 1) (ℓ := 1)
      L.contDiff.contDiffAt (fun t _ ↦ by rw [pow_one, ← smul_eq_mul, ← L.map_smul]) hΔ

/-- Joint intended-domain non-vacuity check: on $S^1 = \mathbb{R}/\mathbb{Z}$, the rotating
unit circle $u(t) = \mathrm{diffeoAction}(\mathrm{rotCircleDiffeo}\,t, u_0)$ of
`hopfNormalForm 1` together with $v(t) \equiv u_0$ and constant $\mu \equiv -(2\pi)^{-1}$
simultaneously satisfies `IsEvolutionSolution`, `IsFreezingSolution`, `IsReducedFreezingSolution`,
`orthoPhaseFunc = 0`, `fixedPhaseConstraint = 0`, `fixedPhaseHiddenFunc = 0`,
`regularCurvesCircle 2`, `smoothImmersions`, and `vortexFilamentCircle` equivariance via
`IsOrientationPreservingCircleDiffeo` (plus the sphere $S^1 \subset \mathbb{R}^2$
`energyPhaseConstraint = 0` check for the canonical inclusion). -/
theorem intendedDomain_joint_nonvacuity :
    ∃ (u₀ : S¹ → Euc 2) (g : ℝ → S¹ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ S¹)
      (μ₀ : (x : S¹) → TangentSpace 𝓘(ℝ) x),
    let F := nemytskiiOperator (M := S¹) (hopfNormalForm 1)
    let u : ℝ → S¹ → Euc 2 := fun t ↦ diffeoAction (g t) u₀
    IsDiffeoEquivariant 𝓘(ℝ) S¹ ∞ (Euc 2) F ∧
      IsFreezingSolution 𝓘(ℝ) F (fun _ ↦ u₀) g (fun _ ↦ μ₀) u₀ Set.univ ∧
      IsReducedFreezingSolution 𝓘(ℝ) F (fun _ ↦ u₀) (fun _ ↦ μ₀) u₀ Set.univ ∧
      IsEvolutionSolution F u u₀ Set.univ ∧
      (∀ z : TangentBundle 𝓘(ℝ) S¹, orthoPhaseFunc 𝓘(ℝ) F u₀ μ₀ z = 0) ∧
      (∀ z : TangentBundle 𝓘(ℝ) S¹, fixedPhaseConstraint 𝓘(ℝ) u₀ u₀ z = 0) ∧
      (∀ z : TangentBundle 𝓘(ℝ) S¹, fixedPhaseHiddenFunc 𝓘(ℝ) F u₀ u₀ μ₀ z = 0) ∧
      (∀ t, IsOrientationPreservingCircleDiffeo (g t)) ∧
      u₀ ∈ regularCurvesCircle 2 ∧
      u₀ ∈ smoothImmersions 𝓘(ℝ) S¹ 2 ∧
      (∀ z : TangentBundle (𝓡 1) (Metric.sphere (0 : Euc 2) 1),
        energyPhaseConstraint (𝓡 1) (Subtype.val : Metric.sphere (0 : Euc 2) 1 → Euc 2) z = 0) := by
  let F := nemytskiiOperator (M := S¹) (hopfNormalForm 1)
  let μ₀ : (x : S¹) → TangentSpace 𝓘(ℝ) x :=
    fun x ↦ (tangentSpaceCastModel 𝓘(ℝ) x).symm (-(2 * Real.pi)⁻¹)
  refine ⟨unitHopfS1Map, rotCircleDiffeo, μ₀, ?_⟩
  dsimp only
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcol : ∀ x : S¹, hopfNormalForm 1 (unitHopfS1Map x) =
      -((-(2 * Real.pi)⁻¹) : ℝ) •
        mvfderiv 𝓘(ℝ) unitHopfS1Map x ((tangentSpaceCastModel 𝓘(ℝ) x).symm 1) := fun x ↦ by
    rw [unitHopfS1Map_mvfderiv_one x, neg_neg, smul_smul, inv_mul_cancel₀ hpi, one_smul]
  have hreg : ∀ x : S¹,
      mvfderiv 𝓘(ℝ) unitHopfS1Map x ((tangentSpaceCastModel 𝓘(ℝ) x).symm 1) ≠ 0 := fun x h0 ↦ by
    have hhopf : hopfNormalForm 1 (unitHopfS1Map x) = 0 := by
      have hs := congrArg ((2 * Real.pi)⁻¹ • ·) (unitHopfS1Map_mvfderiv_one x)
      rw [h0, smul_zero, smul_smul, inv_mul_cancel₀ hpi, one_smul] at hs; exact hs.symm
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h0' := congrArg (fun w : Euc 2 ↦ w 0) hhopf
    have h1' := congrArg (fun w : Euc 2 ↦ w 1) hhopf
    simp only [hopfNormalForm_apply_zero, hopfNormalForm_apply_one, unitHopfS1Map_coe,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cos_sq_add_sin_sq, sub_self, mul_zero, add_zero] at h0' h1'
    change -Real.sin (2 * Real.pi * t) = 0 at h0'
    change Real.cos (2 * Real.pi * t) = 0 at h1'
    have hsq := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    rw [neg_eq_zero.mp h0', h1'] at hsq; norm_num at hsq
  have hchar := orthoPhase_unique_and_stationary_freezing_of_collinear hcol hreg
  have hg0 : rotCircleDiffeo 0 = 1 := Diffeomorph.ext fun x ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [rotCircleDiffeo_coe, rotLift, zero_div, sub_zero, Diffeomorph.one_apply]
  have hg_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1
      (fun p : ℝ × S¹ ↦ rotCircleDiffeo p.1 p.2) := by
    have hcd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun p : ℝ × S¹ ↦ p.2 - ((p.1 / (2 * Real.pi) : ℝ) : S¹)) := by
      have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : ℝ × S¹ ↦ p.2) := contMDiff_snd
      have hdiv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun p : ℝ × S¹ ↦ (p.1 / (2 * Real.pi) : ℝ)) :=
        contMDiff_fst.div_const (2 * Real.pi)
      have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun p : ℝ × S¹ ↦ ((p.1 / (2 * Real.pi) : ℝ) : S¹)) :=
        (AddCircle.contMDiff_coe (1 : ℝ) ∞).comp hdiv
      exact h1.sub h2
    refine (hcd.of_le (by simp)).congr fun p ↦ ?_
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective p.2
    rw [← hr, rotCircleDiffeo_coe, rotLift, AddCircle.coe_sub]
  have hg_ode : ∀ t : ℝ, ∀ x : S¹, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun s ↦ rotCircleDiffeo s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ) 𝓘(ℝ) (rotCircleDiffeo t) x (μ₀ x))) := fun t x ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hGt : HasDerivAt (fun s ↦ rotLift s r)
        (deriv (rotLift t) r * tangentSpaceCastModel 𝓘(ℝ) (r : S¹) (μ₀ (r : S¹))) t := by
      have hdrv : deriv (rotLift t) r = 1 :=
        ((hasDerivAt_id r).sub_const (t / (2 * Real.pi))).deriv
      rw [hdrv, one_mul, ContinuousLinearEquiv.apply_symm_apply]
      have hd := ((hasDerivAt_id t).div_const (2 * Real.pi)).const_sub r
      exact hd.congr_deriv (by simp)
    have hmap := hasMFDerivAt_quasiPeriodicCircleMap_time rotLift_qp hGt
      ((hasDerivAt_id r).sub_const (t / (2 * Real.pi))).differentiableAt
    have hfun : (fun s ↦ (rotCircleDiffeo s) (r : S¹)) =
        fun s ↦ quasiPeriodicCircleMap (rotLift s) (rotLift_qp s) (r : S¹) :=
      funext fun s ↦ quasiPeriodicCircleDiffeomorph_apply _ _ _ _ _ _ _ _ (r : S¹)
    have hcoe : (⇑(rotCircleDiffeo t)) = quasiPeriodicCircleMap (rotLift t) (rotLift_qp t) :=
      funext fun y ↦ quasiPeriodicCircleDiffeomorph_apply _ _ _ _ _ _ _ _ y
    rwa [hfun, hcoe]
  have hF_eqv : IsDiffeoEquivariant 𝓘(ℝ) S¹ ∞ (Euc 2) F :=
    isDiffeoEquivariant_nemytskiiOperator ∞ (Euc 2) (hopfNormalForm 1)
  have hFreezing : IsFreezingSolution 𝓘(ℝ) F (fun _ ↦ unitHopfS1Map) rotCircleDiffeo (fun _ ↦ μ₀)
      unitHopfS1Map Set.univ := by
    rw [isFreezingSolution_iff]
    exact ⟨rfl, hg0, fun t _ x ↦
      ⟨((isReducedFreezingSolution_iff 𝓘(ℝ)).mp hchar.2).2 t trivial x |>.1,
       hg_ode t x,
       (unitHopfS1Map_contMDiff.mdifferentiable (by simp) x),
       ((rotCircleDiffeo t).mdifferentiable (by simp) x)⟩⟩
  have hEvol : IsEvolutionSolution F (fun t ↦ diffeoAction (rotCircleDiffeo t) unitHopfS1Map)
      unitHopfS1Map Set.univ :=
    isEvolutionSolution_of_isFreezingSolution (by simp : (∞ : ℕ∞ω) ≠ 0) hF_eqv isOpen_univ
      hFreezing ((unitHopfS1Map_contMDiff.comp contMDiff_snd).of_le (by simp)).contMDiffOn
      hg_sm.contMDiffOn
  have hOr : ∀ t, IsOrientationPreservingCircleDiffeo (rotCircleDiffeo t) := fun t x ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) (rotCircleDiffeo t) (r : S¹) =
        ContinuousLinearMap.id ℝ ℝ := by
      have hcomp : (⇑(rotCircleDiffeo t)) ∘ ((↑) : ℝ → S¹) = ((↑) : ℝ → S¹) ∘ rotLift t :=
        funext fun s ↦ rotCircleDiffeo_coe t s
      have hhas := AddCircle.hasMFDerivAt_of_comp_coe_eq (p := (1 : ℝ)) (q := (1 : ℝ))
        hcomp ((hasDerivAt_id r).sub_const (t / (2 * Real.pi))).hasFDerivAt
      rw [hhas.mfderiv]; ext1; simp
    rw [hmf]; exact zero_lt_one
  have hReg : unitHopfS1Map ∈ regularCurvesCircle 2 := by
    rw [mem_regularCurvesCircle_iff]
    exact ⟨unitHopfS1Map_contMDiff.of_le (by simp), fun x ↦ by
      rw [circleDeriv_apply]; exact hreg x⟩
  have hImm : unitHopfS1Map ∈ smoothImmersions 𝓘(ℝ) S¹ 2 := by
    rw [mem_smoothImmersions_iff]
    refine ⟨unitHopfS1Map_contMDiff, fun x v w hvw ↦ ?_⟩
    have hv1 : v = (tangentSpaceCastModel 𝓘(ℝ) x v) •
        (tangentSpaceCastModel 𝓘(ℝ) x).symm 1 := by simp [← map_smul, smul_eq_mul]
    have hw1 : w = (tangentSpaceCastModel 𝓘(ℝ) x w) •
        (tangentSpaceCastModel 𝓘(ℝ) x).symm 1 := by simp [← map_smul, smul_eq_mul]
    rw [hv1, hw1, map_smul, map_smul] at hvw
    have h0 := sub_eq_zero.mpr hvw
    rw [← sub_smul] at h0
    rcases smul_eq_zero.mp h0 with hs | he
    · exact (tangentSpaceCastModel 𝓘(ℝ) x).injective (sub_eq_zero.mp hs)
    · have he' : mvfderiv 𝓘(ℝ) unitHopfS1Map x ((tangentSpaceCastModel 𝓘(ℝ) x).symm 1) = 0 :=
        he
      exact False.elim (hreg x he')
  refine ⟨hF_eqv, hFreezing, hchar.2, hEvol, fun z ↦ (hchar.1 μ₀).mpr (fun _ ↦ rfl) z.1 z.2,
    fun z ↦ fixedPhaseConstraint_self_eq_zero 𝓘(ℝ) unitHopfS1Map z, fun z ↦ ?_,
    hOr, hReg, hImm, fun z ↦ ?_⟩
  · exact fixedPhaseHiddenFunc_eq_zero_of_isFreezingSolution (I := 𝓘(ℝ)) hFreezing
      (mem_univ (0 : ℝ)) (isOpen_univ.uniqueDiffWithinAt (mem_univ 0)) fun _ _ ↦
        fixedPhaseConstraint_self_eq_zero 𝓘(ℝ) unitHopfS1Map z
  · rcases z with ⟨p, v⟩
    rw [energyPhaseConstraint_apply]
    simp_rw [sphere_coe_laplaceBeltrami_eq p, mul_neg, Finset.sum_neg_distrib]
    have hmd := (contMDiff_coe_sphere (n := 1) (m := 1) p).mdifferentiableAt one_ne_zero
    have hinner := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (n := 1) p v
    rw [PiLp.inner_apply] at hinner
    have hsum0 : ∑ i : Fin 2, mvfderiv (𝓡 1) (fun q : Metric.sphere (0 : Euc 2) 1 ↦ (q : Euc 2) i)
        p v * (p : Euc 2) i = 0 := by
      refine (Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hinner)
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).mvfderiv_comp_apply hmd v
      simp only [Function.comp_def, EuclideanSpace.coe_proj] at hp
      rw [hp]; exact (RCLike.inner_apply _ _).symm
    rw [hsum0, neg_zero]

end IntendedDomainNonVacuity
end Papers.arxiv_2607_06536
