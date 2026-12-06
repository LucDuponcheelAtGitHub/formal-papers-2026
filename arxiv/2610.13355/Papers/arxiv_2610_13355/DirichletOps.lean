module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.ContinuousModel
public import Papers.arxiv_2610_13355.DiscreteGrid
public import Papers.arxiv_2610_13355.KernelBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Homogeneous Dirichlet Boundary Extension Operators and Forces

This module formalizes the homogeneous Dirichlet zero-extension operators on $L^\infty(\Omega)^d$
and $C^0([-T, 0], L^\infty(\Omega)^d)$, the continuous Dirichlet boundary force $\mathbf{b}^D$,
the disjoint discrete index union $I^\kappa \dot\cup \hat{I}^\kappa$, the discrete Dirichlet
extension $\vec{\hat{\mathbf{u}}}$, the discrete Dirichlet force $\vec{\mathbf{b}}^D_\kappa$, and
the cell-volume additivity identity from Lukas Pflug, Michael Stingl, and Max Zetzmann, *On the
Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic Model with a
Bond-Breakage Criterion* (`arXiv:2610.13355`), verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.13355».dirichletExtCLM`, `Papers.«arxiv-2610.13355».dirichletExtC0`:
  continuous linear isometric zero extensions from $\Omega$ to $\Omega \cup \Omega_I$.
- `Papers.«arxiv-2610.13355».dirichletContForceRaw`,
  `Papers.«arxiv-2610.13355».dirichletContForce`: continuous Dirichlet boundary force
  $\mathbf{b}^D : C^0([-T, 0], L^\infty(\Omega)^d) \to L^\infty(\Omega)^d$, $L^\infty$ norm
  bounds, and horizon support vanishing.
- `Papers.«arxiv-2610.13355».DirichletDiscrIndex`,
  `Papers.«arxiv-2610.13355».dirichletDiscrExt`,
  `Papers.«arxiv-2610.13355».discrDirichletStretch`,
  `Papers.«arxiv-2610.13355».discrDirichletDir`,
  `Papers.«arxiv-2610.13355».discrDirichletSupStretch`,
  `Papers.«arxiv-2610.13355».dirichletDiscrBondForce`,
  `Papers.«arxiv-2610.13355».dirichletDiscrForce`,
  `Papers.«arxiv-2610.13355».dirichletDiscrForceC0`,
  `Papers.«arxiv-2610.13355».elemVol_add_dirichlet_eq`: disjoint index union, discrete
  zero-extension, discrete Dirichlet boundary force $\vec{\mathbf{b}}^D_\kappa$, and disjoint
  cell-volume additivity.

## Source correspondence

- Continuous zero extension $\hat{u}$, continuous Dirichlet force $\mathbf{b}^D$, and horizon
  vanishing beyond distance $\delta$: Section 7 (`cnt/Dirichlet.tex`, lines 4–16).
- Disjoint index union $I^\kappa \dot\cup \hat{I}^\kappa$, discrete zero extension
  $\vec{\hat{\mathbf{u}}}$, discrete Dirichlet force $\vec{\mathbf{b}}^D_\kappa$, and volume
  additivity $\hat{V}_i + V_i = \mathrm{vol}(B_i \cap (\Omega_I \dot\cup \Omega))$: Section 7
  (`cnt/Dirichlet.tex`, lines 18–28).

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### 1. Continuous zero extension operators -/

private theorem stronglyMeasurable_coe_lp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {m : Measure α} (w : MeasureTheory.Lp E p m) : StronglyMeasurable (w : α → E) :=
  AEEqFun.stronglyMeasurable (w : α →ₘ[m] E)

private theorem ae_restrict_union_left {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) {p : EuclideanSpace ℝ (Fin d) → Prop}
    (hp : ∀ᵐ x ∂volume.restrict (Ω ∪ Ω_I), p x) : ∀ᵐ x ∂volume.restrict Ω, p x := by
  have hr : (volume.restrict (Ω ∪ Ω_I)).restrict Ω = volume.restrict Ω := by
    rw [Measure.restrict_restrict hΩ_meas, Set.inter_eq_left.mpr Set.subset_union_left]
  rw [← hr]
  exact ae_restrict_of_ae hp

private theorem ae_restrict_union_right {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩI_meas : MeasurableSet Ω_I) {p : EuclideanSpace ℝ (Fin d) → Prop}
    (hp : ∀ᵐ x ∂volume.restrict (Ω ∪ Ω_I), p x) : ∀ᵐ x ∂volume.restrict Ω_I, p x := by
  have hr : (volume.restrict (Ω ∪ Ω_I)).restrict Ω_I = volume.restrict Ω_I := by
    rw [Measure.restrict_restrict hΩI_meas, Set.inter_eq_left.mpr Set.subset_union_right]
  rw [← hr]
  exact ae_restrict_of_ae hp

private theorem memLp_dirichletExt {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) (u : SpatialLp d Ω) :
    MemLp (Ω.indicator (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)) ⊤
      (volume.restrict (Ω ∪ Ω_I)) := by
  refine memLp_top_of_bound
    ((stronglyMeasurable_coe_lp u).indicator hΩ_meas).aestronglyMeasurable ‖u‖ ?_
  rw [ae_restrict_iff' (hΩ_meas.union hΩI_meas)]
  filter_upwards [(ae_restrict_iff' hΩ_meas).mp (Lp.ae_norm_le_norm_top u)] with x hx _
  by_cases hxΩ : x ∈ Ω
  · simp [Set.indicator_of_mem hxΩ, hx hxΩ]
  · simp [Set.indicator_of_notMem hxΩ, norm_nonneg u]

private theorem norm_toLp_dirichletExt_le {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) (u : SpatialLp d Ω) :
    ‖(memLp_dirichletExt hΩ_meas hΩI_meas u).toLp
      (Ω.indicator (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ))‖ ≤ ‖u‖ := by
  refine Lp.norm_top_le_of_ae_bound (norm_nonneg u) ?_
  filter_upwards [(memLp_dirichletExt hΩ_meas hΩI_meas u).coeFn_toLp,
    ae_restrict_of_ae ((ae_restrict_iff' hΩ_meas).mp (Lp.ae_norm_le_norm_top u))] with x hcoe hle
  rw [hcoe]
  by_cases hxΩ : x ∈ Ω
  · simp [Set.indicator_of_mem hxΩ, hle hxΩ]
  · simp [Set.indicator_of_notMem hxΩ, norm_nonneg u]

/-- Continuous linear isometric zero extension
$L^\infty(\Omega)^d \to L^\infty(\Omega \cup \Omega_I)^d$ extending $u$ by $0$ outside
$\Omega$. -/
noncomputable def dirichletExtCLM {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) :
    SpatialLp d Ω →L[ℝ] SpatialLp d (Ω ∪ Ω_I) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_dirichletExt hΩ_meas hΩI_meas u).toLp _
      map_add' := fun u v ↦ Lp.ext <| by
        refine (memLp_dirichletExt hΩ_meas hΩI_meas (u + v)).coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
        refine EventuallyEq.trans ?_
          ((memLp_dirichletExt hΩ_meas hΩI_meas u).coeFn_toLp.add
            (memLp_dirichletExt hΩ_meas hΩI_meas v).coeFn_toLp).symm
        filter_upwards [ae_restrict_of_ae
          ((ae_restrict_iff' hΩ_meas).mp (Lp.coeFn_add u v))] with x hx
        by_cases hxΩ : x ∈ Ω
        · rw [Pi.add_apply, Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ,
            Set.indicator_of_mem hxΩ, hx hxΩ, Pi.add_apply]
        · rw [Pi.add_apply, Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem hxΩ,
            Set.indicator_of_notMem hxΩ, add_zero]
      map_smul' := fun c u ↦ Lp.ext <| by
        simp only [RingHom.id_apply]
        refine (memLp_dirichletExt hΩ_meas hΩI_meas (c • u)).coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
        refine EventuallyEq.trans ?_
          ((memLp_dirichletExt hΩ_meas hΩI_meas u).coeFn_toLp.const_smul c).symm
        filter_upwards [ae_restrict_of_ae
          ((ae_restrict_iff' hΩ_meas).mp (Lp.coeFn_smul c u))] with x hx
        by_cases hxΩ : x ∈ Ω
        · rw [Pi.smul_apply, Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ, hx hxΩ,
            Pi.smul_apply]
        · rw [Pi.smul_apply, Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem hxΩ,
            smul_zero] }
    1 (fun u ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      norm_toLp_dirichletExt_le hΩ_meas hΩI_meas u)

/-- Almost-everywhere representation of `dirichletExtCLM` on $\Omega \cup \Omega_I$ as the zero
extension $\chi_\Omega u$. -/
theorem dirichletExtCLM_ae_eq_union {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) (u : SpatialLp d Ω) :
    (dirichletExtCLM hΩ_meas hΩI_meas u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[
      volume.restrict (Ω ∪ Ω_I)]
      Ω.indicator (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
  (memLp_dirichletExt hΩ_meas hΩI_meas u).coeFn_toLp

/-- On $\Omega$, `dirichletExtCLM` agrees almost everywhere with $u$. -/
theorem dirichletExtCLM_ae_eq_left {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) (u : SpatialLp d Ω) :
    (dirichletExtCLM hΩ_meas hΩI_meas u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[
      volume.restrict Ω] u := by
  have h1 : (dirichletExtCLM hΩ_meas hΩI_meas u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[
      volume.restrict Ω] Ω.indicator (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    ae_restrict_union_left hΩ_meas (dirichletExtCLM_ae_eq_union hΩ_meas hΩI_meas u)
  refine h1.trans ?_
  filter_upwards [ae_restrict_mem hΩ_meas] with x hx
  exact Set.indicator_of_mem hx _

/-- When $\Omega$ and $\Omega_I$ are disjoint, `dirichletExtCLM` vanishes almost everywhere on
$\Omega_I$. -/
theorem dirichletExtCLM_ae_zero_right {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) (hdisj : Disjoint Ω Ω_I)
    (u : SpatialLp d Ω) :
    (dirichletExtCLM hΩ_meas hΩI_meas u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[
      volume.restrict Ω_I] 0 := by
  have h1 : (dirichletExtCLM hΩ_meas hΩI_meas u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[
      volume.restrict Ω_I] Ω.indicator (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    ae_restrict_union_right hΩI_meas (dirichletExtCLM_ae_eq_union hΩ_meas hΩI_meas u)
  refine h1.trans ?_
  filter_upwards [ae_restrict_mem hΩI_meas] with x hx
  exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hx) _

/-- Norm bound $\|\hat{u}\|_{L^\infty(\Omega \cup \Omega_I)^d} \le \|u\|_{L^\infty(\Omega)^d}$. -/
theorem norm_dirichletExtCLM_le {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) (u : SpatialLp d Ω) :
    ‖dirichletExtCLM hΩ_meas hΩI_meas u‖ ≤ ‖u‖ :=
  norm_toLp_dirichletExt_le hΩ_meas hΩI_meas u

/-- Isometry identity
$\|\hat{u}\|_{L^\infty(\Omega \cup \Omega_I)^d} = \|u\|_{L^\infty(\Omega)^d}$. -/
@[simp]
theorem norm_dirichletExtCLM {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) (u : SpatialLp d Ω) :
    ‖dirichletExtCLM hΩ_meas hΩI_meas u‖ = ‖u‖ := by
  refine le_antisymm (norm_dirichletExtCLM_le hΩ_meas hΩI_meas u) ?_
  refine Lp.norm_top_le_of_ae_bound (norm_nonneg _) ?_
  have hae := ae_restrict_union_left hΩ_meas
    (Lp.ae_norm_le_norm_top (dirichletExtCLM hΩ_meas hΩI_meas u))
  filter_upwards [hae, dirichletExtCLM_ae_eq_left hΩ_meas hΩI_meas u] with x hx heq
  rwa [← heq]

/-- Time-continuous lift of the zero extension `dirichletExtCLM` to
$C^0([-T, 0], L^\infty(\Omega)^d) \to C^0([-T, 0], L^\infty(\Omega \cup \Omega_I)^d)$. -/
noncomputable def dirichletExtC0 {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) (T : ℝ) :
    C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω) →L[ℝ]
      C(Set.Icc (-T) (0 : ℝ), SpatialLp d (Ω ∪ Ω_I)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (⟨dirichletExtCLM hΩ_meas hΩI_meas, (dirichletExtCLM hΩ_meas hΩI_meas).continuous⟩ :
          C(SpatialLp d Ω, SpatialLp d (Ω ∪ Ω_I))).comp u
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1 (fun u ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
      exact fun t ↦ by simpa using ContinuousMap.norm_coe_le_norm u t)

/-- Pointwise time evaluation of `dirichletExtC0`. -/
@[simp]
theorem dirichletExtC0_apply {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) (T : ℝ)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) (t : Set.Icc (-T) (0 : ℝ)) :
    dirichletExtC0 hΩ_meas hΩI_meas T u t = dirichletExtCLM hΩ_meas hΩI_meas (u t) := by rfl

/-- The time-continuous zero extension `dirichletExtC0` preserves the $C^0$ norm identically. -/
@[simp]
theorem norm_dirichletExtC0 {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) (T : ℝ)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖dirichletExtC0 hΩ_meas hΩI_meas T u‖ = ‖u‖ :=
  le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun t ↦ by
      simpa using ContinuousMap.norm_coe_le_norm u t)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ by
      simpa using ContinuousMap.norm_coe_le_norm (dirichletExtC0 hΩ_meas hΩI_meas T u) t)

/-- Time-zero evaluation commutes with `dirichletExtC0`. -/
theorem contEvalZero_dirichletExtC0 {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) {T : ℝ}
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    contEvalZero (dirichletExtC0 hΩ_meas hΩI_meas T u) =
      dirichletExtCLM hΩ_meas hΩI_meas (contEvalZero u) := by
  rw [contEvalZero_def, contEvalZero_def]
  split_ifs <;> simp

/-! ### 2. Continuous Dirichlet boundary force $\mathbf{b}^D$ -/

private theorem measurePreserving_sub_right_eucl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x) volume volume := by
  simpa only [sub_eq_add_neg] using MeasureTheory.measurePreserving_add_right volume (-x)

private theorem integrable_kernel_sub_right {d : ℕ} {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Integrable (fun x' : EuclideanSpace ℝ (Fin d) ↦ ω ‖x' - x‖) :=
  (measurePreserving_sub_right_eucl x).integrable_comp_of_integrable
    (integrable_admissibleKernel hω)

private theorem integral_kernel_sub_right {d : ℕ} (ω : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ x' : EuclideanSpace ℝ (Fin d), ω ‖x' - x‖) = ∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖ :=
  (measurePreserving_sub_right_eucl x).integral_comp
    (Homeomorph.subRight x).measurableEmbedding (fun ζ ↦ ω ‖ζ‖)

/-- Raw spatial profile
$x \mapsto \int_{\Omega_I} \mathbf{f}(x', x, \hat{\mathbf{u}})\,\mathrm{d}x'$ of the continuous
Dirichlet boundary force prior to $L^\infty(\Omega)^d$ projection. -/
noncomputable def dirichletContForceRaw {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) (ω : ℝ → ℝ) (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) {T : ℝ} (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  ∫ x' in Ω_I, contForceDensity th ω (dirichletExtC0 hΩ_meas hΩI_meas T u) x' x

/-- Explicit integral formula for `dirichletContForceRaw`. -/
theorem dirichletContForceRaw_def {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) (ω : ℝ → ℝ) (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) {T : ℝ} (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))
    (x : EuclideanSpace ℝ (Fin d)) :
    dirichletContForceRaw th ω hΩ_meas hΩI_meas u x =
      ∫ x' in Ω_I, contForceDensity th ω (dirichletExtC0 hΩ_meas hΩI_meas T u) x' x := by rfl

/-- Almost everywhere in $x \in \Omega$, the interaction-point map
$x' \mapsto \mathbf{f}(x', x, \hat{\mathbf{u}})$ is Bochner integrable over $\Omega_I$. -/
theorem integrableOn_dirichletContForceDensity {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ∀ᵐ x ∂volume.restrict Ω,
      IntegrableOn (fun x' ↦ contForceDensity th ω (dirichletExtC0 hΩ_meas hΩI_meas T u) x' x)
        Ω_I := by
  let v := dirichletExtC0 hΩ_meas hΩI_meas T u
  have hu0 := stronglyMeasurable_coe_lp (contEvalZero v)
  have hae_x : ∀ᵐ x ∂volume.restrict Ω,
      AEMeasurable (fun x' : EuclideanSpace ℝ (Fin d) ↦ jointHistStretch v x' x)
        (volume.restrict (Ω ∪ Ω_I)) := by
    have hr : (volume.restrict (Ω ∪ Ω_I)).restrict Ω = volume.restrict Ω := by
      rw [Measure.restrict_restrict hΩ_meas, Set.inter_eq_left.mpr Set.subset_union_left]
    rw [← hr]
    exact ae_restrict_of_ae (aemeasurable_jointHistStretch_left v)
  filter_upwards [hae_x] with x hx_union
  have hx : AEMeasurable (fun x' : EuclideanSpace ℝ (Fin d) ↦ jointHistStretch v x' x)
      (volume.restrict Ω_I) :=
    hx_union.mono_measure (Measure.restrict_mono Set.subset_union_right le_rfl)
  have hsm_prod : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        bondForceDensity th ω (contEvalZero v) (fun x' _ ↦ hx.mk _ x') p.1 p.2) :=
    stronglyMeasurable_bondForceDensity th hω.measurable hu0
      (hx.measurable_mk.comp measurable_fst)
  have hsm : StronglyMeasurable
      (fun x' ↦ bondForceDensity th ω (contEvalZero v) (fun x' _ ↦ hx.mk _ x') x' x) :=
    hsm_prod.comp_measurable (measurable_id.prodMk measurable_const)
  have haesm : AEStronglyMeasurable (fun x' ↦ contForceDensity th ω v x' x)
      (volume.restrict Ω_I) :=
    hsm.aestronglyMeasurable.congr (hx.ae_eq_mk.mono fun x' hx' ↦ by
      dsimp only at hx' ⊢
      rw [contForceDensity_def, bondForceDensity_def, bondForceDensity_def, ← hx'])
  exact (((integrable_kernel_sub_right hω x).norm).mul_const
    (forceScalarMax th)).integrableOn.mono' haesm
    (Eventually.of_forall fun x' ↦ norm_contForceDensity_le th ω v x' x)

private theorem dirichletContForceRaw_ae_eq_ptw {T : ℝ} (hT : 0 < T) {d : ℕ}
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds) (ω : ℝ → ℝ)
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    dirichletContForceRaw th ω hΩ_meas hΩI_meas u =ᵐ[volume.restrict Ω]
      fun x ↦ ∫ x' in Ω_I, bondForceDensity th ω
        (contEvalZero (dirichletExtC0 hΩ_meas hΩI_meas T u))
        (fun x' x ↦ (eLpNorm (fun s : ℝ ↦
            ENNReal.ofReal (bondStretch (fun y ↦
              jointRepPtw T (dirichletExtC0 hΩ_meas hΩI_meas T u) (s, y)) x' x + 1))
          ⊤ (μTime T)).toReal - 1) x' x := by
  let v := dirichletExtC0 hΩ_meas hΩI_meas T u
  have hrΩ : (volume.restrict (Ω ∪ Ω_I)).restrict Ω = volume.restrict Ω := by
    rw [Measure.restrict_restrict hΩ_meas, Set.inter_eq_left.mpr Set.subset_union_left]
  have hae_x : ∀ᵐ x ∂volume.restrict Ω,
      ∀ᵐ x' ∂volume.restrict (Ω ∪ Ω_I), x' ≠ x →
        jointHistStretch v x' x =
          (eLpNorm (fun s : ℝ ↦
              ENNReal.ofReal (bondStretch (fun y ↦ jointRepPtw T v (s, y)) x' x + 1))
            ⊤ (μTime T)).toReal - 1 ∧
        -1 ≤ jointHistStretch v x' x := by
    rw [← hrΩ]
    exact ae_restrict_of_ae (jointHistStretch_eq_toReal_eLpNorm hT v)
  filter_upwards [hae_x] with x hx
  have hrΩI : (volume.restrict (Ω ∪ Ω_I)).restrict Ω_I = volume.restrict Ω_I := by
    rw [Measure.restrict_restrict hΩI_meas, Set.inter_eq_left.mpr Set.subset_union_right]
  have hx' : ∀ᵐ x' ∂volume.restrict Ω_I, x' ≠ x →
      jointHistStretch v x' x =
        (eLpNorm (fun s : ℝ ↦
            ENNReal.ofReal (bondStretch (fun y ↦ jointRepPtw T v (s, y)) x' x + 1))
          ⊤ (μTime T)).toReal - 1 ∧
      -1 ≤ jointHistStretch v x' x := by
    rw [← hrΩI]
    exact ae_restrict_of_ae hx
  refine integral_congr_ae ?_
  filter_upwards [hx'] with x' hx'_ne
  by_cases hne : x' = x
  · subst hne; simp
  · rw [contForceDensity_def, bondForceDensity_def, bondForceDensity_def, (hx'_ne hne).1]

/-- Almost-everywhere strong measurability of `dirichletContForceRaw` on $\Omega$ for $0 < T$ and
measurable $\omega$. -/
theorem aestronglyMeasurable_dirichletContForceRaw {T : ℝ} (hT : 0 < T) {d : ℕ}
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : Measurable ω) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    AEStronglyMeasurable (dirichletContForceRaw th ω hΩ_meas hΩI_meas u)
      (volume.restrict Ω) := by
  let v := dirichletExtC0 hΩ_meas hΩI_meas T u
  have hsm_prod : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        bondForceDensity th ω (contEvalZero v)
          (fun x' x ↦ (eLpNorm (fun s : ℝ ↦
              ENNReal.ofReal (bondStretch (fun y ↦ jointRepPtw T v (s, y)) x' x + 1))
            ⊤ (μTime T)).toReal - 1) p.2 p.1) :=
    (stronglyMeasurable_bondForceDensity th hω (stronglyMeasurable_coe_lp (contEvalZero v))
      (measurable_essSup_bondStretch_ptw (jointRepPtw T v).stronglyMeasurable)).comp_measurable
      (measurable_snd.prodMk measurable_fst)
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Ω_I)
    hsm_prod).aestronglyMeasurable.congr
    (dirichletContForceRaw_ae_eq_ptw hT th ω hΩ_meas hΩI_meas u).symm

/-- Pointwise bound
$\|`dirichletContForceRaw`(\mathbf{u})(x)\|_\infty \le g^+ \int_{\mathbb{R}^d}
\omega(\|\zeta\|_2)\,\mathrm{d}\zeta$ in positive spatial dimension $d \ge 1$. -/
theorem norm_dirichletContForceRaw_le {T : ℝ} {d : ℕ} [NeZero d]
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖dirichletContForceRaw th ω hΩ_meas hΩI_meas u x‖ ≤
      forceScalarMax th * ∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖ := by
  let v := dirichletExtC0 hΩ_meas hΩI_meas T u
  have hint := integrable_kernel_sub_right hω x
  have hne_ae : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂volume, x' ≠ x := ae_iff.mpr (by simp)
  calc ‖dirichletContForceRaw th ω hΩ_meas hΩI_meas u x‖
      ≤ ∫ x' in Ω_I, ‖contForceDensity th ω v x' x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x' in Ω_I, ω ‖x' - x‖ * forceScalarMax th := by
        by_cases hf : IntegrableOn (fun x' ↦ ‖contForceDensity th ω v x' x‖) Ω_I
        · exact integral_mono_ae hf (hint.mul_const (forceScalarMax th)).integrableOn
            ((ae_restrict_of_ae hne_ae).mono fun x' hne ↦
              norm_contForceDensity_le_of_ne th hω.toIsKernelIntegrable v hne)
        · rw [integral_undef hf]
          exact integral_nonneg_of_ae ((ae_restrict_of_ae hne_ae).mono fun x' hne ↦
            mul_nonneg (hω.nonneg ‖x' - x‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
              (forceScalarMax_pos th).le)
    _ = (∫ x' in Ω_I, ω ‖x' - x‖) * forceScalarMax th := integral_mul_const _ _
    _ ≤ (∫ x' : EuclideanSpace ℝ (Fin d), ω ‖x' - x‖) * forceScalarMax th :=
        mul_le_mul_of_nonneg_right (setIntegral_le_integral hint (hne_ae.mono fun x' hne ↦
          hω.nonneg ‖x' - x‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))) (forceScalarMax_pos th).le
    _ = forceScalarMax th * ∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖ := by
        rw [integral_kernel_sub_right, mul_comm]

/-- Uniform pointwise bound
$\|`dirichletContForceRaw`(\mathbf{u})(x)\|_\infty \le g^+ \delta \mathcal{L}$ valid in every
spatial dimension $d \ge 0$. -/
theorem norm_dirichletContForceRaw_le_mul_kernelConstL {T : ℝ} {d : ℕ}
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖dirichletContForceRaw th ω hΩ_meas hΩI_meas u x‖ ≤
      forceScalarMax th * (δ * kernelConstL d ω) := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [dirichletContForceRaw_def]
    simp only [Subsingleton.elim _ x, contForceDensity_self, integral_zero, norm_zero]
    exact mul_nonneg (forceScalarMax_pos th).le
      (mul_nonneg hω.delta_pos.le (kernelConstL_nonneg hω.toIsKernelIntegrable))
  · have : NeZero d := ⟨hd⟩
    exact (norm_dirichletContForceRaw_le th hω hΩ_meas hΩI_meas u x).trans
      (mul_le_mul_of_nonneg_left (integral_admissibleKernel_le hω) (forceScalarMax_pos th).le)

/-- Membership of `dirichletContForceRaw` in $L^\infty(\Omega)^d$ for $0 < T$ and admissible
kernel $\omega$. -/
theorem memLp_dirichletContForceRaw {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    MemLp (dirichletContForceRaw th ω hΩ_meas hΩI_meas u) ⊤ (volume.restrict Ω) :=
  memLp_top_of_bound
    (aestronglyMeasurable_dirichletContForceRaw hT th hω.measurable hΩ_meas hΩI_meas u)
    (forceScalarMax th * (δ * kernelConstL d ω))
    (Eventually.of_forall
      (norm_dirichletContForceRaw_le_mul_kernelConstL th hω hΩ_meas hΩI_meas u))

/-- Continuous Dirichlet boundary force
$\mathbf{b}^D : C^0([-T, 0], L^\infty(\Omega)^d) \to L^\infty(\Omega)^d$ mapping $\mathbf{u}$ to
the spatial $L^\infty(\Omega)^d$ class of
$x \mapsto \int_{\Omega_I} \mathbf{f}(x', x, \hat{\mathbf{u}})\,\mathrm{d}x'$. -/
noncomputable def dirichletContForce {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) : SpatialLp d Ω :=
  (memLp_dirichletContForceRaw th hω hT hΩ_meas hΩI_meas u).toLp
    (dirichletContForceRaw th ω hΩ_meas hΩI_meas u)

/-- Explicit `MemLp.toLp` representation of `dirichletContForce`. -/
theorem dirichletContForce_def {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    dirichletContForce th hω hT hΩ_meas hΩI_meas u =
      (memLp_dirichletContForceRaw th hω hT hΩ_meas hΩI_meas u).toLp
        (dirichletContForceRaw th ω hΩ_meas hΩI_meas u) := by rfl

/-- Almost-everywhere integral representation of `dirichletContForce` on $\Omega$. -/
theorem dirichletContForce_ae_eq {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    (dirichletContForce th hω hT hΩ_meas hΩI_meas u :
      EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[volume.restrict Ω]
      dirichletContForceRaw th ω hΩ_meas hΩI_meas u :=
  (memLp_dirichletContForceRaw th hω hT hΩ_meas hΩI_meas u).coeFn_toLp

/-- At the zero trajectory, the continuous Dirichlet boundary force vanishes identically. -/
@[simp]
theorem dirichletContForce_zero {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleKernel d δ ω) {T : ℝ}
    (hT : 0 < T) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I) :
    dirichletContForce th hω hT hΩ_meas hΩI_meas 0 = 0 := by
  refine Lp.ext ((dirichletContForce_ae_eq th hω hT hΩ_meas hΩI_meas 0).trans ?_)
  have hz_union : (contEvalZero (dirichletExtC0 hΩ_meas hΩI_meas T
      (0 : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))) :
      EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[volume.restrict (Ω ∪ Ω_I)] 0 := by
    rw [map_zero, contEvalZero_zero]
    exact Lp.coeFn_zero _ _ _
  have hz_left : (contEvalZero (dirichletExtC0 hΩ_meas hΩI_meas T
      (0 : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))) :
      EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[volume.restrict Ω] 0 :=
    ae_restrict_union_left hΩ_meas hz_union
  have hz_right : (contEvalZero (dirichletExtC0 hΩ_meas hΩI_meas T
      (0 : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))) :
      EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[volume.restrict Ω_I] 0 :=
    ae_restrict_union_right hΩI_meas hz_union
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [hz_left] with x hx
  have h0_ae : (fun x' ↦ contForceDensity th ω (dirichletExtC0 hΩ_meas hΩI_meas T
      (0 : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω))) x' x) =ᵐ[volume.restrict Ω_I]
      (0 : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) := by
    filter_upwards [hz_right] with x' hx'
    by_cases hne : x' = x
    · subst hne; simp
    · have hbs : bondStretch (contEvalZero (dirichletExtC0 hΩ_meas hΩI_meas T
          (0 : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)))) x' x = 0 := by
        rw [bondStretch_def, hx', hx, Pi.zero_apply, Pi.zero_apply, sub_zero]
        exact vecStretch_zero_left (sub_ne_zero.mpr hne)
      rw [contForceDensity_def, bondForceDensity_def, hbs, forceScalar_zero, zero_mul, mul_zero,
        zero_smul, Pi.zero_apply]
  rw [dirichletContForceRaw_def, integral_congr_ae h0_ae, Pi.zero_def, integral_zero]

/-- Spatial $L^\infty(\Omega)^d$ bound
$\|\mathbf{b}^D(\mathbf{u})\|_{L^\infty(\Omega)^d} \le g^+ \delta \mathcal{L}$ valid in every
spatial dimension $d \ge 0$. -/
theorem norm_dirichletContForce_le_mul_kernelConstL {d : ℕ}
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ‖dirichletContForce th hω hT hΩ_meas hΩI_meas u‖ ≤
      forceScalarMax th * (δ * kernelConstL d ω) := by
  refine Lp.norm_top_le_of_ae_bound (mul_nonneg (forceScalarMax_pos th).le
    (mul_nonneg hω.delta_pos.le (kernelConstL_nonneg hω.toIsKernelIntegrable))) ?_
  filter_upwards [dirichletContForce_ae_eq th hω hT hΩ_meas hΩI_meas u] with x hx
  exact hx ▸ norm_dirichletContForceRaw_le_mul_kernelConstL th hω hΩ_meas hΩI_meas u x

/-- If every point $x' \in \Omega_I$ has distance strictly greater than $\delta$ from $x$, then
`dirichletContForceRaw` vanishes at $x$. -/
theorem dirichletContForceRaw_eq_zero_of_forall_dist_gt {d : ℕ}
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    {T : ℝ} (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ x' ∈ Ω_I, δ < dist x' x) :
    dirichletContForceRaw th ω hΩ_meas hΩI_meas u x = 0 := by
  rw [dirichletContForceRaw_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x' hx' ↦ ?_
  have hdist : δ < ‖x' - x‖ := by simpa [dist_eq_norm] using hx x' hx'
  rw [contForceDensity_def, bondForceDensity_def, hω.support_le ‖x' - x‖ hdist, zero_mul,
    zero_smul]

/-- On the exterior subset $\{x \in \Omega \mid \forall x' \in \Omega_I,\ \delta <
\mathrm{dist}(x', x)\}$, the continuous Dirichlet force vanishes almost everywhere. -/
theorem dirichletContForce_ae_zero_of_dist_gt {d : ℕ}
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I) (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ∀ᵐ x ∂volume.restrict {x ∈ Ω | ∀ x' ∈ Ω_I, δ < dist x' x},
      (dirichletContForce th hω hT hΩ_meas hΩI_meas u :
        EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x = 0 := by
  let f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ :=
    dirichletContForce th hω hT hΩ_meas hΩI_meas u
  have hf_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | f x = 0} :=
    (stronglyMeasurable_coe_lp (dirichletContForce th hω hT hΩ_meas hΩI_meas u)).measurable
      (measurableSet_singleton 0)
  rw [ae_restrict_iff hf_meas]
  have hae : ∀ᵐ x ∂volume, x ∈ Ω →
      f x = dirichletContForceRaw th ω hΩ_meas hΩI_meas u x :=
    (ae_restrict_iff' hΩ_meas).mp (dirichletContForce_ae_eq th hω hT hΩ_meas hΩI_meas u)
  exact hae.mono fun x hx ⟨hxΩ, hxdist⟩ ↦
    (hx hxΩ).trans
      (dirichletContForceRaw_eq_zero_of_forall_dist_gt th hω hΩ_meas hΩI_meas u hxdist)

/-- `dirichletContForce` vanishes almost everywhere on $\Omega$ at points with
$\mathrm{dist}(x, \Omega_I) > \delta$. -/
theorem dirichletContForce_ae_zero_of_infDist_gt {d : ℕ}
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) {T : ℝ} (hT : 0 < T) (hΩ_meas : MeasurableSet Ω)
    (hΩI_meas : MeasurableSet Ω_I)
    (u : C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω)) :
    ∀ᵐ x ∂volume.restrict Ω, δ < Metric.infDist x Ω_I →
      (dirichletContForce th hω hT hΩ_meas hΩI_meas u :
        EuclideanSpace ℝ (Fin d) → Fin d → ℝ) x = 0 := by
  filter_upwards [dirichletContForce_ae_eq th hω hT hΩ_meas hΩI_meas u] with x hx hinf
  refine hx.trans (dirichletContForceRaw_eq_zero_of_forall_dist_gt th hω hΩ_meas hΩI_meas u ?_)
  intro x' hx'
  have hle : Metric.infDist x Ω_I ≤ dist x' x := by
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem hx'
  exact hinf.trans_le hle

/-! ### 3. Disjoint index union and discrete Dirichlet force $\vec{\mathbf{b}}^D_\kappa$ -/

/-- Disjoint union $I^\kappa \dot\cup \hat{I}^\kappa$ of active interior cells and active
Dirichlet boundary cells. -/
abbrev DirichletDiscrIndex {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I) (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) : Type :=
  ActiveIndex hΩ_bdd hκ o ⊕ ActiveIndex hΩI_bdd hκ o

/-- Discrete zero extension $\vec{\hat{u}} \in (\mathbb{R}^d)^{I^\kappa \dot\cup \hat{I}^\kappa}$
agreeing with $\vec{u}_i$ on `Sum.inl i` and vanishing on `Sum.inr j`. -/
def dirichletDiscrExt {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    {hΩ_bdd : Bornology.IsBounded Ω} {hΩI_bdd : Bornology.IsBounded Ω_I} {hκ : 0 < κ}
    {o : EuclideanSpace ℝ (Fin d)} (u : DiscrSpace hΩ_bdd hκ o) :
    DirichletDiscrIndex hΩ_bdd hΩI_bdd hκ o → (Fin d → ℝ)
  | Sum.inl i => u i
  | Sum.inr _ => 0

/-- Evaluation of `dirichletDiscrExt` on interior indices `Sum.inl i`. -/
@[simp]
theorem dirichletDiscrExt_inl {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    {hΩ_bdd : Bornology.IsBounded Ω} {hΩI_bdd : Bornology.IsBounded Ω_I} {hκ : 0 < κ}
    {o : EuclideanSpace ℝ (Fin d)} (u : DiscrSpace hΩ_bdd hκ o)
    (i : ActiveIndex hΩ_bdd hκ o) :
    dirichletDiscrExt u (Sum.inl i : DirichletDiscrIndex hΩ_bdd hΩI_bdd hκ o) = u i := by rfl

/-- Evaluation of `dirichletDiscrExt` on boundary indices `Sum.inr j`. -/
@[simp]
theorem dirichletDiscrExt_inr {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    {hΩ_bdd : Bornology.IsBounded Ω} {hΩI_bdd : Bornology.IsBounded Ω_I} {hκ : 0 < κ}
    {o : EuclideanSpace ℝ (Fin d)} (u : DiscrSpace hΩ_bdd hκ o)
    (j : ActiveIndex hΩI_bdd hκ o) :
    dirichletDiscrExt u (Sum.inr j : DirichletDiscrIndex hΩ_bdd hΩI_bdd hκ o) = 0 := by rfl

section DiscreteDirichlet
variable {d : ℕ} {T : ℝ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
  {hΩ_bdd : Bornology.IsBounded Ω} {hΩI_bdd : Bornology.IsBounded Ω_I}
  {κ : ℝ} {hκ : 0 < κ} {o : EuclideanSpace ℝ (Fin d)}

/-- Discrete bond stretch $\mathcal{S}^{i\hat{j}}(\vec{\hat{u}})$ between an interior cell $i \in
I^\kappa$ and a clamped boundary cell $j \in \hat{I}^\kappa$. -/
noncomputable def discrDirichletStretch (u : DiscrSpace hΩ_bdd hκ o)
    (i : ActiveIndex hΩ_bdd hκ o) (j : ActiveIndex hΩI_bdd hκ o) : ℝ :=
  vecStretch (0 - u i) (gridCenter κ o j.1 - gridCenter κ o i.1)

/-- Explicit formula for `discrDirichletStretch`. -/
theorem discrDirichletStretch_def (u : DiscrSpace hΩ_bdd hκ o)
    (i : ActiveIndex hΩ_bdd hκ o) (j : ActiveIndex hΩI_bdd hκ o) :
    discrDirichletStretch u i j =
      vecStretch (0 - u i) (gridCenter κ o j.1 - gridCenter κ o i.1) := by rfl

/-- Relation between `discrDirichletStretch` and `dirichletDiscrExt`. -/
theorem discrDirichletStretch_eq_ext (u : DiscrSpace hΩ_bdd hκ o)
    (i : ActiveIndex hΩ_bdd hκ o) (j : ActiveIndex hΩI_bdd hκ o) :
    discrDirichletStretch u i j =
      vecStretch
        (dirichletDiscrExt u (Sum.inr j : DirichletDiscrIndex hΩ_bdd hΩI_bdd hκ o) -
          dirichletDiscrExt u (Sum.inl i : DirichletDiscrIndex hΩ_bdd hΩI_bdd hκ o))
        (gridCenter κ o j.1 - gridCenter κ o i.1) := by
  rw [discrDirichletStretch_def, dirichletDiscrExt_inr, dirichletDiscrExt_inl]

/-- Discrete deformed bond direction $e^{i\hat{j}}(\vec{\hat{u}})$ between an interior cell
$i \in I^\kappa$ and a clamped boundary cell $j \in \hat{I}^\kappa$. -/
noncomputable def discrDirichletDir (u : DiscrSpace hΩ_bdd hκ o)
    (i : ActiveIndex hΩ_bdd hκ o) (j : ActiveIndex hΩI_bdd hκ o) : Fin d → ℝ :=
  vecDir (0 - u i) (gridCenter κ o j.1 - gridCenter κ o i.1)

/-- Explicit formula for `discrDirichletDir`. -/
theorem discrDirichletDir_def (u : DiscrSpace hΩ_bdd hκ o)
    (i : ActiveIndex hΩ_bdd hκ o) (j : ActiveIndex hΩI_bdd hκ o) :
    discrDirichletDir u i j =
      vecDir (0 - u i) (gridCenter κ o j.1 - gridCenter κ o i.1) := by rfl

/-- Relation between `discrDirichletDir` and `dirichletDiscrExt`. -/
theorem discrDirichletDir_eq_ext (u : DiscrSpace hΩ_bdd hκ o)
    (i : ActiveIndex hΩ_bdd hκ o) (j : ActiveIndex hΩI_bdd hκ o) :
    discrDirichletDir u i j =
      vecDir
        (dirichletDiscrExt u (Sum.inr j : DirichletDiscrIndex hΩ_bdd hΩI_bdd hκ o) -
          dirichletDiscrExt u (Sum.inl i : DirichletDiscrIndex hΩ_bdd hΩI_bdd hκ o))
        (gridCenter κ o j.1 - gridCenter κ o i.1) := by
  rw [discrDirichletDir_def, dirichletDiscrExt_inr, dirichletDiscrExt_inl]

/-- History stretch supremum
$\sup_{-T \le s \le 0} \mathcal{S}^{i\hat{j}}(\vec{\hat{\mathbf{u}}}(s))$ across the Dirichlet
boundary interface. -/
noncomputable def discrDirichletSupStretch
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i : ActiveIndex hΩ_bdd hκ o) (j : ActiveIndex hΩI_bdd hκ o) : ℝ :=
  sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦ discrDirichletStretch (u s) i j)

/-- Explicit formula for `discrDirichletSupStretch`. -/
theorem discrDirichletSupStretch_def
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i : ActiveIndex hΩ_bdd hκ o) (j : ActiveIndex hΩI_bdd hκ o) :
    discrDirichletSupStretch u i j =
      sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦ discrDirichletStretch (u s) i j) := by rfl

/-- Boundedness above of the discrete Dirichlet stretch range over $[-T, 0]$. -/
theorem bddAbove_range_discrDirichletStretch
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i : ActiveIndex hΩ_bdd hκ o) (j : ActiveIndex hΩI_bdd hκ o) :
    BddAbove (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦ discrDirichletStretch (u s) i j) := by
  let dx := gridCenter κ o j.1 - gridCenter κ o i.1
  refine ⟨Real.sqrt d * ‖u‖ / ‖dx‖, ?_⟩
  rintro _ ⟨s, rfl⟩
  by_cases hdx : dx = 0
  · simp [discrDirichletStretch, vecStretch_def, dx, hdx]
  · have hdx_pos : 0 < ‖dx‖ := norm_pos_iff.mpr hdx
    have hdu : ‖WithLp.toLp 2 (0 - u s i)‖ ≤ Real.sqrt d * ‖u‖ := by
      refine (norm_toLp_le _).trans <| mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg d)
      rw [zero_sub, norm_neg]
      exact (norm_le_pi_norm (u s) i).trans (LinftyPtw.norm_apply_le u s)
    calc discrDirichletStretch (u s) i j
        = ‖WithLp.toLp 2 (0 - u s i) + dx‖ / ‖dx‖ - 1 := vecStretch_def _ _
      _ ≤ (‖WithLp.toLp 2 (0 - u s i)‖ + ‖dx‖) / ‖dx‖ - 1 :=
          sub_le_sub_right (div_le_div_of_nonneg_right (norm_add_le _ _) hdx_pos.le) 1
      _ = ‖WithLp.toLp 2 (0 - u s i)‖ / ‖dx‖ := by field_simp [hdx_pos.ne']; ring
      _ ≤ Real.sqrt d * ‖u‖ / ‖dx‖ := div_le_div_of_nonneg_right hdu hdx_pos.le

/-- Discrete pairwise Dirichlet bond force density between $i \in I^\kappa$ and
$\hat{j} \in \hat{I}^\kappa$. -/
noncomputable def dirichletDiscrBondForce (hT : 0 ≤ T) (th : StretchThresholds) (ω : ℝ → ℝ)
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i : ActiveIndex hΩ_bdd hκ o) (j : ActiveIndex hΩI_bdd hκ o) : Fin d → ℝ :=
  (ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ *
    forceScalar th (discrDirichletStretch (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j) *
    damageFunc th (discrDirichletSupStretch u i j)) •
    discrDirichletDir (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j

/-- Explicit formula for `dirichletDiscrBondForce`. -/
theorem dirichletDiscrBondForce_def (hT : 0 ≤ T) (th : StretchThresholds) (ω : ℝ → ℝ)
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i : ActiveIndex hΩ_bdd hκ o) (j : ActiveIndex hΩI_bdd hκ o) :
    dirichletDiscrBondForce hT th ω u i j =
      (ω ‖gridCenter κ o j.1 - gridCenter κ o i.1‖ *
        forceScalar th (discrDirichletStretch (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j) *
        damageFunc th (discrDirichletSupStretch u i j)) •
        discrDirichletDir (u ⟨0, neg_nonpos.mpr hT, le_rfl⟩) i j := by rfl

end DiscreteDirichlet

section DiscreteDirichletOp
variable {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds) (ω : ℝ → ℝ)
  {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
  (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))

/-- Discrete non-local Dirichlet boundary force $\vec{\mathbf{b}}^D_\kappa :
L^\infty_{\mathrm{ptw}}([-T, 0], (\mathbb{R}^d)^{I^\kappa}) \to (\mathbb{R}^d)^{I^\kappa}$. -/
noncomputable def dirichletDiscrForce
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o)) : DiscrSpace hΩ_bdd hκ o :=
  fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i.1),
    elemVol Ω_I κ o j.1 • dirichletDiscrBondForce hT th ω u i j

/-- Cell-wise evaluation of `dirichletDiscrForce`. -/
@[simp]
theorem dirichletDiscrForce_apply
    (u : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o))
    (i : ActiveIndex hΩ_bdd hκ o) :
    dirichletDiscrForce hT th ω hΩ_bdd hΩI_bdd hκ o u i =
      ∑ j ∈ Finset.univ.filter (fun j : ActiveIndex hΩI_bdd hκ o ↦ j.1 ≠ i.1),
        elemVol Ω_I κ o j.1 • dirichletDiscrBondForce hT th ω u i j := by rfl

/-- Restriction of $\vec{\mathbf{b}}^D_\kappa$ to
$C^0([-T, 0], (\mathbb{R}^d)^{I^\kappa})$. -/
noncomputable def dirichletDiscrForceC0
    (u : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) : DiscrSpace hΩ_bdd hκ o :=
  dirichletDiscrForce hT th ω hΩ_bdd hΩI_bdd hκ o (LinftyPtw.ofContinuousMapCLM u)

/-- Explicit formula for `dirichletDiscrForceC0`. -/
theorem dirichletDiscrForceC0_def
    (u : C(Set.Icc (-T) (0 : ℝ), DiscrSpace hΩ_bdd hκ o)) :
    dirichletDiscrForceC0 hT th ω hΩ_bdd hΩI_bdd hκ o u =
      dirichletDiscrForce hT th ω hΩ_bdd hΩI_bdd hκ o (LinftyPtw.ofContinuousMapCLM u) := by rfl

/-- At the zero history, the discrete Dirichlet boundary force vanishes:
$\vec{\mathbf{b}}^D_\kappa(0) = 0$. -/
@[simp]
theorem dirichletDiscrForce_zero :
    dirichletDiscrForce hT th ω hΩ_bdd hΩI_bdd hκ o 0 = 0 := by
  ext i m
  simp only [dirichletDiscrForce_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : j.1 ≠ i.1 := (Finset.mem_filter.mp hj).2
  have hdx : gridCenter κ o j.1 - gridCenter κ o i.1 ≠ 0 :=
    norm_ne_zero_iff.mp (hκ.trans_le (norm_gridCenter_ge_of_ne hκ o hne.symm)).ne'
  have hs0 : discrDirichletStretch (0 : DiscrSpace hΩ_bdd hκ o) i j = 0 := by
    simpa [discrDirichletStretch] using vecStretch_zero_left hdx
  simp [dirichletDiscrBondForce, hs0]

/-- At the zero continuous history, `dirichletDiscrForceC0` vanishes. -/
@[simp]
theorem dirichletDiscrForceC0_zero :
    dirichletDiscrForceC0 hT th ω hΩ_bdd hΩI_bdd hκ o 0 = 0 := by
  rw [dirichletDiscrForceC0_def, map_zero, dirichletDiscrForce_zero]

end DiscreteDirichletOp

/-- Cell-volume additivity across disjoint $\Omega$ and $\Omega_I$:
$V_i + \hat{V}_i = \mathrm{vol}(B_i \cap (\Omega \cup \Omega_I))$. -/
theorem elemVol_add_dirichlet_eq {d : ℕ} {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩI_meas : MeasurableSet Ω_I) (hdisj : Disjoint Ω Ω_I)
    (κ : ℝ) (o : EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ) :
    elemVol Ω κ o i + elemVol Ω_I κ o i = elemVol (Ω ∪ Ω_I) κ o i := by
  have hunion : gridElem (Ω ∪ Ω_I) κ o i = gridElem Ω κ o i ∪ gridElem Ω_I κ o i := by
    rw [gridElem_def, gridElem_def, gridElem_def]
    exact Set.union_inter_distrib_right Ω Ω_I (gridCube κ o i)
  have hdisj_elem : Disjoint (gridElem Ω κ o i) (gridElem Ω_I κ o i) := by
    rw [gridElem_def, gridElem_def]
    exact hdisj.mono Set.inter_subset_left Set.inter_subset_left
  have hmeas_I : MeasurableSet (gridElem Ω_I κ o i) :=
    measurableSet_gridElem hΩI_meas κ o i
  rw [elemVol_def, elemVol_def, elemVol_def, hunion,
    measureReal_union hdisj_elem hmeas_I (volume_gridElem_ne_top Ω κ o i)
      (volume_gridElem_ne_top Ω_I κ o i)]

end Papers.arxiv_2610_13355
