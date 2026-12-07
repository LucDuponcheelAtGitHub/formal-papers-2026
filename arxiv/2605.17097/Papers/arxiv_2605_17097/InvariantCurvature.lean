module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Belli, Rafael López, "Gauss
   curvature solitons on invariant surfaces in the homogeneous space Sol", arXiv:2605.17097,
   https://arxiv.org/abs/2605.17097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17097.SolGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Gauss Curvature of Invariant Surfaces and Solitons of the GCF (Sections 2–3)

This module formalizes the curvature calculations of Section 2 and the soliton characterization
of Section 3 of Belli–López (`arXiv:2605.17097`):

* **Proposition 2.2** (`prop_f1_gaussCurvature`) and **Corollary 2.3**
  (`cor_f1_arclength_gaussCurvature`): first and second fundamental forms, unit normal
  Eq. (7), and extrinsic/intrinsic Gauss curvatures for `F₁`-invariant surfaces.
* **Proposition 2.4** (`prop_f3_gaussCurvature`) and **Corollary 2.5**
  (`cor_f3_arclength_gaussCurvature`): first and second fundamental forms, unit normal
  Eq. (9), and extrinsic/intrinsic Gauss curvatures for `F₃`-invariant surfaces.
* **Remark 2.6** (`remark_f1_curve_curvature`, `remark_f3_curve_curvature`): geometric
  interpretation of the arc-length angle `θ` via curve curvature in `Sol`.
* **Definition 1.1 / 3.1** and **Proposition 3.2** (`prop_gcf_soliton_implies_solitonEq`,
  `prop_solitonEq_implies_gcf_soliton`): equivalence of Gauss curvature flow solitons with the
  stationary soliton equation `K = -⟨N, X⟩` (Eqs. (2) / (13)).
* **Lemma 3.3** (`lemma_inner_normal_f1_inv`, `lemma_inner_normal_f3_inv`): inner products
  `⟨N, F_k⟩` (Eqs. (14), (15)).
* **Theorem 3.4** (`thm_f1_inv_f1_soliton_iff_flat`, `thm_f2_inv_f2_soliton_iff_flat`,
  `thm_f3_inv_f3_soliton_iff_flat`): an `F_k`-invariant surface is an `F_k`-soliton iff it is
  flat (`K = 0`).
* **Table 1**: verification of all coordinate-plane invariant solitons.
-/

public section

noncomputable section

open Bundle Manifold CovariantDerivative VectorField Real Set
open scoped ContDiff Manifold

namespace Papers.arxiv_2605_17097

open TauCeti

local notation "P" => SolCoord
local notation "J" => 𝓘(ℝ, SolCoord)

/-! ### Helper lemmas for derivatives of coordinate triples -/

private theorem hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {a : E} {b : F} {x : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) :
    HasDerivAt (fun r ↦ (f r, g r)) (a, b) x := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private theorem deriv_prodMk_triple {f g h : ℝ → ℝ} {a b c x : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) (hh : HasDerivAt h c x) :
    deriv (fun r : ℝ ↦ ((f r, g r, h r) : P)) x = (a, b, c) := by
  have hmk : HasDerivAt (fun r : ℝ ↦ ((f r, g r, h r) : P)) (a, b, c) x :=
    hasDerivAt_prodMk hf (hasDerivAt_prodMk hg hh)
  exact hmk.deriv

/-! ### Section 2: `F₁`-invariant surfaces (Proposition 2.2 & Corollary 2.3) -/

/-- Tangent vector `Ψ_t = ∂ₓ` of an `F₁`-invariant surface Eq. (5). -/
theorem partialT_psiF1 (y z : ℝ → ℝ) (s t : ℝ) :
    tangentSpaceCastModel J (psiF1 y z (s, t)) (partialT (psiF1 y z) s t) = (1, 0, 0) := by
  rw [tangentSpaceCastModel_partialT]
  have hfun : (fun τ ↦ Sol.toProd (psiF1 y z (s, τ))) = fun τ ↦ (τ, y s, z s) := by
    funext τ; simp
  rw [hfun]
  exact deriv_prodMk_triple (hasDerivAt_id' t) (hasDerivAt_const t (y s))
    (hasDerivAt_const t (z s))

/-- Tangent vector `Ψ_s = y'(s) ∂ᵧ + z'(s) ∂_z` of an `F₁`-invariant surface Eq. (5). -/
theorem partialS_psiF1 {y z : ℝ → ℝ} {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s) (t : ℝ) :
    tangentSpaceCastModel J (psiF1 y z (s, t)) (partialS (psiF1 y z) s t) =
      (0, deriv y s, deriv z s) := by
  rw [tangentSpaceCastModel_partialS]
  have hfun : (fun σ ↦ Sol.toProd (psiF1 y z (σ, t))) = fun σ ↦ (t, y σ, z σ) := by
    funext σ; simp
  rw [hfun]
  exact deriv_prodMk_triple (hasDerivAt_const s t) hy.hasDerivAt hz.hasDerivAt

/-- First fundamental form of `psiF1 y z`: `E = e^{2z}`, `F = 0`, `G = y'² e^{-2z} + z'²`. -/
theorem firstForm_psiF1 {y z : ℝ → ℝ} {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s) (t : ℝ) :
    firstFormE (psiF1 y z) s t = exp (2 * z s) ∧
      firstFormF (psiF1 y z) s t = 0 ∧
      firstFormG (psiF1 y z) s t = deriv y s ^ 2 * exp (-2 * z s) + deriv z s ^ 2 := by
  rw [firstFormE_def, firstFormF_def, firstFormG_def,
    Sol.inner_def, Sol.inner_def, Sol.inner_def,
    partialT_psiF1, partialS_psiF1 hy hz]
  simp only [psiF1_apply, Sol.z_mk]
  refine ⟨by ring, by ring, by ring⟩

/-- Area element `W = √(y'² + z'² e^{2z})` of `psiF1 y z`. -/
theorem areaElement_psiF1 {y z : ℝ → ℝ} {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s) (t : ℝ) :
    areaElement (psiF1 y z) s t = Real.sqrt (deriv y s ^ 2 + deriv z s ^ 2 * exp (2 * z s)) := by
  obtain ⟨hE, hF, hG⟩ := firstForm_psiF1 hy hz t
  rw [areaElement_def, hE, hF, hG]
  have hc : exp (2 * z s) * exp (-2 * z s) = 1 := by rw [← exp_add]; simp
  congr 1
  linear_combination deriv y s ^ 2 * hc

/-- Unit normal Eq. (7): `N = W⁻¹ (z' e^z E₂ - y' E₃)` for `psiF1 y z`. -/
theorem unitNormal_psiF1 {y z : ℝ → ℝ} {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s) (t : ℝ) :
    unitNormal (psiF1 y z) s t =
      (Real.sqrt (deriv y s ^ 2 + deriv z s ^ 2 * exp (2 * z s)))⁻¹ •
        ((deriv z s * exp (z s)) • E₂ (psiF1 y z (s, t)) +
          (-deriv y s) • E₃ (psiF1 y z (s, t))) := by
  rw [unitNormal_def, areaElement_psiF1 hy hz t]
  congr 1
  rw [ofFrameCoords_eq_comb]
  simp only [frameCross_apply, toFrameCoords_apply, partialS_psiF1 hy hz, partialT_psiF1,
    psiF1_apply, Sol.z_mk, mul_zero, sub_zero, zero_sub, mul_one, zero_smul, zero_add]
  have hc : exp (-z s) * exp (z s) = 1 := by rw [← exp_add]; simp
  congr 1
  congr 1
  linear_combination -deriv y s * hc

/-- Second fundamental form coefficients `e, f, g` of `psiF1 y z` (Proposition 2.2 proof). -/
theorem secondForm_psiF1 {y z : ℝ → ℝ} {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s)
    (hy2 : DifferentiableAt ℝ (deriv y) s) (hz2 : DifferentiableAt ℝ (deriv z) s)
    (hyn : ∀ᶠ σ in nhds s, DifferentiableAt ℝ y σ)
    (hzn : ∀ᶠ σ in nhds s, DifferentiableAt ℝ z σ) (t : ℝ) :
    let W := Real.sqrt (deriv y s ^ 2 + deriv z s ^ 2 * exp (2 * z s))
    secondFormE (psiF1 y z) s t = deriv y s * exp (2 * z s) / W ∧
      secondFormF (psiF1 y z) s t = 0 ∧
      secondFormG (psiF1 y z) s t =
        -(deriv y s * deriv (deriv z) s - deriv (deriv y) s * deriv z s +
          2 * deriv y s * deriv z s ^ 2 + deriv y s ^ 3 * exp (-2 * z s)) / W := by
  intro W
  have hN := unitNormal_psiF1 hy hz t
  have hN_cast : tangentSpaceCastModel J (psiF1 y z (s, t)) (unitNormal (psiF1 y z) s t) =
      (0, W⁻¹ * (deriv z s * exp (2 * z s)), W⁻¹ * (-deriv y s)) := by
    rw [hN, map_smul, map_add, map_smul, map_smul, tangentSpaceCastModel_E₂,
      tangentSpaceCastModel_E₃]
    simp only [psiF1_apply, Sol.z_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero,
      add_zero, zero_add, mul_one]
    have h2z : exp (z s) * exp (z s) = exp (2 * z s) := by rw [← exp_add]; congr 1; ring
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only
    rw [mul_assoc (deriv z s), h2z]
  have hpt : deriv (fun τ ↦ Sol.toProd (psiF1 y z (s, τ))) t = (1, 0, 0) := by
    simpa [tangentSpaceCastModel_partialT] using partialT_psiF1 y z s t
  have hps : deriv (fun σ ↦ Sol.toProd (psiF1 y z (σ, t))) s = (0, deriv y s, deriv z s) := by
    simpa [tangentSpaceCastModel_partialS] using partialS_psiF1 hy hz t
  refine ⟨?_, ?_, ?_⟩
  · -- e = ⟨∇_{Ψ_t} Ψ_t, N⟩
    rw [secondFormE_def, Sol.inner_def, hN_cast]
    have hcd := tangentSpaceCastModel_covDerivAlongCurve (fun τ ↦ psiF1 y z (s, τ))
      (fun τ ↦ tangentSpaceCastModel J (psiF1 y z (s, τ)) (partialT (psiF1 y z) s τ)) t
    rw [hcd]
    have hfun : (fun τ ↦ tangentSpaceCastModel J (psiF1 y z (s, τ)) (partialT (psiF1 y z) s τ)) =
        fun _ ↦ ((1, 0, 0) : P) := by funext τ; exact partialT_psiF1 y z s τ
    rw [hfun, deriv_const, hpt, partialT_psiF1]
    simp only [solChristoffel_apply, psiF1_apply, Sol.z_mk, zero_add]
    ring
  · -- f = ⟨∇_{Ψ_t} Ψ_s, N⟩
    rw [secondFormF_def, Sol.inner_def, hN_cast]
    have hcd := tangentSpaceCastModel_covDerivAlongCurve (fun τ ↦ psiF1 y z (s, τ))
      (fun τ ↦ tangentSpaceCastModel J (psiF1 y z (s, τ)) (partialS (psiF1 y z) s τ)) t
    rw [hcd]
    have hfun : (fun τ ↦ tangentSpaceCastModel J (psiF1 y z (s, τ)) (partialS (psiF1 y z) s τ)) =
        fun _ ↦ ((0, deriv y s, deriv z s) : P) := by funext τ; exact partialS_psiF1 hy hz τ
    rw [hfun, deriv_const, hpt, partialS_psiF1 hy hz]
    simp only [solChristoffel_apply, psiF1_apply, Sol.z_mk, zero_add]
    ring
  · -- g = ⟨∇_{Ψ_s} Ψ_s, N⟩
    rw [secondFormG_def, Sol.inner_def, hN_cast]
    have hcd := tangentSpaceCastModel_covDerivAlongCurve (fun σ ↦ psiF1 y z (σ, t))
      (fun σ ↦ tangentSpaceCastModel J (psiF1 y z (σ, t)) (partialS (psiF1 y z) σ t)) s
    rw [hcd]
    have hfun : (fun σ ↦ tangentSpaceCastModel J (psiF1 y z (σ, t)) (partialS (psiF1 y z) σ t)) =ᶠ[
        nhds s] fun σ ↦ ((0, deriv y σ, deriv z σ) : P) := by
      filter_upwards [hyn, hzn] with σ h1 h2
      exact partialS_psiF1 h1 h2 t
    rw [hfun.deriv_eq, hfun.eq_of_nhds, hps,
      deriv_prodMk_triple (hasDerivAt_const s (0 : ℝ)) hy2.hasDerivAt hz2.hasDerivAt]
    simp only [solChristoffel_apply, psiF1_apply, Sol.z_mk, Prod.mk_add_mk]
    have hc : exp (-2 * z s) * exp (2 * z s) = 1 := by rw [← exp_add]; simp
    have hgoal : exp (-2 * z s) * (deriv (deriv y) s + -(deriv z s * deriv y s +
          deriv z s * deriv y s)) * (W⁻¹ * (deriv z s * exp (2 * z s))) +
        (deriv (deriv z) s + (-exp (2 * z s) * 0 * 0 + exp (-2 * z s) * deriv y s * deriv y s)) *
          (W⁻¹ * -deriv y s) =
        -(deriv y s * deriv (deriv z) s - deriv (deriv y) s * deriv z s +
          2 * deriv y s * deriv z s ^ 2 + deriv y s ^ 3 * exp (-2 * z s)) / W := by
      rw [div_eq_mul_inv]
      linear_combination
        (deriv (deriv y) s - 2 * deriv z s * deriv y s) * deriv z s * W⁻¹ * hc
    simpa [mul_zero, zero_mul, add_zero, zero_add] using hgoal

/-- **Proposition 2.2** (Section 2): Extrinsic and intrinsic Gauss curvatures of an `F₁`-invariant
surface `Ψ(s, t) = (t, y(s), z(s))` in `Sol`. -/
theorem prop_f1_gaussCurvature {y z : ℝ → ℝ} {s : ℝ}
    (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s)
    (hy2 : DifferentiableAt ℝ (deriv y) s) (hz2 : DifferentiableAt ℝ (deriv z) s)
    (hyn : ∀ᶠ σ in nhds s, DifferentiableAt ℝ y σ)
    (hzn : ∀ᶠ σ in nhds s, DifferentiableAt ℝ z σ)
    (hreg : 0 < deriv y s ^ 2 + deriv z s ^ 2 * exp (2 * z s)) (t : ℝ) :
    let W := Real.sqrt (deriv y s ^ 2 + deriv z s ^ 2 * exp (2 * z s))
    extrinsicGaussCurvature (psiF1 y z) s t =
      -(deriv y s * exp (2 * z s) *
          (deriv y s * deriv (deriv z) s - deriv (deriv y) s * deriv z s +
            2 * deriv y s * deriv z s ^ 2 + deriv y s ^ 3 * exp (-2 * z s))) / W ^ 4 ∧
      intrinsicGaussCurvature (psiF1 y z) s t =
        extrinsicGaussCurvature (psiF1 y z) s t +
          (deriv y s ^ 2 - deriv z s ^ 2 * exp (2 * z s)) / W ^ 2 := by
  intro W
  obtain ⟨hE, hF, hG⟩ := firstForm_psiF1 hy hz t
  obtain ⟨he, hf, hg⟩ := secondForm_psiF1 hy hz hy2 hz2 hyn hzn t
  have hWsq : W ^ 2 = deriv y s ^ 2 + deriv z s ^ 2 * exp (2 * z s) := Real.sq_sqrt hreg.le
  have hWpos : 0 < W := Real.sqrt_pos.mpr hreg
  have hWne : W ≠ 0 := ne_of_gt hWpos
  have hc : exp (2 * z s) * exp (-2 * z s) = 1 := by rw [← exp_add]; simp
  have hdet : firstFormE (psiF1 y z) s t * firstFormG (psiF1 y z) s t -
      firstFormF (psiF1 y z) s t ^ 2 = W ^ 2 := by
    rw [hE, hF, hG, hWsq]
    linear_combination deriv y s ^ 2 * hc
  constructor
  · rw [extrinsicGaussCurvature_def, hdet, he, hf, hg]
    change (deriv y s * exp (2 * z s) / W *
        (-(deriv y s * deriv (deriv z) s - deriv (deriv y) s * deriv z s +
          2 * deriv y s * deriv z s ^ 2 + deriv y s ^ 3 * exp (-2 * z s)) / W) - 0 ^ 2) /
      W ^ 2 = _
    field_simp [hWne]
    ring
  · rw [intrinsicGaussCurvature_def]
    congr 1
    rw [ambientSectionalCurvature_eq_unitNormal _ _ _ (by rw [hdet]; positivity)]
    rw [unitNormal_psiF1 hy hz t, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : inner ℝ ((deriv z s * exp (z s)) • E₂ (psiF1 y z (s, t)) +
        (-deriv y s) • E₃ (psiF1 y z (s, t))) (E₁ (psiF1 y z (s, t))) = 0 := by
      rw [inner_E₁_right, toFrameCoords_apply, map_add, map_smul, map_smul,
        tangentSpaceCastModel_E₂, tangentSpaceCastModel_E₃]
      simp
    have h2 : inner ℝ ((deriv z s * exp (z s)) • E₂ (psiF1 y z (s, t)) +
        (-deriv y s) • E₃ (psiF1 y z (s, t))) (E₂ (psiF1 y z (s, t))) =
        deriv z s * exp (z s) := by
      rw [inner_E₂_right, toFrameCoords_apply, map_add, map_smul, map_smul,
        tangentSpaceCastModel_E₂, tangentSpaceCastModel_E₃]
      simp only [psiF1_apply, Sol.z_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero,
        add_zero]
      have hc' : exp (-z s) * exp (z s) = 1 := by rw [← exp_add]; simp
      linear_combination deriv z s * exp (z s) * hc'
    have h3 : inner ℝ ((deriv z s * exp (z s)) • E₂ (psiF1 y z (s, t)) +
        (-deriv y s) • E₃ (psiF1 y z (s, t))) (E₃ (psiF1 y z (s, t))) = -deriv y s := by
      rw [inner_E₃_right, toFrameCoords_apply, map_add, map_smul, map_smul,
        tangentSpaceCastModel_E₂, tangentSpaceCastModel_E₃]
      simp
    rw [h1, h2, h3]
    have h2z : exp (z s) ^ 2 = exp (2 * z s) := by rw [sq, ← exp_add]; congr 1; ring
    change -(W⁻¹ * 0) ^ 2 - (W⁻¹ * (deriv z s * exp (z s))) ^ 2 + (W⁻¹ * -deriv y s) ^ 2 = _
    rw [eq_div_iff (pow_ne_zero 2 hWne)]
    have hinv : W⁻¹ ^ 2 * W ^ 2 = 1 := by field_simp [hWne]
    linear_combination (deriv y s ^ 2 - deriv z s ^ 2 * exp (2 * z s)) * hinv -
      W⁻¹ ^ 2 * W ^ 2 * deriv z s ^ 2 * h2z

/-- Arc-length parametrization Eq. (8) on an open interval `I` for the generating curve
`γ(s) = (0, y(s), z(s))` of an `F₁`-invariant surface: `y' = e^z cos θ`, `z' = sin θ`. -/
def IsF1ArcLengthOn (I : Set ℝ) (y z θ : ℝ → ℝ) : Prop :=
  IsOpen I ∧
    (∀ s ∈ I, HasDerivAt y (exp (z s) * cos (θ s)) s) ∧
    (∀ s ∈ I, HasDerivAt z (sin (θ s)) s) ∧
    (∀ s ∈ I, DifferentiableAt ℝ θ s)

theorem isF1ArcLengthOn_iff (I : Set ℝ) (y z θ : ℝ → ℝ) :
    IsF1ArcLengthOn I y z θ ↔
      IsOpen I ∧
        (∀ s ∈ I, HasDerivAt y (exp (z s) * cos (θ s)) s) ∧
        (∀ s ∈ I, HasDerivAt z (sin (θ s)) s) ∧
        (∀ s ∈ I, DifferentiableAt ℝ θ s) := by rfl

/-- Unit normal of an `F₁`-invariant surface under arc-length parametrization Eq. (8):
`N = sin θ E₂ - cos θ E₃`. -/
theorem unitNormal_psiF1_arclength {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ) {s : ℝ} (hs : s ∈ I) (t : ℝ) :
    unitNormal (psiF1 y z) s t =
      sin (θ s) • E₂ (psiF1 y z (s, t)) + (-cos (θ s)) • E₃ (psiF1 y z (s, t)) := by
  obtain ⟨_, hy, hz, _⟩ := h
  have hys := hy s hs
  have hzs := hz s hs
  rw [unitNormal_psiF1 hys.differentiableAt hzs.differentiableAt t, hys.deriv, hzs.deriv]
  have hrad : (exp (z s) * cos (θ s)) ^ 2 + sin (θ s) ^ 2 * exp (2 * z s) = exp (z s) ^ 2 := by
    have h2z : exp (2 * z s) = exp (z s) ^ 2 := by rw [sq, ← exp_add]; congr 1; ring
    rw [h2z]
    linear_combination exp (z s) ^ 2 * sin_sq_add_cos_sq (θ s)
  rw [hrad, Real.sqrt_sq (exp_pos _).le, smul_add, smul_smul, smul_smul]
  have hne : exp (z s) ≠ 0 := ne_of_gt (exp_pos _)
  congr 1
  · congr 1; field_simp [hne]
  · congr 1; field_simp [hne]

/-- **Corollary 2.3**: Extrinsic and intrinsic Gauss curvatures of an
`F₁`-invariant surface under arc-length parametrization Eq. (8):
`K_ext = -θ' cos θ - cos² θ` and `K_int = -θ' cos θ - sin² θ`. -/
theorem cor_f1_arclength_gaussCurvature {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ) {s : ℝ} (hs : s ∈ I) (t : ℝ) :
    extrinsicGaussCurvature (psiF1 y z) s t = -deriv θ s * cos (θ s) - cos (θ s) ^ 2 ∧
      intrinsicGaussCurvature (psiF1 y z) s t = -deriv θ s * cos (θ s) - sin (θ s) ^ 2 := by
  obtain ⟨hopen, hy, hz, hθ⟩ := h
  have hI : I ∈ nhds s := hopen.mem_nhds hs
  have hys := hy s hs
  have hzs := hz s hs
  have hθs := hθ s hs
  have hyn : ∀ᶠ σ in nhds s, DifferentiableAt ℝ y σ := by
    filter_upwards [hI] with σ hσ; exact (hy σ hσ).differentiableAt
  have hzn : ∀ᶠ σ in nhds s, DifferentiableAt ℝ z σ := by
    filter_upwards [hI] with σ hσ; exact (hz σ hσ).differentiableAt
  have hdy_eq : deriv y =ᶠ[nhds s] fun σ ↦ exp (z σ) * cos (θ σ) := by
    filter_upwards [hI] with σ hσ; exact (hy σ hσ).deriv
  have hdz_eq : deriv z =ᶠ[nhds s] fun σ ↦ sin (θ σ) := by
    filter_upwards [hI] with σ hσ; exact (hz σ hσ).deriv
  have hdy2 : HasDerivAt (deriv y)
      (exp (z s) * sin (θ s) * cos (θ s) + exp (z s) * (-sin (θ s) * deriv θ s)) s := by
    have h1 : HasDerivAt (fun σ ↦ exp (z σ) * cos (θ σ))
        (exp (z s) * sin (θ s) * cos (θ s) + exp (z s) * (-sin (θ s) * deriv θ s)) s :=
      (hzs.exp).mul (HasDerivAt.cos hθs.hasDerivAt)
    exact h1.congr_of_eventuallyEq hdy_eq
  have hdz2 : HasDerivAt (deriv z) (cos (θ s) * deriv θ s) s :=
    (HasDerivAt.sin hθs.hasDerivAt).congr_of_eventuallyEq hdz_eq
  have h2z : exp (2 * z s) = exp (z s) ^ 2 := by rw [sq, ← exp_add]; congr 1; ring
  have hrad : deriv y s ^ 2 + deriv z s ^ 2 * exp (2 * z s) = exp (z s) ^ 2 := by
    rw [hys.deriv, hzs.deriv, h2z]
    linear_combination exp (z s) ^ 2 * sin_sq_add_cos_sq (θ s)
  have hreg : 0 < deriv y s ^ 2 + deriv z s ^ 2 * exp (2 * z s) := by
    rw [hrad]; positivity
  obtain ⟨hKext, hKint⟩ := prop_f1_gaussCurvature hys.differentiableAt hzs.differentiableAt
    hdy2.differentiableAt hdz2.differentiableAt hyn hzn hreg t
  have hW : Real.sqrt (deriv y s ^ 2 + deriv z s ^ 2 * exp (2 * z s)) = exp (z s) := by
    rw [hrad, Real.sqrt_sq (exp_pos _).le]
  have hepos : exp (z s) ≠ 0 := ne_of_gt (exp_pos _)
  have hc : exp (z s) ^ 2 * exp (-2 * z s) = 1 := by
    rw [← h2z, ← exp_add]; simp
  have hKext' : extrinsicGaussCurvature (psiF1 y z) s t =
      -deriv θ s * cos (θ s) - cos (θ s) ^ 2 := by
    rw [hKext, hW, hys.deriv, hzs.deriv, hdy2.deriv, hdz2.deriv, h2z]
    rw [div_eq_iff (pow_ne_zero 4 hepos)]
    have htrig := sin_sq_add_cos_sq (θ s)
    linear_combination
      -(exp (z s) ^ 4 * cos (θ s) * deriv θ s * htrig) -
      exp (z s) ^ 4 * cos (θ s) ^ 2 * htrig -
      exp (z s) ^ 4 * cos (θ s) ^ 4 * hc
  refine ⟨hKext', ?_⟩
  rw [hKint, hKext', hW, hys.deriv, hzs.deriv, h2z]
  have hfrac : ((exp (z s) * cos (θ s)) ^ 2 - sin (θ s) ^ 2 * exp (z s) ^ 2) / exp (z s) ^ 2 =
      cos (θ s) ^ 2 - sin (θ s) ^ 2 := by
    field_simp [hepos]
  rw [hfrac]
  ring

/-! ### Section 2: `F₃`-invariant surfaces (Proposition 2.4 & Corollary 2.5) -/

/-- Tangent vector `Ψ_t = -x E₁ + y E₂ + E₃` of an `F₃`-invariant surface Eq. (6). -/
theorem partialT_psiF3 (x y : ℝ → ℝ) (s t : ℝ) :
    tangentSpaceCastModel J (psiF3 x y (s, t)) (partialT (psiF3 x y) s t) =
      (-x s * exp (-t), y s * exp t, 1) := by
  rw [tangentSpaceCastModel_partialT]
  have hfun : (fun τ ↦ Sol.toProd (psiF3 x y (s, τ))) =
      fun τ ↦ (x s * exp (-τ), y s * exp τ, τ) := by
    funext τ; simp
  rw [hfun]
  have hx : HasDerivAt (fun τ ↦ x s * exp (-τ)) (-x s * exp (-t)) t := by
    simpa [mul_comm, neg_mul, mul_neg] using (hasDerivAt_neg t).exp.const_mul (x s)
  have hy : HasDerivAt (fun τ ↦ y s * exp τ) (y s * exp t) t :=
    (hasDerivAt_exp t).const_mul (y s)
  exact deriv_prodMk_triple hx hy (hasDerivAt_id' t)

/-- Tangent vector `Ψ_s = x' E₁ + y' E₂` of an `F₃`-invariant surface Eq. (6). -/
theorem partialS_psiF3 {x y : ℝ → ℝ} {s : ℝ}
    (hx : DifferentiableAt ℝ x s) (hy : DifferentiableAt ℝ y s) (t : ℝ) :
    tangentSpaceCastModel J (psiF3 x y (s, t)) (partialS (psiF3 x y) s t) =
      (deriv x s * exp (-t), deriv y s * exp t, 0) := by
  rw [tangentSpaceCastModel_partialS]
  have hfun : (fun σ ↦ Sol.toProd (psiF3 x y (σ, t))) =
      fun σ ↦ (x σ * exp (-t), y σ * exp t, t) := by
    funext σ; simp
  rw [hfun]
  exact deriv_prodMk_triple (hx.hasDerivAt.mul_const (exp (-t)))
    (hy.hasDerivAt.mul_const (exp t)) (hasDerivAt_const s t)

/-- First fundamental form of `psiF3 x y`:
`E = x² + y² + 1`, `F = -x x' + y y'`, `G = x'² + y'²`. -/
theorem firstForm_psiF3 {x y : ℝ → ℝ} {s : ℝ}
    (hx : DifferentiableAt ℝ x s) (hy : DifferentiableAt ℝ y s) (t : ℝ) :
    firstFormE (psiF3 x y) s t = x s ^ 2 + y s ^ 2 + 1 ∧
      firstFormF (psiF3 x y) s t = -x s * deriv x s + y s * deriv y s ∧
      firstFormG (psiF3 x y) s t = deriv x s ^ 2 + deriv y s ^ 2 := by
  rw [firstFormE_def, firstFormF_def, firstFormG_def,
    inner_eq_frameCoords, inner_eq_frameCoords, inner_eq_frameCoords]
  simp only [toFrameCoords_apply, partialT_psiF3, partialS_psiF3 hx hy, psiF3_apply, Sol.z_mk]
  have hc1 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
  have hc2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have hx1 : exp t * (-x s * exp (-t)) = -x s := by linear_combination -x s * hc1
  have hy1 : exp (-t) * (y s * exp t) = y s := by linear_combination y s * hc2
  have hx2 : exp t * (deriv x s * exp (-t)) = deriv x s := by linear_combination deriv x s * hc1
  have hy2 : exp (-t) * (deriv y s * exp t) = deriv y s := by linear_combination deriv y s * hc2
  rw [hx1, hy1, hx2, hy2]
  exact ⟨by ring, by ring, by ring⟩

/-- Area element `W = √(x'² + y'² + (x y' + y x')²)` of `psiF3 x y`. -/
theorem areaElement_psiF3 {x y : ℝ → ℝ} {s : ℝ}
    (hx : DifferentiableAt ℝ x s) (hy : DifferentiableAt ℝ y s) (t : ℝ) :
    areaElement (psiF3 x y) s t =
      Real.sqrt (deriv x s ^ 2 + deriv y s ^ 2 + (x s * deriv y s + y s * deriv x s) ^ 2) := by
  obtain ⟨hE, hF, hG⟩ := firstForm_psiF3 hx hy t
  rw [areaElement_def, hE, hF, hG]
  congr 1
  ring

/-- Unit normal Eq. (9): `N = W⁻¹ (y' E₁ - x' E₂ + (x y' + y x') E₃)` for `psiF3 x y`. -/
theorem unitNormal_psiF3 {x y : ℝ → ℝ} {s : ℝ}
    (hx : DifferentiableAt ℝ x s) (hy : DifferentiableAt ℝ y s) (t : ℝ) :
    unitNormal (psiF3 x y) s t =
      (Real.sqrt (deriv x s ^ 2 + deriv y s ^ 2 + (x s * deriv y s + y s * deriv x s) ^ 2))⁻¹ •
        (deriv y s • E₁ (psiF3 x y (s, t)) + (-deriv x s) • E₂ (psiF3 x y (s, t)) +
          (x s * deriv y s + y s * deriv x s) • E₃ (psiF3 x y (s, t))) := by
  rw [unitNormal_def, areaElement_psiF3 hx hy t]
  congr 1
  rw [ofFrameCoords_eq_comb]
  simp only [frameCross_apply, toFrameCoords_apply, partialS_psiF3 hx hy, partialT_psiF3,
    psiF3_apply, Sol.z_mk]
  have hc1 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
  have hc2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have hx1 : exp t * (-x s * exp (-t)) = -x s := by linear_combination -x s * hc1
  have hy1 : exp (-t) * (y s * exp t) = y s := by linear_combination y s * hc2
  have hx2 : exp t * (deriv x s * exp (-t)) = deriv x s := by linear_combination deriv x s * hc1
  have hy2 : exp (-t) * (deriv y s * exp t) = deriv y s := by linear_combination deriv y s * hc2
  rw [hx1, hy1, hx2, hy2]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

private theorem toFrameCoords_unitNormal_psiF3 {x y : ℝ → ℝ} {s : ℝ}
    (hx : DifferentiableAt ℝ x s) (hy : DifferentiableAt ℝ y s) (t : ℝ) :
    let W := Real.sqrt (deriv x s ^ 2 + deriv y s ^ 2 + (x s * deriv y s + y s * deriv x s) ^ 2)
    toFrameCoords (psiF3 x y (s, t)) (unitNormal (psiF3 x y) s t) =
      (W⁻¹ * deriv y s, W⁻¹ * (-deriv x s), W⁻¹ * (x s * deriv y s + y s * deriv x s)) := by
  intro W
  rw [unitNormal_psiF3 hx hy t, toFrameCoords_apply, map_smul, map_add, map_add, map_smul,
    map_smul, map_smul, tangentSpaceCastModel_E₁, tangentSpaceCastModel_E₂,
    tangentSpaceCastModel_E₃]
  simp only [psiF3_apply, Sol.z_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero,
    add_zero, zero_add, mul_one]
  have hc1 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
  have hc2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · linear_combination W⁻¹ * deriv y s * hc1
  · linear_combination W⁻¹ * (-deriv x s) * hc2

/-- Second fundamental form coefficients `e, f, g` of `psiF3 x y` (Proposition 2.4). -/
theorem secondForm_psiF3 {x y : ℝ → ℝ} {s : ℝ}
    (hx : DifferentiableAt ℝ x s) (hy : DifferentiableAt ℝ y s)
    (hx2 : DifferentiableAt ℝ (deriv x) s) (hy2 : DifferentiableAt ℝ (deriv y) s)
    (hxn : ∀ᶠ σ in nhds s, DifferentiableAt ℝ x σ)
    (hyn : ∀ᶠ σ in nhds s, DifferentiableAt ℝ y σ) (t : ℝ) :
    let W := Real.sqrt (deriv x s ^ 2 + deriv y s ^ 2 + (x s * deriv y s + y s * deriv x s) ^ 2)
    secondFormE (psiF3 x y) s t =
      -(x s * deriv y s - y s * deriv x s -
        (y s ^ 2 - x s ^ 2) * (x s * deriv y s + y s * deriv x s)) / W ∧
      secondFormF (psiF3 x y) s t =
        (x s * deriv x s + y s * deriv y s) * (x s * deriv y s + y s * deriv x s) / W ∧
      secondFormG (psiF3 x y) s t =
        -(deriv x s * deriv (deriv y) s - deriv (deriv x) s * deriv y s -
          (deriv y s ^ 2 - deriv x s ^ 2) * (x s * deriv y s + y s * deriv x s)) / W := by
  intro W
  have hN_frame := toFrameCoords_unitNormal_psiF3 hx hy t
  have hpt : deriv (fun τ ↦ Sol.toProd (psiF3 x y (s, τ))) t =
      (-x s * exp (-t), y s * exp t, 1) := by
    simpa [tangentSpaceCastModel_partialT] using partialT_psiF3 x y s t
  have hps : deriv (fun σ ↦ Sol.toProd (psiF3 x y (σ, t))) s =
      (deriv x s * exp (-t), deriv y s * exp t, 0) := by
    simpa [tangentSpaceCastModel_partialS] using partialS_psiF3 hx hy t
  have hc1 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
  have hc2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have h2p : exp (2 * t) * exp (-t) * exp (-t) = 1 := by
    rw [← exp_add, ← exp_add]
    have h0 : 2 * t + (-t) + (-t) = 0 := by ring
    rw [h0, exp_zero]
  have h2m : exp (-2 * t) * exp t * exp t = 1 := by
    rw [← exp_add, ← exp_add]
    have h0 : -2 * t + t + t = 0 := by ring
    rw [h0, exp_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- e = ⟨∇_{Ψ_t} Ψ_t, N⟩
    rw [secondFormE_def, inner_eq_frameCoords, hN_frame, toFrameCoords_apply]
    have hcd := tangentSpaceCastModel_covDerivAlongCurve (fun τ ↦ psiF3 x y (s, τ))
      (fun τ ↦ tangentSpaceCastModel J (psiF3 x y (s, τ)) (partialT (psiF3 x y) s τ)) t
    rw [hcd]
    have hfun : (fun τ ↦ tangentSpaceCastModel J (psiF3 x y (s, τ)) (partialT (psiF3 x y) s τ)) =
        fun τ ↦ ((-x s * exp (-τ), y s * exp τ, 1) : P) := by
      funext τ; exact partialT_psiF3 x y s τ
    have hd1 : HasDerivAt (fun τ ↦ -x s * exp (-τ)) (x s * exp (-t)) t := by
      simpa [mul_comm, neg_mul, mul_neg] using (hasDerivAt_neg t).exp.const_mul (-x s)
    have hd2 : HasDerivAt (fun τ ↦ y s * exp τ) (y s * exp t) t :=
      (hasDerivAt_exp t).const_mul (y s)
    rw [hfun, deriv_prodMk_triple hd1 hd2 (hasDerivAt_const t (1 : ℝ)), hpt, partialT_psiF3]
    simp only [solChristoffel_apply, psiF3_apply, Sol.z_mk, Prod.mk_add_mk]
    rw [div_eq_mul_inv]
    linear_combination
      -(x s * deriv y s * W⁻¹ * hc1) + y s * deriv x s * W⁻¹ * hc2 +
      (-x s ^ 2 * (x s * deriv y s + y s * deriv x s) * W⁻¹ * h2p) +
      y s ^ 2 * (x s * deriv y s + y s * deriv x s) * W⁻¹ * h2m
  · -- f = ⟨∇_{Ψ_t} Ψ_s, N⟩
    rw [secondFormF_def, inner_eq_frameCoords, hN_frame, toFrameCoords_apply]
    have hcd := tangentSpaceCastModel_covDerivAlongCurve (fun τ ↦ psiF3 x y (s, τ))
      (fun τ ↦ tangentSpaceCastModel J (psiF3 x y (s, τ)) (partialS (psiF3 x y) s τ)) t
    rw [hcd]
    have hfun : (fun τ ↦ tangentSpaceCastModel J (psiF3 x y (s, τ)) (partialS (psiF3 x y) s τ)) =
        fun τ ↦ ((deriv x s * exp (-τ), deriv y s * exp τ, 0) : P) := by
      funext τ; exact partialS_psiF3 hx hy τ
    have hd1 : HasDerivAt (fun τ ↦ deriv x s * exp (-τ)) (-deriv x s * exp (-t)) t := by
      simpa [mul_comm, neg_mul, mul_neg] using (hasDerivAt_neg t).exp.const_mul (deriv x s)
    have hd2 : HasDerivAt (fun τ ↦ deriv y s * exp τ) (deriv y s * exp t) t :=
      (hasDerivAt_exp t).const_mul (deriv y s)
    rw [hfun, deriv_prodMk_triple hd1 hd2 (hasDerivAt_const t (0 : ℝ)), hpt, partialS_psiF3 hx hy]
    simp only [solChristoffel_apply, psiF3_apply, Sol.z_mk, Prod.mk_add_mk]
    rw [div_eq_mul_inv]
    linear_combination
      x s * deriv x s * (x s * deriv y s + y s * deriv x s) * W⁻¹ * h2p +
      y s * deriv y s * (x s * deriv y s + y s * deriv x s) * W⁻¹ * h2m
  · -- g = ⟨∇_{Ψ_s} Ψ_s, N⟩
    rw [secondFormG_def, inner_eq_frameCoords, hN_frame, toFrameCoords_apply]
    have hcd := tangentSpaceCastModel_covDerivAlongCurve (fun σ ↦ psiF3 x y (σ, t))
      (fun σ ↦ tangentSpaceCastModel J (psiF3 x y (σ, t)) (partialS (psiF3 x y) σ t)) s
    rw [hcd]
    have hfun : (fun σ ↦ tangentSpaceCastModel J (psiF3 x y (σ, t)) (partialS (psiF3 x y) σ t)) =ᶠ[
        nhds s] fun σ ↦ ((deriv x σ * exp (-t), deriv y σ * exp t, 0) : P) := by
      filter_upwards [hxn, hyn] with σ h1 h2
      exact partialS_psiF3 h1 h2 t
    rw [hfun.deriv_eq, hfun.eq_of_nhds, hps,
      deriv_prodMk_triple (hx2.hasDerivAt.mul_const (exp (-t)))
        (hy2.hasDerivAt.mul_const (exp t)) (hasDerivAt_const s (0 : ℝ))]
    simp only [solChristoffel_apply, psiF3_apply, Sol.z_mk, Prod.mk_add_mk]
    rw [div_eq_mul_inv]
    linear_combination
      deriv (deriv x) s * deriv y s * W⁻¹ * hc1 -
      deriv (deriv y) s * deriv x s * W⁻¹ * hc2 -
      deriv x s ^ 2 * (x s * deriv y s + y s * deriv x s) * W⁻¹ * h2p +
      deriv y s ^ 2 * (x s * deriv y s + y s * deriv x s) * W⁻¹ * h2m

/-- **Proposition 2.4**: Extrinsic and intrinsic Gauss curvatures of an
`F₃`-invariant surface `Ψ(s, t) = (x(s) e^{-t}, y(s) e^t, t)` in `Sol`. -/
theorem prop_f3_gaussCurvature {x y : ℝ → ℝ} {s : ℝ}
    (hx : DifferentiableAt ℝ x s) (hy : DifferentiableAt ℝ y s)
    (hreg : 0 < deriv x s ^ 2 + deriv y s ^ 2 + (x s * deriv y s + y s * deriv x s) ^ 2)
    (t : ℝ) :
    let W := Real.sqrt (deriv x s ^ 2 + deriv y s ^ 2 + (x s * deriv y s + y s * deriv x s) ^ 2)
    extrinsicGaussCurvature (psiF3 x y) s t =
      (secondFormE (psiF3 x y) s t * secondFormG (psiF3 x y) s t -
        secondFormF (psiF3 x y) s t ^ 2) / W ^ 2 ∧
      intrinsicGaussCurvature (psiF3 x y) s t =
        extrinsicGaussCurvature (psiF3 x y) s t +
          ((x s * deriv y s + y s * deriv x s) ^ 2 - deriv x s ^ 2 - deriv y s ^ 2) / W ^ 2 := by
  intro W
  obtain ⟨hE, hF, hG⟩ := firstForm_psiF3 hx hy t
  have hWsq : W ^ 2 = deriv x s ^ 2 + deriv y s ^ 2 + (x s * deriv y s + y s * deriv x s) ^ 2 :=
    Real.sq_sqrt hreg.le
  have hWne : W ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hreg)
  have hdet : firstFormE (psiF3 x y) s t * firstFormG (psiF3 x y) s t -
      firstFormF (psiF3 x y) s t ^ 2 = W ^ 2 := by
    rw [hE, hF, hG, hWsq]; ring
  constructor
  · rw [extrinsicGaussCurvature_def, hdet]
  · rw [intrinsicGaussCurvature_def]
    congr 1
    rw [ambientSectionalCurvature_eq_unitNormal _ _ _ (by rw [hdet]; positivity)]
    have hN_frame : toFrameCoords (psiF3 x y (s, t)) (unitNormal (psiF3 x y) s t) =
        (W⁻¹ * deriv y s, W⁻¹ * (-deriv x s), W⁻¹ * (x s * deriv y s + y s * deriv x s)) :=
      toFrameCoords_unitNormal_psiF3 hx hy t
    rw [inner_E₁_right, inner_E₂_right, inner_E₃_right, hN_frame]
    field_simp [hWne]
    ring

/-- Arc-length parametrization Eq. (10) on an open interval `I` for the generating curve
`γ(s) = (x(s), y(s), 0)` of an `F₃`-invariant surface: `x' = cos θ`, `y' = sin θ`. -/
def IsF3ArcLengthOn (I : Set ℝ) (x y θ : ℝ → ℝ) : Prop :=
  IsOpen I ∧
    (∀ s ∈ I, HasDerivAt x (cos (θ s)) s) ∧
    (∀ s ∈ I, HasDerivAt y (sin (θ s)) s) ∧
    (∀ s ∈ I, DifferentiableAt ℝ θ s)

theorem isF3ArcLengthOn_iff (I : Set ℝ) (x y θ : ℝ → ℝ) :
    IsF3ArcLengthOn I x y θ ↔
      IsOpen I ∧
        (∀ s ∈ I, HasDerivAt x (cos (θ s)) s) ∧
        (∀ s ∈ I, HasDerivAt y (sin (θ s)) s) ∧
        (∀ s ∈ I, DifferentiableAt ℝ θ s) := by rfl

/-- **Corollary 2.5**: Second fundamental form and Gauss curvatures of an
`F₃`-invariant surface under arc-length parametrization Eq. (10), with
`u(s) = x(s) sin θ(s) + y(s) cos θ(s)`. -/
theorem cor_f3_arclength_gaussCurvature {I : Set ℝ} {x y θ : ℝ → ℝ}
    (h : IsF3ArcLengthOn I x y θ) {s : ℝ} (hs : s ∈ I) (t : ℝ) :
    let u := x s * sin (θ s) + y s * cos (θ s)
    let W := Real.sqrt (1 + u ^ 2)
    secondFormE (psiF3 x y) s t =
      (-x s * sin (θ s) + y s * cos (θ s) + u * (y s ^ 2 - x s ^ 2)) / W ∧
      secondFormF (psiF3 x y) s t = u * (x s * cos (θ s) + y s * sin (θ s)) / W ∧
      secondFormG (psiF3 x y) s t = -(deriv θ s + u * (cos (θ s) ^ 2 - sin (θ s) ^ 2)) / W ∧
      extrinsicGaussCurvature (psiF3 x y) s t =
        (secondFormE (psiF3 x y) s t * secondFormG (psiF3 x y) s t -
          secondFormF (psiF3 x y) s t ^ 2) / (1 + u ^ 2) ∧
      intrinsicGaussCurvature (psiF3 x y) s t =
        extrinsicGaussCurvature (psiF3 x y) s t + (u ^ 2 - 1) / (1 + u ^ 2) := by
  intro u W
  obtain ⟨hopen, hx, hy, hθ⟩ := h
  have hI : I ∈ nhds s := hopen.mem_nhds hs
  have hxs := hx s hs
  have hys := hy s hs
  have hθs := hθ s hs
  have hxn : ∀ᶠ σ in nhds s, DifferentiableAt ℝ x σ := by
    filter_upwards [hI] with σ hσ; exact (hx σ hσ).differentiableAt
  have hyn : ∀ᶠ σ in nhds s, DifferentiableAt ℝ y σ := by
    filter_upwards [hI] with σ hσ; exact (hy σ hσ).differentiableAt
  have hdx_eq : deriv x =ᶠ[nhds s] fun σ ↦ cos (θ σ) := by
    filter_upwards [hI] with σ hσ; exact (hx σ hσ).deriv
  have hdy_eq : deriv y =ᶠ[nhds s] fun σ ↦ sin (θ σ) := by
    filter_upwards [hI] with σ hσ; exact (hy σ hσ).deriv
  have hdx2 : HasDerivAt (deriv x) (-sin (θ s) * deriv θ s) s :=
    (HasDerivAt.cos hθs.hasDerivAt).congr_of_eventuallyEq hdx_eq
  have hdy2 : HasDerivAt (deriv y) (cos (θ s) * deriv θ s) s :=
    (HasDerivAt.sin hθs.hasDerivAt).congr_of_eventuallyEq hdy_eq
  have hrad : deriv x s ^ 2 + deriv y s ^ 2 + (x s * deriv y s + y s * deriv x s) ^ 2 =
      1 + u ^ 2 := by
    rw [hxs.deriv, hys.deriv]
    linear_combination sin_sq_add_cos_sq (θ s)
  have hreg : 0 < deriv x s ^ 2 + deriv y s ^ 2 + (x s * deriv y s + y s * deriv x s) ^ 2 := by
    rw [hrad]; positivity
  obtain ⟨he, hf, hg⟩ := secondForm_psiF3 hxs.differentiableAt hys.differentiableAt
    hdx2.differentiableAt hdy2.differentiableAt hxn hyn t
  obtain ⟨hKext, hKint⟩ := prop_f3_gaussCurvature hxs.differentiableAt hys.differentiableAt hreg t
  have hWsq : W ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [he, hrad, hxs.deriv, hys.deriv]; congr 1; ring
  · rw [hf, hrad, hxs.deriv, hys.deriv]; congr 1; ring
  · rw [hg, hrad, hxs.deriv, hys.deriv, hdx2.deriv, hdy2.deriv]
    congr 1
    linear_combination -(deriv θ s * sin_sq_add_cos_sq (θ s))
  · rw [hKext, hrad, hWsq]
  · rw [hKint, hrad, hWsq, hxs.deriv, hys.deriv]
    congr 1; congr 1
    linear_combination -(sin_sq_add_cos_sq (θ s))

/-! ### Remark 2.6: Curvature of the arc-length generating curves -/

/-- **Remark 2.6** (first part): For an arc-length generating curve `γ(s) = (0, y(s), z(s))`
satisfying Eq. (8), its ambient curvature in `Sol` is `‖∇_{γ'} γ'‖ = |θ'(s) + cos θ(s)|`. -/
theorem remark_f1_curve_curvature {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ) {s : ℝ} (hs : s ∈ I) :
    let γ : ℝ → Sol := fun σ ↦ Sol.mk 0 (y σ) (z σ)
    ‖covDerivAlongCurve γ (fun σ ↦ tangentSpaceCastModel J (γ σ) (curveDeriv γ σ)) s‖ =
      |deriv θ s + cos (θ s)| := by
  intro γ
  obtain ⟨hopen, hy, hz, hθ⟩ := h
  have hI : I ∈ nhds s := hopen.mem_nhds hs
  have hys := hy s hs
  have hzs := hz s hs
  have hθs := hθ s hs
  have hvel : ∀ σ ∈ I, deriv (fun r ↦ Sol.toProd (γ r)) σ =
      (0, exp (z σ) * cos (θ σ), sin (θ σ)) := by
    intro σ hσ
    have hfun : (fun r ↦ Sol.toProd (γ r)) = fun r ↦ ((0 : ℝ), y r, z r) := by
      funext r; simp [γ]
    rw [hfun]
    exact deriv_prodMk_triple (hasDerivAt_const σ (0 : ℝ)) (hy σ hσ) (hz σ hσ)
  have hV_eq : (fun σ ↦ tangentSpaceCastModel J (γ σ) (curveDeriv γ σ)) =ᶠ[nhds s]
      fun σ ↦ ((0, exp (z σ) * cos (θ σ), sin (θ σ)) : P) := by
    filter_upwards [hI] with σ hσ
    rw [tangentSpaceCastModel_curveDeriv, hvel σ hσ]
  have hd2 : HasDerivAt (fun σ ↦ exp (z σ) * cos (θ σ))
      (exp (z s) * sin (θ s) * cos (θ s) + exp (z s) * (-sin (θ s) * deriv θ s)) s :=
    (hzs.exp).mul (HasDerivAt.cos hθs.hasDerivAt)
  have hd3 : HasDerivAt (fun σ ↦ sin (θ σ)) (cos (θ s) * deriv θ s) s :=
    HasDerivAt.sin hθs.hasDerivAt
  have hnorm_sq : inner ℝ
      (covDerivAlongCurve γ (fun σ ↦ tangentSpaceCastModel J (γ σ) (curveDeriv γ σ)) s)
      (covDerivAlongCurve γ (fun σ ↦ tangentSpaceCastModel J (γ σ) (curveDeriv γ σ)) s) =
      (deriv θ s + cos (θ s)) ^ 2 := by
    rw [inner_eq_frameCoords, toFrameCoords_apply, tangentSpaceCastModel_covDerivAlongCurve,
      hV_eq.deriv_eq, hV_eq.eq_of_nhds, hvel s hs,
      deriv_prodMk_triple (hasDerivAt_const s (0 : ℝ)) hd2 hd3]
    simp only [solChristoffel_apply, γ, Sol.z_mk, Prod.mk_add_mk]
    have hc1 : exp (-z s) * exp (z s) = 1 := by rw [← exp_add]; simp
    have hc2 : exp (-2 * z s) * exp (z s) * exp (z s) = 1 := by
      rw [← exp_add, ← exp_add]
      have h0 : -2 * z s + z s + z s = 0 := by ring
      rw [h0, exp_zero]
    have hcomp2 : exp (-z s) * (exp (z s) * sin (θ s) * cos (θ s) +
        exp (z s) * (-sin (θ s) * deriv θ s) +
        -(sin (θ s) * (exp (z s) * cos (θ s)) + sin (θ s) * (exp (z s) * cos (θ s)))) =
        -(deriv θ s + cos (θ s)) * sin (θ s) := by
      linear_combination (-(deriv θ s + cos (θ s)) * sin (θ s)) * hc1
    have hcomp3 : cos (θ s) * deriv θ s +
        (-exp (2 * z s) * 0 * 0 +
          exp (-2 * z s) * (exp (z s) * cos (θ s)) * (exp (z s) * cos (θ s))) =
        (deriv θ s + cos (θ s)) * cos (θ s) := by
      linear_combination cos (θ s) ^ 2 * hc2
    rw [hcomp2, hcomp3]
    linear_combination (deriv θ s + cos (θ s)) ^ 2 * sin_sq_add_cos_sq (θ s)
  rw [norm_eq_sqrt_real_inner, hnorm_sq, Real.sqrt_sq_eq_abs]

/-- **Remark 2.6** (second part): For an arc-length generating curve `γ(s) = (x(s), y(s), 0)`
satisfying Eq. (10), its ambient curvature in `Sol` is
`‖∇_{γ'} γ'‖ = √(θ'(s)² + cos(2 θ(s))²)`. -/
theorem remark_f3_curve_curvature {I : Set ℝ} {x y θ : ℝ → ℝ}
    (h : IsF3ArcLengthOn I x y θ) {s : ℝ} (hs : s ∈ I) :
    let γ : ℝ → Sol := fun σ ↦ Sol.mk (x σ) (y σ) 0
    ‖covDerivAlongCurve γ (fun σ ↦ tangentSpaceCastModel J (γ σ) (curveDeriv γ σ)) s‖ =
      Real.sqrt (deriv θ s ^ 2 + cos (2 * θ s) ^ 2) := by
  intro γ
  obtain ⟨hopen, hx, hy, hθ⟩ := h
  have hI : I ∈ nhds s := hopen.mem_nhds hs
  have hθs := hθ s hs
  have hvel : ∀ σ ∈ I, deriv (fun r ↦ Sol.toProd (γ r)) σ = (cos (θ σ), sin (θ σ), 0) := by
    intro σ hσ
    have hfun : (fun r ↦ Sol.toProd (γ r)) = fun r ↦ (x r, y r, (0 : ℝ)) := by
      funext r; simp [γ]
    rw [hfun]
    exact deriv_prodMk_triple (hx σ hσ) (hy σ hσ) (hasDerivAt_const σ (0 : ℝ))
  have hV_eq : (fun σ ↦ tangentSpaceCastModel J (γ σ) (curveDeriv γ σ)) =ᶠ[nhds s]
      fun σ ↦ ((cos (θ σ), sin (θ σ), 0) : P) := by
    filter_upwards [hI] with σ hσ
    rw [tangentSpaceCastModel_curveDeriv, hvel σ hσ]
  have hnorm_sq : inner ℝ
      (covDerivAlongCurve γ (fun σ ↦ tangentSpaceCastModel J (γ σ) (curveDeriv γ σ)) s)
      (covDerivAlongCurve γ (fun σ ↦ tangentSpaceCastModel J (γ σ) (curveDeriv γ σ)) s) =
      deriv θ s ^ 2 + cos (2 * θ s) ^ 2 := by
    rw [inner_eq_frameCoords, toFrameCoords_apply, tangentSpaceCastModel_covDerivAlongCurve,
      hV_eq.deriv_eq, hV_eq.eq_of_nhds, hvel s hs,
      deriv_prodMk_triple (HasDerivAt.cos hθs.hasDerivAt) (HasDerivAt.sin hθs.hasDerivAt)
        (hasDerivAt_const s (0 : ℝ))]
    simp only [solChristoffel_apply, γ, Sol.z_mk, Prod.mk_add_mk, mul_zero, neg_zero, exp_zero,
      one_mul, zero_mul, add_zero, zero_add, neg_mul]
    rw [Real.cos_two_mul']
    linear_combination deriv θ s ^ 2 * sin_sq_add_cos_sq (θ s)
  rw [norm_eq_sqrt_real_inner, hnorm_sq]

/-! ### Section 3: Solitons of the Gauss curvature flow (Definitions 1.1 & 3.1, Prop. 3.2) -/

/-- Stationary soliton equation Eqs. (2) / (13): `K = -⟨N, X⟩` on `U`. -/
def IsSolitonFor (K : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → Sol) (X : (p : Sol) → TangentSpace J p)
    (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, K p = -inner ℝ (unitNormal Ψ p.1 p.2) (X (Ψ p))

/-- Extrinsic `X`-soliton predicate: `K_ext = -⟨N, X⟩` on `U`. -/
def IsExtrinsicSoliton (Ψ : ℝ × ℝ → Sol) (X : (p : Sol) → TangentSpace J p)
    (U : Set (ℝ × ℝ)) : Prop :=
  IsSolitonFor (fun p ↦ extrinsicGaussCurvature Ψ p.1 p.2) Ψ X U

/-- Intrinsic `X`-soliton predicate: `K_int = -⟨N, X⟩` on `U`. -/
def IsIntrinsicSoliton (Ψ : ℝ × ℝ → Sol) (X : (p : Sol) → TangentSpace J p)
    (U : Set (ℝ × ℝ)) : Prop :=
  IsSolitonFor (fun p ↦ intrinsicGaussCurvature Ψ p.1 p.2) Ψ X U

theorem isSolitonFor_iff (K : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → Sol) (X : (p : Sol) → TangentSpace J p)
    (U : Set (ℝ × ℝ)) :
    IsSolitonFor K Ψ X U ↔ ∀ p ∈ U, K p = -inner ℝ (unitNormal Ψ p.1 p.2) (X (Ψ p)) := by rfl

theorem isExtrinsicSoliton_iff (Ψ : ℝ × ℝ → Sol) (X : (p : Sol) → TangentSpace J p)
    (U : Set (ℝ × ℝ)) :
    IsExtrinsicSoliton Ψ X U ↔
      ∀ p ∈ U, extrinsicGaussCurvature Ψ p.1 p.2 =
        -inner ℝ (unitNormal Ψ p.1 p.2) (X (Ψ p)) := by rfl

theorem isIntrinsicSoliton_iff (Ψ : ℝ × ℝ → Sol) (X : (p : Sol) → TangentSpace J p)
    (U : Set (ℝ × ℝ)) :
    IsIntrinsicSoliton Ψ X U ↔
      ∀ p ∈ U, intrinsicGaussCurvature Ψ p.1 p.2 =
        -inner ℝ (unitNormal Ψ p.1 p.2) (X (Ψ p)) := by rfl

/-- **Proposition 3.2** (forward direction): If a smooth family of immersions
`Ψ_flow(t, p) = Φ_t(ψ(σ_t(p)))` moves by a one-parameter isometry group `Φ_t` generated by `X`
(up to time-dependent reparametrization `σ_t` with `σ_0 = id`) and satisfies the Gauss curvature
flow PDE `∂Ψ_flow/∂t (0, p) = -K(p) N(p)`, then `ψ` satisfies the stationary soliton equation
`K(p) = -⟨N(p), X(ψ(p))⟩`. -/
theorem prop_gcf_soliton_implies_solitonEq
    {ψ : ℝ × ℝ → Sol} {K : ℝ × ℝ → ℝ}
    {Φ : ℝ → Isom J Sol} {X : (p : Sol) → TangentSpace J p}
    {σ : ℝ → ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hΦ0 : Φ 0 = 1)
    (hΦ_gen : HasDerivAt (fun t ↦ Sol.toProd (Φ t (ψ p)))
      (tangentSpaceCastModel J (ψ p) (X (ψ p))) 0)
    (hΦ_diff : DifferentiableAt ℝ (fun q : ℝ × P ↦ Sol.toProd (Φ q.1 (Sol.toProd.symm q.2)))
      (0, Sol.toProd (ψ p)))
    (hσ0 : σ 0 p = p)
    (hσ_diff : DifferentiableAt ℝ (fun t ↦ σ t p) 0)
    (hψ_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) p)
    (hW : 0 < firstFormE ψ p.1 p.2 * firstFormG ψ p.1 p.2 - firstFormF ψ p.1 p.2 ^ 2)
    (hGCF : HasDerivAt (fun t ↦ Sol.toProd (Φ t (ψ (σ t p))))
      (tangentSpaceCastModel J (ψ p) ((-K p) • unitNormal ψ p.1 p.2)) 0) :
    K p = -inner ℝ (unitNormal ψ p.1 p.2) (X (ψ p)) := by
  set F : ℝ × P → P := fun q ↦ Sol.toProd (Φ q.1 (Sol.toProd.symm q.2))
  set γ : ℝ → P := fun t ↦ Sol.toProd (ψ (σ t p))
  have hγ0 : γ 0 = Sol.toProd (ψ p) := by simp [γ, hσ0]
  have hψ_at : HasFDerivAt (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q))
      (fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) p) (σ 0 p) := by
    rw [hσ0]; exact hψ_diff.hasFDerivAt
  have hγ_deriv : HasDerivAt γ
      (fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) p (deriv (fun t ↦ σ t p) 0)) 0 := by
    simpa [γ, Function.comp_def] using hψ_at.comp_hasDerivAt (0 : ℝ) hσ_diff.hasDerivAt
  have hpair : HasDerivAt (fun t : ℝ ↦ (t, γ t))
      ((1 : ℝ), fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) p (deriv (fun t ↦ σ t p) 0)) 0 :=
    hasDerivAt_prodMk (hasDerivAt_id' (0 : ℝ)) hγ_deriv
  have hΦ_at : HasFDerivAt F (fderiv ℝ F (0, Sol.toProd (ψ p))) ((0 : ℝ), γ 0) := by
    rw [hγ0]; exact hΦ_diff.hasFDerivAt
  have hF_comp : HasDerivAt (fun t ↦ Sol.toProd (Φ t (ψ (σ t p))))
      (fderiv ℝ F (0, Sol.toProd (ψ p))
        (1, fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) p (deriv (fun t ↦ σ t p) 0))) 0 := by
    have hcomp := hΦ_at.comp_hasDerivAt (0 : ℝ) hpair
    have heq : (F ∘ fun t : ℝ ↦ (t, γ t)) = fun t ↦ Sol.toProd (Φ t (ψ (σ t p))) := by
      funext t; simp [F, γ]
    rwa [heq] at hcomp
  have hvel_eq := hGCF.unique hF_comp
  have hsplit : ((1 : ℝ), fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) p
        (deriv (fun t ↦ σ t p) 0)) =
      ((1 : ℝ), (0 : P)) +
      ((0 : ℝ), fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) p (deriv (fun t ↦ σ t p) 0)) := by
    ext <;> simp
  rw [hsplit, map_add] at hvel_eq
  have h1 : fderiv ℝ F (0, Sol.toProd (ψ p)) (1, 0) =
      tangentSpaceCastModel J (ψ p) (X (ψ p)) := by
    have hpath : HasDerivAt (fun t : ℝ ↦ (t, Sol.toProd (ψ p))) ((1 : ℝ), (0 : P)) 0 :=
      hasDerivAt_prodMk (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) _)
    have hcomp := hΦ_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
    have heq : (F ∘ fun t : ℝ ↦ (t, Sol.toProd (ψ p))) = fun t ↦ Sol.toProd (Φ t (ψ p)) := by
      funext t; simp [F]
    rw [heq] at hcomp
    exact hcomp.unique hΦ_gen
  have h2 : ∀ w : P, fderiv ℝ F (0, Sol.toProd (ψ p)) (0, w) = w := by
    intro w
    have hlin : HasDerivAt (fun r : ℝ ↦ Sol.toProd (ψ p) + r • w) w 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (Sol.toProd (ψ p))
    have hpath : HasDerivAt (fun r : ℝ ↦ ((0 : ℝ), Sol.toProd (ψ p) + r • w)) ((0 : ℝ), w) 0 :=
      hasDerivAt_prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hlin
    have hΦ_at0 : HasFDerivAt F (fderiv ℝ F (0, Sol.toProd (ψ p)))
        ((0 : ℝ), Sol.toProd (ψ p) + (0 : ℝ) • w) := by
      simpa using hΦ_diff.hasFDerivAt
    have hcomp := hΦ_at0.comp_hasDerivAt (0 : ℝ) hpath
    have heq : (F ∘ fun r : ℝ ↦ ((0 : ℝ), Sol.toProd (ψ p) + r • w)) =
        fun r ↦ Sol.toProd (ψ p) + r • w := by
      funext r; simp [F, hΦ0, RiemannianIsometry.one_apply]
    rw [heq] at hcomp
    exact hcomp.unique hlin
  rw [h1, h2] at hvel_eq
  set V := deriv (fun t ↦ σ t p) 0
  have hVs : fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) p (1, 0) =
      tangentSpaceCastModel J (ψ p) (partialS ψ p.1 p.2) := by
    rw [tangentSpaceCastModel_partialS]
    have hpath : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      hasDerivAt_prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)
    have hcomp := hψ_diff.hasFDerivAt.comp_hasDerivAt p.1 hpath
    exact hcomp.deriv.symm
  have hVt : fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) p (0, 1) =
      tangentSpaceCastModel J (ψ p) (partialT ψ p.1 p.2) := by
    rw [tangentSpaceCastModel_partialT]
    have hpath : HasDerivAt (fun t : ℝ ↦ (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      hasDerivAt_prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
    have hcomp := hψ_diff.hasFDerivAt.comp_hasDerivAt p.2 hpath
    exact hcomp.deriv.symm
  have hV_decomp : V = V.1 • ((1 : ℝ), (0 : ℝ)) + V.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hdψV : fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) p V =
      tangentSpaceCastModel J (ψ p)
        (V.1 • partialS ψ p.1 p.2 + V.2 • partialT ψ p.1 p.2) := by
    conv_lhs => rw [hV_decomp]
    rw [map_add, map_smul, map_smul, hVs, hVt, map_add, map_smul, map_smul]
  rw [hdψV] at hvel_eq
  have hvec : (-K p) • unitNormal ψ p.1 p.2 =
      X (ψ p) + (V.1 • partialS ψ p.1 p.2 + V.2 • partialT ψ p.1 p.2) := by
    apply (tangentSpaceCastModel J (ψ p)).injective
    rw [map_add]
    exact hvel_eq
  have hdot := congrArg (fun v ↦ inner ℝ (unitNormal ψ p.1 p.2) v) hvec
  rw [real_inner_smul_right, inner_unitNormal_self ψ p.1 p.2 hW, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, unitNormal_orth_partialS,
    unitNormal_orth_partialT] at hdot
  linarith

/-- **Proposition 3.2** (converse direction): If `K(q) = -⟨N(q), X(ψ(q))⟩` holds along the
reparametrized point `q = σ(t, p)`, and the tangential reparametrization `σ` cancels the
tangential component of `X` (`dψ(∂σ/∂t) = -X + ⟨N, X⟩ N`), then the isometry flow
`Ψ_flow(t, p) = Φ_t(ψ(σ(t, p)))` satisfies the Gauss curvature flow equation
`∂Ψ_flow/∂t = -K(σ(t, p)) (dΦ_t)(N(σ(t, p)))`. -/
theorem prop_solitonEq_implies_gcf_soliton
    {ψ : ℝ × ℝ → Sol} {K : ℝ × ℝ → ℝ}
    {Φ : ℝ → Isom J Sol} {X : (p : Sol) → TangentSpace J p}
    {σ : ℝ → ℝ × ℝ → ℝ × ℝ} {t₀ : ℝ} {p : ℝ × ℝ}
    (hΦ_add : ∀ s t : ℝ, Φ (s + t) = Φ s * Φ t)
    (hΦ_gen : ∀ q : Sol, HasDerivAt (fun h : ℝ ↦ Sol.toProd (Φ h q))
      (tangentSpaceCastModel J q (X q)) 0)
    (hσ_diff : DifferentiableAt ℝ (fun t ↦ σ t p) t₀)
    (hψ_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) (σ t₀ p))
    (hΦ_diff : DifferentiableAt ℝ (fun r : ℝ × P ↦ Sol.toProd (Φ r.1 (Sol.toProd.symm r.2)))
      (0, Sol.toProd (ψ (σ t₀ p))))
    (hsol : K (σ t₀ p) = -inner ℝ (unitNormal ψ (σ t₀ p).1 (σ t₀ p).2) (X (ψ (σ t₀ p))))
    (htang : fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) (σ t₀ p) (deriv (fun t ↦ σ t p) t₀) =
      tangentSpaceCastModel J (ψ (σ t₀ p))
        (-X (ψ (σ t₀ p)) +
          inner ℝ (unitNormal ψ (σ t₀ p).1 (σ t₀ p).2) (X (ψ (σ t₀ p))) •
            unitNormal ψ (σ t₀ p).1 (σ t₀ p).2)) :
    HasDerivAt (fun t ↦ Sol.toProd (Φ t (ψ (σ t p))))
      (tangentSpaceCastModel J (Φ t₀ (ψ (σ t₀ p)))
        ((-K (σ t₀ p)) •
          mfderiv J J (Φ t₀) (ψ (σ t₀ p)) (unitNormal ψ (σ t₀ p).1 (σ t₀ p).2))) t₀ := by
  set q₀ := σ t₀ p
  set x₀ := ψ q₀
  set F : ℝ × P → P := fun r ↦ Sol.toProd (Φ r.1 (Sol.toProd.symm r.2))
  have hfactor : (fun t ↦ Sol.toProd (Φ t (ψ (σ t p)))) =
      ((Sol.toProd ∘ Φ t₀) ∘ Sol.toProd.symm) ∘ (fun t ↦ F (t - t₀, Sol.toProd (ψ (σ t p)))) := by
    funext t
    simp only [Function.comp_apply, F, Equiv.symm_apply_apply]
    have hadd : Φ t = Φ t₀ * Φ (t - t₀) := by rw [← hΦ_add, add_sub_cancel]
    rw [hadd, RiemannianIsometry.mul_apply]
  have hγ : HasDerivAt (fun t ↦ Sol.toProd (ψ (σ t p)))
      (fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) q₀ (deriv (fun t ↦ σ t p) t₀)) t₀ := by
    simpa [Function.comp_def] using hψ_diff.hasFDerivAt.comp_hasDerivAt t₀ hσ_diff.hasDerivAt
  have hpair : HasDerivAt (fun t : ℝ ↦ (t - t₀, Sol.toProd (ψ (σ t p))))
      ((1 : ℝ), fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) q₀ (deriv (fun t ↦ σ t p) t₀)) t₀ :=
    hasDerivAt_prodMk ((hasDerivAt_id' t₀).sub_const t₀) hγ
  have hΦ_at : HasFDerivAt F (fderiv ℝ F (0, Sol.toProd x₀))
      (t₀ - t₀, Sol.toProd (ψ (σ t₀ p))) := by
    simpa [sub_self, q₀, x₀] using hΦ_diff.hasFDerivAt
  have hF_t0 : HasDerivAt (fun t ↦ F (t - t₀, Sol.toProd (ψ (σ t p))))
      (fderiv ℝ F (0, Sol.toProd x₀)
        (1, fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) q₀ (deriv (fun t ↦ σ t p) t₀))) t₀ := by
    simpa [Function.comp_def] using hΦ_at.comp_hasDerivAt t₀ hpair
  have hΦ0 : Φ 0 = 1 := by
    have h := hΦ_add 0 0
    rw [add_zero] at h
    exact mul_left_cancel (a := Φ 0) (by rw [mul_one]; exact h.symm)
  have h1 : fderiv ℝ F (0, Sol.toProd x₀) (1, 0) = tangentSpaceCastModel J x₀ (X x₀) := by
    have hpath : HasDerivAt (fun r : ℝ ↦ (r, Sol.toProd x₀)) ((1 : ℝ), (0 : P)) 0 :=
      hasDerivAt_prodMk (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) _)
    have hcomp := hΦ_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
    have heq : (F ∘ fun r : ℝ ↦ (r, Sol.toProd x₀)) = fun r ↦ Sol.toProd (Φ r x₀) := by
      funext r; simp [F]
    rw [heq] at hcomp
    exact hcomp.unique (hΦ_gen x₀)
  have h2 : ∀ w : P, fderiv ℝ F (0, Sol.toProd x₀) (0, w) = w := by
    intro w
    have hlin : HasDerivAt (fun r : ℝ ↦ Sol.toProd x₀ + r • w) w 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (Sol.toProd x₀)
    have hpath : HasDerivAt (fun r : ℝ ↦ ((0 : ℝ), Sol.toProd x₀ + r • w)) ((0 : ℝ), w) 0 :=
      hasDerivAt_prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hlin
    have hΦ_at0 : HasFDerivAt F (fderiv ℝ F (0, Sol.toProd x₀))
        ((0 : ℝ), Sol.toProd x₀ + (0 : ℝ) • w) := by
      simpa using hΦ_diff.hasFDerivAt
    have hcomp := hΦ_at0.comp_hasDerivAt (0 : ℝ) hpath
    have heq : (F ∘ fun r : ℝ ↦ ((0 : ℝ), Sol.toProd x₀ + r • w)) =
        fun r ↦ Sol.toProd x₀ + r • w := by
      funext r; simp [F, hΦ0, RiemannianIsometry.one_apply]
    rw [heq] at hcomp
    exact hcomp.unique hlin
  have hsplit : ((1 : ℝ), fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) q₀
        (deriv (fun t ↦ σ t p) t₀)) =
      ((1 : ℝ), (0 : P)) +
      ((0 : ℝ), fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) q₀ (deriv (fun t ↦ σ t p) t₀)) := by
    ext <;> simp
  have hinner_vel : fderiv ℝ F (0, Sol.toProd x₀)
      (1, fderiv ℝ (fun q : ℝ × ℝ ↦ Sol.toProd (ψ q)) q₀ (deriv (fun t ↦ σ t p) t₀)) =
      tangentSpaceCastModel J x₀ ((-K q₀) • unitNormal ψ q₀.1 q₀.2) := by
    rw [hsplit, map_add, h1, h2, htang, ← map_add, add_neg_cancel_left, hsol, neg_neg]
  rw [hinner_vel] at hF_t0
  have hF0_val : F (t₀ - t₀, Sol.toProd (ψ (σ t₀ p))) = Sol.toProd x₀ := by
    simp [F, hΦ0, RiemannianIsometry.one_apply, q₀, x₀]
  have houter : HasFDerivAt ((Sol.toProd ∘ Φ t₀) ∘ Sol.toProd.symm)
      (fderiv ℝ ((Sol.toProd ∘ Φ t₀) ∘ Sol.toProd.symm) (Sol.toProd x₀))
      (F (t₀ - t₀, Sol.toProd (ψ (σ t₀ p)))) := by
    rw [hF0_val]
    exact ((Sol.contDiff_toProd_isometry (Φ t₀)).differentiable (by simp)
      (Sol.toProd x₀)).hasFDerivAt
  have hcomp := houter.comp_hasDerivAt t₀ hF_t0
  rw [Sol.fderiv_toProd_isometry_apply, map_smul] at hcomp
  simpa only [← hfactor, map_smul] using hcomp

/-! ### Lemma 3.3 & Theorem 3.4 -/

/-- **Lemma 3.3 (1)** (Eq. (14)): Inner products `⟨N, F_k⟩` on an `F₁`-invariant surface
under arc-length parametrization Eq. (8). -/
theorem lemma_inner_normal_f1_inv {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ) {s : ℝ} (hs : s ∈ I) (t : ℝ) :
    inner ℝ (unitNormal (psiF1 y z) s t) (F₁ (psiF1 y z (s, t))) = 0 ∧
      inner ℝ (unitNormal (psiF1 y z) s t) (F₂ (psiF1 y z (s, t))) = sin (θ s) * exp (-z s) ∧
      inner ℝ (unitNormal (psiF1 y z) s t) (F₃ (psiF1 y z (s, t))) =
        y s * sin (θ s) * exp (-z s) - cos (θ s) := by
  have hN := unitNormal_psiF1_arclength h hs t
  have hN_frame : toFrameCoords (psiF1 y z (s, t)) (unitNormal (psiF1 y z) s t) =
      (0, sin (θ s), -cos (θ s)) := by
    rw [hN, toFrameCoords_apply, map_add, map_smul, map_smul, tangentSpaceCastModel_E₂,
      tangentSpaceCastModel_E₃]
    simp only [psiF1_apply, Sol.z_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero,
      add_zero, zero_add, mul_one]
    have hc : exp (-z s) * exp (z s) = 1 := by rw [← exp_add]; simp
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    linear_combination sin (θ s) * hc
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_eq_frameCoords, hN_frame, toFrameCoords_apply, tangentSpaceCastModel_F₁]
    simp
  · rw [inner_eq_frameCoords, hN_frame, toFrameCoords_apply, tangentSpaceCastModel_F₂]
    simp only [psiF1_apply, Sol.z_mk, mul_zero, add_zero, zero_add, mul_one]
  · rw [inner_eq_frameCoords, hN_frame, toFrameCoords_apply, tangentSpaceCastModel_F₃]
    simp only [psiF1_apply, Sol.x_mk, Sol.y_mk, Sol.z_mk, zero_mul, zero_add, mul_one]
    ring

/-- **Lemma 3.3 (2)** (Eq. (15)): Inner products `⟨N, F_k⟩` on an `F₃`-invariant surface
under arc-length parametrization Eq. (10), where `u = x sin θ + y cos θ`. -/
theorem lemma_inner_normal_f3_inv {I : Set ℝ} {x y θ : ℝ → ℝ}
    (h : IsF3ArcLengthOn I x y θ) {s : ℝ} (hs : s ∈ I) (t : ℝ) :
    let u := x s * sin (θ s) + y s * cos (θ s)
    inner ℝ (unitNormal (psiF3 x y) s t) (F₁ (psiF3 x y (s, t))) =
      sin (θ s) / Real.sqrt (1 + u ^ 2) * exp t ∧
      inner ℝ (unitNormal (psiF3 x y) s t) (F₂ (psiF3 x y (s, t))) =
        -(cos (θ s) / Real.sqrt (1 + u ^ 2)) * exp (-t) ∧
      inner ℝ (unitNormal (psiF3 x y) s t) (F₃ (psiF3 x y (s, t))) = 0 := by
  intro u
  obtain ⟨_, hx, hy, _⟩ := h
  have hxs := hx s hs
  have hys := hy s hs
  have hrad : deriv x s ^ 2 + deriv y s ^ 2 + (x s * deriv y s + y s * deriv x s) ^ 2 =
      1 + u ^ 2 := by
    rw [hxs.deriv, hys.deriv]
    linear_combination sin_sq_add_cos_sq (θ s)
  have hN_frame : toFrameCoords (psiF3 x y (s, t)) (unitNormal (psiF3 x y) s t) =
      ((Real.sqrt (1 + u ^ 2))⁻¹ * sin (θ s),
        (Real.sqrt (1 + u ^ 2))⁻¹ * (-cos (θ s)),
        (Real.sqrt (1 + u ^ 2))⁻¹ * u) := by
    simpa [hrad, hxs.deriv, hys.deriv, u] using
      toFrameCoords_unitNormal_psiF3 hxs.differentiableAt hys.differentiableAt t
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_eq_frameCoords, hN_frame, toFrameCoords_apply, tangentSpaceCastModel_F₁]
    simp only [psiF3_apply, Sol.z_mk, mul_one, mul_zero, add_zero]
    ring
  · rw [inner_eq_frameCoords, hN_frame, toFrameCoords_apply, tangentSpaceCastModel_F₂]
    simp only [psiF3_apply, Sol.z_mk, mul_one, mul_zero, add_zero, zero_add]
    ring
  · rw [inner_eq_frameCoords, hN_frame, toFrameCoords_apply, tangentSpaceCastModel_F₃]
    simp only [psiF3_apply, Sol.x_mk, Sol.y_mk, Sol.z_mk]
    have hc1 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have hc2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
    linear_combination
      -(Real.sqrt (1 + u ^ 2))⁻¹ * sin (θ s) * x s * hc1 -
      (Real.sqrt (1 + u ^ 2))⁻¹ * cos (θ s) * y s * hc2

/-- **Theorem 3.4** (`k = 1`): An `F₁`-invariant surface is an `F₁`-soliton
(for any Gauss curvature `K`, extrinsic or intrinsic) iff it is flat (`K = 0`). -/
theorem thm_f1_inv_f1_soliton_iff_flat {y z : ℝ → ℝ} {U : Set (ℝ × ℝ)} {K : ℝ × ℝ → ℝ} :
    IsSolitonFor K (psiF1 y z) F₁ U ↔ ∀ p ∈ U, K p = 0 := by
  rw [isSolitonFor_iff]
  refine forall₂_congr fun p _ ↦ ?_
  have hF1 : F₁ (psiF1 y z p) = partialT (psiF1 y z) p.1 p.2 := by
    apply (tangentSpaceCastModel J (psiF1 y z p)).injective
    rw [tangentSpaceCastModel_F₁, partialT_psiF1]
  rw [hF1, unitNormal_orth_partialT, neg_zero]

/-- **Theorem 3.4** (`k = 2`): An `F₂`-invariant surface is an `F₂`-soliton
(for any Gauss curvature `K`, extrinsic or intrinsic) iff it is flat (`K = 0`). -/
theorem thm_f2_inv_f2_soliton_iff_flat {x z : ℝ → ℝ} {U : Set (ℝ × ℝ)} {K : ℝ × ℝ → ℝ} :
    IsSolitonFor K (psiF2 x z) F₂ U ↔ ∀ p ∈ U, K p = 0 := by
  rw [isSolitonFor_iff]
  refine forall₂_congr fun p _ ↦ ?_
  have hF2 : F₂ (psiF2 x z p) = partialT (psiF2 x z) p.1 p.2 := by
    apply (tangentSpaceCastModel J (psiF2 x z p)).injective
    rw [tangentSpaceCastModel_F₂, tangentSpaceCastModel_partialT]
    have hfun : (fun τ ↦ Sol.toProd (psiF2 x z (p.1, τ))) = fun τ ↦ (x p.1, τ, z p.1) := by
      funext τ; simp
    rw [hfun]
    exact (deriv_prodMk_triple (hasDerivAt_const p.2 (x p.1)) (hasDerivAt_id' p.2)
      (hasDerivAt_const p.2 (z p.1))).symm
  rw [hF2, unitNormal_orth_partialT, neg_zero]

/-- **Theorem 3.4** (`k = 3`): An `F₃`-invariant surface is an `F₃`-soliton
(for any Gauss curvature `K`, extrinsic or intrinsic) iff it is flat (`K = 0`). -/
theorem thm_f3_inv_f3_soliton_iff_flat {x y : ℝ → ℝ} {U : Set (ℝ × ℝ)} {K : ℝ × ℝ → ℝ} :
    IsSolitonFor K (psiF3 x y) F₃ U ↔ ∀ p ∈ U, K p = 0 := by
  rw [isSolitonFor_iff]
  refine forall₂_congr fun p _ ↦ ?_
  have hF3 : F₃ (psiF3 x y p) = partialT (psiF3 x y) p.1 p.2 := by
    apply (tangentSpaceCastModel J (psiF3 x y p)).injective
    rcases p with ⟨s, t⟩
    rw [tangentSpaceCastModel_F₃, partialT_psiF3]
    simp [psiF3_apply]
  rw [hF3, unitNormal_orth_partialT, neg_zero]

/-! ### Table 1: Coordinate-plane invariant soliton examples -/

/-- **Table 1**: The horizontal plane `z = c` (parametrized as an `F₁`-invariant surface with
`θ ≡ 0`, `y(s) = s e^c`) is an intrinsic `F₂`-soliton. -/
theorem table1_horizontal_plane_intrinsic_f2 (c : ℝ) :
    IsIntrinsicSoliton (psiF1 (fun s ↦ s * exp c) (fun _ ↦ c)) F₂ univ := by
  have harc : IsF1ArcLengthOn univ (fun s ↦ s * exp c) (fun _ ↦ c) (fun _ ↦ 0) := by
    refine ⟨isOpen_univ, fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ differentiableAt_const _⟩
    · simpa [cos_zero, mul_comm] using (hasDerivAt_id' s).mul_const (exp c)
    · simpa [sin_zero] using hasDerivAt_const s c
  rw [isIntrinsicSoliton_iff]
  intro p _
  rw [(cor_f1_arclength_gaussCurvature harc (mem_univ p.1) p.2).2,
    (lemma_inner_normal_f1_inv harc (mem_univ p.1) p.2).2.1]
  simp

/-- **Table 1**: The horizontal plane `z = c` (parametrized as an `F₁`-invariant surface with
`θ ≡ π`, `y(s) = -s e^c`) is an extrinsic `F₃`-soliton. -/
theorem table1_horizontal_plane_extrinsic_f3 (c : ℝ) :
    IsExtrinsicSoliton (psiF1 (fun s ↦ -s * exp c) (fun _ ↦ c)) F₃ univ := by
  have harc : IsF1ArcLengthOn univ (fun s ↦ -s * exp c) (fun _ ↦ c) (fun _ ↦ Real.pi) := by
    refine ⟨isOpen_univ, fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ differentiableAt_const _⟩
    · simpa [cos_pi, mul_comm, neg_mul] using (hasDerivAt_id' s).neg.mul_const (exp c)
    · simpa [sin_pi] using hasDerivAt_const s c
  rw [isExtrinsicSoliton_iff]
  intro p _
  rw [(cor_f1_arclength_gaussCurvature harc (mem_univ p.1) p.2).1,
    (lemma_inner_normal_f1_inv harc (mem_univ p.1) p.2).2.2]
  simp

/-- **Table 1**: The vertical plane `y = 0` (parametrized as an `F₁`-invariant surface with
`θ ≡ π/2`, `z(s) = s`) is an extrinsic `F₃`-soliton. -/
theorem table1_vertical_y0_extrinsic_f3 :
    IsExtrinsicSoliton (psiF1 (fun _ ↦ 0) (fun s ↦ s)) F₃ univ := by
  have harc : IsF1ArcLengthOn univ (fun _ ↦ 0) (fun s ↦ s) (fun _ ↦ Real.pi / 2) := by
    refine ⟨isOpen_univ, fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ differentiableAt_const _⟩
    · simpa [cos_pi_div_two] using hasDerivAt_const s (0 : ℝ)
    · simpa [sin_pi_div_two] using hasDerivAt_id' s
  rw [isExtrinsicSoliton_iff]
  intro p _
  rw [(cor_f1_arclength_gaussCurvature harc (mem_univ p.1) p.2).1,
    (lemma_inner_normal_f1_inv harc (mem_univ p.1) p.2).2.2]
  simp

/-- **Table 1**: The vertical plane `y = 0` (parametrized as an `F₃`-invariant surface with
`x(s) = s`, `y(s) = 0`) is an extrinsic `F₁`-soliton. -/
theorem table1_vertical_y0_extrinsic_f1 :
    IsExtrinsicSoliton (psiF3 (fun s ↦ s) (fun _ ↦ 0)) F₁ univ := by
  have harc : IsF3ArcLengthOn univ (fun s ↦ s) (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨isOpen_univ, fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ differentiableAt_const _⟩
    · simpa [cos_zero] using hasDerivAt_id' s
    · simpa [sin_zero] using hasDerivAt_const s (0 : ℝ)
  rw [isExtrinsicSoliton_iff]
  intro p _
  obtain ⟨he, hf, hg, hKext, _⟩ := cor_f3_arclength_gaussCurvature harc (mem_univ p.1) p.2
  rw [hKext, he, hf, hg, (lemma_inner_normal_f3_inv harc (mem_univ p.1) p.2).1]
  simp

/-- **Table 1**: The vertical plane `x = 0` (parametrized as an `F₃`-invariant surface with
`x(s) = 0`, `y(s) = s`) is an extrinsic `F₂`-soliton. -/
theorem table1_vertical_x0_extrinsic_f2 :
    IsExtrinsicSoliton (psiF3 (fun _ ↦ 0) (fun s ↦ s)) F₂ univ := by
  have harc : IsF3ArcLengthOn univ (fun _ ↦ 0) (fun s ↦ s) (fun _ ↦ Real.pi / 2) := by
    refine ⟨isOpen_univ, fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ differentiableAt_const _⟩
    · simpa [cos_pi_div_two] using hasDerivAt_const s (0 : ℝ)
    · simpa [sin_pi_div_two] using hasDerivAt_id' s
  rw [isExtrinsicSoliton_iff]
  intro p _
  obtain ⟨he, hf, hg, hKext, _⟩ := cor_f3_arclength_gaussCurvature harc (mem_univ p.1) p.2
  rw [hKext, he, hf, hg, (lemma_inner_normal_f3_inv harc (mem_univ p.1) p.2).2.1]
  simp

end Papers.arxiv_2605_17097
