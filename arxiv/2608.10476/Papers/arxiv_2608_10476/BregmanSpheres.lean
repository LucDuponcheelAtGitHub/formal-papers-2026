module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Papers.arxiv_2608_10476.Defs
public import Papers.arxiv_2608_10476.ExoticExamples
public import Papers.arxiv_2608_10476.PolyhedralRegularization

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Bregman Spheres, Smooth Pin Deformations, and Normal Velocity

Formalization of the convex Bregman ball and sphere geometry (`main.tex:2834–2998`) and the
space-time hypersurface, ODE smooth pin-variation flow, and normal-velocity formula for Bregman
spheres (`prop:smoothvariationbregmanspheres-esoteric`, Parts (1)–(2), `main.tex:3070–3350`) of
`arXiv:2608.10476v1` under standard Lean axioms. Part (3) (infinitesimal Hessian-ellipsoid
asymptotics) and Corollary 5.8 (dual exceptional submanifolds) are proved in
`Papers.arxiv_2608_10476.BregmanAsymptotics`.

## Main declarations

- **Part 1 (`main.tex:2835–2872`, `3083–3090`)**: `bregmanBall`, `bregmanSphere`,
  `bregmanFn_nonneg`, `bregmanFn_eq_zero_iff`, `bregmanBall_zero`, `bregmanSphere_zero`,
  `image_bregmanFn_eq`, `strictConvexOn_bregmanFn`, `convex_bregmanBall`,
  `convex_bregmanBall_polyhedral`, `bregmanSphere_eq_frontier_bregmanBall`,
  `bregmanSphere_polyhedral_eq_frontier`, `isCompact_bregmanBall_polyhedral`,
  `isCompact_bregmanSphere_polyhedral`, `bregmanSphere_polyhedral_nonempty`,
  `isEmbeddedSubmanifold_bregmanSphere`, `isEmbeddedSubmanifold_bregmanSphere_polyhedral`.
- **Part 2 (`prop:smoothvariationbregmanspheres-esoteric`, Parts (1)–(2), `main.tex:3074–3350`)**:
  `isEmbeddedSubmanifold_bregmanSpaceTime`, `isEmbeddedSubmanifold_bregmanSpaceTime_polyhedral`,
  `deriv_bregmanFn_pin`, `smoothVariationBregmanSpheres_flow`, `bregmanUnitNormal`,
  `norm_bregmanUnitNormal`, `bregmanSphere_normalVelocity`,
  `bregmanSphere_normalVelocity_polyhedral`.

## Source correspondence

- `main.tex:2835–2872` (Bregman balls, spheres, and pinned-radius set characterization):
  `bregmanBall`, `bregmanSphere`, `bregmanBall_zero`, `bregmanSphere_eq_frontier_bregmanBall`,
  `image_bregmanFn_eq`.
- `main.tex:3074–3350` (`prop:smoothvariationbregmanspheres-esoteric` Parts (1)–(2),
  `eq:bregmanspherenormalvelocity-esoteric`, `eq:bregmanspherespatialgradient-esoteric`,
  `eq:bregmansphereparameterderivative-esoteric`): `isEmbeddedSubmanifold_bregmanSpaceTime`,
  `deriv_bregmanFn_pin`, `smoothVariationBregmanSpheres_flow`, `bregmanUnitNormal`,
  `norm_bregmanUnitNormal`, `bregmanSphere_normalVelocity`,
  `bregmanSphere_normalVelocity_polyhedral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_10476

open MeasureTheory Set Filter
open scoped ContDiff Manifold NNReal Pointwise RealInnerProductSpace Topology

/-! ### Shared regular zero-locus helper and polyhedral Bregman coercivity -/

section SharedHelpers

private lemma mfderiv_normed_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {cod : ℕ} (g : E → (Fin cod → ℝ)) (y : E) (w : TangentSpace 𝓘(ℝ, E) y) :
    NormedSpace.fromTangentSpace (g y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin cod → ℝ) g y w) =
      fderiv ℝ g y (NormedSpace.fromTangentSpace y w) := by
  rw [mfderiv_eq_fderiv]; rfl

private lemma isEmbeddedSubmanifold_zeroLocus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
    (hk : k + 1 = Module.finrank ℝ E) {r : ℕ∞ω} (hr : 1 ≤ r) {W : Set E} (hW : IsOpen W)
    {J : E → ℝ} (hJ : ContDiffOn ℝ r J W)
    (hreg : ∀ y ∈ {z ∈ W | J z = 0}, fderiv ℝ J y ≠ 0) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r k {z ∈ W | J z = 0} := by
  let M : Set E := {z ∈ W | J z = 0}
  let cod := Module.finrank ℝ E - k
  have hcod : cod = 1 := by omega
  let i₀ : Fin cod := ⟨0, by omega⟩
  let g : E → (Fin cod → ℝ) := fun z _ => J z
  have hg_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin cod → ℝ) r g W :=
    contMDiffOn_iff_contDiffOn.mpr (contDiffOn_pi.mpr fun _ => hJ)
  have hMW : M ∩ W = {z ∈ W | g z = 0} := by
    ext z; simp only [M, g, mem_inter_iff, mem_ofPred_eq, funext_iff, Pi.zero_apply]
    exact ⟨fun ⟨h, _⟩ => ⟨h.1, fun _ => h.2⟩, fun ⟨hzW, hgz⟩ => ⟨⟨hzW, hgz i₀⟩, hzW⟩⟩
  have hfd_eq : ∀ y ∈ W, fderiv ℝ g y = ContinuousLinearMap.pi fun _ : Fin cod => fderiv ℝ J y :=
    fun y hy => (hasFDerivAt_pi.mpr fun _ =>
      (((hJ.of_le hr).differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hy)).hasFDerivAt
        ).fderiv
  have hsurj : ∀ y ∈ M, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin cod → ℝ) g y) := by
    intro y hy w
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ J y v ≠ 0 := by
      by_contra h0; push Not at h0; exact hreg y hy (ContinuousLinearMap.ext h0)
    refine ⟨(NormedSpace.fromTangentSpace y).symm
        ((NormedSpace.fromTangentSpace (g y) w i₀ / fderiv ℝ J y v) • v),
      (NormedSpace.fromTangentSpace (g y)).injective ?_⟩
    rw [mfderiv_normed_apply, ContinuousLinearEquiv.apply_symm_apply, hfd_eq y hy.1]
    ext i; simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, Fin.ext (by omega : (i : ℕ) = ↑i₀)]
  exact Manifold.isEmbeddedSubmanifold_of_local_submersion hr (by omega) fun y hy =>
    ⟨W, g, hW, hy.1, hg_cd, hMW, hsurj y hy⟩

private lemma inner_le_seminorm_of_mem_polarPolytope {d : ℕ} {ρ : Seminorm ℝ (Euc d)}
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ξ : Euc d}
    (hξ : ξ ∈ (polarPolytope ρ hpoly : Set (Euc d))) (x : Euc d) :
    ⟪ξ, x⟫ ≤ ρ x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < ρ x := lt_of_le_of_ne (apply_nonneg ρ x)
      fun h => hx (polyhedralUnitBall_definite hpoly h.symm)
    have hmem : (ρ x)⁻¹ • x ∈ polyhedralUnitBall ρ := by
      rw [mem_polyhedralUnitBall_iff, map_smul_eq_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle := mem_polarPolytope_iff.mp hξ ((ρ x)⁻¹ • x) hmem
    rw [real_inner_smul_left, real_inner_comm] at hle
    exact ((inv_mul_le_iff₀ hpos).mp hle).trans_eq (mul_one _)

private lemma uniform_coercive_bregmanFn_polyhedral_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Seminorm ℝ E) {P : Set E} (hP : ∀ ξ ∈ P, ∀ x : E, ⟪ξ, x⟫ ≤ ρ x)
    {g : E → E} (hg_cont : Continuous g) (hg_int : ∀ α : E, g α ∈ interior P)
    {K : Set E} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ α ∈ K, ∀ x : E, c * ‖x‖ ≤ ρ x - ⟪g α, x⟫ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ h => False.elim h⟩
  have hball : ∀ α : K, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (g α.1) δ ⊆ P := fun α => by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp isOpen_interior (g α.1) (hg_int α.1)
    exact ⟨δ, hδ, hb.trans interior_subset⟩
  obtain ⟨δ, hδ⟩ := Classical.axiomOfChoice hball
  have hcov : K ⊆ ⋃ α : K, g ⁻¹' Metric.ball (g α.1) (δ α / 2) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hδ ⟨x, hx⟩).1)⟩
  obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover
    (fun α : K => g ⁻¹' Metric.ball (g α.1) (δ α / 2))
    (fun α => Metric.isOpen_ball.preimage hg_cont) hcov
  have hSne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨α, hαS, -⟩ := mem_iUnion₂.mp (hS_cov hx₀)
    exact ⟨α, hαS⟩
  let m : ℝ := S.inf' hSne fun α => δ α
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hSne).mpr fun α _ => (hδ α).1
  let c : ℝ := m / 8
  have hc_pos : 0 < c := div_pos hm_pos (by norm_num)
  refine ⟨c, hc_pos, fun α hα x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨α₀, hα₀S, hdist⟩ := mem_iUnion₂.mp (hS_cov hα)
    have hc_le : 2 * c < δ α₀ / 2 := by
      have hinf : m ≤ δ α₀ := Finset.inf'_le _ hα₀S
      have h2c : 2 * c = m / 4 := by change 2 * (m / 8) = m / 4; ring
      linarith
    let w : E := g α + (c * ‖x‖⁻¹) • x
    have hw_mem : w ∈ P := by
      refine (hδ α₀).2 (Metric.mem_ball.mpr ?_)
      have hdw : dist w (g α) = c := by
        rw [dist_eq_norm, show w - g α = (c * ‖x‖⁻¹) • x by dsimp only [w]; abel, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hc_pos.le (inv_nonneg.mpr (norm_nonneg x))),
          mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]
      have hd_lt := Metric.mem_ball.mp hdist
      calc dist w (g α₀.1)
          ≤ dist w (g α) + dist (g α) (g α₀.1) := dist_triangle _ _ _
        _ < 2 * c + δ α₀ / 2 := by linarith
        _ < δ α₀ := by linarith
    have hle := hP w hw_mem x
    have hwx : ⟪w, x⟫ = ⟪g α, x⟫ + c * ‖x‖ := by
      rw [show w = g α + (c * ‖x‖⁻¹) • x from rfl, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, sq, mul_assoc, ← mul_assoc ‖x‖⁻¹,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]
    linarith

private lemma uniform_coercive_bregmanFn_polyhedral {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε)
    {K : Set (Euc d)} (hK : IsCompact K) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ α ∈ K, ∀ x : Euc d,
      c * ‖x‖ - C₀ ≤ bregmanFn (polyhedralLogSumExp (polarVertices ρ hpoly) ε) α x := by
  have hU : (polarVertices ρ hpoly).Nonempty := polarVertices_nonempty ρ hpoly
  have hg_cont : Continuous (gradient (polyhedralLogSumExp (polarVertices ρ hpoly) ε)) :=
    (gradient_polyhedralLogSumExp_contDiff hU hε.ne').continuous
  have hF_cont : Continuous (polyhedralLogSumExp (polarVertices ρ hpoly) ε) :=
    (polyhedralLogSumExp_contDiff hU ε).continuous
  obtain ⟨c, hc_pos, hgap⟩ := uniform_coercive_bregmanFn_polyhedral_aux ρ
    (fun _ hξ x => inner_le_seminorm_of_mem_polarPolytope hpoly hξ x) hg_cont
    (fun α => range_gradient_polyhedralLogSumExp_subset_interior ρ hpoly hε (mem_range_self α)) hK
  have hψ_cont : Continuous (fun α : Euc d =>
      ε * Real.log (polarVertices ρ hpoly).card +
        polyhedralLogSumExp (polarVertices ρ hpoly) ε α -
        ⟪gradient (polyhedralLogSumExp (polarVertices ρ hpoly) ε) α, α⟫) :=
    (continuous_const.add hF_cont).sub (Continuous.inner hg_cont continuous_id)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hψ_cont.continuousOn
  refine ⟨c, C₀, hc_pos, fun α hα x => ?_⟩
  have hlo := (polyhedralLogSumExp_bounds hpoly hε x).1
  have hψ_le := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC₀ α hα)
  rw [bregmanFn_def, inner_sub_right]
  linarith [hgap α hα x]

end SharedHelpers

/-! ### Part 1: Bregman Balls and Bregman Spheres -/

section BregmanBallsAndSpheres

/-- The closed **Bregman ball** `{x : Euc d | bregmanFn F α x ≤ t}` centered at pin `α` of
Bregman radius `t` (`main.tex:2838–2843`). -/
def bregmanBall {d : ℕ} (F : Euc d → ℝ) (α : Euc d) (t : ℝ) : Set (Euc d) :=
  {x : Euc d | bregmanFn F α x ≤ t}

/-- Definitional unfolding of `bregmanBall`. -/
theorem bregmanBall_def {d : ℕ} (F : Euc d → ℝ) (α : Euc d) (t : ℝ) :
    bregmanBall F α t = {x : Euc d | bregmanFn F α x ≤ t} := by rfl

/-- Membership characterization for `bregmanBall`. -/
@[simp, grind =]
theorem mem_bregmanBall_iff {d : ℕ} {F : Euc d → ℝ} {α : Euc d} {t : ℝ} {x : Euc d} :
    x ∈ bregmanBall F α t ↔ bregmanFn F α x ≤ t := by rfl

/-- The **Bregman sphere** `{x : Euc d | bregmanFn F α x = t}` centered at pin `α` of Bregman
radius `t` (`main.tex:2847–2852`, `3083–3090`). -/
def bregmanSphere {d : ℕ} (F : Euc d → ℝ) (α : Euc d) (t : ℝ) : Set (Euc d) :=
  {x : Euc d | bregmanFn F α x = t}

/-- Definitional unfolding of `bregmanSphere`. -/
theorem bregmanSphere_def {d : ℕ} (F : Euc d → ℝ) (α : Euc d) (t : ℝ) :
    bregmanSphere F α t = {x : Euc d | bregmanFn F α x = t} := by rfl

/-- Membership characterization for `bregmanSphere`. -/
@[simp, grind =]
theorem mem_bregmanSphere_iff {d : ℕ} {F : Euc d → ℝ} {α : Euc d} {t : ℝ} {x : Euc d} :
    x ∈ bregmanSphere F α t ↔ bregmanFn F α x = t := by rfl

/-- Nested monotonicity of Bregman balls in the radius `t` (`main.tex:2855`). -/
theorem bregmanBall_mono {d : ℕ} (F : Euc d → ℝ) (α : Euc d) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    bregmanBall F α t₁ ⊆ bregmanBall F α t₂ := fun _ hx => le_trans (mem_bregmanBall_iff.mp hx) ht

/-- Nonnegativity of `bregmanFn F α` for any $C^2$ potential with positive-definite Hessian. -/
theorem bregmanFn_nonneg {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v) (α x : Euc d) :
    0 ≤ bregmanFn F α x := by
  by_cases hx : x = α
  · subst hx; simp
  · exact (bregmanFn_pos_of_ne hF hF_pd hx).le

/-- `bregmanFn F α x = 0 ↔ x = α` for any $C^2$ potential with positive-definite Hessian. -/
theorem bregmanFn_eq_zero_iff {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v) {α x : Euc d} :
    bregmanFn F α x = 0 ↔ x = α := by
  refine ⟨fun h => ?_, fun h => by subst h; exact bregmanFn_self F x⟩
  by_contra hne
  exact (bregmanFn_pos_of_ne hF hF_pd hne).ne' h

/-- Degenerate zero-radius Bregman ball `bregmanBall F α 0 = {α}` (`main.tex:2858`). -/
theorem bregmanBall_zero {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v) (α : Euc d) :
    bregmanBall F α 0 = {α} := by
  ext x
  rw [mem_bregmanBall_iff, mem_singleton_iff, ← bregmanFn_eq_zero_iff hF hF_pd]
  exact ⟨fun h => le_antisymm h (bregmanFn_nonneg hF hF_pd α x), fun h => h.le⟩

/-- Specialization of `bregmanBall_zero` to `polyhedralLogSumExp (polarVertices ρ hpoly) ε`. -/
theorem bregmanBall_polyhedral_zero {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε) (α : Euc d) :
    bregmanBall (polyhedralLogSumExp (polarVertices ρ hpoly) ε) α 0 = {α} :=
  bregmanBall_zero
    ((polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) ε).of_le (by simp))
    (hessian_polyhedralLogSumExp_pos (polarVertices_nonempty ρ hpoly)
      (affineSpan_polarVertices_eq_top ρ hpoly) hε) α

/-- Zero-radius Bregman sphere `bregmanSphere F α 0 = {α}`. -/
theorem bregmanSphere_zero {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v) (α : Euc d) :
    bregmanSphere F α 0 = {α} := by
  ext x; simp [bregmanFn_eq_zero_iff hF hF_pd]

/-- **Pinned-Radius Image Characterization (`main.tex:2866–2872`)**: the image of `E` under
`bregmanFn F α` equals the set of radii `t ≥ 0` whose Bregman sphere meets `E`. -/
theorem image_bregmanFn_eq {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    (α : Euc d) (E : Set (Euc d)) :
    bregmanFn F α '' E = {t : ℝ | 0 ≤ t ∧ (E ∩ bregmanSphere F α t).Nonempty} := by
  ext t
  simp only [mem_image, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_bregmanSphere_iff]
  exact ⟨fun ⟨x, hxE, hxt⟩ => ⟨hxt ▸ bregmanFn_nonneg hF hF_pd α x, x, hxE, hxt⟩,
    fun ⟨_, x, hxE, hxt⟩ => ⟨x, hxE, hxt⟩⟩

/-- Specialization of `image_bregmanFn_eq` to `polyhedralLogSumExp (polarVertices ρ hpoly) ε`. -/
theorem image_bregmanFn_polyhedral_eq {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε)
    (α : Euc d) (E : Set (Euc d)) :
    let F := polyhedralLogSumExp (polarVertices ρ hpoly) ε
    bregmanFn F α '' E = {t : ℝ | 0 ≤ t ∧ (E ∩ bregmanSphere F α t).Nonempty} :=
  image_bregmanFn_eq
    ((polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) ε).of_le (by simp))
    (hessian_polyhedralLogSumExp_pos (polarVertices_nonempty ρ hpoly)
      (affineSpan_polarVertices_eq_top ρ hpoly) hε) α E

/-- Strict convexity of `bregmanFn F α` when `F` is $C^2$ with positive-definite Hessian. -/
theorem strictConvexOn_bregmanFn {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v) (α : Euc d) :
    StrictConvexOn ℝ Set.univ (bregmanFn F α) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  let v := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  let ψ : ℝ → ℝ := fun s => bregmanFn F α (x + s • v)
  have hB_cd : ContDiff ℝ 2 (bregmanFn F α) := bregmanFn_contDiff hF α
  have hψ_cd : ContDiff ℝ 2 ψ := hB_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hfderiv_cd : ContDiff ℝ 1 (fderiv ℝ F) := by
    rw [← contDiffOn_univ] at hF ⊢
    exact hF.fderiv_of_isOpen isOpen_univ (by norm_num)
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ F) := hfderiv_cd.differentiable one_ne_zero
  have hderiv_ψ : ∀ s : ℝ, deriv ψ s = fderiv ℝ F (x + s • v) v - ⟪gradient F α, v⟫ := fun s => by
    have hl : HasDerivAt (fun u : ℝ => x + u • v) v s := by
      simpa using (hasDerivAt_id s |>.smul_const v).const_add x
    have h1 : HasDerivAt (fun u : ℝ => F (x + u • v) - F α) (fderiv ℝ F (x + s • v) v) s :=
      ((hF_diff (x + s • v)).hasFDerivAt.comp_hasDerivAt s hl).sub_const _
    have h2 : HasDerivAt (fun u : ℝ => ⟪gradient F α, x + u • v - α⟫) ⟪gradient F α, v⟫ s := by
      simpa using HasDerivAt.inner ℝ (hasDerivAt_const s (gradient F α)) (hl.sub_const α)
    exact (h1.sub h2).deriv
  have hderiv2_pos : ∀ s : ℝ, 0 < (deriv^[2] ψ) s := fun s => by
    rw [Function.iterate_succ_apply', Function.iterate_one, funext hderiv_ψ]
    let g : Euc d → ℝ := fun z => fderiv ℝ F z v
    have hg_at : HasFDerivAt g
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) (x + s • v)))
        (x + s • v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp _ (hfderiv_diff _).hasFDerivAt
    have hl : HasDerivAt (fun u : ℝ => x + u • v) v s := by
      simpa using (hasDerivAt_id s |>.smul_const v).const_add x
    have hsub : HasDerivAt (fun u : ℝ => fderiv ℝ F (x + u • v) v - ⟪gradient F α, v⟫)
        (fderiv ℝ (fderiv ℝ F) (x + s • v) v v) s :=
      (hg_at.comp_hasDerivAt s hl).sub_const _
    rw [hsub.deriv]
    exact hF_pd (x + s • v) v hv
  have hsc := strictConvexOn_of_deriv2_pos' (convex_Icc (0 : ℝ) 1)
    hψ_cd.continuous.continuousOn fun s _ => hderiv2_pos s
  have hineq := hsc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one
    ha hb hab
  have hpt : a • x + b • y = x + b • v := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq, sub_smul, one_smul]; simp [v, smul_sub]; abel
  have hxv : x + v = y := add_sub_cancel x y
  simpa [ψ, hpt, hxv, smul_eq_mul] using hineq

/-- Convexity of `bregmanBall F α t` for any $C^2$ potential with positive-definite Hessian. -/
theorem convex_bregmanBall {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v) (α : Euc d) (t : ℝ) :
    Convex ℝ (bregmanBall F α t) := by
  simpa [bregmanBall_def] using (strictConvexOn_bregmanFn hF hF_pd α).convexOn.convex_le t

/-- Convexity of `bregmanBall` for `polyhedralLogSumExp (polarVertices ρ hpoly) ε`. -/
theorem convex_bregmanBall_polyhedral {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε)
    (α : Euc d) (t : ℝ) :
    Convex ℝ (bregmanBall (polyhedralLogSumExp (polarVertices ρ hpoly) ε) α t) :=
  convex_bregmanBall
    ((polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) ε).of_le (by simp))
    (hessian_polyhedralLogSumExp_pos (polarVertices_nonempty ρ hpoly)
      (affineSpan_polarVertices_eq_top ρ hpoly) hε) α t

/-- **Boundary Identity (`main.tex:2852`)**: for `0 < t`, the Bregman sphere equals the topological
frontier of the Bregman ball (`bregmanSphere F α t = frontier (bregmanBall F α t)`). -/
theorem bregmanSphere_eq_frontier_bregmanBall {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v) (α : Euc d)
    {t : ℝ} (ht : 0 < t) :
    bregmanSphere F α t = frontier (bregmanBall F α t) := by
  have hB_cont : Continuous (bregmanFn F α) := (bregmanFn_contDiff hF α).continuous
  have hconv : ConvexOn ℝ Set.univ (bregmanFn F α) := (strictConvexOn_bregmanFn hF hF_pd α).convexOn
  have hcl : closure (bregmanBall F α t) = bregmanBall F α t := by
    rw [bregmanBall_def]
    exact (isClosed_le hB_cont continuous_const).closure_eq
  have hint : interior (bregmanBall F α t) = {x : Euc d | bregmanFn F α x < t} := by
    refine Subset.antisymm (fun x hx => lt_of_le_of_ne
        (mem_bregmanBall_iff.mp (interior_subset hx)) fun heq => ?_)
      (interior_maximal (fun _ hx => mem_bregmanBall_iff.mpr (le_of_lt hx))
        (isOpen_lt hB_cont continuous_const))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let r : ℝ := δ / (2 * (‖x - α‖ + 1))
    have hr_pos : 0 < r := div_pos hδ (by positivity)
    let y : Euc d := α + (1 + r) • (x - α)
    have hy_mem : y ∈ bregmanBall F α t := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = r • (x - α) by simp [y, add_smul]; abel,
        norm_smul, Real.norm_of_nonneg hr_pos.le, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity : 0 < 2 * (‖x - α‖ + 1))]
      nlinarith [norm_nonneg (x - α)]))
    have hx_comb : (1 / (1 + r)) • y + (r / (1 + r)) • α = x := by
      simp only [y, smul_add, smul_smul]
      have h1r : 1 + r ≠ 0 := by positivity
      have hmul : 1 / (1 + r) * (1 + r) = 1 := one_div_mul_cancel h1r
      rw [hmul, one_smul]
      calc (1 / (1 + r)) • α + (x - α) + (r / (1 + r)) • α
          = ((1 / (1 + r)) + (r / (1 + r))) • α + (x - α) := by rw [add_smul]; abel
        _ = (1 : ℝ) • α + (x - α) := by rw [← add_div, div_self h1r]
        _ = x := by simp
    have hle := @hconv.2 y trivial α trivial (1 / (1 + r)) (r / (1 + r))
      (by positivity) (by positivity) (by rw [← add_div, div_self (by positivity)])
    rw [hx_comb, heq, bregmanFn_self, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hle
    have hlt : t * (1 + r) ≤ bregmanFn F α y := by
      rwa [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hle
    linarith [mem_bregmanBall_iff.mp hy_mem, mul_pos ht hr_pos]
  rw [frontier, hcl, hint]
  ext x
  simp only [mem_bregmanSphere_iff, Set.mem_sdiff, mem_bregmanBall_iff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩

/-- Specialization of `bregmanSphere_eq_frontier_bregmanBall` to `polyhedralLogSumExp`. -/
theorem bregmanSphere_polyhedral_eq_frontier {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε) (α : Euc d)
    {t : ℝ} (ht : 0 < t) :
    let F := polyhedralLogSumExp (polarVertices ρ hpoly) ε
    bregmanSphere F α t = frontier (bregmanBall F α t) :=
  bregmanSphere_eq_frontier_bregmanBall
    ((polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) ε).of_le (by simp))
    (hessian_polyhedralLogSumExp_pos (polarVertices_nonempty ρ hpoly)
      (affineSpan_polarVertices_eq_top ρ hpoly) hε) α ht

/-- Compactness of `bregmanBall` for `polyhedralLogSumExp (polarVertices ρ hpoly) ε` (`0 < ε`). -/
theorem isCompact_bregmanBall_polyhedral {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε)
    (α : Euc d) (t : ℝ) :
    IsCompact (bregmanBall (polyhedralLogSumExp (polarVertices ρ hpoly) ε) α t) := by
  obtain ⟨c, C₀, hc, hcoerc⟩ :=
    uniform_coercive_bregmanFn_polyhedral ρ hpoly hε (isCompact_singleton (x := α))
  have hcl : IsClosed (bregmanBall (polyhedralLogSumExp (polarVertices ρ hpoly) ε) α t) := by
    rw [bregmanBall_def]
    exact isClosed_le ((bregmanFn_contDiff
      ((polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) ε).of_le (by simp))
      α).continuous) continuous_const
  refine (isCompact_closedBall (0 : Euc d) ((t + C₀) / c)).of_isClosed_subset hcl fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm]
  linarith [hcoerc α (mem_singleton α) x, mem_bregmanBall_iff.mp hx]

/-- Compactness of `bregmanSphere` for `polyhedralLogSumExp (polarVertices ρ hpoly) ε` (`0 < ε`). -/
theorem isCompact_bregmanSphere_polyhedral {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε)
    (α : Euc d) (t : ℝ) :
    IsCompact (bregmanSphere (polyhedralLogSumExp (polarVertices ρ hpoly) ε) α t) := by
  have hcl : IsClosed (bregmanSphere (polyhedralLogSumExp (polarVertices ρ hpoly) ε) α t) := by
    rw [bregmanSphere_def]
    exact isClosed_eq ((bregmanFn_contDiff
      ((polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) ε).of_le (by simp))
      α).continuous) continuous_const
  exact (isCompact_bregmanBall_polyhedral ρ hpoly hε α t).of_isClosed_subset hcl fun _ hx =>
    mem_bregmanBall_iff.mpr (mem_bregmanSphere_iff.mp hx).le

/-- Nonemptiness of `bregmanSphere` for `polyhedralLogSumExp (polarVertices ρ hpoly) ε` when
`1 ≤ d` and `0 ≤ t`. -/
theorem bregmanSphere_polyhedral_nonempty {d : ℕ} (hd : 1 ≤ d) (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε)
    (α : Euc d) {t : ℝ} (ht : 0 ≤ t) :
    (bregmanSphere (polyhedralLogSumExp (polarVertices ρ hpoly) ε) α t).Nonempty := by
  obtain ⟨c, C₀, hc, hcoerc⟩ :=
    uniform_coercive_bregmanFn_polyhedral ρ hpoly hε (isCompact_singleton (x := α))
  let e₀ : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let R : ℝ := (t + |C₀| + c * ‖α‖ + 1) / c
  have hR_nn : 0 ≤ R := div_nonneg (by positivity) hc.le
  let γ : ℝ → ℝ :=
    fun s => bregmanFn (polyhedralLogSumExp (polarVertices ρ hpoly) ε) α (α + s • e₀)
  have hγ_cont : Continuous γ :=
    ((bregmanFn_contDiff ((polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) ε).of_le
      (by simp)) α).continuous).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hγ0 : γ 0 ≤ t := by simpa [γ] using ht
  have hγR : t ≤ γ R := by
    have hnorm : R - ‖α‖ ≤ ‖α + R • e₀‖ := by
      have htri := norm_sub_norm_le (R • e₀) (-α)
      rw [sub_neg_eq_add, add_comm (R • e₀) α, norm_neg, norm_smul,
        Real.norm_of_nonneg hR_nn, he₀, mul_one] at htri
      exact htri
    have hlo := hcoerc α (mem_singleton α) (α + R • e₀)
    have hc_mul : c * (R - ‖α‖) ≤ c * ‖α + R • e₀‖ := mul_le_mul_of_nonneg_left hnorm hc.le
    have hR_eq : c * R = t + |C₀| + c * ‖α‖ + 1 := mul_div_cancel₀ _ hc.ne'
    dsimp only [γ]
    linarith [le_abs_self C₀]
  obtain ⟨s, -, hs_eq⟩ := intermediate_value_Icc hR_nn hγ_cont.continuousOn ⟨hγ0, hγR⟩
  exact ⟨α + s • e₀, mem_bregmanSphere_iff.mpr hs_eq⟩

private lemma hasFDerivAt_bregmanFn_spatial {d : ℕ} {F : Euc d → ℝ} (hF : Differentiable ℝ F)
    (α x : Euc d) :
    HasFDerivAt (bregmanFn F α) (innerSL ℝ (gradient F x - gradient F α)) x := by
  have h1 : HasFDerivAt (fun z => F z - F α) (fderiv ℝ F x) x :=
    (hF x).hasFDerivAt.sub_const (F α)
  have h2 : HasFDerivAt (fun z => ⟪gradient F α, z - α⟫) (innerSL ℝ (gradient F α)) x := by
    have hinner := HasFDerivAt.inner ℝ (hasFDerivAt_const (gradient F α) x)
      ((hasFDerivAt_id x).sub_const α)
    refine hinner.congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  refine (h1.sub h2).congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply, inner_gradient_left]

/-- For `1 ≤ d`, `0 < t`, and any $C^\infty$ potential `F` with positive-definite Hessian,
`bregmanSphere F α t` is a `(d - 1)`-dimensional $C^\infty$ embedded submanifold of `Euc d`
(`main.tex:2859–2860`). -/
theorem isEmbeddedSubmanifold_bregmanSphere {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ}
    (hF : ContDiff ℝ (∞ : ℕ∞ω) F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    (α : Euc d) {t : ℝ} (ht : 0 < t) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) (∞ : ℕ∞ω) (d - 1) (bregmanSphere F α t) := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hF_diff : Differentiable ℝ F := hF2.differentiable (by norm_num)
  have hB_cd : ContDiffOn ℝ (∞ : ℕ∞ω) (fun x : Euc d => bregmanFn F α x - t) Set.univ :=
    (((hF.sub contDiff_const).sub
      (ContDiff.inner ℝ contDiff_const (contDiff_id.sub contDiff_const))).sub
      contDiff_const).contDiffOn
  have heq : bregmanSphere F α t = {z ∈ (Set.univ : Set (Euc d)) | bregmanFn F α z - t = 0} := by
    ext z; simp [bregmanSphere_def, sub_eq_zero]
  rw [heq]
  refine isEmbeddedSubmanifold_zeroLocus (by rw [finrank_euclideanSpace_fin]; omega) (by simp)
    isOpen_univ hB_cd fun y ⟨_, hy⟩ h0 => ?_
  have hy_ne : y ≠ α := fun h => by subst h; simp [ht.ne'] at hy
  have hfd := ((hasFDerivAt_bregmanFn_spatial hF_diff α y).sub_const t).fderiv
  have happ := congrArg (fun L : Euc d →L[ℝ] ℝ => L (y - α)) (hfd.symm.trans h0)
  simp only [zero_apply, innerSL_apply_apply] at happ
  let v := y - α
  have hv : v ≠ 0 := sub_ne_zero.mpr hy_ne
  have hfderiv_cd : ContDiff ℝ 1 (fderiv ℝ F) :=
    contDiffOn_univ.mp (hF2.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num))
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ F) := hfderiv_cd.differentiable one_ne_zero
  have hmono : ∀ s : ℝ, HasDerivAt (fun u : ℝ => fderiv ℝ F (α + u • v) v)
      (fderiv ℝ (fderiv ℝ F) (α + s • v) v v) s := fun s => by
    let g : Euc d → ℝ := fun z => fderiv ℝ F z v
    have hg_at : HasFDerivAt g
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) (α + s • v)))
        (α + s • v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp _ (hfderiv_diff _).hasFDerivAt
    have hl : HasDerivAt (fun u : ℝ => α + u • v) v s := by
      simpa using (hasDerivAt_id s |>.smul_const v).const_add α
    exact hg_at.comp_hasDerivAt s hl
  have hlt := strictMono_of_hasDerivAt_pos hmono
    (fun s => hF_pd (α + s • v) v hv) zero_lt_one
  simp only [zero_smul, add_zero, one_smul, v, add_sub_cancel, ← inner_gradient_left] at hlt
  rw [inner_sub_left] at happ
  linarith

/-- Specialization of `isEmbeddedSubmanifold_bregmanSphere` to `polyhedralLogSumExp`. -/
theorem isEmbeddedSubmanifold_bregmanSphere_polyhedral {d : ℕ} (hd : 1 ≤ d)
    (ρ : Seminorm ℝ (Euc d)) (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ))
    {ε : ℝ} (hε : 0 < ε) (α : Euc d) {t : ℝ} (ht : 0 < t) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) (∞ : ℕ∞ω) (d - 1)
      (bregmanSphere (polyhedralLogSumExp (polarVertices ρ hpoly) ε) α t) :=
  isEmbeddedSubmanifold_bregmanSphere hd
    (polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) ε)
    (hessian_polyhedralLogSumExp_pos (polarVertices_nonempty ρ hpoly)
      (affineSpan_polarVertices_eq_top ρ hpoly) hε) α ht

end BregmanBallsAndSpheres

/-! ### Part 2: Smooth Variation of Bregman Spheres (Space-Time, Flow, Normal Velocity) -/

section SmoothVariationFlowAndVelocity

private lemma contDiff_one_gradient {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (gradient F) := by
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ F) :=
    contDiffOn_univ.mp (hF.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num))
  have heq : gradient F = (InnerProductSpace.toDual ℝ (Euc d)).symm ∘ fderiv ℝ F := by
    ext x; rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm.contDiff.comp hfderiv

private lemma inner_fderiv_gradient_eq_hessian {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (z v w : Euc d) :
    ⟪fderiv ℝ (gradient F) z v, w⟫ = fderiv ℝ (fderiv ℝ F) z v w := by
  let D := (InnerProductSpace.toDual ℝ (Euc d)).toContinuousLinearMap
  have hgd : DifferentiableAt ℝ (gradient F) z :=
    ((contDiff_one_gradient hF).differentiable one_ne_zero) z
  have hcomp : HasFDerivAt (fderiv ℝ F) (D.comp (fderiv ℝ (gradient F) z)) z := by
    rw [← toDual_comp_gradient]
    exact D.hasFDerivAt.comp z hgd.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  simp [D, InnerProductSpace.toDual_apply_apply]

private lemma hasFDerivAt_bregmanFn_prod {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (β x : Euc d) :
    HasFDerivAt (fun p : Euc d × Euc d => bregmanFn F p.1 p.2)
      (-(innerSL ℝ (x - β)).comp
          ((fderiv ℝ (gradient F) β).comp (ContinuousLinearMap.fst ℝ (Euc d) (Euc d))) +
        (innerSL ℝ (gradient F x - gradient F β)).comp
          (ContinuousLinearMap.snd ℝ (Euc d) (Euc d)))
      (β, x) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hgd : Differentiable ℝ (gradient F) := (contDiff_one_gradient hF).differentiable one_ne_zero
  have h1 : HasFDerivAt (fun p : Euc d × Euc d => F p.2 - F p.1)
      ((fderiv ℝ F x).comp (ContinuousLinearMap.snd ℝ (Euc d) (Euc d)) -
        (fderiv ℝ F β).comp (ContinuousLinearMap.fst ℝ (Euc d) (Euc d))) (β, x) :=
    ((hFd x).hasFDerivAt.comp (β, x) (ContinuousLinearMap.snd ℝ (Euc d) (Euc d)).hasFDerivAt).sub
      ((hFd β).hasFDerivAt.comp (β, x) (ContinuousLinearMap.fst ℝ (Euc d) (Euc d)).hasFDerivAt)
  have hg_at : HasFDerivAt (fun p : Euc d × Euc d => gradient F p.1)
      ((fderiv ℝ (gradient F) β).comp (ContinuousLinearMap.fst ℝ (Euc d) (Euc d))) (β, x) :=
    HasFDerivAt.comp (g := gradient F) (f := ContinuousLinearMap.fst ℝ (Euc d) (Euc d))
      (β, x) (hgd β).hasFDerivAt (ContinuousLinearMap.fst ℝ (Euc d) (Euc d)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : Euc d × Euc d => ⟪gradient F p.1, p.2 - p.1⟫) _ (β, x) :=
    HasFDerivAt.inner ℝ hg_at
      ((ContinuousLinearMap.snd ℝ (Euc d) (Euc d)).hasFDerivAt.sub
        (ContinuousLinearMap.fst ℝ (Euc d) (Euc d)).hasFDerivAt)
  refine (h1.sub h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dβ, dx⟩
  simp only [add_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, fderivInnerCLM_apply, ← inner_gradient_left, inner_sub_left,
    inner_sub_right]
  rw [real_inner_comm _ x, real_inner_comm _ β]
  ring

/-- **Joint Space-Time Hypersurface (`main.tex:3195–3205`)**: for `0 < t` and a $C^\infty$ pin
deformation `α` on an open set `I ⊆ ℝ`, `{p : ℝ × Euc d | p.1 ∈ I ∧ bregmanFn F (α p.1) p.2 = t}`
is a `d`-dimensional $C^\infty$ embedded hypersurface of `ℝ × Euc d`. -/
theorem isEmbeddedSubmanifold_bregmanSpaceTime {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {α : ℝ → Euc d} (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I) {F : Euc d → ℝ}
    (hF : ContDiff ℝ (∞ : ℕ∞ω) F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v) {t : ℝ} (ht : 0 < t) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × Euc d) (∞ : ℕ∞ω) d
      {p : ℝ × Euc d | p.1 ∈ I ∧ bregmanFn F (α p.1) p.2 = t} := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) (gradient F) := by
    have hf : ContDiff ℝ (∞ : ℕ∞ω) (fderiv ℝ F) :=
      contDiffOn_univ.mp (hF.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp))
    exact (InnerProductSpace.toDual ℝ (Euc d)).symm.contDiff.comp hf
  let W : Set (ℝ × Euc d) := I ×ˢ Set.univ
  have hW : IsOpen W := hI.prod isOpen_univ
  let J : ℝ × Euc d → ℝ := fun p => bregmanFn F (α p.1) p.2 - t
  have hα1 : ContDiffOn ℝ (∞ : ℕ∞ω) (fun p : ℝ × Euc d => α p.1) W :=
    hα.comp contDiff_fst.contDiffOn fun _ hp => hp.1
  have hJ_cd : ContDiffOn ℝ (∞ : ℕ∞ω) J W :=
    (((hF.comp contDiff_snd).contDiffOn.sub (hF.contDiffOn.comp hα1 (mapsTo_univ _ _))).sub
      (ContDiffOn.inner ℝ (hg_cd.contDiffOn.comp hα1 (mapsTo_univ _ _))
        (contDiff_snd.contDiffOn.sub hα1))).sub contDiffOn_const
  have heq : {p : ℝ × Euc d | p.1 ∈ I ∧ bregmanFn F (α p.1) p.2 = t} =
      {p ∈ W | J p = 0} := by
    ext p; simp [W, J, sub_eq_zero]
  rw [heq]
  have hdim : d + 1 = Module.finrank ℝ (ℝ × Euc d) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, add_comm]
  refine isEmbeddedSubmanifold_zeroLocus hdim (by simp) hW hJ_cd fun p ⟨hpW, hp0⟩ hfd0 => ?_
  have hp_eq : bregmanFn F (α p.1) p.2 = t := sub_eq_zero.mp hp0
  have hne : p.2 ≠ α p.1 := fun h => by rw [h, bregmanFn_self] at hp_eq; exact ht.ne' hp_eq.symm
  have hα_diff : DifferentiableAt ℝ α p.1 :=
    ((hα.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn one_ne_zero).differentiableAt
      (hI.mem_nhds hpW.1)
  have hmap : HasFDerivAt (fun q : ℝ × Euc d => (α q.1, q.2)) _ p :=
    (hα_diff.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ (Euc d)).hasFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ ℝ (Euc d)).hasFDerivAt
  have hJ_at : HasFDerivAt J _ p :=
    (HasFDerivAt.comp (g := fun q : Euc d × Euc d => bregmanFn F q.1 q.2) p
      (hasFDerivAt_bregmanFn_prod hF2 (α p.1) p.2) hmap).sub_const t
  have happ := congrArg (fun L : ℝ × Euc d →L[ℝ] ℝ => L (0, p.2 - α p.1))
    (hJ_at.fderiv.symm.trans hfd0)
  simp only [zero_apply, ContinuousLinearMap.comp_apply, add_apply, neg_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_zero, innerSL_apply_apply, neg_zero, zero_add] at happ
  let v := p.2 - α p.1
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ F) :=
    (contDiffOn_univ.mp (hF2.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num))).differentiable
      one_ne_zero
  have hmono : ∀ s : ℝ, HasDerivAt (fun u : ℝ => fderiv ℝ F (α p.1 + u • v) v)
      (fderiv ℝ (fderiv ℝ F) (α p.1 + s • v) v v) s := fun s => by
    have hg_at : HasFDerivAt (fun z => fderiv ℝ F z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) (α p.1 + s • v)))
        (α p.1 + s • v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp _ (hfderiv_diff _).hasFDerivAt
    have hl : HasDerivAt (fun u : ℝ => α p.1 + u • v) v s := by
      simpa using (hasDerivAt_id s |>.smul_const v).const_add (α p.1)
    exact hg_at.comp_hasDerivAt s hl
  have hlt := strictMono_of_hasDerivAt_pos hmono
    (fun s => hF_pd (α p.1 + s • v) v hv) zero_lt_one
  simp only [zero_smul, add_zero, one_smul, v, add_sub_cancel, ← inner_gradient_left] at hlt
  rw [inner_sub_left] at happ
  linarith

/-- Specialization of `isEmbeddedSubmanifold_bregmanSpaceTime` to `polyhedralLogSumExp`. -/
theorem isEmbeddedSubmanifold_bregmanSpaceTime_polyhedral {d : ℕ}
    (ρ : Seminorm ℝ (Euc d)) (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ))
    {ε : ℝ} (hε : 0 < ε) {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Euc d}
    (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I) {t : ℝ} (ht : 0 < t) :
    let F := polyhedralLogSumExp (polarVertices ρ hpoly) ε
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × Euc d) (∞ : ℕ∞ω) d
      {p : ℝ × Euc d | p.1 ∈ I ∧ bregmanFn F (α p.1) p.2 = t} :=
  isEmbeddedSubmanifold_bregmanSpaceTime hI hα
    (polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) ε)
    (hessian_polyhedralLogSumExp_pos (polarVertices_nonempty ρ hpoly)
      (affineSpan_polarVertices_eq_top ρ hpoly) hε) ht

/-- `HasDerivAt` along a pin path `u ↦ α u` (`eq:bregmansphereparameterderivative-esoteric`,
`main.tex:3231–3239`). -/
theorem hasDerivAt_bregmanFn_pin {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    {α : ℝ → Euc d} {s : ℝ} (hα : DifferentiableAt ℝ α s) (x : Euc d) (t : ℝ) :
    HasDerivAt (fun u : ℝ => bregmanFn F (α u) x - t)
      (-fderiv ℝ (fderiv ℝ F) (α s) (deriv α s) (x - α s)) s := by
  have hpath : HasFDerivAt (fun u : ℝ => (α u, x)) _ s :=
    hα.hasFDerivAt.prodMk (hasFDerivAt_const x s)
  have hcomp := ((HasFDerivAt.comp (g := fun q : Euc d × Euc d => bregmanFn F q.1 q.2) s
      (hasFDerivAt_bregmanFn_prod hF (α s) x) hpath).sub_const t).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply,
    fderiv_apply_one_eq_deriv, innerSL_apply_apply, inner_zero_right, add_zero]
  rw [real_inner_comm _ (x - α s), inner_fderiv_gradient_eq_hessian hF]

/-- **Pin-Parameter Derivative Formula (`eq:bregmansphereparameterderivative-esoteric`,
`main.tex:3231–3239`)**: both bilinear-Hessian and gradient-derivative forms. -/
theorem deriv_bregmanFn_pin {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Euc d} (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I)
    {s : ℝ} (hs : s ∈ I) (x : Euc d) (t : ℝ) :
    deriv (fun u : ℝ => bregmanFn F (α u) x - t) s =
        -fderiv ℝ (fderiv ℝ F) (α s) (deriv α s) (x - α s) ∧
      deriv (fun u : ℝ => bregmanFn F (α u) x - t) s =
        -⟪fderiv ℝ (gradient F) (α s) (deriv α s), x - α s⟫ := by
  have hα_diff : DifferentiableAt ℝ α s :=
    ((hα.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn one_ne_zero).differentiableAt
      (hI.mem_nhds hs)
  have hd := (hasDerivAt_bregmanFn_pin hF hα_diff x t).deriv
  exact ⟨hd, hd.trans (congrArg Neg.neg (inner_fderiv_gradient_eq_hessian hF _ _ _).symm)⟩

private noncomputable def smoothInvCut {η : ℝ} (hη : 0 < η) (y : ℝ) : ℝ :=
  let b : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  if y ≤ η / 4 then 0 else (1 - b y) / y

private lemma smoothInvCut_contDiff {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ (∞ : ℕ∞ω) (smoothInvCut hη) := by
  let b : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y < η / 2
  · have hev : smoothInvCut hη =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hy] with z hz
      simp only [smoothInvCut]
      split_ifs with hle
      · rfl
      · push Not at hle
        have hb1 : b z = 1 := b.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
          exact le_of_lt hz)
        simp [b, hb1]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hy_gt : η / 4 < y := by linarith
    have hev : smoothInvCut hη =ᶠ[𝓝 y] fun z => (1 - b z) / z := by
      filter_upwards [isOpen_Ioi.mem_nhds hy_gt] with z hz
      simp only [smoothInvCut, not_le.mpr hz, ↓reduceIte, b]
    have hcd : ContDiffAt ℝ (∞ : ℕ∞ω) (fun z => (1 - b z) / z) y :=
      (contDiffAt_const.sub b.contDiffAt).div contDiffAt_id (by linarith)
    exact hcd.congr_of_eventuallyEq hev

private lemma smoothInvCut_eq_inv {η : ℝ} (hη : 0 < η) {y : ℝ} (hy : η ≤ y) :
    smoothInvCut hη y = y⁻¹ := by
  let b : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  have hb0 : b y = 0 := b.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hη hy)]
    exact hy)
  have hnot : ¬ y ≤ η / 4 := by linarith
  simp only [smoothInvCut, hnot, ↓reduceIte, b, hb0, sub_zero, one_div]

private lemma globalSolution_fst_eq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : ℝ × E → E} {K : ℝ≥0}
    (hLip : LipschitzWith K (fun p : ℝ × E => ((1 : ℝ), V p))) (s : ℝ) (x : E) (τ : ℝ) :
    (ODE.globalSolution (fun p : ℝ × E => ((1 : ℝ), V p)) hLip (s, x) τ).1 = s + τ := by
  let γ := ODE.globalSolution (fun p : ℝ × E => ((1 : ℝ), V p)) hLip (s, x)
  let f : ℝ → ℝ := (fun u => (γ u).1) - (fun u => s + u)
  have hγ1 : ∀ u : ℝ, HasDerivAt (fun r => (γ r).1) 1 u := fun u =>
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt u
      (ODE.hasDerivAt_globalSolution _ hLip (s, x) u)
  have hf_diff : ∀ u : ℝ, DifferentiableAt ℝ f u := fun u =>
    (hγ1 u).differentiableAt.sub ((differentiableAt_id).const_add s)
  have hf_deriv : ∀ u : ℝ, deriv f u = 0 := fun u => by
    have h2 : HasDerivAt (fun r : ℝ => s + r) 1 u := by simpa using (hasDerivAt_id u).const_add s
    have hsub := (HasFDerivAt.sub (hγ1 u).hasFDerivAt h2.hasFDerivAt).hasDerivAt
    simpa [sub_self] using hsub.deriv
  have hconst := is_const_of_deriv_eq_zero hf_diff hf_deriv τ 0
  have hf0 : f 0 = 0 := by simp [f, γ, ODE.globalSolution_zero]
  simp only [f, Pi.sub_apply] at hconst hf0
  linarith

/-- **Smooth Variation of Bregman Spheres, Part (1) (`prop:smoothvariationbregmanspheres-esoteric`,
`main.tex:3094–3103`, proof `3240–3321`)**: for every `1 ≤ d`, `0 < ε`, `0 < t`, and $C^\infty$
pin curve `α : ℝ → Euc d` on open `I ⊆ ℝ` with `s₀ ∈ I`, there exist an open neighborhood
`I₀ ⊆ I` of `s₀` and a global $C^\infty$ family of ambient diffeomorphisms `Θ, Θ_inv : ℝ → Euc d →
Euc d` (jointly $C^\infty$ in `(s, x)`) such that `Θ s₀ = id` and for each `s ∈ I₀`, `Θ s` and
`Θ_inv s` are mutual inverses restricting to a bijection between `bregmanSphere F (α s₀) t` and
`bregmanSphere F (α s) t`. -/
theorem smoothVariationBregmanSpheres_flow {d : ℕ} (hd : 1 ≤ d) (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε)
    {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Euc d} (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {t : ℝ} (ht : 0 < t) :
    let F := polyhedralLogSumExp (polarVertices ρ hpoly) ε
    ∃ (I₀ : Set ℝ) (Θ Θ_inv : ℝ → Euc d → Euc d),
      IsOpen I₀ ∧ s₀ ∈ I₀ ∧ I₀ ⊆ I ∧
      ContDiff ℝ (∞ : ℕ∞ω) (fun p : ℝ × Euc d => Θ p.1 p.2) ∧
      ContDiff ℝ (∞ : ℕ∞ω) (fun p : ℝ × Euc d => Θ_inv p.1 p.2) ∧
      (∀ x : Euc d, Θ s₀ x = x) ∧
      (∀ s ∈ I₀, Function.LeftInverse (Θ_inv s) (Θ s) ∧
        Function.RightInverse (Θ_inv s) (Θ s) ∧
        Set.BijOn (Θ s) (bregmanSphere F (α s₀) t) (bregmanSphere F (α s) t) ∧
        Set.MapsTo (Θ_inv s) (bregmanSphere F (α s) t) (bregmanSphere F (α s₀) t)) := by
  have hU : (polarVertices ρ hpoly).Nonempty := polarVertices_nonempty ρ hpoly
  have hspan : affineSpan ℝ (polarVertices ρ hpoly : Set (Euc d)) = ⊤ :=
    affineSpan_polarVertices_eq_top ρ hpoly
  let F := polyhedralLogSumExp (polarVertices ρ hpoly) ε
  have hF_cd : ContDiff ℝ (∞ : ℕ∞ω) F := polyhedralLogSumExp_contDiff hU ε
  have hF2 : ContDiff ℝ 2 F := hF_cd.of_le (by simp)
  have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) (gradient F) :=
    gradient_polyhedralLogSumExp_contDiff hU hε.ne'
  obtain ⟨r_I, hr_I, hball_I⟩ := Metric.isOpen_iff.mp hI s₀ hs₀
  let δ : ℝ := r_I / 3
  have hδ : 0 < δ := by positivity
  have hcb_sub : Metric.closedBall s₀ (2 * δ) ⊆ I := fun s hs => hball_I (by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hs) (by dsimp [δ]; linarith))
  let χ_ext : ContDiffBump s₀ := ⟨δ, 2 * δ, hδ, by linarith⟩
  let α_ext : ℝ → Euc d := fun s => χ_ext s • α s + (1 - χ_ext s) • α s₀
  have hα_ext_cd : ContDiff ℝ (∞ : ℕ∞ω) α_ext := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hsI : s ∈ I
    · exact ((χ_ext.contDiff.contDiffOn.smul hα).add
        ((contDiffOn_const.sub χ_ext.contDiff.contDiffOn).smul contDiffOn_const)).contDiffAt
        (hI.mem_nhds hsI)
    · have hs_out : s ∈ (Metric.closedBall s₀ (2 * δ))ᶜ := fun h => hsI (hcb_sub h)
      have hev : α_ext =ᶠ[𝓝 s] fun _ => α s₀ := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hs_out] with u hu
        have h0 : χ_ext u = 0 := χ_ext.zero_of_le_dist (le_of_lt (not_le.mp hu))
        simp [α_ext, h0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hα_ext_eq : ∀ s ∈ Metric.closedBall s₀ δ, α_ext s = α s := fun s hs => by
    dsimp only [α_ext]
    rw [χ_ext.one_of_mem_closedBall hs]
    simp
  have hK_α : IsCompact (Set.range α_ext) := by
    have hrng : Set.range α_ext ⊆ α_ext '' Metric.closedBall s₀ (2 * δ) ∪ {α s₀} := by
      rintro _ ⟨s, rfl⟩
      by_cases hs : s ∈ Metric.closedBall s₀ (2 * δ)
      · exact Or.inl ⟨s, hs, rfl⟩
      · have h0 : χ_ext s = 0 := χ_ext.zero_of_le_dist (le_of_lt (not_le.mp hs))
        exact Or.inr (by simp [α_ext, h0])
    have hcomp_u : IsCompact (α_ext '' Metric.closedBall s₀ (2 * δ) ∪ {α s₀}) :=
      ((isCompact_closedBall s₀ (2 * δ)).image hα_ext_cd.continuous).union isCompact_singleton
    exact hcomp_u.of_isClosed_subset
      (by
        have heq_u : Set.range α_ext = α_ext '' Metric.closedBall s₀ (2 * δ) := by
          refine Subset.antisymm (fun y hy => ?_) (image_subset_range _ _)
          rcases hrng hy with h | h
          · exact h
          · rw [mem_singleton_iff.mp h]
            refine ⟨s₀ + 2 * δ, ?_, ?_⟩
            · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
                Real.norm_of_nonneg (by positivity)]
            · have h0 : χ_ext (s₀ + 2 * δ) = 0 := χ_ext.zero_of_le_dist (by
                rw [dist_eq_norm, add_sub_cancel_left, Real.norm_of_nonneg (by positivity)])
              simp [α_ext, h0]
        rw [heq_u]
        exact ((isCompact_closedBall s₀ (2 * δ)).image hα_ext_cd.continuous).isClosed) hrng
  obtain ⟨c_coerc, C₀, hc_pos, hcoerc⟩ := uniform_coercive_bregmanFn_polyhedral ρ hpoly hε hK_α
  let R₁ : ℝ := max 1 ((t + |C₀|) / c_coerc)
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound_R₁ : ∀ (s : ℝ) (x : Euc d), bregmanFn F (α_ext s) x = t → ‖x‖ ≤ R₁ :=
    fun s x hxt => by
      have hlo := hcoerc (α_ext s) (mem_range_self s) x
      have hle : ‖x‖ ≤ (t + |C₀|) / c_coerc := by
        rw [le_div_iff₀ hc_pos, mul_comm]; linarith [le_abs_self C₀]
      exact hle.trans (le_max_right _ _)
  let D : ℝ × Euc d → ℝ := fun p => ‖gradient F p.2 - gradient F (α_ext p.1)‖ ^ 2
  have hD_cd : ContDiff ℝ (∞ : ℕ∞ω) D :=
    ((hg_cd.comp contDiff_snd).sub (hg_cd.comp (hα_ext_cd.comp contDiff_fst))).norm_sq ℝ
  let K_M : Set (ℝ × Euc d) :=
    (Metric.closedBall s₀ (2 * δ) ×ˢ Metric.closedBall (0 : Euc d) R₁) ∩
      {p : ℝ × Euc d | bregmanFn F (α_ext p.1) p.2 = t}
  have hB_ext_cont : Continuous (fun p : ℝ × Euc d => bregmanFn F (α_ext p.1) p.2) := by
    have hα1 : Continuous (fun p : ℝ × Euc d => α_ext p.1) :=
      hα_ext_cd.continuous.comp continuous_fst
    exact ((hF_cd.continuous.comp continuous_snd).sub (hF_cd.continuous.comp hα1)).sub
      (Continuous.inner (hg_cd.continuous.comp hα1) (continuous_snd.sub hα1))
  have hK_M_comp : IsCompact K_M :=
    ((isCompact_closedBall s₀ (2 * δ)).prod
      (isCompact_closedBall (0 : Euc d) R₁)).of_isClosed_subset
      ((Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).inter
        (isClosed_eq hB_ext_cont continuous_const)) inter_subset_left
  obtain ⟨x_init, hx_init⟩ := bregmanSphere_polyhedral_nonempty hd ρ hpoly hε (α_ext s₀) ht.le
  have hK_M_ne : K_M.Nonempty := ⟨(s₀, x_init),
    ⟨⟨Metric.mem_closedBall_self (by positivity), by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hbound_R₁ s₀ x_init (mem_bregmanSphere_iff.mp hx_init)⟩,
      mem_bregmanSphere_iff.mp hx_init⟩⟩
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ :=
    hK_M_comp.exists_isMinOn hK_M_ne hD_cd.continuous.continuousOn
  have hp_min_pos : 0 < D p_min := by
    have hp_ne : p_min.2 ≠ α_ext p_min.1 := fun h => by
      have heq : bregmanFn F (α_ext p_min.1) p_min.2 = t := hp_min_mem.2
      rw [h, bregmanFn_self] at heq; exact ht.ne' heq.symm
    have hg_ne : gradient F p_min.2 ≠ gradient F (α_ext p_min.1) := fun h =>
      hp_ne (gradient_polyhedralLogSumExp_injective hU hspan hε h)
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hg_ne))
  let η : ℝ := D p_min / 2
  have hη_pos : 0 < η := half_pos hp_min_pos
  have hD_ge : ∀ s ∈ Metric.closedBall s₀ (2 * δ), ∀ x : Euc d,
      bregmanFn F (α_ext s) x = t → 2 * η ≤ D (s, x) := fun s hs x hxt => by
    have hmem : (s, x) ∈ K_M := ⟨⟨hs, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hbound_R₁ s x hxt⟩, hxt⟩
    have hle : D p_min ≤ D (s, x) := hp_min_le hmem
    dsimp only [η]; linarith
  let χ_time : ContDiffBump s₀ := ⟨δ, 2 * δ, hδ, by linarith⟩
  let χ_space : ContDiffBump (0 : Euc d) := ⟨R₁ + 1, R₁ + 2, by positivity, by linarith⟩
  let A_ext : ℝ × Euc d → ℝ :=
    fun p => ⟪fderiv ℝ (gradient F) (α_ext p.1) (deriv α_ext p.1), p.2 - α_ext p.1⟫
  have hA_cd : ContDiff ℝ (∞ : ℕ∞ω) A_ext := by
    have hfg_cd : ContDiff ℝ (∞ : ℕ∞ω) (fderiv ℝ (gradient F)) :=
      contDiffOn_univ.mp (hg_cd.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp))
    have hdα_cd : ContDiff ℝ (∞ : ℕ∞ω) (deriv α_ext) := hα_ext_cd.deriv'
    have h1 : ContDiff ℝ (∞ : ℕ∞ω)
        (fun p : ℝ × Euc d => fderiv ℝ (gradient F) (α_ext p.1) (deriv α_ext p.1)) :=
      ((hfg_cd.comp (hα_ext_cd.comp contDiff_fst)).clm_apply (hdα_cd.comp contDiff_fst))
    exact ContDiff.inner ℝ h1 (contDiff_snd.sub (hα_ext_cd.comp contDiff_fst))
  let V_cut : ℝ × Euc d → Euc d := fun p =>
    (χ_time p.1 * χ_space p.2 * smoothInvCut hη_pos (D p) * A_ext p) •
      (gradient F p.2 - gradient F (α_ext p.1))
  have hV_cd : ContDiff ℝ (∞ : ℕ∞ω) V_cut :=
    ((((χ_time.contDiff.comp contDiff_fst).mul (χ_space.contDiff.comp contDiff_snd)).mul
      ((smoothInvCut_contDiff hη_pos).comp hD_cd)).mul hA_cd).smul
      ((hg_cd.comp contDiff_snd).sub (hg_cd.comp (hα_ext_cd.comp contDiff_fst)))
  let W_cut : ℝ × Euc d → ℝ × Euc d := fun p => (1, V_cut p)
  have hW_cd : ContDiff ℝ (∞ : ℕ∞ω) W_cut := contDiff_const.prodMk hV_cd
  let K_supp : Set (ℝ × Euc d) :=
    Metric.closedBall s₀ (2 * δ) ×ˢ Metric.closedBall (0 : Euc d) (R₁ + 2)
  have hK_supp : IsCompact K_supp :=
    (isCompact_closedBall s₀ (2 * δ)).prod (isCompact_closedBall (0 : Euc d) (R₁ + 2))
  have hfderiv_W_cont : Continuous (fderiv ℝ W_cut) :=
    hW_cd.continuous_fderiv (by simp)
  obtain ⟨M_lip, hM_lip⟩ := hK_supp.exists_bound_of_continuousOn hfderiv_W_cont.continuousOn
  let K_lip : ℝ≥0 := ⟨max M_lip 0, le_max_right _ _⟩
  have hLip : LipschitzWith K_lip W_cut := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hW_cd.differentiable (by simp)) fun p => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    by_cases hp : p ∈ K_supp
    · exact (hM_lip p hp).trans (le_max_left _ _)
    · have hev : W_cut =ᶠ[𝓝 p] fun _ => ((1 : ℝ), (0 : Euc d)) := by
        filter_upwards [(Metric.isClosed_closedBall.prod
            Metric.isClosed_closedBall).isOpen_compl.mem_nhds hp] with q hq
        rw [mem_compl_iff, mem_prod, not_and_or] at hq
        rcases hq with hq1 | hq2
        · have h0 : χ_time q.1 = 0 := χ_time.zero_of_le_dist (le_of_lt (not_le.mp hq1))
          simp [W_cut, V_cut, h0]
        · have h0 : χ_space q.2 = 0 := χ_space.zero_of_le_dist (le_of_lt (not_le.mp hq2))
          simp [W_cut, V_cut, h0]
      have hfd0 : fderiv ℝ W_cut p = 0 :=
        ((hasFDerivAt_const ((1 : ℝ), (0 : Euc d)) p).congr_of_eventuallyEq hev).fderiv
      rw [hfd0, norm_zero]
      exact le_max_right _ _
  let Φ := ODE.globalSolution W_cut hLip
  have hΦ_cd : ContDiff ℝ (∞ : ℕ∞ω) (fun q : (ℝ × Euc d) × ℝ => Φ q.1 q.2) :=
    contDiff_infty.mpr fun k =>
      (ODE.contDiff_globalSolution (n := k) W_cut hLip
        (hW_cd.of_le (by exact_mod_cast le_top))).of_le (by exact_mod_cast le_self_add)
  let Θ : ℝ → Euc d → Euc d := fun s x => (Φ (s₀, x) (s - s₀)).2
  let Θ_inv : ℝ → Euc d → Euc d := fun s y => (Φ (s, y) (s₀ - s)).2
  have hΘ_cd : ContDiff ℝ (∞ : ℕ∞ω) (fun p : ℝ × Euc d => Θ p.1 p.2) :=
    contDiff_snd.comp (hΦ_cd.comp
      ((contDiff_const.prodMk contDiff_snd).prodMk (contDiff_fst.sub contDiff_const)))
  have hΘ_inv_cd : ContDiff ℝ (∞ : ℕ∞ω) (fun p : ℝ × Euc d => Θ_inv p.1 p.2) :=
    contDiff_snd.comp (hΦ_cd.comp (contDiff_id.prodMk (contDiff_const.sub contDiff_fst)))
  have hΘ_s₀ : ∀ x : Euc d, Θ s₀ x = x := fun x => by
    simp [Θ, sub_self, Φ, ODE.globalSolution_zero]
  have hlinv : ∀ (s : ℝ) (x : Euc d), Θ_inv s (Θ s x) = x := fun s x => by
    have hadd := ODE.globalSolution_add W_cut hLip (s₀, x) (s - s₀) (s₀ - s)
    rw [sub_add_sub_cancel, sub_self, ODE.globalSolution_zero] at hadd
    have hfst := globalSolution_fst_eq_add hLip s₀ x (s - s₀)
    have hpair : ODE.globalSolution W_cut hLip (s₀, x) (s - s₀) = (s, Θ s x) :=
      Prod.ext (by linarith) rfl
    rw [hpair] at hadd
    exact (congrArg Prod.snd hadd).symm
  have hrinv : ∀ (s : ℝ) (y : Euc d), Θ s (Θ_inv s y) = y := fun s y => by
    have hadd := ODE.globalSolution_add W_cut hLip (s, y) (s₀ - s) (s - s₀)
    rw [sub_add_sub_cancel, sub_self, ODE.globalSolution_zero] at hadd
    have hfst := globalSolution_fst_eq_add hLip s y (s₀ - s)
    have hpair : ODE.globalSolution W_cut hLip (s, y) (s₀ - s) = (s₀, Θ_inv s y) :=
      Prod.ext (by linarith) rfl
    rw [hpair] at hadd
    exact (congrArg Prod.snd hadd).symm
  have hflow_pres : ∀ (s₁ : ℝ) (hs₁ : s₁ ∈ Metric.ball s₀ δ) (τ_end : ℝ)
      (hτ_end : s₁ + τ_end ∈ Metric.ball s₀ δ) (y₀ : Euc d)
      (hy₀ : bregmanFn F (α_ext s₁) y₀ = t),
      bregmanFn F (α_ext (s₁ + τ_end)) (Φ (s₁, y₀) τ_end).2 = t := by
    intro s₁ hs₁ τ_end hτ_end y₀ hy₀
    let K_u := uIcc (0 : ℝ) τ_end
    have hsub_ball : ∀ τ ∈ K_u, s₁ + τ ∈ Metric.ball s₀ δ := fun τ hτ => by
      rw [Metric.mem_ball, Real.dist_eq] at hs₁ hτ_end ⊢
      rcases mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hs₁).1, (abs_lt.mp hτ_end).1],
          by linarith [(abs_lt.mp hs₁).2, (abs_lt.mp hτ_end).2]⟩
    let g_curve : ℝ → ℝ := fun τ => bregmanFn F (α_ext (s₁ + τ)) (Φ (s₁, y₀) τ).2 - t
    have hg_cont : Continuous g_curve :=
      (hB_ext_cont.comp ((continuous_const.add continuous_id).prodMk
        (continuous_snd.comp (ODE.continuous_globalSolution_apply W_cut hLip (s₁, y₀))))).sub
        continuous_const
    let S_clop : Set K_u := {q : K_u | g_curve q.1 = 0}
    have hS_closed : IsClosed S_clop :=
      isClosed_eq (hg_cont.comp continuous_subtype_val) continuous_const
    have hS_open : IsOpen S_clop := by
      rw [Metric.isOpen_iff]
      rintro ⟨τ₁, hτ₁⟩ h0_τ₁
      change g_curve τ₁ = 0 at h0_τ₁
      have hbt : bregmanFn F (α_ext (s₁ + τ₁)) (Φ (s₁, y₀) τ₁).2 = t := sub_eq_zero.mp h0_τ₁
      have hs₁τ₁_ball : s₁ + τ₁ ∈ Metric.ball s₀ δ := hsub_ball τ₁ hτ₁
      have hs₁τ₁_cb2 : s₁ + τ₁ ∈ Metric.closedBall s₀ (2 * δ) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hs₁τ₁_ball)
      have hnorm_lt : (Φ (s₁, y₀) τ₁).2 ∈ Metric.ball (0 : Euc d) (R₁ + 1) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt (hbound_R₁ _ _ hbt) (by linarith)
      have hD_gt : η < D (s₁ + τ₁, (Φ (s₁, y₀) τ₁).2) := by
        linarith [hD_ge _ hs₁τ₁_cb2 _ hbt]
      let U_good : Set ℝ :=
        (fun τ : ℝ => s₁ + τ) ⁻¹' Metric.ball s₀ δ ∩
          (fun τ : ℝ => (Φ (s₁, y₀) τ).2) ⁻¹' Metric.ball (0 : Euc d) (R₁ + 1) ∩
          (fun τ : ℝ => D (s₁ + τ, (Φ (s₁, y₀) τ).2)) ⁻¹' Ioi η
      have hU_open : IsOpen U_good :=
        ((Metric.isOpen_ball.preimage (continuous_const.add continuous_id)).inter
          (Metric.isOpen_ball.preimage
            (continuous_snd.comp (ODE.continuous_globalSolution_apply W_cut hLip (s₁, y₀))))).inter
          (isOpen_Ioi.preimage (hD_cd.continuous.comp ((continuous_const.add continuous_id).prodMk
            (continuous_snd.comp (ODE.continuous_globalSolution_apply W_cut hLip (s₁, y₀))))))
      obtain ⟨r_τ, hr_τ, hball_τ⟩ :=
        Metric.isOpen_iff.mp hU_open τ₁ ⟨⟨hs₁τ₁_ball, hnorm_lt⟩, hD_gt⟩
      refine ⟨r_τ, hr_τ, fun ⟨τ, hτ⟩ hdist => ?_⟩
      have hτ_ball : τ ∈ Metric.ball τ₁ r_τ := hdist
      have hg_deriv : ∀ u ∈ Metric.ball τ₁ r_τ, HasDerivAt g_curve 0 u := fun u hu => by
        obtain ⟨⟨hu_s, hu_x⟩, hu_D⟩ := hball_τ hu
        have hfst_u : (Φ (s₁, y₀) u).1 = s₁ + u := globalSolution_fst_eq_add hLip s₁ y₀ u
        have hγ2_deriv : HasDerivAt (fun r => (Φ (s₁, y₀) r).2)
            (V_cut (s₁ + u, (Φ (s₁, y₀) u).2)) u := by
          have hd_full := (ContinuousLinearMap.snd ℝ ℝ (Euc d)).hasFDerivAt.comp_hasDerivAt u
            (ODE.hasDerivAt_globalSolution W_cut hLip (s₁, y₀) u)
          have hpair_u : ODE.globalSolution W_cut hLip (s₁, y₀) u =
              (s₁ + u, (Φ (s₁, y₀) u).2) := Prod.ext hfst_u rfl
          rw [hpair_u] at hd_full
          exact hd_full
        have hχ1 : χ_time (s₁ + u) = 1 :=
          χ_time.one_of_mem_closedBall (Metric.ball_subset_closedBall hu_s)
        have hχ2 : χ_space (Φ (s₁, y₀) u).2 = 1 :=
          χ_space.one_of_mem_closedBall (Metric.ball_subset_closedBall hu_x)
        have hinv : smoothInvCut hη_pos (D (s₁ + u, (Φ (s₁, y₀) u).2)) =
            (D (s₁ + u, (Φ (s₁, y₀) u).2))⁻¹ := smoothInvCut_eq_inv hη_pos (le_of_lt hu_D)
        have hlin : HasDerivAt (fun r : ℝ => s₁ + r) 1 u := by
          simpa using (hasDerivAt_id u).const_add s₁
        have hα_u : HasFDerivAt (fun r : ℝ => α_ext (s₁ + r)) _ u :=
          ((hα_ext_cd.differentiable (by simp)) (s₁ + u)).hasFDerivAt.comp u hlin.hasFDerivAt
        have hpath_u : HasFDerivAt (fun r : ℝ => (α_ext (s₁ + r), (Φ (s₁, y₀) r).2)) _ u :=
          hα_u.prodMk hγ2_deriv.hasFDerivAt
        have hcomp := ((HasFDerivAt.comp (g := fun q : Euc d × Euc d => bregmanFn F q.1 q.2) u
            (hasFDerivAt_bregmanFn_prod hF2 (α_ext (s₁ + u)) (Φ (s₁, y₀) u).2)
            hpath_u).sub_const t).hasDerivAt
        refine hcomp.congr_deriv ?_
        simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, one_smul,
          fderiv_apply_one_eq_deriv, innerSL_apply_apply, V_cut, hχ1, hχ2, one_mul, hinv,
          real_inner_smul_right]
        rw [real_inner_comm _ ((Φ (s₁, y₀) u).2 - α_ext (s₁ + u))]
        change -A_ext (s₁ + u, (Φ (s₁, y₀) u).2) +
          (D (s₁ + u, (Φ (s₁, y₀) u).2))⁻¹ * A_ext (s₁ + u, (Φ (s₁, y₀) u).2) *
            ⟪gradient F (Φ (s₁, y₀) u).2 - gradient F (α_ext (s₁ + u)),
              gradient F (Φ (s₁, y₀) u).2 - gradient F (α_ext (s₁ + u))⟫ = 0
        rw [real_inner_self_eq_norm_sq,
          show ‖gradient F (Φ (s₁, y₀) u).2 - gradient F (α_ext (s₁ + u))‖ ^ 2 =
            D (s₁ + u, (Φ (s₁, y₀) u).2) from rfl]
        have hD_ne : D (s₁ + u, (Φ (s₁, y₀) u).2) ≠ 0 := (lt_trans hη_pos hu_D).ne'
        field_simp [hD_ne]
        ring
      have hconst := (convex_ball τ₁ r_τ).is_const_of_fderivWithin_eq_zero
        (fun u hu => (hg_deriv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hu)
            (hg_deriv u hu).differentiableAt]
          ext
          simp [(hg_deriv u hu).deriv])
        hτ_ball (Metric.mem_ball_self hr_τ)
      exact hconst.trans h0_τ₁
    have hpre : PreconnectedSpace K_u := Subtype.preconnectedSpace isPreconnected_uIcc
    have h0_mem : (⟨0, left_mem_uIcc⟩ : K_u) ∈ S_clop := by
      change g_curve 0 = 0
      simp [g_curve, Φ, ODE.globalSolution_zero, hy₀]
    rcases @isClopen_iff K_u _ hpre S_clop |>.mp ⟨hS_closed, hS_open⟩ with hemp | huniv
    · rw [hemp] at h0_mem; exact False.elim h0_mem
    · have hend : (⟨τ_end, right_mem_uIcc⟩ : K_u) ∈ S_clop := huniv ▸ trivial
      exact sub_eq_zero.mp hend
  let I₀ : Set ℝ := Metric.ball s₀ δ
  have hI₀_sub : I₀ ⊆ I := fun s hs =>
    hcb_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hs))
  refine ⟨I₀, Θ, Θ_inv, Metric.isOpen_ball, Metric.mem_ball_self hδ, hI₀_sub,
    hΘ_cd, hΘ_inv_cd, hΘ_s₀, fun s hs => ⟨hlinv s, hrinv s, ?_, ?_⟩⟩
  · have hmaps_fwd : Set.MapsTo (Θ s) (bregmanSphere F (α s₀) t) (bregmanSphere F (α s) t) := by
      intro x hx
      rw [mem_bregmanSphere_iff] at hx ⊢
      have hs₀_cb : s₀ ∈ Metric.closedBall s₀ δ := Metric.mem_closedBall_self hδ.le
      have hs_cb : s ∈ Metric.closedBall s₀ δ := Metric.ball_subset_closedBall hs
      rw [← hα_ext_eq s₀ hs₀_cb] at hx
      rw [← hα_ext_eq s hs_cb]
      have hpres := hflow_pres s₀ (Metric.mem_ball_self hδ) (s - s₀)
        (by rw [add_sub_cancel]; exact hs) x hx
      rwa [add_sub_cancel] at hpres
    have hmaps_bwd : Set.MapsTo (Θ_inv s) (bregmanSphere F (α s) t)
        (bregmanSphere F (α s₀) t) := by
      intro y hy
      rw [mem_bregmanSphere_iff] at hy ⊢
      have hs₀_cb : s₀ ∈ Metric.closedBall s₀ δ := Metric.mem_closedBall_self hδ.le
      have hs_cb : s ∈ Metric.closedBall s₀ δ := Metric.ball_subset_closedBall hs
      rw [← hα_ext_eq s hs_cb] at hy
      rw [← hα_ext_eq s₀ hs₀_cb]
      have hpres := hflow_pres s hs (s₀ - s)
        (by rw [add_sub_cancel]; exact Metric.mem_ball_self hδ) y hy
      rwa [add_sub_cancel] at hpres
    exact ⟨hmaps_fwd, (Function.LeftInverse.injective (hlinv s)).injOn,
      fun y hy => ⟨Θ_inv s y, hmaps_bwd hy, hrinv s y⟩⟩
  · intro y hy
    rw [mem_bregmanSphere_iff] at hy ⊢
    have hs₀_cb : s₀ ∈ Metric.closedBall s₀ δ := Metric.mem_closedBall_self hδ.le
    have hs_cb : s ∈ Metric.closedBall s₀ δ := Metric.ball_subset_closedBall hs
    rw [← hα_ext_eq s hs_cb] at hy
    rw [← hα_ext_eq s₀ hs₀_cb]
    have hpres := hflow_pres s hs (s₀ - s)
      (by rw [add_sub_cancel]; exact Metric.mem_ball_self hδ) y hy
    rwa [add_sub_cancel] at hpres

/-- Outward **Bregman unit normal** `(∇ F(x) - ∇ F(α)) / ‖∇ F(x) - ∇ F(α)‖` to the Bregman sphere
centered at `α` (`main.tex:3128–3143`). -/
noncomputable def bregmanUnitNormal {d : ℕ} (F : Euc d → ℝ) (α x : Euc d) : Euc d :=
  ‖gradient F x - gradient F α‖⁻¹ • (gradient F x - gradient F α)

/-- Definitional unfolding of `bregmanUnitNormal`. -/
theorem bregmanUnitNormal_def {d : ℕ} (F : Euc d → ℝ) (α x : Euc d) :
    bregmanUnitNormal F α x = ‖gradient F x - gradient F α‖⁻¹ • (gradient F x - gradient F α) := by
  rfl

/-- Pointwise evaluation formula for `bregmanUnitNormal`. -/
@[simp, grind =]
theorem bregmanUnitNormal_apply {d : ℕ} (F : Euc d → ℝ) (α x : Euc d) :
    bregmanUnitNormal F α x = ‖gradient F x - gradient F α‖⁻¹ • (gradient F x - gradient F α) := by
  rfl

/-- Unit norm of `bregmanUnitNormal F α x` on `bregmanSphere F α t` for `0 < t`. -/
theorem norm_bregmanUnitNormal {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {α x : Euc d} {t : ℝ} (ht : 0 < t) (hx : x ∈ bregmanSphere F α t) :
    ‖bregmanUnitNormal F α x‖ = 1 := by
  have hne : x ≠ α := fun h => by
    rw [mem_bregmanSphere_iff, h, bregmanFn_self] at hx; exact ht.ne' hx.symm
  let v := x - α
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ F) :=
    (contDiffOn_univ.mp (hF.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num))).differentiable
      one_ne_zero
  have hmono : ∀ s : ℝ, HasDerivAt (fun u : ℝ => fderiv ℝ F (α + u • v) v)
      (fderiv ℝ (fderiv ℝ F) (α + s • v) v v) s := fun s => by
    have hg_at : HasFDerivAt (fun z => fderiv ℝ F z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) (α + s • v)))
        (α + s • v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp _ (hfderiv_diff _).hasFDerivAt
    have hl : HasDerivAt (fun u : ℝ => α + u • v) v s := by
      simpa using (hasDerivAt_id s |>.smul_const v).const_add α
    exact hg_at.comp_hasDerivAt s hl
  have hlt := strictMono_of_hasDerivAt_pos hmono
    (fun s => hF_pd (α + s • v) v hv) zero_lt_one
  simp only [zero_smul, add_zero, one_smul, v, add_sub_cancel, ← inner_gradient_left] at hlt
  have hgnz : ‖gradient F x - gradient F α‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => by
    rw [sub_eq_zero.mp h] at hlt; exact lt_irrefl _ hlt
  rw [bregmanUnitNormal_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hgnz]

/-- **Normal Velocity Formula for Bregman Spheres (`prop:smoothvariationbregmanspheres-esoteric`,
Part (2), `eq:bregmanspherenormalvelocity-esoteric`, `main.tex:3105–3143`, proof `3323–3350`)**:
for any $C^2$ potential `F` with positive-definite Hessian, `0 < t`, and differentiable pin path
`α` and sphere path `x` (`∀ᶠ u in 𝓝 s, x u ∈ bregmanSphere F (α u) t`), the outward unit normal
`bregmanUnitNormal F (α s) (x s)` has unit norm (`0 < ‖gradient F (x s) - gradient F (α s)‖`) and
the outward normal velocity equals
`⟪fderiv ℝ (gradient F) (α s) (deriv α s), x s - α s⟫ / ‖gradient F (x s) - gradient F (α s)‖`
(equivalently with `fderiv ℝ (fderiv ℝ F) (α s) (deriv α s) (x s - α s)` in the numerator). -/
theorem bregmanSphere_normalVelocity {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ z (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) z v v)
    {α x : ℝ → Euc d} {s t : ℝ} (ht : 0 < t)
    (hα : DifferentiableAt ℝ α s) (hx : DifferentiableAt ℝ x s)
    (hmem : ∀ᶠ u in 𝓝 s, x u ∈ bregmanSphere F (α u) t) :
    0 < ‖gradient F (x s) - gradient F (α s)‖ ∧
      ‖bregmanUnitNormal F (α s) (x s)‖ = 1 ∧
      ⟪bregmanUnitNormal F (α s) (x s), deriv x s⟫ =
        ⟪fderiv ℝ (gradient F) (α s) (deriv α s), x s - α s⟫ /
          ‖gradient F (x s) - gradient F (α s)‖ ∧
      ⟪bregmanUnitNormal F (α s) (x s), deriv x s⟫ =
        fderiv ℝ (fderiv ℝ F) (α s) (deriv α s) (x s - α s) /
          ‖gradient F (x s) - gradient F (α s)‖ := by
  have hxs : x s ∈ bregmanSphere F (α s) t := hmem.self_of_nhds
  have hunit : ‖bregmanUnitNormal F (α s) (x s)‖ = 1 :=
    norm_bregmanUnitNormal hF hF_pd ht hxs
  have hgpos : 0 < ‖gradient F (x s) - gradient F (α s)‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    rw [bregmanUnitNormal_apply, h, norm_zero, inv_zero, zero_smul, norm_zero] at hunit
    exact zero_ne_one hunit
  have hev : (fun u : ℝ => bregmanFn F (α u) (x u) - t) =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
    hmem.mono fun u hu => sub_eq_zero.mpr (mem_bregmanSphere_iff.mp hu)
  have hd0 : HasDerivAt (fun u : ℝ => bregmanFn F (α u) (x u) - t) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  have hpath : HasFDerivAt (fun u : ℝ => (α u, x u)) _ s :=
    hα.hasFDerivAt.prodMk hx.hasFDerivAt
  have hd_chain := ((HasFDerivAt.comp (g := fun q : Euc d × Euc d => bregmanFn F q.1 q.2) s
    (hasFDerivAt_bregmanFn_prod hF (α s) (x s)) hpath).sub_const t).hasDerivAt
  have heq := hd_chain.unique hd0
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', fderiv_apply_one_eq_deriv,
    innerSL_apply_apply] at heq
  rw [real_inner_comm _ (x s - α s)] at heq
  have hinner_eq : ⟪gradient F (x s) - gradient F (α s), deriv x s⟫ =
      ⟪fderiv ℝ (gradient F) (α s) (deriv α s), x s - α s⟫ := by linarith
  have h1 : ⟪bregmanUnitNormal F (α s) (x s), deriv x s⟫ =
      ⟪fderiv ℝ (gradient F) (α s) (deriv α s), x s - α s⟫ /
        ‖gradient F (x s) - gradient F (α s)‖ := by
    rw [bregmanUnitNormal_apply, real_inner_smul_left, hinner_eq, inv_mul_eq_div]
  exact ⟨hgpos, hunit, h1, h1.trans (congrArg (· / _) (inner_fderiv_gradient_eq_hessian hF _ _ _))⟩

/-- Specialization of `bregmanSphere_normalVelocity` to `polyhedralLogSumExp` on open `I`. -/
theorem bregmanSphere_normalVelocity_polyhedral {d : ℕ} (ρ : Seminorm ℝ (Euc d))
    (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ)) {ε : ℝ} (hε : 0 < ε)
    {I : Set ℝ} (hI : IsOpen I) {α x : ℝ → Euc d} (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I)
    {s t : ℝ} (hs : s ∈ I) (ht : 0 < t) (hx : DifferentiableAt ℝ x s)
    (hmem : ∀ u ∈ I, x u ∈ bregmanSphere (polyhedralLogSumExp (polarVertices ρ hpoly) ε) (α u) t) :
    let F := polyhedralLogSumExp (polarVertices ρ hpoly) ε
    0 < ‖gradient F (x s) - gradient F (α s)‖ ∧
      ‖bregmanUnitNormal F (α s) (x s)‖ = 1 ∧
      ⟪bregmanUnitNormal F (α s) (x s), deriv x s⟫ =
        ⟪fderiv ℝ (gradient F) (α s) (deriv α s), x s - α s⟫ /
          ‖gradient F (x s) - gradient F (α s)‖ ∧
      ⟪bregmanUnitNormal F (α s) (x s), deriv x s⟫ =
        fderiv ℝ (fderiv ℝ F) (α s) (deriv α s) (x s - α s) /
          ‖gradient F (x s) - gradient F (α s)‖ :=
  bregmanSphere_normalVelocity
    ((polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) ε).of_le (by simp))
    (hessian_polyhedralLogSumExp_pos (polarVertices_nonempty ρ hpoly)
      (affineSpan_polarVertices_eq_top ρ hpoly) hε)
    ht
    (((hα.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn one_ne_zero).differentiableAt
      (hI.mem_nhds hs)) hx ((Filter.eventually_mem_set.mpr (hI.mem_nhds hs)).mono hmem)

end SmoothVariationFlowAndVelocity

end Papers.arxiv_2608_10476

