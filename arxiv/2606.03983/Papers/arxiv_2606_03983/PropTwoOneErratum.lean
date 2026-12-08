module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Pino Carmona, "Cylindrical
   generalized Ricci solitons in three dimensions", arXiv:2606.03983,
   https://arxiv.org/abs/2606.03983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03983.Prerequisites.Geometry.DifferentialGeometry.GeneralizedRicciSoliton
public import Papers.arxiv_2606_03983.CylindricalCurvature
public import Papers.arxiv_2606_03983.CylindricalMaxwell
public import TauCeti.Geometry.Manifold.Orientation.Basic

import PaperLib.Geometry.IndexTheory.HodgeChart
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

/-!
# Proposition 2.1: Positive Repair and Noncompact Counterexample

Formalization of Section 2 (`\label{prop:sgsolitonsaresgrs}`, `\eqref{eq:maxwellbeta}`,
`\eqref{eq:dilatonC}`) of Miguel Pino Carmona, *Cylindrical generalized Ricci solitons in three
dimensions* (`arXiv:2606.03983`), together with a noncompact 3-dimensional counterexample showing
that on noncompact manifolds neither `δ^g H + ι_{∇f} H = 0` nor constancy of the dilaton
functional `Δ^g f + |∇f|_g^2 - |H|_g^2` follows unconditionally from the steady gradient
generalized Ricci soliton equations alone.

## Main results

- `prop_sgsolitonsaresgrs_repaired`: on any oriented boundaryless preconnected steady gradient
  generalized Ricci soliton, `β := δ^g H + ι_{∇f} H` is closed, the differential of
  `Manifold.dilatonFunctional H f` satisfies `d(dilatonFunctional H f)_p(v) = ⟨β_p, ι_v H_p⟩`,
  and orthogonality `∀ p v, ⟨β_p, ι_v H_p⟩ = 0` suffices for constancy of `dilatonFunctional H f`.
- `prop_sgsolitonsaresgrs_compact`: on compact connected boundaryless manifolds, `β = 0` and
  `dilatonFunctional H f` is constant.
- `prop_sgsolitonsaresgrs_cartCyl`: for smooth diagonal cylindrical solitons on
  `TauCeti.WithMetric (cartCylMetric ...)`, `β = 0` and `dilatonFunctional` is constant (via
  `lemma_maxwell_cartCyl`).
- `not_dilaton_const_of_isSteadyGradientGeneralizedRicciSoliton`: explicit connected oriented
  boundaryless 3-dimensional noncompact steady gradient generalized Ricci soliton with `β ≠ 0` and
  non-constant `dilatonFunctional`.
-/

public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set TopologicalSpace Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti

noncomputable section

namespace Papers.arxiv_2606_03983

local instance instT2SpaceWithMetricR3Prop
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)} :
    T2Space (TauCeti.WithMetric g) :=
  (TauCeti.WithMetric.homeomorph _).symm.t2Space

/-! ### Part 1: Repaired Positive Statements for Proposition 2.1 -/

/-- **Repaired Proposition 2.1**: on any oriented boundaryless
preconnected Riemannian manifold `(M, g)` of dimension `m = 2 + 1 + l`, any steady gradient
generalized Ricci soliton `(H, f)` satisfies:
1. the gauge 2-form `β := δ^g H + ι_{∇f} H` is closed (`\eqref{eq:maxwellbeta}`);
2. `d(dilatonFunctional H f)_p(v) = ⟨β_p, ι_v H_p⟩` at every point `p` and tangent vector `v`;
3. sharp sufficiency: if `⟨β_p, ι_v H_p⟩ = 0` for all `p, v`, then `dilatonFunctional H f` is
   constant on `M`. -/
theorem prop_sgsolitonsaresgrs_repaired
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Hsp : Type*} [TopologicalSpace Hsp] {I : ModelWithCorners ℝ E Hsp} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Hsp M] [T2Space M] [IsManifold I ∞ M]
    [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m)) (hm : 2 + 1 + l = m)
    (H : SmoothForm I M ℝ 3) (f : M → ℝ)
    (hsol : Manifold.IsSteadyGradientGeneralizedRicciSoliton I o hm H f) :
    TauCeti.mextDerivₗ I 2 (SmoothForm.codifferential o hm H +
      ⟨RoughForm.interior (mgradient I f) H.1, (H.isSmoothForm.interior (by
        let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
        exact contMDiff_mgradient (n := ∞) hsol.contMDiff)).mem_smoothBundleForms⟩) = 0 ∧
      (∀ (p : M) (v : TangentSpace I p),
        mvfderiv I (Manifold.dilatonFunctional H f) p v =
          TauCeti.alternatingFormInner (TangentSpace I p) 2
            ((SmoothForm.codifferential o hm H).1 p +
              RoughForm.interior (mgradient I f) H.1 p)
            (ContinuousAlternatingMap.curryLeft (H.1 p) v)) ∧
      ((∀ (p : M) (v : TangentSpace I p),
        TauCeti.alternatingFormInner (TangentSpace I p) 2
          ((SmoothForm.codifferential o hm H).1 p +
            RoughForm.interior (mgradient I f) H.1 p)
          (ContinuousAlternatingMap.curryLeft (H.1 p) v) = 0) →
        ∃ C : ℝ, ∀ x : M, Manifold.dilatonFunctional H f x = C) := by
  refine ⟨hsol.isClosed_codifferential_add_interior, hsol.mvfderiv_dilaton_eq_inner, fun h0 ↦ ?_⟩
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hdiff : MDifferentiable I 𝓘(ℝ) (Manifold.dilatonFunctional H f) := fun p ↦ by
    rw [show Manifold.dilatonFunctional H f =
        (-laplaceBeltrami I f + fun y ↦ ‖mgradient I f y‖ ^ 2) -
          Manifold.threeFormNormSq I H from funext fun y ↦ Manifold.dilatonFunctional_def H f y]
    exact (((contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl (by simp)
        hsol.contMDiff).mdifferentiableAt (by simp)).neg.add
      ((contMDiff_norm_sq_mgradient (n := ∞) hsol.contMDiff).mdifferentiableAt (by simp))).sub
      (Manifold.mdifferentiableAt_threeFormNormSq H p)
  have hconst : ∀ x y : M, Manifold.dilatonFunctional H f x = Manifold.dilatonFunctional H f y :=
    hdiff.apply_eq_of_mfderiv_eq_zero (fun z ↦ by
      ext w
      simpa [mvfderiv] using (hsol.mvfderiv_dilaton_eq_inner z w).trans (h0 z w))
  by_cases hne : Nonempty M
  · obtain ⟨x₀⟩ := hne
    exact ⟨Manifold.dilatonFunctional H f x₀, fun x ↦ hconst x x₀⟩
  · exact ⟨0, fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- **Compact case of Proposition 2.1**: on any compact preconnected oriented boundaryless
steady gradient generalized Ricci soliton, `δ^g H + ι_{∇f} H = 0` and `dilatonFunctional H f`
is globally constant. -/
theorem prop_sgsolitonsaresgrs_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Hsp : Type*} [TopologicalSpace Hsp] {I : ModelWithCorners ℝ E Hsp} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Hsp M] [T2Space M] [IsManifold I ∞ M]
    [CompactSpace M] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m)) (hm : 2 + 1 + l = m)
    (H : SmoothForm I M ℝ 3) (f : M → ℝ)
    (hsol : Manifold.IsSteadyGradientGeneralizedRicciSoliton I o hm H f) :
    (SmoothForm.codifferential o hm H +
      ⟨RoughForm.interior (mgradient I f) H.1, (H.isSmoothForm.interior (by
        let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
        exact contMDiff_mgradient (n := ∞) hsol.contMDiff)).mem_smoothBundleForms⟩ = 0) ∧
      (∃ C : ℝ, ∀ x : M, Manifold.dilatonFunctional H f x = C) := by
  refine ⟨hsol.codifferential_add_interior_eq_zero, ?_⟩
  by_cases hne : Nonempty M
  · obtain ⟨x₀⟩ := hne
    exact ⟨Manifold.dilatonFunctional H f x₀, fun x ↦ hsol.dilaton_eq_const_of_compactSpace x x₀⟩
  · exact ⟨0, fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- **Diagonal cylindrical case of Proposition 2.1**: any smooth diagonal cylindrical steady
gradient generalized Ricci soliton on `TauCeti.WithMetric (cartCylMetric φ ψ ...)` satisfies
`δ^g H + ι_{∇f} H = 0` (by `lemma_maxwell_cartCyl`) and has constant `dilatonFunctional`. -/
theorem prop_sgsolitonsaresgrs_cartCyl {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    (h f : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (h3 : AxisThreeFormSmoothCond h)
    (hf : ContDiff ℝ ∞ f) (hpot : AxisPotentialSmoothCond f)
    (hsol : Manifold.IsSteadyGradientGeneralizedRicciSoliton 𝓘(ℝ, ℝ × ℝ × ℝ)
      (cartCylOrientation hφ hψ hcond) (show 2 + 1 + 0 = 3 by rfl)
      (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)
      (cartCylPotentialWithMetric hφ hψ hcond f hf hpot)) :
    (SmoothForm.codifferential (cartCylOrientation hφ hψ hcond) (show 2 + 1 + 0 = 3 by rfl)
      (cartCylThreeFormWithMetric hφ hψ hcond h hh h3) +
      ⟨RoughForm.interior (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ)
        (cartCylPotentialWithMetric hφ hψ hcond f hf hpot))
        (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1,
        ((cartCylThreeFormWithMetric hφ hψ hcond h hh h3).isSmoothForm.interior (by
          let _ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) (∞ + 1)
              (TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond)) := by
            simpa using (inferInstance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
              (TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond)))
          exact contMDiff_mgradient (n := ∞) hsol.contMDiff)).mem_smoothBundleForms⟩ = 0) ∧
      (∃ C : ℝ, ∀ x : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond),
        Manifold.dilatonFunctional (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)
          (cartCylPotentialWithMetric hφ hψ hcond f hf hpot) x = C) := by
  let g := cartCylMetric φ ψ hφ hψ hcond
  have hmax : (SmoothForm.hodgeLaplacian (cartCylOrientation hφ hψ hcond)
      (show 3 + 0 = 3 by rfl) (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)).1 +
      TauCeti.mlieDerivForm (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ)
        (cartCylPotentialWithMetric hφ hψ hcond f hf hpot))
        (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1 = 0 :=
    congrArg Subtype.val hsol.maxwell_eq
  have hgauge_val := lemma_maxwell_cartCyl hφ hψ hcond h f hh h3 hf hpot hmax
  have hgauge : SmoothForm.codifferential (cartCylOrientation hφ hψ hcond)
      (show 2 + 1 + 0 = 3 by rfl) (cartCylThreeFormWithMetric hφ hψ hcond h hh h3) +
      ⟨RoughForm.interior (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ)
        (cartCylPotentialWithMetric hφ hψ hcond f hf hpot))
        (cartCylThreeFormWithMetric hφ hψ hcond h hh h3).1,
        ((cartCylThreeFormWithMetric hφ hψ hcond h hh h3).isSmoothForm.interior (by
          let _ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) (∞ + 1) (TauCeti.WithMetric g) := by
            simpa using (inferInstance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (TauCeti.WithMetric g))
          exact contMDiff_mgradient (n := ∞) hsol.contMDiff)).mem_smoothBundleForms⟩ = 0 :=
    Subtype.ext hgauge_val
  have : PreconnectedSpace (TauCeti.WithMetric g) := ⟨by
    rw [← (TauCeti.WithMetric.homeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) g).symm.surjective.range_eq,
      ← Set.image_univ]
    exact isPreconnected_univ.image _
      (TauCeti.WithMetric.homeomorph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) g).symm.continuous.continuousOn⟩
  let x₀ : TauCeti.WithMetric g := TauCeti.WithMetric.toWithMetric g (0, 0, 0)
  exact ⟨hgauge, Manifold.dilatonFunctional (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)
    (cartCylPotentialWithMetric hφ hψ hcond f hf hpot) x₀,
    fun x ↦ hsol.dilaton_eq_const hgauge x x₀⟩

/-! ### Part 2: Noncompact 3D Counterexample (`β ≠ 0` and non-constant dilaton) -/

private abbrev R3 := ℝ × ℝ × ℝ
private abbrev J3 := 𝓘(ℝ, R3)

private lemma finrank_R3 : Module.finrank ℝ R3 = 3 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]

private def counterexVF (x : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (x.2.1,
   x.2.1 * x.2.2.1 - 2 * x.2.1 ^ 2 - (1 / 2 : ℝ) * x.2.2.2 ^ 2,
   2 * x.2.1 * x.2.2.1 - 2 * x.2.1 ^ 2 - (1 / 2 : ℝ) * x.2.2.2 ^ 2,
   x.2.2.2 * x.2.2.1 - Real.exp (-2 * x.1))

private lemma contDiff_counterexVF : ContDiff ℝ ∞ counterexVF := by
  have hp : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ ↦ x.1 := contDiff_fst
  have hw : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.1 := contDiff_fst.comp contDiff_snd
  have hg : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ ↦
      x.2.1 * x.2.2.1 - 2 * x.2.1 ^ 2 - (1 / 2 : ℝ) * x.2.2.2 ^ 2 :=
    ((hw.mul hg).sub (contDiff_const.mul (hw.pow 2))).sub (contDiff_const.mul (hu.pow 2))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ ↦
      2 * x.2.1 * x.2.2.1 - 2 * x.2.1 ^ 2 - (1 / 2 : ℝ) * x.2.2.2 ^ 2 :=
    (((contDiff_const.mul hw).mul hg).sub (contDiff_const.mul (hw.pow 2))).sub
      (contDiff_const.mul (hu.pow 2))
  have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2 * x.2.2.1 - Real.exp (-2 * x.1) :=
    (hu.mul hg).sub (Real.contDiff_exp.comp (contDiff_const.mul hp))
  exact hw.prodMk (h1.prodMk (h2.prodMk h3))

private lemma exists_counterex_profiles :
    ∃ (δ : ℝ) (p w g u : ℝ → ℝ),
      0 < δ ∧ p 0 = 0 ∧ w 0 = 0 ∧ g 0 = 0 ∧ u 0 = 1 ∧
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ u ∧
      (∀ t ∈ Ioo (-δ) δ,
        deriv p t = w t ∧
        deriv w t = w t * g t - 2 * w t ^ 2 - (1 / 2 : ℝ) * u t ^ 2 ∧
        deriv g t = 2 * w t * g t - 2 * w t ^ 2 - (1 / 2 : ℝ) * u t ^ 2 ∧
        deriv u t = u t * g t - Real.exp (-2 * p t)) := by
  obtain ⟨α, hα0, ε, hε, hαd⟩ :=
    (contDiff_counterexVF.contDiffAt.of_le
      (by simp)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (x₀ := (0, 0, 0, 1)) 0
  have hαd' : ∀ t ∈ Ioo (-ε) ε, HasDerivAt α (counterexVF (α t)) t := by
    intro t ht; exact hαd t (by simpa using ht)
  have hα_n : ∀ n : ℕ, ContDiffOn ℝ n α (Ioo (-ε) ε) := by
    intro n
    induction n with
    | zero =>
      exact contDiffOn_zero.mpr fun t ht ↦ (hαd' t ht).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_add_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht ↦ (hαd' t ht).differentiableAt.differentiableWithinAt,
        fun hω ↦ absurd hω (by simp), ?_⟩
      exact ((contDiff_counterexVF.of_le (by simp)).comp_contDiffOn ih).congr fun t ht ↦
        (hαd' t ht).deriv
  have hα_smooth : ContDiffOn ℝ ∞ α (Ioo (-ε) ε) := contDiffOn_infty.mpr hα_n
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let χ : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 - (t / δ) ^ 2)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.div_const δ).pow 2))
  have hχ_one : ∀ t : ℝ, |t| ≤ δ → χ t = 1 := fun t ht ↦ by
    apply Real.smoothTransition.one_of_one_le
    have hsq : (t / δ) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hδ), ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg t]) ht
    linarith
  have hχ_zero : ∀ t : ℝ, (3 / 2 : ℝ) * δ < |t| → χ t = 0 := fun t ht ↦ by
    apply Real.smoothTransition.zero_of_nonpos
    have hsq : 2 < (t / δ) ^ 2 := by
      rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hδ)]
      have h1 : ((3 / 2 : ℝ) * δ) ^ 2 < |t| ^ 2 := by nlinarith [abs_nonneg t]
      rw [sq_abs] at h1
      nlinarith [sq_pos_of_pos hδ]
    linarith
  let α_ext : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ χ t • α t
  have hα_ext_in : ContDiffOn ℝ ∞ α_ext (Ioo (-(2 * δ)) (2 * δ)) :=
    hχ.contDiffOn.smul (hα_smooth.mono (Ioo_subset_Ioo (by dsimp only [δ]; linarith)
      (by dsimp only [δ]; linarith)))
  have hopen_out : IsOpen {t : ℝ | (3 / 2 : ℝ) * δ < |t|} :=
    isOpen_lt continuous_const continuous_abs
  have hα_ext_out : ContDiffOn ℝ ∞ α_ext {t : ℝ | (3 / 2 : ℝ) * δ < |t|} :=
    (contDiffOn_const (c := (0 : ℝ × ℝ × ℝ × ℝ))).congr fun t ht ↦ by
      simp [α_ext, hχ_zero t ht]
  have hα_ext : ContDiff ℝ ∞ α_ext := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : |t| < 2 * δ
    · exact hα_ext_in.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp ht))
    · push Not at ht
      exact hα_ext_out.contDiffAt (hopen_out.mem_nhds (show (3 / 2 : ℝ) * δ < |t| by linarith))
  have hα_eq_on : ∀ t ∈ Ioo (-δ) δ, α_ext t = α t := fun t ht ↦ by
    have habs : |t| ≤ δ := (abs_lt.mpr ht).le
    simp [α_ext, hχ_one t habs]
  have hα_ext_d : ∀ t ∈ Ioo (-δ) δ, HasDerivAt α_ext (counterexVF (α_ext t)) t := by
    intro t ht
    have ht_eps : t ∈ Ioo (-ε) ε := Ioo_subset_Ioo (by dsimp only [δ]; linarith)
      (by dsimp only [δ]; linarith) ht
    have hev : α_ext =ᶠ[𝓝 t] α := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hα_eq_on s hs
    rw [hα_eq_on t ht]
    exact (hαd' t ht_eps).congr_of_eventuallyEq hev
  let π₁ : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  let π₂ : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
  let π₃ : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  let π₄ : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  refine ⟨δ, π₁ ∘ α_ext, π₂ ∘ α_ext, π₃ ∘ α_ext, π₄ ∘ α_ext, hδ, ?_, ?_, ?_, ?_,
    π₁.contDiff.comp hα_ext, π₂.contDiff.comp hα_ext, π₃.contDiff.comp hα_ext,
    π₄.contDiff.comp hα_ext, fun t ht ↦ ?_⟩
  · simp [π₁, hα_eq_on 0 ⟨neg_lt_zero.mpr hδ, hδ⟩, hα0]
  · simp [π₂, hα_eq_on 0 ⟨neg_lt_zero.mpr hδ, hδ⟩, hα0]
  · simp [π₃, hα_eq_on 0 ⟨neg_lt_zero.mpr hδ, hδ⟩, hα0]
  · simp [π₄, hα_eq_on 0 ⟨neg_lt_zero.mpr hδ, hδ⟩, hα0]
  · have hd := hα_ext_d t ht
    refine ⟨(π₁.hasFDerivAt.comp_hasDerivAt t hd).deriv,
      (π₂.hasFDerivAt.comp_hasDerivAt t hd).deriv,
      (π₃.hasFDerivAt.comp_hasDerivAt t hd).deriv,
      (π₄.hasFDerivAt.comp_hasDerivAt t hd).deriv⟩

private lemma laplaceBeltrami_comp_of_isLocalRiemannianIsometry
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace R3 M₁] [IsManifold J3 2 M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace J3 x)]
    [IsContMDiffRiemannianBundle J3 1 R3 (fun x : M₁ ↦ TangentSpace J3 x)]
    [TopologicalSpace M₂] [ChartedSpace R3 M₂] [IsManifold J3 2 M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace J3 y)]
    [IsContMDiffRiemannianBundle J3 1 R3 (fun y : M₂ ↦ TangentSpace J3 y)]
    {f : M₁ → M₂} (hf : TauCeti.IsLocalRiemannianIsometry J3 J3 f)
    {u : M₂ → ℝ} {x : M₁} (hu : ContMDiffAt J3 𝓘(ℝ) 2 u (f x)) :
    TauCeti.Manifold.laplaceBeltrami J3 (u ∘ f) x =
      TauCeti.Manifold.laplaceBeltrami J3 u (f x) := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace J3 x)
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian J3 (u ∘ f) x b,
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian J3 u (f x) (b.map e)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OrthonormalBasis.map_apply, he, hf.hessian_comp hu]

private lemma threeFormCircProd_mpullback
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace R3 M₁] [IsManifold J3 ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace J3 x)]
    [TopologicalSpace M₂] [ChartedSpace R3 M₂] [IsManifold J3 ∞ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace J3 y)]
    {f : M₁ → M₂} (hf : TauCeti.IsLocalRiemannianIsometry J3 J3 f)
    (HM : SmoothForm J3 M₂ ℝ 3) (x : M₁) (u v : TangentSpace J3 x) :
    Manifold.threeFormCircProd J3 (SmoothForm.mpullback f hf.contMDiff HM) x u v =
      Manifold.threeFormCircProd J3 HM (f x) (mfderiv J3 J3 f x u) (mfderiv J3 J3 f x v) := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  have hmp : (SmoothForm.mpullback f hf.contMDiff HM).1 x =
      (HM.1 (f x)).compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap := by
    ext y
    rw [SmoothForm.mpullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; ext i; exact (he (y i)).symm
  rw [Manifold.threeFormCircProd_def, Manifold.threeFormCircProd_def, hmp,
    ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,
    ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,
    show (e.toLinearIsometry.toContinuousLinearMap u : TangentSpace J3 (f x)) =
      mfderiv J3 J3 f x u from he u,
    show (e.toLinearIsometry.toContinuousLinearMap v : TangentSpace J3 (f x)) =
      mfderiv J3 J3 f x v from he v]
  exact TauCeti.HodgeLocal.alternatingFormInner_comp_linearIsometryEquiv e _ _

private lemma threeFormNormSq_mpullback
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace R3 M₁] [IsManifold J3 ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace J3 x)]
    [TopologicalSpace M₂] [ChartedSpace R3 M₂] [IsManifold J3 ∞ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace J3 y)]
    {f : M₁ → M₂} (hf : TauCeti.IsLocalRiemannianIsometry J3 J3 f)
    (HM : SmoothForm J3 M₂ ℝ 3) (x : M₁) :
    Manifold.threeFormNormSq J3 (SmoothForm.mpullback f hf.contMDiff HM) x =
      Manifold.threeFormNormSq J3 HM (f x) := by
  rw [Manifold.threeFormNormSq_def, Manifold.threeFormNormSq_def, SmoothForm.coe_mpullback]
  exact TauCeti.HodgeLocal.alternatingFormInner_mpullback hf HM.1 HM.1 x

private lemma counterex_diagModel_einstein
    {Φ f h w g u : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ_pos : ∀ t, 0 < Φ t)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (q : DiagModelManifold hΦ hΦ hΦ_pos hΦ_pos)
    (hΦ1 : deriv Φ q.ofWithMetric.1 = w q.ofWithMetric.1 * Φ q.ofWithMetric.1)
    (hΦ2 : iteratedDeriv 2 Φ q.ofWithMetric.1 =
      (deriv w q.ofWithMetric.1 + w q.ofWithMetric.1 ^ 2) * Φ q.ofWithMetric.1)
    (hf1 : deriv f q.ofWithMetric.1 = g q.ofWithMetric.1)
    (hf2 : iteratedDeriv 2 f q.ofWithMetric.1 = deriv g q.ofWithMetric.1)
    (hh_div : h q.ofWithMetric.1 / (Φ q.ofWithMetric.1 * Φ q.ofWithMetric.1) = u q.ofWithMetric.1)
    (hw_eq : deriv w q.ofWithMetric.1 =
      w q.ofWithMetric.1 * g q.ofWithMetric.1 - 2 * w q.ofWithMetric.1 ^ 2 -
        (1 / 2 : ℝ) * u q.ofWithMetric.1 ^ 2)
    (hg_eq : deriv g q.ofWithMetric.1 =
      2 * w q.ofWithMetric.1 * g q.ofWithMetric.1 - 2 * w q.ofWithMetric.1 ^ 2 -
        (1 / 2 : ℝ) * u q.ofWithMetric.1 ^ 2)
    (a b : TangentSpace J3 q) :
    (CovariantDerivative.leviCivitaConnection J3
        (DiagModelManifold hΦ hΦ hΦ_pos hΦ_pos)).ricciTensor q a b +
      hessian J3 (fun y : DiagModelManifold hΦ hΦ hΦ_pos hΦ_pos ↦ f y.ofWithMetric.1) q a b -
      (1 / 2 : ℝ) * Manifold.threeFormCircProd J3
        (diagModelThreeForm hΦ hΦ hΦ_pos hΦ_pos h hh) q a b = 0 := by
  rw [diagModel_ricciTensor_eq hΦ hΦ hΦ_pos hΦ_pos q a b,
    diagModel_hessian_radial hΦ hΦ hΦ_pos hΦ_pos hf q a b,
    diagModel_threeFormCircProd_eq hΦ hΦ hΦ_pos hΦ_pos h hh q a b,
    diagModel_inner hΦ hΦ hΦ_pos hΦ_pos q a b]
  rw [hΦ1, hΦ2, hf1, hf2, hh_div, hw_eq, hg_eq]
  field_simp [(hΦ_pos q.ofWithMetric.1).ne']
  ring

private lemma counterex_diagModel_dilaton
    {Φ f h w g u : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ_pos : ∀ t, 0 < Φ t)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (q : DiagModelManifold hΦ hΦ hΦ_pos hΦ_pos)
    (hΦ1 : deriv Φ q.ofWithMetric.1 = w q.ofWithMetric.1 * Φ q.ofWithMetric.1)
    (hf1 : deriv f q.ofWithMetric.1 = g q.ofWithMetric.1)
    (hf2 : iteratedDeriv 2 f q.ofWithMetric.1 = deriv g q.ofWithMetric.1)
    (hh_div : h q.ofWithMetric.1 / (Φ q.ofWithMetric.1 * Φ q.ofWithMetric.1) = u q.ofWithMetric.1)
    (hg_eq : deriv g q.ofWithMetric.1 =
      2 * w q.ofWithMetric.1 * g q.ofWithMetric.1 - 2 * w q.ofWithMetric.1 ^ 2 -
        (1 / 2 : ℝ) * u q.ofWithMetric.1 ^ 2) :
    Manifold.dilatonFunctional (diagModelThreeForm hΦ hΦ hΦ_pos hΦ_pos h hh)
        (fun y : DiagModelManifold hΦ hΦ hΦ_pos hΦ_pos ↦ f y.ofWithMetric.1) q =
      2 * w q.ofWithMetric.1 ^ 2 - 4 * w q.ofWithMetric.1 * g q.ofWithMetric.1 +
        g q.ofWithMetric.1 ^ 2 - (1 / 2 : ℝ) * u q.ofWithMetric.1 ^ 2 := by
  rw [Manifold.dilatonFunctional_def,
    diagModel_laplaceBeltrami_radial hΦ hΦ hΦ_pos hΦ_pos hf q,
    diagModel_norm_sq_mgradient_radial hΦ hΦ hΦ_pos hΦ_pos hf q,
    diagModel_threeFormNormSq_eq hΦ hΦ hΦ_pos hΦ_pos h hh q,
    hΦ1, hf1, hf2, hh_div, hg_eq]
  field_simp [(hΦ_pos q.ofWithMetric.1).ne']
  ring

private lemma isLocalRiemannianIsometry_subtype_val
    {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J3 x)]
    (U : Opens M) :
    TauCeti.IsLocalRiemannianIsometry J3 J3 (Subtype.val : U → M) where
  contMDiff := contMDiff_subtype_val
  isInvertible_mfderiv x :=
    ⟨TauCeti.Manifold.tangentSpaceOpenEquiv x, (TauCeti.Manifold.mfderiv_subtype_val x).symm⟩
  inner_mfderiv x v w := by
    rw [TauCeti.Manifold.inner_tangentSpace_open, TauCeti.Manifold.mfderiv_subtype_val x]
    rfl

private lemma maxwell_mpullback_open
    {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold J3 ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J3 x)]
    [IsContMDiffRiemannianBundle J3 ∞ R3 (fun x : M ↦ TangentSpace J3 x)]
    (U : Opens M) (oM : TauCeti.Manifold.Orientation J3 M (Fin 3))
    (oU : TauCeti.Manifold.Orientation J3 U (Fin 3))
    (hoU : ∀ x : U, oU.IsOrientationPreservingAt oM Subtype.val x)
    (HM : SmoothForm J3 M ℝ 3) {fM : M → ℝ} (hfM : ContMDiff J3 𝓘(ℝ) ∞ fM)
    (hM_max : ∀ q ∈ U,
      (SmoothForm.hodgeLaplacian oM (show 3 + 0 = 3 by rfl) HM).1 q +
        TauCeti.mlieDerivForm (mgradient J3 fM) HM.1 q = 0) :
    let HU : SmoothForm J3 U ℝ 3 := SmoothForm.mpullback Subtype.val contMDiff_subtype_val HM
    let fU : U → ℝ := fM ∘ Subtype.val
    have hfU : ContMDiff J3 𝓘(ℝ) ∞ fU := hfM.comp contMDiff_subtype_val
    SmoothForm.hodgeLaplacian oU (show 2 + 1 + 0 = 3 by rfl) HU +
      ⟨TauCeti.mlieDerivForm (mgradient J3 fU) HU.1,
        SmoothForm.mlieDerivForm_mem_smoothBundleForms HU (by
          let _ : IsManifold J3 (∞ + 1) U := IsManifold.of_le (n := ∞) (by simp)
          exact contMDiff_mgradient (n := ∞) hfU)⟩ = 0 := by
  intro HU fU hfU
  have hval := isLocalRiemannianIsometry_subtype_val U
  have hM_closed : HM.IsClosed := SmoothForm.isClosed_of_finrank_le (by rw [finrank_R3]) HM
  have hU_closed : HU.IsClosed := SmoothForm.isClosed_of_finrank_le (by rw [finrank_R3]) HU
  let _ : IsManifold J3 (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J3 (∞ + 1) U := IsManifold.of_le (n := ∞) (by simp)
  let ιM : SmoothForm J3 M ℝ 2 := ⟨RoughForm.interior (mgradient J3 fM) HM.1,
    (HM.isSmoothForm.interior (contMDiff_mgradient (n := ∞) hfM)).mem_smoothBundleForms⟩
  have hιU : (SmoothForm.mpullback Subtype.val contMDiff_subtype_val ιM).1 =
      RoughForm.interior (mgradient J3 fU) HU.1 := by
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
    exact TauCeti.mpullback_interior Subtype.val (mgradient J3 fU) (mgradient J3 fM) HM.1
      fun x ↦ hval.mfderiv_mgradient_comp (hfM.mdifferentiable (by simp) x.1)
  have hlie : TauCeti.mlieDerivForm (mgradient J3 fU) HU.1 =
      TauCeti.mpullback J3 J3 (Subtype.val : U → M)
        (TauCeti.mlieDerivForm (mgradient J3 fM) HM.1) := by
    rw [SmoothForm.mlieDerivForm_eq_mextDeriv_interior
        ((contMDiff_mgradient (n := ∞) hfU).mdifferentiable (by simp)) hU_closed,
      ← hιU, ← TauCeti.mextDerivₗ_apply J3 2,
      SmoothForm.mextDerivₗ_mpullback Subtype.val contMDiff_subtype_val 2 ιM,
      SmoothForm.coe_mpullback, TauCeti.mextDerivₗ_apply,
      ← SmoothForm.mlieDerivForm_eq_mextDeriv_interior
        ((contMDiff_mgradient (n := ∞) hfM).mdifferentiable (by simp)) hM_closed]
  have hlap : (SmoothForm.hodgeLaplacian oU (show 3 + 0 = 3 by rfl) HU).1 =
      TauCeti.mpullback J3 J3 (Subtype.val : U → M)
        (SmoothForm.hodgeLaplacian oM (show 3 + 0 = 3 by rfl) HM).1 := by
    rw [← SmoothForm.coe_mpullback Subtype.val contMDiff_subtype_val,
      TauCeti.HodgeLocal.mpullback_hodgeLaplacian hval (show 3 + 0 = 3 by rfl) hoU HM]
  apply Subtype.ext
  rw [SmoothForm.add_toRoughForm, ZeroMemClass.coe_zero]
  funext x
  change (SmoothForm.hodgeLaplacian oU (show 3 + 0 = 3 by rfl) HU).1 x +
    TauCeti.mlieDerivForm (mgradient J3 fU) HU.1 x = 0
  rw [hlap, hlie]
  ext v
  have hx := congrArg (fun α : TangentSpace J3 x.1 [⋀^Fin 3]→L[ℝ] ℝ ↦
    α (fun i ↦ mfderiv J3 J3 (Subtype.val : U → M) x (v i))) (hM_max x.1 x.2)
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hx
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
    TauCeti.mpullback_apply, TauCeti.mpullback_apply]
  exact hx

private lemma dilatonFunctional_mpullback_open
    {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold J3 ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J3 x)]
    [IsContMDiffRiemannianBundle J3 ∞ R3 (fun x : M ↦ TangentSpace J3 x)]
    (U : Opens M) (HM : SmoothForm J3 M ℝ 3) {fM : M → ℝ}
    (hfM : ContMDiff J3 𝓘(ℝ) ∞ fM) (x : U) :
    Manifold.dilatonFunctional (SmoothForm.mpullback (Subtype.val : U → M)
      contMDiff_subtype_val HM) (fM ∘ Subtype.val) x =
      Manifold.dilatonFunctional HM fM x.1 := by
  have hval := isLocalRiemannianIsometry_subtype_val U
  have : IsManifold J3 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J3 2 U := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J3 1 R3 (fun x : M ↦ TangentSpace J3 x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J3 1 R3 (fun x : U ↦ TangentSpace J3 x) :=
    TauCeti.Manifold.instIsContMDiffRiemannianBundleOpen U
  have hlap_eq : laplaceBeltrami J3 (fM ∘ Subtype.val) x = laplaceBeltrami J3 fM x.1 :=
    laplaceBeltrami_comp_of_isLocalRiemannianIsometry hval ((hfM.of_le (by simp)) x.1)
  have hmg : mfderiv J3 J3 (Subtype.val : U → M) x (mgradient J3 (fM ∘ Subtype.val) x) =
      mgradient J3 fM x.1 :=
    hval.mfderiv_mgradient_comp (hfM.mdifferentiable (by simp) x.1)
  have hin : inner ℝ (mgradient J3 (fM ∘ Subtype.val) x)
        (mgradient J3 (fM ∘ Subtype.val) x) =
      inner ℝ (mgradient J3 fM x.1) (mgradient J3 fM x.1) := by
    rw [← hval.inner_mfderiv x, hmg]
  have hgrad_eq : ‖mgradient J3 (fM ∘ Subtype.val) x‖ ^ 2 = ‖mgradient J3 fM x.1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hin]
  have hnorm_eq : Manifold.threeFormNormSq J3 (SmoothForm.mpullback Subtype.val
      contMDiff_subtype_val HM) x = Manifold.threeFormNormSq J3 HM x.1 :=
    threeFormNormSq_mpullback hval HM x
  rw [Manifold.dilatonFunctional_def, Manifold.dilatonFunctional_def,
    hlap_eq, hgrad_eq, hnorm_eq]

private lemma counterex_slab_witness
    {δ : ℝ} (hδ : 0 < δ) {Φ f_ext h_ext w g u : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦ_pos : ∀ t, 0 < Φ t)
    (hf_ext : ContDiff ℝ ∞ f_ext) (hh_ext : ContDiff ℝ ∞ h_ext)
    (hΦ1 : ∀ t ∈ Ioo (-δ) δ, deriv Φ t = w t * Φ t)
    (hΦ2 : ∀ t ∈ Ioo (-δ) δ, iteratedDeriv 2 Φ t = (deriv w t + w t ^ 2) * Φ t)
    (hf1 : ∀ t, deriv f_ext t = g t)
    (hf2 : ∀ t, iteratedDeriv 2 f_ext t = deriv g t)
    (hh_div : ∀ t, h_ext t / (Φ t * Φ t) = u t)
    (hw_eq : ∀ t ∈ Ioo (-δ) δ, deriv w t = w t * g t - 2 * w t ^ 2 - (1 / 2 : ℝ) * u t ^ 2)
    (hg_eq : ∀ t ∈ Ioo (-δ) δ, deriv g t = 2 * w t * g t - 2 * w t ^ 2 - (1 / 2 : ℝ) * u t ^ 2)
    (hmax_ode : ∀ t ∈ Ioo (-δ) δ, -deriv u t * (Φ t * Φ t) + h_ext t * g t = 1)
    (hψ_nonconst : ∀ c : ℝ, ∃ t ∈ Ioo (-δ) δ,
      2 * w t ^ 2 - 4 * w t * g t + g t ^ 2 - (1 / 2 : ℝ) * u t ^ 2 ≠ c) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (ℝ × ℝ × ℝ) M)
      (_ : T2Space M) (_ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ M) (_ : ConnectedSpace M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x))
      (o : TauCeti.Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) M (Fin 3))
      (H : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) M ℝ 3) (f : M → ℝ),
      Manifold.IsSteadyGradientGeneralizedRicciSoliton 𝓘(ℝ, ℝ × ℝ × ℝ) o
        (show 2 + 1 + 0 = 3 by rfl) H f ∧
        ((SmoothForm.codifferential o (show 2 + 1 + 0 = 3 by rfl) H).1 +
          RoughForm.interior (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) f) H.1 ≠ 0) ∧
        (∃ x y : M, Manifold.dilatonFunctional H f x ≠ Manifold.dilatonFunctional H f y) := by
  let M := DiagModelManifold hΦ hΦ hΦ_pos hΦ_pos
  let U : Opens M := ⟨{q : M | q.ofWithMetric.1 ∈ Ioo (-δ) δ},
    isOpen_Ioo.preimage (continuous_fst.comp TauCeti.WithMetric.continuous_ofWithMetric)⟩
  have hU_pre : PreconnectedSpace U := Subtype.preconnectedSpace (by
    have hR3 : IsPreconnected {q : R3 | q.1 ∈ Ioo (-δ) δ} := by
      rw [show {q : R3 | q.1 ∈ Ioo (-δ) δ} = Ioo (-δ) δ ×ˢ (Set.univ : Set (ℝ × ℝ)) from by
        ext ⟨a, b, c⟩; simp]
      exact isPreconnected_Ioo.prod isPreconnected_univ
    rw [show (U : Set M) =
        (TauCeti.WithMetric.homeomorph (I := J3) _).symm '' {q : R3 | q.1 ∈ Ioo (-δ) δ} from by
      ext q; simp only [U, Opens.coe_mk, mem_ofPred_eq, mem_image,
        TauCeti.WithMetric.coe_homeomorph_symm]
      exact ⟨fun hq ↦ ⟨q.ofWithMetric, hq, TauCeti.WithMetric.toWithMetric_ofWithMetric _ q⟩,
        fun ⟨r, hr, hreq⟩ ↦ by
          simpa [← hreq, TauCeti.WithMetric.ofWithMetric_toWithMetric] using hr⟩]
    exact hR3.image _ (TauCeti.WithMetric.homeomorph (I := J3) _).symm.continuous.continuousOn)
  have hU_ne : Nonempty U := ⟨⟨TauCeti.WithMetric.toWithMetric _ (0, 0, 0),
    show (TauCeti.WithMetric.toWithMetric _ (0, 0, 0)).ofWithMetric.1 ∈ Ioo (-δ) δ by
      rw [TauCeti.WithMetric.ofWithMetric_toWithMetric]
      exact ⟨neg_lt_zero.mpr hδ, hδ⟩⟩⟩
  have hU_conn : ConnectedSpace U :=
    { toPreconnectedSpace := hU_pre
      toNonempty := hU_ne }
  let oM := diagModelOrientation hΦ hΦ hΦ_pos hΦ_pos
  let HM := diagModelThreeForm hΦ hΦ hΦ_pos hΦ_pos h_ext hh_ext
  let fM : M → ℝ := fun q ↦ f_ext q.ofWithMetric.1
  have hfM : ContMDiff J3 𝓘(ℝ) ∞ fM :=
    ((hf_ext.comp contDiff_fst).contMDiff).comp TauCeti.WithMetric.contMDiff_ofWithMetric
  let oU : TauCeti.Manifold.Orientation J3 U (Fin 3) :=
    oM.pullback contMDiff_subtype_val
      (fun x ↦ ⟨TauCeti.Manifold.tangentSpaceOpenEquiv x,
        (TauCeti.Manifold.mfderiv_subtype_val x).symm⟩)
      (by rw [finrank_R3, Fintype.card_fin])
  let HU : SmoothForm J3 U ℝ 3 := SmoothForm.mpullback Subtype.val contMDiff_subtype_val HM
  let fU : U → ℝ := fM ∘ Subtype.val
  have hfU : ContMDiff J3 𝓘(ℝ) ∞ fU := hfM.comp contMDiff_subtype_val
  have hval := isLocalRiemannianIsometry_subtype_val U
  have hoU : ∀ x : U, oU.IsOrientationPreservingAt oM Subtype.val x :=
    fun x ↦ TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ x
  have hU_closed : TauCeti.mextDerivₗ J3 3 HU = 0 := by
    apply Subtype.ext
    rw [TauCeti.mextDerivₗ_apply]
    exact (SmoothForm.isClosed_def HU).mp
      (SmoothForm.isClosed_of_finrank_le (by rw [finrank_R3]) HU)
  have hM_max : ∀ q ∈ U,
      (SmoothForm.hodgeLaplacian oM (show 3 + 0 = 3 by rfl) HM).1 q +
        TauCeti.mlieDerivForm (mgradient J3 fM) HM.1 q = 0 := by
    refine (diagModel_maxwell_eq_zero_on_Ioo_iff hΦ hΦ hΦ_pos hΦ_pos h_ext f_ext hh_ext hf_ext
      (-δ) δ).mpr ⟨1, fun t ht ↦ ?_⟩
    rw [show (fun s ↦ h_ext s / (Φ s * Φ s)) = u from funext hh_div, hf1 t]
    exact hmax_ode t ht
  have hU_max := maxwell_mpullback_open U oM oU hoU HM hfM hM_max
  have hU_ein : ∀ (x : U) (a b : TangentSpace J3 x),
      (CovariantDerivative.leviCivitaConnection J3 U).ricciTensor x a b +
        hessian J3 fU x a b - (1 / 2 : ℝ) * Manifold.threeFormCircProd J3 HU x a b = 0 := by
    intro x a b
    rw [← hval.ricciTensor_mfderiv x a b,
      hval.hessian_comp ((hfM.of_le (by simp)) x.1) a b,
      threeFormCircProd_mpullback hval HM x a b]
    exact counterex_diagModel_einstein hΦ hΦ_pos hf_ext hh_ext x.1
      (hΦ1 _ x.2) (hΦ2 _ x.2) (hf1 _) (hf2 _) (hh_div _) (hw_eq _ x.2) (hg_eq _ x.2) _ _
  have hsol : Manifold.IsSteadyGradientGeneralizedRicciSoliton J3 oU
      (show 2 + 1 + 0 = 3 by rfl) HU fU :=
    ⟨hU_closed, hfU, hU_ein, hU_max⟩
  have hnonconst : ∃ x y : U,
      Manifold.dilatonFunctional HU fU x ≠ Manifold.dilatonFunctional HU fU y := by
    obtain ⟨x₀⟩ := hU_ne
    obtain ⟨t, ht, hne⟩ := hψ_nonconst (Manifold.dilatonFunctional HU fU x₀)
    have hmem : TauCeti.WithMetric.toWithMetric
        (diagModelMetric hΦ hΦ hΦ_pos hΦ_pos) (t, 0, 0) ∈ U := by
      change (TauCeti.WithMetric.toWithMetric _ (t, 0, 0)).ofWithMetric.1 ∈ Ioo (-δ) δ
      rw [TauCeti.WithMetric.ofWithMetric_toWithMetric]
      exact ht
    let γt : U := ⟨TauCeti.WithMetric.toWithMetric _ (t, 0, 0), hmem⟩
    have hdil_eq := dilatonFunctional_mpullback_open U HM hfM γt
    have ht_γ : γt.1.ofWithMetric.1 = t := by simp [γt]
    rw [counterex_diagModel_dilaton hΦ hΦ_pos hf_ext hh_ext γt.1
        (ht_γ.symm ▸ hΦ1 t ht) (hf1 _) (hf2 _) (hh_div _) (ht_γ.symm ▸ hg_eq t ht),
      ht_γ] at hdil_eq
    exact ⟨γt, x₀, hdil_eq.symm ▸ hne⟩
  have hbeta : (SmoothForm.codifferential oU (show 2 + 1 + 0 = 3 by rfl) HU).1 +
      RoughForm.interior (mgradient J3 fU) HU.1 ≠ 0 := by
    intro hzero
    have hgauge : SmoothForm.codifferential oU (show 2 + 1 + 0 = 3 by rfl) HU +
        ⟨RoughForm.interior (mgradient J3 fU) HU.1, (HU.isSmoothForm.interior (by
          let _ : IsManifold J3 (∞ + 1) U := IsManifold.of_le (n := ∞) (by simp)
          exact contMDiff_mgradient (n := ∞) hfU)).mem_smoothBundleForms⟩ = 0 :=
      Subtype.ext hzero
    obtain ⟨x, y, hxy⟩ := hnonconst
    exact hxy (hsol.dilaton_eq_const hgauge x y)
  exact ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, hU_conn, inferInstance,
    inferInstance, oU, HU, fU, hsol, hbeta, hnonconst⟩

/-- **Noncompact counterexample to the unconditional statement of Proposition 2.1**: there exists
a connected oriented boundaryless 3-dimensional Riemannian manifold `(M, g)` (an open slab
`(-δ, δ) × ℝ²` with a warped diagonal metric), a closed smooth 3-form `H`, and a smooth dilaton
function `f` satisfying `Manifold.IsSteadyGradientGeneralizedRicciSoliton` such that:
1. the gauge 2-form `δ^g H + ι_{∇f} H` is nonzero; and
2. `Manifold.dilatonFunctional H f` is non-constant on `M`. -/
theorem not_dilaton_const_of_isSteadyGradientGeneralizedRicciSoliton :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (ℝ × ℝ × ℝ) M)
      (_ : T2Space M) (_ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ M) (_ : ConnectedSpace M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x))
      (o : TauCeti.Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) M (Fin 3))
      (H : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) M ℝ 3) (f : M → ℝ),
      Manifold.IsSteadyGradientGeneralizedRicciSoliton 𝓘(ℝ, ℝ × ℝ × ℝ) o
        (show 2 + 1 + 0 = 3 by rfl) H f ∧
        ((SmoothForm.codifferential o (show 2 + 1 + 0 = 3 by rfl) H).1 +
          RoughForm.interior (mgradient 𝓘(ℝ, ℝ × ℝ × ℝ) f) H.1 ≠ 0) ∧
        (∃ x y : M, Manifold.dilatonFunctional H f x ≠ Manifold.dilatonFunctional H f y) := by
  obtain ⟨δ, p, w, g, u, hδ, hp0, hw0, hg0, hu0, hp, hw, hg, hu, hode⟩ := exists_counterex_profiles
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (p t)
  have hΦ : ContDiff ℝ ∞ Φ := Real.contDiff_exp.comp hp
  have hΦ_pos : ∀ t : ℝ, 0 < Φ t := fun t ↦ Real.exp_pos (p t)
  let f_ext : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hf_ext_hasDeriv : ∀ t : ℝ, HasDerivAt f_ext (g t) t := fun t ↦
    (hg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hf_ext_deriv : deriv f_ext = g := funext fun t ↦ (hf_ext_hasDeriv t).deriv
  have hf_ext : ContDiff ℝ ∞ f_ext :=
    contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hf_ext_hasDeriv t).differentiableAt, by
      rw [hf_ext_deriv]; exact hg⟩
  let h_ext : ℝ → ℝ := fun t ↦ Real.exp (2 * p t) * u t
  have hh_ext : ContDiff ℝ ∞ h_ext := (Real.contDiff_exp.comp (contDiff_const.mul hp)).mul hu
  have hΦ_deriv_Ioo : ∀ t ∈ Ioo (-δ) δ, deriv Φ t = w t * Φ t := fun t ht ↦ by
    have hd : HasDerivAt Φ (Φ t * deriv p t) t :=
      (Real.hasDerivAt_exp (p t)).comp t ((hp.differentiable (by simp) t).hasDerivAt)
    rw [hd.deriv, (hode t ht).1]; ring
  have hΦ_deriv2_Ioo : ∀ t ∈ Ioo (-δ) δ,
      iteratedDeriv 2 Φ t = (deriv w t + w t ^ 2) * Φ t := fun t ht ↦ by
    have hev : deriv Φ =ᶠ[𝓝 t] fun s ↦ w s * Φ s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hΦ_deriv_Ioo s hs
    have hmul : HasDerivAt (fun s ↦ w s * Φ s) (deriv w t * Φ t + w t * deriv Φ t) t :=
      ((hw.differentiable (by simp) t).hasDerivAt).mul
        ((hΦ.differentiable (by simp) t).hasDerivAt)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hmul.deriv, hΦ_deriv_Ioo t ht]
    ring
  have hf_deriv2 : ∀ t : ℝ, iteratedDeriv 2 f_ext t = deriv g t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hf_ext_deriv]
  have hh_div : ∀ t : ℝ, h_ext t / (Φ t * Φ t) = u t := fun t ↦ by
    dsimp only [h_ext, Φ]
    rw [← Real.exp_add, ← two_mul, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  have hmax_ode : ∀ t ∈ Ioo (-δ) δ, -deriv u t * (Φ t * Φ t) + h_ext t * g t = 1 := by
    intro t ht
    rw [(hode t ht).2.2.2]
    dsimp only [h_ext, Φ]
    have hexp1 : Real.exp (p t) * Real.exp (p t) = Real.exp (2 * p t) := by
      rw [← Real.exp_add, ← two_mul]
    have hexp2 : Real.exp (-2 * p t) * Real.exp (2 * p t) = 1 := by
      rw [← Real.exp_add, show -2 * p t + 2 * p t = 0 by ring, Real.exp_zero]
    rw [hexp1]
    linear_combination hexp2
  let ψ : ℝ → ℝ := fun t ↦ 2 * w t ^ 2 - 4 * w t * g t + g t ^ 2 - (1 / 2 : ℝ) * u t ^ 2
  have hψ_deriv0 : HasDerivAt ψ 1 0 := by
    have ht0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
    have hw_d : HasDerivAt w (-(1 / 2 : ℝ)) 0 := by
      have hd := (hw.differentiable (by simp) 0).hasDerivAt
      rw [(hode 0 ht0).2.1, hw0, hg0, hu0] at hd
      simpa using hd
    have hg_d : HasDerivAt g (-(1 / 2 : ℝ)) 0 := by
      have hd := (hg.differentiable (by simp) 0).hasDerivAt
      rw [(hode 0 ht0).2.2.1, hw0, hg0, hu0] at hd
      simpa using hd
    have hu_d : HasDerivAt u (-1) 0 := by
      have hd := (hu.differentiable (by simp) 0).hasDerivAt
      rw [(hode 0 ht0).2.2.2, hp0, hg0, hu0] at hd
      simpa using hd
    have hcomb := ((((hw_d.pow 2).const_mul 2).sub
      ((hw_d.const_mul 4).mul hg_d)).add (hg_d.pow 2)).sub ((hu_d.pow 2).const_mul (1 / 2 : ℝ))
    refine hcomb.congr_deriv ?_
    simp [hw0, hg0, hu0]
  have hψ_nonconst : ∀ c : ℝ, ∃ t ∈ Ioo (-δ) δ, ψ t ≠ c := by
    intro c
    by_contra hcon
    push Not at hcon
    have hev : ψ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ c := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩] with t ht
      exact hcon t ht
    have h0 : deriv ψ 0 = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [hψ_deriv0.deriv] at h0
    norm_num at h0
  exact counterex_slab_witness hδ hΦ hΦ_pos hf_ext hh_ext hΦ_deriv_Ioo hΦ_deriv2_Ioo
    (fun t ↦ congrFun hf_ext_deriv t) hf_deriv2 hh_div (fun t ht ↦ (hode t ht).2.1)
    (fun t ht ↦ (hode t ht).2.2.1) hmax_ode hψ_nonconst

end Papers.arxiv_2606_03983
