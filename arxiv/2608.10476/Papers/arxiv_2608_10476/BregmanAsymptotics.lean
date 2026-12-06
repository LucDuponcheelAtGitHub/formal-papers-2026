module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_10476.BregmanEllipsoids
public import Papers.arxiv_2608_10476.BregmanSpheres
public import Papers.arxiv_2608_10476.Defs
public import Papers.arxiv_2608_10476.ExoticExamples
public import Papers.arxiv_2608_10476.PolyhedralRegularization
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Infinitesimal Hessian-Ellipsoid Asymptotics for Bregman Spheres

Formalization of the tubular normal-graph diffeomorphism and locally uniform $C^\infty$
convergence in Proposition 5.7 Part (3) (`prop:smoothvariationbregmanspheres-esoteric`,
`main.tex:3145–3163`, proof `3352–3391`) of `arXiv:2608.10476v1` under standard Lean axioms,
building on `Papers.arxiv_2608_10476.BregmanEllipsoids`. The companion dual exceptional-set
theorem (Corollary 5.8, `cor:polyhedralbregmanexceptionalset-esoteric`) is proved in
`Papers.arxiv_2608_10476.BregmanDualExceptional`.

## Main declarations

- `bregmanRescaledSphere_normalGraph_tendsto`: smooth normal-graph parametrization of rescaled
  Bregman spheres over limiting Hessian ellipsoids and locally uniform $C^\infty$ convergence as
  `t → 0⁺`.
- `bregmanRescaledSphere_normalGraph_tendsto_nhds`: open-neighbourhood form around `s₀ ∈ I`.
- `bregmanRescaledSphere_normalGraph_tendsto_polyhedral`: specialization to `polyhedralLogSumExp`.

## Source correspondence

- `main.tex:3145–3163`, `3352–3391` (`prop:smoothvariationbregmanspheres-esoteric` Part (3)):
  `bregmanRescaledSphere_normalGraph_tendsto`, `bregmanRescaledSphere_normalGraph_tendsto_nhds`,
  `bregmanRescaledSphere_normalGraph_tendsto_polyhedral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_10476

open MeasureTheory Set Filter
open scoped ContDiff Manifold NNReal Pointwise RealInnerProductSpace Topology

/-! ### Smooth normal-graph parametrization and locally uniform $C^\infty$ convergence -/

section NormalGraphConvergence

private lemma exists_precompact_open_superset {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K)
    (hKI : K ⊆ I) :
    ∃ I₁ : Set ℝ, IsOpen I₁ ∧ K ⊆ I₁ ∧ IsCompact (closure I₁) ∧ closure I₁ ⊆ I := by
  have hball : ∀ x : K, ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall (x : ℝ) δ ⊆ I := fun x =>
    Metric.nhds_basis_closedBall.mem_iff.mp (hI.mem_nhds (hKI x.2))
  choose δ hδ_pos hδ_sub using hball
  have hcov : K ⊆ ⋃ x : K, Metric.ball (x : ℝ) (δ x) := fun s hs =>
    mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hδ_pos ⟨s, hs⟩)⟩
  obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball (x : ℝ) (δ x))
    (fun _ => Metric.isOpen_ball) hcov
  let I₁ := ⋃ x ∈ t, Metric.ball (x : ℝ) (δ x)
  let C₁ := ⋃ x ∈ t, Metric.closedBall (x : ℝ) (δ x)
  have hI₁_open : IsOpen I₁ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hC₁_comp : IsCompact C₁ := t.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hcl_sub : closure I₁ ⊆ C₁ := closure_minimal
    (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall) hC₁_comp.isClosed
  exact ⟨I₁, hI₁_open, ht_sub, hC₁_comp.of_isClosed_subset isClosed_closure hcl_sub,
    hcl_sub.trans (iUnion₂_subset fun x _ => hδ_sub x)⟩

private lemma uniform_bound_bregmanTaylorQuad_levelOne {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ}
    (hF : ContDiff ℝ 2 F) (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {K_α : Set (Euc d)} (hK_α : IsCompact K_α) :
    ∃ r_b R_b : ℝ, 0 < r_b ∧ 0 ≤ R_b ∧
      ∀ α ∈ K_α, ∀ r : ℝ, |r| ≤ r_b → ∀ w : Euc d, bregmanTaylorQuad F α r w = 1 → ‖w‖ ≤ R_b := by
  rcases K_α.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 0, zero_lt_one, le_rfl, fun _ h => False.elim h⟩
  let S := Metric.sphere (0 : Euc d) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let e₀ : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hS_ne : S.Nonempty := ⟨e₀, by simp [S, e₀]⟩
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) :=
    contDiffOn_univ.mp (hF.contDiffOn.fderiv_of_isOpen (m := 1) isOpen_univ (by norm_num))
  have hg_cont : Continuous (gradient F) :=
    ((InnerProductSpace.toDual ℝ (Euc d)).symm.contDiff.comp hF1).continuous
  have hb_cont : Continuous (fun p : Euc d × Euc d => bregmanFn F p.1 (p.1 + p.2)) := by
    change Continuous fun p : Euc d × Euc d =>
      F (p.1 + p.2) - F p.1 - ⟪gradient F p.1, p.1 + p.2 - p.1⟫
    exact ((hF.continuous.comp (continuous_fst.add continuous_snd)).sub
      (hF.continuous.comp continuous_fst)).sub
      (Continuous.inner (hg_cont.comp continuous_fst)
        ((continuous_fst.add continuous_snd).sub continuous_fst))
  obtain ⟨p₀, hp₀, hmin⟩ :=
    (hK_α.prod hS_comp).exists_isMinOn (hKne.prod hS_ne) hb_cont.continuousOn
  have hp₀_nz : p₀.1 + p₀.2 ≠ p₀.1 := by
    intro h
    have hp2 : p₀.2 = 0 := add_eq_left.mp h
    have := hp₀.2; simp [S, hp2] at this
  let m : ℝ := bregmanFn F p₀.1 (p₀.1 + p₀.2)
  have hm_pos : 0 < m := bregmanFn_pos_of_ne hF hF_pd hp₀_nz
  have hcoerc : ∀ α ∈ K_α, ∀ v : Euc d, 1 ≤ ‖v‖ → m * ‖v‖ ≤ bregmanFn F α (α + v) := by
    intro α hα v hv
    have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv
    let u : Euc d := ‖v‖⁻¹ • v
    have hu : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hm_le : m ≤ bregmanFn F α (α + u) := isMinOn_iff.mp hmin (α, u) ⟨hα, hu⟩
    have hθ_nn : 0 ≤ ‖v‖⁻¹ := inv_nonneg.mpr hv_pos.le
    have hθ_le : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
    have hconv := (strictConvexOn_bregmanFn hF hF_pd α).convexOn
    have hcomb : (1 - ‖v‖⁻¹) • α + ‖v‖⁻¹ • (α + v) = α + u := by
      simp [u, sub_smul, smul_add]; abel
    have hineq := @hconv.2 α trivial (α + v) trivial (1 - ‖v‖⁻¹) ‖v‖⁻¹
      (sub_nonneg.mpr hθ_le) hθ_nn (sub_add_cancel _ _)
    rw [hcomb, bregmanFn_self, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hineq
    have hle : m ≤ ‖v‖⁻¹ * bregmanFn F α (α + v) := hm_le.trans hineq
    rwa [← div_eq_inv_mul, le_div_iff₀ hv_pos] at hle
  let K_ext : Set (Euc d) := K_α + Metric.closedBall (0 : Euc d) 1
  have hK_ext : IsCompact K_ext := hK_α.add (isCompact_closedBall 0 1)
  obtain ⟨c₀, hc₀, hlo⟩ := uniform_hessian_lower_bound hd hF hF_pd hK_ext
  refine ⟨Real.sqrt m, Real.sqrt (1 / c₀), Real.sqrt_pos.mpr hm_pos, Real.sqrt_nonneg _,
    fun α hα r hr w hw => ?_⟩
  have hr_sq : r ^ 2 ≤ m := by
    have := sq_le_sq.mpr (by rwa [abs_of_pos (Real.sqrt_pos.mpr hm_pos)] : |r| ≤ |Real.sqrt m|)
    rwa [Real.sq_sqrt hm_pos.le] at this
  have hrw_le : ‖r • w‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 := hcoerc α hα (r • w) hgt.le
    have h2 := mul_bregmanTaylorQuad_eq_bregmanFn hF α r w
    rw [hw, mul_one] at h2
    have h3 : m * 1 < m * ‖r • w‖ := mul_lt_mul_of_pos_left hgt hm_pos
    linarith [hr_sq, hm_pos]
  have hf2_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    continuousOn_univ.mp
      (hF1.contDiffOn.fderiv_of_isOpen (m := 0) isOpen_univ (by norm_num)).continuousOn
  have hint_f : IntervalIntegrable
      (fun u : ℝ => (1 - u) * fderiv ℝ (fderiv ℝ F) (α + (u * r) • w) w w) volume 0 1 := by
    have hpath : Continuous (fun u : ℝ => α + (u * r) • w) :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    exact ((continuous_const.sub continuous_id).mul
      (((hf2_cont.comp hpath).clm_apply continuous_const).clm_apply
        continuous_const)).intervalIntegrable 0 1
  have hint_c : IntervalIntegrable (fun u : ℝ => (1 - u) * (c₀ * ‖w‖ ^ 2)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hmono : ∫ u in (0 : ℝ)..1, (1 - u) * (c₀ * ‖w‖ ^ 2) ≤
      ∫ u in (0 : ℝ)..1, (1 - u) * fderiv ℝ (fderiv ℝ F) (α + (u * r) • w) w w := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_c hint_f fun u hu => ?_
    refine mul_le_mul_of_nonneg_left (hlo (α + (u * r) • w) ?_ w) (sub_nonneg.mpr hu.2)
    refine ⟨α, hα, (u * r) • w, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right,
      show (u * r) • w = u • (r • w) from mul_smul u r w, norm_smul, Real.norm_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_left hrw_le hu.1).trans (by linarith [hu.2])
  have hint_val : ∫ u in (0 : ℝ)..1, (1 - u) = (1 : ℝ) / 2 := by
    have hd_int : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - u) u := fun u _ => by
      refine ((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_int
      ((continuous_const.sub continuous_id).intervalIntegrable (μ := volume) 0 1)]
    norm_num
  rw [intervalIntegral.integral_mul_const, hint_val] at hmono
  have hcw : c₀ * ‖w‖ ^ 2 ≤ 1 := by
    rw [← hw, bregmanTaylorQuad_apply]
    linarith
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc₀).mpr (by linarith))

private lemma isCompact_ellipsoidSliceBundle {d : ℕ} {F : Euc d → ℝ}
    (hF : ContDiff ℝ 2 F) (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {I : Set ℝ} {α : ℝ → Euc d} (hα : ContinuousOn α I) {K₁ : Set ℝ}
    (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ I) :
    IsCompact {p : ℝ × Euc d | p.1 ∈ K₁ ∧ p.2 ∈ bregmanEllipsoid F (α p.1)} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp : {p : ℝ × Euc 0 | p.1 ∈ K₁ ∧ p.2 ∈ bregmanEllipsoid F (α p.1)} = ∅ := by
      ext p
      have hz : p.2 = 0 := Subsingleton.elim _ _
      simp [hz]
    rw [hemp]
    exact isCompact_empty
  have hK_α : IsCompact (α '' K₁) := hK₁.image_of_continuousOn (hα.mono hK₁_sub)
  obtain ⟨c₀, hc₀, hlo⟩ := uniform_hessian_lower_bound hd hF hF_pd hK_α
  let B := K₁ ×ˢ Metric.closedBall (0 : Euc d) (Real.sqrt (1 / c₀))
  have hB_comp : IsCompact B := hK₁.prod (isCompact_closedBall 0 _)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ F) :=
    contDiffOn_univ.mp (hF.contDiffOn.fderiv_of_isOpen (m := 1) isOpen_univ (by norm_num))
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    continuousOn_univ.mp
      (hf1.contDiffOn.fderiv_of_isOpen (m := 0) isOpen_univ (by norm_num)).continuousOn
  have hq_cont : ContinuousOn (fun p : ℝ × Euc d => fderiv ℝ (fderiv ℝ F) (α p.1) p.2 p.2) B :=
    (((hf2.comp_continuousOn ((hα.mono hK₁_sub).comp continuous_fst.continuousOn
      (fun (p : ℝ × Euc d) (hp : p ∈ B) => hp.1))).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn)
  have hsub : {p : ℝ × Euc d | p.1 ∈ K₁ ∧ p.2 ∈ bregmanEllipsoid F (α p.1)} ⊆ B := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    refine ⟨hs, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : c₀ * ‖z‖ ^ 2 ≤ 1 := by
      linarith [hlo (α s) ⟨s, hs, rfl⟩ z, mem_bregmanEllipsoid_iff.mp hz]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc₀).mpr (by linarith))
  have hcl : IsClosed {p : ℝ × Euc d | p.1 ∈ K₁ ∧ p.2 ∈ bregmanEllipsoid F (α p.1)} := by
    have heq : {p : ℝ × Euc d | p.1 ∈ K₁ ∧ p.2 ∈ bregmanEllipsoid F (α p.1)} =
        {p ∈ B | fderiv ℝ (fderiv ℝ F) (α p.1) p.2 p.2 = 1} :=
      Subset.antisymm (fun p hp => ⟨hsub hp, mem_bregmanEllipsoid_iff.mp hp.2⟩)
        (fun p hp => ⟨hp.1.1, mem_bregmanEllipsoid_iff.mpr hp.2⟩)
    rw [heq]
    exact hq_cont.preimage_isClosed_of_isClosed hB_comp.isClosed isClosed_singleton
  exact hB_comp.of_isClosed_subset hcl hsub

private lemma openPartialHomeomorph_of_injOn_isInvertible {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Set E} (hW : IsOpen W) {Φ : E → G} (hΦ : ContDiffOn ℝ (∞ : ℕ∞ω) Φ W)
    (hinj : Set.InjOn Φ W) (hinv : ∀ x ∈ W, (fderiv ℝ Φ x).IsInvertible) :
    ∃ Θ : OpenPartialHomeomorph E G,
      (Θ : E → G) = Φ ∧ Θ.source = W ∧ Θ.target = Φ '' W ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) Θ Θ.source ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) Θ.symm Θ.target := by
  classical
  have hloc : ∀ x ∈ W, ∃ e : OpenPartialHomeomorph E G,
      (e : E → G) = Φ ∧ x ∈ e.source ∧ e.source ⊆ W := fun x hx => by
    obtain ⟨L, hL⟩ := hinv x hx
    obtain ⟨e, he, hxe, hsub, -⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
      hΦ hW hx (by simp) hL
    exact ⟨e, he, hxe, hsub⟩
  have hT_open : IsOpen (Φ '' W) := isOpen_iff_mem_nhds.mpr fun y ⟨x, hxW, hxy⟩ => by
    subst hxy
    obtain ⟨e, he, hxe, hsub⟩ := hloc x hxW
    refine Filter.mem_of_superset (e.open_target.mem_nhds (he ▸ e.map_source hxe)) fun z hz => ?_
    exact ⟨e.symm z, hsub (e.map_target hz), by rw [← he]; exact e.right_inv hz⟩
  let invFun : G → E := fun y => if hy : y ∈ Φ '' W then (Classical.choose hy) else 0
  have hmem_inv : ∀ y ∈ Φ '' W, invFun y ∈ W ∧ Φ (invFun y) = y := fun y hy => by
    simp only [invFun, hy, ↓reduceDIte]
    exact Classical.choose_spec hy
  have hleft : ∀ x ∈ W, invFun (Φ x) = x := fun x hx =>
    hinj (hmem_inv (Φ x) ⟨x, hx, rfl⟩).1 hx (hmem_inv (Φ x) ⟨x, hx, rfl⟩).2
  have hcont_inv : ContinuousOn invFun (Φ '' W) := by
    rintro y ⟨x, hxW, rfl⟩
    obtain ⟨e, he, hxe, hsub⟩ := hloc x hxW
    have hy_t : Φ x ∈ e.target := he ▸ e.map_source hxe
    have hev : e.symm =ᶠ[𝓝 (Φ x)] invFun :=
      Filter.eventually_of_mem (e.open_target.mem_nhds hy_t) fun z hz => by
        have hzW : z ∈ Φ '' W := ⟨e.symm z, hsub (e.map_target hz), by
          rw [← he]; exact e.right_inv hz⟩
        have hright : Φ (invFun z) = Φ (e.symm z) := by
          rw [(hmem_inv z hzW).2, ← he, e.right_inv hz]
        exact hinj (hsub (e.map_target hz)) (hmem_inv z hzW).1 hright.symm
    exact ((e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy_t)).congr
      hev).continuousWithinAt
  let Θ : OpenPartialHomeomorph E G := {
    toFun := Φ
    invFun := invFun
    source := W
    target := Φ '' W
    map_source' := fun x hx => ⟨x, hx, rfl⟩
    map_target' := fun y hy => (hmem_inv y hy).1
    left_inv' := hleft
    right_inv' := fun y hy => (hmem_inv y hy).2
    open_source := hW
    open_target := hT_open
    continuousOn_toFun := hΦ.continuousOn
    continuousOn_invFun := hcont_inv
  }
  refine ⟨Θ, rfl, rfl, rfl, hΦ, ?_⟩
  exact Θ.contDiffOn_symm_of_isInvertible_fderiv hΦ hinv

private lemma exists_tubular_diffeomorph_ellipsoid {d : ℕ} {F : Euc d → ℝ}
    (hF : ContDiff ℝ (∞ : ℕ∞ω) F) (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Euc d} (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I)
    {K₁ : Set ℝ} (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ I) :
    let M₁ := {p : ℝ × Euc d | p.1 ∈ K₁ ∧ p.2 ∈ bregmanEllipsoid F (α p.1)}
    let Φ_tub : ℝ × Euc d × ℝ → ℝ × Euc d × ℝ := fun q =>
      (q.1, q.2.1 + q.2.2 • bregmanEllipsoidNormal F (α q.1) q.2.1,
        fderiv ℝ (fderiv ℝ F) (α q.1) q.2.1 q.2.1 - 1)
    ∃ Θ_tub : OpenPartialHomeomorph (ℝ × Euc d × ℝ) (ℝ × Euc d × ℝ),
      (Θ_tub : ℝ × Euc d × ℝ → ℝ × Euc d × ℝ) = Φ_tub ∧
      (∀ p ∈ M₁, (p.1, p.2, (0 : ℝ)) ∈ Θ_tub.source) ∧
      (∀ q ∈ Θ_tub.source, q.1 ∈ I ∧ q.2.1 ≠ 0) ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) Θ_tub Θ_tub.source ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) Θ_tub.symm Θ_tub.target := by
  intro M₁ Φ_tub
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hM₁_comp : IsCompact M₁ :=
    isCompact_ellipsoidSliceBundle hF2 hF_pd hα.continuousOn hK₁ hK₁_sub
  let Ω : Set (ℝ × Euc d × ℝ) := {q | q.1 ∈ I ∧ q.2.1 ≠ 0}
  have hΩ_open : IsOpen Ω :=
    (hI.preimage continuous_fst).inter
      (isOpen_ne.preimage (continuous_fst.comp continuous_snd))
  have hα_Ω : ContDiffOn ℝ (∞ : ℕ∞ω) (fun q : ℝ × Euc d × ℝ => α q.1) Ω :=
    hα.comp (contDiff_fst.contDiffOn (s := Ω)) (fun (q : ℝ × Euc d × ℝ) (hq : q ∈ Ω) => hq.1)
  have hz_Ω : ContDiffOn ℝ (∞ : ℕ∞ω) (fun q : ℝ × Euc d × ℝ => q.2.1) Ω :=
    (contDiff_fst.comp contDiff_snd).contDiffOn (s := Ω)
  have hν_cd : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun q : ℝ × Euc d × ℝ => bregmanEllipsoidNormal F (α q.1) q.2.1) Ω :=
    ContDiffOn.comp (bregmanEllipsoidNormal_contDiffOn hF hF_pd) (hα_Ω.prodMk hz_Ω)
      (fun q hq => hq.2)
  have hJ_cd : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun q : ℝ × Euc d × ℝ => fderiv ℝ (fderiv ℝ F) (α q.1) q.2.1 q.2.1 - 1) Ω :=
    ((hessianQuad_contDiff hF).fun_comp_contDiffOn (hα_Ω.prodMk hz_Ω)).sub contDiffOn_const
  have hΦ_cd : ContDiffOn ℝ (∞ : ℕ∞ω) Φ_tub Ω :=
    contDiff_fst.contDiffOn.prodMk
      ((hz_Ω.add ((contDiff_snd.comp contDiff_snd).contDiffOn.smul hν_cd)).prodMk hJ_cd)
  have hM₁_Ω : ∀ p ∈ M₁, (p.1, p.2, (0 : ℝ)) ∈ Ω := fun p hp => by
    refine ⟨hK₁_sub hp.1, fun hz => ?_⟩
    have := mem_bregmanEllipsoid_iff.mp hp.2
    change p.2 = 0 at hz
    rw [hz, map_zero] at this
    exact zero_ne_one this
  have hinv_M₁ : ∀ p ∈ M₁, (fderiv ℝ Φ_tub (p.1, p.2, 0)).IsInvertible := by
    intro ⟨s, z⟩ hp
    have hqΩ : (s, z, (0 : ℝ)) ∈ Ω := hM₁_Ω (s, z) hp
    have hΦ_diff : DifferentiableAt ℝ Φ_tub (s, z, 0) :=
      ((hΦ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn one_ne_zero).differentiableAt
        (hΩ_open.mem_nhds hqΩ)
    have hν_diff : DifferentiableAt ℝ (fun y : Euc d => bregmanEllipsoidNormal F (α s) y) z := by
      have hc : ContDiffOn ℝ (∞ : ℕ∞ω)
          (fun y : Euc d => bregmanEllipsoidNormal F (α s) y) {y : Euc d | y ≠ 0} :=
        (bregmanEllipsoidNormal_contDiffOn hF hF_pd).comp
          (contDiffOn_const.prodMk contDiff_id.contDiffOn) fun y hy => hy
      exact ((hc.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn one_ne_zero).differentiableAt
        (isOpen_ne.mem_nhds hqΩ.2)
    let T := fderiv ℝ Φ_tub (s, z, 0)
    have hT_inj : Function.Injective T.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ⟨ds, dz, dτ⟩ hv
      change fderiv ℝ Φ_tub (s, z, 0) (ds, dz, dτ) = 0 at hv
      have hfst : HasFDerivAt (Prod.fst ∘ Φ_tub) (ContinuousLinearMap.fst ℝ ℝ (Euc d × ℝ))
          (s, z, 0) := hasFDerivAt_fst
      have hfst2 : HasFDerivAt (Prod.fst ∘ Φ_tub)
          ((ContinuousLinearMap.fst ℝ ℝ (Euc d × ℝ)).comp T) (s, z, 0) :=
        hasFDerivAt_fst.comp (s, z, 0) hΦ_diff.hasFDerivAt
      have hds : ds = 0 := by
        have := DFunLike.congr_fun (hfst.unique hfst2) (ds, dz, dτ)
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hv] at this
        exact this
      subst hds
      have hinr : HasFDerivAt (fun w : Euc d × ℝ => (s, w.1, w.2))
          (ContinuousLinearMap.inr ℝ ℝ (Euc d × ℝ)) (z, 0) :=
        (hasFDerivAt_const s (z, (0 : ℝ))).prodMk (hasFDerivAt_id (z, 0))
      have hcomp1 : HasFDerivAt (fun w : Euc d × ℝ => (Φ_tub (s, w.1, w.2)).2)
          ((ContinuousLinearMap.snd ℝ ℝ (Euc d × ℝ)).comp
            (T.comp (ContinuousLinearMap.inr ℝ ℝ (Euc d × ℝ)))) (z, 0) :=
        (hasFDerivAt_snd.comp (s, z, 0) hΦ_diff.hasFDerivAt).comp (z, 0) hinr
      have hsmul : HasFDerivAt
          (fun w : Euc d × ℝ => w.2 • bregmanEllipsoidNormal F (α s) w.1)
          ((ContinuousLinearMap.snd ℝ (Euc d) ℝ).smulRight (bregmanEllipsoidNormal F (α s) z))
          (z, 0) := by
        have hcomp_ν : HasFDerivAt (fun w : Euc d × ℝ => bregmanEllipsoidNormal F (α s) w.1)
            ((fderiv ℝ (fun y : Euc d => bregmanEllipsoidNormal F (α s) y) z).comp
              (ContinuousLinearMap.fst ℝ (Euc d) ℝ)) (z, 0) :=
          hν_diff.hasFDerivAt.comp (z, 0) (hasFDerivAt_fst (𝕜 := ℝ) (E := Euc d) (F := ℝ))
        refine (hasFDerivAt_snd.smul hcomp_ν).congr_fderiv ?_
        simp
      have hquad : HasFDerivAt
          (fun w : Euc d × ℝ => fderiv ℝ (fderiv ℝ F) (α s) w.1 w.1 - 1)
          (((2 : ℝ) • innerSL ℝ (fderiv ℝ (gradient F) (α s) z)).comp
            (ContinuousLinearMap.fst ℝ (Euc d) ℝ)) (z, 0) :=
        ((hasFDerivAt_hessianQuad hF2 (α s) z).comp (z, 0)
          (hasFDerivAt_fst (𝕜 := ℝ) (E := Euc d) (F := ℝ))).sub_const 1
      have heq_slice := DFunLike.congr_fun
        (hcomp1.unique ((hasFDerivAt_fst.add hsmul).prodMk hquad)) (dz, dτ)
      have hv2 : (T (0, dz, dτ)).2 = (0, 0) := by
        rw [show T (0, dz, dτ) = 0 from hv]
        rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_snd', hv2, ContinuousLinearMap.prod_apply, add_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
        smul_apply, innerSL_apply_apply, smul_eq_mul] at heq_slice
      have h1 : dz + dτ • bregmanEllipsoidNormal F (α s) z = 0 :=
        (Prod.ext_iff.mp heq_slice).1.symm
      have h2 : 2 * ⟪fderiv ℝ (gradient F) (α s) z, dz⟫ = 0 :=
        (Prod.ext_iff.mp heq_slice).2.symm
      obtain ⟨_, hν_norm⟩ := norm_bregmanEllipsoidNormal hF2 hF_pd (α s) hqΩ.2
      have hν_orth : ⟪bregmanEllipsoidNormal F (α s) z, dz⟫ = 0 := by
        rw [bregmanEllipsoidNormal_apply, real_inner_smul_left]
        have : ⟪fderiv ℝ (gradient F) (α s) z, dz⟫ = 0 := by linarith
        simp [this]
      have hdτ : dτ = 0 := by
        have hdot := congrArg (fun w => ⟪bregmanEllipsoidNormal F (α s) z, w⟫) h1
        simp only [inner_add_right, real_inner_smul_right, hν_orth, zero_add,
          real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one, inner_zero_right] at hdot
        exact hdot
      subst hdτ
      simp only [zero_smul, add_zero] at h1
      simp [h1]
    exact ⟨(LinearEquiv.ofBijective T.toLinearMap
      ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩).toContinuousLinearEquiv, rfl⟩
  have hloc_e : ∀ p : M₁, ∃ e : OpenPartialHomeomorph (ℝ × Euc d × ℝ) (ℝ × Euc d × ℝ),
      (e : _ → _) = Φ_tub ∧ (p.1.1, p.1.2, (0 : ℝ)) ∈ e.source ∧ e.source ⊆ Ω ∧
      ∀ q ∈ e.source, (fderiv ℝ Φ_tub q).IsInvertible := by
    intro p
    obtain ⟨L, hL⟩ := hinv_M₁ p.1 p.2
    have hcd_at : ContDiffAt ℝ (∞ : ℕ∞ω) Φ_tub (p.1.1, p.1.2, 0) :=
      hΦ_cd.contDiffAt (hΩ_open.mem_nhds (hM₁_Ω p.1 p.2))
    have hstr : HasStrictFDerivAt Φ_tub (L : _ →L[ℝ] _) (p.1.1, p.1.2, 0) := by
      rw [hL]; exact hcd_at.hasStrictFDerivAt_fderiv (by simp)
    let e₀ := hstr.toOpenPartialHomeomorph Φ_tub
    let U := e₀.source ∩ Ω
    have hU_open : IsOpen U := e₀.open_source.inter hΩ_open
    have hpU : (p.1.1, p.1.2, (0 : ℝ)) ∈ U :=
      ⟨hstr.mem_toOpenPartialHomeomorph_source, hM₁_Ω p.1 p.2⟩
    have hinv_U : ∀ q ∈ U, (fderiv ℝ Φ_tub q).IsInvertible := fun q hq => by
      have hdq : DifferentiableAt ℝ Φ_tub q :=
        ((hΦ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn one_ne_zero).differentiableAt
          (hΩ_open.mem_nhds hq.2)
      exact hstr.isInvertible_of_mem_toOpenPartialHomeomorph_source hq.1 hdq.hasFDerivAt
    obtain ⟨Θ_loc, hΘ_fn, hΘ_src, -, -, -⟩ := openPartialHomeomorph_of_injOn_isInvertible hU_open
      (hΦ_cd.mono inter_subset_right) (e₀.injOn.mono inter_subset_left) hinv_U
    exact ⟨Θ_loc, hΘ_fn, hΘ_src ▸ hpU, hΘ_src ▸ inter_subset_right,
      fun q hq => hinv_U q (hΘ_src ▸ hq)⟩
  choose e_loc he_fn he_mem he_sub he_inv using hloc_e
  let U_all : Set (ℝ × Euc d × ℝ) := ⋃ p : M₁, (e_loc p).source
  have hU_open : IsOpen U_all := isOpen_iUnion fun p => (e_loc p).open_source
  have hU_sub : U_all ⊆ Ω := iUnion_subset fun p => he_sub p
  have hU_inv : ∀ q ∈ U_all, (fderiv ℝ Φ_tub q).IsInvertible := by
    intro q hq
    obtain ⟨p, hp⟩ := mem_iUnion.mp hq
    exact he_inv p q hp
  let Z₀ : Set (ℝ × Euc d × ℝ) := (fun p : ℝ × Euc d => (p.1, p.2, (0 : ℝ))) '' M₁
  have hex_eps : ∃ n : ℕ, Set.InjOn Φ_tub
      (U_all ∩ (⋃ z ∈ Z₀, Metric.ball z ((1 : ℝ) / ((n : ℝ) + 1)))) := by
    by_contra hno
    push Not at hno
    have hbad : ∀ n : ℕ, ∃ q₁ q₂,
        q₁ ∈ U_all ∧ (∃ p ∈ M₁, dist q₁ (p.1, p.2, 0) < 1 / ((n : ℝ) + 1)) ∧
        q₂ ∈ U_all ∧ (∃ p ∈ M₁, dist q₂ (p.1, p.2, 0) < 1 / ((n : ℝ) + 1)) ∧
        Φ_tub q₁ = Φ_tub q₂ ∧ q₁ ≠ q₂ := by
      intro n
      have hnot := hno n
      simp only [Set.InjOn, not_forall] at hnot
      obtain ⟨q₁, hq₁, q₂, hq₂, heq, hne⟩ := hnot
      obtain ⟨p₁, hp₁, hd₁⟩ : ∃ p ∈ M₁, dist q₁ (p.1, p.2, 0) < 1 / ((n : ℝ) + 1) := by
        simpa [Z₀] using hq₁.2
      obtain ⟨p₂, hp₂, hd₂⟩ : ∃ p ∈ M₁, dist q₂ (p.1, p.2, 0) < 1 / ((n : ℝ) + 1) := by
        simpa [Z₀] using hq₂.2
      exact ⟨q₁, q₂, hq₁.1, ⟨p₁, hp₁, hd₁⟩, hq₂.1, ⟨p₂, hp₂, hd₂⟩, heq, hne⟩
    choose q₁ q₂ _ hp₁_ex _ hp₂_ex hΦ_eq hq_ne using hbad
    choose p₁ hp₁M hd₁ using hp₁_ex
    choose p₂ _ hd₂ using hp₂_ex
    obtain ⟨p_star, hp_star, φ, hφ_mono, hφ_lim⟩ := hM₁_comp.tendsto_subseq hp₁M
    have hinv_lim : Tendsto (fun k : ℕ => (1 : ℝ) / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hz_lim : Tendsto (fun k => ((p₁ (φ k)).1, (p₁ (φ k)).2, (0 : ℝ))) atTop
        (𝓝 (p_star.1, p_star.2, 0)) :=
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt.tendsto.comp
        hφ_lim
    have hq₁_lim : Tendsto (fun k => q₁ (φ k)) atTop (𝓝 (p_star.1, p_star.2, 0)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hz_lim (ε / 2) (half_pos hε),
        (tendsto_order.mp hinv_lim).2 (ε / 2) (half_pos hε)] with k hk₁ hk₂
      calc dist (q₁ (φ k)) (p_star.1, p_star.2, 0)
          ≤ dist (q₁ (φ k)) ((p₁ (φ k)).1, (p₁ (φ k)).2, 0) +
              dist ((p₁ (φ k)).1, (p₁ (φ k)).2, 0) (p_star.1, p_star.2, 0) := dist_triangle _ _ _
        _ < 1 / (((φ k : ℕ) : ℝ) + 1) + ε / 2 := add_lt_add (hd₁ (φ k)) hk₁
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
    have hτ₁_lim : Tendsto (fun k => (q₁ (φ k)).2.2) atTop (𝓝 0) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hq₁_lim
    have hτ₂_lim : Tendsto (fun k => (q₂ (φ k)).2.2) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(tendsto_order.mp hinv_lim).2 ε hε] with k hk
      have hlt : dist (q₂ (φ k)).2.2 0 ≤ dist (q₂ (φ k)) ((p₂ (φ k)).1, (p₂ (φ k)).2, 0) :=
        (le_max_right _ _).trans (le_max_right _ _)
      exact lt_of_le_of_lt hlt ((hd₂ (φ k)).trans hk)
    have hq₂_lim : Tendsto (fun k => q₂ (φ k)) atTop (𝓝 (p_star.1, p_star.2, 0)) := by
      have hs_eq : ∀ k, (q₂ (φ k)).1 = (q₁ (φ k)).1 := fun k =>
        (Prod.ext_iff.mp (hΦ_eq (φ k))).1.symm
      have hw_eq : ∀ k, (q₁ (φ k)).2.1 +
          (q₁ (φ k)).2.2 • bregmanEllipsoidNormal F (α (q₁ (φ k)).1) (q₁ (φ k)).2.1 =
          (q₂ (φ k)).2.1 +
          (q₂ (φ k)).2.2 • bregmanEllipsoidNormal F (α (q₂ (φ k)).1) (q₂ (φ k)).2.1 :=
        fun k => (Prod.ext_iff.mp (Prod.ext_iff.mp (hΦ_eq (φ k))).2).1
      have hdiff_z : Tendsto (fun k => (q₂ (φ k)).2.1 - (q₁ (φ k)).2.1) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k => ?_)
          ((hτ₁_lim.norm.add hτ₂_lim.norm).trans (by simp))
        have heq_k : (q₂ (φ k)).2.1 - (q₁ (φ k)).2.1 =
            (q₁ (φ k)).2.2 • bregmanEllipsoidNormal F (α (q₁ (φ k)).1) (q₁ (φ k)).2.1 -
            (q₂ (φ k)).2.2 • bregmanEllipsoidNormal F (α (q₂ (φ k)).1) (q₂ (φ k)).2.1 := by
          calc (q₂ (φ k)).2.1 - (q₁ (φ k)).2.1
              = ((q₂ (φ k)).2.1 +
                  (q₂ (φ k)).2.2 • bregmanEllipsoidNormal F (α (q₂ (φ k)).1) (q₂ (φ k)).2.1) -
                  (q₂ (φ k)).2.2 • bregmanEllipsoidNormal F (α (q₂ (φ k)).1) (q₂ (φ k)).2.1 -
                  (q₁ (φ k)).2.1 := by abel
            _ = ((q₁ (φ k)).2.1 +
                  (q₁ (φ k)).2.2 • bregmanEllipsoidNormal F (α (q₁ (φ k)).1) (q₁ (φ k)).2.1) -
                  (q₂ (φ k)).2.2 • bregmanEllipsoidNormal F (α (q₂ (φ k)).1) (q₂ (φ k)).2.1 -
                  (q₁ (φ k)).2.1 := by rw [← hw_eq k]
            _ = (q₁ (φ k)).2.2 • bregmanEllipsoidNormal F (α (q₁ (φ k)).1) (q₁ (φ k)).2.1 -
                  (q₂ (φ k)).2.2 • bregmanEllipsoidNormal F (α (q₂ (φ k)).1) (q₂ (φ k)).2.1 := by
                abel
        rw [heq_k]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (norm_bregmanEllipsoidNormal_le_one _ _ _)
        · rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (norm_bregmanEllipsoidNormal_le_one _ _ _)
      have hz₂_lim : Tendsto (fun k => (q₂ (φ k)).2.1) atTop (𝓝 p_star.2) := by
        have h1 : Tendsto (fun k => (q₁ (φ k)).2.1 + ((q₂ (φ k)).2.1 - (q₁ (φ k)).2.1))
            atTop (𝓝 (p_star.2 + 0)) :=
          ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hq₁_lim).add hdiff_z
        simpa using h1
      have hs₂_lim : Tendsto (fun k => (q₂ (φ k)).1) atTop (𝓝 p_star.1) := by
        have h1 : Tendsto (fun k => (q₁ (φ k)).1) atTop (𝓝 p_star.1) :=
          continuous_fst.continuousAt.tendsto.comp hq₁_lim
        exact h1.congr fun k => (hs_eq k).symm
      exact hs₂_lim.prodMk_nhds (hz₂_lim.prodMk_nhds hτ₂_lim)
    let e_star := e_loc ⟨p_star, hp_star⟩
    have hnhds : e_star.source ∈ 𝓝 (p_star.1, p_star.2, (0 : ℝ)) :=
      e_star.open_source.mem_nhds (he_mem ⟨p_star, hp_star⟩)
    obtain ⟨k, hk₁, hk₂⟩ := ((hq₁_lim.eventually hnhds).and (hq₂_lim.eventually hnhds)).exists
    have hinj_star : Set.InjOn Φ_tub e_star.source := by
      rw [← he_fn ⟨p_star, hp_star⟩]; exact e_star.injOn
    exact hq_ne (φ k) (hinj_star hk₁ hk₂ (hΦ_eq (φ k)))
  obtain ⟨n₀, hinj⟩ := hex_eps
  let W_tub := U_all ∩ (⋃ z ∈ Z₀, Metric.ball z ((1 : ℝ) / ((n₀ : ℝ) + 1)))
  have hW_open : IsOpen W_tub :=
    hU_open.inter (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  obtain ⟨Θ_tub, hΘ_fn, hΘ_src, -, hΘ_cd, hΘ_symm_cd⟩ :=
    openPartialHomeomorph_of_injOn_isInvertible hW_open
      (hΦ_cd.mono (inter_subset_left.trans hU_sub)) hinj
      (fun q hq => hU_inv q hq.1)
  refine ⟨Θ_tub, hΘ_fn, fun p hp => ?_, fun q hq => hU_sub (hΘ_src ▸ hq).1, hΘ_cd, hΘ_symm_cd⟩
  rw [hΘ_src]
  refine ⟨mem_iUnion.mpr ⟨⟨p, hp⟩, he_mem ⟨p, hp⟩⟩, mem_biUnion (⟨p, hp, rfl⟩ : _ ∈ Z₀) ?_⟩
  exact Metric.mem_ball_self (by positivity)

private lemma exists_implicit_normal_scale {d : ℕ} {F : Euc d → ℝ}
    (hF : ContDiff ℝ (∞ : ℕ∞ω) F) (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Euc d} (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I)
    {K₁ : Set ℝ} (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ I) :
    let M₁ := {p : ℝ × Euc d | p.1 ∈ K₁ ∧ p.2 ∈ bregmanEllipsoid F (α p.1)}
    let g_Q : (ℝ × ℝ × Euc d) × ℝ → ℝ := fun q =>
      bregmanTaylorQuad F (α q.1.1) q.1.2.1
        (q.1.2.2 + q.2 • bregmanEllipsoidNormal F (α q.1.1) q.1.2.2) - 1
    let Φ_Q : (ℝ × ℝ × Euc d) × ℝ → (ℝ × ℝ × Euc d) × ℝ := fun q => (q.1, g_Q q)
    ∃ (V_sz : Set (ℝ × Euc d)) (r₂ δ₁ : ℝ)
      (Ψ_Q : OpenPartialHomeomorph ((ℝ × ℝ × Euc d) × ℝ) ((ℝ × ℝ × Euc d) × ℝ)),
      IsOpen V_sz ∧ M₁ ⊆ V_sz ∧ (∀ p ∈ V_sz, p.1 ∈ I ∧ p.2 ≠ 0) ∧
      0 < r₂ ∧ 0 < δ₁ ∧ r₂ ≤ δ₁ ∧
      (Ψ_Q : _ → _) = Φ_Q ∧
      ({b : ℝ × ℝ × Euc d | (b.1, b.2.2) ∈ V_sz ∧ b.2.1 ∈ Ioo (-r₂) r₂} ×ˢ
        Ioo (-δ₁) δ₁ ⊆ Ψ_Q.source ∧
        (∀ q ∈ Ψ_Q.source, |q.2| < δ₁)) ∧
      (∀ p ∈ V_sz, ∀ r ∈ Ioo (-r₂) r₂, ((p.1, r, p.2), (0 : ℝ)) ∈ Ψ_Q.target) ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) Ψ_Q.symm Ψ_Q.target := by
  intro M₁ g_Q Φ_Q
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hM₁_comp : IsCompact M₁ :=
    isCompact_ellipsoidSliceBundle hF2 hF_pd hα.continuousOn hK₁ hK₁_sub
  rcases M₁.eq_empty_or_nonempty with hM₁_emp | hM₁_ne
  · -- Empty M₁: trivial empty open neighborhood V_sz = ∅
    have hΦ_emp : ContDiffOn ℝ (∞ : ℕ∞ω) Φ_Q ∅ := contDiffOn_empty
    obtain ⟨Ψ_Q, hΨ_fn, hΨ_src, -, -, hΨ_symm⟩ :=
      openPartialHomeomorph_of_injOn_isInvertible (E := (ℝ × ℝ × Euc d) × ℝ)
        (G := (ℝ × ℝ × Euc d) × ℝ) isOpen_empty hΦ_emp (Set.injOn_empty _)
        (fun _ h => False.elim h)
    refine ⟨∅, 1, 1, Ψ_Q, isOpen_empty, by simp [hM₁_emp], fun _ h => False.elim h,
      zero_lt_one, zero_lt_one, le_rfl, hΨ_fn,
      ⟨by simp [hΨ_src], fun _ h => False.elim (by rw [hΨ_src] at h; exact h)⟩,
      fun _ h => False.elim h, hΨ_symm⟩
  let Ω_base : Set (ℝ × ℝ × Euc d) := {b | b.1 ∈ I ∧ b.2.2 ≠ 0}
  have hΩ_base : IsOpen Ω_base :=
    (hI.preimage continuous_fst).inter
      (isOpen_ne.preimage (continuous_snd.comp continuous_snd))
  let Ω_Q : Set ((ℝ × ℝ × Euc d) × ℝ) := Ω_base ×ˢ (Set.univ : Set ℝ)
  have hΩ_Q : IsOpen Ω_Q := hΩ_base.prod isOpen_univ
  have hα_Q : ContDiffOn ℝ (∞ : ℕ∞ω) (fun q : (ℝ × ℝ × Euc d) × ℝ => α q.1.1) Ω_Q :=
    hα.comp (contDiff_fst.comp contDiff_fst).contDiffOn
      (fun (q : (ℝ × ℝ × Euc d) × ℝ) (hq : q ∈ Ω_Q) => hq.1.1)
  have hr_Q : ContDiffOn ℝ (∞ : ℕ∞ω) (fun q : (ℝ × ℝ × Euc d) × ℝ => q.1.2.1) Ω_Q :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffOn (s := Ω_Q)
  have hz_Q : ContDiffOn ℝ (∞ : ℕ∞ω) (fun q : (ℝ × ℝ × Euc d) × ℝ => q.1.2.2) Ω_Q :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).contDiffOn (s := Ω_Q)
  have hν_cd : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun q : (ℝ × ℝ × Euc d) × ℝ => bregmanEllipsoidNormal F (α q.1.1) q.1.2.2) Ω_Q :=
    ContDiffOn.comp (bregmanEllipsoidNormal_contDiffOn hF hF_pd) (hα_Q.prodMk hz_Q)
      (fun q hq => hq.1.2)
  have hg_cd : ContDiffOn ℝ (∞ : ℕ∞ω) g_Q Ω_Q := by
    have harg : ContDiffOn ℝ (∞ : ℕ∞ω)
        (fun q : (ℝ × ℝ × Euc d) × ℝ =>
          (α q.1.1, q.1.2.1,
            q.1.2.2 + q.2 • bregmanEllipsoidNormal F (α q.1.1) q.1.2.2)) Ω_Q :=
      hα_Q.prodMk (hr_Q.prodMk (hz_Q.add (contDiff_snd.contDiffOn.smul hν_cd)))
    exact ((bregmanTaylorQuad_contDiff hF).fun_comp_contDiffOn harg).sub contDiffOn_const
  let Dσ : (ℝ × ℝ × Euc d) × ℝ → ℝ := fun q => fderiv ℝ g_Q q ((0, 0, 0), 1)
  have hDσ_cont : ContinuousOn Dσ Ω_Q := by
    have hf_cd : ContDiffOn ℝ (∞ : ℕ∞ω) (fderiv ℝ g_Q) Ω_Q :=
      hg_cd.fderiv_of_isOpen hΩ_Q (by simp)
    exact hf_cd.continuousOn.clm_apply continuousOn_const
  have hderiv_τ : ∀ b ∈ Ω_base, ∀ τ : ℝ,
      HasDerivAt (fun u : ℝ => g_Q (b, u)) (Dσ (b, τ)) τ := by
    intro b hb τ
    have hdiff : DifferentiableAt ℝ g_Q (b, τ) :=
      ((hg_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn one_ne_zero).differentiableAt
        (hΩ_Q.mem_nhds ⟨hb, trivial⟩)
    have hl : HasDerivAt (fun u : ℝ => (b, u)) ((0, 0, 0), (1 : ℝ)) τ := by
      refine ((hasFDerivAt_const b τ).prodMk (hasFDerivAt_id τ)).congr_fderiv ?_
      ext <;> simp
    exact hdiff.hasFDerivAt.comp_hasDerivAt τ hl
  have hDσ_pos_M₁ : ∀ p ∈ M₁, 0 < Dσ ((p.1, 0, p.2), 0) := by
    intro ⟨s, z⟩ hp
    have hnz : z ≠ 0 := fun hz => by
      have := mem_bregmanEllipsoid_iff.mp hp.2; simp [hz] at this
    have hbΩ : (s, (0 : ℝ), z) ∈ Ω_base := ⟨hK₁_sub hp.1, hnz⟩
    have hd1 := hderiv_τ (s, 0, z) hbΩ 0
    have hfun : (fun u : ℝ => g_Q ((s, 0, z), u)) =
        fun u : ℝ => fderiv ℝ (fderiv ℝ F) (α s)
          (z + u • bregmanEllipsoidNormal F (α s) z)
          (z + u • bregmanEllipsoidNormal F (α s) z) - 1 := by
      ext u
      dsimp only [g_Q]
      rw [bregmanTaylorQuad_zero]
    rw [hfun] at hd1
    have hl : HasDerivAt (fun u : ℝ => z + u • bregmanEllipsoidNormal F (α s) z)
        (bregmanEllipsoidNormal F (α s) z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (bregmanEllipsoidNormal F (α s) z)).const_add z
    have hq_at := (hasFDerivAt_hessianQuad hF2 (α s) z).sub_const 1
    have hq_at' : HasFDerivAt (fun y : Euc d => fderiv ℝ (fderiv ℝ F) (α s) y y - 1)
        ((2 : ℝ) • innerSL ℝ (fderiv ℝ (gradient F) (α s) z))
        (z + (0 : ℝ) • bregmanEllipsoidNormal F (α s) z) := by
      simpa [zero_smul, add_zero] using hq_at
    have hd2 := hq_at'.comp_hasDerivAt 0 hl
    rw [hd1.unique hd2]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, bregmanEllipsoidNormal_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    obtain ⟨hgn_pos, -⟩ := norm_bregmanEllipsoidNormal hF2 hF_pd (α s) hnz
    have hval : 2 * (‖fderiv ℝ (gradient F) (α s) z‖⁻¹ * ‖fderiv ℝ (gradient F) (α s) z‖ ^ 2) =
        2 * ‖fderiv ℝ (gradient F) (α s) z‖ := by
      field_simp
    rw [hval]
    positivity
  let Ω_pos : Set ((ℝ × ℝ × Euc d) × ℝ) := {q ∈ Ω_Q | 0 < Dσ q}
  have hΩ_pos : IsOpen Ω_pos := hDσ_cont.isOpen_inter_preimage hΩ_Q isOpen_Ioi
  have hball : ∀ x : M₁, ∃ ε : ℝ, 0 < ε ∧
      Metric.ball ((x.1.1, (0 : ℝ), x.1.2), (0 : ℝ)) ε ⊆ Ω_pos := fun x =>
    Metric.isOpen_iff.mp hΩ_pos _ ⟨⟨⟨hK₁_sub x.2.1, fun hz => by
      have := mem_bregmanEllipsoid_iff.mp x.2.2
      change x.1.2 = 0 at hz
      rw [hz, map_zero] at this
      exact zero_ne_one this⟩, trivial⟩,
      hDσ_pos_M₁ x.1 x.2⟩
  choose ε_fn hε_pos hε_sub using hball
  have hcov : M₁ ⊆ ⋃ x : M₁, Metric.ball (x : ℝ × Euc d) (ε_fn x) := fun p hp =>
    mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hε_pos ⟨p, hp⟩)⟩
  obtain ⟨t_fin, ht_sub⟩ := hM₁_comp.elim_finite_subcover
    (fun x : M₁ => Metric.ball (x : ℝ × Euc d) (ε_fn x)) (fun _ => Metric.isOpen_ball) hcov
  have ht_ne : t_fin.Nonempty := by
    by_contra hte
    rw [Finset.not_nonempty_iff_eq_empty] at hte
    subst hte
    obtain ⟨p, hp⟩ := hM₁_ne
    have hp_empty : p ∈ (⋃ i ∈ (∅ : Finset M₁), Metric.ball (i : ℝ × Euc d) (ε_fn i)) := ht_sub hp
    simp at hp_empty
  let δ₁ : ℝ := (t_fin.image ε_fn).min' (ht_ne.image _)
  have hδ₁_pos : 0 < δ₁ := by
    have hmem : δ₁ ∈ t_fin.image ε_fn := Finset.min'_mem (t_fin.image ε_fn) (ht_ne.image _)
    obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp hmem
    rw [← hx_eq]; exact hε_pos x
  have hδ₁_le : ∀ x ∈ t_fin, δ₁ ≤ ε_fn x := fun x hx =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
  let U_sz : Set (ℝ × Euc d) := ⋃ x ∈ t_fin, Metric.ball (x : ℝ × Euc d) (ε_fn x)
  have hU_sz_open : IsOpen U_sz := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let W_Q : Set ((ℝ × ℝ × Euc d) × ℝ) :=
    {b : ℝ × ℝ × Euc d | (b.1, b.2.2) ∈ U_sz ∧ b.2.1 ∈ Ioo (-δ₁) δ₁} ×ˢ Ioo (-δ₁) δ₁
  have hW_Q_open : IsOpen W_Q :=
    ((hU_sz_open.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).inter
      (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))).prod isOpen_Ioo
  have hW_Q_sub : W_Q ⊆ Ω_pos := by
    rintro ⟨⟨s, r, z⟩, σ⟩ ⟨⟨hsz, hr⟩, hσ⟩
    obtain ⟨x, hxt, hx_ball⟩ := mem_iUnion₂.mp hsz
    have hle := hδ₁_le x hxt
    apply hε_sub x
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Prod.dist_eq, max_lt_iff]
      have hx_max := max_lt_iff.mp (Metric.mem_ball.mp hx_ball)
      refine ⟨hx_max.1, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hx_max.2⟩
      rw [Real.dist_eq, sub_zero]
      exact (abs_lt.mpr hr).trans_le hle
    · rw [Real.dist_eq, sub_zero]
      exact (abs_lt.mpr hσ).trans_le hle
  have hΦ_Q_cd : ContDiffOn ℝ (∞ : ℕ∞ω) Φ_Q W_Q :=
    contDiff_fst.contDiffOn.prodMk (hg_cd.mono fun q hq => (hW_Q_sub hq).1)
  have hΦ_Q_inj : Set.InjOn Φ_Q W_Q := by
    rintro ⟨b₁, σ₁⟩ h₁ ⟨b₂, σ₂⟩ h₂ heq
    have hb : b₁ = b₂ := (Prod.ext_iff.mp heq).1
    subst hb
    have hg_eq : g_Q (b₁, σ₁) = g_Q (b₁, σ₂) := (Prod.ext_iff.mp heq).2
    have hbΩ : b₁ ∈ Ω_base := (hW_Q_sub h₁).1.1
    have h1_fst : b₁ ∈ {b : ℝ × ℝ × Euc d | (b.1, b.2.2) ∈ U_sz ∧ b.2.1 ∈ Ioo (-δ₁) δ₁} := h₁.1
    have hmono : StrictMonoOn (fun u : ℝ => g_Q (b₁, u)) (Ioo (-δ₁) δ₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ₁) δ₁) ?_ fun u hu => ?_
      · intro u _
        exact (hderiv_τ b₁ hbΩ u).continuousAt.continuousWithinAt
      · rw [interior_Ioo] at hu
        rw [(hderiv_τ b₁ hbΩ u).deriv]
        exact (hW_Q_sub ⟨h1_fst, (hu : u ∈ Ioo (-δ₁) δ₁)⟩).2
    exact Prod.ext rfl (hmono.injOn h₁.2 h₂.2 hg_eq)
  have hΦ_Q_inv : ∀ q ∈ W_Q, (fderiv ℝ Φ_Q q).IsInvertible := by
    intro q hq
    have hq_pos : 0 < Dσ q := (hW_Q_sub hq).2
    have hg_diff : DifferentiableAt ℝ g_Q q :=
      ((hg_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn one_ne_zero).differentiableAt
        (hΩ_Q.mem_nhds (hW_Q_sub hq).1)
    let T := fderiv ℝ Φ_Q q
    have hT_at : HasFDerivAt Φ_Q
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ × Euc d) ℝ).prod (fderiv ℝ g_Q q)) q :=
      hasFDerivAt_fst.prodMk hg_diff.hasFDerivAt
    have hT_inj : Function.Injective T.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ⟨db, dσ⟩ hv
      change fderiv ℝ Φ_Q q (db, dσ) = 0 at hv
      rw [hT_at.fderiv] at hv
      have hdb : db = 0 := (Prod.ext_iff.mp hv).1
      subst hdb
      have hdσ_eq : fderiv ℝ g_Q q ((0, 0, 0), dσ) = 0 := (Prod.ext_iff.mp hv).2
      have hlin : ((0, 0, 0), dσ) = dσ • (((0 : ℝ), (0 : ℝ), (0 : Euc d)), (1 : ℝ)) := by
        ext <;> simp
      rw [hlin, map_smul, smul_eq_mul] at hdσ_eq
      have hdσ0 : dσ = 0 := (mul_eq_zero.mp hdσ_eq).resolve_right hq_pos.ne'
      simp [hdσ0]
    exact ⟨(LinearEquiv.ofBijective T.toLinearMap
      ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩).toContinuousLinearEquiv, rfl⟩
  obtain ⟨Ψ_Q, hΨ_fn, hΨ_src, -, -, hΨ_symm⟩ :=
    openPartialHomeomorph_of_injOn_isInvertible hW_Q_open hΦ_Q_cd hΦ_Q_inj hΦ_Q_inv
  have hM₁_tgt : ∀ p ∈ M₁, ((p.1, (0 : ℝ), p.2), (0 : ℝ)) ∈ Ψ_Q.target := by
    intro ⟨s, z⟩ hp
    have hsrc : ((s, (0 : ℝ), z), (0 : ℝ)) ∈ Ψ_Q.source := by
      rw [hΨ_src]
      exact ⟨⟨ht_sub hp, by simp [hδ₁_pos]⟩, by simp [hδ₁_pos]⟩
    have hval : Ψ_Q ((s, 0, z), 0) = ((s, 0, z), 0) := by
      rw [hΨ_fn]
      refine Prod.ext rfl ?_
      change g_Q ((s, 0, z), 0) = 0
      dsimp only [g_Q]
      rw [bregmanTaylorQuad_zero, zero_smul, add_zero, mem_bregmanEllipsoid_iff.mp hp.2, sub_self]
    rw [← hval]
    exact Ψ_Q.map_source hsrc
  have hball_t : ∀ x : M₁, ∃ η : ℝ, 0 < η ∧ η ≤ δ₁ ∧
      Metric.ball (x : ℝ × Euc d) η ⊆ U_sz ∧
      Metric.ball ((x.1.1, (0 : ℝ), x.1.2), (0 : ℝ)) η ⊆ Ψ_Q.target := by
    intro x
    obtain ⟨η₁, hη₁, hb₁⟩ := Metric.isOpen_iff.mp hU_sz_open x.1 (ht_sub x.2)
    obtain ⟨η₂, hη₂, hb₂⟩ := Metric.isOpen_iff.mp Ψ_Q.open_target _ (hM₁_tgt x.1 x.2)
    let η := min δ₁ (min η₁ η₂)
    refine ⟨η, lt_min hδ₁_pos (lt_min hη₁ hη₂), min_le_left _ _,
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hb₁,
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hb₂⟩
  choose η_fn hη_pos hη_le hη_U hη_tgt using hball_t
  have hcov2 : M₁ ⊆ ⋃ x : M₁, Metric.ball (x : ℝ × Euc d) (η_fn x) := fun p hp =>
    mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hη_pos ⟨p, hp⟩)⟩
  obtain ⟨t₂, ht₂_sub⟩ := hM₁_comp.elim_finite_subcover
    (fun x : M₁ => Metric.ball (x : ℝ × Euc d) (η_fn x)) (fun _ => Metric.isOpen_ball) hcov2
  have ht₂_ne : t₂.Nonempty := by
    by_contra hte
    rw [Finset.not_nonempty_iff_eq_empty] at hte
    subst hte
    obtain ⟨p, hp⟩ := hM₁_ne
    have hp_empty : p ∈ (⋃ i ∈ (∅ : Finset M₁), Metric.ball (i : ℝ × Euc d) (η_fn i)) := ht₂_sub hp
    simp at hp_empty
  let r₂ : ℝ := (t₂.image η_fn).min' (ht₂_ne.image _)
  have hr₂_pos : 0 < r₂ := by
    have hmem : r₂ ∈ t₂.image η_fn := Finset.min'_mem (t₂.image η_fn) (ht₂_ne.image _)
    obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp hmem
    rw [← hx_eq]; exact hη_pos x
  have hr₂_le : ∀ x ∈ t₂, r₂ ≤ η_fn x := fun x hx =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
  have hr₂_δ₁ : r₂ ≤ δ₁ := by
    obtain ⟨x, hx⟩ := ht₂_ne
    exact (hr₂_le x hx).trans (hη_le x)
  let V_sz : Set (ℝ × Euc d) := ⋃ x ∈ t₂, Metric.ball (x : ℝ × Euc d) (η_fn x)
  have hV_open : IsOpen V_sz := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hV_sub_U : V_sz ⊆ U_sz := iUnion₂_subset fun x _ => hη_U x
  have hV_Ω : ∀ p ∈ V_sz, p.1 ∈ I ∧ p.2 ≠ 0 := by
    intro ⟨s, z⟩ hp
    have hw : ((s, (0 : ℝ), z), (0 : ℝ)) ∈ W_Q :=
      ⟨⟨hV_sub_U hp, by simp [hδ₁_pos]⟩, by simp [hδ₁_pos]⟩
    exact (hW_Q_sub hw).1.1
  refine ⟨V_sz, r₂, δ₁, Ψ_Q, hV_open, ht₂_sub, hV_Ω, hr₂_pos, hδ₁_pos, hr₂_δ₁, hΨ_fn,
    ⟨?_, ?_⟩, ?_, hΨ_symm⟩
  · rintro ⟨b, σ⟩ ⟨⟨hbV, hbr⟩, hσ⟩
    rw [hΨ_src]
    exact ⟨⟨hV_sub_U hbV, Ioo_subset_Ioo (neg_le_neg hr₂_δ₁) hr₂_δ₁ hbr⟩, hσ⟩
  · intro q hq
    rw [hΨ_src] at hq
    exact abs_lt.mpr hq.2
  · intro ⟨s, z⟩ hp r hr
    obtain ⟨x, hxt, hx_ball⟩ := mem_iUnion₂.mp hp
    apply hη_tgt x
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hx_max := max_lt_iff.mp (Metric.mem_ball.mp hx_ball)
    refine ⟨?_, by simpa using hη_pos x⟩
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hx_max.1, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hx_max.2⟩
    rw [Real.dist_eq, sub_zero]
    exact (abs_lt.mpr hr).trans_le (hr₂_le x hxt)

private lemma uniform_spatial_iteratedFDeriv_tendsto_zero {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {W_inv : Set (ℝ × Euc d)} (hW_inv : IsOpen W_inv)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {H : ℝ × ℝ × Euc d → G}
    (hH : ContDiffOn ℝ (∞ : ℕ∞ω) H
      {p : ℝ × ℝ × Euc d | (p.1, p.2.2) ∈ W_inv ∧ p.2.1 ∈ Ioo (-r₀) r₀})
    (hH0 : ∀ p ∈ W_inv, H (p.1, 0, p.2) = 0)
    {M_K : Set (ℝ × Euc d)} (hM_K : IsCompact M_K) (hM_sub : M_K ⊆ W_inv)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ M_K,
      ‖iteratedFDeriv ℝ k (fun y : Euc d => H (p.1, Real.sqrt (2 * t), y)) p.2‖ < δ := by
  let W : Set (ℝ × ℝ × Euc d) :=
    {p : ℝ × ℝ × Euc d | (p.1, p.2.2) ∈ W_inv ∧ p.2.1 ∈ Ioo (-r₀) r₀}
  have hW_open : IsOpen W :=
    (hW_inv.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).inter
      (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))
  let ι₃ : Euc d →L[ℝ] ℝ × ℝ × Euc d :=
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × Euc d)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc d))
  have hjet_eq : ∀ p ∈ W,
      iteratedFDeriv ℝ k (fun y : Euc d => H (p.1, p.2.1, y)) p.2.2 =
        (iteratedFDeriv ℝ k H p).compContinuousLinearMap (fun _ => ι₃) := by
    rintro ⟨s, r, z⟩ hpW
    let T_shift : ℝ × ℝ × Euc d → ℝ × ℝ × Euc d := fun q => (s, r, 0) + q
    let U : Set (ℝ × ℝ × Euc d) := T_shift ⁻¹' W
    have hU_open : IsOpen U := hW_open.preimage (continuous_const.add continuous_id)
    let V : Set (Euc d) := ι₃ ⁻¹' U
    have hV_open : IsOpen V := hU_open.preimage ι₃.continuous
    have hzV : z ∈ V := by
      change (s, r, (0 : Euc d)) + ι₃ z ∈ W
      simpa [ι₃] using hpW
    have hU_cd : ContDiffOn ℝ (∞ : ℕ∞ω) (H ∘ T_shift) U :=
      hH.comp (contDiff_const.add contDiff_id).contDiffOn fun _ h => h
    have hfun : (fun y : Euc d => H (s, r, y)) = (H ∘ T_shift) ∘ ι₃ := by
      ext y; simp [T_shift, ι₃]
    have hV_eq : iteratedFDeriv ℝ k ((H ∘ T_shift) ∘ ι₃) z =
        iteratedFDerivWithin ℝ k ((H ∘ T_shift) ∘ ι₃) V z :=
      (iteratedFDerivWithin_eq_iteratedFDeriv hV_open.uniqueDiffOn
        ((hU_cd.comp_continuousLinearMap ι₃).contDiffAt (hV_open.mem_nhds hzV) |>.of_le
          (by simp)) hzV).symm
    have hU_eq : iteratedFDerivWithin ℝ k (H ∘ T_shift) U (ι₃ z) =
        iteratedFDeriv ℝ k (H ∘ T_shift) (ι₃ z) :=
      iteratedFDerivWithin_eq_iteratedFDeriv hU_open.uniqueDiffOn
        ((hU_cd.contDiffAt (hU_open.mem_nhds hzV)).of_le (by simp)) hzV
    rw [hfun, hV_eq,
      ι₃.iteratedFDerivWithin_comp_right hU_cd hU_open.uniqueDiffOn hV_open.uniqueDiffOn hzV
        (by simp),
      hU_eq]
    change (iteratedFDeriv ℝ k (fun q => H ((s, r, 0) + q)) (ι₃ z)).compContinuousLinearMap
        (fun _ => ι₃) =
      (iteratedFDeriv ℝ k H (s, r, z)).compContinuousLinearMap (fun _ => ι₃)
    rw [iteratedFDeriv_comp_add_left]
    simp [ι₃]
  have hjet_zero : ∀ p ∈ W_inv,
      iteratedFDeriv ℝ k (fun y : Euc d => H (p.1, 0, y)) p.2 = 0 := by
    intro ⟨s, z⟩ hp
    have hslice_open : IsOpen {y : Euc d | (s, y) ∈ W_inv} :=
      hW_inv.preimage (continuous_const.prodMk continuous_id)
    have hev : (fun y : Euc d => H (s, 0, y)) =ᶠ[𝓝 z] (fun _ => (0 : G)) :=
      Filter.eventually_of_mem (hslice_open.mem_nhds hp) fun y hy => hH0 (s, y) hy
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
    rcases k with _ | k
    · ext m; simp
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]
  have hjet_cont : ContinuousOn
      (fun p : ℝ × ℝ × Euc d =>
        ‖iteratedFDeriv ℝ k (fun y : Euc d => H (p.1, p.2.1, y)) p.2.2‖) W := by
    have h1 : ContinuousOn (iteratedFDerivWithin ℝ k H W) W :=
      hH.continuousOn_iteratedFDerivWithin (by simp) hW_open.uniqueDiffOn
    have h2 : ContinuousOn (iteratedFDeriv ℝ k H) W := h1.congr fun p hp =>
      (iteratedFDerivWithin_eq_iteratedFDeriv hW_open.uniqueDiffOn
        ((hH.contDiffAt (hW_open.mem_nhds hp)).of_le (by simp)) hp).symm
    let L_comp : ((ℝ × ℝ × Euc d) [×k]→L[ℝ] G) →L[ℝ] (Euc d [×k]→L[ℝ] G) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => ι₃)
    exact (continuous_norm.comp L_comp.continuous).comp_continuousOn h2 |>.congr
      fun p hp => congrArg norm (hjet_eq p hp)
  let U_good : Set (ℝ × ℝ × Euc d) :=
    {p ∈ W | ‖iteratedFDeriv ℝ k (fun y : Euc d => H (p.1, p.2.1, y)) p.2.2‖ < δ}
  have hU_open : IsOpen U_good := hjet_cont.isOpen_inter_preimage hW_open isOpen_Iio
  rcases M_K.eq_empty_or_nonempty with rfl | hM_ne
  · exact Eventually.of_forall fun _ _ hp => False.elim hp
  have hball : ∀ x : M_K, ∃ η : ℝ, 0 < η ∧
      Metric.ball (x.1.1, (0 : ℝ), x.1.2) η ⊆ U_good := fun x => by
    have hxW : (x.1.1, (0 : ℝ), x.1.2) ∈ W := ⟨hM_sub x.2, by simp [hr₀]⟩
    have hx0 : ‖iteratedFDeriv ℝ k (fun y : Euc d => H (x.1.1, 0, y)) x.1.2‖ < δ := by
      rw [hjet_zero x.1 (hM_sub x.2), norm_zero]; exact hδ
    exact Metric.isOpen_iff.mp hU_open _ ⟨hxW, hx0⟩
  choose η_fn hη_pos hη_sub using hball
  have hcov : M_K ⊆ ⋃ x : M_K, Metric.ball (x : ℝ × Euc d) (η_fn x) := fun p hp =>
    mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hη_pos ⟨p, hp⟩)⟩
  obtain ⟨t_fin, ht_sub⟩ := hM_K.elim_finite_subcover
    (fun x : M_K => Metric.ball (x : ℝ × Euc d) (η_fn x)) (fun _ => Metric.isOpen_ball) hcov
  have ht_ne : t_fin.Nonempty := by
    by_contra hte
    rw [Finset.not_nonempty_iff_eq_empty] at hte
    subst hte
    obtain ⟨p, hp⟩ := hM_ne
    have hp_empty : p ∈ (⋃ i ∈ (∅ : Finset M_K), Metric.ball (i : ℝ × Euc d) (η_fn i)) := ht_sub hp
    simp at hp_empty
  let r₁ : ℝ := (t_fin.image η_fn).min' (ht_ne.image _)
  have hr₁_pos : 0 < r₁ := by
    have hmem : r₁ ∈ t_fin.image η_fn := Finset.min'_mem (t_fin.image η_fn) (ht_ne.image _)
    obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp hmem
    rw [← hx_eq]; exact hη_pos x
  have hr₁_le : ∀ x ∈ t_fin, r₁ ≤ η_fn x := fun x hx =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
  let t₁ : ℝ := r₁ ^ 2 / 2
  have ht₁_pos : 0 < t₁ := by positivity
  filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht p hp
  have hr_lt : Real.sqrt (2 * t) < r₁ := by
    have h2t : 2 * t < r₁ ^ 2 := by
      have ht2 : t < t₁ := ht.2
      dsimp only [t₁] at ht2
      linarith
    exact (Real.sqrt_lt' hr₁_pos).mpr h2t
  obtain ⟨x, hxt, hx_ball⟩ := mem_iUnion₂.mp (ht_sub hp)
  have hx_max := max_lt_iff.mp (Metric.mem_ball.mp hx_ball)
  have hmem_U : (p.1, Real.sqrt (2 * t), p.2) ∈ U_good := by
    apply hη_sub x
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hx_max.1, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hx_max.2⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hr_lt.trans_le (hr₁_le x hxt)
  exact hmem_U.2

/-- **Infinitesimal Hessian-Ellipsoid Normal-Graph Asymptotics
(`prop:smoothvariationbregmanspheres-esoteric`, Part (3), `main.tex:3145–3163`, proof
`3352–3391`)**: for `1 ≤ d`, any $C^\infty$ potential `F : Euc d → ℝ` with everywhere
positive-definite Hessian, any $C^\infty$ pin curve `α` on an open set `I ⊆ ℝ`, and any compact
subset `K ⊆ I`, there exist `t₀ > 0`, open ambient domains `W ⊆ ℝ × ℝ × Euc d` and
`W_inv ⊆ ℝ × Euc d`, a $C^\infty$ normal-displacement function `σ : ℝ × ℝ × Euc d → ℝ` on `W`,
and a $C^\infty$ normal-projection map `π : ℝ × Euc d → Euc d` on `W_inv` such that:
1. At `r = 0`, `σ (s, 0, z) = 0` and `π (s, z) = z` for all `s ∈ K` and
   `z ∈ bregmanEllipsoid F (α s)`;
2. For every `s ∈ K` and `0 < t < t₀`, the normal-graph map
   `Ψ s t z := z + σ (s, √(2 * t), z) • bregmanEllipsoidNormal F (α s) z` maps
   `bregmanEllipsoid F (α s)` bijectively onto `rescaledBregmanSphere F (α s) t`, with smooth
   ambient inverse `π (s, ·)` on `rescaledBregmanSphere F (α s) t`;
3. As `t → 0⁺`, for every derivative order `k : ℕ`, both `z ↦ Ψ s t z - z` and
   `z ↦ σ (s, √(2 * t), z)` converge to `0` in `iteratedFDeriv ℝ k` uniformly over all `s ∈ K` and
   `z ∈ bregmanEllipsoid F (α s)`. -/
theorem bregmanRescaledSphere_normalGraph_tendsto {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ}
    (hF : ContDiff ℝ (∞ : ℕ∞ω) F) (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Euc d} (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I)
    {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ (t₀ : ℝ) (W : Set (ℝ × ℝ × Euc d)) (W_inv : Set (ℝ × Euc d))
      (σ : ℝ × ℝ × Euc d → ℝ) (π : ℝ × Euc d → Euc d),
      0 < t₀ ∧ IsOpen W ∧ IsOpen W_inv ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) σ W ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) π W_inv ∧
      (∀ s ∈ K, ∀ z ∈ bregmanEllipsoid F (α s),
        (s, z) ∈ W_inv ∧ π (s, z) = z ∧
        (∀ r ∈ Ioo (-Real.sqrt (2 * t₀)) (Real.sqrt (2 * t₀)), (s, r, z) ∈ W) ∧
        σ (s, 0, z) = 0) ∧
      (∀ s ∈ K, ∀ t ∈ Ioo (0 : ℝ) t₀,
        let Ψ : Euc d → Euc d := fun z =>
          z + σ (s, Real.sqrt (2 * t), z) • bregmanEllipsoidNormal F (α s) z
        Set.BijOn Ψ (bregmanEllipsoid F (α s)) (rescaledBregmanSphere F (α s) t) ∧
        (∀ z ∈ bregmanEllipsoid F (α s), (s, Ψ z) ∈ W_inv ∧ π (s, Ψ z) = z) ∧
        (∀ w ∈ rescaledBregmanSphere F (α s) t,
          (s, w) ∈ W_inv ∧ π (s, w) ∈ bregmanEllipsoid F (α s) ∧ Ψ (π (s, w)) = w)) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s ∈ K, ∀ z ∈ bregmanEllipsoid F (α s),
        ‖iteratedFDeriv ℝ k (fun y : Euc d =>
            (y + σ (s, Real.sqrt (2 * t), y) • bregmanEllipsoidNormal F (α s) y) - y) z‖ < δ ∧
          ‖iteratedFDeriv ℝ k (fun y : Euc d => σ (s, Real.sqrt (2 * t), y)) z‖ < δ) := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  obtain ⟨I₁, hI₁_open, hK_I₁, hK₁_comp, hK₁_sub⟩ := exists_precompact_open_superset hI hK hKI
  let K₁ := closure I₁
  let M₁ := {p : ℝ × Euc d | p.1 ∈ K₁ ∧ p.2 ∈ bregmanEllipsoid F (α p.1)}
  let M_K := {p : ℝ × Euc d | p.1 ∈ K ∧ p.2 ∈ bregmanEllipsoid F (α p.1)}
  have hM_K_comp : IsCompact M_K :=
    isCompact_ellipsoidSliceBundle hF2 hF_pd hα.continuousOn hK hKI
  have hM_K_M₁ : M_K ⊆ M₁ := fun p hp => ⟨subset_closure (hK_I₁ hp.1), hp.2⟩
  obtain ⟨Θ_tub, hΘ_fn, hΘ_M₁, hΘ_Ω, hΘ_cd, hΘ_symm_cd⟩ :=
    exists_tubular_diffeomorph_ellipsoid hF hF_pd hI hα hK₁_comp hK₁_sub
  obtain ⟨V_sz, r₂, δ₁, Ψ_Q, hV_open, hM₁_V, hV_Ω, hr₂_pos, hδ₁_pos, _, hΨ_fn,
    ⟨hW_sub_Ψ, hΨ_abs⟩, hV_tgt, hΨ_symm_cd⟩ :=
    exists_implicit_normal_scale hF hF_pd hI hα hK₁_comp hK₁_sub
  let π : ℝ × Euc d → Euc d := fun p => (Θ_tub.symm (p.1, p.2, 0)).2.1
  let τ_tub : ℝ × Euc d → ℝ := fun p => (Θ_tub.symm (p.1, p.2, 0)).2.2
  let W_inv0 : Set (ℝ × Euc d) := {p : ℝ × Euc d | (p.1, p.2, (0 : ℝ)) ∈ Θ_tub.target}
  have hW_inv0_open : IsOpen W_inv0 :=
    Θ_tub.open_target.preimage (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hsymm_cd0 : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun p : ℝ × Euc d => Θ_tub.symm (p.1, p.2, 0)) W_inv0 :=
    hΘ_symm_cd.comp
      (contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.prodMk contDiffOn_const))
      (fun (p : ℝ × Euc d) (hp : p ∈ W_inv0) => hp)
  let W_inv : Set (ℝ × Euc d) :=
    {p ∈ W_inv0 | p.1 ∈ I₁ ∧ p.2 ≠ 0 ∧ (p.1, π p) ∈ V_sz ∧ |τ_tub p| < δ₁}
  have hW_inv_open : IsOpen W_inv := by
    have hπ_cont : ContinuousOn π W_inv0 :=
      (continuous_fst.comp continuous_snd).comp_continuousOn hsymm_cd0.continuousOn
    have hτ_cont : ContinuousOn τ_tub W_inv0 :=
      (continuous_snd.comp continuous_snd).comp_continuousOn hsymm_cd0.continuousOn
    have h1 : IsOpen {p ∈ W_inv0 | p.1 ∈ I₁ ∧ p.2 ≠ 0} :=
      hW_inv0_open.inter ((hI₁_open.preimage continuous_fst).inter
        (isOpen_ne.preimage continuous_snd))
    have h2 : IsOpen {p ∈ W_inv0 | (p.1, π p) ∈ V_sz} :=
      (continuousOn_fst.prodMk hπ_cont).isOpen_inter_preimage hW_inv0_open hV_open
    have h3 : IsOpen {p ∈ W_inv0 | |τ_tub p| < δ₁} :=
      (continuous_abs.comp_continuousOn hτ_cont).isOpen_inter_preimage hW_inv0_open
        isOpen_Iio
    have heq : W_inv = {p ∈ W_inv0 | p.1 ∈ I₁ ∧ p.2 ≠ 0} ∩
        ({p ∈ W_inv0 | (p.1, π p) ∈ V_sz} ∩ {p ∈ W_inv0 | |τ_tub p| < δ₁}) := by
      ext p; simp only [W_inv, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [heq]
    exact h1.inter (h2.inter h3)
  have hπ_cd : ContDiffOn ℝ (∞ : ℕ∞ω) π W_inv :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hsymm_cd0).mono fun p hp => hp.1
  have hW_inv_props : ∀ p ∈ W_inv,
      (Θ_tub.symm (p.1, p.2, 0)).1 = p.1 ∧
      π p ∈ bregmanEllipsoid F (α p.1) ∧
      π p + τ_tub p • bregmanEllipsoidNormal F (α p.1) (π p) = p.2 := by
    intro ⟨s, w⟩ hp
    have hrinv := Θ_tub.right_inv hp.1
    rw [hΘ_fn] at hrinv
    set q := Θ_tub.symm (s, w, 0)
    have hq1 : q.1 = s := (Prod.ext_iff.mp hrinv).1
    have hq23 := (Prod.ext_iff.mp hrinv).2
    have hq2 : q.2.1 + q.2.2 • bregmanEllipsoidNormal F (α q.1) q.2.1 = w :=
      (Prod.ext_iff.mp hq23).1
    have hq3 : fderiv ℝ (fderiv ℝ F) (α q.1) q.2.1 q.2.1 - 1 = 0 :=
      (Prod.ext_iff.mp hq23).2
    rw [hq1] at hq2 hq3
    exact ⟨hq1, mem_bregmanEllipsoid_iff.mpr (sub_eq_zero.mp hq3), hq2⟩
  have hM₁_I₁_W_inv : ∀ s ∈ I₁, ∀ z ∈ bregmanEllipsoid F (α s),
      (s, z) ∈ W_inv ∧ Θ_tub.symm (s, z, 0) = (s, z, 0) ∧ π (s, z) = z ∧ τ_tub (s, z) = 0 := by
    intro s hs z hz
    have hpM₁ : (s, z) ∈ M₁ := ⟨subset_closure hs, hz⟩
    have hsrc : (s, z, (0 : ℝ)) ∈ Θ_tub.source := hΘ_M₁ (s, z) hpM₁
    have hval : Θ_tub (s, z, 0) = (s, z, 0) := by
      rw [hΘ_fn]; simp [mem_bregmanEllipsoid_iff.mp hz]
    have hsym : Θ_tub.symm (s, z, 0) = (s, z, 0) := by
      conv_lhs => rw [← hval]
      exact Θ_tub.left_inv hsrc
    have htgt : (s, z, (0 : ℝ)) ∈ Θ_tub.target := hval ▸ Θ_tub.map_source hsrc
    have hnz : z ≠ 0 := (hΘ_Ω (s, z, 0) hsrc).2
    have hπ_eq : π (s, z) = z := by simp [π, hsym]
    have hτ_eq : τ_tub (s, z) = 0 := by simp [τ_tub, hsym]
    refine ⟨⟨htgt, hs, hnz, ?_, ?_⟩, hsym, hπ_eq, hτ_eq⟩
    · rw [hπ_eq]; exact hM₁_V hpM₁
    · rw [hτ_eq, abs_zero]; exact hδ₁_pos
  -- Step 1: Uniform r_surj > 0 so {w | Q(α s, r, w) = 1} lies in W_inv for s ∈ K, |r| < r_surj
  obtain ⟨r_b, R_b, hr_b_pos, _, hR_b⟩ := uniform_bound_bregmanTaylorQuad_levelOne hd hF2 hF_pd
    (hK.image_of_continuousOn (hα.continuousOn.mono hKI))
  have hex_rsurj : ∃ n : ℕ, ∀ s ∈ K, ∀ r : ℝ, |r| < min r_b (1 / ((n : ℝ) + 1)) →
      ∀ w : Euc d, bregmanTaylorQuad F (α s) r w = 1 → (s, w) ∈ W_inv := by
    by_contra hno
    push Not at hno
    choose s_n hs_n r_n hr_n w_n hw_n hnot_W using hno
    have hmem_cb : ∀ n : ℕ, (s_n n, w_n n) ∈ K ×ˢ Metric.closedBall (0 : Euc d) R_b := by
      intro n
      refine ⟨hs_n n, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR_b (α (s_n n)) ⟨s_n n, hs_n n, rfl⟩ (r_n n)
        ((hr_n n).le.trans (min_le_left _ _)) (w_n n) (hw_n n)
    obtain ⟨⟨s_star, w_star⟩, ⟨hs_star, _⟩, φ, hφ_mono, hsw_lim⟩ :=
      (hK.prod (isCompact_closedBall 0 R_b)).tendsto_subseq hmem_cb
    have hr_lim : Tendsto (fun k => r_n (φ k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      rw [Real.norm_eq_abs]
      exact ((hr_n (φ k)).trans_le (min_le_right _ _)).le
    have hs_lim : Tendsto (fun k => s_n (φ k)) atTop (𝓝 s_star) :=
      continuous_fst.continuousAt.tendsto.comp hsw_lim
    have hw_lim : Tendsto (fun k => w_n (φ k)) atTop (𝓝 w_star) :=
      continuous_snd.continuousAt.tendsto.comp hsw_lim
    have hα_lim : Tendsto (fun k => α (s_n (φ k))) atTop (𝓝 (α s_star)) :=
      (hα.continuousOn.continuousAt (hI.mem_nhds (hKI hs_star))).tendsto.comp hs_lim
    have hQ_lim : Tendsto (fun k => bregmanTaylorQuad F (α (s_n (φ k))) (r_n (φ k)) (w_n (φ k)))
        atTop (𝓝 (bregmanTaylorQuad F (α s_star) 0 w_star)) :=
      (bregmanTaylorQuad_contDiff hF).continuous.continuousAt.tendsto.comp
        (hα_lim.prodMk_nhds (hr_lim.prodMk_nhds hw_lim))
    have hQ_one : bregmanTaylorQuad F (α s_star) 0 w_star = 1 :=
      tendsto_nhds_unique hQ_lim (tendsto_const_nhds.congr fun k => (hw_n (φ k)).symm)
    rw [bregmanTaylorQuad_zero] at hQ_one
    have hstar_W : (s_star, w_star) ∈ W_inv :=
      (hM₁_I₁_W_inv s_star (hK_I₁ hs_star) w_star (mem_bregmanEllipsoid_iff.mpr hQ_one)).1
    obtain ⟨k, hk⟩ := (hsw_lim.eventually (hW_inv_open.mem_nhds hstar_W)).exists
    exact hnot_W (φ k) hk
  obtain ⟨n_surj, hsurj_W⟩ := hex_rsurj
  let r_surj : ℝ := min r₂ (min r_b (1 / ((n_surj : ℝ) + 1)))
  have hr_surj_pos : 0 < r_surj := lt_min hr₂_pos (lt_min hr_b_pos (by positivity))
  -- Define σ on W0 := {p | (p.1, p.2.2) ∈ W_inv ∧ p.2.1 ∈ Ioo (-r₂) r₂}
  let W0 : Set (ℝ × ℝ × Euc d) :=
    {p : ℝ × ℝ × Euc d | (p.1, p.2.2) ∈ W_inv ∧ p.2.1 ∈ Ioo (-r₂) r₂}
  have hW0_open : IsOpen W0 :=
    (hW_inv_open.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).inter
      (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))
  let σ : ℝ × ℝ × Euc d → ℝ := fun p => (Ψ_Q.symm ((p.1, p.2.1, π (p.1, p.2.2)), 0)).2
  have hσ_cd0 : ContDiffOn ℝ (∞ : ℕ∞ω) σ W0 := by
    have hπ_W0 : ContDiffOn ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ × Euc d => π (p.1, p.2.2)) W0 :=
      hπ_cd.comp
        (contDiff_fst.contDiffOn.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
        (fun (p : ℝ × ℝ × Euc d) (hp : p ∈ W0) => hp.1)
    have hmap : ContDiffOn ℝ (∞ : ℕ∞ω)
        (fun p : ℝ × ℝ × Euc d => ((p.1, p.2.1, π (p.1, p.2.2)), (0 : ℝ))) W0 :=
      (contDiff_fst.contDiffOn.prodMk
        ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk hπ_W0)).prodMk contDiffOn_const
    exact contDiff_snd.comp_contDiffOn
      (hΨ_symm_cd.comp hmap fun p hp => hV_tgt (p.1, π (p.1, p.2.2)) hp.1.2.2.2.1 p.2.1 hp.2)
  have hσ_zero_W_inv : ∀ p ∈ W_inv, σ (p.1, 0, p.2) = 0 := by
    intro ⟨s, y⟩ hp
    obtain ⟨_, hπ_ell, -⟩ := hW_inv_props (s, y) hp
    have hpM₁ : (s, π (s, y)) ∈ M₁ := ⟨subset_closure hp.2.1, hπ_ell⟩
    have hsrc : ((s, (0 : ℝ), π (s, y)), (0 : ℝ)) ∈ Ψ_Q.source :=
      hW_sub_Ψ ⟨⟨hM₁_V hpM₁, by simp [hr₂_pos]⟩, by simp [hδ₁_pos]⟩
    have hval : Ψ_Q ((s, 0, π (s, y)), 0) = ((s, 0, π (s, y)), 0) := by
      rw [hΨ_fn]
      refine Prod.ext rfl ?_
      dsimp only
      rw [bregmanTaylorQuad_zero, zero_smul, add_zero, mem_bregmanEllipsoid_iff.mp hπ_ell, sub_self]
    have hsym : Ψ_Q.symm ((s, 0, π (s, y)), 0) = ((s, 0, π (s, y)), 0) := by
      conv_lhs => rw [← hval]
      exact Ψ_Q.left_inv hsrc
    simp [σ, hsym]
  -- Step 2: Shrink r₀ ≤ r_surj so for (s, z) ∈ M_K and |r| < r₀,
  -- (s, z, σ(s, r, z)) ∈ Θ_tub.source and (s, z + σ(s, r, z) • ν(α s, z)) ∈ W_inv
  let U_fwd : Set (ℝ × ℝ × Euc d) :=
    {p ∈ W0 | (p.1, p.2.2, σ p) ∈ Θ_tub.source ∧
      (p.1, p.2.2 + σ p • bregmanEllipsoidNormal F (α p.1) p.2.2) ∈ W_inv}
  have hU_fwd_open : IsOpen U_fwd := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ × Euc d => (p.1, p.2.2, σ p)) W0 :=
      continuousOn_fst.prodMk ((continuous_snd.comp continuous_snd).continuousOn.prodMk
        hσ_cd0.continuousOn)
    have hα_W0 : ContinuousOn (fun p : ℝ × ℝ × Euc d => α p.1) W0 :=
      hα.continuousOn.comp continuousOn_fst
        (fun (p : ℝ × ℝ × Euc d) (hp : p ∈ W0) => hK₁_sub (subset_closure hp.1.2.1))
    have hν_w0 : ContinuousOn
        (fun p : ℝ × ℝ × Euc d => bregmanEllipsoidNormal F (α p.1) p.2.2) W0 :=
      (bregmanEllipsoidNormal_contDiffOn hF hF_pd).continuousOn.comp
        (hα_W0.prodMk (continuous_snd.comp continuous_snd).continuousOn)
        (fun (p : ℝ × ℝ × Euc d) (hp : p ∈ W0) => hp.1.2.2.1)
    have h2 : ContinuousOn
        (fun p : ℝ × ℝ × Euc d =>
          (p.1, p.2.2 + σ p • bregmanEllipsoidNormal F (α p.1) p.2.2)) W0 :=
      continuousOn_fst.prodMk
        ((continuous_snd.comp continuous_snd).continuousOn.add
          (hσ_cd0.continuousOn.smul hν_w0))
    have hA : IsOpen {p ∈ W0 | (p.1, p.2.2, σ p) ∈ Θ_tub.source} :=
      h1.isOpen_inter_preimage hW0_open Θ_tub.open_source
    have hB : IsOpen
        {p ∈ W0 | (p.1, p.2.2 + σ p • bregmanEllipsoidNormal F (α p.1) p.2.2) ∈ W_inv} :=
      h2.isOpen_inter_preimage hW0_open hW_inv_open
    have heq : U_fwd = {p ∈ W0 | (p.1, p.2.2, σ p) ∈ Θ_tub.source} ∩
        {p ∈ W0 | (p.1, p.2.2 + σ p • bregmanEllipsoidNormal F (α p.1) p.2.2) ∈ W_inv} := by
      ext p; simp only [U_fwd, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [heq]
    exact hA.inter hB
  have hex_r0 : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ r_surj ∧
      ∀ p ∈ M_K, ∀ r ∈ Ioo (-r₀) r₀, (p.1, r, p.2) ∈ U_fwd := by
    rcases M_K.eq_empty_or_nonempty with hMK_emp | hMK_ne
    · exact ⟨r_surj, hr_surj_pos, le_rfl, fun _ hp => False.elim (by simp [hMK_emp] at hp)⟩
    have hM_U : ∀ x : M_K, (x.1.1, (0 : ℝ), x.1.2) ∈ U_fwd := by
      intro x
      have hxW_inv : (x.1.1, x.1.2) ∈ W_inv :=
        (hM₁_I₁_W_inv x.1.1 (hK_I₁ x.2.1) x.1.2 x.2.2).1
      have hσ0 : σ (x.1.1, 0, x.1.2) = 0 := hσ_zero_W_inv _ hxW_inv
      refine ⟨⟨hxW_inv, by simp [hr₂_pos]⟩, ?_, ?_⟩
      · rw [hσ0]; exact hΘ_M₁ x.1 (hM_K_M₁ x.2)
      · rw [hσ0, zero_smul, add_zero]; exact hxW_inv
    have hb : ∀ x : M_K, ∃ η : ℝ, 0 < η ∧
        Metric.ball (x.1.1, (0 : ℝ), x.1.2) η ⊆ U_fwd := fun x =>
      Metric.isOpen_iff.mp hU_fwd_open _ (hM_U x)
    choose η_f hη_f_pos hη_f_sub using hb
    have hcov_f : M_K ⊆ ⋃ x : M_K, Metric.ball (x : ℝ × Euc d) (η_f x) := fun p hp =>
      mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hη_f_pos ⟨p, hp⟩)⟩
    obtain ⟨tf, htf_sub⟩ := hM_K_comp.elim_finite_subcover
      (fun x : M_K => Metric.ball (x : ℝ × Euc d) (η_f x)) (fun _ => Metric.isOpen_ball) hcov_f
    have htf_ne : tf.Nonempty := by
      by_contra hte
      rw [Finset.not_nonempty_iff_eq_empty] at hte
      subst hte
      obtain ⟨p, hp⟩ := hMK_ne
      have : p ∈ (∅ : Set (ℝ × Euc d)) := by simpa using htf_sub hp
      exact this
    let r_f : ℝ := (tf.image η_f).min' (htf_ne.image _)
    have hr_f_pos : 0 < r_f := by
      have hmem : r_f ∈ tf.image η_f := Finset.min'_mem (tf.image η_f) (htf_ne.image _)
      obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp hmem
      rw [← hx_eq]; exact hη_f_pos x
    let r₀ := min r_surj r_f
    refine ⟨r₀, lt_min hr_surj_pos hr_f_pos, min_le_left _ _, fun p hp r hr => ?_⟩
    obtain ⟨x, hxt, hx_b⟩ := mem_iUnion₂.mp (htf_sub hp)
    have hle : r₀ ≤ η_f x :=
      (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hxt))
    have hx_m := max_lt_iff.mp (Metric.mem_ball.mp hx_b)
    apply hη_f_sub x
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hx_m.1, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hx_m.2⟩
    rw [Real.dist_eq, sub_zero]
    exact (abs_lt.mpr hr).trans_le hle
  obtain ⟨r₀, hr₀_pos, hr₀_le_surj, hr₀_U⟩ := hex_r0
  have hr₀_le_r₂ : r₀ ≤ r₂ := hr₀_le_surj.trans (min_le_left _ _)
  let t₀ : ℝ := r₀ ^ 2 / 2
  have ht₀_pos : 0 < t₀ := by positivity
  have hsqrt_t₀ : Real.sqrt (2 * t₀) = r₀ := by
    dsimp only [t₀]
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq hr₀_pos.le]
  let W : Set (ℝ × ℝ × Euc d) :=
    {p : ℝ × ℝ × Euc d | (p.1, p.2.2) ∈ W_inv ∧ p.2.1 ∈ Ioo (-r₀) r₀}
  have hW_open : IsOpen W :=
    (hW_inv_open.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).inter
      (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))
  have hW_sub_W0 : W ⊆ W0 := fun p hp =>
    ⟨hp.1, Ioo_subset_Ioo (neg_le_neg hr₀_le_r₂) hr₀_le_r₂ hp.2⟩
  have hσ_cd : ContDiffOn ℝ (∞ : ℕ∞ω) σ W := hσ_cd0.mono hW_sub_W0
  refine ⟨t₀, W, W_inv, σ, π, ht₀_pos, hW_open, hW_inv_open, hσ_cd, hπ_cd, ?_, ?_, ?_⟩
  · -- Basepoint properties at r = 0
    intro s hs z hz
    obtain ⟨hzW_inv, _, hπ_eq, _⟩ := hM₁_I₁_W_inv s (hK_I₁ hs) z hz
    refine ⟨hzW_inv, hπ_eq, ?_, hσ_zero_W_inv (s, z) hzW_inv⟩
    rw [hsqrt_t₀]
    intro r hr
    exact ⟨hzW_inv, hr⟩
  · -- Normal-graph diffeomorphism for 0 < t < t₀
    intro s hs t ht
    let r := Real.sqrt (2 * t)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos two_pos ht.1)
    have hr_lt : r < r₀ := by
      have ht2 : t < t₀ := ht.2
      dsimp only [t₀] at ht2
      have h2t : 2 * t < r₀ ^ 2 := by linarith
      exact (Real.sqrt_lt' hr₀_pos).mpr h2t
    have hr_Ioo : r ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr_lt⟩
    have hr_Ioo2 : r ∈ Ioo (-r₂) r₂ :=
      Ioo_subset_Ioo (neg_le_neg hr₀_le_r₂) hr₀_le_r₂ hr_Ioo
    let Ψ : Euc d → Euc d := fun z =>
      z + σ (s, r, z) • bregmanEllipsoidNormal F (α s) z
    have hfwd : ∀ z ∈ bregmanEllipsoid F (α s),
        Ψ z ∈ rescaledBregmanSphere F (α s) t ∧ (s, Ψ z) ∈ W_inv ∧ π (s, Ψ z) = z := by
      intro z hz
      obtain ⟨hzW, _, hπ_z, _⟩ := hM₁_I₁_W_inv s (hK_I₁ hs) z hz
      have hUf := hr₀_U (s, z) ⟨hs, hz⟩ r hr_Ioo
      have htgt_Ψ : ((s, r, π (s, z)), (0 : ℝ)) ∈ Ψ_Q.target :=
        hV_tgt (s, π (s, z)) hzW.2.2.2.1 r hr_Ioo2
      have hrinv_Q := Ψ_Q.right_inv htgt_Ψ
      rw [hΨ_fn] at hrinv_Q
      set qQ := Ψ_Q.symm ((s, r, π (s, z)), 0)
      have hqQ1 : qQ.1 = (s, r, z) := by
        have := (Prod.ext_iff.mp hrinv_Q).1
        rwa [hπ_z] at this
      have hqQ2 : bregmanTaylorQuad F (α qQ.1.1) qQ.1.2.1
          (qQ.1.2.2 + qQ.2 • bregmanEllipsoidNormal F (α qQ.1.1) qQ.1.2.2) - 1 = 0 :=
        (Prod.ext_iff.mp hrinv_Q).2
      rw [hqQ1] at hqQ2
      have hQ1 : bregmanTaylorQuad F (α s) r (Ψ z) = 1 := sub_eq_zero.mp hqQ2
      have hmem_res : Ψ z ∈ rescaledBregmanSphere F (α s) t :=
        (mem_rescaledBregmanSphere_iff_bregmanTaylorQuad hF2 (α s) ht.1 (Ψ z)).mpr hQ1
      have hΘ_src_z : (s, z, σ (s, r, z)) ∈ Θ_tub.source := hUf.2.1
      have hΘ_val : Θ_tub (s, z, σ (s, r, z)) = (s, Ψ z, 0) := by
        rw [hΘ_fn]; simp [Ψ, mem_bregmanEllipsoid_iff.mp hz]
      have hπ_Ψ : π (s, Ψ z) = z := by
        dsimp only [π]
        rw [← hΘ_val, Θ_tub.left_inv hΘ_src_z]
      exact ⟨hmem_res, hUf.2.2, hπ_Ψ⟩
    have hbwd : ∀ w ∈ rescaledBregmanSphere F (α s) t,
        (s, w) ∈ W_inv ∧ π (s, w) ∈ bregmanEllipsoid F (α s) ∧ Ψ (π (s, w)) = w := by
      intro w hw
      have hQw : bregmanTaylorQuad F (α s) r w = 1 :=
        (mem_rescaledBregmanSphere_iff_bregmanTaylorQuad hF2 (α s) ht.1 w).mp hw
      have hr_abs : |r| < min r_b (1 / ((n_surj : ℝ) + 1)) := by
        rw [abs_of_pos hr_pos]
        exact hr_lt.trans_le (hr₀_le_surj.trans (min_le_right _ _))
      have hw_Winv : (s, w) ∈ W_inv := hsurj_W s hs r hr_abs w hQw
      obtain ⟨_, hπw_ell, hw_decomp⟩ := hW_inv_props (s, w) hw_Winv
      set z := π (s, w)
      obtain ⟨_, _, hπ_z, _⟩ := hM₁_I₁_W_inv s (hK_I₁ hs) z hπw_ell
      have hqQ_src : ((s, r, z), τ_tub (s, w)) ∈ Ψ_Q.source :=
        hW_sub_Ψ ⟨⟨hw_Winv.2.2.2.1, hr_Ioo2⟩, abs_lt.mp hw_Winv.2.2.2.2⟩
      have hqQ_val : Ψ_Q ((s, r, z), τ_tub (s, w)) = ((s, r, z), 0) := by
        rw [hΨ_fn]
        refine Prod.ext rfl ?_
        change bregmanTaylorQuad F (α s) r
          (z + τ_tub (s, w) • bregmanEllipsoidNormal F (α s) z) - 1 = 0
        rw [hw_decomp, hQw, sub_self]
      have hσ_z : σ (s, r, z) = τ_tub (s, w) := by
        dsimp only [σ]
        rw [hπ_z, ← hqQ_val, Ψ_Q.left_inv hqQ_src]
      refine ⟨hw_Winv, hπw_ell, ?_⟩
      dsimp only [Ψ]
      rw [hσ_z, hw_decomp]
    refine ⟨⟨fun z hz => (hfwd z hz).1, ?_, fun w hw =>
      ⟨π (s, w), (hbwd w hw).2.1, (hbwd w hw).2.2⟩⟩,
      fun z hz => ⟨(hfwd z hz).2.1, (hfwd z hz).2.2⟩, hbwd⟩
    intro z₁ hz₁ z₂ hz₂ heq
    change Ψ z₁ = Ψ z₂ at heq
    calc z₁ = π (s, Ψ z₁) := (hfwd z₁ hz₁).2.2.symm
      _ = π (s, Ψ z₂) := by rw [heq]
      _ = z₂ := (hfwd z₂ hz₂).2.2
  · -- Uniform C^k convergence for all k : ℕ as t → 0^+
    intro k δ hδ
    let H₂ : ℝ × ℝ × Euc d → Euc d := fun p =>
      (p.2.2 + σ p • bregmanEllipsoidNormal F (α p.1) p.2.2) - p.2.2
    have hα_W : ContDiffOn ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ × Euc d => α p.1) W :=
      hα.comp (contDiff_fst.contDiffOn (s := W))
        (fun (p : ℝ × ℝ × Euc d) (hp : p ∈ W) => hK₁_sub (subset_closure hp.1.2.1))
    have hz_W : ContDiffOn ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ × Euc d => p.2.2) W :=
      (contDiff_snd.comp contDiff_snd).contDiffOn (s := W)
    have hν_W : ContDiffOn ℝ (∞ : ℕ∞ω)
        (fun p : ℝ × ℝ × Euc d => bregmanEllipsoidNormal F (α p.1) p.2.2) W :=
      (bregmanEllipsoidNormal_contDiffOn hF hF_pd).comp (hα_W.prodMk hz_W)
        fun p hp => hp.1.2.2.1
    have hH₂_cd : ContDiffOn ℝ (∞ : ℕ∞ω) H₂ W :=
      (hz_W.add (hσ_cd.smul hν_W)).sub hz_W
    have hH₂_0 : ∀ p ∈ W_inv, H₂ (p.1, 0, p.2) = 0 := by
      intro p hp
      simp [H₂, hσ_zero_W_inv p hp]
    have hM_K_W_inv : M_K ⊆ W_inv := fun ⟨s, z⟩ ⟨hs, hz⟩ =>
      (hM₁_I₁_W_inv s (hK_I₁ hs) z hz).1
    have hev₁ := uniform_spatial_iteratedFDeriv_tendsto_zero hW_inv_open hr₀_pos hH₂_cd hH₂_0
      hM_K_comp hM_K_W_inv k hδ
    have hev₂ := uniform_spatial_iteratedFDeriv_tendsto_zero hW_inv_open hr₀_pos hσ_cd
      hσ_zero_W_inv hM_K_comp hM_K_W_inv k hδ
    filter_upwards [hev₁, hev₂] with t ht₁ ht₂ s hs z hz
    exact ⟨ht₁ (s, z) ⟨hs, hz⟩, ht₂ (s, z) ⟨hs, hz⟩⟩

/-- Local-neighbourhood form of `bregmanRescaledSphere_normalGraph_tendsto`: around every `s₀ ∈ I`,
there is an open neighbourhood `I₀ ⊆ I` of `s₀` on which the normal-graph $C^\infty$ convergence of
`rescaledBregmanSphere F (α s) t` to `bregmanEllipsoid F (α s)` holds uniformly in `s ∈ I₀`. -/
theorem bregmanRescaledSphere_normalGraph_tendsto_nhds {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ}
    (hF : ContDiff ℝ (∞ : ℕ∞ω) F) (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Euc d} (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ (I₀ : Set ℝ) (t₀ : ℝ) (W : Set (ℝ × ℝ × Euc d)) (W_inv : Set (ℝ × Euc d))
      (σ : ℝ × ℝ × Euc d → ℝ) (π : ℝ × Euc d → Euc d),
      IsOpen I₀ ∧ s₀ ∈ I₀ ∧ I₀ ⊆ I ∧ 0 < t₀ ∧ IsOpen W ∧ IsOpen W_inv ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) σ W ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) π W_inv ∧
      (∀ s ∈ I₀, ∀ z ∈ bregmanEllipsoid F (α s),
        (s, z) ∈ W_inv ∧ π (s, z) = z ∧
        (∀ r ∈ Ioo (-Real.sqrt (2 * t₀)) (Real.sqrt (2 * t₀)), (s, r, z) ∈ W) ∧
        σ (s, 0, z) = 0) ∧
      (∀ s ∈ I₀, ∀ t ∈ Ioo (0 : ℝ) t₀,
        let Ψ : Euc d → Euc d := fun z =>
          z + σ (s, Real.sqrt (2 * t), z) • bregmanEllipsoidNormal F (α s) z
        Set.BijOn Ψ (bregmanEllipsoid F (α s)) (rescaledBregmanSphere F (α s) t) ∧
        (∀ z ∈ bregmanEllipsoid F (α s), (s, Ψ z) ∈ W_inv ∧ π (s, Ψ z) = z) ∧
        (∀ w ∈ rescaledBregmanSphere F (α s) t,
          (s, w) ∈ W_inv ∧ π (s, w) ∈ bregmanEllipsoid F (α s) ∧ Ψ (π (s, w)) = w)) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s ∈ I₀, ∀ z ∈ bregmanEllipsoid F (α s),
        ‖iteratedFDeriv ℝ k (fun y : Euc d =>
            (y + σ (s, Real.sqrt (2 * t), y) • bregmanEllipsoidNormal F (α s) y) - y) z‖ < δ ∧
          ‖iteratedFDeriv ℝ k (fun y : Euc d => σ (s, Real.sqrt (2 * t), y)) z‖ < δ) := by
  obtain ⟨r_s, hr_s, hcb_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hI.mem_nhds hs₀)
  let K := Metric.closedBall s₀ r_s
  let I₀ := Metric.ball s₀ r_s
  have hI₀_K : I₀ ⊆ K := Metric.ball_subset_closedBall
  obtain ⟨t₀, W, W_inv, σ, π, ht₀, hW, hW_inv, hσ, hπ, hbase, hbij, hconv⟩ :=
    bregmanRescaledSphere_normalGraph_tendsto hd hF hF_pd hI hα (isCompact_closedBall s₀ r_s)
      hcb_sub
  refine ⟨I₀, t₀, W, W_inv, σ, π, Metric.isOpen_ball, Metric.mem_ball_self hr_s,
    hI₀_K.trans hcb_sub, ht₀, hW, hW_inv, hσ, hπ,
    fun s hs => hbase s (hI₀_K hs),
    fun s hs => hbij s (hI₀_K hs),
    fun k δ hδ => (hconv k δ hδ).mono fun t ht s hs => ht s (hI₀_K hs)⟩

/-- **Specialization of Proposition 5.7 Part (3) to `polyhedralLogSumExp`
(`prop:smoothvariationbregmanspheres-esoteric`, Part (3), `main.tex:3145–3163`)**: for `1 ≤ d`,
any polyhedral norm `ρ` on `Euc d`, `0 < ε`, any $C^\infty$ pin curve `α` on an open set `I ⊆ ℝ`,
and any compact `K ⊆ I`, the rescaled polyhedral Bregman spheres
`(S_{s,ε}(t) - α(s)) / √(2 * t)` converge in $C^\infty$ as normal graphs to the Hessian ellipsoids
`{z : Euc d | ⟪D²F_ε(α(s)) z, z⟫ = 1}` as `t → 0⁺`, uniformly in `s ∈ K`. -/
theorem bregmanRescaledSphere_normalGraph_tendsto_polyhedral {d : ℕ} (hd : 1 ≤ d)
    (ρ : Seminorm ℝ (Euc d)) (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ))
    {ε : ℝ} (hε : 0 < ε) {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Euc d}
    (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I) {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) :
    let F := polyhedralLogSumExp (polarVertices ρ hpoly) ε
    ∃ (t₀ : ℝ) (W : Set (ℝ × ℝ × Euc d)) (W_inv : Set (ℝ × Euc d))
      (σ : ℝ × ℝ × Euc d → ℝ) (π : ℝ × Euc d → Euc d),
      0 < t₀ ∧ IsOpen W ∧ IsOpen W_inv ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) σ W ∧
      ContDiffOn ℝ (∞ : ℕ∞ω) π W_inv ∧
      (∀ s ∈ K, ∀ z ∈ bregmanEllipsoid F (α s),
        (s, z) ∈ W_inv ∧ π (s, z) = z ∧
        (∀ r ∈ Ioo (-Real.sqrt (2 * t₀)) (Real.sqrt (2 * t₀)), (s, r, z) ∈ W) ∧
        σ (s, 0, z) = 0) ∧
      (∀ s ∈ K, ∀ t ∈ Ioo (0 : ℝ) t₀,
        let Ψ : Euc d → Euc d := fun z =>
          z + σ (s, Real.sqrt (2 * t), z) • bregmanEllipsoidNormal F (α s) z
        Set.BijOn Ψ (bregmanEllipsoid F (α s)) (rescaledBregmanSphere F (α s) t) ∧
        (∀ z ∈ bregmanEllipsoid F (α s), (s, Ψ z) ∈ W_inv ∧ π (s, Ψ z) = z) ∧
        (∀ w ∈ rescaledBregmanSphere F (α s) t,
          (s, w) ∈ W_inv ∧ π (s, w) ∈ bregmanEllipsoid F (α s) ∧ Ψ (π (s, w)) = w)) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s ∈ K, ∀ z ∈ bregmanEllipsoid F (α s),
        ‖iteratedFDeriv ℝ k (fun y : Euc d =>
            (y + σ (s, Real.sqrt (2 * t), y) • bregmanEllipsoidNormal F (α s) y) - y) z‖ < δ ∧
          ‖iteratedFDeriv ℝ k (fun y : Euc d => σ (s, Real.sqrt (2 * t), y)) z‖ < δ) :=
  bregmanRescaledSphere_normalGraph_tendsto hd
    (polyhedralLogSumExp_contDiff (polarVertices_nonempty ρ hpoly) ε)
    (hessian_polyhedralLogSumExp_pos (polarVertices_nonempty ρ hpoly)
      (affineSpan_polarVertices_eq_top ρ hpoly) hε)
    hI hα hK hKI

end NormalGraphConvergence

end Papers.arxiv_2608_10476
