module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2602_10926.MomentsBasic

import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntegrableOn
import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Richter's Theorem for Truncated Moment Functionals

This module formalizes Section 1.4 (*Richter's Theorem*) of Chapter 1 of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.10926».richter_theorem`: Richter's theorem representing any truncated moment
  functional on a finite-dimensional space `V` of measurable functions by at most
  `Module.finrank ℝ V` positively weighted Dirac measures at pairwise distinct points.

## Source correspondence

Corresponds to Chapter 1, Section 1.4 (Richter's Theorem 13) of
`arXiv:2602.10926v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_10926

open MeasureTheory
open scoped ENNReal

section RichtersTheorem

/-- Any finite positive linear combination of point evaluation functionals is represented by the
corresponding finite sum of weighted Dirac measures. -/
private lemma isRepresentingMeasure_sum_dirac {X : Type*} [MeasurableSpace X]
    {V : Submodule ℝ (X → ℝ)} (hmeas : ∀ f : V, Measurable f.1) {L : V →ₗ[ℝ] ℝ}
    {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {x : Fin k → X}
    (hL : ∀ f : V, L f = ∑ i, c i * f.1 (x i)) :
    IsRepresentingMeasure V L (∑ i : Fin k, ENNReal.ofReal (c i) • Measure.dirac (x i)) := by
  intro f
  have hint_i : ∀ i : Fin k, Integrable f.1 (ENNReal.ofReal (c i) • Measure.dirac (x i)) :=
    fun i ↦ (integrable_dirac' (hmeas f).stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top
  have hint : Integrable f.1 (∑ i : Fin k, ENNReal.ofReal (c i) • Measure.dirac (x i)) :=
    integrable_finsetSum_measure.mpr fun i _ ↦ hint_i i
  refine ⟨hint, ?_⟩
  rw [hL f, integral_finsetSum_measure (fun i _ ↦ hint_i i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hc i).le, smul_eq_mul,
    integral_dirac' f.1 (x i) (hmeas f).stronglyMeasurable]

/-- For a subspace `V : Submodule ℝ (X → ℝ)` of finite dimension, the evaluation functionals
`pointEvalFunctional V x` (`x : X`) span the entire dual space `Module.Dual ℝ V`. -/
private lemma span_range_pointEvalFunctional_eq_top {X : Type*}
    (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V] :
    Submodule.span ℝ (Set.range (pointEvalFunctional V)) = ⊤ := by
  let S : Submodule ℝ (Module.Dual ℝ V) := Submodule.span ℝ (Set.range (pointEvalFunctional V))
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ :
      ∃ φ : Module.Dual ℝ (Module.Dual ℝ V), φ ≠ 0 ∧ S ≤ LinearMap.ker φ := by
    have hnt : Nontrivial ((Module.Dual ℝ V) ⧸ S) :=
      Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨q, hq⟩ := exists_ne (0 : (Module.Dual ℝ V) ⧸ S)
    let bQ := Module.Basis.ofVectorSpace ℝ ((Module.Dual ℝ V) ⧸ S)
    have hne_repr : bQ.repr q ≠ 0 := by
      intro h0
      exact hq (bQ.repr.injective (h0.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne_repr
    let ψ : Module.Dual ℝ ((Module.Dual ℝ V) ⧸ S) := bQ.coord i
    refine ⟨ψ.comp S.mkQ, ?_, ?_⟩
    · intro h0
      have : ψ q = 0 := by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective S q
        exact DFunLike.congr_fun h0 u
      exact hi this
    · intro u hu
      simp [LinearMap.mem_ker, (Submodule.Quotient.mk_eq_zero S).mpr hu]
  let f : V := (Module.evalEquiv ℝ V).symm φ
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hφ_ne
    have := congrArg (Module.evalEquiv ℝ V) hf0
    simpa [f] using this
  have hf_zero : ∀ x : X, f.1 x = 0 := by
    intro x
    have hmem : pointEvalFunctional V x ∈ S := Submodule.subset_span ⟨x, rfl⟩
    have h0 : φ (pointEvalFunctional V x) = 0 := LinearMap.mem_ker.mp (hφ_ker hmem)
    have heval : φ (pointEvalFunctional V x) = (pointEvalFunctional V x) f := by
      simp [f]
    rwa [heval, pointEvalFunctional_apply] at h0
  exact hf_ne (Subtype.ext (funext hf_zero))

/-- In a finite-dimensional real normed space `E`, if a set `S` spans `E`, then the pointed conic
hull `PointedCone.hull ℝ S` has nonempty interior. -/
private lemma interior_nonempty_pointedCone_hull_of_span_eq_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}
    (hspan : Submodule.span ℝ S = ⊤) :
    (interior (PointedCone.hull ℝ S : Set E)).Nonempty := by
  have haff : affineSpan ℝ (PointedCone.hull ℝ S : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_span : v ∈ Submodule.span ℝ (PointedCone.hull ℝ S : Set E) := by
      have hv_S : v ∈ Submodule.span ℝ S := by
        rw [hspan]
        exact Submodule.mem_top
      exact Submodule.span_mono PointedCone.subset_hull hv_S
    have h0 : (0 : E) ∈ (PointedCone.hull ℝ S : Set E) := (PointedCone.hull ℝ S).zero_mem
    have hdir : (affineSpan ℝ (PointedCone.hull ℝ S : Set E)).direction =
        Submodule.span ℝ (PointedCone.hull ℝ S : Set E) := by
      rw [direction_affineSpan]
      refine le_antisymm ?_ ?_
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
      · rw [Submodule.span_le]
        intro x hx
        have hsub : x = x -ᵥ 0 := by simp
        rw [hsub]
        exact vsub_mem_vectorSpan ℝ hx h0
    have hv_dir : v -ᵥ 0 ∈ (affineSpan ℝ (PointedCone.hull ℝ S : Set E)).direction := by
      rw [hdir]
      simpa using hv_span
    simpa using AffineSubspace.vadd_mem_of_mem_direction hv_dir
      (subset_affineSpan ℝ _ h0)
  exact ((PointedCone.hull ℝ S).convex.interior_nonempty_iff_affineSpan_eq_top).mpr haff

/-- Core induction step of Richter's theorem: every moment functional on a finite-dimensional space
`V` of measurable functions belongs to `PointedCone.hull ℝ (Set.range (pointEvalFunctional V))`. -/
private lemma mem_pointedCone_hull_pointEval_of_isMomentFunctional :
    ∀ (d : ℕ) {X : Type*} [MeasurableSpace X] (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d → (∀ f : V, Measurable f.1) →
      ∀ (L : V →ₗ[ℝ] ℝ), IsMomentFunctional V L →
        L ∈ PointedCone.hull ℝ (Set.range (pointEvalFunctional V)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro X _ V _ hdim hmeas L hL
    by_cases hd0 : d = 0
    · subst hd0
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
      have hL0 : L = 0 := by
        ext f
        rw [Subsingleton.elim f 0, map_zero, LinearMap.zero_apply]
      rw [hL0]
      exact (PointedCone.hull ℝ _).zero_mem
    · obtain ⟨μ, hμ⟩ := hL
      let E := EuclideanSpace ℝ (Fin d)
      have hfin_dual : Module.finrank ℝ (Module.Dual ℝ V) = d := by
        rw [Subspace.dual_finrank_eq, hdim]
      let e : Module.Dual ℝ V ≃ₗ[ℝ] E :=
        (Module.finBasisOfFinrankEq ℝ (Module.Dual ℝ V) hfin_dual).equivFun.trans
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
      let C : PointedCone ℝ (Module.Dual ℝ V) :=
        PointedCone.hull ℝ (Set.range (pointEvalFunctional V))
      let CE : PointedCone ℝ E := C.map e.toLinearMap
      have hspanE :
          Submodule.span ℝ (e.toLinearMap '' Set.range (pointEvalFunctional V)) = ⊤ := by
        rw [← Submodule.map_span, span_range_pointEvalFunctional_eq_top V, Submodule.map_top,
          LinearMap.range_eq_top.mpr e.surjective]
      have hCE_eq :
          CE = PointedCone.hull ℝ (e.toLinearMap '' Set.range (pointEvalFunctional V)) := by
        change Submodule.map (e.toLinearMap.restrictScalars _) (Submodule.span _ _) =
          Submodule.span _ _
        rw [Submodule.map_span]
        rfl
      have hint_ne : (interior (CE : Set E)).Nonempty := by
        rw [hCE_eq]
        exact interior_nonempty_pointedCone_hull_of_span_eq_top hspanE
      have hdual_rep : ∀ φ : StrongDual ℝ E, ∃ f : V, ∀ M : Module.Dual ℝ V, φ (e M) = M f := by
        intro φ
        let ψ : Module.Dual ℝ (Module.Dual ℝ V) := φ.toLinearMap.comp e.toLinearMap
        refine ⟨(Module.evalEquiv ℝ V).symm ψ, fun M ↦ ?_⟩
        simp [ψ]
      have hmem_cl : e L ∈ closure (CE : Set E) := by
        by_contra hnot_cl
        obtain ⟨φ, u, hφL, hφC⟩ :=
          geometric_hahn_banach_point_closed CE.convex.closure isClosed_closure hnot_cl
        obtain ⟨f, hf⟩ := hdual_rep φ
        have h0_mem : (0 : E) ∈ closure (CE : Set E) := subset_closure CE.zero_mem
        have hu_neg : u < 0 := by
          have := hφC 0 h0_mem
          simpa using this
        have hLf_neg : L f < 0 := by
          rw [← hf L]
          exact hφL.trans hu_neg
        have hf_nonneg : ∀ x : X, 0 ≤ f.1 x := by
          intro x
          by_contra hneg
          push Not at hneg
          let t : ℝ := (|u| + 1) / (-f.1 x)
          have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
          have hmem_t : e (t • pointEvalFunctional V x) ∈ closure (CE : Set E) := by
            apply subset_closure
            refine ⟨t • pointEvalFunctional V x, ?_, rfl⟩
            exact C.smul_mem ht_pos.le (PointedCone.subset_hull ⟨x, rfl⟩)
          have hgt := hφC _ hmem_t
          rw [hf, LinearMap.smul_apply, smul_eq_mul, pointEvalFunctional_apply] at hgt
          have hval : t * f.1 x = -(|u| + 1) := by
            dsimp [t]
            field_simp [hneg.ne]
          rw [hval] at hgt
          linarith [neg_abs_le u]
        have hLf_nonneg : 0 ≤ L f := by
          rw [(hμ f).2]
          exact integral_nonneg hf_nonneg
        linarith
      by_cases hint : e L ∈ interior (CE : Set E)
      · have hmem_CE : e L ∈ CE := interior_subset hint
        obtain ⟨M, hMC, hMe⟩ := hmem_CE
        exact e.injective hMe ▸ hMC
      · obtain ⟨φ, hφ_ne, hφ_max⟩ :=
          geometric_hahn_banach_of_nonempty_interior_point CE.convex hint hint_ne
        obtain ⟨f, hf⟩ := hdual_rep (-φ)
        have hf_ne : f ≠ 0 := by
          intro hf0
          apply hφ_ne
          ext y
          have h1 := hf (e.symm y)
          simp only [neg_apply, e.apply_symm_apply, hf0, map_zero, neg_eq_zero] at h1
          exact h1
        have hφL_nonneg : 0 ≤ φ (e L) := by
          have h0 : φ 0 ≤ φ (e L) := hφ_max 0 CE.zero_mem
          rwa [map_zero] at h0
        have hφL_nonpos : φ (e L) ≤ 0 := by
          have hcl_max : ∀ y ∈ closure (CE : Set E), φ y ≤ φ (e L) := by
            have hsub : (CE : Set E) ⊆ {y : E | φ y ≤ φ (e L)} := fun y hy ↦ hφ_max y hy
            exact closure_minimal hsub (isClosed_Iic.preimage φ.continuous)
          have h2mem : (2 : ℝ) • e L ∈ closure (CE : Set E) := by
            have hcont : Continuous (fun y : E ↦ (2 : ℝ) • y) := continuous_const_smul (2 : ℝ)
            have hcl_smul : (fun y : E ↦ (2 : ℝ) • y) '' closure (CE : Set E) ⊆
                closure (CE : Set E) :=
              (image_closure_subset_closure_image hcont).trans (closure_mono (by
                rintro _ ⟨y, hy, rfl⟩
                exact CE.smul_mem (by norm_num : (0 : ℝ) ≤ 2) hy))
            exact hcl_smul ⟨e L, hmem_cl, rfl⟩
          have h2 := hcl_max _ h2mem
          rw [map_smul, smul_eq_mul] at h2
          linarith
        have hφL_zero : φ (e L) = 0 := le_antisymm hφL_nonpos hφL_nonneg
        have hLf_zero : L f = 0 := by
          have hLf : -φ (e L) = L f := hf L
          linarith
        have hf_nonneg : ∀ x : X, 0 ≤ f.1 x := by
          intro x
          have hx_le : φ (e (pointEvalFunctional V x)) ≤ φ (e L) :=
            hφ_max _ ⟨pointEvalFunctional V x, PointedCone.subset_hull ⟨x, rfl⟩, rfl⟩
          have hfx : -φ (e (pointEvalFunctional V x)) = f.1 x := by
            simpa [pointEvalFunctional_apply] using hf (pointEvalFunctional V x)
          linarith
        let Y : Set X := {x : X | f.1 x = 0}
        have hY_meas : MeasurableSet Y := measurableSet_eq_fun (hmeas f) measurable_const
        have hμY : μ Yᶜ = 0 :=
          measure_zeroSet_compl_eq_zero_of_isRepresentingMeasure_eq_zero hμ hf_nonneg hLf_zero
        let res : V →ₗ[ℝ] (Y → ℝ) :=
          { toFun := fun g y ↦ g.1 y.1
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        let W : Submodule ℝ (Y → ℝ) := LinearMap.range res
        have hf_ker : f ∈ LinearMap.ker res := by
          rw [LinearMap.mem_ker]
          ext y
          exact y.2
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker res) :=
          (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mpr
            ⟨(⟨f, hf_ker⟩ : LinearMap.ker res), fun h0 ↦ hf_ne (congrArg Subtype.val h0)⟩
        have hW_lt : Module.finrank ℝ W < d := by
          have hrn := LinearMap.finrank_range_add_finrank_ker res
          rw [hdim] at hrn
          change Module.finrank ℝ (LinearMap.range res) < d
          omega
        have hW_meas : ∀ w : W, Measurable w.1 := by
          rintro ⟨_, g, rfl⟩
          exact (hmeas g).comp measurable_subtype_coe
        let μY : Measure Y := Measure.comap Subtype.val μ
        have hres_int : ∀ g : V, Integrable (res g) μY ∧ L g = ∫ y : Y, res g y ∂μY := by
          intro g
          have hμr : μ.restrict Y = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμY)
          have hint_sub : Integrable (fun y : Y ↦ g.1 y.1) μY := by
            have h1 : IntegrableOn g.1 Y μ := (hμ g).1.integrableOn
            exact (integrableOn_iff_comap_subtypeVal hY_meas).mp h1
          have heq_sub : ∫ y : Y, g.1 y.1 ∂μY = ∫ x, g.1 x ∂μ := by
            rw [integral_subtype_comap hY_meas g.1, hμr]
          exact ⟨hint_sub, (hμ g).2.trans heq_sub.symm⟩
        let LW : W →ₗ[ℝ] ℝ :=
          { toFun := fun w ↦ ∫ y : Y, w.1 y ∂μY
            map_add' := fun w₁ w₂ ↦ by
              obtain ⟨g₁, hg₁⟩ := w₁.2
              obtain ⟨g₂, hg₂⟩ := w₂.2
              have hi₁ : Integrable w₁.1 μY := hg₁ ▸ (hres_int g₁).1
              have hi₂ : Integrable w₂.1 μY := hg₂ ▸ (hres_int g₂).1
              exact integral_add hi₁ hi₂
            map_smul' := fun c w ↦ by
              simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply, integral_const_mul] }
        have hLW_rep : IsRepresentingMeasure W LW μY := by
          intro w
          obtain ⟨g, hg⟩ := w.2
          exact ⟨hg ▸ (hres_int g).1, rfl⟩
        have hLW_comp : ∀ g : V, LW ⟨res g, g, rfl⟩ = L g := fun g ↦ (hres_int g).2.symm
        have hLW_hull : LW ∈ PointedCone.hull ℝ (Set.range (pointEvalFunctional W)) :=
          ih (Module.finrank ℝ W) hW_lt W rfl hW_meas LW ⟨μY, hLW_rep⟩
        let pullback : Module.Dual ℝ W →ₗ[ℝ] Module.Dual ℝ V :=
          { toFun := fun M ↦ M.comp res.rangeRestrict
            map_add' := fun _ _ ↦ by ext g; rfl
            map_smul' := fun _ _ ↦ by ext g; rfl }
        have hpull_LW : pullback LW = L := by
          ext g
          exact hLW_comp g
        have hpull_eval : ∀ y : Y, pullback (pointEvalFunctional W y) =
            pointEvalFunctional V y.1 := fun y ↦ by
          ext g
          rfl
        have hmem_map : pullback LW ∈
            (PointedCone.hull ℝ (Set.range (pointEvalFunctional W))).map pullback :=
          ⟨LW, hLW_hull, rfl⟩
        rw [hpull_LW] at hmem_map
        have hmap_hull :
            (PointedCone.hull ℝ (Set.range (pointEvalFunctional W))).map pullback =
              PointedCone.hull ℝ (pullback '' Set.range (pointEvalFunctional W)) := by
          change Submodule.map (pullback.restrictScalars _) (Submodule.span _ _) =
            Submodule.span _ _
          rw [Submodule.map_span]
          rfl
        rw [hmap_hull] at hmem_map
        refine Submodule.span_mono ?_ hmem_map
        rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨y.1, (hpull_eval y).symm⟩

/-- **Richter's Theorem** (Richter 1957, Satz 4): let `(X, A)` be a measurable space, `V` a
finite-dimensional real vector space of measurable functions `X → ℝ`, and `L : V →ₗ[ℝ] ℝ` a
moment functional. Then there exist `k ≤ Module.finrank ℝ V`, strictly positive weights
`c : Fin k → ℝ`, and pairwise distinct points `x : Fin k → X` such that
`L f = ∑ i, c i * f.1 (x i)` for all `f ∈ V`, and the finitely atomic measure
`∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)` is a representing measure of `L`. -/
theorem richter_theorem {X : Type*} [MeasurableSpace X] (V : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ V] (hmeas : ∀ f : V, Measurable f.1) {L : V →ₗ[ℝ] ℝ}
    (hL : IsMomentFunctional V L) :
    ∃ k ≤ Module.finrank ℝ V, ∃ (c : Fin k → ℝ) (x : Fin k → X),
      (∀ i, 0 < c i) ∧ Function.Injective x ∧
      (∀ f : V, L f = ∑ i, c i * f.1 (x i)) ∧
      IsRepresentingMeasure V L (∑ i : Fin k, ENNReal.ofReal (c i) • Measure.dirac (x i)) := by
  have hmem : L ∈ PointedCone.hull ℝ (Set.range (pointEvalFunctional V)) :=
    mem_pointedCone_hull_pointEval_of_isMomentFunctional (Module.finrank ℝ V) V rfl hmeas L hL
  obtain ⟨k, hk_dual, c, v, hc_pos, hv_mem, hv_li, hv_sum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hmem
  have hk_le : k ≤ Module.finrank ℝ V := by
    rwa [Subspace.dual_finrank_eq] at hk_dual
  choose x hx using hv_mem
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hv_eq : v i = v j := by
      rw [← hx i, ← hx j, hij]
    exact hv_li.injective hv_eq
  have hL_eq : ∀ f : V, L f = ∑ i : Fin k, c i * f.1 (x i) := by
    intro f
    have h1 := DFunLike.congr_fun hv_sum.symm f
    rw [LinearMap.sum_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_mul, ← hx i, pointEvalFunctional_apply]
  exact ⟨k, hk_le, c, x, hc_pos, hx_inj, hL_eq,
    isRepresentingMeasure_sum_dirac hmeas hc_pos hL_eq⟩

end RichtersTheorem

end Papers.arxiv_2602_10926
