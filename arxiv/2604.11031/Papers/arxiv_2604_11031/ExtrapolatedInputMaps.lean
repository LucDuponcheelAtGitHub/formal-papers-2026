module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSemigroup.Extrapolation
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Extrapolated Generator, Half-Line $L^p$ Spaces, and Input Maps

This module formalizes the extrapolated generator $A_{-1}$, interval fundamental theorem of
calculus, half-line local and global $L^p$ spaces, extrapolated input maps $\Phi_t^A$, and core
Weiss $L^p$-admissibility definitions under standard Lean axioms.

## Main declarations

- **Extrapolated generator and interval FTC**: `extrapolatedGeneratorCLM`,
  `smul_embed_sub_extrapolatedGeneratorCLM`, `extrapolatedSemigroup_domain`,
  `extrapolatedSemigroup_generator_embed`, `extrapolatedGeneratorCLM_coe_domain`,
  `integral_extrapolatedSemigroup_extrapolatedGeneratorCLM`, `stepLifted`, `embed_stepLifted`,
  `continuousOn_stepLifted`.
- **Half-line $L^p$ spaces and extrapolated input maps**: `posRayMeasure`, `intervalMeasure`,
  `MemLpLoc`, `lpNormOn`, `lpNormPosRay`, `inputMap`, `mildTrajectoryExtrapolated`,
  `inputMap_add_time`, `resolventEquiv_inputMap`, `inputMapCLM`.
- **Core Weiss $L^p$-admissibility**: `truncateToPosRayLp`, `IsLpAdmissible`,
  `isLpAdmissible_iff_exists_pos`.

## Source correspondence

Reference: `Yassine_ISS.tex`, Section 2.2 (`(2.6)`–`(2.7)`),
Definition 2.1, and Remark 2.1.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory TauCeti.Semigroups
open scoped NNReal ENNReal

namespace Papers.arxiv_2604_11031

/-! ### 1. Extrapolated Generator $A_{-1}$ and Interval Fundamental Theorem of Calculus -/

section ExtrapolatedGenerator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The extrapolated generator $A_{-1} \in \mathcal{L}(X, X_{-1, A})$ of a strongly continuous
semigroup `T`, defined via $\mu_0 \mathrm{embed} - R(\mu_0, A_{-1})^{-1}$. -/
def extrapolatedGeneratorCLM (T : StronglyContinuousSemigroup X) :
    X →L[ℝ] ExtrapolationSpace T :=
  T.extrapolationShift • ExtrapolationSpace.embed T -
    (ExtrapolationSpace.canonicalResolventLi T).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem extrapolatedGeneratorCLM_def (T : StronglyContinuousSemigroup X) :
    extrapolatedGeneratorCLM T =
      T.extrapolationShift • ExtrapolationSpace.embed T -
        ((ExtrapolationSpace.canonicalResolventLi T).symm.toContinuousLinearEquiv :
          X →L[ℝ] ExtrapolationSpace T) := by
  rfl

@[simp, grind =]
theorem extrapolatedGeneratorCLM_apply (T : StronglyContinuousSemigroup X) (x : X) :
    extrapolatedGeneratorCLM T x =
      T.extrapolationShift • ExtrapolationSpace.embed T x -
        (ExtrapolationSpace.canonicalResolventLi T).symm x := by
  rfl

private theorem extrapolatedSemigroup_eq_similar (T : StronglyContinuousSemigroup X) :
    ExtrapolationSpace.semigroup T =
      T.similar (ExtrapolationSpace.canonicalResolventLi T).symm.toContinuousLinearEquiv := by
  ext t z
  rw [ExtrapolationSpace.semigroup_apply, StronglyContinuousSemigroup.similar_apply_apply]
  rfl

/-- On `T.domain`, $A_{-1}$ agrees with `T.generator` composed with `ExtrapolationSpace.embed T`. -/
theorem extrapolatedGeneratorCLM_coe_domain (T : StronglyContinuousSemigroup X) (x : T.domain) :
    extrapolatedGeneratorCLM T (x : X) =
      ExtrapolationSpace.embed T
        (T.generator ⟨(x : X), T.generator_domain.symm ▸ x.property⟩) := by
  let x' : T.generator.domain := ⟨(x : X), T.generator_domain.symm ▸ x.property⟩
  apply (ExtrapolationSpace.canonicalResolventLi T).injective
  rw [extrapolatedGeneratorCLM_apply, map_sub, map_smul,
    ExtrapolationSpace.canonicalResolventLi_embed, LinearIsometryEquiv.apply_symm_apply,
    ExtrapolationSpace.canonicalResolventLi_embed]
  have h := LinearPMap.resolvent_smul_sub_apply T.extrapolationShift_mem_resolventSet x'
  rw [map_sub, map_smul] at h
  exact (eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h).symm).symm

/-- For every $\mu \in \rho(A)$, $\mu \mathrm{embed} - A_{-1} = R(\mu, A_{-1})^{-1}$. -/
theorem smul_embed_sub_extrapolatedGeneratorCLM (T : StronglyContinuousSemigroup X)
    (μ : ℝ) (hμ : μ ∈ T.generator.resolventSet) :
    μ • ExtrapolationSpace.embed T - extrapolatedGeneratorCLM T =
      (ExtrapolationSpace.resolventEquiv T μ hμ).symm.toContinuousLinearMap := by
  have heq : (ExtrapolationSpace.resolventEquiv T μ hμ).toContinuousLinearMap.comp
      (μ • ExtrapolationSpace.embed T - extrapolatedGeneratorCLM T) =
      ContinuousLinearMap.id ℝ X := by
    refine ContinuousLinearMap.ext_on (R₁ := ℝ) (s := (T.domain : Set X))
      (by rw [Submodule.span_eq]; exact T.dense_domain) fun x hx ↦ ?_
    let x' : T.generator.domain := ⟨x, T.generator_domain.symm ▸ hx⟩
    simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply]
    rw [extrapolatedGeneratorCLM_coe_domain T ⟨x, hx⟩, ← map_smul, ← map_sub,
      ExtrapolationSpace.resolventEquiv_embed]
    exact LinearPMap.resolvent_smul_sub_apply hμ x'
  ext x
  apply (ExtrapolationSpace.resolventEquiv T μ hμ).injective
  simpa using congrArg (fun L : X →L[ℝ] X ↦ L x) heq

theorem embed_mem_extrapolatedSemigroup_domain (T : StronglyContinuousSemigroup X) (x : X) :
    ExtrapolationSpace.embed T x ∈ (ExtrapolationSpace.semigroup T).domain := by
  rw [extrapolatedSemigroup_eq_similar, StronglyContinuousSemigroup.mem_similar_domain_iff]
  change ExtrapolationSpace.canonicalResolventLi T (ExtrapolationSpace.embed T x) ∈ T.domain
  rw [ExtrapolationSpace.canonicalResolventLi_embed, ← T.generator_domain]
  exact LinearPMap.resolvent_mem_domain T.extrapolationShift_mem_resolventSet x

/-- The generator domain of $T_{-1}$ on $X_{-1, A}$ is `range (ExtrapolationSpace.embed T)`. -/
theorem extrapolatedSemigroup_domain (T : StronglyContinuousSemigroup X) :
    (ExtrapolationSpace.semigroup T).domain =
      LinearMap.range (ExtrapolationSpace.embed T).toLinearMap := by
  ext z
  rw [LinearMap.mem_range]
  refine ⟨fun hz ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ embed_mem_extrapolatedSemigroup_domain T x⟩
  rw [extrapolatedSemigroup_eq_similar, StronglyContinuousSemigroup.mem_similar_domain_iff] at hz
  let w : T.generator.domain :=
    ⟨ExtrapolationSpace.canonicalResolventLi T z, T.generator_domain.symm ▸ hz⟩
  refine ⟨T.extrapolationShift • (w : X) - T.generator w, ?_⟩
  apply (ExtrapolationSpace.canonicalResolventLi T).injective
  change ExtrapolationSpace.canonicalResolventLi T (ExtrapolationSpace.embed T _) = w.1
  rw [ExtrapolationSpace.canonicalResolventLi_embed]
  exact LinearPMap.resolvent_smul_sub_apply T.extrapolationShift_mem_resolventSet w

/-- The generator of `ExtrapolationSpace.semigroup T` on `embed T x` equals
`extrapolatedGeneratorCLM T x`. -/
theorem extrapolatedSemigroup_generator_embed (T : StronglyContinuousSemigroup X) (x : X)
    (hx : ExtrapolationSpace.embed T x ∈ (ExtrapolationSpace.semigroup T).generator.domain := by
      rw [(ExtrapolationSpace.semigroup T).generator_domain]
      exact embed_mem_extrapolatedSemigroup_domain T x) :
    (ExtrapolationSpace.semigroup T).generator ⟨ExtrapolationSpace.embed T x, hx⟩ =
      extrapolatedGeneratorCLM T x := by
  let e := (ExtrapolationSpace.canonicalResolventLi T).symm.toContinuousLinearEquiv
  have hsim := extrapolatedSemigroup_eq_similar T
  have hx' : ExtrapolationSpace.embed T x ∈ (T.similar e).domain := by
    rwa [← hsim, ← (ExtrapolationSpace.semigroup T).generator_domain]
  have hgen : (ExtrapolationSpace.semigroup T).generator ⟨ExtrapolationSpace.embed T x, hx⟩ =
      (T.similar e).generator ⟨ExtrapolationSpace.embed T x, by
        rw [(T.similar e).generator_domain]; exact hx'⟩ := by congr!
  rw [hgen, T.similar_generator_apply e hx']
  have hsymm : e.symm (ExtrapolationSpace.embed T x) =
      T.generator.resolvent T.extrapolationShift x :=
    ExtrapolationSpace.canonicalResolventLi_embed T x
  have hdom : (⟨e.symm (ExtrapolationSpace.embed T x), by
      rw [T.generator_domain]; exact (T.mem_similar_domain_iff e _).mp hx'⟩ : T.generator.domain) =
      ⟨T.generator.resolvent T.extrapolationShift x,
        LinearPMap.resolvent_mem_domain T.extrapolationShift_mem_resolventSet x⟩ :=
    Subtype.ext hsymm
  rw [hdom, LinearPMap.apply_resolvent T.extrapolationShift_mem_resolventSet x, map_sub, map_smul]
  have he : e (T.generator.resolvent T.extrapolationShift x) = ExtrapolationSpace.embed T x := by
    rw [← hsymm, e.apply_symm_apply]
  rw [he]; rfl

omit [CompleteSpace X] in
/-- Semigroup operators commute with the generator resolvent at every $\mu \in \rho(A)$. -/
theorem realOperator_resolvent_comm (T : StronglyContinuousSemigroup X)
    {μ : ℝ} (hμ : μ ∈ T.generator.resolventSet) (t : ℝ) (x : X) :
    T.realOperator t (T.generator.resolvent μ x) =
      T.generator.resolvent μ (T.realOperator t x) := by
  have hdom : T.generator.resolvent μ x ∈ T.domain := by
    rw [← T.generator_domain]; exact LinearPMap.resolvent_mem_domain hμ x
  let y : T.domain := ⟨T.generator.resolvent μ x, hdom⟩
  let ty : T.generator.domain :=
    ⟨T.realOperator t y.1, T.generator_domain.symm ▸ T.realOperator_mem_domain y.2⟩
  have hgen : T.generator ty =
      T.realOperator t (T.generator ⟨y.1, LinearPMap.resolvent_mem_domain hμ x⟩) := by
    simpa [ty, y] using T.realOperator_generator_map (s := t) y
  have hsub : μ • (ty : X) - T.generator ty = T.realOperator t x := by
    rw [hgen, ← map_smul, ← map_sub]
    exact congrArg (T.realOperator t) (LinearPMap.smul_sub_apply_resolvent hμ x)
  exact (LinearPMap.resolvent_smul_sub_apply hμ ty).symm.trans (by rw [hsub])

/-- Extended resolvent isomorphisms intertwine $T_{-1}(t)$ and $T(t)$ at every $\mu \in \rho(A)$. -/
theorem resolventEquiv_extrapolatedSemigroup_realOperator (T : StronglyContinuousSemigroup X)
    {μ : ℝ} (hμ : μ ∈ T.generator.resolventSet) (t : ℝ) (z : ExtrapolationSpace T) :
    ExtrapolationSpace.resolventEquiv T μ hμ
        ((ExtrapolationSpace.semigroup T).realOperator t z) =
      T.realOperator t (ExtrapolationSpace.resolventEquiv T μ hμ z) := by
  have hfun : (ExtrapolationSpace.resolventEquiv T μ hμ).toContinuousLinearMap.comp
        ((ExtrapolationSpace.semigroup T).realOperator t) =
      (T.realOperator t).comp (ExtrapolationSpace.resolventEquiv T μ hμ).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext <| congrFun <|
      (ExtrapolationSpace.denseRange_embed T).equalizer (by fun_prop) (by fun_prop) <|
        funext fun x ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      StronglyContinuousSemigroup.realOperator_def, ExtrapolationSpace.semigroup_apply_embed,
      ExtrapolationSpace.resolventEquiv_embed]
    simpa only [StronglyContinuousSemigroup.realOperator_def] using
      (realOperator_resolvent_comm T hμ t x).symm
  exact congrArg (fun L : ExtrapolationSpace T →L[ℝ] X ↦ L z) hfun

/-- Fundamental theorem of calculus for convolution against $A_{-1} x_0$ on
$[a, b] \subseteq [0, t]$. -/
theorem integral_extrapolatedSemigroup_extrapolatedGeneratorCLM
    (T : StronglyContinuousSemigroup X) {a b t : ℝ} (hab : a ≤ b) (hbt : b ≤ t) (x₀ : X) :
    ∫ s in Set.Ioc a b,
        (ExtrapolationSpace.semigroup T).realOperator (t - s) (extrapolatedGeneratorCLM T x₀) =
      ExtrapolationSpace.embed T (T.realOperator (t - a) x₀ - T.realOperator (t - b) x₀) := by
  let S₁ := ExtrapolationSpace.semigroup T
  let z₀ : S₁.domain := ⟨ExtrapolationSpace.embed T x₀,
    embed_mem_extrapolatedSemigroup_domain T x₀⟩
  have hgen : S₁.generator ⟨z₀.1, S₁.generator_domain.symm ▸ z₀.2⟩ =
      extrapolatedGeneratorCLM T x₀ := extrapolatedSemigroup_generator_embed T x₀ _
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left
      (fun u ↦ S₁.realOperator u (extrapolatedGeneratorCLM T x₀)) t]
  have hle : t - b ≤ t - a := sub_le_sub_left hab t
  have h0b : 0 ≤ t - b := sub_nonneg.mpr hbt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle
    ((S₁.realOperator_continuousOn_Ici z₀.1).mono fun u hu ↦ h0b.trans hu.1)
    (fun u hu ↦ (S₁.realOperator_hasDerivWithinAt_map_generator z₀ (h0b.trans hu.1.le)).mono
      Set.Ioi_subset_Ici_self)
    ((S₁.continuous_realOperator_apply _).intervalIntegrable _ _)
  rw [← hgen, hftc]
  simp only [z₀, S₁, StronglyContinuousSemigroup.realOperator_def,
    ExtrapolationSpace.semigroup_apply_embed, map_sub]

/-- Explicit $X$-valued lift of the input map applied to an interval step
$\mathbf{1}_{(a, b]} b_0$. -/
def stepLifted (T : StronglyContinuousSemigroup X) (b₀ : ExtrapolationSpace T) (a b t : ℝ) : X :=
  let d₀ : X := ExtrapolationSpace.canonicalResolventLi T b₀
  let a' : ℝ := min t a
  let b' : ℝ := min t b
  T.extrapolationShift • (∫ u in (t - b')..(t - a'), T.realOperator u d₀) -
    (T.realOperator (t - a') d₀ - T.realOperator (t - b') d₀)

/-- Embedding `stepLifted T b₀ a b t` recovers the extrapolated convolution of `b₀` over
`(0, t] ∩ (a, b]`. -/
theorem embed_stepLifted (T : StronglyContinuousSemigroup X) (b₀ : ExtrapolationSpace T)
    {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ExtrapolationSpace.embed T (stepLifted T b₀ a b t) =
      ∫ s in Set.Ioc 0 t,
        (Set.Ioc a b).indicator
          (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s) b₀) s := by
  let d₀ : X := ExtrapolationSpace.canonicalResolventLi T b₀
  let a' : ℝ := min t a
  let b' : ℝ := min t b
  have ha'b' : a' ≤ b' := min_le_min_left t hab
  have hb't : b' ≤ t := min_le_left t b
  have hset : Set.Ioc 0 t ∩ Set.Ioc a b = Set.Ioc a' b' := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, a', b', min_lt_iff, le_min_iff]
    refine ⟨fun ⟨⟨_, hst⟩, hsa, hsb⟩ ↦ ⟨Or.inr hsa, hst, hsb⟩, ?_⟩
    rintro ⟨hts | hsa, hst, hsb⟩
    · linarith
    · exact ⟨⟨lt_of_le_of_lt ha hsa, hst⟩, hsa, hsb⟩
  have hb₀ : b₀ = T.extrapolationShift • ExtrapolationSpace.embed T d₀ -
      extrapolatedGeneratorCLM T d₀ := by
    rw [extrapolatedGeneratorCLM_apply, sub_sub_cancel]
    exact ((ExtrapolationSpace.canonicalResolventLi T).symm_apply_apply b₀).symm
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, hset]
  have hint1 : IntegrableOn
      (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s)
        (T.extrapolationShift • ExtrapolationSpace.embed T d₀)) (Set.Ioc a' b') volume :=
    (((ExtrapolationSpace.semigroup T).continuous_realOperator_apply _).comp
      (continuous_const.sub continuous_id)).integrableOn_Ioc
  have hint2 : IntegrableOn
      (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s)
        (extrapolatedGeneratorCLM T d₀)) (Set.Ioc a' b') volume :=
    (((ExtrapolationSpace.semigroup T).continuous_realOperator_apply _).comp
      (continuous_const.sub continuous_id)).integrableOn_Ioc
  simp_rw [show ∀ s, (ExtrapolationSpace.semigroup T).realOperator (t - s) b₀ =
      (ExtrapolationSpace.semigroup T).realOperator (t - s)
        (T.extrapolationShift • ExtrapolationSpace.embed T d₀) -
      (ExtrapolationSpace.semigroup T).realOperator (t - s) (extrapolatedGeneratorCLM T d₀)
    from fun s ↦ by rw [hb₀, map_sub]]
  rw [MeasureTheory.integral_sub hint1 hint2,
    integral_extrapolatedSemigroup_extrapolatedGeneratorCLM T ha'b' hb't d₀]
  have heq : (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s)
        (T.extrapolationShift • ExtrapolationSpace.embed T d₀)) =
      fun s ↦ ExtrapolationSpace.embed T
        (T.extrapolationShift • T.realOperator (t - s) d₀) := by
    ext s
    rw [map_smul, StronglyContinuousSemigroup.realOperator_def,
      ExtrapolationSpace.semigroup_apply_embed, ← StronglyContinuousSemigroup.realOperator_def,
      map_smul]
  have hintX : IntegrableOn (fun s ↦ T.extrapolationShift • T.realOperator (t - s) d₀)
      (Set.Ioc a' b') volume :=
    (continuous_const.smul ((T.continuous_realOperator_apply d₀).comp
      (continuous_const.sub continuous_id))).integrableOn_Ioc
  rw [heq, (ExtrapolationSpace.embed T).integral_comp_comm hintX.integrable,
    MeasureTheory.integral_smul, ← intervalIntegral.integral_of_le ha'b',
    intervalIntegral.integral_comp_sub_left (fun u ↦ T.realOperator u d₀) t, ← map_sub]
  rfl

/-- `stepLifted T b₀ a b` is continuous on `ℝ`. -/
theorem continuous_stepLifted (T : StronglyContinuousSemigroup X) (b₀ : ExtrapolationSpace T)
    (a b : ℝ) : Continuous (stepLifted T b₀ a b) := by
  let d₀ : X := ExtrapolationSpace.canonicalResolventLi T b₀
  have hcont_orb : Continuous (fun u : ℝ ↦ T.realOperator u d₀) :=
    T.continuous_realOperator_apply d₀
  have hcont_prim : Continuous (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, T.realOperator u d₀) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hcont_orb.intervalIntegrable _ _) 0
  have hfun : stepLifted T b₀ a b = fun t : ℝ ↦
      T.extrapolationShift •
        ((∫ u in (0 : ℝ)..(t - min t a), T.realOperator u d₀) -
          (∫ u in (0 : ℝ)..(t - min t b), T.realOperator u d₀)) -
        (T.realOperator (t - min t a) d₀ - T.realOperator (t - min t b) d₀) := by
    ext t; dsimp [stepLifted, d₀]
    rw [eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals
      (hcont_orb.intervalIntegrable _ _) (hcont_orb.intervalIntegrable _ _))]
  rw [hfun]
  have hca : Continuous (fun t : ℝ ↦ t - min t a) :=
    continuous_id.sub (continuous_id.min continuous_const)
  have hcb : Continuous (fun t : ℝ ↦ t - min t b) :=
    continuous_id.sub (continuous_id.min continuous_const)
  exact (continuous_const.smul ((hcont_prim.comp hca).sub (hcont_prim.comp hcb))).sub
    ((hcont_orb.comp hca).sub (hcont_orb.comp hcb))

theorem continuousOn_stepLifted (T : StronglyContinuousSemigroup X) (b₀ : ExtrapolationSpace T)
    (a b : ℝ) : ContinuousOn (stepLifted T b₀ a b) (Set.Ici 0) :=
  (continuous_stepLifted T b₀ a b).continuousOn

end ExtrapolatedGenerator

/-! ### 2. Local and Global $L^p$ Spaces on $\mathbb{R}_+$ and Extrapolated Input Maps $\Phi_t^A$ -/

section InputMaps

/-- Lebesgue measure restricted to the open positive half-line $(0, \infty)$. -/
@[expose] def posRayMeasure : Measure ℝ := volume.restrict (Set.Ioi 0)

theorem posRayMeasure_def : posRayMeasure = volume.restrict (Set.Ioi 0) := by rfl

/-- Lebesgue measure restricted to the finite half-open interval $(0, t]$. -/
@[expose] def intervalMeasure (t : ℝ) : Measure ℝ := volume.restrict (Set.Ioc 0 t)

theorem intervalMeasure_def (t : ℝ) : intervalMeasure t = volume.restrict (Set.Ioc 0 t) := by rfl

scoped instance instIsFiniteMeasureIntervalMeasure (t : ℝ) :
    IsFiniteMeasure (intervalMeasure t) := by
  rw [intervalMeasure_def]; infer_instance

theorem intervalMeasure_eq_posRayMeasure_restrict (t : ℝ) :
    intervalMeasure t = posRayMeasure.restrict (Set.Ioc 0 t) := by
  rw [intervalMeasure_def, posRayMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
    Set.Ioc_inter_Ioi, max_self]

theorem intervalMeasure_of_nonpos {t : ℝ} (ht : t ≤ 0) : intervalMeasure t = 0 := by
  rw [intervalMeasure_def, Set.Ioc_eq_empty (not_lt.mpr ht), Measure.restrict_empty]

theorem intervalMeasure_univ (t : ℝ) :
    intervalMeasure t Set.univ = ENNReal.ofReal t := by
  rw [intervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]

private theorem measurePreserving_add_right_Ioc {t τ : ℝ} :
    MeasurePreserving (fun s : ℝ ↦ s + t) (intervalMeasure τ)
      (volume.restrict (Set.Ioc t (t + τ))) := by
  refine ⟨measurable_add_const t, ?_⟩
  rw [intervalMeasure_def]
  ext A hA
  rw [Measure.map_apply (measurable_add_const t) hA, Measure.restrict_apply hA,
    Measure.restrict_apply (measurable_add_const t hA)]
  have hset : (fun s : ℝ ↦ s + t) ⁻¹' A ∩ Set.Ioc 0 τ =
      (fun s : ℝ ↦ s + t) ⁻¹' (A ∩ Set.Ioc t (t + τ)) := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _, _⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, _, _⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  rw [hset, measure_preimage_add_right]

section LocalLp

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Local $L^p$-integrability on $\mathbb{R}_+$: membership in $L^p(0, \tau; Y)$ for all
$\tau > 0$. -/
@[expose] def MemLpLoc (p : ℝ≥0∞) (v : ℝ → Y) : Prop :=
  ∀ τ : ℝ, 0 < τ → MemLp v p (intervalMeasure τ)

theorem memLpLoc_def (p : ℝ≥0∞) (v : ℝ → Y) :
    MemLpLoc p v = ∀ τ : ℝ, 0 < τ → MemLp v p (intervalMeasure τ) := by rfl

@[simp, grind =]
theorem memLpLoc_iff (p : ℝ≥0∞) (v : ℝ → Y) :
    MemLpLoc p v ↔ ∀ τ : ℝ, 0 < τ → MemLp v p (intervalMeasure τ) := Iff.rfl

theorem MemLpLoc.memLp_intervalMeasure {p : ℝ≥0∞} {v : ℝ → Y} (hv : MemLpLoc p v) (t : ℝ) :
    MemLp v p (intervalMeasure t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [intervalMeasure_of_nonpos ht, memLp_iff, eLpNorm_measure_zero]
    exact ENNReal.zero_lt_top
  · exact hv t ht

theorem memLpLoc_of_memLp_posRay {p : ℝ≥0∞} {v : ℝ → Y} (hv : MemLp v p posRayMeasure) :
    MemLpLoc p v := fun τ _ ↦ by
  rw [intervalMeasure_eq_posRayMeasure_restrict]; exact hv.restrict _

theorem lp_memLpLoc {p : ℝ≥0∞} (v : Lp Y p posRayMeasure) : MemLpLoc p v :=
  memLpLoc_of_memLp_posRay (Lp.memLp v)

theorem MemLpLoc.sub {p : ℝ≥0∞} {v₁ v₂ : ℝ → Y} (h₁ : MemLpLoc p v₁) (h₂ : MemLpLoc p v₂) :
    MemLpLoc p (v₁ - v₂) := fun τ hτ ↦ (h₁ τ hτ).sub (h₂ τ hτ)

theorem MemLpLoc.shift {p : ℝ≥0∞} {v : ℝ → Y} (hv : MemLpLoc p v) {t : ℝ} (ht : 0 ≤ t) :
    MemLpLoc p (fun s ↦ v (s + t)) := fun τ hτ ↦
  ((hv (t + τ) (by linarith)).mono_measure <| by
    rw [intervalMeasure_def]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc ht le_rfl) le_rfl
    ).comp_measurePreserving measurePreserving_add_right_Ioc

theorem Continuous.memLpLoc {p : ℝ≥0∞} {g : ℝ → Y} (hg : Continuous g) : MemLpLoc p g := by
  intro τ hτ
  have hbdd : ∃ C, ∀ x ∈ Set.Icc 0 τ, ‖g x‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨C, hC⟩ := hbdd
  refine (memLp_top_of_bound (hg.aestronglyMeasurable) C ?_).mono_exponent le_top
  rw [intervalMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x ⟨hx.1.le, hx.2⟩

theorem MemLpLoc.integrableOn_Ioc {p : ℝ≥0∞} [Fact (1 ≤ p)] {v : ℝ → Y}
    (hv : MemLpLoc p v) (t : ℝ) :
    IntegrableOn v (Set.Ioc 0 t) volume := by
  rw [IntegrableOn, ← intervalMeasure_def, ← memLp_one_iff_integrable]
  exact (hv.memLp_intervalMeasure t).mono_exponent Fact.out

/-- Finite-horizon $L^p(0, t; Y)$ seminorm `(eLpNorm v p (intervalMeasure t)).toReal`. -/
@[expose] def lpNormOn (p : ℝ≥0∞) (t : ℝ) (v : ℝ → Y) : ℝ :=
  (eLpNorm v p (intervalMeasure t)).toReal

theorem lpNormOn_def (p : ℝ≥0∞) (t : ℝ) (v : ℝ → Y) :
    lpNormOn p t v = (eLpNorm v p (intervalMeasure t)).toReal := by rfl

/-- Half-line $L^p(\mathbb{R}_+; Y)$ seminorm `(eLpNorm v p posRayMeasure).toReal`. -/
@[expose] def lpNormPosRay (p : ℝ≥0∞) (v : ℝ → Y) : ℝ :=
  (eLpNorm v p posRayMeasure).toReal

theorem lpNormPosRay_def (p : ℝ≥0∞) (v : ℝ → Y) :
    lpNormPosRay p v = (eLpNorm v p posRayMeasure).toReal := by rfl

@[simp, grind =]
theorem lpNormPosRay_coe_lp {p : ℝ≥0∞} (v : Lp Y p posRayMeasure) :
    lpNormPosRay p v = ‖v‖ := (Lp.norm_def v).symm

@[simp]
theorem lpNormOn_of_nonpos (p : ℝ≥0∞) {t : ℝ} (ht : t ≤ 0) (v : ℝ → Y) :
    lpNormOn p t v = 0 := by
  rw [lpNormOn_def, intervalMeasure_of_nonpos ht, eLpNorm_measure_zero, ENNReal.toReal_zero]

theorem lpNormOn_nonneg (p : ℝ≥0∞) (t : ℝ) (v : ℝ → Y) : 0 ≤ lpNormOn p t v :=
  ENNReal.toReal_nonneg

theorem lpNormOn_mono_time {p : ℝ≥0∞} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) {v : ℝ → Y}
    (hv : MemLpLoc p v) :
    lpNormOn p t₁ v ≤ lpNormOn p t₂ v := by
  rw [lpNormOn_def, lpNormOn_def]
  refine ENNReal.toReal_mono (hv.memLp_intervalMeasure t₂).eLpNorm_ne_top ?_
  exact eLpNorm_mono_measure v (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hle) le_rfl)

theorem lpNormOn_shift_le {p : ℝ≥0∞} {t h L : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ L)
    {v : ℝ → Y} (hv : MemLpLoc p v) :
    lpNormOn p h (fun s ↦ v (s + t)) ≤ lpNormOn p L v := by
  rcases eq_or_lt_of_le hh with rfl | _
  · rw [lpNormOn_of_nonpos p le_rfl]; exact lpNormOn_nonneg p L v
  rw [lpNormOn_def, lpNormOn_def]
  refine ENNReal.toReal_mono (hv.memLp_intervalMeasure L).eLpNorm_ne_top ?_
  have hv_sub : AEStronglyMeasurable v (volume.restrict (Set.Ioc t (t + h))) :=
    (hv.memLp_intervalMeasure L).aestronglyMeasurable.mono_measure <| by
      rw [intervalMeasure_def]
      exact Measure.restrict_mono (Set.Ioc_subset_Ioc ht hth) le_rfl
  change eLpNorm (v ∘ fun s ↦ s + t) p (intervalMeasure h) ≤ _
  rw [eLpNorm_comp_measurePreserving hv_sub measurePreserving_add_right_Ioc, intervalMeasure_def]
  exact eLpNorm_mono_measure v (Measure.restrict_mono (Set.Ioc_subset_Ioc ht hth) le_rfl)

theorem lpNormOn_le_lpNormPosRay {p : ℝ≥0∞} (t : ℝ) {v : ℝ → Y}
    (hv : MemLp v p posRayMeasure) :
    lpNormOn p t v ≤ lpNormPosRay p v := by
  rw [lpNormOn_def, lpNormPosRay_def]
  refine ENNReal.toReal_mono hv.eLpNorm_ne_top ?_
  rw [intervalMeasure_eq_posRayMeasure_restrict]
  exact eLpNorm_restrict_le v p posRayMeasure (Set.Ioc 0 t)

theorem lpNormOn_coe_lp_le {p : ℝ≥0∞} (t : ℝ) (v : Lp Y p posRayMeasure) :
    lpNormOn p t v ≤ ‖v‖ := by
  rw [← lpNormPosRay_coe_lp]; exact lpNormOn_le_lpNormPosRay t (Lp.memLp v)

theorem memLp_finset_sum_posRay {ι : Type*} (s : Finset ι) {f : ι → ℝ → Y}
    {p : ℝ≥0∞} {μ : Measure ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert i₀ s hi₀ ih =>
    have h := (hf i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x ↦ ∑ i ∈ insert i₀ s, f i x) =
        (f i₀ + fun x ↦ ∑ i ∈ s, f i x) := by
      ext x; rw [Finset.sum_insert hi₀]; rfl
    rwa [heq]

end LocalLp

/-! #### Carathéodory Measurability and Integrability of Semigroup Convolutions -/

private theorem aestronglyMeasurable_semigroup_conv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (S : StronglyContinuousSemigroup E)
    {μ : Measure ℝ} (t : ℝ) {f : ℝ → E} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun s ↦ S.realOperator (t - s) (f s)) μ := by
  have hsm_const : ∀ z : E, StronglyMeasurable (fun s : ℝ ↦ S.realOperator (t - s) z) :=
    fun z ↦ ((S.continuous_realOperator_apply z).comp
      (continuous_const.sub continuous_id)).stronglyMeasurable
  have hsm_sf : ∀ φ : SimpleFunc ℝ E,
      StronglyMeasurable (fun s : ℝ ↦ S.realOperator (t - s) (φ s)) := by
    intro φ; classical
    refine SimpleFunc.induction (motive := fun ψ : SimpleFunc ℝ E ↦
      StronglyMeasurable (fun s : ℝ ↦ S.realOperator (t - s) (ψ s))) ?_ ?_ φ
    · intro c s hs
      have heq : (fun r : ℝ ↦ S.realOperator (t - r)
            (((SimpleFunc.const ℝ c).piecewise s hs (SimpleFunc.const ℝ 0)) r)) =
          s.piecewise (fun r ↦ S.realOperator (t - r) c) (fun _ ↦ 0) := by
        ext r; by_cases hr : r ∈ s <;> simp [hr]
      rw [heq]; exact StronglyMeasurable.piecewise hs (hsm_const c) stronglyMeasurable_const
    · intro φ₁ φ₂ _ h₁ h₂
      have heq : (fun r : ℝ ↦ S.realOperator (t - r) ((φ₁ + φ₂) r)) =
          (fun r ↦ S.realOperator (t - r) (φ₁ r)) + (fun r ↦ S.realOperator (t - r) (φ₂ r)) := by
        ext r; simp
      rw [heq]; exact h₁.add h₂
  have hmk := hf.stronglyMeasurable_mk
  let approxSeq : ℕ → ℝ → E := fun n s ↦ S.realOperator (t - s) (hmk.approx n s)
  have hsm_mk : StronglyMeasurable (fun s : ℝ ↦ S.realOperator (t - s) (hf.mk f s)) :=
    stronglyMeasurable_of_tendsto (f := approxSeq) atTop
      (fun n ↦ hsm_sf (hmk.approx n))
      (tendsto_pi_nhds.mpr fun s ↦
        ((S.realOperator (t - s)).continuous.tendsto _).comp (hmk.tendsto_approx s))
  refine hsm_mk.aestronglyMeasurable.congr ?_
  filter_upwards [hf.ae_eq_mk] with s hs; rw [hs]

private theorem integrableOn_semigroup_conv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (S : StronglyContinuousSemigroup E)
    {a b t : ℝ} (hbt : b ≤ t) {f : ℝ → E} (hf : IntegrableOn f (Set.Ioc a b) volume) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (f s)) (Set.Ioc a b) volume := by
  rcases le_or_gt b a with hba | _
  · simp [Set.Ioc_eq_empty (not_lt.mpr hba)]
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set C : ℝ := M * Real.exp (max ω 0 * (t - a))
  refine Integrable.mono' (hf.integrable.norm.const_mul C)
    (aestronglyMeasurable_semigroup_conv S t hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact ((S.realOperator (t - s)).le_opNorm (f s)).trans
    (mul_le_mul_of_nonneg_right
      (hb.norm_le_mul_exp_max_zero_mul_of_le (by linarith [hs.2]) (by linarith [hs.1]))
      (norm_nonneg _))

section InputMapDefs

variable {X Y U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The extrapolated input map $\Phi_t^A v := \int_0^t T_{-1}(t - s) B v(s) \, \mathrm{d}s$. -/
@[expose] def inputMap (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (t : ℝ) (v : ℝ → Y) : ExtrapolationSpace T :=
  ∫ s in Set.Ioc 0 t, (ExtrapolationSpace.semigroup T).realOperator (t - s) (B (v s))

theorem inputMap_def (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (t : ℝ) (v : ℝ → Y) :
    inputMap T B t v =
      ∫ s in Set.Ioc 0 t, (ExtrapolationSpace.semigroup T).realOperator (t - s) (B (v s)) := by rfl

/-- Extrapolated mild trajectory $z(t) = \mathrm{embed}(T(t) z_0) + \Phi_t^A(K u)$. -/
def mildTrajectoryExtrapolated (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (K : U →L[ℝ] Y)
    (z₀ : X) (u : ℝ → U) (t : ℝ) : ExtrapolationSpace T :=
  ExtrapolationSpace.embed T (T.realOperator t z₀) + inputMap T (B.comp K) t u

theorem mildTrajectoryExtrapolated_def (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (K : U →L[ℝ] Y)
    (z₀ : X) (u : ℝ → U) (t : ℝ) :
    mildTrajectoryExtrapolated T B K z₀ u t =
      ExtrapolationSpace.embed T (T.realOperator t z₀) + inputMap T (B.comp K) t u := by rfl

@[simp]
theorem inputMap_of_nonpos (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    {t : ℝ} (ht : t ≤ 0) (v : ℝ → Y) : inputMap T B t v = 0 := by
  rw [inputMap_def, Set.Ioc_eq_empty (not_lt.mpr ht), MeasureTheory.setIntegral_empty]

@[simp]
theorem inputMap_zero_fun (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (t : ℝ) : inputMap T B t (0 : ℝ → Y) = 0 := by simp [inputMap_def]

theorem inputMap_congr_ae_intervalMeasure (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (t : ℝ) {v₁ v₂ : ℝ → Y}
    (h : v₁ =ᵐ[intervalMeasure t] v₂) : inputMap T B t v₁ = inputMap T B t v₂ := by
  rw [inputMap_def, inputMap_def, ← intervalMeasure_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [h] with s hs; rw [hs]

theorem inputMap_congr_ae_posRay (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (t : ℝ) {v₁ v₂ : ℝ → Y}
    (h : v₁ =ᵐ[posRayMeasure] v₂) : inputMap T B t v₁ = inputMap T B t v₂ :=
  inputMap_congr_ae_intervalMeasure T B t <| by
    rw [intervalMeasure_eq_posRayMeasure_restrict]; exact ae_restrict_of_ae h

theorem inputMap_indicator_Ioc_self (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (t : ℝ) (v : ℝ → Y) :
    inputMap T B t ((Set.Ioc 0 t).indicator v) = inputMap T B t v := by
  refine inputMap_congr_ae_intervalMeasure T B t ?_
  rw [intervalMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact Set.indicator_of_mem hs v

theorem integrableOn_inputMap_integrand (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (t : ℝ) {v : ℝ → Y} (hv : MemLpLoc p v) :
    IntegrableOn (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s) (B (v s)))
      (Set.Ioc 0 t) volume :=
  integrableOn_semigroup_conv (ExtrapolationSpace.semigroup T) le_rfl
    (B.integrable_comp (hv.integrableOn_Ioc t))

theorem inputMap_add (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (t : ℝ) {v₁ v₂ : ℝ → Y}
    (hv₁ : MemLpLoc p v₁) (hv₂ : MemLpLoc p v₂) :
    inputMap T B t (v₁ + v₂) = inputMap T B t v₁ + inputMap T B t v₂ := by
  rw [inputMap_def, inputMap_def, inputMap_def]
  have heq : (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s) (B ((v₁ + v₂) s))) =
      (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s) (B (v₁ s))) +
        (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s) (B (v₂ s))) := by
    ext s; simp
  rw [heq]
  exact MeasureTheory.integral_add (integrableOn_inputMap_integrand T B t hv₁)
    (integrableOn_inputMap_integrand T B t hv₂)

theorem inputMap_smul (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (t : ℝ) (c : ℝ) (v : ℝ → Y) :
    inputMap T B t (c • v) = c • inputMap T B t v := by
  rw [inputMap_def, inputMap_def, ← MeasureTheory.integral_smul]; congr 1; ext s; simp

/-- Applying `ExtrapolationSpace.resolventEquiv T μ hμ` to `inputMap T B t v` pulls inside the
Bochner integral and intertwines $T_{-1}(t - s)$ into $T(t - s)$. -/
theorem resolventEquiv_inputMap (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (μ : ℝ) (hμ : μ ∈ T.generator.resolventSet)
    (t : ℝ) (v : ℝ → Y) :
    ExtrapolationSpace.resolventEquiv T μ hμ (inputMap T B t v) =
      ∫ s in Set.Ioc 0 t,
        T.realOperator (t - s) (ExtrapolationSpace.resolventEquiv T μ hμ (B (v s))) := by
  let e := ExtrapolationSpace.resolventEquiv T μ hμ
  let f : ℝ → ExtrapolationSpace T :=
    fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s) (B (v s))
  have hcomm : e (∫ s in Set.Ioc 0 t, f s) = ∫ s in Set.Ioc 0 t, e (f s) :=
    (e.integral_comp_comm f).symm
  rw [inputMap_def, hcomm]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
    resolventEquiv_extrapolatedSemigroup_realOperator T hμ (t - s) (B (v s))

private theorem setIntegral_Ioc_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {t h : ℝ} :
    ∫ s in Set.Ioc 0 h, f (s + t) = ∫ u in Set.Ioc t (t + h), f u := by
  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  have hkey : ∀ s : ℝ, Set.indicator (Set.Ioc 0 h) (fun r ↦ f (r + t)) s =
      Set.indicator (Set.Ioc t (t + h)) f (s + t) := fun s ↦ by
    have hiff : s ∈ Set.Ioc 0 h ↔ s + t ∈ Set.Ioc t (t + h) := by
      simp only [Set.mem_Ioc]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases hs : s ∈ Set.Ioc 0 h
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hiff.mp hs)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hiff.mpr hs)]
  simp_rw [hkey]; exact MeasureTheory.integral_add_right_eq_self _ t

/-- Algebraic **cocycle identity** for the extrapolated input map:
$\Phi_{t + h}^A v = T_{-1}(h) \Phi_t^A v + \Phi_h^A (v(\cdot + t))$. -/
theorem inputMap_add_time (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    {v : ℝ → Y} (hv : MemLpLoc p v) :
    inputMap T B (t + h) v =
      (ExtrapolationSpace.semigroup T).realOperator h (inputMap T B t v) +
        inputMap T B h (fun s ↦ v (s + t)) := by
  let S₁ := ExtrapolationSpace.semigroup T
  have hunion : Set.Ioc 0 (t + h) = Set.Ioc 0 t ∪ Set.Ioc t (t + h) :=
    (Set.Ioc_union_Ioc_eq_Ioc ht (le_add_of_nonneg_right hh)).symm
  have hint_all := integrableOn_inputMap_integrand T B (t + h) hv
  rw [hunion] at hint_all
  rw [inputMap_def, hunion,
    MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_all.mono_set Set.subset_union_left) (hint_all.mono_set Set.subset_union_right)]
  congr 1
  · rw [inputMap_def, ← (S₁.realOperator h).integral_comp_comm
      (integrableOn_inputMap_integrand T B t hv)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [show t + h - s = h + (t - s) by ring,
      S₁.realOperator_add_apply h (t - s) hh (sub_nonneg.mpr hs.2)]
  · rw [inputMap_def, ← setIntegral_Ioc_add_right
      (fun u ↦ S₁.realOperator (t + h - u) (B (v u)))]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [show t + h - (s + t) = h - s by ring]

/-- Continuous linear map `v ↦ inputMap T B t v` on `Lp Y p posRayMeasure`. -/
def inputMapCLM (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) : Lp Y p posRayMeasure →L[ℝ] ExtrapolationSpace T :=
  if ht : 0 < t then
    let ω := T.canonicalGrowthOmega
    let M := T.canonicalGrowthConst
    let C : ℝ := M * Real.exp (max ω 0 * t) * ‖B‖ * t ^ (1 - 1 / p.toReal)
    LinearMap.mkContinuous
      { toFun := fun v ↦ inputMap T B t v
        map_add' := fun u w ↦ (inputMap_congr_ae_posRay T B t (Lp.coeFn_add u w)).trans
          (inputMap_add T B t (lp_memLpLoc u) (lp_memLpLoc w))
        map_smul' := fun c u ↦ (inputMap_congr_ae_posRay T B t (Lp.coeFn_smul c u)).trans
          (inputMap_smul T B t c u) }
      C
      (fun v ↦ by
        let S₁ := ExtrapolationSpace.semigroup T
        have hb₁ := ExtrapolationSpace.hasGrowthBound_semigroup T T.canonicalGrowthBound
        have hM1 : 1 ≤ M := T.canonicalGrowthBound.one_le
        let K : ℝ := M * Real.exp (max ω 0 * t)
        have hK_nn : 0 ≤ K := by positivity
        have hbound_int : ‖inputMap T B t v‖ ≤ K * ‖B‖ * ∫ s in Set.Ioc 0 t, ‖v s‖ := by
          rw [inputMap_def, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.norm_integral_le_of_norm_le
            (((lp_memLpLoc v).integrableOn_Ioc t).norm.const_mul (K * ‖B‖)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          calc ‖S₁.realOperator (t - s) (B (v s))‖
              ≤ ‖S₁.realOperator (t - s)‖ * ‖B (v s)‖ := (S₁.realOperator (t - s)).le_opNorm _
            _ ≤ K * (‖B‖ * ‖v s‖) :=
                mul_le_mul (hb₁.norm_le_mul_exp_max_zero_mul_of_le
                  (sub_nonneg.mpr hs.2) (by linarith [hs.1]))
                  (B.le_opNorm _) (norm_nonneg _) hK_nn
            _ = K * ‖B‖ * ‖v s‖ := by ring
        have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
          rcases eq_or_ne p ⊤ with rfl | hp_top
          · simp
          · have hp1 : 1 ≤ p.toReal := by
              simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
            linarith [div_le_one_of_le₀ hp1 (zero_le_one.trans hp1)]
        have hL1_le : ∫ s in Set.Ioc 0 t, ‖v s‖ ≤ ‖v‖ * t ^ (1 - 1 / p.toReal) := by
          have hv_mem := (lp_memLpLoc v).memLp_intervalMeasure t
          have heq_l1 : ∫ s in Set.Ioc 0 t, ‖v s‖ = (eLpNorm v 1 (intervalMeasure t)).toReal := by
            rw [← intervalMeasure_def,
              eLpNorm_one_eq_lintegral_eNorm hv_mem.aestronglyMeasurable,
              ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
                (memLp_one_iff_integrable.mp (hv_mem.mono_exponent Fact.out)),
              ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
          have hcmp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
            (Fact.out : (1 : ℝ≥0∞) ≤ p) hv_mem.aestronglyMeasurable
          rw [ENNReal.toReal_one, div_one, intervalMeasure_univ] at hcmp
          have hfin : eLpNorm v p (intervalMeasure t) *
              ENNReal.ofReal t ^ (1 - 1 / p.toReal) ≠ ⊤ :=
            ENNReal.mul_ne_top hv_mem.eLpNorm_ne_top
              (ENNReal.rpow_ne_top_of_nonneg hexp_nn ENNReal.ofReal_ne_top)
          rw [heq_l1]
          calc (eLpNorm v 1 (intervalMeasure t)).toReal
              ≤ (eLpNorm v p (intervalMeasure t) *
                  ENNReal.ofReal t ^ (1 - 1 / p.toReal)).toReal := ENNReal.toReal_mono hfin hcmp
            _ = lpNormOn p t v * t ^ (1 - 1 / p.toReal) := by
                rw [ENNReal.toReal_mul, ← lpNormOn_def, ← ENNReal.toReal_rpow,
                  ENNReal.toReal_ofReal ht.le]
            _ ≤ ‖v‖ * t ^ (1 - 1 / p.toReal) := by gcongr; exact lpNormOn_coe_lp_le t v
        calc ‖inputMap T B t v‖
            ≤ K * ‖B‖ * (‖v‖ * t ^ (1 - 1 / p.toReal)) :=
              hbound_int.trans (mul_le_mul_of_nonneg_left hL1_le (by positivity))
          _ = C * ‖v‖ := by dsimp [C, K]; ring)
  else 0

@[simp, grind =]
theorem inputMapCLM_apply (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) (v : Lp Y p posRayMeasure) :
    inputMapCLM T B p t v = inputMap T B t v := by
  rw [inputMapCLM]; split_ifs with ht
  · rfl
  · rw [zero_apply, inputMap_of_nonpos T B (not_lt.mp ht)]

end InputMapDefs
end InputMaps

/-! ### 3. Weiss $L^p$-Admissibility, Infinite-Time and Zero-Class Admissibility -/

section Admissibility

section LpTruncateShift

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Truncation of `v : ℝ → Y` to `(0, t]` as an element of `Lp Y p posRayMeasure`. -/
def truncateToPosRayLp {p : ℝ≥0∞} {v : ℝ → Y} (hv : MemLpLoc p v) (t : ℝ) :
    Lp Y p posRayMeasure :=
  if ht : 0 < t then
    (show MemLp ((Set.Ioc 0 t).indicator v) p posRayMeasure by
      rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
        ← intervalMeasure_eq_posRayMeasure_restrict]
      exact hv t ht).toLp ((Set.Ioc 0 t).indicator v)
  else 0

theorem coeFn_truncateToPosRayLp_of_pos {p : ℝ≥0∞} {v : ℝ → Y} (hv : MemLpLoc p v)
    {t : ℝ} (ht : 0 < t) :
    (truncateToPosRayLp hv t : ℝ → Y) =ᵐ[posRayMeasure] (Set.Ioc 0 t).indicator v := by
  rw [truncateToPosRayLp, dite_eq_left ht]; exact MemLp.coeFn_toLp _

theorem norm_truncateToPosRayLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {v : ℝ → Y} (hv : MemLpLoc p v)
    (t : ℝ) : ‖truncateToPosRayLp hv t‖ = lpNormOn p t v := by
  rcases le_or_gt t 0 with ht | ht
  · rw [truncateToPosRayLp, dite_eq_right (not_lt.mpr ht), norm_zero, lpNormOn_of_nonpos p ht]
  · rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_truncateToPosRayLp_of_pos hv ht),
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
      ← intervalMeasure_eq_posRayMeasure_restrict, ← lpNormOn_def]

theorem memLp_shiftLeftLp {p : ℝ≥0∞} (v : Lp Y p posRayMeasure) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun s ↦ (v : ℝ → Y) (s + t)) p posRayMeasure := by
  have hmp : MeasurePreserving (fun s : ℝ ↦ s + t) posRayMeasure
      (volume.restrict (Set.Ioi t)) := by
    refine ⟨measurable_add_const t, ?_⟩
    rw [posRayMeasure_def]; ext A hA
    rw [Measure.map_apply (measurable_add_const t) hA, Measure.restrict_apply hA,
      Measure.restrict_apply (measurable_add_const t hA)]
    have hset : (fun s : ℝ ↦ s + t) ⁻¹' A ∩ Set.Ioi 0 =
        (fun s : ℝ ↦ s + t) ⁻¹' (A ∩ Set.Ioi t) := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
      exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩⟩
    rw [hset, measure_preimage_add_right]
  exact ((Lp.memLp v).mono_measure <| by
    rw [posRayMeasure_def]; exact Measure.restrict_mono (Set.Ioi_subset_Ioi ht) le_rfl
    ).comp_measurePreserving hmp

/-- Shift an element of $L^p(\mathbb{R}_+; Y)$ left by `t ≥ 0`:
`(shiftLeftLp v ht) s = v (s + t)`. -/
def shiftLeftLp {p : ℝ≥0∞} (v : Lp Y p posRayMeasure) {t : ℝ} (ht : 0 ≤ t) :
    Lp Y p posRayMeasure :=
  (memLp_shiftLeftLp v ht).toLp (fun s ↦ (v : ℝ → Y) (s + t))

theorem coeFn_shiftLeftLp {p : ℝ≥0∞} (v : Lp Y p posRayMeasure) {t : ℝ} (ht : 0 ≤ t) :
    (shiftLeftLp v ht : ℝ → Y) =ᵐ[posRayMeasure] fun s ↦ (v : ℝ → Y) (s + t) :=
  MemLp.coeFn_toLp (memLp_shiftLeftLp v ht)

theorem measurePreserving_sub_right_posRay {h : ℝ} (hh : 0 ≤ h) :
    MeasurePreserving (fun s : ℝ ↦ s + -h) (posRayMeasure.restrict (Set.Ioi h)) posRayMeasure := by
  refine ⟨measurable_add_const (-h), ?_⟩
  rw [posRayMeasure_def, Measure.restrict_restrict measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_left hh]
  ext A hA
  rw [Measure.map_apply (measurable_add_const (-h)) hA, Measure.restrict_apply hA,
    Measure.restrict_apply (measurable_add_const (-h) hA)]
  have hset : (fun s : ℝ ↦ s + -h) ⁻¹' A ∩ Set.Ioi h =
      (fun s : ℝ ↦ s + -h) ⁻¹' (A ∩ Set.Ioi 0) := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
    exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩⟩
  rw [hset, measure_preimage_add_right]

theorem memLp_extendZeroLeftLp {p : ℝ≥0∞} (v : Lp Y p posRayMeasure)
    {h : ℝ} (hh : 0 ≤ h) :
    MemLp (Set.indicator (Set.Ioi h) (fun s : ℝ ↦ (v : ℝ → Y) (s - h))) p posRayMeasure := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet]
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (Lp.memLp v).comp_measurePreserving (measurePreserving_sub_right_posRay hh)

/-- Right-shift an element of $L^p(\mathbb{R}_+; Y)$ by `h ≥ 0`, extending by zero on `(0, h]`. -/
def extendZeroLeftLp {p : ℝ≥0∞} (v : Lp Y p posRayMeasure) {h : ℝ} (hh : 0 ≤ h) :
    Lp Y p posRayMeasure := (memLp_extendZeroLeftLp v hh).toLp _

theorem coeFn_extendZeroLeftLp {p : ℝ≥0∞} (v : Lp Y p posRayMeasure)
    {h : ℝ} (hh : 0 ≤ h) :
    (extendZeroLeftLp v hh : ℝ → Y) =ᵐ[posRayMeasure]
      Set.indicator (Set.Ioi h) (fun s : ℝ ↦ (v : ℝ → Y) (s - h)) :=
  MemLp.coeFn_toLp (memLp_extendZeroLeftLp v hh)

end LpTruncateShift

section AdmissibilityCore

variable {X Y U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem inputMap_truncateToPosRayLp (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) {p : ℝ≥0∞} {v : ℝ → Y} (hv : MemLpLoc p v) (t : ℝ) :
    inputMap T B t (truncateToPosRayLp hv t) = inputMap T B t v := by
  rcases le_or_gt t 0 with ht | ht
  · rw [inputMap_of_nonpos T B ht, inputMap_of_nonpos T B ht]
  · exact (inputMap_congr_ae_posRay T B t (coeFn_truncateToPosRayLp_of_pos hv ht)).trans
      (inputMap_indicator_Ioc_self T B t v)

/-- **Definition 2.1**: Weiss $L^p$-admissibility of $(A, B)$:
for all $t > 0$ and $v \in L^p(\mathbb{R}_+; Y)$, $\Phi_t^A v \in \mathrm{ran}(\mathrm{embed})$. -/
@[expose] def IsLpAdmissible (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (p : ℝ≥0∞) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ v : Lp Y p posRayMeasure,
    inputMap T B t v ∈ Set.range (ExtrapolationSpace.embed T)

theorem isLpAdmissible_def (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (p : ℝ≥0∞) :
    IsLpAdmissible T B p = (∀ t : ℝ, 0 < t → ∀ v : Lp Y p posRayMeasure,
      inputMap T B t v ∈ Set.range (ExtrapolationSpace.embed T)) := by rfl

@[simp, grind =]
theorem isLpAdmissible_iff (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (p : ℝ≥0∞) :
    IsLpAdmissible T B p ↔ ∀ t : ℝ, 0 < t → ∀ v : Lp Y p posRayMeasure,
      inputMap T B t v ∈ Set.range (ExtrapolationSpace.embed T) := Iff.rfl

/-- Equivalence between Weiss $L^p$-admissibility at *some* $t_0 > 0$ and at *all* $t > 0$. -/
theorem isLpAdmissible_iff_exists_pos (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsLpAdmissible T B p ↔
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ v : Lp Y p posRayMeasure,
        inputMap T B t₀ v ∈ Set.range (ExtrapolationSpace.embed T) := by
  refine ⟨fun h ↦ ⟨1, zero_lt_one, h 1 zero_lt_one⟩, ?_⟩
  rintro ⟨t₀, ht₀, hadm₀⟩
  have hle_t₀ : ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ v : Lp Y p posRayMeasure,
      inputMap T B t v ∈ Set.range (ExtrapolationSpace.embed T) := by
    intro t ht htt₀ v
    let h : ℝ := t₀ - t
    have hh : 0 ≤ h := sub_nonneg.mpr htt₀
    let w : Lp Y p posRayMeasure := extendZeroLeftLp v hh
    let wf : ℝ → Y := w
    let vf : ℝ → Y := v
    have hc := inputMap_add_time T B hh ht.le (lp_memLpLoc w)
    rw [show h + t = t₀ by dsimp [h]; ring] at hc
    have hw_ae : wf =ᵐ[posRayMeasure] Set.indicator (Set.Ioi h) (fun s : ℝ ↦ vf (s - h)) :=
      coeFn_extendZeroLeftLp v hh
    have hw_zero : inputMap T B h wf = 0 := by
      refine (inputMap_congr_ae_intervalMeasure T B h ?_).trans (inputMap_zero_fun T B h)
      rw [intervalMeasure_eq_posRayMeasure_restrict]
      filter_upwards [ae_restrict_of_ae hw_ae, ae_restrict_mem measurableSet_Ioc] with s hs hsmem
      rw [hs, Set.indicator_of_notMem (not_lt.mpr hsmem.2)]; rfl
    have hw_shift : inputMap T B t (fun s ↦ wf (s + h)) = inputMap T B t vf := by
      refine inputMap_congr_ae_intervalMeasure T B t ?_
      rw [intervalMeasure_def]
      have hw_ae_vol : wf =ᵐ[volume.restrict (Set.Ioi 0)]
          Set.indicator (Set.Ioi h) (fun s : ℝ ↦ vf (s - h)) := by
        simpa [posRayMeasure_def] using hw_ae
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hw_ae_vol
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(quasiMeasurePreserving_add_right volume h).ae hw_ae_vol] with s hs hsmem
      rw [hs (by simp only [Set.mem_Ioi]; linarith [hsmem.1]),
        Set.indicator_of_mem (by simp only [Set.mem_Ioi]; linarith [hsmem.1]),
        add_sub_cancel_right]
    rw [hw_zero, map_zero, zero_add, hw_shift] at hc
    exact hc ▸ hadm₀ w
  have hind : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ (n + 1 : ℝ) * t₀ → ∀ v : Lp Y p posRayMeasure,
      inputMap T B t v ∈ Set.range (ExtrapolationSpace.embed T) := by
    intro n; induction n with
    | zero =>
      intro t ht htt₀ v; rw [Nat.cast_zero, zero_add, one_mul] at htt₀
      exact hle_t₀ t ht htt₀ v
    | succ k ih =>
      intro t ht ht_ub v
      by_cases hle : t ≤ (k + 1 : ℝ) * t₀
      · exact ih t ht hle v
      · push Not at hle
        let t₁ : ℝ := (k + 1 : ℝ) * t₀
        let h : ℝ := t - t₁
        have ht₁_pos : 0 < t₁ := by positivity
        have hh_pos : 0 < h := sub_pos.mpr hle
        have hh_le : h ≤ t₀ := by dsimp [h, t₁]; push_cast at ht_ub; linarith
        have hc := inputMap_add_time T B ht₁_pos.le hh_pos.le (lp_memLpLoc v)
        rw [show t₁ + h = t by dsimp [h]; ring] at hc
        obtain ⟨x₁, hx₁⟩ := ih t₁ ht₁_pos le_rfl v
        obtain ⟨x₂, hx₂⟩ := hle_t₀ h hh_pos hh_le (shiftLeftLp v ht₁_pos.le)
        refine ⟨T.realOperator h x₁ + x₂, ?_⟩
        rw [hc, ← hx₁, ← inputMap_congr_ae_posRay T B h (coeFn_shiftLeftLp v ht₁_pos.le),
          ← hx₂, map_add, (ExtrapolationSpace.semigroup T).realOperator_def,
          ExtrapolationSpace.semigroup_apply_embed, ← T.realOperator_def]
  intro t ht v
  obtain ⟨n, hn⟩ := exists_nat_gt (t / t₀)
  exact hind n t ht (by linarith [(div_lt_iff₀ ht₀).mp hn]) v

end AdmissibilityCore

end Admissibility

end Papers.arxiv_2604_11031

end
