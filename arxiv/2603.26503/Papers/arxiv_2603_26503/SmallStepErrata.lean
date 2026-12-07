module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness or
   uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2603_26503.Defs

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Papers.arxiv_2603_26503.ClarkeConservative
import Papers.arxiv_2603_26503.ConicKKT
import Papers.arxiv_2603_26503.ConicRegularity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2603_26503.DefinableToolkit

/-!
# Counterexample to Literal Small-Step Proposition Without Non-Summability (Proposition 4.11)

Establishes a compiling counterexample demonstrating that without the omitted non-summability
hypothesis `¬ Summable α`, even the smooth strongly convex unconstrained-equivalent problem
`F(x, θ) = θ² / 2` subject to `x² - 1 ≤ 0` with `α_k = 2^{-(k+2)}` satisfies
`SmoothStandingAssumptions` and `StandingAssumptions`, yet stalls away from `0` for all `θ₀ ≠ 0`
and all `s ∈ (0, 1]`, refuting the literal formulation of Proposition 4.11 (`paper.tex:931–939`)
in `arXiv:2603.26503` (2026-04-22 snapshot).

## Main declarations

- `summableCounterexNLP`: smooth semialgebraic parametric NLP `min {θ₀² / 2 | x₀² - 1 ≤ 0}`.
- `not_smallStepMethod_without_not_summable`: disproof of literal Proposition 4.11 without
  `¬ Summable α`.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Proposition 4.11 (`paper.tex:931–939`).

## Formalization notes

- Proposition 4.11 (`paper.tex:931–939`) omits both the non-summability assumption `¬ Summable α`
  and the inclusion of artifact fixed points in `conv D_f(θ̄) \ ∂^c f(θ̄)`; this module
  formalizes the failure when `¬ Summable α` is omitted (`ClarkeStepErratum` formalizes the
  Clarke criticality counterexample even with `¬ Summable α`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal ENNReal

namespace Papers.arxiv_2603_26503

private abbrev Eucl (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section SmallStepErrata

private lemma eucl1_ext {x y : Eucl 1} (h : x.ofLp 0 = y.ofLp 0) : x = y := by
  ext i; fin_cases i; exact h

private lemma jointToFin_symm_apply {n q : ℕ} (v : Fin (n + q) → ℝ) :
    (jointToFin n q).symm v =
      toJoint ((euclToFin n).symm (fun a ↦ v (Fin.castAdd q a)))
        ((euclToFin q).symm (fun b ↦ v (Fin.natAdd n b))) := by
  have hv : Fin.append (fun a ↦ v (Fin.castAdd q a)) (fun b ↦ v (Fin.natAdd n b)) = v := by
    ext k
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  conv_lhs => rw [← hv]
  exact jointToFin_symm_append _ _

private lemma contDiff_proj_joint_fst {n q : ℕ} (i : Fin n) :
    ContDiff ℝ 1 (fun z : JointSpace n q ↦ z.fst.ofLp i) :=
  ((EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.fst ℝ (Eucl n) (Eucl q)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl q)).toContinuousLinearMap)).contDiff

private lemma contDiff_proj_joint_snd {n q : ℕ} (i : Fin q) :
    ContDiff ℝ 1 (fun z : JointSpace n q ↦ z.snd.ofLp i) :=
  ((EuclideanSpace.proj i : Eucl q →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Eucl n) (Eucl q)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl q)).toContinuousLinearMap)).contDiff

private lemma isDefinableFun_joint_fst {n q : ℕ} (O : Real.OMinimalStructure) (i : Fin n) :
    IsDefinableFunIn O (jointToFin n q) (fun z : JointSpace n q ↦ z.fst.ofLp i) := by
  rw [isDefinableFunIn_iff]
  have hU := Real.OMinimalStructure.IsDefinable.univ O (n + q)
  refine (Real.OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd q i)).congr fun v _ ↦ ?_
  rw [jointToFin_symm_apply]; simp

private lemma isDefinableFun_joint_snd {n q : ℕ} (O : Real.OMinimalStructure) (j : Fin q) :
    IsDefinableFunIn O (jointToFin n q) (fun z : JointSpace n q ↦ z.snd.ofLp j) := by
  rw [isDefinableFunIn_iff]
  have hU := Real.OMinimalStructure.IsDefinable.univ O (n + q)
  refine (Real.OMinimalStructure.IsDefinableFun.proj hU (Fin.natAdd n j)).congr fun v _ ↦ ?_
  rw [jointToFin_symm_apply]; simp

private lemma smoothStandingToConic {n q m p : ℕ} {P : ParamNLP n q m p}
    {O : Real.OMinimalStructure} (h : SmoothStandingAssumptionsGen P O) :
    StandingAssumptions P.toConic O (fun z ↦ {gradient P.objF z}) := by
  obtain ⟨hF_cd, hG_cd, hH_cd, hF_def, hG_def, hH_def, hMFCQ, hne, hbdd⟩ :=
    smoothStandingAssumptionsGen_iff.mp h
  have hDF_cons : IsPaperConservativeField P.toConic.objF (fun z ↦ {gradient P.objF z}) := by
    rw [ParamNLP.toConic_objF]
    exact isPaperConservativeField_gradient_of_contDiff hF_cd
  have hgrad_def : IsDefinableMapIn O (jointToFin n q) (jointToFin n q) (gradient P.objF) :=
    isDefinableMapIn_gradient_of_contDiff (jointToFin n q) hF_cd hF_def
  have hDF_def : IsDefinableSetValuedIn O (jointToFin n q) (jointToFin n q)
      (fun z ↦ {gradient P.objF z}) := by
    rw [isDefinableSetValuedIn_iff]
    refine (isDefinableMap_iff_graph.mp (isDefinableMapIn_iff.mp hgrad_def)).of_eq ?_
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ContinuousLinearEquiv.symm_apply_eq]
    rfl
  have hC_def : IsDefinableMapIn O (jointToFin n q) (euclToFin (m + p)) P.toConic.conC := by
    rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff] at hG_def hH_def ⊢
    refine ⟨Real.OMinimalStructure.IsDefinable.univ O (n + q), fun k ↦ ?_⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact (hG_def.2 i).congr fun v _ ↦ by simp [ParamNLP.toConic_conC]
    · exact (hH_def.2 j).congr fun v _ ↦ by simp [ParamNLP.toConic_conC]
  have hK_def : IsDefinableIn O (euclToFin (m + p))
      (P.toConic.coneK : Set (EuclideanSpace ℝ (Fin (m + p)))) := by
    rw [isDefinableIn_iff, P.toConic_coneK]
    have hU := Real.OMinimalStructure.IsDefinable.univ O (m + p)
    have h1 : O.IsDefinable {v : Fin (m + p) → ℝ | ∀ i : Fin m, v (Fin.castAdd p i) ≤ 0} :=
      (Real.OMinimalStructure.IsDefinable.iInter_fin (k := m) fun i ↦
        Real.OMinimalStructure.IsDefinable.le_fun
          (Real.OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd p i))
          (Real.OMinimalStructure.IsDefinableFun.const hU 0)).of_eq (by ext v; simp)
    have h2 : O.IsDefinable {v : Fin (m + p) → ℝ | ∀ j : Fin p, v (Fin.natAdd m j) = 0} :=
      (Real.OMinimalStructure.IsDefinable.iInter_fin (k := p) fun j ↦
        Real.OMinimalStructure.IsDefinable.eq_fun
          (Real.OMinimalStructure.IsDefinableFun.proj hU (Fin.natAdd m j))
          (Real.OMinimalStructure.IsDefinableFun.const hU 0)).of_eq (by ext v; simp)
    refine (h1.inter h2).of_eq ?_
    ext v
    rw [Set.mem_inter_iff, Set.mem_image]
    constructor
    · rintro ⟨hvm, hvp⟩
      refine ⟨(euclToFin (m + p)).symm v, ?_, ContinuousLinearEquiv.apply_symm_apply _ _⟩
      rw [SetLike.mem_coe, mem_coneOrthantEq_iff]
      exact ⟨fun i ↦ by simpa using hvm i, fun j ↦ by simpa using hvp j⟩
    · rintro ⟨w, hw, rfl⟩
      rw [SetLike.mem_coe, mem_coneOrthantEq_iff] at hw
      exact ⟨fun i ↦ by simpa using hw.1 i, fun j ↦ by simpa using hw.2 j⟩
  have hRCQ : ∀ θ x, x ∈ P.toConic.feasibleSet θ → P.toConic.HasRCQ x θ := fun θ x hx ↦
    (hasMFCQ_iff_toConic_hasRCQ hG_cd hH_cd x θ).mp
      (hMFCQ θ x (P.mem_feasibleSet_iff.mp (P.toConic_feasibleSet θ ▸ hx)))
  have hne' : ∀ θ, (P.toConic.primalSol θ).Nonempty := fun θ ↦ P.toConic_primalSol θ ▸ hne θ
  have hbdd' : IsLocallyBoundedMap P.toConic.primalSol := by
    have heq : P.toConic.primalSol = P.primalSol := funext P.toConic_primalSol
    rwa [heq]
  exact standingAssumptions_iff.mpr ⟨hDF_cons, P.toConic_objF ▸ hF_def, hDF_def,
    contDiff_toConic_conC hG_cd hH_cd, hC_def, hK_def, hRCQ, hne', hbdd'⟩

/-! ### Counterexample 1: Failure Without `¬ Summable α` -/

/-- Parametric smooth semialgebraic NLP `min {(θ₀)² / 2 | x₀² - 1 ≤ 0}` used to disprove
Proposition 4.11 (`paper.tex:931–939`) when `¬ Summable α` is omitted. -/
noncomputable def summableCounterexNLP : ParamNLP 1 1 1 0 where
  objF z := (z.snd.ofLp 0) ^ 2 / 2
  ineqG z := EuclideanSpace.single 0 ((z.fst.ofLp 0) ^ 2 - 1)
  eqH _ := 0

private lemma summableCounterexNLP_feasible_iff (x θ : Eucl 1) :
    summableCounterexNLP.IsFeasible x θ ↔ (x.ofLp 0) ^ 2 ≤ 1 := by
  rw [ParamNLP.isFeasible_iff]
  constructor
  · rintro ⟨hG, _⟩
    have h0 := hG 0
    simp only [summableCounterexNLP, PiLp.single_apply, toJoint_fst, ↓reduceIte] at h0
    linarith
  · intro hx
    refine ⟨fun i ↦ ?_, rfl⟩
    fin_cases i; dsimp
    simp only [summableCounterexNLP, PiLp.single_apply, toJoint_fst, ↓reduceIte]
    linarith

private lemma summableCounterexNLP_primalSol (θ : Eucl 1) :
    summableCounterexNLP.primalSol θ = {x : Eucl 1 | (x.ofLp 0) ^ 2 ≤ 1} := by
  ext x
  rw [ParamNLP.mem_primalSol_iff, summableCounterexNLP_feasible_iff]
  constructor
  · intro hx; exact hx.1
  · intro hx; exact ⟨hx, fun _ _ ↦ le_rfl⟩

private lemma summableCounterexNLP_valueFun (θ : Eucl 1) :
    summableCounterexNLP.valueFun θ = (θ.ofLp 0) ^ 2 / 2 := by
  have h0 : (0 : Eucl 1) ∈ summableCounterexNLP.primalSol θ := by
    rw [summableCounterexNLP_primalSol]
    simp
  rw [summableCounterexNLP.valueFun_eq_of_mem_primalSol h0]
  simp [summableCounterexNLP]

private lemma summableCounterexNLP_standing :
    SmoothStandingAssumptions summableCounterexNLP ∧
      StandingAssumptions summableCounterexNLP.toConic Real.semialgebraicOMinimalStructure
        (fun z ↦ {gradient summableCounterexNLP.objF z}) := by
  let O := Real.semialgebraicOMinimalStructure
  let P := summableCounterexNLP
  have hU := Real.OMinimalStructure.IsDefinable.univ O (1 + 1)
  have hF_cd : ContDiff ℝ 1 P.objF :=
    ((contDiff_proj_joint_snd (n := 1) (q := 1) 0).pow 2).div_const 2
  have hG_cd : ContDiff ℝ 1 P.ineqG := by
    have hcomp : ContDiff ℝ 1 (fun z : JointSpace 1 1 ↦ (z.fst.ofLp 0) ^ 2 - 1) :=
      ((contDiff_proj_joint_fst (n := 1) (q := 1) 0).pow 2).sub contDiff_const
    have heq : P.ineqG = fun z ↦ ((z.fst.ofLp 0) ^ 2 - 1) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext z i; fin_cases i; dsimp; simp [P, summableCounterexNLP]
    rw [heq]
    exact hcomp.smul contDiff_const
  have hH_cd : ContDiff ℝ 1 P.eqH := contDiff_const
  have hF_def : IsDefinableFunIn O (jointToFin 1 1) P.objF := by
    rw [isDefinableFunIn_iff]
    exact (((isDefinableFunIn_iff.mp (isDefinableFun_joint_snd O 0)).mul
      (isDefinableFunIn_iff.mp (isDefinableFun_joint_snd O 0))).div
      (Real.OMinimalStructure.IsDefinableFun.const hU 2) (fun _ _ ↦ two_ne_zero)).congr
      fun v _ ↦ by simp [P, summableCounterexNLP]; ring
  have hG_def : IsDefinableMapIn O (jointToFin 1 1) (euclToFin 1) P.ineqG := by
    rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
    refine ⟨hU, fun i ↦ ?_⟩
    fin_cases i; dsimp
    exact (((isDefinableFunIn_iff.mp (isDefinableFun_joint_fst O 0)).mul
      (isDefinableFunIn_iff.mp (isDefinableFun_joint_fst O 0))).sub
      (Real.OMinimalStructure.IsDefinableFun.const hU 1)).congr fun v _ ↦ by
      simp [P, summableCounterexNLP, sq]
  have hH_def : IsDefinableMapIn O (jointToFin 1 1) (euclToFin 0) P.eqH := by
    rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
    exact ⟨hU, fun i ↦ Fin.elim0 i⟩
  have hMFCQ : ∀ θ x, P.IsFeasible x θ → P.HasMFCQ x θ := by
    intro θ x hfeas
    rw [ParamNLP.hasMFCQ_iff]
    refine ⟨hfeas, fun lam mu hlam_act hsum ↦ ?_⟩
    have hmu0 : mu = 0 := by ext i; exact Fin.elim0 i
    rw [hmu0, map_zero, add_zero, Fin.sum_univ_one] at hsum
    refine ⟨hmu0, fun i hi ↦ ?_⟩
    fin_cases i; dsimp at hi
    have hi_act : (0 : Fin 1) ∈ P.activeSet x θ := hi
    rw [ParamNLP.mem_activeSet_iff] at hi
    have hx_sq : (x.ofLp 0) ^ 2 = 1 := by
      simp only [P, summableCounterexNLP, PiLp.single_apply, toJoint_fst, ↓reduceIte] at hi
      linarith
    have hx_ne : 2 * x.ofLp 0 ≠ 0 := by
      intro h0
      have hx0 : x.ofLp 0 = 0 := by linarith
      rw [hx0] at hx_sq; norm_num at hx_sq
    have hgrad : partialGradX (fun z ↦ (P.ineqG z).ofLp 0) x θ =
        (2 * x.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [partialGradX_def]
      let l0 : Eucl 1 →L[ℝ] ℝ :=
        InnerProductSpace.toDual ℝ (Eucl 1) (EuclideanSpace.single 0 (1 : ℝ))
      have hl0 : ∀ y : Eucl 1, l0 y = y.ofLp 0 := fun y ↦ by
        simp [l0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      have heq : (fun x' : Eucl 1 ↦ (P.ineqG (toJoint x' θ)).ofLp 0) =
          fun x' ↦ (l0 x') ^ 2 - 1 := by
        ext x'; simp [P, summableCounterexNLP, hl0]
      rw [heq]
      refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x.ofLp 0) (l0 x) := by
        simpa [hl0] using HasDerivAt.sub_const 1 (HasDerivAt.pow (hasDerivAt_id (l0 x)) 2)
      have hc := hd1.comp_hasFDerivAt x l0.hasFDerivAt
      have hf' : (2 * x.ofLp 0) • l0 = InnerProductSpace.toDual ℝ (Eucl 1)
          ((2 * x.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
        ext d
        simp [l0, hl0]
      rwa [hf'] at hc
    simp only [hi_act, ite_true, hgrad] at hsum
    have hcoord := congrArg (fun w : Eucl 1 ↦ w.ofLp 0) hsum
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one,
      PiLp.zero_apply] at hcoord
    exact (mul_eq_zero.mp hcoord).resolve_right hx_ne
  have hne : ∀ θ, (P.primalSol θ).Nonempty := fun θ ↦ ⟨0, by
    rw [summableCounterexNLP_primalSol]; simp⟩
  have hbdd : IsLocallyBoundedMap P.primalSol := by
    rw [isLocallyBoundedMap_iff]
    intro θ
    refine ⟨Set.univ, Filter.univ_mem, 1, zero_le_one, fun θ' _ x hx ↦ ?_⟩
    rw [summableCounterexNLP_primalSol] at hx
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simpa [Real.norm_eq_abs, sq_abs] using hx
    nlinarith [norm_nonneg x]
  have hsm : SmoothStandingAssumptions P :=
    smoothStandingAssumptions_iff.mpr (smoothStandingAssumptionsGen_iff.mpr
      ⟨hF_cd, hG_cd, hH_cd, hF_def, hG_def, hH_def, hMFCQ, hne, hbdd⟩)
  exact ⟨hsm, smoothStandingToConic (smoothStandingAssumptions_iff.mp hsm)⟩

private theorem summableCounterexNLP_asm_mem (θ : Eucl 1) :
    θ ∈ summableCounterexNLP.toConic.asmOutputSet
      (fun z ↦ {gradient summableCounterexNLP.objF z}) θ := by
  let P := summableCounterexNLP
  have hx : (0 : Eucl 1) ∈ P.toConic.primalSol θ := by
    rw [ParamNLP.toConic_primalSol, summableCounterexNLP_primalSol]; simp
  have hgrad_joint : gradient P.objF (toJoint (0 : Eucl 1) θ) = toJoint 0 θ := by
    have hdiff : DifferentiableAt ℝ P.objF (toJoint (0 : Eucl 1) θ) := by
      have hF_cd : ContDiff ℝ 1 P.objF :=
        ((contDiff_proj_joint_snd (n := 1) (q := 1) 0).pow 2).div_const 2
      exact hF_cd.differentiable one_ne_zero _
    rw [gradient_eq_toJoint hdiff]
    congr 1
    · rw [partialGradX_def]
      have heq : (fun x' : Eucl 1 ↦ P.objF (toJoint x' θ)) = fun _ ↦ (θ.ofLp 0) ^ 2 / 2 := by
        ext x'; simp [P, summableCounterexNLP]
      rw [heq]
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        (by simpa using hasFDerivAt_const ((θ.ofLp 0) ^ 2 / 2) (0 : Eucl 1))).gradient
    · rw [partialGradTheta_def]
      let l0 : Eucl 1 →L[ℝ] ℝ :=
        InnerProductSpace.toDual ℝ (Eucl 1) (EuclideanSpace.single 0 (1 : ℝ))
      have hl0 : ∀ θ' : Eucl 1, l0 θ' = θ'.ofLp 0 := fun θ' ↦ by
        simp [l0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      have heq : (fun θ' : Eucl 1 ↦ P.objF (toJoint (0 : Eucl 1) θ')) =
          fun θ' ↦ (l0 θ') ^ 2 / 2 := by
        ext θ'; simp [P, summableCounterexNLP, hl0]
      rw [heq]
      refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (θ.ofLp 0) (l0 θ) := by
        simpa [hl0] using HasDerivAt.div_const (HasDerivAt.pow (hasDerivAt_id (l0 θ)) 2) 2
      have hc := hd1.comp_hasFDerivAt θ l0.hasFDerivAt
      have hf' : (θ.ofLp 0) • l0 = InnerProductSpace.toDual ℝ (Eucl 1) θ := by
        ext d
        simp [l0, hl0, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
        ring
      rwa [hf'] at hc
  rw [ParamConicProgram.mem_asmOutputSet_iff]
  refine ⟨0, 0, ?_, ?_⟩
  · rw [ParamConicProgram.mem_primalDualSol_iff, ParamConicProgram.mem_multMap_iff]
    refine ⟨hx, zero_mem _, inner_zero_left _, ?_⟩
    have h0_part : (0 : Eucl 1) ∈
        partialField (fun z ↦ {gradient P.objF z}) (0 : Eucl 1) θ := by
      rw [mem_partialField_iff]
      refine ⟨θ, ?_⟩
      rw [Set.mem_singleton_iff, hgrad_joint]
    exact Set.mem_add.mpr ⟨0, subset_convexHull ℝ _ h0_part, 0,
      Set.mem_singleton_iff.mpr (map_zero _).symm, add_zero _⟩
  · refine Set.mem_add.mpr ⟨toJoint 0 θ, subset_convexHull ℝ _ (by
      rw [Set.mem_singleton_iff, hgrad_joint]), 0,
      Set.mem_singleton_iff.mpr (map_zero _).symm, add_zero _⟩

private lemma geom_prod_lower_bound (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (k : ℕ) :
    (1 : ℝ) / 2 ≤ ∏ j ∈ Finset.range k, (1 - s * ((1 : ℝ) / 2 ^ (j + 2))) := by
  let α : ℕ → ℝ := fun j ↦ (1 : ℝ) / 2 ^ (j + 2)
  have hsum_le : ∀ n : ℕ, s * ∑ j ∈ Finset.range n, α j ≤ 1 / 2 := by
    intro n
    have hgeom : ∑ j ∈ Finset.range n, α j ≤ 1 / 2 := by
      induction n with
      | zero => simp [α]
      | succ m ihm =>
        rw [Finset.sum_range_succ]
        have heq : ∑ j ∈ Finset.range m, α j + α m ≤
            (1 / 2 - (1 : ℝ) / 2 ^ (m + 1)) + α m := by
          clear ihm; induction m with
          | zero => simp [α]
          | succ r ihr =>
            rw [Finset.sum_range_succ]
            have hpow : (1 : ℝ) / 2 ^ (r + 1) - (1 : ℝ) / 2 ^ (r + 2) = α r := by
              dsimp only [α]; ring_nf
            linarith
        have hstep : (1 : ℝ) / 2 - (1 : ℝ) / 2 ^ (m + 1) + α m =
            (1 : ℝ) / 2 - (1 : ℝ) / 2 ^ (m + 2) := by
          dsimp only [α]; ring_nf
        rw [hstep] at heq
        have hpos : (0 : ℝ) < 1 / 2 ^ (m + 2) := by positivity
        linarith
    calc s * ∑ j ∈ Finset.range n, α j
        ≤ 1 * ∑ j ∈ Finset.range n, α j := mul_le_mul_of_nonneg_right hs1
            (Finset.sum_nonneg fun j _ ↦ by positivity)
      _ ≤ 1 / 2 := by linarith
  have hprod : ∀ n : ℕ, 1 - s * ∑ j ∈ Finset.range n, α j ≤
      ∏ j ∈ Finset.range n, (1 - s * α j) := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, mul_add]
      have hαm_le : s * α m ≤ 1 / 4 := by
        have h2m : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
          have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hα_le : α m ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h2m
        nlinarith [show (0 : ℝ) < α m by positivity]
      have h1m_nn : 0 ≤ 1 - s * α m := by linarith
      have hsum_nn : 0 ≤ s * ∑ j ∈ Finset.range m, α j :=
        mul_nonneg hs0.le (Finset.sum_nonneg fun j _ ↦ by positivity)
      have hmul := mul_le_mul_of_nonneg_right ihm h1m_nn
      have hcross : 0 ≤ (s * ∑ j ∈ Finset.range m, α j) * (s * α m) :=
        mul_nonneg hsum_nn (mul_nonneg hs0.le (by positivity))
      linarith
  linarith [hsum_le k, hprod k]

/-- **Formalization note 1 (Proposition 4.11, `paper.tex:931–939`)**: omitting `¬ Summable α`
invalidates Proposition 4.11 for all `θ₀ ≠ 0` and all `s ∈ (0, 1]`. -/
theorem not_smallStepMethod_without_not_summable :
    let P := summableCounterexNLP
    let D_F : JointSpace 1 1 → Set (JointSpace 1 1) := fun z ↦ {gradient P.objF z}
    let α : ℕ → ℝ := fun k ↦ (1 : ℝ) / 2 ^ (k + 2)
    let ASM : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun θ ↦ θ
    let θSeq : EuclideanSpace ℝ (Fin 1) → ℝ → ℕ → EuclideanSpace ℝ (Fin 1) := fun θ₀ s ↦
      Nat.rec θ₀ (fun k prev ↦ prev - (s * α k) • ASM prev)
    SmoothStandingAssumptions P ∧
      StandingAssumptions P.toConic Real.semialgebraicOMinimalStructure D_F ∧
      (∀ θ, ASM θ ∈ P.toConic.asmOutputSet D_F θ) ∧
      (∀ k, 0 < α k) ∧ Tendsto α atTop (𝓝 0) ∧
      volume {θ₀ : EuclideanSpace ℝ (Fin 1) | θ₀ = 0} = 0 ∧
      ¬ (Set.Ioc (0 : ℝ) 1).Finite ∧
      (∀ (θ₀ : EuclideanSpace ℝ (Fin 1)) (s : ℝ), θ₀ ≠ 0 → s ∈ Set.Ioc (0 : ℝ) 1 →
        (∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C) ∧
        ∃ θBar : EuclideanSpace ℝ (Fin 1), MapClusterPt θBar atTop (θSeq θ₀ s) ∧
          (0 : EuclideanSpace ℝ (Fin 1)) ∉
            VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun θBar ∧
          (0 : EuclideanSpace ℝ (Fin 1)) ∉
            _root_.convexHull ℝ (P.toConic.asmOutputSet D_F θBar)) ∧
      ¬ (∀ᵐ θ₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∃ S : Set ℝ, S.Finite ∧
        ∀ s > 0, s ∉ S → (∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C) →
          ∀ θBar : EuclideanSpace ℝ (Fin 1), MapClusterPt θBar atTop (θSeq θ₀ s) →
            (0 : EuclideanSpace ℝ (Fin 1)) ∈
              VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun θBar) ∧
      ¬ (∃ S : Set ℝ, S.Finite ∧ ∀ s > 0, s ∉ S →
        ∀ᵐ θ₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        (∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C) →
          ∀ θBar : EuclideanSpace ℝ (Fin 1), MapClusterPt θBar atTop (θSeq θ₀ s) →
            (0 : EuclideanSpace ℝ (Fin 1)) ∈
              VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun θBar) := by
  intro P D_F α ASM θSeq
  obtain ⟨hsm, hst⟩ := summableCounterexNLP_standing
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by positivity
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have hhalf : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have heq : α = fun k ↦ ((1 : ℝ) / 4) * ((1 : ℝ) / 2) ^ k := funext fun k ↦ by
      dsimp only [α]
      simp only [div_eq_mul_inv, one_mul, pow_add, inv_pow, mul_inv]
      norm_num
      ring
    rw [heq]
    simpa using hhalf.const_mul ((1 : ℝ) / 4)
  have hvol_zero : volume ({(0 : Eucl 1)} : Set (Eucl 1)) = 0 := by simp
  have hIoc_inf : ¬ (Set.Ioc (0 : ℝ) 1).Finite := (Set.Ioc_infinite zero_lt_one)
  have hfail : ∀ (θ₀ : Eucl 1) (s : ℝ), θ₀ ≠ 0 → s ∈ Set.Ioc (0 : ℝ) 1 →
      (∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C) ∧
      ∃ θBar : Eucl 1, MapClusterPt θBar atTop (θSeq θ₀ s) ∧
        (0 : Eucl 1) ∉ VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun θBar ∧
        (0 : Eucl 1) ∉ _root_.convexHull ℝ (P.toConic.asmOutputSet D_F θBar) := by
    intro θ₀ s hθ₀ hs
    let p : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, (1 - s * α j)
    have hrec : ∀ k, θSeq θ₀ s k = (p k) • θ₀ := fun k ↦ by
      induction k with
      | zero => simp [θSeq, p]
      | succ m ihm =>
        change θSeq θ₀ s m - (s * α m) • θSeq θ₀ s m = p (m + 1) • θ₀
        rw [ihm, smul_smul, ← sub_smul]
        dsimp only [p]
        rw [Finset.prod_range_succ]
        congr 1; ring
    have hp_lo : ∀ k, (1 : ℝ) / 2 ≤ p k := fun k ↦ geom_prod_lower_bound s hs.1 hs.2 k
    have hp_le1 : ∀ k, p k ≤ 1 := fun k ↦ by
      induction k with
      | zero => simp [p]
      | succ m ihm =>
        dsimp only [p]
        rw [Finset.prod_range_succ]
        have hstep_le : 1 - s * α m ≤ 1 := by linarith [mul_pos hs.1 (hα_pos m)]
        have hp_nn : 0 ≤ p m := by linarith [hp_lo m]
        change p m * (1 - s * α m) ≤ 1
        nlinarith
    have hp_anti : Antitone p := antitone_nat_of_succ_le fun k ↦ by
      dsimp only [p]
      rw [Finset.prod_range_succ]
      have hstep_le : 1 - s * α k ≤ 1 := by linarith [mul_pos hs.1 (hα_pos k)]
      have hp_nn : 0 ≤ p k := by linarith [hp_lo k]
      change p k * (1 - s * α k) ≤ p k
      nlinarith
    have hbdd : ∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C := by
      refine ⟨‖θ₀‖, fun k ↦ ?_⟩
      rw [hrec k, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hp_lo k])]
      exact mul_le_of_le_one_left (norm_nonneg θ₀) (hp_le1 k)
    let pBar : ℝ := iInf p
    have hp_bdd : BddBelow (Set.range p) := ⟨1 / 2, fun _ ⟨k, hk⟩ ↦ hk ▸ hp_lo k⟩
    have hp_lim : Tendsto p atTop (𝓝 pBar) := tendsto_atTop_ciInf hp_anti hp_bdd
    have hpBar_ge : (1 : ℝ) / 2 ≤ pBar := ge_of_tendsto hp_lim (Eventually.of_forall hp_lo)
    let θBar : Eucl 1 := pBar • θ₀
    have hθ_lim : Tendsto (θSeq θ₀ s) atTop (𝓝 θBar) := by
      have h : Tendsto (fun k ↦ p k • θ₀) atTop (𝓝 (pBar • θ₀)) := hp_lim.smul_const θ₀
      simpa only [← hrec] using h
    have hθBar_ne : θBar ≠ 0 := by
      intro h0
      rcases smul_eq_zero.mp h0 with hp0 | hθ0'
      · linarith
      · exact hθ₀ hθ0'
    have hclarke_eq :
        VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun θBar = {θBar} := by
      have hval_eq : P.toConic.valueFun = fun θ : Eucl 1 ↦ (θ.ofLp 0) ^ 2 / 2 := by
        ext θ
        rw [ParamNLP.toConic_valueFun, summableCounterexNLP_valueFun]
      rw [hval_eq]
      have hstrict : HasStrictFDerivAt (fun θ : Eucl 1 ↦ (θ.ofLp 0) ^ 2 / 2)
          (InnerProductSpace.toDual ℝ (Eucl 1) θBar) θBar := by
        let l0 : Eucl 1 →L[ℝ] ℝ :=
          InnerProductSpace.toDual ℝ (Eucl 1) (EuclideanSpace.single 0 (1 : ℝ))
        have hl0 : ∀ θ : Eucl 1, l0 θ = θ.ofLp 0 := fun θ ↦ by
          simp [l0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
        have hcont : ContDiff ℝ 1 (fun θ : Eucl 1 ↦ (θ.ofLp 0) ^ 2 / 2) := by
          have hfun : (fun θ : Eucl 1 ↦ (l0 θ) ^ 2 / 2) =
              fun θ : Eucl 1 ↦ (θ.ofLp 0) ^ 2 / 2 := by
            ext θ; simp [hl0]
          rw [← hfun]
          exact (l0.contDiff.pow 2).div_const 2
        have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (θBar.ofLp 0) (l0 θBar) := by
          simpa [hl0] using ((hasDerivAt_id (l0 θBar)).pow 2).div_const 2
        have hfd : HasFDerivAt (fun θ : Eucl 1 ↦ (θ.ofLp 0) ^ 2 / 2)
            (InnerProductSpace.toDual ℝ (Eucl 1) θBar) θBar := by
          have hc := hd1.comp_hasFDerivAt θBar l0.hasFDerivAt
          have hfun : (fun t : ℝ ↦ t ^ 2 / 2) ∘ l0 =
              fun θ : Eucl 1 ↦ (θ.ofLp 0) ^ 2 / 2 := by
            ext θ; simp [hl0]
          have hf' : (θBar.ofLp 0) • l0 = InnerProductSpace.toDual ℝ (Eucl 1) θBar := by
            ext d; simp [l0, hl0, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]; ring
          rw [hfun, hf'] at hc
          exact hc
        exact hfd.fderiv ▸ hcont.hasStrictFDerivAt one_ne_zero
      exact hstrict.clarkeGradSubdiff_eq_singleton
    have hconv_not : (0 : Eucl 1) ∉ _root_.convexHull ℝ (P.toConic.asmOutputSet D_F θBar) := by
      have hsub : P.toConic.asmOutputSet D_F θBar = {θBar} := by
        ext u
        rw [Set.mem_singleton_iff, ParamConicProgram.mem_asmOutputSet_iff]
        constructor
        · rintro ⟨x, lam, _, hu⟩
          obtain ⟨g, hg, w1, hw1, heq⟩ := Set.mem_add.mp hu
          rw [Set.mem_singleton_iff] at hw1; subst hw1
          rw [convexHull_singleton, Set.mem_singleton_iff] at hg; subst hg
          have hadj_θ : ((fderiv ℝ P.toConic.conC (toJoint x θBar)).adjoint lam).snd = 0 := by
            have hcomp_cd : ContDiff ℝ 1 P.ineqG := by
              have heqG : P.ineqG = fun z ↦ ((z.fst.ofLp 0) ^ 2 - 1) •
                  EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
                ext z i; fin_cases i; dsimp; simp [P, summableCounterexNLP]
              rw [heqG]
              exact (((contDiff_proj_joint_fst (n := 1) (q := 1) 0).pow 2).sub
                contDiff_const).smul contDiff_const
            have hC_cd : ContDiff ℝ 1 P.toConic.conC :=
              contDiff_toConic_conC hcomp_cd contDiff_const
            rw [fderiv_adjoint_eq_toJoint (hC_cd.differentiable one_ne_zero _), toJoint_snd,
              partialFDerivTheta_def]
            have hconst : (fun θ' : Eucl 1 ↦ P.toConic.conC (toJoint x θ')) =
                fun _ ↦ P.toConic.conC (toJoint x θBar) := by
              ext θ'; simp [ParamNLP.toConic_conC, P, summableCounterexNLP]
            rw [hconst]
            simp
          have hgradθ : (gradient P.objF (toJoint x θBar)).snd = θBar := by
            have hF_cd : ContDiff ℝ 1 P.objF :=
              ((contDiff_proj_joint_snd (n := 1) (q := 1) 0).pow 2).div_const 2
            rw [gradient_eq_toJoint (hF_cd.differentiable one_ne_zero _), toJoint_snd,
              partialGradTheta_def]
            let l0 : Eucl 1 →L[ℝ] ℝ :=
              InnerProductSpace.toDual ℝ (Eucl 1) (EuclideanSpace.single 0 (1 : ℝ))
            have hl0 : ∀ θ' : Eucl 1, l0 θ' = θ'.ofLp 0 := fun θ' ↦ by
              simp [l0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
            have heq' : (fun θ' : Eucl 1 ↦ P.objF (toJoint x θ')) =
                fun θ' ↦ (l0 θ') ^ 2 / 2 := by
              ext θ'; simp [P, summableCounterexNLP, hl0]
            rw [heq']
            refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
            have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (θBar.ofLp 0) (l0 θBar) := by
              simpa [hl0] using HasDerivAt.div_const (HasDerivAt.pow (hasDerivAt_id (l0 θBar)) 2) 2
            have hc := hd1.comp_hasFDerivAt θBar l0.hasFDerivAt
            have hf' : (θBar.ofLp 0) • l0 = InnerProductSpace.toDual ℝ (Eucl 1) θBar := by
              ext d
              simp [l0, hl0, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]; ring
            rwa [hf'] at hc
          have hsnd := congrArg (fun z : JointSpace 1 1 ↦ z.snd) heq
          rw [WithLp.add_snd, toJoint_snd] at hsnd
          rw [hadj_θ, hgradθ, add_zero] at hsnd
          exact hsnd.symm
        · intro hu; subst hu
          rw [← ParamConicProgram.mem_asmOutputSet_iff]
          exact summableCounterexNLP_asm_mem θBar
      rw [hsub, convexHull_singleton, Set.mem_singleton_iff]
      exact hθBar_ne.symm
    refine ⟨hbdd, θBar, hθ_lim.mapClusterPt, ?_, hconv_not⟩
    rw [hclarke_eq, Set.mem_singleton_iff]
    exact hθBar_ne.symm
  have hmeas_ne0_pos : volume ({θ₀ : Eucl 1 | θ₀ ≠ 0}) ≠ 0 := by
    intro h0
    have htot : (volume : Measure (Eucl 1)) Set.univ = 0 := by
      have hu : (Set.univ : Set (Eucl 1)) = {0} ∪ ({0} : Set (Eucl 1))ᶜ :=
        (Set.union_compl_self {(0 : Eucl 1)}).symm
      have hcompl : volume (({0} : Set (Eucl 1))ᶜ) = 0 := by
        simpa [Set.compl_singleton_eq] using h0
      rw [hu, measure_union disjoint_compl_right (measurableSet_singleton (0 : Eucl 1)).compl,
        hvol_zero, hcompl, zero_add]
    have hball_pos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Eucl 1) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hball_le : volume (Metric.ball (0 : Eucl 1) 1) ≤ (volume : Measure (Eucl 1)) Set.univ :=
      measure_mono (Set.subset_univ _)
    exact hball_pos.ne' (nonpos_iff_eq_zero.mp (hball_le.trans_eq htot))
  refine ⟨hsm, hst, summableCounterexNLP_asm_mem, hα_pos, hα_lim, hvol_zero, hIoc_inf, hfail,
    ?_, ?_⟩
  · intro hae
    have hae' : ∃ θ₀ ≠ (0 : Eucl 1), ∃ S : Set ℝ, S.Finite ∧
        ∀ s > 0, s ∉ S → (∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C) →
          ∀ θBar : Eucl 1, MapClusterPt θBar atTop (θSeq θ₀ s) →
            (0 : Eucl 1) ∈ VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun θBar := by
      by_contra hnone
      push Not at hnone
      have hnull : volume {θ₀ : Eucl 1 | θ₀ ≠ 0} = 0 := by
        refine measure_mono_null (fun θ₀ hne ↦ ?_) (ae_iff.mp hae)
        intro hbad
        obtain ⟨S, hS_fin, hS⟩ := hbad
        obtain ⟨s, hs0, hsS, hbdd, θBar, hcl, hnot⟩ := hnone θ₀ hne S hS_fin
        exact hnot (hS s hs0 hsS hbdd θBar hcl)
      exact hmeas_ne0_pos hnull
    obtain ⟨θ₀, hθ₀, S, hS_fin, hS⟩ := hae'
    have hdiff_ne : (Set.Ioc (0 : ℝ) 1 \ S).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hIoc_inf (hS_fin.subset hempty)
    obtain ⟨s, hsIoc, hsNot⟩ := hdiff_ne
    obtain ⟨hbdd, θBar, hcl, hnot_cl, _⟩ := hfail θ₀ s hθ₀ hsIoc
    exact hnot_cl (hS s hsIoc.1 hsNot hbdd θBar hcl)
  · rintro ⟨S, hS_fin, hS⟩
    have hdiff_ne : (Set.Ioc (0 : ℝ) 1 \ S).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hIoc_inf (hS_fin.subset hempty)
    obtain ⟨s, hsIoc, hsNot⟩ := hdiff_ne
    have hAe := hS s hsIoc.1 hsNot
    have hex_good : ∃ θ₀ : Eucl 1, θ₀ ≠ 0 ∧
        ((∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C) →
          ∀ θBar : Eucl 1, MapClusterPt θBar atTop (θSeq θ₀ s) →
            (0 : Eucl 1) ∈ VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun θBar) := by
      by_contra hno
      push Not at hno
      have hsub : {θ₀ : Eucl 1 | θ₀ ≠ 0} ⊆ {θ₀ : Eucl 1 | ¬ ((∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C) →
          ∀ θBar : Eucl 1, MapClusterPt θBar atTop (θSeq θ₀ s) →
            (0 : Eucl 1) ∈ VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun θBar)} :=
        fun θ₀ hθ₀ hprop ↦ by obtain ⟨hb, tb, hcl, hbad⟩ := hno θ₀ hθ₀; exact hbad (hprop hb tb hcl)
      exact hmeas_ne0_pos (measure_mono_null hsub (ae_iff.mp hAe))
    obtain ⟨θ₀, hθ₀, hprop⟩ := hex_good
    obtain ⟨hbdd, θBar, hcl, hnot_cl, _⟩ := hfail θ₀ s hθ₀ hsIoc
    exact hnot_cl (hprop hbdd θBar hcl)

end SmallStepErrata

end Papers.arxiv_2603_26503
