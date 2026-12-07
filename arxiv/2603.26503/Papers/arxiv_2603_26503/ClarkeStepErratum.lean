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
import PaperLib.Probability.StochasticApproximation.StepSize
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
# Counterexample to Clarke Criticality Under Non-Summable Step Sizes (Proposition 4.11)

Establishes a compiling counterexample demonstrating why the literal formulation of Proposition 4.11
(`paper.tex:931–939`) in `arXiv:2603.26503` (2026-04-22 snapshot) fails even when non-summability
`¬ Summable α` (`α_k = 1 / (k + 2)`) is supplied: the smooth semialgebraic NLP with objective
`F(x, θ) = (θ + 1)² / 2 + x₀ x₁` and constraints
`x₀ ≤ 0, x₁ ≤ θ, x₁ ≤ -θ, -2 ≤ x₀, -θ² - 2 ≤ x₁` satisfies `SmoothStandingAssumptions` and
`StandingAssumptions`, yet for every `θ₀ > 0` there are infinitely many `s > 0` for which the ASM
recursion hits `0 ∈ D_f(0) \ ∂^c f(0)` and remains bounded and convergent to `0 ∉ ∂^c f(0)`.

## Main declarations

- `clarkeFailStepNLP`: bounded smooth semialgebraic parametric NLP adapting Example 2.7.
- `not_smallStepMethod_clarke_all_but_finitely_many_s`: disproof of literal Clarke criticality
  claim in Proposition 4.11 even under `¬ Summable α`.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Proposition 4.11 (`paper.tex:931–939`), Example 2.7 (`paper.tex:509–531`).

## Formalization notes

- Proposition 4.11 (`paper.tex:931–939`) asserts `0 ∈ ∂^c f(θ̄)` instead of `0 ∈ conv D_f(θ̄)`;
  `not_smallStepMethod_clarke_all_but_finitely_many_s` refutes this literal conclusion on a
  `SmoothStandingAssumptions` problem for all `θ₀ > 0` and infinitely many `s > 0`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal ENNReal

namespace Papers.arxiv_2603_26503

private abbrev Eucl (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section ClarkeStepErratum

private lemma eucl1_ext {x y : Eucl 1} (h : x.ofLp 0 = y.ofLp 0) : x = y := by
  ext i; fin_cases i; exact h

private lemma euclAddIso_five_zero_fst (z : Eucl 5) : ((euclAddIso 5 0).symm z).ofLp.1 = z := by
  ext i; exact euclAddIso_symm_fst (m := 5) (p := 0) z i

private lemma inner_euclAddIso_five_zero (a : Eucl 5) (b : Eucl 0) (ξ : Eucl 5) :
    ⟪euclAddIso 5 0 (WithLp.toLp 2 (a, b)), ξ⟫_ℝ = ⟪a, ξ⟫_ℝ := by
  conv_lhs => rw [← (euclAddIso 5 0).apply_symm_apply ξ, LinearIsometryEquiv.inner_map_map]
  rw [WithLp.prod_inner_apply]
  change ⟪a, ((euclAddIso 5 0).symm ξ).ofLp.1⟫_ℝ +
    ⟪b, ((euclAddIso 5 0).symm ξ).ofLp.2⟫_ℝ = ⟪a, ξ⟫_ℝ
  rw [euclAddIso_five_zero_fst, Subsingleton.elim b 0, inner_zero_left, add_zero]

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

/-- Bounded semialgebraic NLP adapting Example 2.7 (`paper.tex:509–531`) with objective
`(θ₀ + 1)² / 2 + x₀ x₁` and constraints
`x₀ ≤ 0`, `x₁ ≤ θ₀`, `x₁ ≤ -θ₀`, `-x₀ - 2 ≤ 0`, `-x₁ - θ₀² - 2 ≤ 0`. -/
noncomputable def clarkeFailStepNLP : ParamNLP 2 1 5 0 where
  objF z := (z.snd.ofLp 0 + 1) ^ 2 / 2 + z.fst.ofLp 0 * z.fst.ofLp 1
  ineqG z := (euclToFin 5).symm
    ![z.fst.ofLp 0, z.fst.ofLp 1 - z.snd.ofLp 0, z.fst.ofLp 1 + z.snd.ofLp 0,
      -z.fst.ofLp 0 - 2, -z.fst.ofLp 1 - (z.snd.ofLp 0) ^ 2 - 2]
  eqH _ := 0

private lemma clarkeFailStepNLP_feasible_iff (x : Eucl 2) (θ : Eucl 1) :
    clarkeFailStepNLP.IsFeasible x θ ↔
      -2 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 0 ∧
      -(θ.ofLp 0) ^ 2 - 2 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ -|θ.ofLp 0| := by
  rw [ParamNLP.isFeasible_iff]
  constructor
  · rintro ⟨hG, _⟩
    have h0 := hG 0; have h1 := hG 1; have h2 := hG 2; have h3 := hG 3; have h4 := hG 4
    simp only [clarkeFailStepNLP, toJoint_fst, toJoint_snd, euclToFin_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
    have habs : x.ofLp 1 ≤ -|θ.ofLp 0| := by
      rcases le_or_gt 0 (θ.ofLp 0) with hnn | hneg
      · rw [abs_of_nonneg hnn]; linarith
      · rw [abs_of_neg hneg]; linarith
    exact ⟨by linarith, h0, by linarith, habs⟩
  · rintro ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩
    refine ⟨fun i ↦ ?_, rfl⟩
    have hle1 : x.ofLp 1 ≤ θ.ofLp 0 := hx1_hi.trans (neg_le.mpr (neg_le_abs (θ.ofLp 0)))
    have hle2 : x.ofLp 1 ≤ -(θ.ofLp 0) := hx1_hi.trans (neg_le_neg (le_abs_self (θ.ofLp 0)))
    fin_cases i <;>
      dsimp [clarkeFailStepNLP] <;>
      simp only [toJoint_fst, toJoint_snd, euclToFin_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      linarith

private lemma clarkeFailStepNLP_abs_lt_sq_add_two (r : ℝ) : |r| < r ^ 2 + 2 := by
  nlinarith [sq_abs r, abs_nonneg r]

private lemma clarkeFailStepNLP_valueFun (θ : Eucl 1) :
    clarkeFailStepNLP.valueFun θ = (θ.ofLp 0 + 1) ^ 2 / 2 := by
  let x₀ : Eucl 2 := (euclToFin 2).symm ![0, -|θ.ofLp 0|]
  have hx₀_feas : clarkeFailStepNLP.IsFeasible x₀ θ := by
    rw [clarkeFailStepNLP_feasible_iff]
    have hlt := clarkeFailStepNLP_abs_lt_sq_add_two (θ.ofLp 0)
    refine ⟨by norm_num [x₀], by norm_num [x₀], ?_, by simp [x₀]⟩
    simp [x₀]; linarith
  have hx₀_sol : x₀ ∈ clarkeFailStepNLP.primalSol θ := by
    rw [ParamNLP.mem_primalSol_iff]
    refine ⟨hx₀_feas, fun x' hx' ↦ ?_⟩
    obtain ⟨_, hx'0, _, hx'1⟩ := (clarkeFailStepNLP_feasible_iff x' θ).mp
      (ParamNLP.mem_feasibleSet_iff.mp hx')
    have hprod : 0 ≤ x'.ofLp 0 * x'.ofLp 1 :=
      mul_nonneg_of_nonpos_of_nonpos hx'0 (hx'1.trans (neg_nonpos.mpr (abs_nonneg _)))
    change (θ.ofLp 0 + 1) ^ 2 / 2 + x₀.ofLp 0 * x₀.ofLp 1 ≤
      (θ.ofLp 0 + 1) ^ 2 / 2 + x'.ofLp 0 * x'.ofLp 1
    simp only [x₀, euclToFin_symm_apply, Matrix.cons_val_zero, zero_mul, add_zero]
    linarith
  rw [clarkeFailStepNLP.valueFun_eq_of_mem_primalSol hx₀_sol]
  simp [clarkeFailStepNLP, x₀]

private lemma clarkeFailStepNLP_contDiff :
    ContDiff ℝ 1 clarkeFailStepNLP.objF ∧ ContDiff ℝ 1 clarkeFailStepNLP.ineqG ∧
      ContDiff ℝ 1 clarkeFailStepNLP.eqH := by
  have hx0 := contDiff_proj_joint_fst (n := 2) (q := 1) 0
  have hx1 := contDiff_proj_joint_fst (n := 2) (q := 1) 1
  have hθ0 := contDiff_proj_joint_snd (n := 2) (q := 1) 0
  refine ⟨(((hθ0.add contDiff_const).pow 2).div_const 2).add (hx0.mul hx1), ?_, contDiff_const⟩
  refine (euclToFin 5).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact hx0
  · exact hx1.sub hθ0
  · exact hx1.add hθ0
  · exact hx0.neg.sub contDiff_const
  · exact (hx1.neg.sub (hθ0.pow 2)).sub contDiff_const

private lemma clarkeFailStepNLP_standing :
    SmoothStandingAssumptions clarkeFailStepNLP ∧
      StandingAssumptions clarkeFailStepNLP.toConic Real.semialgebraicOMinimalStructure
        (fun z ↦ {gradient clarkeFailStepNLP.objF z}) := by
  let O := Real.semialgebraicOMinimalStructure
  let P := clarkeFailStepNLP
  have hU := Real.OMinimalStructure.IsDefinable.univ O (2 + 1)
  obtain ⟨hF_cd, hG_cd, hH_cd⟩ := clarkeFailStepNLP_contDiff
  have hfx0 := isDefinableFunIn_iff.mp (isDefinableFun_joint_fst (n := 2) (q := 1) O 0)
  have hfx1 := isDefinableFunIn_iff.mp (isDefinableFun_joint_fst (n := 2) (q := 1) O 1)
  have hfθ0 := isDefinableFunIn_iff.mp (isDefinableFun_joint_snd (n := 2) (q := 1) O 0)
  have hF_def : IsDefinableFunIn O (jointToFin 2 1) P.objF := by
    rw [isDefinableFunIn_iff]
    exact ((((hfθ0.add (Real.OMinimalStructure.IsDefinableFun.const hU 1)).mul
      (hfθ0.add (Real.OMinimalStructure.IsDefinableFun.const hU 1))).div
      (Real.OMinimalStructure.IsDefinableFun.const hU 2) (fun _ _ ↦ two_ne_zero)).add
      (hfx0.mul hfx1)).congr fun v _ ↦ by
      simp [P, clarkeFailStepNLP]; ring
  have hG_def : IsDefinableMapIn O (jointToFin 2 1) (euclToFin 5) P.ineqG := by
    rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
    refine ⟨hU, fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · exact hfx0.congr fun v _ ↦ by simp [P, clarkeFailStepNLP]
    · exact (hfx1.sub hfθ0).congr fun v _ ↦ by simp [P, clarkeFailStepNLP]
    · exact (hfx1.add hfθ0).congr fun v _ ↦ by simp [P, clarkeFailStepNLP]
    · exact (hfx0.neg.sub (Real.OMinimalStructure.IsDefinableFun.const hU 2)).congr fun v _ ↦ by
        simp [P, clarkeFailStepNLP]
    · exact ((hfx1.neg.sub (hfθ0.mul hfθ0)).sub
        (Real.OMinimalStructure.IsDefinableFun.const hU 2)).congr fun v _ ↦ by
        simp [P, clarkeFailStepNLP, sq]
  have hH_def : IsDefinableMapIn O (jointToFin 2 1) (euclToFin 0) P.eqH := by
    rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
    exact ⟨hU, fun i ↦ Fin.elim0 i⟩
  have hMFCQ : ∀ θ x, P.IsFeasible x θ → P.HasMFCQ x θ := by
    intro θ x hfeas
    rw [ParamNLP.hasMFCQ_iff]
    refine ⟨hfeas, fun lam mu hlam_act hsum ↦ ?_⟩
    have hmu0 : mu = 0 := by ext j; exact Fin.elim0 j
    rw [hmu0, map_zero, add_zero] at hsum
    let e0 : Eucl 2 := EuclideanSpace.single 0 1
    let e1 : Eucl 2 := EuclideanSpace.single 1 1
    let lx0 : Eucl 2 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Eucl 2) e0
    let lx1 : Eucl 2 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Eucl 2) e1
    have hlx0 : ∀ y : Eucl 2, lx0 y = y.ofLp 0 := fun y ↦ by
      simp [lx0, e0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    have hlx1 : ∀ y : Eucl 2, lx1 y = y.ofLp 1 := fun y ↦ by
      simp [lx1, e1, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    have hgradG : ∀ i : Fin 5, partialGradX (fun z ↦ (P.ineqG z).ofLp i) x θ =
        ![e0, e1, e1, -e0, -e1] i := fun i ↦ by
      rw [partialGradX_def]
      fin_cases i <;> dsimp
      · rw [show (fun x' ↦ (P.ineqG (toJoint x' θ)).ofLp 0) = lx0 from funext fun x' ↦ by
          simp [P, clarkeFailStepNLP, hlx0]]
        exact (hasGradientAt_iff_hasFDerivAt.mpr lx0.hasFDerivAt).gradient
      · rw [show (fun x' ↦ (P.ineqG (toJoint x' θ)).ofLp 1) = fun x' ↦ lx1 x' - θ.ofLp 0 from
          funext fun x' ↦ by simp [P, clarkeFailStepNLP, hlx1]]
        exact (hasGradientAt_iff_hasFDerivAt.mpr (lx1.hasFDerivAt.sub_const _)).gradient
      · rw [show (fun x' ↦ (P.ineqG (toJoint x' θ)).ofLp 2) = fun x' ↦ lx1 x' + θ.ofLp 0 from
          funext fun x' ↦ by simp [P, clarkeFailStepNLP, hlx1]]
        exact (hasGradientAt_iff_hasFDerivAt.mpr (lx1.hasFDerivAt.add_const _)).gradient
      · rw [show (fun x' ↦ (P.ineqG (toJoint x' θ)).ofLp 3) = fun x' ↦ -lx0 x' - 2 from
          funext fun x' ↦ by simp [P, clarkeFailStepNLP, hlx0]]
        refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
        rw [map_neg]; exact lx0.hasFDerivAt.neg.sub_const 2
      · rw [show (fun x' ↦ (P.ineqG (toJoint x' θ)).ofLp 4) =
            fun x' ↦ -lx1 x' - ((θ.ofLp 0) ^ 2 + 2) from
          funext fun x' ↦ by simp [P, clarkeFailStepNLP, hlx1]; ring]
        refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
        rw [map_neg]; exact lx1.hasFDerivAt.neg.sub_const _
    classical
    let a : Fin 5 → ℝ := fun i ↦ if i ∈ P.activeSet x θ then lam.ofLp i else 0
    have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ by
      dsimp [a]; split_ifs with hi <;> [exact hlam_act i hi; exact le_rfl]
    have hsum_eq : a 0 • e0 + a 1 • e1 + a 2 • e1 + a 3 • (-e0) + a 4 • (-e1) = 0 := by
      rw [Fin.sum_univ_five] at hsum
      simp only [hgradG] at hsum
      simpa only [a, ite_smul, zero_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hsum
    have h03 : a 0 = a 3 := by
      have hc := congrArg (fun w : Eucl 2 ↦ w.ofLp 0) hsum_eq
      simp [e0, e1] at hc; linarith
    have h124 : a 1 + a 2 = a 4 := by
      have hc := congrArg (fun w : Eucl 2 ↦ w.ofLp 1) hsum_eq
      simp [e0, e1] at hc; linarith
    have hnot03 : ¬ ((0 : Fin 5) ∈ P.activeSet x θ ∧ (3 : Fin 5) ∈ P.activeSet x θ) := by
      rintro ⟨h0, h3⟩
      rw [ParamNLP.mem_activeSet_iff] at h0 h3
      simp only [P, clarkeFailStepNLP, toJoint_fst, euclToFin_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val] at h0 h3
      linarith
    have hnot14 : ¬ ((1 : Fin 5) ∈ P.activeSet x θ ∧ (4 : Fin 5) ∈ P.activeSet x θ) := by
      rintro ⟨h1, h4⟩
      rw [ParamNLP.mem_activeSet_iff] at h1 h4
      simp only [P, clarkeFailStepNLP, toJoint_fst, toJoint_snd, euclToFin_symm_apply,
        Matrix.cons_val_one, Matrix.cons_val] at h1 h4
      have hlt := clarkeFailStepNLP_abs_lt_sq_add_two (θ.ofLp 0)
      have hle : -(θ.ofLp 0) ^ 2 - 2 < θ.ofLp 0 := by linarith [neg_abs_le (θ.ofLp 0)]
      linarith
    have hnot24 : ¬ ((2 : Fin 5) ∈ P.activeSet x θ ∧ (4 : Fin 5) ∈ P.activeSet x θ) := by
      rintro ⟨h2, h4⟩
      rw [ParamNLP.mem_activeSet_iff] at h2 h4
      simp only [P, clarkeFailStepNLP, toJoint_fst, toJoint_snd, euclToFin_symm_apply,
        Matrix.cons_val] at h2 h4
      have hlt := clarkeFailStepNLP_abs_lt_sq_add_two (θ.ofLp 0)
      have hle : -(θ.ofLp 0) ^ 2 - 2 < -(θ.ofLp 0) := by linarith [le_abs_self (θ.ofLp 0)]
      linarith
    refine ⟨hmu0, fun i hi ↦ ?_⟩
    fin_cases i <;> dsimp at hi ⊢
    · have ha3_0 : a 3 = 0 := ite_eq_right_iff.mpr fun h3 ↦ (hnot03 ⟨hi, h3⟩).elim
      have ha0_eq : a 0 = lam.ofLp 0 := ite_eq_left_iff.mpr fun h0 ↦ (h0 hi).elim
      linarith
    · have ha4_0 : a 4 = 0 := ite_eq_right_iff.mpr fun h4 ↦ (hnot14 ⟨hi, h4⟩).elim
      have ha1_eq : a 1 = lam.ofLp 1 := ite_eq_left_iff.mpr fun h1 ↦ (h1 hi).elim
      linarith [ha_nn 2, hlam_act 1 hi]
    · have ha4_0 : a 4 = 0 := ite_eq_right_iff.mpr fun h4 ↦ (hnot24 ⟨hi, h4⟩).elim
      have ha2_eq : a 2 = lam.ofLp 2 := ite_eq_left_iff.mpr fun h2 ↦ (h2 hi).elim
      linarith [ha_nn 1, hlam_act 2 hi]
    · have ha0_0 : a 0 = 0 := ite_eq_right_iff.mpr fun h0 ↦ (hnot03 ⟨h0, hi⟩).elim
      have ha3_eq : a 3 = lam.ofLp 3 := ite_eq_left_iff.mpr fun h3 ↦ (h3 hi).elim
      linarith
    · have ha1_0 : a 1 = 0 := ite_eq_right_iff.mpr fun h1 ↦ (hnot14 ⟨h1, hi⟩).elim
      have ha2_0 : a 2 = 0 := ite_eq_right_iff.mpr fun h2 ↦ (hnot24 ⟨h2, hi⟩).elim
      have ha4_eq : a 4 = lam.ofLp 4 := ite_eq_left_iff.mpr fun h4 ↦ (h4 hi).elim
      linarith
  have hne : ∀ θ, (P.primalSol θ).Nonempty := fun θ ↦ by
    let x₀ : Eucl 2 := (euclToFin 2).symm ![0, -|θ.ofLp 0|]
    refine ⟨x₀, ParamNLP.mem_primalSol_iff.mpr ⟨(clarkeFailStepNLP_feasible_iff x₀ θ).mpr ?_,
      fun x' hx' ↦ ?_⟩⟩
    · have hlt := clarkeFailStepNLP_abs_lt_sq_add_two (θ.ofLp 0)
      refine ⟨by norm_num [x₀], by norm_num [x₀], by simp [x₀]; linarith, by simp [x₀]⟩
    · obtain ⟨_, hx'0, _, hx'1⟩ := (clarkeFailStepNLP_feasible_iff x' θ).mp
        (ParamNLP.mem_feasibleSet_iff.mp hx')
      have hprod : 0 ≤ x'.ofLp 0 * x'.ofLp 1 :=
        mul_nonneg_of_nonpos_of_nonpos hx'0 (hx'1.trans (neg_nonpos.mpr (abs_nonneg _)))
      change (θ.ofLp 0 + 1) ^ 2 / 2 + x₀.ofLp 0 * x₀.ofLp 1 ≤
        (θ.ofLp 0 + 1) ^ 2 / 2 + x'.ofLp 0 * x'.ofLp 1
      simp only [x₀, euclToFin_symm_apply, Matrix.cons_val_zero, zero_mul, add_zero]
      linarith
  have hbdd : IsLocallyBoundedMap P.primalSol := by
    rw [isLocallyBoundedMap_iff]
    intro θStar
    refine ⟨Metric.ball θStar 1, Metric.ball_mem_nhds θStar zero_lt_one,
      2 + (‖θStar‖ + 1) ^ 2 + 2, by positivity, fun θ hθ x hx ↦ ?_⟩
    obtain ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩ := (clarkeFailStepNLP_feasible_iff x θ).mp
      (ParamNLP.mem_primalSol_iff.mp hx).1
    have hθ_norm : |θ.ofLp 0| ≤ ‖θStar‖ + 1 := by
      have h1 : ‖θ‖ ≤ ‖θStar‖ + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hθ
        linarith [norm_sub_norm_le θ θStar]
      have h2 : |θ.ofLp 0| ≤ ‖θ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 0
      linarith
    have hx0_abs : |x.ofLp 0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx1_abs : |x.ofLp 1| ≤ (‖θStar‖ + 1) ^ 2 + 2 := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hsq : (θ.ofLp 0) ^ 2 ≤ (‖θStar‖ + 1) ^ 2 := by
          rw [← sq_abs (θ.ofLp 0)]
          exact sq_le_sq' (by linarith [abs_nonneg (θ.ofLp 0)]) hθ_norm
        linarith
      · have hpos : 0 ≤ (‖θStar‖ + 1) ^ 2 + 2 := by positivity
        linarith [abs_nonneg (θ.ofLp 0)]
    have hnorm_le : ‖x‖ ≤ |x.ofLp 0| + |x.ofLp 1| := by
      have hsq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg x, sq_abs (x.ofLp 0), sq_abs (x.ofLp 1),
        abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]
    linarith
  have hsm : SmoothStandingAssumptions P :=
    smoothStandingAssumptions_iff.mpr (smoothStandingAssumptionsGen_iff.mpr
      ⟨hF_cd, hG_cd, hH_cd, hF_def, hG_def, hH_def, hMFCQ, hne, hbdd⟩)
  exact ⟨hsm, smoothStandingToConic (smoothStandingAssumptions_iff.mp hsm)⟩

private lemma clarkeFailStepNLP_grad_objF (x : Eucl 2) (θ : Eucl 1) :
    gradient clarkeFailStepNLP.objF (toJoint x θ) =
      toJoint ((euclToFin 2).symm ![x.ofLp 1, x.ofLp 0])
        (EuclideanSpace.single 0 (θ.ofLp 0 + 1)) := by
  have hF_cd := clarkeFailStepNLP_contDiff.1
  rw [gradient_eq_toJoint (hF_cd.differentiable one_ne_zero _)]
  congr 1
  · rw [partialGradX_def]
    let lx0 : Eucl 2 →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (Eucl 2) (EuclideanSpace.single 0 (1 : ℝ))
    let lx1 : Eucl 2 →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (Eucl 2) (EuclideanSpace.single 1 (1 : ℝ))
    have hlx0 : ∀ y : Eucl 2, lx0 y = y.ofLp 0 := fun y ↦ by
      simp [lx0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    have hlx1 : ∀ y : Eucl 2, lx1 y = y.ofLp 1 := fun y ↦ by
      simp [lx1, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [show (fun x' ↦ clarkeFailStepNLP.objF (toJoint x' θ)) =
        fun x' ↦ (θ.ofLp 0 + 1) ^ 2 / 2 + lx0 x' * lx1 x' from funext fun x' ↦ by
      simp [clarkeFailStepNLP, hlx0, hlx1]]
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    have hd := ((lx0.hasFDerivAt (x := x)).mul (lx1.hasFDerivAt (x := x))).const_add
      ((θ.ofLp 0 + 1) ^ 2 / 2)
    have hf' : lx0 x • lx1 + lx1 x • lx0 =
        InnerProductSpace.toDual ℝ (Eucl 2) ((euclToFin 2).symm ![x.ofLp 1, x.ofLp 0]) := by
      ext d; simp [lx0, lx1, hlx0, hlx1, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
        Fin.sum_univ_two]; ring
    rwa [hf'] at hd
  · rw [partialGradTheta_def]
    let l0 : Eucl 1 →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (Eucl 1) (EuclideanSpace.single 0 (1 : ℝ))
    have hl0 : ∀ θ' : Eucl 1, l0 θ' = θ'.ofLp 0 := fun θ' ↦ by
      simp [l0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [show (fun θ' ↦ clarkeFailStepNLP.objF (toJoint x θ')) =
        fun θ' ↦ (l0 θ' + 1) ^ 2 / 2 + x.ofLp 0 * x.ofLp 1 from funext fun θ' ↦ by
      simp [clarkeFailStepNLP, hl0]]
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2 / 2 + x.ofLp 0 * x.ofLp 1)
        (θ.ofLp 0 + 1) (l0 θ) := by
      have h0 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 (l0 θ) :=
        HasDerivAt.add_const (1 : ℝ) (hasDerivAt_id (l0 θ))
      have h1 := HasDerivAt.add_const (x.ofLp 0 * x.ofLp 1) ((h0.pow 2).div_const 2)
      simpa [hl0] using h1
    have hc := hd1.comp_hasFDerivAt θ l0.hasFDerivAt
    have hf' : (θ.ofLp 0 + 1) • l0 =
        InnerProductSpace.toDual ℝ (Eucl 1) (EuclideanSpace.single 0 (θ.ofLp 0 + 1)) := by
      ext d; simp [l0, hl0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rwa [hf'] at hc

private lemma clarkeFailStepNLP_adjoint_conC (x : Eucl 2) (θ : Eucl 1) (lam : Eucl 5) :
    (fderiv ℝ clarkeFailStepNLP.toConic.conC (toJoint x θ)).adjoint lam =
      toJoint
        ((euclToFin 2).symm ![lam.ofLp 0 - lam.ofLp 3, lam.ofLp 1 + lam.ofLp 2 - lam.ofLp 4])
        (EuclideanSpace.single 0 (-lam.ofLp 1 + lam.ofLp 2 - 2 * θ.ofLp 0 * lam.ofLp 4)) := by
  let P := clarkeFailStepNLP
  have hC_cd : ContDiff ℝ 1 P.toConic.conC :=
    contDiff_toConic_conC clarkeFailStepNLP_contDiff.2.1 clarkeFailStepNLP_contDiff.2.2
  rw [fderiv_adjoint_eq_toJoint (hC_cd.differentiable one_ne_zero _)]
  congr 1
  · rw [partialFDerivX_def]
    apply ext_inner_right ℝ; intro d
    rw [ContinuousLinearMap.adjoint_inner_left]
    let Lx : Eucl 2 →L[ℝ] Eucl 5 := (euclToFin 5).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1,
        EuclideanSpace.proj 1, -EuclideanSpace.proj 0, -EuclideanSpace.proj 1])
    let cθ : Eucl 5 := (euclToFin 5).symm
      ![0, -θ.ofLp 0, θ.ofLp 0, -2, -(θ.ofLp 0) ^ 2 - 2]
    have heq_f : (fun x' : Eucl 2 ↦ P.toConic.conC (toJoint x' θ)) =
        fun x' ↦ euclAddIso 5 0 (WithLp.toLp 2 (Lx x' + cθ, 0)) := by
      refine funext fun x' ↦ ?_
      rw [ParamNLP.toConic_conC]
      refine congrArg (euclAddIso 5 0) (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
      · ext a; fin_cases a <;> dsimp <;> simp [P, clarkeFailStepNLP, Lx, cθ] <;> ring
      · ext b; exact Fin.elim0 b
    have hfd : fderiv ℝ (fun x' : Eucl 2 ↦ P.toConic.conC (toJoint x' θ)) x =
        (euclAddIso 5 0).toContinuousLinearMap.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl 5)
            (Eucl 0)).symm.toContinuousLinearMap.comp
            ((ContinuousLinearMap.inl ℝ (Eucl 5) (Eucl 0)).comp Lx)) := by
      rw [heq_f]
      have h1 : HasFDerivAt (fun x' : Eucl 2 ↦ WithLp.toLp 2 (Lx x' + cθ, (0 : Eucl 0)))
          ((WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl 5)
            (Eucl 0)).symm.toContinuousLinearMap.comp
            ((ContinuousLinearMap.inl ℝ (Eucl 5) (Eucl 0)).comp Lx)) x :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl 5) (Eucl 0)).symm.hasFDerivAt.comp x
          ((ContinuousLinearMap.inl ℝ (Eucl 5) (Eucl 0)).hasFDerivAt.comp x
            (Lx.hasFDerivAt.add_const cθ))
      exact ((euclAddIso 5 0).toContinuousLinearEquiv.hasFDerivAt.comp x h1).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearMap.inl_apply]
    rw [real_inner_comm]
    change ⟪euclAddIso 5 0 (WithLp.toLp 2 (Lx d, (0 : Eucl 0))), lam⟫_ℝ = _
    rw [inner_euclAddIso_five_zero, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_five, Fin.sum_univ_two]
    simp [Lx]; ring
  · rw [partialFDerivTheta_def]
    apply ext_inner_right ℝ; intro d
    rw [ContinuousLinearMap.adjoint_inner_left]
    let l0 : Eucl 1 →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (Eucl 1) (EuclideanSpace.single 0 (1 : ℝ))
    have hl0 : ∀ θ' : Eucl 1, l0 θ' = θ'.ofLp 0 := fun θ' ↦ by
      simp [l0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    let Lθ : Eucl 1 →L[ℝ] Eucl 5 := (euclToFin 5).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![0, -l0, l0, 0, (-2 * θ.ofLp 0) • l0])
    have hd_at : HasFDerivAt (fun θ' : Eucl 1 ↦ P.toConic.conC (toJoint x θ'))
        ((euclAddIso 5 0).toContinuousLinearMap.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl 5)
            (Eucl 0)).symm.toContinuousLinearMap.comp
            ((ContinuousLinearMap.inl ℝ (Eucl 5) (Eucl 0)).comp Lθ))) θ := by
      let g₀ : Eucl 1 → Eucl 5 := fun θ' ↦ P.ineqG (toJoint x θ')
      have h0 : HasFDerivAt (fun θ' : Eucl 1 ↦ (g₀ θ').ofLp 0) (0 : Eucl 1 →L[ℝ] ℝ) θ := by
        have heq : (fun θ' : Eucl 1 ↦ (g₀ θ').ofLp 0) = fun _ ↦ x.ofLp 0 := funext fun _ ↦ by
          simp [g₀, P, clarkeFailStepNLP]
        rw [heq]; exact hasFDerivAt_const (x.ofLp 0 : ℝ) θ
      have h1 : HasFDerivAt (fun θ' ↦ (g₀ θ').ofLp 1) (-l0) θ := by
        have heq : (fun θ' : Eucl 1 ↦ (g₀ θ').ofLp 1) = fun θ' ↦ x.ofLp 1 - l0 θ' :=
          funext fun θ' ↦ by simp [g₀, P, clarkeFailStepNLP, hl0]
        rw [heq]
        have hf := (hasFDerivAt_const (x.ofLp 1) θ).sub l0.hasFDerivAt
        rwa [zero_sub] at hf
      have h2 : HasFDerivAt (fun θ' ↦ (g₀ θ').ofLp 2) l0 θ := by
        have heq : (fun θ' : Eucl 1 ↦ (g₀ θ').ofLp 2) = fun θ' ↦ x.ofLp 1 + l0 θ' :=
          funext fun θ' ↦ by simp [g₀, P, clarkeFailStepNLP, hl0]
        rw [heq]
        have hf := (hasFDerivAt_const (x.ofLp 1) θ).add l0.hasFDerivAt
        rwa [zero_add] at hf
      have h3 : HasFDerivAt (fun θ' : Eucl 1 ↦ (g₀ θ').ofLp 3) (0 : Eucl 1 →L[ℝ] ℝ) θ := by
        have heq : (fun θ' : Eucl 1 ↦ (g₀ θ').ofLp 3) = fun _ ↦ -x.ofLp 0 - 2 :=
          funext fun _ ↦ by simp [g₀, P, clarkeFailStepNLP]
        rw [heq]; exact hasFDerivAt_const (-x.ofLp 0 - 2 : ℝ) θ
      have h4 : HasFDerivAt (fun θ' ↦ (g₀ θ').ofLp 4) ((-2 * θ.ofLp 0) • l0) θ := by
        have heq : (fun θ' : Eucl 1 ↦ (g₀ θ').ofLp 4) =
            fun θ' ↦ -x.ofLp 1 - (l0 θ') ^ 2 - 2 :=
          funext fun θ' ↦ by simp [g₀, P, clarkeFailStepNLP, hl0]
        rw [heq]
        have hd1 : HasDerivAt (fun t : ℝ ↦ -x.ofLp 1 - t ^ 2 - 2) (-2 * θ.ofLp 0) (l0 θ) := by
          have hs := HasDerivAt.sub_const (2 : ℝ)
            ((hasDerivAt_const (l0 θ) (-x.ofLp 1)).sub ((hasDerivAt_id (l0 θ)).pow 2))
          simpa [hl0] using hs
        have hc := hd1.comp_hasFDerivAt θ l0.hasFDerivAt
        simpa [Function.comp_def] using hc
      have hg₀ : HasFDerivAt g₀ Lθ θ := by
        have hpi : HasFDerivAt (fun θ' : Eucl 1 ↦ fun i : Fin 5 ↦ (g₀ θ').ofLp i)
            (ContinuousLinearMap.pi ![0, -l0, l0, 0, (-2 * θ.ofLp 0) • l0]) θ := by
          rw [hasFDerivAt_pi]
          rintro ⟨i, hi⟩
          match i with
          | 0 => exact h0
          | 1 => exact h1
          | 2 => exact h2
          | 3 => exact h3
          | 4 => exact h4
        have hcomp_g :
            (fun θ' : Eucl 1 ↦ (euclToFin 5).symm (fun i : Fin 5 ↦ (g₀ θ').ofLp i)) = g₀ :=
          funext fun θ' ↦ by ext i; simp
        rw [← hcomp_g]
        exact (euclToFin 5).symm.hasFDerivAt.comp θ hpi
      have hprod : HasFDerivAt (fun θ' : Eucl 1 ↦ WithLp.toLp 2 (g₀ θ', (0 : Eucl 0)))
          ((WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl 5)
            (Eucl 0)).symm.toContinuousLinearMap.comp
            ((ContinuousLinearMap.inl ℝ (Eucl 5) (Eucl 0)).comp Lθ)) θ :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl 5) (Eucl 0)).symm.hasFDerivAt.comp θ
          ((ContinuousLinearMap.inl ℝ (Eucl 5) (Eucl 0)).hasFDerivAt.comp θ hg₀)
      have hconC_eq : (fun θ' : Eucl 1 ↦ P.toConic.conC (toJoint x θ')) =
          fun θ' ↦ euclAddIso 5 0 (WithLp.toLp 2 (g₀ θ', (0 : Eucl 0))) := by
        ext θ'; rw [ParamNLP.toConic_conC]; rfl
      rw [hconC_eq]
      exact (euclAddIso 5 0).toContinuousLinearEquiv.hasFDerivAt.comp θ hprod
    rw [hd_at.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearMap.inl_apply]
    rw [real_inner_comm]
    change ⟪euclAddIso 5 0 (WithLp.toLp 2 (Lθ d, (0 : Eucl 0))), lam⟫_ℝ = _
    rw [inner_euclAddIso_five_zero, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_five, Fin.sum_univ_one]
    simp [Lθ, hl0]; ring

private noncomputable def clarkeFailASM (θ : Eucl 1) : Eucl 1 :=
  if θ.ofLp 0 = 0 then 0 else EuclideanSpace.single 0 (θ.ofLp 0 + 1)

private theorem clarkeFailASM_mem (θ : Eucl 1) :
    clarkeFailASM θ ∈ clarkeFailStepNLP.toConic.asmOutputSet
      (fun z ↦ {gradient clarkeFailStepNLP.objF z}) θ := by
  let P := clarkeFailStepNLP
  have hC_cd : ContDiff ℝ 1 P.toConic.conC :=
    contDiff_toConic_conC clarkeFailStepNLP_contDiff.2.1 clarkeFailStepNLP_contDiff.2.2
  by_cases hθ0 : θ.ofLp 0 = 0
  · have hθ_eq : θ = 0 := eucl1_ext hθ0
    subst hθ_eq
    let xStar : Eucl 2 := (euclToFin 2).symm ![-1, 0]
    let lamStar : Eucl 5 := (euclToFin 5).symm ![0, 1, 0, 0, 0]
    have hx_feas : P.IsFeasible xStar 0 := by
      rw [clarkeFailStepNLP_feasible_iff]; simp [xStar]
    have hx_sol : xStar ∈ P.toConic.primalSol 0 := by
      rw [ParamNLP.toConic_primalSol, ParamNLP.mem_primalSol_iff]
      refine ⟨hx_feas, fun x' hx' ↦ ?_⟩
      obtain ⟨_, hx'0, _, hx'1⟩ := (clarkeFailStepNLP_feasible_iff x' 0).mp
        (ParamNLP.mem_feasibleSet_iff.mp hx')
      have hprod : 0 ≤ x'.ofLp 0 * x'.ofLp 1 :=
        mul_nonneg_of_nonpos_of_nonpos hx'0 (hx'1.trans (by simp))
      change (0 + 1 : ℝ) ^ 2 / 2 + xStar.ofLp 0 * xStar.ofLp 1 ≤
        (0 + 1 : ℝ) ^ 2 / 2 + x'.ofLp 0 * x'.ofLp 1
      simp only [xStar, euclToFin_symm_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero]
      linarith
    have hlam_pol : lamStar ∈ P.toConic.coneK.polar := by
      rw [ParamNLP.toConic_coneK, mem_coneOrthantEq_polar_iff]
      intro i; fin_cases i <;> simp [lamStar]
    have hcomp : ⟪lamStar, P.toConic.conC (toJoint xStar 0)⟫_ℝ = 0 := by
      rw [real_inner_comm, ParamNLP.toConic_conC, inner_euclAddIso_five_zero,
        PiLp.inner_apply, Fin.sum_univ_five]
      simp [P, clarkeFailStepNLP, xStar, lamStar]
    have hgradF : gradient P.objF (toJoint xStar 0) =
        toJoint ((euclToFin 2).symm ![0, -1]) (EuclideanSpace.single 0 1) := by
      rw [clarkeFailStepNLP_grad_objF]; simp [xStar]
    have hadjC : (fderiv ℝ P.toConic.conC (toJoint xStar 0)).adjoint lamStar =
        toJoint ((euclToFin 2).symm ![0, 1]) (EuclideanSpace.single 0 (-1)) := by
      rw [clarkeFailStepNLP_adjoint_conC]; simp [lamStar]
    rw [ParamConicProgram.mem_asmOutputSet_iff]
    refine ⟨xStar, lamStar, ?_, ?_⟩
    · rw [ParamConicProgram.mem_primalDualSol_iff, ParamConicProgram.mem_multMap_iff]
      refine ⟨hx_sol, hlam_pol, hcomp, ?_⟩
      refine Set.mem_add.mpr ⟨(gradient P.objF (toJoint xStar 0)).fst,
        subset_convexHull ℝ _ (mem_partialField_iff.mpr ⟨_, Set.mem_singleton _⟩),
        (partialFDerivX P.toConic.conC xStar 0).adjoint lamStar, Set.mem_singleton _, ?_⟩
      rw [hgradF, toJoint_fst]
      have hpx : (partialFDerivX P.toConic.conC xStar 0).adjoint lamStar =
          (euclToFin 2).symm ![0, 1] := by
        have h := congrArg (fun z : JointSpace 2 1 ↦ z.fst) hadjC
        rw [fderiv_adjoint_eq_toJoint (hC_cd.differentiable one_ne_zero _), toJoint_fst,
          toJoint_fst] at h
        exact h
      rw [hpx]
      ext i; fin_cases i <;> simp
    · simp only [clarkeFailASM, PiLp.zero_apply, ↓reduceIte]
      refine Set.mem_add.mpr ⟨gradient P.objF (toJoint xStar 0),
        subset_convexHull ℝ _ (Set.mem_singleton _),
        (fderiv ℝ P.toConic.conC (toJoint xStar 0)).adjoint lamStar, Set.mem_singleton _, ?_⟩
      rw [hgradF, hadjC, ← toJoint_add]
      congr 1 <;> ext i <;> fin_cases i <;> simp
  · let xStar : Eucl 2 := (euclToFin 2).symm ![0, -|θ.ofLp 0|]
    let lamStar : Eucl 5 := (euclToFin 5).symm ![|θ.ofLp 0|, 0, 0, 0, 0]
    have hx_feas : P.IsFeasible xStar θ := by
      rw [clarkeFailStepNLP_feasible_iff]
      have hlt := clarkeFailStepNLP_abs_lt_sq_add_two (θ.ofLp 0)
      refine ⟨by norm_num [xStar], by norm_num [xStar], by simp [xStar]; linarith, by simp [xStar]⟩
    have hx_sol : xStar ∈ P.toConic.primalSol θ := by
      rw [ParamNLP.toConic_primalSol, ParamNLP.mem_primalSol_iff]
      refine ⟨hx_feas, fun x' hx' ↦ ?_⟩
      obtain ⟨_, hx'0, _, hx'1⟩ := (clarkeFailStepNLP_feasible_iff x' θ).mp
        (ParamNLP.mem_feasibleSet_iff.mp hx')
      have hprod : 0 ≤ x'.ofLp 0 * x'.ofLp 1 :=
        mul_nonneg_of_nonpos_of_nonpos hx'0 (hx'1.trans (neg_nonpos.mpr (abs_nonneg _)))
      change (θ.ofLp 0 + 1) ^ 2 / 2 + xStar.ofLp 0 * xStar.ofLp 1 ≤
        (θ.ofLp 0 + 1) ^ 2 / 2 + x'.ofLp 0 * x'.ofLp 1
      simp only [xStar, euclToFin_symm_apply, Matrix.cons_val_zero, zero_mul, add_zero]
      linarith
    have hlam_pol : lamStar ∈ P.toConic.coneK.polar := by
      rw [ParamNLP.toConic_coneK, mem_coneOrthantEq_polar_iff]
      intro i; fin_cases i <;> simp [lamStar, abs_nonneg]
    have hcomp : ⟪lamStar, P.toConic.conC (toJoint xStar θ)⟫_ℝ = 0 := by
      rw [real_inner_comm, ParamNLP.toConic_conC, inner_euclAddIso_five_zero,
        PiLp.inner_apply, Fin.sum_univ_five]
      simp [P, clarkeFailStepNLP, xStar, lamStar]
    have hgradF : gradient P.objF (toJoint xStar θ) =
        toJoint ((euclToFin 2).symm ![-|θ.ofLp 0|, 0])
          (EuclideanSpace.single 0 (θ.ofLp 0 + 1)) := by
      rw [clarkeFailStepNLP_grad_objF]; simp [xStar]
    have hadjC : (fderiv ℝ P.toConic.conC (toJoint xStar θ)).adjoint lamStar =
        toJoint ((euclToFin 2).symm ![|θ.ofLp 0|, 0]) (0 : Eucl 1) := by
      rw [clarkeFailStepNLP_adjoint_conC]; simp [lamStar]
    rw [ParamConicProgram.mem_asmOutputSet_iff]
    refine ⟨xStar, lamStar, ?_, ?_⟩
    · rw [ParamConicProgram.mem_primalDualSol_iff, ParamConicProgram.mem_multMap_iff]
      refine ⟨hx_sol, hlam_pol, hcomp, ?_⟩
      refine Set.mem_add.mpr ⟨(gradient P.objF (toJoint xStar θ)).fst,
        subset_convexHull ℝ _ (mem_partialField_iff.mpr ⟨_, Set.mem_singleton _⟩),
        (partialFDerivX P.toConic.conC xStar θ).adjoint lamStar, Set.mem_singleton _, ?_⟩
      rw [hgradF, toJoint_fst]
      have hpx : (partialFDerivX P.toConic.conC xStar θ).adjoint lamStar =
          (euclToFin 2).symm ![|θ.ofLp 0|, 0] := by
        have h := congrArg (fun z : JointSpace 2 1 ↦ z.fst) hadjC
        rw [fderiv_adjoint_eq_toJoint (hC_cd.differentiable one_ne_zero _), toJoint_fst,
          toJoint_fst] at h
        exact h
      rw [hpx]
      ext i; fin_cases i <;> simp
    · simp only [clarkeFailASM, hθ0, ite_false]
      refine Set.mem_add.mpr ⟨gradient P.objF (toJoint xStar θ),
        subset_convexHull ℝ _ (Set.mem_singleton _),
        (fderiv ℝ P.toConic.conC (toJoint xStar θ)).adjoint lamStar, Set.mem_singleton _, ?_⟩
      rw [hgradF, hadjC, ← toJoint_add]
      congr 1 <;> ext i <;> fin_cases i <;> simp

private lemma exists_seq_hitting_zero (r : ℝ) (hr : 0 < r) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) :
    let u : ℕ → ℝ → ℝ := fun k s ↦ Nat.rec r (fun j prev ↦ prev - s * α j * (prev + 1)) k
    ∀ N : ℕ, 1 ≤ N → ∃ sSeq : ℕ → ℝ,
      (∀ m, 1 ≤ m → m ≤ N → 0 < sSeq m ∧ u m (sSeq m) = 0 ∧
        (∀ k < m, ∀ s ∈ Set.Ico (0 : ℝ) (sSeq m), 0 < u k s) ∧
        (∀ s ∈ Set.Ico (0 : ℝ) (sSeq m), 0 < u m s)) ∧
      (∀ m, 2 ≤ m → m ≤ N → sSeq m < sSeq (m - 1)) := by
  intro u N hN
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hN with h0 | hgt
    · have hn0 : n = 0 := by omega
      subst hn0
      let s₁ : ℝ := r / (α 0 * (r + 1))
      refine ⟨fun _ ↦ s₁, fun m hm1 hm2 ↦ ?_, fun m hm2 hm1 ↦ by omega⟩
      have hm_eq : m = 1 := by omega
      subst hm_eq
      have hden_pos : 0 < α 0 * (r + 1) := mul_pos (hα 0) (by linarith)
      have hs₁_pos : 0 < s₁ := div_pos hr hden_pos
      have heq1 : s₁ * α 0 * (r + 1) = r := by
        dsimp only [s₁]
        rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
      refine ⟨hs₁_pos, ?_, fun k hk s hs ↦ ?_, fun s hs ↦ ?_⟩
      · change r - s₁ * α 0 * (r + 1) = 0
        rw [heq1, sub_self]
      · have hk0 : k = 0 := by omega
        subst hk0
        exact hr
      · change 0 < r - s * α 0 * (r + 1)
        have hlt : s * α 0 * (r + 1) < s₁ * α 0 * (r + 1) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hs.2 (hα 0)) (by linarith)
        linarith
    · obtain ⟨sPrev, hsPrev, hsMono⟩ := ih (by omega)
      have hu_cont : ∀ k : ℕ, Continuous (u k) := fun k ↦ by
        induction k with
        | zero => exact continuous_const
        | succ j ihj =>
          exact ihj.sub ((continuous_id.mul continuous_const).mul (ihj.add continuous_const))
      have hu_zero : ∀ k : ℕ, u k 0 = r := fun k ↦ by
        induction k with
        | zero => rfl
        | succ j ihj => change u j 0 - 0 * α j * (u j 0 + 1) = r; simp [ihj]
      obtain ⟨hs_n_pos, hu_n_zero, hs_prev_pos, hu_n_pos⟩ := hsPrev n (by omega) le_rfl
      have hu_succ_neg : u (n + 1) (sPrev n) < 0 := by
        change u n (sPrev n) - sPrev n * α n * (u n (sPrev n) + 1) < 0
        rw [hu_n_zero, zero_add, zero_sub, mul_one]
        exact neg_lt_zero.mpr (mul_pos hs_n_pos (hα n))
      let E : Set ℝ := {s ∈ Set.Icc 0 (sPrev n) | u (n + 1) s ≤ 0}
      have hE_ne : E.Nonempty := ⟨sPrev n, ⟨hs_n_pos.le, le_rfl⟩, hu_succ_neg.le⟩
      have hE_cl : IsClosed E :=
        isClosed_Icc.inter (isClosed_le (hu_cont (n + 1)) continuous_const)
      have hE_bdd : BddBelow E := ⟨0, fun _ h ↦ h.1.1⟩
      let sNext : ℝ := sInf E
      have hsNext_mem : sNext ∈ E := hE_cl.csInf_mem hE_ne hE_bdd
      have hsNext_pos : 0 < sNext := by
        refine lt_of_le_of_ne hsNext_mem.1.1 ?_
        intro h0
        have hval := hsNext_mem.2
        rw [← h0, hu_zero (n + 1)] at hval
        linarith
      have hsNext_lt : sNext < sPrev n := by
        refine lt_of_le_of_ne hsNext_mem.1.2 ?_
        intro heq
        have hu_pos_nhds : ∀ᶠ s in 𝓝 (sPrev n), u (n + 1) s < 0 :=
          (hu_cont (n + 1)).continuousAt.eventually (gt_mem_nhds hu_succ_neg)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu_pos_nhds
        let s' := max 0 (sPrev n - δ / 2)
        have hs'_lt : s' < sPrev n := max_lt hs_n_pos (by linarith)
        have hs'_mem : s' ∈ E := ⟨⟨le_max_left _ _, hs'_lt.le⟩, (hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> [linarith [le_max_right 0 (sPrev n - δ / 2)];
            linarith [hs'_lt]])).le⟩
        have hle := csInf_le hE_bdd hs'_mem
        linarith
      have huNext_zero : u (n + 1) sNext = 0 := by
        refine le_antisymm hsNext_mem.2 ?_
        by_contra hneg
        push Not at hneg
        have hnhds : ∀ᶠ s in 𝓝 sNext, u (n + 1) s < 0 :=
          (hu_cont (n + 1)).continuousAt.eventually (gt_mem_nhds hneg)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        let s' := max 0 (sNext - δ / 2)
        have hs'_lt : s' < sNext := max_lt hsNext_pos (by linarith)
        have hs'_mem : s' ∈ E := ⟨⟨le_max_left _ _, hs'_lt.le.trans hsNext_mem.1.2⟩,
          (hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> [linarith [le_max_right 0 (sNext - δ / 2)];
              linarith [hs'_lt]])).le⟩
        have hle := csInf_le hE_bdd hs'_mem
        linarith
      let sSeq : ℕ → ℝ := fun m ↦ if m = n + 1 then sNext else sPrev m
      refine ⟨sSeq, fun m hm1 hm2 ↦ ?_, fun m hm2 hm1 ↦ ?_⟩
      · by_cases hm : m = n + 1
        · subst hm
          simp only [sSeq, ↓reduceIte]
          refine ⟨hsNext_pos, huNext_zero, fun k hk s hs ↦ ?_, fun s hs ↦ ?_⟩
          · have hs' : s ∈ Set.Ico 0 (sPrev n) := ⟨hs.1, hs.2.trans hsNext_lt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
            · exact hs_prev_pos k hkn s hs'
            · exact hu_n_pos s hs'
          · by_contra hle
            push Not at hle
            have hsE : s ∈ E := ⟨⟨hs.1, (hs.2.trans hsNext_lt).le⟩, hle⟩
            have hle_s := csInf_le hE_bdd hsE
            linarith [hs.2]
        · simp only [sSeq, hm, ↓reduceIte]
          exact hsPrev m hm1 (by omega)
      · by_cases hm : m = n + 1
        · subst hm
          have hne : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n)
          simpa [sSeq, hne] using hsNext_lt
        · have hne1 : m - 1 ≠ n + 1 := by omega
          simpa [sSeq, hm, hne1] using hsMono m hm2 (by omega)

/-- **Formalization note 2 (Proposition 4.11, `paper.tex:931–939`)**: even with non-summable
diminishing step sizes `α_k = 1 / (k + 2)` (`¬ Summable α`) and under both
`SmoothStandingAssumptions` and `StandingAssumptions`, the ASM recursion can hit an artifact fixed
point `0 ∈ D_f(0) \ ∂^c f(0)` for every `θ₀ > 0` and infinitely many `s > 0`, refuting the
literal `0 ∈ ∂^c f(θ̄)` claim. -/
theorem not_smallStepMethod_clarke_all_but_finitely_many_s :
    let P := clarkeFailStepNLP
    let D_F : JointSpace 2 1 → Set (JointSpace 2 1) := fun z ↦ {gradient P.objF z}
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let ASM : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun θ ↦ if θ.ofLp 0 = 0 then 0 else EuclideanSpace.single 0 (θ.ofLp 0 + 1)
    let θSeq : EuclideanSpace ℝ (Fin 1) → ℝ → ℕ → EuclideanSpace ℝ (Fin 1) := fun θ₀ s ↦
      Nat.rec θ₀ (fun k prev ↦ prev - (s * α k) • ASM prev)
    SmoothStandingAssumptions P ∧
      StandingAssumptions P.toConic Real.semialgebraicOMinimalStructure D_F ∧
      (∀ θ, ASM θ ∈ P.toConic.asmOutputSet D_F θ) ∧
      (∀ k, 0 < α k) ∧ ¬ Summable α ∧ Tendsto α atTop (𝓝 0) ∧
      volume {θ₀ : EuclideanSpace ℝ (Fin 1) | 0 < θ₀.ofLp 0} ≠ 0 ∧
      (∀ θ₀ : EuclideanSpace ℝ (Fin 1), 0 < θ₀.ofLp 0 →
        {s : ℝ | 0 < s ∧ (∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C) ∧
          ∃ θBar : EuclideanSpace ℝ (Fin 1), MapClusterPt θBar atTop (θSeq θ₀ s) ∧
            (0 : EuclideanSpace ℝ (Fin 1)) ∉
              VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun θBar}.Infinite) ∧
      ¬ (∀ᵐ θ₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∃ S : Set ℝ, S.Finite ∧
        ∀ s > 0, s ∉ S → (∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C) →
          ∀ θBar : EuclideanSpace ℝ (Fin 1), MapClusterPt θBar atTop (θSeq θ₀ s) →
            (0 : EuclideanSpace ℝ (Fin 1)) ∈
              VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun θBar) := by
  intro P D_F α ASM θSeq
  obtain ⟨hsm, hst⟩ := clarkeFailStepNLP_standing
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by positivity
  have hα_div : ¬ Summable α := by
    have hrm := (ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ).shift 1
    simpa [α, add_assoc, one_add_one_eq_two] using hrm.not_summable
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, α]; push_cast; ring
  have hpos_meas : volume {θ₀ : Eucl 1 | 0 < θ₀.ofLp 0} ≠ 0 := by
    intro h0
    have hneg_zero : volume {θ₀ : Eucl 1 | θ₀.ofLp 0 < 0} = 0 := by
      have himg : {θ₀ : Eucl 1 | θ₀.ofLp 0 < 0} =
          LinearIsometryEquiv.neg ℝ (E := Eucl 1) ⁻¹' {θ₀ : Eucl 1 | 0 < θ₀.ofLp 0} := by
        ext θ; simp
      have hmeas : MeasurableSet {θ₀ : Eucl 1 | 0 < θ₀.ofLp 0} :=
        measurableSet_lt measurable_const (EuclideanSpace.proj 0).continuous.measurable
      rw [himg, (LinearIsometryEquiv.neg ℝ (E := Eucl 1)).measurePreserving.measure_preimage
        hmeas.nullMeasurableSet]
      exact h0
    have hzero_singleton : volume ({0} : Set (Eucl 1)) = 0 := by simp
    have huniv : (Set.univ : Set (Eucl 1)) =
        {θ₀ : Eucl 1 | 0 < θ₀.ofLp 0} ∪ ({0} ∪ {θ₀ : Eucl 1 | θ₀.ofLp 0 < 0}) := by
      ext θ
      simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, true_iff]
      rcases lt_trichotomy (θ.ofLp 0) 0 with hlt | heq | hgt
      · exact Or.inr (Or.inr hlt)
      · exact Or.inr (Or.inl (eucl1_ext heq))
      · exact Or.inl hgt
    have htot : (volume : Measure (Eucl 1)) Set.univ = 0 := by
      rw [huniv]
      exact nonpos_iff_eq_zero.mp <|
        (measure_union_le _ _).trans (by
          rw [h0, zero_add]
          exact (measure_union_le _ _).trans (by rw [hzero_singleton, hneg_zero]; simp))
    have hball_pos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Eucl 1) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hball_le : volume (Metric.ball (0 : Eucl 1) 1) ≤ (volume : Measure (Eucl 1)) Set.univ :=
      measure_mono (Set.subset_univ _)
    exact hball_pos.ne' (nonpos_iff_eq_zero.mp (hball_le.trans_eq htot))
  have hnot_clarke_zero :
      (0 : Eucl 1) ∉ VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun 0 := by
    have hval_eq : P.toConic.valueFun = fun θ : Eucl 1 ↦ (θ.ofLp 0 + 1) ^ 2 / 2 := by
      ext θ; rw [ParamNLP.toConic_valueFun, clarkeFailStepNLP_valueFun]
    rw [hval_eq]
    have hstrict : HasStrictFDerivAt (fun θ : Eucl 1 ↦ (θ.ofLp 0 + 1) ^ 2 / 2)
        (InnerProductSpace.toDual ℝ (Eucl 1) (EuclideanSpace.single 0 1)) (0 : Eucl 1) := by
      let l0 : Eucl 1 →L[ℝ] ℝ :=
        InnerProductSpace.toDual ℝ (Eucl 1) (EuclideanSpace.single 0 (1 : ℝ))
      have hl0 : ∀ θ : Eucl 1, l0 θ = θ.ofLp 0 := fun θ ↦ by
        simp [l0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      have hcd : ContDiff ℝ 1 (fun θ : Eucl 1 ↦ (θ.ofLp 0 + 1) ^ 2 / 2) := by
        have h1 : (fun θ : Eucl 1 ↦ (l0 θ + 1) ^ 2 / 2) =
            fun θ : Eucl 1 ↦ (θ.ofLp 0 + 1) ^ 2 / 2 := by
          ext θ; simp [hl0]
        rw [← h1]
        exact ((l0.contDiff.add contDiff_const).pow 2).div_const 2
      have hd1 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2 / 2) 1 (l0 0) := by
        have h0 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 (l0 (0 : Eucl 1)) :=
          HasDerivAt.add_const (1 : ℝ) (hasDerivAt_id (l0 (0 : Eucl 1)))
        simpa [hl0] using (h0.pow 2).div_const 2
      have hfd : HasFDerivAt (fun θ : Eucl 1 ↦ (θ.ofLp 0 + 1) ^ 2 / 2)
          (InnerProductSpace.toDual ℝ (Eucl 1) (EuclideanSpace.single 0 1)) (0 : Eucl 1) := by
        have hc := hd1.comp_hasFDerivAt (0 : Eucl 1) l0.hasFDerivAt
        have hfun : (fun t : ℝ ↦ (t + 1) ^ 2 / 2) ∘ l0 =
            fun θ : Eucl 1 ↦ (θ.ofLp 0 + 1) ^ 2 / 2 := by
          ext θ; simp [hl0]
        rw [hfun, one_smul] at hc
        exact hc
      exact hfd.fderiv ▸ hcd.hasStrictFDerivAt one_ne_zero
    rw [hstrict.clarkeGradSubdiff_eq_singleton, Set.mem_singleton_iff]
    intro h0
    have hc := congrArg (fun w : Eucl 1 ↦ w.ofLp 0) h0
    simp at hc
  have hinf : ∀ θ₀ : Eucl 1, 0 < θ₀.ofLp 0 →
      {s : ℝ | 0 < s ∧ (∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C) ∧
        ∃ θBar : Eucl 1, MapClusterPt θBar atTop (θSeq θ₀ s) ∧
          (0 : Eucl 1) ∉ VariationalAnalysis.clarkeGradSubdiff
            P.toConic.valueFun θBar}.Infinite := by
    intro θ₀ hθ₀_pos hfin
    let n := hfin.toFinset.card
    obtain ⟨sSeq, hsSeq, hsMono⟩ :=
      exists_seq_hitting_zero (θ₀.ofLp 0) hθ₀_pos α hα_pos (n + 1) (Nat.le_add_left 1 n)
    have hlt_all : ∀ {a b : ℕ}, 1 ≤ a → a < b → b ≤ n + 1 → sSeq b < sSeq a := by
      intro a b ha hab hb
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
      induction d with
      | zero => exact hsMono (a + 1) (by omega) hb
      | succ d ihd =>
        have h1 : sSeq (a + d + 1 + 1) < sSeq (a + d + 1) :=
          hsMono (a + d + 1 + 1) (by omega) hb
        have h2 : sSeq (a + d + 1) < sSeq a := ihd (by omega) (by omega)
        exact h1.trans h2
    let S_n : Finset ℝ := (Finset.Icc 1 (n + 1)).image sSeq
    have hS_sub : (S_n : Set ℝ) ⊆ {s : ℝ | 0 < s ∧ (∃ C : ℝ, ∀ k, ‖θSeq θ₀ s k‖ ≤ C) ∧
        ∃ θBar : Eucl 1, MapClusterPt θBar atTop (θSeq θ₀ s) ∧
          (0 : Eucl 1) ∉ VariationalAnalysis.clarkeGradSubdiff P.toConic.valueFun θBar} := by
      intro s hs
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      obtain ⟨hs_pos, hu_zero, _, _⟩ := hsSeq m hm1 hm2
      let u : ℕ → ℝ → ℝ := fun k t ↦
        Nat.rec (θ₀.ofLp 0) (fun j prev ↦ prev - t * α j * (prev + 1)) k
      have htraj : ∀ k ≤ m, θSeq θ₀ (sSeq m) k =
          EuclideanSpace.single 0 (u k (sSeq m)) := by
        intro k hk
        induction k with
        | zero => exact eucl1_ext (by simp [θSeq, u])
        | succ j ihj =>
          have hj_pos : 0 < u j (sSeq m) := by
            by_cases hj0 : j = 0
            · subst hj0; exact hθ₀_pos
            · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
              have hjlt : sSeq m < sSeq j := hlt_all hj1 (by omega) hm2
              exact (hsSeq j hj1 (by omega)).2.2.2 (sSeq m) ⟨hs_pos.le, hjlt⟩
          change θSeq θ₀ (sSeq m) j -
              (sSeq m * α j) • ASM (θSeq θ₀ (sSeq m) j) =
            EuclideanSpace.single 0 (u (j + 1) (sSeq m))
          rw [ihj (by omega)]
          have hne : (EuclideanSpace.single (0 : Fin 1) (u j (sSeq m))).ofLp 0 ≠ 0 := by
            simpa using hj_pos.ne'
          rw [show ASM = clarkeFailASM from rfl]
          simp only [clarkeFailASM, hne, ite_false]
          apply eucl1_ext
          simp [u]
      have hzero_all : ∀ k ≥ m, θSeq θ₀ (sSeq m) k = 0 := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero =>
          rw [add_zero, htraj m le_rfl]
          dsimp only [u]; dsimp only at hu_zero; rw [hu_zero]; simp
        | succ j ihj =>
          change θSeq θ₀ (sSeq m) (m + j) -
            (sSeq m * α (m + j)) • ASM (θSeq θ₀ (sSeq m) (m + j)) = 0
          rw [ihj (Nat.le_add_right m j), show ASM = clarkeFailASM from rfl]
          simp only [clarkeFailASM, PiLp.zero_apply, ↓reduceIte, smul_zero, sub_zero]
      have hbdd : ∃ C : ℝ, ∀ k, ‖θSeq θ₀ (sSeq m) k‖ ≤ C := by
        let M := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
          (fun k ↦ ‖θSeq θ₀ (sSeq m) k‖)
        refine ⟨max 0 M, fun k ↦ ?_⟩
        by_cases hk : k ≤ m
        · exact (Finset.le_sup' (fun k ↦ ‖θSeq θ₀ (sSeq m) k‖)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
        · rw [hzero_all k (by omega), norm_zero]; exact le_max_left _ _
      have hlim : Tendsto (θSeq θ₀ (sSeq m)) atTop (𝓝 0) :=
        tendsto_atTop_of_eventually_const hzero_all
      exact ⟨hs_pos, hbdd, 0, hlim.mapClusterPt, hnot_clarke_zero⟩
    have hS_card : S_n.card = n + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb heq
        obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
        obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact absurd heq (hlt_all ha1 hab hb2).ne'
        · rfl
        · exact absurd heq (hlt_all hb1 hba ha2).ne
    have hle_card : S_n.card ≤ hfin.toFinset.card :=
      Finset.card_le_card fun s hs ↦ hfin.mem_toFinset.mpr (hS_sub hs)
    omega
  refine ⟨hsm, hst, fun θ ↦ clarkeFailASM_mem θ, hα_pos, hα_div, hα_lim, hpos_meas, hinf, ?_⟩
  intro hae
  have hnull : volume {θ₀ : Eucl 1 | 0 < θ₀.ofLp 0} = 0 := by
    refine measure_mono_null (fun θ₀ hpos ↦ ?_) (ae_iff.mp hae)
    intro hbad
    obtain ⟨S, hS_fin, hS⟩ := hbad
    have hinf_diff := (hinf θ₀ hpos).sdiff hS_fin
    obtain ⟨s, ⟨hs_pos, hbdd, θBar, hcl, hnot⟩, hs_notS⟩ := hinf_diff.nonempty
    exact hnot (hS s hs_pos hs_notS hbdd θBar hcl)
  exact hpos_meas hnull

end ClarkeStepErratum

end Papers.arxiv_2603_26503
