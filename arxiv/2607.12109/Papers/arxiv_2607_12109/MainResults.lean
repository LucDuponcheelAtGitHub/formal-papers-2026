module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Upadhyay, Siddhartha Ganguly,
   Debasish Chatterjee, "Exact Solutions to a Class of Constrained Optimal Control Problems via
   Lossless Convexification for Digital Control", arXiv:2607.12109v1,
   https://arxiv.org/abs/2607.12109, DOI: https://doi.org/10.1016/j.automatica.2026.113169.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalStability.ConvexSampling
public import Papers.arxiv_2607_12109.BasisEndpointRepair
public import Papers.arxiv_2607_12109.CSIPFormulation
public import Papers.arxiv_2607_12109.LosslessFeedback
public import Papers.arxiv_2607_12109.LosslessRecovery
public import Papers.arxiv_2607_12109.LosslessUnified
public import Papers.arxiv_2607_12109.LosslessWitnesses
public import Papers.arxiv_2607_12109.ProblemSetup

/-!
# Main Results for Lossless Convexification and Exact CSIP Optimal Control

Formalizes the four main theorems of `Problem_Setup.tex` and `main_results.tex`
(`arXiv:2607.12109v1`):

1. **Repaired Theorem 2.2 (Lossless Convexification)** (proved in `LosslessRecovery.lean`,
   `LosslessUnified.lean`, `LosslessFeedback.lean`, and `LosslessWitnesses.lean`, and re-exported
   here):
   - **Derived Pontryagin Maximum Principle & unified `IsRelaxedOptimal` recovery**:
     `pontryagin_necessary_of_isRelaxedOptimal` derives Pontryagin multipliers `(p₀ ≥ 0, ν)`,
     variational inequality, `G`-coset Hamiltonian minimization, and switching-zero condition
     directly from `P.IsRelaxedOptimal`; `lossless_convexification_of_friend_isRelaxedOptimal` and
     `isOptimalControl_paramControlFun_of_friend_transversality` unify proper `stateSubspace ≠ ⊤`,
     nontrivial `rF ≠ 0` (`cF = 0` included), general `C`, `kappa`, `c`, and `cF`, witnessed by
     `mainResults_lossless_pontryagin_derived_witness_fin_two`.
   - **Feedback-friend (`F ≠ 0`) recovery**: `feedback_invariance_and_reachable_of_friend`,
     `stateSubspace_orthogonal_adjoint_of_switching_zero`,
     `lossless_convexification_of_feedback_friend_transversality`, and
     `isOptimalControl_paramControlFun_of_feedback_friend_transversality` handle nonzero state
     feedback friends `F ≠ 0` with `stateSubspace ≠ ⊤`, `rF ≠ 0`, `C ≠ 0`, and nonlinear `c`
     by deriving switching nonvanishing from the state-constrained adjoint ODE
     `-p'(t) = P.Aᵀ *ᵥ p t + μ t` (`μ t ∈ P.stateSubspace^⊥`), transversality, and full-control
     Hamiltonian minimization on `Ω̂`, witnessed by
     `mainResults_lossless_feedback_friend_witness_fin_three`.
   - **Specialized forms**: `lossless_convexification_of_friend`,
     `isOptimalControl_paramControlFun_of_friend`, `mainResults_lossless_friend_witness_fin_two`,
     `lossless_convexification_of_controllable`,
     `isOptimalControl_paramControlFun_of_isRelaxedOptimal`, `mainResults_lossless_witness_fin_two`,
     `lossless_convexification_of_pontryagin_transversality`, and
     `mainResults_lossless_pontryagin_witness_fin_two`.
2. **Theorem 3.1 (CSIP Compactness, Convexity, and Attainment)**: the parameterized CSIP feasible
   set `P.csipFeasSet x0 N` is compact and convex and attains `P.csipOptimalValue x0 N`.
3. **Theorem 3.2 (Finite-Sample CSIP Extraction)**: unconditional infeasibility detection,
   unconditional lower semicontinuity, and unconditional exact finite-sample value recovery for
   linear-subspace constraints using `du * N + N` sample points, together with continuity under
   `P.HasStrictSlater` and a generalization to closed convex path constraints `X` with Slater
   feasibility.
4. **Theorem 3.5 (Tikhonov-Regularized Optimizer Extraction)**: unique attainment of regularized
   CSIP minima, unconditional exact value recovery, convergence of finite-sample regularized
   minimizers as `ε → 0⁺` without near-monotonicity of `P.c` or strict Slater assumptions,
   canonical quadratic specialization, and strict-Slater / convex-Slater continuity of the
   regularized sampled value.

## Main declarations

- `Papers.arxiv_2607_12109.finite_zeros_friend_adjoint_switching`,
  `Papers.arxiv_2607_12109.IsFriendControlSlackPair`,
  `Papers.arxiv_2607_12109.pontryagin_necessary_of_isRelaxedOptimal`,
  `Papers.arxiv_2607_12109.saturation_of_coset_min`,
  `Papers.arxiv_2607_12109.modify_finite_coset_feasible`,
  `Papers.arxiv_2607_12109.lossless_convexification_of_friend_isRelaxedOptimal`,
  `Papers.arxiv_2607_12109.isOptimalControl_paramControlFun_of_friend_transversality`,
  `Papers.arxiv_2607_12109.mainResults_lossless_pontryagin_derived_witness_fin_two`.
- `Papers.arxiv_2607_12109.feedback_invariance_and_reachable_of_friend`,
  `Papers.arxiv_2607_12109.finite_zeros_analytic_switching`,
  `Papers.arxiv_2607_12109.stateSubspace_orthogonal_adjoint_of_switching_zero`,
  `Papers.arxiv_2607_12109.lossless_convexification_of_feedback_friend_transversality`,
  `Papers.arxiv_2607_12109.isOptimalControl_paramControlFun_of_feedback_friend_transversality`,
  `Papers.arxiv_2607_12109.mainResults_lossless_feedback_friend_witness_fin_three`.
- `Papers.arxiv_2607_12109.lossless_convexification_of_friend`,
  `Papers.arxiv_2607_12109.isOptimalControl_paramControlFun_of_friend`,
  `Papers.arxiv_2607_12109.mainResults_lossless_friend_witness_fin_two`,
  `Papers.arxiv_2607_12109.lossless_convexification_of_controllable`,
  `Papers.arxiv_2607_12109.isOptimalControl_paramControlFun_of_isRelaxedOptimal`,
  `Papers.arxiv_2607_12109.mainResults_lossless_witness_fin_two`,
  `Papers.arxiv_2607_12109.lossless_convexification_of_pontryagin_transversality`,
  `Papers.arxiv_2607_12109.mainResults_lossless_pontryagin_witness_fin_two`.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.terminalParamFeasSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.terminalParamFeasSet_def`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.mem_terminalParamFeasSet_iff`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.csipFeasSet_eq_fullFeasSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.sampledCsipFeasSet_eq_sampledFeasSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.csipOptimalValue_eq_fullValue`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.sampledValueFn_eq_sampledValue`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.regCsipOptimalValue_eq_fullValue`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.regSampledValueFn_eq_sampledValue`.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.csipFeasSet_isCompact`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.csipFeasSet_convex`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.exists_isMinOn_csipFeasSet`.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.exists_empty_sampledCsipFeasSet_of_empty_csipFeasSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.lowerSemicontinuousOn_sampledValueFn`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.exists_isMaxOn_sampledValueFn_eq_csipOptimalValue`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.continuousOn_sampledValueFn_of_strictSlater`,
  `Papers.arxiv_2607_12109.continuousOn_sampledValue_of_convex_slater`,
  `Papers.arxiv_2607_12109.exists_isMaxOn_sampledValue_of_convex_slater`.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.existsUnique_regCsipMin`,
  `AnnularLinearOCP.exists_isMaxOn_regSampledValueFn_eq_regCsipOptimalValue`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.tendsto_regCsipMinimizer`,
  `Papers.arxiv_2607_12109.tendsto_regCsipMinimizer_canonical`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.continuousOn_regSampledValueFn_of_strictSlater`,
  `Papers.arxiv_2607_12109.continuousOn_regSampledValue_of_convex_slater`.

## Source correspondence

Anchored to `arXiv:2607.12109v1`:
- `Problem_Setup.tex`: Assumption 2.1, Theorem 2.2.
- `main_results.tex`: Theorem 3.1, Theorem 3.2, Theorem 3.5.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_12109

/-! ### 2. CSIP Bridge Lemmas and Theorem 2: Compactness, Convexity, and Attainment -/

section TheoremTwo

variable {dx du dr m : ℕ}

/-- Terminal-constrained admissible parameter set
`{w ∈ P.paramFeasSet N | P.rF (P.paramStateFun x0 N w.1 P.T) = 0}`. -/
@[expose]
def AnnularLinearOCP.terminalParamFeasSet (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) : Set (ParamSpace du N) :=
  { w ∈ P.paramFeasSet N | P.rF (P.paramStateFun x0 N w.1 P.T) = 0 }

theorem AnnularLinearOCP.terminalParamFeasSet_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) :
    P.terminalParamFeasSet x0 N =
      { w ∈ P.paramFeasSet N | P.rF (P.paramStateFun x0 N w.1 P.T) = 0 } := rfl

@[simp, grind =]
theorem AnnularLinearOCP.mem_terminalParamFeasSet_iff {P : AnnularLinearOCP dx du dr m}
    {x0 : EuclideanSpace ℝ (Fin dx)} {N : ℕ} {w : ParamSpace du N} :
    w ∈ P.terminalParamFeasSet x0 N ↔
      w ∈ P.paramFeasSet N ∧ P.rF (P.paramStateFun x0 N w.1 P.T) = 0 := Iff.rfl

private lemma continuous_terminalResidual {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    Continuous fun w : ParamSpace du N ↦ P.rF (P.paramStateFun x0 N w.1 P.T) :=
  ((P.rF.linear.continuous_of_finiteDimensional.comp
    (((P.continuous_paramStateFun x0 hP.T_pos hN (right_mem_Icc.mpr hP.T_pos.le)).comp
      continuous_fst).sub (continuous_const (y := (0 : EuclideanSpace ℝ (Fin dx)))))).add
      (continuous_const (y := P.rF 0))).congr fun w ↦ by
    change P.rF.linear (P.paramStateFun x0 N w.1 P.T - 0) + P.rF 0 =
      P.rF (P.paramStateFun x0 N w.1 P.T)
    rw [← vsub_eq_sub, P.rF.linear_apply_vsub, vsub_eq_sub, sub_add_cancel]

private lemma isCompact_terminalParamFeasSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    IsCompact (P.terminalParamFeasSet x0 N) := by
  rw [show P.terminalParamFeasSet x0 N = P.paramFeasSet N ∩
      (fun w : ParamSpace du N ↦ P.rF (P.paramStateFun x0 N w.1 P.T)) ⁻¹' {0} by ext w; simp]
  exact (P.isCompact_paramFeasSet hP N).inter_right
    (isClosed_singleton.preimage (continuous_terminalResidual hP x0 hN))

private lemma paramStateFun_affine_combo (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hT : 0 < P.T) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc 0 P.T) (u v : ParamSpace du N) {a b : ℝ} (hab : a + b = 1) :
    P.paramStateFun x0 N (a • u + b • v).1 t =
      a • P.paramStateFun x0 N u.1 t + b • P.paramStateFun x0 N v.1 t := by
  have hb_eq : b = 1 - a := by linarith
  have hline : (a • u + b • v).1 = AffineMap.lineMap v.1 u.1 a := by
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, AffineMap.lineMap_apply_module, hb_eq, add_comm]
  change P.paramStateAffineMap x0 hT hN t ht (a • u + b • v).1 =
    a • P.paramStateAffineMap x0 hT hN t ht u.1 + b • P.paramStateAffineMap x0 hT hN t ht v.1
  rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hb_eq]; abel

private lemma convex_terminalParamFeasSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    Convex ℝ (P.terminalParamFeasSet x0 N) := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
  rw [AnnularLinearOCP.mem_terminalParamFeasSet_iff] at hw₁ hw₂ ⊢
  refine ⟨P.convex_paramFeasSet hP N hw₁.1 hw₂.1 ha hb hab, ?_⟩
  let A_aff := P.rF.comp (P.paramStateAffineMap x0 hP.T_pos hN P.T (right_mem_Icc.mpr hP.T_pos.le))
  have hb_eq : b = 1 - a := by linarith
  have hline : (a • w₁ + b • w₂).1 = AffineMap.lineMap w₂.1 w₁.1 a := by
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, AffineMap.lineMap_apply_module, hb_eq, add_comm]
  change A_aff (a • w₁ + b • w₂).1 = 0
  rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  change (1 - a) • P.rF (P.paramStateFun x0 N w₂.1 P.T) +
    a • P.rF (P.paramStateFun x0 N w₁.1 P.T) = 0
  rw [hw₁.2, hw₂.2, smul_zero, smul_zero, add_zero]

/-- Bridge identifying `P.csipFeasSet x0 N` with `VariationalAnalysis.fullFeasSet` factored
through `ContinuousLinearMap.fst`. -/
theorem AnnularLinearOCP.csipFeasSet_eq_fullFeasSet (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) :
    P.csipFeasSet x0 N =
      VariationalAnalysis.fullFeasSet (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx)))
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        (Icc 0 P.T) := by
  ext w; simp only [AnnularLinearOCP.mem_csipFeasSet_iff, VariationalAnalysis.mem_fullFeasSet_iff,
    AnnularLinearOCP.mem_terminalParamFeasSet_iff, ContinuousLinearMap.coe_fst',
    SetLike.mem_coe]; tauto

/-- Bridge identifying `P.sampledCsipFeasSet x0 N Tseq` with
`VariationalAnalysis.sampledFeasSet` factored through `ContinuousLinearMap.fst`. -/
theorem AnnularLinearOCP.sampledCsipFeasSet_eq_sampledFeasSet (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (Tseq : Fin (du * N + N) → ℝ) :
    P.sampledCsipFeasSet x0 N Tseq =
      VariationalAnalysis.sampledFeasSet (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx)))
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        Tseq := by
  ext w; simp only [AnnularLinearOCP.mem_sampledCsipFeasSet_iff,
    VariationalAnalysis.mem_sampledFeasSet_iff, AnnularLinearOCP.mem_terminalParamFeasSet_iff,
    ContinuousLinearMap.coe_fst', SetLike.mem_coe]; tauto

/-- Bridge identifying `P.csipOptimalValue x0 N` with `VariationalAnalysis.fullValue`. -/
theorem AnnularLinearOCP.csipOptimalValue_eq_fullValue (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) :
    P.csipOptimalValue x0 N =
      VariationalAnalysis.fullValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        (Icc 0 P.T) := by
  rw [AnnularLinearOCP.csipOptimalValue_def, VariationalAnalysis.fullValue_def,
    P.csipFeasSet_eq_fullFeasSet]

/-- Bridge identifying `P.sampledValueFn x0 N Tseq` with `VariationalAnalysis.sampledValue`. -/
theorem AnnularLinearOCP.sampledValueFn_eq_sampledValue (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (Tseq : Fin (du * N + N) → ℝ) :
    P.sampledValueFn x0 N Tseq =
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        Tseq := by
  rw [AnnularLinearOCP.sampledValueFn_def, VariationalAnalysis.sampledValue_def,
    P.sampledCsipFeasSet_eq_sampledFeasSet]

/-- Bridge identifying `P.regCsipOptimalValue x0 N η ε` with `VariationalAnalysis.fullValue`. -/
theorem AnnularLinearOCP.regCsipOptimalValue_eq_fullValue (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (η : ParamSpace du N → ℝ) (ε : ℝ) :
    P.regCsipOptimalValue x0 N η ε =
      VariationalAnalysis.fullValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.regParamObjective x0 N η ε)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        (Icc 0 P.T) := by
  rw [AnnularLinearOCP.regCsipOptimalValue_def, VariationalAnalysis.fullValue_def,
    P.csipFeasSet_eq_fullFeasSet]

/-- Bridge identifying `P.regSampledValueFn x0 N η ε Tseq` with
`VariationalAnalysis.sampledValue`. -/
theorem AnnularLinearOCP.regSampledValueFn_eq_sampledValue (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (η : ParamSpace du N → ℝ) (ε : ℝ)
    (Tseq : Fin (du * N + N) → ℝ) :
    P.regSampledValueFn x0 N η ε Tseq =
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.regParamObjective x0 N η ε)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        Tseq := by
  rw [AnnularLinearOCP.regSampledValueFn_def, VariationalAnalysis.sampledValue_def,
    P.sampledCsipFeasSet_eq_sampledFeasSet]

/-- **Theorem 2(a) (`lemm:feas:conv:comp`, compactness):** under `P.IsRegular` and `0 < N`, the
CSIP feasible set `P.csipFeasSet x0 N` is compact. -/
theorem AnnularLinearOCP.csipFeasSet_isCompact {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    IsCompact (P.csipFeasSet x0 N) := by
  rw [P.csipFeasSet_eq_fullFeasSet]
  exact VariationalAnalysis.fullFeasSet_isCompact (isCompact_terminalParamFeasSet hP x0 hN)
    (Submodule.isClosed_of_finiteDimensional P.stateSubspace) fun t ht ↦
      ((P.continuous_paramStateFun x0 hP.T_pos hN ht).comp continuous_fst).continuousOn

/-- **Theorem 2(b) (`lemm:feas:conv:comp`, convexity):** under `P.IsRegular` and `0 < N`, the
CSIP feasible set `P.csipFeasSet x0 N` is convex. -/
theorem AnnularLinearOCP.csipFeasSet_convex {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    Convex ℝ (P.csipFeasSet x0 N) := by
  rw [P.csipFeasSet_eq_fullFeasSet]
  exact VariationalAnalysis.fullFeasSet_convex (convex_terminalParamFeasSet hP x0 hN)
    P.stateSubspace.convex fun _ ht u _ v _ _ _ _ _ hab ↦
      paramStateFun_affine_combo P x0 hP.T_pos hN ht u v hab

/-- **Theorem 2(c) (`lemm:feas:conv:comp`, attainment):** under `P.IsRegular` and `0 < N`, when
`P.csipFeasSet x0 N` is nonempty, `P.paramObjective x0 N` attains `P.csipOptimalValue x0 N` on
`P.csipFeasSet x0 N`. -/
theorem AnnularLinearOCP.exists_isMinOn_csipFeasSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) :
    ∃ w ∈ P.csipFeasSet x0 N, IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w ∧
      P.paramObjective x0 N w = P.csipOptimalValue x0 N := by
  obtain ⟨w, hw_mem, hw_min⟩ := (P.csipFeasSet_isCompact hP x0 hN).exists_isMinOn hne
    ((P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1)
  refine ⟨w, hw_mem, hw_min, ?_⟩
  rw [P.csipOptimalValue_eq_fullValue]; rw [P.csipFeasSet_eq_fullFeasSet] at hw_mem hw_min
  exact (VariationalAnalysis.fullValue_eq_of_isMinOn hw_mem hw_min).symm

end TheoremTwo

/-! ### 3. Theorem 3: Finite-Sample CSIP Extraction -/

section TheoremThree

variable {dx du dr m : ℕ}

private lemma finrank_controlParam (du N : ℕ) :
    Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin du)) = du * N := by
  rw [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma isClosed_and_convex_paramState_mem {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    {X : Set (EuclideanSpace ℝ (Fin dx))} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    IsClosed { α : Fin N → EuclideanSpace ℝ (Fin du) | P.paramStateFun x0 N α t ∈ X } ∧
      Convex ℝ { α : Fin N → EuclideanSpace ℝ (Fin du) | P.paramStateFun x0 N α t ∈ X } := by
  refine ⟨hX_closed.preimage (P.continuous_paramStateFun x0 hP.T_pos hN ht), ?_⟩
  intro α₁ hα₁ α₂ hα₂ a b ha hb hab
  let A_aff := P.paramStateAffineMap x0 hP.T_pos hN t ht
  have hb_eq : b = 1 - a := by linarith
  have hline : a • α₁ + b • α₂ = AffineMap.lineMap α₂ α₁ a := by
    rw [AffineMap.lineMap_apply_module, hb_eq, add_comm]
  change A_aff (a • α₁ + b • α₂) ∈ X
  rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ← hb_eq]
  exact hX_conv hα₂ hα₁ hb ha (by linarith)

private lemma continuousOn_uncurry_paramState_prod {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    ContinuousOn
      (Function.uncurry fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t)
      (Icc 0 P.T ×ˢ P.terminalParamFeasSet x0 N) :=
  ContinuousOn.comp
    (g := fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin du)) ↦ P.paramStateFun x0 N p.2 p.1)
    (f := fun p : ℝ × ParamSpace du N ↦ (p.1, p.2.1))
    (P.continuousOn_uncurry_paramStateFun x0 hP.T_pos hN)
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    (fun _ hp ↦ ⟨hp.1, mem_univ _⟩)

private lemma exists_isMaxOn_sampledValue_eq_csipValue_of_continuousOn
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) {J : ParamSpace du N → ℝ}
    (hJ : ContinuousOn J (P.paramFeasSet N)) :
    ∃ T_star ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      IsMaxOn
        (VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
          (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J
          (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
            (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t))
        (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) T_star ∧
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        T_star =
      VariationalAnalysis.fullValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        (Icc 0 P.T) := by
  classical
  let L : ParamSpace du N →ₗ[ℝ] (Fin N → EuclideanSpace ℝ (Fin du)) :=
    (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ)).toLinearMap
  let g₁ : ℝ → (Fin N → EuclideanSpace ℝ (Fin du)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin dx) :=
    fun t ↦ if ht : t ∈ Icc 0 P.T then P.paramStateAffineMap x0 hP.T_pos hN t ht
      else AffineMap.const ℝ _ 0
  have hg₁_eq : ∀ t ∈ Icc 0 P.T, ∀ w : ParamSpace du N,
      g₁ t (L w) = P.paramStateFun x0 N w.1 t := fun t ht w ↦ by
    dsimp only [g₁, L]; rw [dite_eq_left_of_eq_true (eq_true ht),
      AnnularLinearOCP.paramStateAffineMap_apply]; rfl
  have hfull_eq : VariationalAnalysis.fullFeasSet (P.terminalParamFeasSet x0 N)
      (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (fun t w ↦ g₁ t (L w)) (Icc 0 P.T) =
      P.csipFeasSet x0 N := by
    rw [P.csipFeasSet_eq_fullFeasSet]; ext w
    simp only [VariationalAnalysis.mem_fullFeasSet_iff, SetLike.mem_coe,
      ContinuousLinearMap.coe_fst']
    exact ⟨fun ⟨hw, hg⟩ ↦ ⟨hw, fun t ht ↦ by simpa [hg₁_eq t ht w] using hg t ht⟩,
      fun ⟨hw, hg⟩ ↦ ⟨hw, fun t ht ↦ by simpa [hg₁_eq t ht w] using hg t ht⟩⟩
  have hsamp_eq : ∀ T ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      VariationalAnalysis.sampledFeasSet (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (fun t w ↦ g₁ t (L w)) T =
      VariationalAnalysis.sampledFeasSet (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx)))
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t) T := by
    intro T hT; ext w
    simp only [VariationalAnalysis.mem_sampledFeasSet_iff, SetLike.mem_coe,
      ContinuousLinearMap.coe_fst']
    exact ⟨fun ⟨hw, hg⟩ ↦ ⟨hw, fun i ↦ by simpa [hg₁_eq (T i) (hT i (mem_univ i)) w] using hg i⟩,
      fun ⟨hw, hg⟩ ↦ ⟨hw, fun i ↦ by simpa [hg₁_eq (T i) (hT i (mem_univ i)) w] using hg i⟩⟩
  have hdim : Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin du)) ≤
      Fintype.card (Fin (du * N + N)) := by
    rw [finrank_controlParam, Fintype.card_fin]; exact Nat.le_add_right _ _
  have hS : (Icc 0 P.T).Nonempty := ⟨0, le_rfl, hP.T_pos.le⟩
  obtain ⟨T_star, hT_mem, hT_max, hT_eq⟩ :=
    VariationalAnalysis.exists_isMaxOn_sampledValue_eq_fullValue_of_submodule
      P.stateSubspace L g₁
      ((isCompact_terminalParamFeasSet hP x0 hN).bddBelow_image (hJ.mono fun _ hw ↦ hw.1))
      (by rwa [hfull_eq]) hS hdim
  refine ⟨T_star, hT_mem, fun T hT ↦ ?_, ?_⟩
  · have h1 := hT_max hT
    change VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J (fun t w ↦ g₁ t (L w)) T ≤
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J (fun t w ↦ g₁ t (L w)) T_star at h1
    rw [VariationalAnalysis.sampledValue_def, VariationalAnalysis.sampledValue_def,
      hsamp_eq T hT, hsamp_eq T_star hT_mem] at h1
    exact h1
  · simp only [VariationalAnalysis.sampledValue_def, VariationalAnalysis.fullValue_def,
      hsamp_eq T_star hT_mem, hfull_eq, P.csipFeasSet_eq_fullFeasSet] at hT_eq ⊢
    exact hT_eq

private lemma continuousOn_sampledValue_of_strictSlater_aux
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hslater : P.HasStrictSlater x0 N) {J : ParamSpace du N → ℝ}
    (hJ : ContinuousOn J (P.paramFeasSet N)) :
    ContinuousOn
      (VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t))
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) := by
  rw [AnnularLinearOCP.hasStrictSlater_def] at hslater
  rcases hslater with ⟨w₀, O, _, _, hO_int, hrF, hx, hk⟩
  exact VariationalAnalysis.continuousOn_sampledValue_of_slater
    (isCompact_terminalParamFeasSet hP x0 hN) (convex_terminalParamFeasSet hP x0 hN)
    (Submodule.isClosed_of_finiteDimensional P.stateSubspace) P.stateSubspace.convex
    (hJ.mono fun _ hw ↦ hw.1) (continuousOn_uncurry_paramState_prod hP x0 hN)
    (fun _ ht u _ v _ _ _ _ _ hab ↦ paramStateFun_affine_combo P x0 hP.T_pos hN ht u v hab)
    ⟨w₀, ⟨fun k ↦ ⟨⟨(hk k).1.le, (hk k).2.1.le⟩, fun j ↦ ((hk k).2.2.1 j).le,
      (hk k).2.2.2.le⟩, hrF⟩, fun t ht ↦ hO_int (hx t ht)⟩

/-- **Theorem 3 (Unconditional Infeasibility Detection):** if `P.csipFeasSet x0 N` is empty
(`P.IsRegular`, `0 < N`), then some `(du * N + N)`-point sample tuple already yields an empty
sampled feasible set `P.sampledCsipFeasSet x0 N Tseq = ∅`. -/
theorem AnnularLinearOCP.exists_empty_sampledCsipFeasSet_of_empty_csipFeasSet
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hempty : P.csipFeasSet x0 N = ∅) :
    ∃ Tseq ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      P.sampledCsipFeasSet x0 N Tseq = ∅ := by
  let L := ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ)
  have hdim : Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin du)) + 1 ≤
      Fintype.card (Fin (du * N + N)) := by
    rw [finrank_controlParam, Fintype.card_fin]; omega
  rw [P.csipFeasSet_eq_fullFeasSet] at hempty
  obtain ⟨Tseq, hT_mem, hT_emp⟩ :=
    VariationalAnalysis.exists_empty_sampledFeasSet_of_empty_fullFeasSet
      (g₁ := fun t α ↦ P.paramStateFun x0 N α t) (S := Icc 0 P.T) L
      (isCompact_terminalParamFeasSet hP x0 hN) (convex_terminalParamFeasSet hP x0 hN)
      ⟨0, le_rfl, hP.T_pos.le⟩ hdim
      (fun _ ht ↦ isClosed_and_convex_paramState_mem hP x0 hN
        (Submodule.isClosed_of_finiteDimensional P.stateSubspace) P.stateSubspace.convex ht)
      hempty
  exact ⟨Tseq, hT_mem, by rwa [P.sampledCsipFeasSet_eq_sampledFeasSet]⟩

/-- **Theorem 3 (Unconditional Lower Semicontinuity):** whenever `P.csipFeasSet x0 N` is nonempty
(`P.IsRegular`, `0 < N`), `P.sampledValueFn x0 N` is lower semicontinuous on
`(Icc 0 P.T) ^ (du * N + N)`. -/
theorem AnnularLinearOCP.lowerSemicontinuousOn_sampledValueFn
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) :
    LowerSemicontinuousOn (P.sampledValueFn x0 N)
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) := by
  rw [show P.sampledValueFn x0 N =
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t) from
      funext (P.sampledValueFn_eq_sampledValue x0 N)]
  refine VariationalAnalysis.lowerSemicontinuousOn_sampledValue
    (isCompact_terminalParamFeasSet hP x0 hN)
    (Submodule.isClosed_of_finiteDimensional P.stateSubspace)
    ((P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1)
    (continuousOn_uncurry_paramState_prod hP x0 hN) fun _ hT ↦ ?_
  have hsub := VariationalAnalysis.fullFeasSet_subset_sampledFeasSet
    (P := P.terminalParamFeasSet x0 N) (X := (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))))
    (g := fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
      (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t) hT
  rw [← P.csipFeasSet_eq_fullFeasSet] at hsub
  exact hne.mono hsub

/-- **Theorem 3(ii)-(iii) (`thm:sampling_thm`, unconditional subspace recovery):** without any
Slater hypothesis, whenever `P.IsRegular`, `0 < N`, and `(P.csipFeasSet x0 N).Nonempty`, there
exists a `(du * N + N)`-point maximizer `T_star` of `P.sampledValueFn x0 N` whose value equals
`P.csipOptimalValue x0 N`. -/
theorem AnnularLinearOCP.exists_isMaxOn_sampledValueFn_eq_csipOptimalValue
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) :
    ∃ T_star ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      IsMaxOn (P.sampledValueFn x0 N)
        (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) T_star ∧
      P.sampledValueFn x0 N T_star = P.csipOptimalValue x0 N := by
  obtain ⟨T_star, hT_mem, hT_max, hT_eq⟩ := exists_isMaxOn_sampledValue_eq_csipValue_of_continuousOn
    hP x0 hN hne (P.continuousOn_paramObjective hP x0 hN)
  exact ⟨T_star, hT_mem, fun _ hT ↦ by
    simpa only [← P.sampledValueFn_eq_sampledValue] using hT_max hT,
    by simpa only [← P.sampledValueFn_eq_sampledValue, ← P.csipOptimalValue_eq_fullValue] using
      hT_eq⟩

/-- **Theorem 3(i) (`thm:sampling_thm`, strict-Slater continuity):** under `P.IsRegular`,
`0 < N`, and `P.HasStrictSlater x0 N`, `P.sampledValueFn x0 N` is continuous on
`(Icc 0 P.T) ^ (du * N + N)`. -/
theorem AnnularLinearOCP.continuousOn_sampledValueFn_of_strictSlater
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hslater : P.HasStrictSlater x0 N) :
    ContinuousOn (P.sampledValueFn x0 N)
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) := by
  rw [show P.sampledValueFn x0 N =
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t) from
      funext (P.sampledValueFn_eq_sampledValue x0 N)]
  exact continuousOn_sampledValue_of_strictSlater_aux hP x0 hN hslater
    (P.continuousOn_paramObjective hP x0 hN)

/-- **Generalized Theorem 3(i):** continuity of `VariationalAnalysis.sampledValue` over
`(Icc 0 P.T) ^ (du * N + N)` for any closed convex path constraint set `X` admitting an interior
Slater point `w₀ ∈ P.terminalParamFeasSet x0 N`. -/
theorem continuousOn_sampledValue_of_convex_slater
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    {X : Set (EuclideanSpace ℝ (Fin dx))} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hslater : ∃ w₀ ∈ P.terminalParamFeasSet x0 N,
      ∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w₀.1 t ∈ interior X) :
    ContinuousOn
      (VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N) X (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t))
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) :=
  VariationalAnalysis.continuousOn_sampledValue_of_slater
    (isCompact_terminalParamFeasSet hP x0 hN) (convex_terminalParamFeasSet hP x0 hN)
    hX_closed hX_conv ((P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1)
    (continuousOn_uncurry_paramState_prod hP x0 hN)
    (fun _ ht u _ v _ _ _ _ _ hab ↦ paramStateFun_affine_combo P x0 hP.T_pos hN ht u v hab)
    hslater

/-- **Generalized Theorem 3(ii)-(iii):** exact finite-sample value recovery over
`(Icc 0 P.T) ^ (du * N + N)` for any closed convex path constraint set `X` admitting an interior
Slater point `w₀ ∈ P.terminalParamFeasSet x0 N`, using `du * N + 1 ≤ du * N + N`. -/
theorem exists_isMaxOn_sampledValue_of_convex_slater
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    {X : Set (EuclideanSpace ℝ (Fin dx))} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hslater : ∃ w₀ ∈ P.terminalParamFeasSet x0 N,
      ∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w₀.1 t ∈ interior X) :
    ∃ T_star ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      IsMaxOn
        (VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N) X (P.paramObjective x0 N)
          (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t))
        (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) T_star ∧
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N) X (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t) T_star =
      VariationalAnalysis.fullValue (P.terminalParamFeasSet x0 N) X (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t) (Icc 0 P.T) := by
  let L := ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ)
  let g₁ : ℝ → (Fin N → EuclideanSpace ℝ (Fin du)) → EuclideanSpace ℝ (Fin dx) :=
    fun t α ↦ P.paramStateFun x0 N α t
  have hg_eq : (fun t (w : ParamSpace du N) ↦ g₁ t (L w)) =
      fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t := rfl
  have hdim : Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin du)) + 1 ≤
      Fintype.card (Fin (du * N + N)) := by
    rw [finrank_controlParam, Fintype.card_fin]; omega
  rcases hslater with ⟨w₀, hw₀_mem, hw₀_int⟩
  have hne : (VariationalAnalysis.fullFeasSet (P.terminalParamFeasSet x0 N) X
      (fun t w ↦ g₁ t (L w)) (Icc 0 P.T)).Nonempty :=
    ⟨w₀, hw₀_mem, fun t ht ↦ interior_subset (hw₀_int t ht)⟩
  have hcont : ContinuousOn (VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N) X
      (P.paramObjective x0 N) (fun t w ↦ g₁ t (L w)))
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) := by
    rw [hg_eq]; exact continuousOn_sampledValue_of_convex_slater hP x0 hN hX_closed hX_conv
      ⟨w₀, hw₀_mem, hw₀_int⟩
  obtain ⟨T_star, hT_mem, hT_max, hT_eq⟩ :=
    VariationalAnalysis.exists_isMaxOn_sampledValue_eq_fullValue
      L (isCompact_terminalParamFeasSet hP x0 hN)
      ((P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1)
      ((P.convexOn_paramObjective hP x0 hN).subset (fun _ hw ↦ hw.1)
        (convex_terminalParamFeasSet hP x0 hN)) isCompact_Icc ⟨0, le_rfl, hP.T_pos.le⟩ hdim
      (fun _ ht ↦ isClosed_and_convex_paramState_mem hP x0 hN hX_closed hX_conv ht) hne hcont
  rw [hg_eq] at hT_max hT_eq; exact ⟨T_star, hT_mem, hT_max, hT_eq⟩

end TheoremThree

/-! ### 4. Theorem 4: Tikhonov-Regularized Optimizer Extraction -/

section TheoremFour

variable {dx du dr m : ℕ}

private lemma continuousOn_regParamObjective {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    {η : ParamSpace du N → ℝ} (hη_cont : ContinuousOn η (P.paramFeasSet N)) (ε : ℝ) :
    ContinuousOn (P.regParamObjective x0 N η ε) (P.paramFeasSet N) := by
  rw [show P.regParamObjective x0 N η ε = fun w ↦ P.paramObjective x0 N w + ε * η w from
    funext (P.regParamObjective_def x0 N η ε)]
  exact (P.continuousOn_paramObjective hP x0 hN).add (continuousOn_const.mul hη_cont)

private lemma strictConvexOn_regParamObjective {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    {η : ParamSpace du N → ℝ} (hη_strict : StrictConvexOn ℝ (P.paramFeasSet N) η)
    {ε : ℝ} (hε : 0 < ε) :
    StrictConvexOn ℝ (P.paramFeasSet N) (P.regParamObjective x0 N η ε) := by
  refine ⟨P.convex_paramFeasSet hP N, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hJ := (P.convexOn_paramObjective hP x0 hN).2 hu hv ha.le hb.le hab
  have hη := hη_strict.2 hu hv huv ha hb hab
  simp only [AnnularLinearOCP.regParamObjective_def, smul_eq_mul] at hJ hη ⊢; nlinarith

/-- **Theorem 4 (Unique Regularized Attainment):** under `P.IsRegular`, `0 < N`, nonempty
`P.csipFeasSet x0 N`, `0 < ε`, and a continuous strictly convex regularizer `η` on
`P.paramFeasSet N`, `P.regParamObjective x0 N η ε` has a unique minimizer on `P.csipFeasSet x0 N`.
-/
theorem AnnularLinearOCP.existsUnique_regCsipMin {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) {η : ParamSpace du N → ℝ}
    (hη_cont : ContinuousOn η (P.paramFeasSet N))
    (hη_strict : StrictConvexOn ℝ (P.paramFeasSet N) η) {ε : ℝ} (hε : 0 < ε) :
    ∃! w : ParamSpace du N, w ∈ P.csipFeasSet x0 N ∧
      IsMinOn (P.regParamObjective x0 N η ε) (P.csipFeasSet x0 N) w := by
  have hsub : P.csipFeasSet x0 N ⊆ P.paramFeasSet N := fun _ hw ↦ hw.1
  exact VariationalAnalysis.existsUnique_isMinOn_strictConvexOn
    (P.csipFeasSet_isCompact hP x0 hN) (P.csipFeasSet_convex hP x0 hN) hne
    ((continuousOn_regParamObjective hP x0 hN hη_cont ε).mono hsub)
    ((strictConvexOn_regParamObjective hP x0 hN hη_strict hε).subset hsub
      (P.csipFeasSet_convex hP x0 hN))

/-- **Theorem 4(b) (Unconditional Regularized Finite-Sample Recovery):** for any `ε : ℝ`,
continuous `η` on `P.paramFeasSet N`, and nonempty `P.csipFeasSet x0 N` (without strict Slater or
near-monotonicity of `P.c`), there exists a `(du * N + N)`-point maximizer `T_star` of
`P.regSampledValueFn x0 N η ε` whose value equals `P.regCsipOptimalValue x0 N η ε`. -/
theorem AnnularLinearOCP.exists_isMaxOn_regSampledValueFn_eq_regCsipOptimalValue
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) {η : ParamSpace du N → ℝ}
    (hη_cont : ContinuousOn η (P.paramFeasSet N)) (ε : ℝ) :
    ∃ T_star ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      IsMaxOn (P.regSampledValueFn x0 N η ε)
        (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) T_star ∧
      P.regSampledValueFn x0 N η ε T_star = P.regCsipOptimalValue x0 N η ε := by
  obtain ⟨T_star, hT_mem, hT_max, hT_eq⟩ := exists_isMaxOn_sampledValue_eq_csipValue_of_continuousOn
    hP x0 hN hne (continuousOn_regParamObjective hP x0 hN hη_cont ε)
  exact ⟨T_star, hT_mem, fun _ hT ↦ by
    simpa only [← P.regSampledValueFn_eq_sampledValue] using hT_max hT,
    by simpa only [← P.regSampledValueFn_eq_sampledValue,
      ← P.regCsipOptimalValue_eq_fullValue] using hT_eq⟩

private lemma isCompact_and_convex_csipOptimalSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) :
    let F := P.csipFeasSet x0 N
    let F_opt := { w ∈ F | IsMinOn (P.paramObjective x0 N) F w }
    IsCompact F_opt ∧ Convex ℝ F_opt ∧ F_opt.Nonempty := by
  let F := P.csipFeasSet x0 N
  let F_opt := { w ∈ F | IsMinOn (P.paramObjective x0 N) F w }
  have hF_conv := P.csipFeasSet_convex hP x0 hN
  have hJ_cont : ContinuousOn (P.paramObjective x0 N) F :=
    (P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1
  have hJ_conv : ConvexOn ℝ F (P.paramObjective x0 N) :=
    (P.convexOn_paramObjective hP x0 hN).subset (fun _ hw ↦ hw.1) hF_conv
  obtain ⟨w₀, hw₀_mem, hw₀_min, _⟩ := P.exists_isMinOn_csipFeasSet hP x0 hN hne
  have hF_opt_comp : IsCompact F_opt := by
    have hcompF : CompactSpace F := isCompact_iff_compactSpace.mp (P.csipFeasSet_isCompact hP x0 hN)
    have hclosed : IsClosed { w : F | P.paramObjective x0 N w ≤ P.paramObjective x0 N w₀ } :=
      isClosed_le (continuousOn_iff_continuous_domRestrict.mp hJ_cont) continuous_const
    have h_eq : Subtype.val ''
        { w : F | P.paramObjective x0 N w ≤ P.paramObjective x0 N w₀ } = F_opt := by
      ext w; simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, exists_prop,
        mem_ofPred_eq, F_opt]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun z hz ↦ h2.trans (hw₀_min hz)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hw₀_mem⟩⟩
    rw [← h_eq]; exact hclosed.isCompact.image continuous_subtype_val
  have hF_opt_conv : Convex ℝ F_opt := fun u hu v hv a b ha hb hab ↦
    ⟨hF_conv hu.1 hv.1 ha hb hab, fun z hz ↦ by
      have h_conv := hJ_conv.2 hu.1 hv.1 ha hb hab; simp only [smul_eq_mul] at h_conv
      calc
        P.paramObjective x0 N (a • u + b • v) ≤
            a * P.paramObjective x0 N u + b * P.paramObjective x0 N v := h_conv
        _ ≤ a * P.paramObjective x0 N z + b * P.paramObjective x0 N z := add_le_add
          (mul_le_mul_of_nonneg_left (hu.2 hz) ha) (mul_le_mul_of_nonneg_left (hv.2 hz) hb)
        _ = P.paramObjective x0 N z := by rw [← add_mul, hab, one_mul]⟩
  exact ⟨hF_opt_comp, hF_opt_conv, ⟨w₀, hw₀_mem, hw₀_min⟩⟩

/-- **Theorem 4(c) (`thrm:opt:extract`, generalized optimizer extraction):** without
near-monotonicity of `P.c` or strict Slater hypotheses, there exists a unique `η`-minimal optimal
solution `w_star` of the CSIP, and every family `(T_star ε, w ε)` (`ε > 0`) of finite-sample
minimax-saddle optimizers stays feasible for the full CSIP (`w ε ∈ P.csipFeasSet x0 N`) and
converges to `w_star` as `ε → 0⁺`. -/
theorem AnnularLinearOCP.tendsto_regCsipMinimizer {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) {η : ParamSpace du N → ℝ}
    (hη_cont : ContinuousOn η (P.paramFeasSet N))
    (hη_strict : StrictConvexOn ℝ (P.paramFeasSet N) η) :
    ∃! w_star : ParamSpace du N,
      w_star ∈ { w ∈ P.csipFeasSet x0 N | IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w } ∧
      IsMinOn η
        { w ∈ P.csipFeasSet x0 N | IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w }
        w_star ∧
      ∀ (T_star : ℝ → Fin (du * N + N) → ℝ) (w : ℝ → ParamSpace du N),
        (∀ ε > 0, T_star ε ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T) ∧
          IsMaxOn (P.regSampledValueFn x0 N η ε)
            (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) (T_star ε) ∧
          w ε ∈ P.sampledCsipFeasSet x0 N (T_star ε) ∧
          IsMinOn (P.regParamObjective x0 N η ε) (P.sampledCsipFeasSet x0 N (T_star ε)) (w ε)) →
        (∀ ε > 0, w ε ∈ P.csipFeasSet x0 N) ∧ Tendsto w (𝓝[>] 0) (𝓝 w_star) := by
  let F := P.csipFeasSet x0 N
  let F_opt := { w ∈ F | IsMinOn (P.paramObjective x0 N) F w }
  obtain ⟨hF_opt_comp, hF_opt_conv, hF_opt_ne⟩ := isCompact_and_convex_csipOptimalSet hP x0 hN hne
  have hsub_opt : F_opt ⊆ P.paramFeasSet N := fun _ hw ↦ hw.1.1
  obtain ⟨w_star, ⟨hw_star_mem, hw_star_min⟩, hw_star_uniq⟩ :=
    VariationalAnalysis.existsUnique_isMinOn_strictConvexOn hF_opt_comp hF_opt_conv hF_opt_ne
      (hη_cont.mono hsub_opt) (hη_strict.subset hsub_opt hF_opt_conv)
  refine ⟨w_star, ⟨hw_star_mem, hw_star_min, fun T_star w hTW ↦ ?_⟩, fun u hu ↦
    hw_star_uniq u ⟨hu.1, hu.2.1⟩⟩
  refine VariationalAnalysis.tikhonov_tendsto_of_relaxed_superset
    (F_eps := fun ε ↦ P.sampledCsipFeasSet x0 N (T_star ε))
    (P.csipFeasSet_isCompact hP x0 hN) (P.csipFeasSet_convex hP x0 hN) hne
    (fun _ hw ↦ hw.1) ((P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1)
    (P.convexOn_paramObjective hP x0 hN) hη_cont hη_strict hw_star_mem hw_star_min fun ε hε ↦ ?_
  rcases hTW ε hε with ⟨hT_mem, hT_max, hw_mem, hw_min⟩
  obtain ⟨T₀, hT₀_mem, hT₀_max, hT₀_eq⟩ :=
    P.exists_isMaxOn_regSampledValueFn_eq_regCsipOptimalValue hP x0 hN hne hη_cont ε
  have hfun : (fun x ↦ P.paramObjective x0 N x + ε * η x) = P.regParamObjective x0 N η ε :=
    (funext (P.regParamObjective_def x0 N η ε)).symm
  refine ⟨?_, fun _ hx ↦ hx.1, ?_, ?_, ?_, hw_mem, by rwa [hfun]⟩
  · rw [P.csipFeasSet_eq_fullFeasSet, P.sampledCsipFeasSet_eq_sampledFeasSet]
    exact VariationalAnalysis.fullFeasSet_subset_sampledFeasSet hT_mem
  · rw [P.sampledCsipFeasSet_eq_sampledFeasSet]
    exact VariationalAnalysis.sampledFeasSet_isCompact (isCompact_terminalParamFeasSet hP x0 hN)
      (Submodule.isClosed_of_finiteDimensional P.stateSubspace) fun i ↦
        ((P.continuous_paramStateFun x0 hP.T_pos hN (hT_mem i (mem_univ i))).comp
          continuous_fst).continuousOn
  · rw [P.sampledCsipFeasSet_eq_sampledFeasSet]
    exact VariationalAnalysis.sampledFeasSet_convex (convex_terminalParamFeasSet hP x0 hN)
      P.stateSubspace.convex fun i u _ v _ _ _ _ _ hab ↦
        paramStateFun_affine_combo P x0 hP.T_pos hN (hT_mem i (mem_univ i)) u v hab
  · rw [hfun, ← P.regSampledValueFn_def, ← P.regCsipOptimalValue_def, ← hT₀_eq]
    exact le_antisymm (hT₀_max hT_mem) (hT_max hT₀_mem)

/-- Specialization of `AnnularLinearOCP.tendsto_regCsipMinimizer` to the canonical quadratic
Tikhonov regularizer `canonicalRegularizer du N`. -/
theorem tendsto_regCsipMinimizer_canonical {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) :
    ∃! w_star : ParamSpace du N,
      w_star ∈ { w ∈ P.csipFeasSet x0 N | IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w } ∧
      IsMinOn (canonicalRegularizer du N)
        { w ∈ P.csipFeasSet x0 N | IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w }
        w_star ∧
      ∀ (T_star : ℝ → Fin (du * N + N) → ℝ) (w : ℝ → ParamSpace du N),
        (∀ ε > 0, T_star ε ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T) ∧
          IsMaxOn (P.regSampledValueFn x0 N (canonicalRegularizer du N) ε)
            (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) (T_star ε) ∧
          w ε ∈ P.sampledCsipFeasSet x0 N (T_star ε) ∧
          IsMinOn (P.regParamObjective x0 N (canonicalRegularizer du N) ε)
            (P.sampledCsipFeasSet x0 N (T_star ε)) (w ε)) →
        (∀ ε > 0, w ε ∈ P.csipFeasSet x0 N) ∧ Tendsto w (𝓝[>] 0) (𝓝 w_star) :=
  P.tendsto_regCsipMinimizer hP x0 hN hne (continuous_canonicalRegularizer du N).continuousOn
    ((strictConvexOn_canonicalRegularizer du N).subset (subset_univ _) (P.convex_paramFeasSet hP N))

/-- **Theorem 4(a) (`thrm:opt:extract`, strict-Slater continuity):** under `P.IsRegular`, `0 < N`,
`P.HasStrictSlater x0 N`, and continuous `η` on `P.paramFeasSet N`, `P.regSampledValueFn x0 N η ε`
is continuous on `(Icc 0 P.T) ^ (du * N + N)`. -/
theorem AnnularLinearOCP.continuousOn_regSampledValueFn_of_strictSlater
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hslater : P.HasStrictSlater x0 N) {η : ParamSpace du N → ℝ}
    (hη_cont : ContinuousOn η (P.paramFeasSet N)) (ε : ℝ) :
    ContinuousOn (P.regSampledValueFn x0 N η ε)
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) := by
  rw [show P.regSampledValueFn x0 N η ε =
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.regParamObjective x0 N η ε)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t) from
      funext (P.regSampledValueFn_eq_sampledValue x0 N η ε)]
  exact continuousOn_sampledValue_of_strictSlater_aux hP x0 hN hslater
    (continuousOn_regParamObjective hP x0 hN hη_cont ε)

/-- **Generalized Theorem 4(a):** continuity of regularized `VariationalAnalysis.sampledValue` over
`(Icc 0 P.T) ^ (du * N + N)` for any closed convex path constraint set `X` admitting an interior
Slater point `w₀ ∈ P.terminalParamFeasSet x0 N`. -/
theorem continuousOn_regSampledValue_of_convex_slater
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    {X : Set (EuclideanSpace ℝ (Fin dx))} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hslater : ∃ w₀ ∈ P.terminalParamFeasSet x0 N,
      ∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w₀.1 t ∈ interior X)
    {η : ParamSpace du N → ℝ} (hη_cont : ContinuousOn η (P.paramFeasSet N)) (ε : ℝ) :
    ContinuousOn
      (VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N) X
        (P.regParamObjective x0 N η ε)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t))
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) :=
  VariationalAnalysis.continuousOn_sampledValue_of_slater
    (isCompact_terminalParamFeasSet hP x0 hN) (convex_terminalParamFeasSet hP x0 hN)
    hX_closed hX_conv
    ((continuousOn_regParamObjective hP x0 hN hη_cont ε).mono fun _ hw ↦ hw.1)
    (continuousOn_uncurry_paramState_prod hP x0 hN)
    (fun _ ht u _ v _ _ _ _ _ hab ↦ paramStateFun_affine_combo P x0 hP.T_pos hN ht u v hab)
    hslater

end TheoremFour

end Papers.arxiv_2607_12109
