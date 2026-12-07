module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki,
   "Diagonal Hessian Approximation Based on Conjugacy Condition for Noisy Derivative-Free
   Optimization Problems in High Dimensions", arXiv:2606.20304,
   https://arxiv.org/abs/2606.20304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20304.MaesAlgorithm

/-!
# Operational Per-Iteration Complexity of Algorithm 1 (`DMADFO`)

Operational `OpProg` implementation and exact arithmetic, storage, and oracle complexity bounds for
one complete iteration of Algorithm 1 (`arXiv:2606.20304`, Section 3, lines 1030–1064).

## Main declarations

* `Papers.arxiv_2606_20304.rawAlgDiagBisectVec`, `Papers.arxiv_2606_20304.dmadfoStepBisect`,
  `Papers.arxiv_2606_20304.dmadfoStepBisect_isInvariant`,
  `dmadfoStepBisect_eq_dmadfoStep_of_quad`, `dmadfoStepBisect_eq_dmadfoStep_of_cubic`,
  `Papers.arxiv_2606_20304.tendsto_dmadfoStepBisect_pVec`: finite-bisection Algorithm 1 step
  agreeing identically with `dmadfoStep` on quadratic/cubic rules and converging in `k → ∞` to
  `dmadfoStep` for general penalty orders.
* `Papers.arxiv_2606_20304.rawAlgDiagBisectCoreProg`,
  `Papers.arxiv_2606_20304.dmadfoStepBisectProg`,
  `Papers.arxiv_2606_20304.dmadfoStepBisectProg_eval`,
  `Papers.arxiv_2606_20304.dmadfoStepBisectProg_oracleCalls`: operational `OpProg` encoding of
  `dmadfoStepBisect` with exact semantic correctness and `lam` oracle evaluations per step.
* `Papers.arxiv_2606_20304.dmadfoStepArithOps`, `Papers.arxiv_2606_20304.dmadfoStepArithOps_def`,
  `dmadfoStepBisectProg_arithOps_general`, `dmadfoStepArithOps_eq_affine`,
  `dmadfoStepArithOps_le_explicit`, `Papers.arxiv_2606_20304.dmadfoStepArithOps_isBigO`:
  arithmetic operation count defined directly from `OpProg.arithOps`, exact affine formula with
  explicit `(lam, mSel, m, n, k)` dependence, non-asymptotic joint bound, and `O(n)` complexity for
  fixed `(lam, mSel, m, k)`.
* `Papers.arxiv_2606_20304.dmadfoStepStorage`, `Papers.arxiv_2606_20304.dmadfoStepStorage_def`,
  `dmadfoStepStorage_eq_affine`, `dmadfoStepBisectProg_storage_le`,
  `Papers.arxiv_2606_20304.dmadfoStepStorage_isBigO`:
  scalar-entry storage count defined directly from `OpProg.storage`, exact affine formula,
  upper bound across all `k`, and `O(n)` storage complexity.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_20304

section LinearCost

/-- Candidate raw diagonal vector update using `k` bisection steps in the general conjugacy
case and exact closed-form evaluation for quadratic and cubic rules. -/
@[expose] noncomputable def rawAlgDiagBisectVec {ι : Type*} [Fintype ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) (k : ℕ) : ConjugacyRule → EuclideanSpace ℝ ι :=
  fun
  | .quad => quadUpdateVec prm.rho prm.mu pCurr tau
  | .cubic => cubicUpdateVec prm.rho prm.mu pCurr tau
  | .general _ _ => generalUpdateBisectVec prm pCurr tau k

/-- Full Algorithm 1 step using `rawAlgDiagBisectVec` with `k` scalar bisection iterations. -/
noncomputable def dmadfoStepBisect {ι : Type*} [Fintype ι] [DecidableEq ι] {mSel lam : ℕ}
    (cfg : MaesParams mSel lam) (hmSel : mSel ≤ lam) (st : MaesState ι)
    (fNoisy : EuclideanSpace ℝ ι → ℝ) (z : Fin lam → EuclideanSpace ℝ ι) (k : ℕ) :
    MaesState ι :=
  let x : Fin lam → EuclideanSpace ℝ ι := fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
  let perm := selectSortPerm fNoisy x
  let xSel : Fin mSel → EuclideanSpace ℝ ι := selectedCandidates hmSel perm x
  let xRecNext := recombPoint cfg.weights xSel
  let dCurr := recombDir xRecNext st.xRec st.sigma
  let tau := hadamardProd st.dPrev dCurr
  let pHat := rawAlgDiagBisectVec cfg.penaltyParams st.pVec tau k cfg.rule
  let pNext := componentwiseSafeguard cfg.pMin cfg.pMax pHat
  let zSel : Fin mSel → EuclideanSpace ℝ ι := selectedCandidates hmSel perm z
  let zRec := zRecomb cfg.weights zSel
  let pSigmaNext := pSigmaUpdate cfg.cSigma st.pSigma zRec
  let sigmaNext := sigmaSafeUpdate cfg st.sigma pSigmaNext
  { xRec := xRecNext, sigma := sigmaNext, pVec := pNext, dPrev := dCurr, pSigma := pSigmaNext }

/-- `dmadfoStepBisect` preserves `MaesState.IsInvariant` for all `k`. -/
theorem dmadfoStepBisect_isInvariant {ι : Type*} [Fintype ι] [DecidableEq ι] {mSel lam : ℕ}
    {cfg : MaesParams mSel lam} (hmSel : mSel ≤ lam) (hcfg : cfg.IsAdmissible)
    (st : MaesState ι) (fNoisy : EuclideanSpace ℝ ι → ℝ) (z : Fin lam → EuclideanSpace ℝ ι)
    (k : ℕ) :
    (dmadfoStepBisect cfg hmSel st fNoisy z k).IsInvariant cfg := by
  dsimp only [dmadfoStepBisect]
  rw [sigmaSafeUpdate_def]
  exact MaesState.isInvariant_mk_of_safeguard hcfg _ _ _ _ _

/-- Exact agreement `dmadfoStepBisect = dmadfoStep` for the quadratic rule. -/
theorem dmadfoStepBisect_eq_dmadfoStep_of_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mSel lam : ℕ} {cfg : MaesParams mSel lam} (hrule : cfg.rule = .quad) (hmSel : mSel ≤ lam)
    (st : MaesState ι) (fNoisy : EuclideanSpace ℝ ι → ℝ) (z : Fin lam → EuclideanSpace ℝ ι)
    (k : ℕ) :
    dmadfoStepBisect cfg hmSel st fNoisy z k = dmadfoStep cfg hmSel st fNoisy z := by
  rw [dmadfoStep_def cfg hmSel st fNoisy z]
  simp [dmadfoStepBisect, rawAlgDiagBisectVec, rawAlgDiagVec_quad, hrule]

/-- Exact agreement `dmadfoStepBisect = dmadfoStep` for the cubic rule. -/
theorem dmadfoStepBisect_eq_dmadfoStep_of_cubic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mSel lam : ℕ} {cfg : MaesParams mSel lam} (hrule : cfg.rule = .cubic) (hmSel : mSel ≤ lam)
    (st : MaesState ι) (fNoisy : EuclideanSpace ℝ ι → ℝ) (z : Fin lam → EuclideanSpace ℝ ι)
    (k : ℕ) :
    dmadfoStepBisect cfg hmSel st fNoisy z k = dmadfoStep cfg hmSel st fNoisy z := by
  rw [dmadfoStep_def cfg hmSel st fNoisy z]
  simp [dmadfoStepBisect, rawAlgDiagBisectVec, rawAlgDiagVec_cubic, hrule]

private lemma continuous_componentwiseSafeguard {ι : Type*} (a b : ℝ) :
    Continuous (componentwiseSafeguard a b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  have hpi : Continuous (fun (u : EuclideanSpace ℝ ι) (i : ι) ↦ min b (max a (u i))) :=
    continuous_pi fun i ↦ continuous_const.min
      (continuous_const.max (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i))
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp hpi

/-- As `k → ∞`, the diagonal Hessian vector produced by `dmadfoStepBisect` converges in
`EuclideanSpace ℝ ι` to `(dmadfoStep cfg hmSel st fNoisy z).pVec`. -/
theorem tendsto_dmadfoStepBisect_pVec {ι : Type*} [Fintype ι] [DecidableEq ι] {mSel lam : ℕ}
    {cfg : MaesParams mSel lam} (hmSel : mSel ≤ lam) {st : MaesState ι}
    (hcfg : cfg.IsAdmissible) (fNoisy : EuclideanSpace ℝ ι → ℝ)
    (z : Fin lam → EuclideanSpace ℝ ι) :
    Filter.Tendsto (fun k ↦ (dmadfoStepBisect cfg hmSel st fNoisy z k).pVec) Filter.atTop
      (nhds (dmadfoStep cfg hmSel st fNoisy z).pVec) := by
  have hprm : cfg.penaltyParams.IsAdmissible := by
    rw [MaesParams.penaltyParams_def]
    exact hcfg.penaltyParams_isAdmissible
  cases hrule : cfg.rule with
  | quad =>
    simp [dmadfoStepBisect_eq_dmadfoStep_of_quad hrule hmSel st fNoisy z]
  | cubic =>
    simp [dmadfoStepBisect_eq_dmadfoStep_of_cubic hrule hmSel st fNoisy z]
  | general p zPar =>
    let x := fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
    let xRecNext := recombPoint cfg.weights (selectedCandidates hmSel (selectSortPerm fNoisy x) x)
    let dCurr := recombDir xRecNext st.xRec st.sigma
    let tau := hadamardProd st.dPrev dCurr
    have hc := (continuous_componentwiseSafeguard cfg.pMin cfg.pMax).continuousAt.tendsto.comp
      (tendsto_generalUpdateBisectVec hprm st.pVec tau)
    rw [dmadfoStep_def]
    simpa only [Function.comp_def, dmadfoStepBisect, rawAlgDiagBisectVec, rawAlgDiagVec_general,
      hrule, x, xRecNext, dCurr, tau] using hc

/-- Operational `OpProg` dispatcher for `rawAlgDiagBisectVec`. -/
@[expose] noncomputable def rawAlgDiagBisectCoreProg (prm : PenaltyParams) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ConjugacyRule → OpProg (EuclideanSpace ℝ (Fin n))
  | .quad => quadUpdateCoreProg prm.rho prm.mu pCurr dPrev dCurr
  | .cubic => cubicUpdateCoreProg prm.rho prm.mu pCurr dPrev dCurr
  | .general _ _ => generalUpdateBisectCoreProg prm.order prm.rho prm.mu pCurr dPrev dCurr k

/-- Definitional specialization of `rawAlgDiagBisectCoreProg` on `.general p z`. -/
@[simp]
theorem rawAlgDiagBisectCoreProg_general (prm : PenaltyParams) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) (k p z : ℕ) :
    rawAlgDiagBisectCoreProg prm pCurr dPrev dCurr k (.general p z) =
      generalUpdateBisectCoreProg prm.order prm.rho prm.mu pCurr dPrev dCurr k :=
  rfl

private lemma rawAlgDiagBisectCoreProg_eval_and_oracles (prm : PenaltyParams) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) (k : ℕ) (rule : ConjugacyRule) :
    (rawAlgDiagBisectCoreProg prm pCurr dPrev dCurr k rule).eval =
      rawAlgDiagBisectVec prm pCurr (hadamardProd dPrev dCurr) k rule ∧
    (rawAlgDiagBisectCoreProg prm pCurr dPrev dCurr k rule).oracleCalls = 0 := by
  cases rule with
  | quad =>
    have h := quadUpdateCoreProg_run prm.rho prm.mu pCurr dPrev dCurr
    simp [rawAlgDiagBisectCoreProg, rawAlgDiagBisectVec, OpProg.eval_def,
      OpProg.oracleCalls_def, h]
  | cubic =>
    have h := cubicUpdateCoreProg_run prm.rho prm.mu pCurr dPrev dCurr
    simp [rawAlgDiagBisectCoreProg, rawAlgDiagBisectVec, OpProg.eval_def,
      OpProg.oracleCalls_def, h]
  | general p z =>
    have h := generalUpdateBisectCoreProg_run prm.order prm.rho prm.mu pCurr dPrev dCurr k
    have h1 := h.1
    rw [abs_mul] at h1
    simpa [rawAlgDiagBisectCoreProg, rawAlgDiagBisectVec, OpProg.eval_def,
      OpProg.oracleCalls_def, generalUpdateBisectVec_def, generalScalarEta_def] using
      ⟨h1, h.2.2.2.2⟩

/-- Full Algorithm 1 iteration encoded as an `OpProg (MaesState (Fin n))`, composing scaling,
offspring batch generation, noisy oracle evaluation, rank sorting, recombination, conjugacy update
(`rawAlgDiagBisectCoreProg`), safeguarding, evolution-path update, and step-size adaptation. -/
@[expose] noncomputable def dmadfoStepBisectProg {mSel lam n : ℕ} (cfg : MaesParams mSel lam)
    (hmSel : mSel ≤ lam) (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) : OpProg (MaesState (Fin n)) :=
  .step (.readVec st.xRec) fun xCurr ↦
  .step (.readVec st.pVec) fun pCurr ↦
  .step (.readVec st.dPrev) fun dPrevCurr ↦
  .step (.readVec st.pSigma) fun pSigmaCurr ↦
  .step (.readScalar st.sigma) fun sigmaCurr ↦
  .forFin (fun r : Fin mSel ↦ .step (.readScalar (cfg.weights r)) .pure) fun wCurr ↦
  .step (.vecMap1 (.div (.lit 1) (.sqrt (.arg 0))) pCurr) fun dInvSqrt ↦
  .forFin (fun r : Fin lam ↦
    .step (.readVec (z r)) fun zr ↦
    .step (.vecMap2 (.mul (.arg 0) (.arg 1)) dInvSqrt zr) fun yr ↦
    .step (.vecMap2 (.add (.arg 0) (.mul (.lit sigmaCurr) (.arg 1))) xCurr yr) fun xr ↦
    .pure (zr, xr)) fun zx ↦
  .step (.oracleBatch fNoisy (fun r ↦ (zx r).2)) fun vals ↦
  .step (.sortPerm vals) fun perm ↦
  .step (.vecWeightedSum wCurr (selectedCandidates hmSel perm (fun r ↦ (zx r).2)))
    fun xRecNext ↦
  .step (.vecWeightedSum wCurr (selectedCandidates hmSel perm (fun r ↦ (zx r).1)))
    fun zRec ↦
  .step (.scalarEval (.div (.lit 1) (.arg 0)) ![sigmaCurr]) fun sigmaInv ↦
  .step (.vecMap2 (.mul (.lit sigmaInv) (.sub (.arg 0) (.arg 1))) xRecNext xCurr) fun dCurr ↦
  (rawAlgDiagBisectCoreProg cfg.penaltyParams pCurr dPrevCurr dCurr k cfg.rule).bind
    fun pHat ↦
  .step (.vecMap1 (.min (.lit cfg.pMax) (.max (.lit cfg.pMin) (.arg 0))) pHat) fun pNext ↦
  .step (.scalarEval (.sub (.lit 1) (.lit cfg.cSigma)) Fin.elim0) fun oneMinusC ↦
  .step (.vecMap2 (.add (.mul (.lit oneMinusC) (.arg 0)) (.mul (.lit cfg.cSigma) (.arg 1)))
    pSigmaCurr zRec) fun pSigmaNext ↦
  .step (.vecDot pSigmaNext pSigmaNext) fun pSigmaNormSq ↦
  .step (.scalarEval
    (.min (.lit cfg.sigmaMax) (.max (.lit cfg.sigmaMin)
      (.mul (.lit sigmaCurr)
        (.exp (.mul (.div (.lit cfg.cSigma) (.lit cfg.dSigma))
          (.sub (.div (.sqrt (.arg 0)) (.lit cfg.eSigma)) (.lit 1)))))))
    ![pSigmaNormSq]) fun sigmaNext ↦
  .pure (MaesState.mk xRecNext sigmaNext pNext dCurr pSigmaNext)

private lemma dmadfoStepBisectProg_run_aux {mSel lam n : ℕ} (cfg : MaesParams mSel lam)
    (hmSel : mSel ≤ lam) (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let x : Fin lam → EuclideanSpace ℝ (Fin n) :=
      fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
    let perm := selectSortPerm fNoisy x
    let xRecNext := recombPoint cfg.weights (selectedCandidates hmSel perm x)
    let dCurr := recombDir xRecNext st.xRec st.sigma
    let core := rawAlgDiagBisectCoreProg cfg.penaltyParams st.pVec st.dPrev dCurr k cfg.rule
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).run.1 =
        dmadfoStepBisect cfg hmSel st fNoisy z k ∧
      (dmadfoStepBisectProg cfg hmSel st fNoisy z k).run.2.1 =
        (3 * lam + 4 * mSel + 11) * n + lam ^ 2 + core.arithOps + 11 ∧
      (dmadfoStepBisectProg cfg hmSel st fNoisy z k).run.2.2.1 =
        (3 * lam + 10) * n + 2 * lam + mSel + core.storage + 5 ∧
      (dmadfoStepBisectProg cfg hmSel st fNoisy z k).run.2.2.2 = lam + core.oracleCalls := by
  intro x perm xRecNext dCurr core
  have hinv : WithLp.toLp 2 (fun i : Fin n ↦ (1 : ℝ) / Real.sqrt (st.pVec i)) =
      diagInvSqrtVec st.pVec := by
    ext i; simp [diagInvSqrtVec_apply, one_div]
  have hfor_z : ∀ r : Fin lam,
      (LoopProg.step (.readVec (z r)) fun zr ↦
        .step (.vecMap2 (.mul (.arg 0) (.arg 1)) (diagInvSqrtVec st.pVec) zr) fun yr ↦
        .step (.vecMap2 (.add (.arg 0) (.mul (.lit st.sigma) (.arg 1))) st.xRec yr) fun xr ↦
        .pure (zr, xr)).run =
      ((z r, x r), 3 * n, 3 * n, 0) := by
    intro r
    have hyr : WithLp.toLp 2 (fun i : Fin n ↦ diagInvSqrtVec st.pVec i * z r i) =
        diagMutationDir st.pVec (z r) := by
      ext i; simp [diagMutationDir_apply, diagInvSqrtVec_apply]
    have hxr : WithLp.toLp 2 (fun i : Fin n ↦
        st.xRec i + st.sigma * diagMutationDir st.pVec (z r) i) = x r := by
      ext i; simp [x, diagOffspring_apply, diagMutationDir_apply]
    simp only [LoopProg.run_step, LoopProg.run_pure, BaseOp.run_readVec, BaseOp.run_vecMap2,
      ScalarTerm.eval_arg, ScalarTerm.eval_lit, ScalarTerm.eval_add, ScalarTerm.eval_mul,
      ScalarTerm.ops_arg, ScalarTerm.ops_lit, ScalarTerm.ops_add, ScalarTerm.ops_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hyr, hxr]
    exact Prod.ext rfl (Prod.ext (by ring) (Prod.ext (by ring) rfl))
  have hbatch_x := LoopProg.forFinRun_spec
    (fun r : Fin lam ↦
      LoopProg.step (.readVec (z r)) fun zr ↦
      .step (.vecMap2 (.mul (.arg 0) (.arg 1)) (diagInvSqrtVec st.pVec) zr) fun yr ↦
      .step (.vecMap2 (.add (.arg 0) (.mul (.lit st.sigma) (.arg 1))) st.xRec yr) fun xr ↦
      .pure (zr, xr))
    (fun r ↦ (z r, x r)) (3 * n) (3 * n) 0 hfor_z
  have hbatch_w := LoopProg.forFinRun_spec
    (fun r : Fin mSel ↦ LoopProg.step (.readScalar (cfg.weights r)) .pure)
    cfg.weights 0 1 0 (fun r ↦ by
      simp [LoopProg.run_step, LoopProg.run_pure, BaseOp.run_readScalar])
  have hperm : Tuple.sort (fun r ↦ fNoisy (x r)) = perm := rfl
  have hxRecEq : ∑ r : Fin mSel, cfg.weights r • selectedCandidates hmSel perm x r = xRecNext :=
    rfl
  have hdCurr : WithLp.toLp 2 (fun i : Fin n ↦ (1 / st.sigma) * (xRecNext i - st.xRec i)) =
      dCurr := by
    ext i; simp [dCurr, recombDir_apply, one_div]
  have hpNext : ∀ pHat : EuclideanSpace ℝ (Fin n),
      WithLp.toLp 2 (fun i : Fin n ↦ min cfg.pMax (max cfg.pMin (pHat i))) =
        componentwiseSafeguard cfg.pMin cfg.pMax pHat := by
    intro pHat; ext i; simp [componentwiseSafeguard_apply, safeguardEntry_def]
  have hpSigma : ∀ zRec : EuclideanSpace ℝ (Fin n),
      WithLp.toLp 2 (fun i : Fin n ↦ (1 - cfg.cSigma) * st.pSigma i + cfg.cSigma * zRec i) =
        pSigmaUpdate cfg.cSigma st.pSigma zRec := by
    intro zRec; ext i; simp [pSigmaUpdate_apply]
  have hzRecEq : ∑ r : Fin mSel, cfg.weights r • selectedCandidates hmSel perm z r =
      zRecomb cfg.weights (selectedCandidates hmSel perm z) := rfl
  have hsqrt_norm : ∀ v : EuclideanSpace ℝ (Fin n), Real.sqrt ⟪v, v⟫_ℝ = ‖v‖ := by
    intro v; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have hcore_eval : core.eval = rawAlgDiagBisectVec cfg.penaltyParams st.pVec
      (hadamardProd st.dPrev dCurr) k cfg.rule :=
    (rawAlgDiagBisectCoreProg_eval_and_oracles _ _ _ _ _ _).1
  simp only [dmadfoStepBisectProg, OpProg.run_step, OpProg.run_forFin, OpProg.run_pure,
    BaseOp.run_readVec, BaseOp.run_readScalar, BaseOp.run_vecMap1, BaseOp.run_vecMap2,
    BaseOp.run_oracleBatch, BaseOp.run_sortPerm, BaseOp.run_vecWeightedSum, BaseOp.run_scalarEval,
    BaseOp.run_vecDot, ScalarTerm.eval_arg, ScalarTerm.eval_lit, ScalarTerm.eval_add,
    ScalarTerm.eval_sub, ScalarTerm.eval_mul, ScalarTerm.eval_div, ScalarTerm.eval_sqrt,
    ScalarTerm.eval_exp, ScalarTerm.eval_min, ScalarTerm.eval_max, ScalarTerm.ops_arg,
    ScalarTerm.ops_lit, ScalarTerm.ops_add, ScalarTerm.ops_sub, ScalarTerm.ops_mul,
    ScalarTerm.ops_div, ScalarTerm.ops_sqrt, ScalarTerm.ops_exp, ScalarTerm.ops_min,
    ScalarTerm.ops_max, Matrix.cons_val_zero, Matrix.cons_val_one, hbatch_w.1, hbatch_w.2.1,
    hbatch_w.2.2.1, hbatch_w.2.2.2, hinv, hbatch_x.1, hbatch_x.2.1, hbatch_x.2.2.1, hbatch_x.2.2.2,
    hperm, hxRecEq, hdCurr, OpProg.run_bind]
  simp only [OpProg.arithOps_def, OpProg.storage_def, OpProg.oracleCalls_def, hpNext, hpSigma,
    hzRecEq, hsqrt_norm]
  refine ⟨?_, by ring, by ring, by ring⟩
  simpa only [dmadfoStepBisect, OpProg.eval_def, sigmaSafeUpdate_def, safeguardEntry_def,
    sigmaRawUpdate_def] using
    congrArg (fun pHat ↦
      MaesState.mk xRecNext
        (min cfg.sigmaMax (max cfg.sigmaMin (st.sigma * Real.exp
          (cfg.cSigma / cfg.dSigma * (‖pSigmaUpdate cfg.cSigma st.pSigma
            (zRecomb cfg.weights (selectedCandidates hmSel perm z))‖ / cfg.eSigma - 1)))))
        (componentwiseSafeguard cfg.pMin cfg.pMax pHat) dCurr
        (pSigmaUpdate cfg.cSigma st.pSigma
          (zRecomb cfg.weights (selectedCandidates hmSel perm z))))
      (by simpa only [OpProg.eval_def] using hcore_eval)

/-- Exact semantic correctness of `dmadfoStepBisectProg` across all conjugacy rules. -/
theorem dmadfoStepBisectProg_eval {mSel lam n : ℕ} (cfg : MaesParams mSel lam)
    (hmSel : mSel ≤ lam) (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).eval =
      dmadfoStepBisect cfg hmSel st fNoisy z k :=
  (dmadfoStepBisectProg_run_aux cfg hmSel st fNoisy z k).1

/-- Exact noisy oracle evaluation count of `dmadfoStepBisectProg` (`lam` evaluations per step). -/
theorem dmadfoStepBisectProg_oracleCalls {mSel lam n : ℕ} (cfg : MaesParams mSel lam)
    (hmSel : mSel ≤ lam) (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).oracleCalls = lam := by
  let x := fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
  let dCurr := recombDir (recombPoint cfg.weights (selectedCandidates hmSel
    (selectSortPerm fNoisy x) x)) st.xRec st.sigma
  have h1 := (dmadfoStepBisectProg_run_aux cfg hmSel st fNoisy z k).2.2.2
  have h2 := (rawAlgDiagBisectCoreProg_eval_and_oracles cfg.penaltyParams st.pVec st.dPrev
    dCurr k cfg.rule).2
  change (dmadfoStepBisectProg cfg hmSel st fNoisy z k).run.2.2.2 =
    lam + (rawAlgDiagBisectCoreProg cfg.penaltyParams st.pVec st.dPrev dCurr k cfg.rule).run.2.2.2
    at h1
  rw [OpProg.oracleCalls_def, h1, ← OpProg.oracleCalls_def, h2, Nat.add_zero]

private lemma dmadfoStepBisectProg_general_costs {mSel lam n p zPar : ℕ}
    (cfg : MaesParams mSel lam) (hrule : cfg.rule = .general p zPar) (hmSel : mSel ≤ lam)
    (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).arithOps =
      (3 * lam + 4 * mSel + 21) * n + lam ^ 2 +
        k * ((cfg.penaltyParams.order - 1) + 5) +
        (cfg.penaltyParams.order - 2) + 23 ∧
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).storage ≤
      (3 * lam + 13) * n + (2 * lam + mSel + 15) ∧
    (0 < k → (dmadfoStepBisectProg cfg hmSel st fNoisy z k).storage =
      (3 * lam + 13) * n + (2 * lam + mSel + 15)) := by
  obtain ⟨_, ha, hs, _⟩ := dmadfoStepBisectProg_run_aux cfg hmSel st fNoisy z k
  let x := fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
  let perm := selectSortPerm fNoisy x
  let xRecNext := recombPoint cfg.weights (selectedCandidates hmSel perm x)
  let dCurr := recombDir xRecNext st.xRec st.sigma
  obtain ⟨_, hca, hcs_le, hcs_pos, _⟩ :=
    generalUpdateBisectCoreProg_run cfg.penaltyParams.order cfg.penaltyParams.rho
      cfg.penaltyParams.mu st.pVec st.dPrev dCurr k
  have hca' : (rawAlgDiagBisectCoreProg cfg.penaltyParams st.pVec st.dPrev dCurr k
      cfg.rule).arithOps =
      10 * n + k * ((cfg.penaltyParams.order - 1) + 5) +
        (cfg.penaltyParams.order - 2) + 12 := by
    rw [hrule, rawAlgDiagBisectCoreProg_general, OpProg.arithOps_def]
    exact hca
  have hcs_le' : (rawAlgDiagBisectCoreProg cfg.penaltyParams st.pVec st.dPrev dCurr k
      cfg.rule).storage ≤ 3 * n + 10 := by
    rw [hrule, rawAlgDiagBisectCoreProg_general, OpProg.storage_def]
    exact hcs_le
  have hcs_pos' : 0 < k → (rawAlgDiagBisectCoreProg cfg.penaltyParams st.pVec st.dPrev dCurr k
      cfg.rule).storage = 3 * n + 10 := by
    intro hk
    rw [hrule, rawAlgDiagBisectCoreProg_general, OpProg.storage_def]
    exact hcs_pos hk
  dsimp only [x, perm, xRecNext, dCurr] at hca' hcs_le' hcs_pos'
  rw [OpProg.arithOps_def, ha, hca']
  rw [OpProg.storage_def, hs]
  refine ⟨by ring, ?_, fun hk ↦ ?_⟩
  · have hstep : (rawAlgDiagBisectCoreProg cfg.penaltyParams st.pVec st.dPrev
        (recombDir (recombPoint cfg.weights (selectedCandidates hmSel
          (selectSortPerm fNoisy (fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)))
          (fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)))) st.xRec st.sigma)
        k cfg.rule).storage ≤ 3 * n + 10 := hcs_le'
    linarith
  · rw [hcs_pos' hk]
    ring

/-- Benchmark parameter record of order `m` used to extract dimension/population cost formulas
directly from `dmadfoStepBisectProg`. -/
@[expose] def benchCostMaesParams (mSel lam m : ℕ) : MaesParams mSel lam where
  rho := 0
  mu := 1
  weights := fun _ ↦ 0
  cSigma := 0
  dSigma := 1
  eSigma := 1
  pMin := 1
  pMax := 2
  sigmaMin := 1
  sigmaMax := 2
  rule := .general 0 m

/-- Rule of `benchCostMaesParams`. -/
@[simp]
theorem benchCostMaesParams_rule (mSel lam m : ℕ) :
    (benchCostMaesParams mSel lam m).rule = .general 0 m := rfl

/-- Penalty order of `benchCostMaesParams`. -/
@[simp]
theorem benchCostMaesParams_order (mSel lam m : ℕ) :
    (benchCostMaesParams mSel lam m).penaltyParams.order = m := by
  simp [benchCostMaesParams, MaesParams.penaltyParams_def, PenaltyParams.order_def,
    ConjugacyRule.toPenaltyParams_general]

/-- Zero `MaesState` in dimension `n` with `sigma = 1` used to extract cost formulas from
`dmadfoStepBisectProg`. -/
@[expose] def benchZeroMaesState (n : ℕ) : MaesState (Fin n) where
  xRec := 0
  sigma := 1
  pVec := 0
  dPrev := 0
  pSigma := 0

/-- Arithmetic operation count for one general-rule `dmadfoStepBisectProg` iteration in dimension
`n` with `lam` offspring, `mSel ≤ lam` selected candidates, conjugacy order `m`, and `k` scalar
bisection steps, defined directly from `OpProg.arithOps` of `dmadfoStepBisectProg`. -/
@[expose] noncomputable def dmadfoStepArithOps (lam mSel m n k : ℕ) (hmSel : mSel ≤ lam) : ℕ :=
  (dmadfoStepBisectProg (benchCostMaesParams mSel lam m) hmSel
    (benchZeroMaesState n) (fun _ ↦ 0) (fun _ ↦ 0) k).arithOps

/-- Definitional unfolding of `dmadfoStepArithOps`. -/
theorem dmadfoStepArithOps_def (lam mSel m n k : ℕ) (hmSel : mSel ≤ lam) :
    dmadfoStepArithOps lam mSel m n k hmSel =
      (dmadfoStepBisectProg (benchCostMaesParams mSel lam m) hmSel
        (benchZeroMaesState n) (fun _ ↦ 0) (fun _ ↦ 0) k).arithOps :=
  rfl

/-- Exact operation-count formula for `dmadfoStepBisectProg` in the general-rule case. -/
theorem dmadfoStepBisectProg_arithOps_general {mSel lam n p zPar : ℕ}
    (cfg : MaesParams mSel lam) (hrule : cfg.rule = .general p zPar) (hmSel : mSel ≤ lam)
    (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).arithOps =
      dmadfoStepArithOps lam mSel cfg.penaltyParams.order n k hmSel := by
  have h1 := (dmadfoStepBisectProg_general_costs cfg hrule hmSel st fNoisy z k).1
  have h2 := (dmadfoStepBisectProg_general_costs
    (benchCostMaesParams mSel lam cfg.penaltyParams.order)
    (benchCostMaesParams_rule mSel lam cfg.penaltyParams.order)
    hmSel (benchZeroMaesState n) (fun _ ↦ 0) (fun _ ↦ 0) k).1
  rw [benchCostMaesParams_order] at h2
  rw [dmadfoStepArithOps_def, h1, h2]

/-- Exact affine-in-`n` formula for `(dmadfoStepArithOps lam mSel m n k hmSel : ℝ)`, explicitly
displaying polynomial dependence on `lam`, `mSel`, `m`, `n`, and `k`. -/
theorem dmadfoStepArithOps_eq_affine (lam mSel m n k : ℕ) (hmSel : mSel ≤ lam) :
    (dmadfoStepArithOps lam mSel m n k hmSel : ℝ) =
      (3 * (lam : ℝ) + 4 * (mSel : ℝ) + 21) * (n : ℝ) +
        ((lam : ℝ) ^ 2 + (k : ℝ) * (((m - 1 : ℕ) : ℝ) + 5) +
          ((m - 2 : ℕ) : ℝ) + 23) := by
  have h := (dmadfoStepBisectProg_general_costs (benchCostMaesParams mSel lam m)
    (benchCostMaesParams_rule mSel lam m) hmSel (benchZeroMaesState n) (fun _ ↦ 0)
    (fun _ ↦ 0) k).1
  rw [benchCostMaesParams_order] at h
  rw [dmadfoStepArithOps_def, h]
  push_cast
  ring

/-- Non-asymptotic explicit joint polynomial bound on `dmadfoStepArithOps lam mSel m n k hmSel`
without hiding `lam`, `mSel`, `m`, or `k`. -/
theorem dmadfoStepArithOps_le_explicit (lam mSel m n k : ℕ) (hmSel : mSel ≤ lam) :
    dmadfoStepArithOps lam mSel m n k hmSel ≤
      (3 * lam + 4 * mSel + 21) * n + lam ^ 2 + k * (m + 5) + m + 23 := by
  have h := dmadfoStepArithOps_eq_affine lam mSel m n k hmSel
  have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hm2 : ((m - 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 2
  have hle : (dmadfoStepArithOps lam mSel m n k hmSel : ℝ) ≤
      (((3 * lam + 4 * mSel + 21) * n + lam ^ 2 + k * (m + 5) + m + 23 : ℕ) : ℝ) := by
    rw [h]
    push_cast
    nlinarith
  exact_mod_cast hle

/-- Linear `O(n)` arithmetic complexity of `dmadfoStepArithOps lam mSel m n k hmSel` for fixed
`(lam, mSel, m, k)` (as in Section 3 when population sizes and bisection budget are fixed relative
to `n`). -/
theorem dmadfoStepArithOps_isBigO (lam mSel m k : ℕ) (hmSel : mSel ≤ lam) :
    (fun n : ℕ ↦ (dmadfoStepArithOps lam mSel m n k hmSel : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 * (lam : ℝ) + 4 * (mSel : ℝ) + 21 +
      ((lam : ℝ) ^ 2 + (k : ℝ) * (((m - 1 : ℕ) : ℝ) + 5) + ((m - 2 : ℕ) : ℝ) + 23),
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hconst_nn : (0 : ℝ) ≤ (lam : ℝ) ^ 2 +
      (k : ℝ) * (((m - 1 : ℕ) : ℝ) + 5) + ((m - 2 : ℕ) : ℝ) + 23 := by positivity
  rw [dmadfoStepArithOps_eq_affine _ _ _ _ _ hmSel, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- Scalar-entry storage count for one general-rule `dmadfoStepBisectProg` iteration in dimension
`n` with `lam` offspring and `mSel ≤ lam` selected candidates, defined directly from
`OpProg.storage`. -/
@[expose] noncomputable def dmadfoStepStorage (lam mSel n : ℕ) (hmSel : mSel ≤ lam) : ℕ :=
  (dmadfoStepBisectProg (benchCostMaesParams mSel lam 0) hmSel
    (benchZeroMaesState n) (fun _ ↦ 0) (fun _ ↦ 0) 1).storage

/-- Definitional unfolding of `dmadfoStepStorage`. -/
theorem dmadfoStepStorage_def (lam mSel n : ℕ) (hmSel : mSel ≤ lam) :
    dmadfoStepStorage lam mSel n hmSel =
      (dmadfoStepBisectProg (benchCostMaesParams mSel lam 0) hmSel
        (benchZeroMaesState n) (fun _ ↦ 0) (fun _ ↦ 0) 1).storage :=
  rfl

/-- Exact affine-in-`n` formula for `(dmadfoStepStorage lam mSel n hmSel : ℝ)`. -/
theorem dmadfoStepStorage_eq_affine (lam mSel n : ℕ) (hmSel : mSel ≤ lam) :
    (dmadfoStepStorage lam mSel n hmSel : ℝ) =
      (3 * (lam : ℝ) + 13) * (n : ℝ) + (2 * (lam : ℝ) + (mSel : ℝ) + 15) := by
  have h := (dmadfoStepBisectProg_general_costs (benchCostMaesParams mSel lam 0)
    (benchCostMaesParams_rule mSel lam 0) hmSel (benchZeroMaesState n) (fun _ ↦ 0)
    (fun _ ↦ 0) 1).2.2 Nat.one_pos
  rw [dmadfoStepStorage_def, h]
  push_cast
  ring

/-- Storage upper bound: `(dmadfoStepBisectProg cfg hmSel st fNoisy z k).storage ≤
dmadfoStepStorage lam mSel n hmSel` for all general-rule steps and all `k`. -/
theorem dmadfoStepBisectProg_storage_le {mSel lam n p zPar : ℕ}
    (cfg : MaesParams mSel lam) (hrule : cfg.rule = .general p zPar) (hmSel : mSel ≤ lam)
    (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).storage ≤
      dmadfoStepStorage lam mSel n hmSel := by
  have h1 := (dmadfoStepBisectProg_general_costs cfg hrule hmSel st fNoisy z k).2.1
  have h2 : dmadfoStepStorage lam mSel n hmSel = (3 * lam + 13) * n + (2 * lam + mSel + 15) := by
    exact_mod_cast dmadfoStepStorage_eq_affine lam mSel n hmSel
  rw [h2]
  exact h1

/-- Linear `O(n)` storage complexity of `dmadfoStepStorage lam mSel n hmSel` for fixed
`(lam, mSel)`. -/
theorem dmadfoStepStorage_isBigO (lam mSel : ℕ) (hmSel : mSel ≤ lam) :
    (fun n : ℕ ↦ (dmadfoStepStorage lam mSel n hmSel : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 * (lam : ℝ) + 13 + (2 * (lam : ℝ) + (mSel : ℝ) + 15),
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hconst_nn : (0 : ℝ) ≤ 2 * (lam : ℝ) + (mSel : ℝ) + 15 := by positivity
  rw [dmadfoStepStorage_eq_affine _ _ _ hmSel, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- Exact operation count of `dmadfoStepBisectProg` for the closed-form quadratic rule. -/
theorem dmadfoStepBisectProg_arithOps_quad {mSel lam n : ℕ}
    (cfg : MaesParams mSel lam) (hrule : cfg.rule = .quad) (hmSel : mSel ≤ lam)
    (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).arithOps =
      (3 * lam + 4 * mSel + 21) * n + lam ^ 2 + 17 := by
  have ha := (dmadfoStepBisectProg_run_aux cfg hmSel st fNoisy z k).2.1
  let x := fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
  let dCurr := recombDir (recombPoint cfg.weights
    (selectedCandidates hmSel (selectSortPerm fNoisy x) x)) st.xRec st.sigma
  have hcore := quadUpdateCoreProg_run cfg.penaltyParams.rho cfg.penaltyParams.mu
    st.pVec st.dPrev dCurr
  have hca : (rawAlgDiagBisectCoreProg cfg.penaltyParams st.pVec st.dPrev dCurr k
      cfg.rule).arithOps = 10 * n + 6 := by
    rw [hrule, rawAlgDiagBisectCoreProg, OpProg.arithOps_def, hcore]
  dsimp only [x, dCurr] at hca
  rw [OpProg.arithOps_def, ha, hca]
  ring

/-- Exact storage count of `dmadfoStepBisectProg` for the closed-form quadratic rule. -/
theorem dmadfoStepBisectProg_storage_quad {mSel lam n : ℕ}
    (cfg : MaesParams mSel lam) (hrule : cfg.rule = .quad) (hmSel : mSel ≤ lam)
    (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).storage =
      (3 * lam + 13) * n + 2 * lam + mSel + 9 := by
  have hs := (dmadfoStepBisectProg_run_aux cfg hmSel st fNoisy z k).2.2.1
  let x := fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
  let dCurr := recombDir (recombPoint cfg.weights
    (selectedCandidates hmSel (selectSortPerm fNoisy x) x)) st.xRec st.sigma
  have hcore := quadUpdateCoreProg_run cfg.penaltyParams.rho cfg.penaltyParams.mu
    st.pVec st.dPrev dCurr
  have hcs : (rawAlgDiagBisectCoreProg cfg.penaltyParams st.pVec st.dPrev dCurr k
      cfg.rule).storage = 3 * n + 4 := by
    rw [hrule, rawAlgDiagBisectCoreProg, OpProg.storage_def, hcore]
  dsimp only [x, dCurr] at hcs
  rw [OpProg.storage_def, hs, hcs]
  ring

/-- Exact operation count of `dmadfoStepBisectProg` for the closed-form cubic rule. -/
theorem dmadfoStepBisectProg_arithOps_cubic {mSel lam n : ℕ}
    (cfg : MaesParams mSel lam) (hrule : cfg.rule = .cubic) (hmSel : mSel ≤ lam)
    (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).arithOps =
      (3 * lam + 4 * mSel + 21) * n + lam ^ 2 + 29 := by
  have ha := (dmadfoStepBisectProg_run_aux cfg hmSel st fNoisy z k).2.1
  let x := fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
  let dCurr := recombDir (recombPoint cfg.weights
    (selectedCandidates hmSel (selectSortPerm fNoisy x) x)) st.xRec st.sigma
  have hcore := cubicUpdateCoreProg_run cfg.penaltyParams.rho cfg.penaltyParams.mu
    st.pVec st.dPrev dCurr
  have hca : (rawAlgDiagBisectCoreProg cfg.penaltyParams st.pVec st.dPrev dCurr k
      cfg.rule).arithOps = 10 * n + 18 := by
    rw [hrule, rawAlgDiagBisectCoreProg, OpProg.arithOps_def, hcore]
  dsimp only [x, dCurr] at hca
  rw [OpProg.arithOps_def, ha, hca]
  ring

/-- Exact storage count of `dmadfoStepBisectProg` for the closed-form cubic rule. -/
theorem dmadfoStepBisectProg_storage_cubic {mSel lam n : ℕ}
    (cfg : MaesParams mSel lam) (hrule : cfg.rule = .cubic) (hmSel : mSel ≤ lam)
    (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).storage =
      (3 * lam + 13) * n + 2 * lam + mSel + 11 := by
  have hs := (dmadfoStepBisectProg_run_aux cfg hmSel st fNoisy z k).2.2.1
  let x := fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
  let dCurr := recombDir (recombPoint cfg.weights
    (selectedCandidates hmSel (selectSortPerm fNoisy x) x)) st.xRec st.sigma
  have hcore := cubicUpdateCoreProg_run cfg.penaltyParams.rho cfg.penaltyParams.mu
    st.pVec st.dPrev dCurr
  have hcs : (rawAlgDiagBisectCoreProg cfg.penaltyParams st.pVec st.dPrev dCurr k
      cfg.rule).storage = 3 * n + 6 := by
    rw [hrule, rawAlgDiagBisectCoreProg, OpProg.storage_def, hcore]
  dsimp only [x, dCurr] at hcs
  rw [OpProg.storage_def, hs, hcs]
  ring

/-- Uniform storage upper bound across all conjugacy rules (`.quad`, `.cubic`, and `.general`). -/
theorem dmadfoStepBisectProg_storage_le_all {mSel lam n : ℕ}
    (cfg : MaesParams mSel lam) (hmSel : mSel ≤ lam)
    (st : MaesState (Fin n)) (fNoisy : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin lam → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (dmadfoStepBisectProg cfg hmSel st fNoisy z k).storage ≤
      dmadfoStepStorage lam mSel n hmSel := by
  have h2 : dmadfoStepStorage lam mSel n hmSel = (3 * lam + 13) * n + (2 * lam + mSel + 15) := by
    exact_mod_cast dmadfoStepStorage_eq_affine lam mSel n hmSel
  cases hrule : cfg.rule with
  | quad =>
    rw [dmadfoStepBisectProg_storage_quad cfg hrule hmSel st fNoisy z k, h2]
    omega
  | cubic =>
    rw [dmadfoStepBisectProg_storage_cubic cfg hrule hmSel st fNoisy z k, h2]
    omega
  | general p zPar =>
    exact dmadfoStepBisectProg_storage_le cfg hrule hmSel st fNoisy z k

end LinearCost

end Papers.arxiv_2606_20304
