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

public import PaperLib.Optimization.Control.DirectTranscription
public import Papers.arxiv_2607_12109.ProblemSetup

/-!
# Piecewise-Constant Digital Parametrization and CSIP Formulation

Formalizes the uniform piecewise-constant digital parametrization, the affine state response map,
the convex semi-infinite program (CSIP) and its finite-sample relaxations, the canonical quadratic
Tikhonov regularizer, and strict vs. relative Slater feasibility predicates.

## Main declarations

- `Papers.arxiv_2607_12109.isPiecewiseContinuousOn_clampedPiecewiseConstFun`: piecewise continuity
  of uniform clamped piecewise-constant grid controls.
- `Papers.arxiv_2607_12109.ParamSpace`, `Papers.arxiv_2607_12109.paramControlFun`,
  `Papers.arxiv_2607_12109.paramSlackFun`: finite-dimensional control-slack decision space and
  continuous-time embeddings.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.paramStateFun`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.paramStateAffineMap`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.continuousOn_uncurry_paramStateFun`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.continuous_paramStateFun`: affine dependence and joint
  continuity of the parametrized state trajectory.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.paramFeasSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.csipFeasSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.paramObjective`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.csipOptimalValue`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.sampledCsipFeasSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.sampledValueFn`: CSIP feasible sets, objective, and
  sampled value function.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.regParamObjective`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.regSampledValueFn`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.regCsipOptimalValue`,
  `Papers.arxiv_2607_12109.canonicalRegularizer`: Tikhonov-regularized CSIP functionals.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.HasStrictSlater`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.HasRelativeSlater`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.stateSubspace_eq_top_of_hasStrictSlater`: strict
  ambient vs. relative Slater feasibility and collapse of strict Slater onto proper linear
  subspaces.

## Source correspondence

Anchored to `arXiv:2607.12109v1`:
- `Problem_Setup.tex`: Eq. (11)–Eq. (23), Assumption 2.4, Remark 2.5.
- `main_results.tex`: Section 3, Eq. (24)–Eq. (30), Eq. (42)–Eq. (43), Eq. (47).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2607_12109

private lemma continuous_mulVec_ofLp {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    Continuous fun u : EuclideanSpace ℝ (Fin q) ↦ M *ᵥ u.ofLp := by
  refine continuous_pi fun j ↦ ?_
  have hcoord : ∀ i : Fin q, Continuous fun u : EuclideanSpace ℝ (Fin q) ↦ u.ofLp i :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) i
  change Continuous fun u : EuclideanSpace ℝ (Fin q) ↦ ∑ i : Fin q, M j i * WithLp.ofLp u i
  fun_prop

open scoped Matrix.Norms.L2Operator in
private lemma intervalIntegrable_exp_mulVec {dx : ℕ} (A : Matrix (Fin dx) (Fin dx) ℝ)
    {f : ℝ → Fin dx → ℝ} {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hf : IntervalIntegrable f volume 0 T) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ f s) volume 0 t := by
  have hf_sub := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
  have hM : ContinuousOn (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) (uIcc 0 t) :=
    ((continuous_iff_continuousAt.mpr fun x ↦
      (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt).comp
      ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn
  classical
  have heq : (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ f s) = ∑ r : Fin dx, ∑ c : Fin dx,
      fun s ↦ NormedSpace.exp ((t - s) • A) r c • Pi.single r (f s c) := by
    ext s r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun r _ ↦ IntervalIntegrable.sum Finset.univ
    fun c _ ↦ ?_
  let L : (Fin dx → ℝ) →L[ℝ] (Fin dx → ℝ) :=
    (LinearMap.single ℝ (fun _ : Fin dx ↦ ℝ) r).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) c)
  have hMrc : ContinuousOn (fun s ↦ NormedSpace.exp ((t - s) • A) r c) (uIcc 0 t) :=
    ((continuous_apply c).comp
      (continuous_apply r : Continuous fun N : Matrix (Fin dx) (Fin dx) ℝ ↦ N r)).comp_continuousOn
        hM
  have hLint : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : Fin dx ↦ ℝ) r (f s c))
      volume 0 t := ⟨L.integrable_comp hf_sub.1, L.integrable_comp hf_sub.2⟩
  exact hLint.continuousOn_smul hMrc

/-- `Dynamics.clampedPiecewiseConstFun a b N u` (`a < b`, `0 < N`) is piecewise continuous on
`[a, b]`. -/
theorem isPiecewiseContinuousOn_clampedPiecewiseConstFun {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (u : ℕ → E) :
    IsPiecewiseContinuousOn (Dynamics.clampedPiecewiseConstFun a b N u) a b := by
  classical
  refine ⟨?_, Dynamics.gridNodesFinset a b N, fun t ht ↦ ?_⟩
  · have hfin : (((Finset.range N).image u : Finset E) : Set E).Finite := Finset.finite_toSet _
    refine hfin.isBounded.subset ?_
    rintro _ ⟨s, -, rfl⟩
    obtain ⟨k, hk, heq⟩ := Dynamics.clampedPiecewiseConstFun_mem_image hN u s
    rw [heq]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem u (Finset.mem_range.mpr hk))
  · have hta : t ≠ a := fun h ↦ ht.2 (Finset.mem_coe.mpr (Dynamics.mem_gridNodesFinset_iff.mpr
      ⟨0, Nat.zero_le N, h ▸ Dynamics.timeGridNode_zero a b N⟩))
    have htb : t ≠ b := fun h ↦ ht.2 (Finset.mem_coe.mpr (Dynamics.mem_gridNodesFinset_iff.mpr
      ⟨N, le_rfl, h ▸ Dynamics.timeGridNode_eq_right a b hN.ne'⟩))
    have hh : 0 < Dynamics.timeGridStep a b N := Dynamics.timeGridStep_pos hab hN
    let k := ⌊(t - a) / Dynamics.timeGridStep a b N⌋₊
    have hfl_lt : k < N := by
      rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr ht.1.1) hh.le), div_lt_iff₀ hh,
        Dynamics.nat_mul_timeGridStep a b hN.ne']
      linarith [lt_of_le_of_ne ht.1.2 htb]
    have hlo_lt : Dynamics.timeGridNode a b N k < t := by
      refine lt_of_le_of_ne ?_ fun h_eq ↦ ht.2 (Finset.mem_coe.mpr
        (Dynamics.mem_gridNodesFinset_iff.mpr ⟨k, hfl_lt.le, h_eq⟩))
      rw [Dynamics.timeGridNode_apply, ← le_sub_iff_add_le', ← le_div_iff₀ hh]
      exact Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1.1) hh.le)
    have hhi_lt : t < Dynamics.timeGridNode a b N (k + 1) := by
      rw [Dynamics.timeGridNode_apply, ← sub_lt_iff_lt_add', ← div_lt_iff₀ hh,
        Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have heq_ev : Dynamics.clampedPiecewiseConstFun a b N u =ᶠ[𝓝 t] fun _ ↦ u k := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo_lt, hhi_lt⟩] with s hs
      exact Dynamics.clampedPiecewiseConstFun_apply_of_mem_Ico hab hN hfl_lt u
        (Ioo_subset_Ico_self hs)
    exact (continuousAt_const.congr heq_ev.symm).continuousWithinAt

/-! ### 1. Finite Piecewise-Constant Parametrization and CSIP Formulation -/

section ParametrizationAndCSIP

variable {dx du dr m : ℕ}

/-- Finite-dimensional decision space `(α, β)` of dimension `du * N + N`. -/
abbrev ParamSpace (du N : ℕ) : Type :=
  (Fin N → EuclideanSpace ℝ (Fin du)) × (Fin N → ℝ)

/-- Piecewise-constant control trajectory generated by `α : Fin N → ℝ^{du}` on `[0, T]`. -/
@[expose]
noncomputable def paramControlFun (T : ℝ) (N : ℕ)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) (t : ℝ) : EuclideanSpace ℝ (Fin du) :=
  Dynamics.clampedPiecewiseConstFun 0 T N (fun k ↦ if hk : k < N then α ⟨k, hk⟩ else 0) t

/-- Piecewise-constant slack trajectory generated by `β : Fin N → ℝ` on `[0, T]`. -/
@[expose]
noncomputable def paramSlackFun (T : ℝ) (N : ℕ) (β : Fin N → ℝ) (t : ℝ) : ℝ :=
  Dynamics.clampedPiecewiseConstFun 0 T N (fun k ↦ if hk : k < N then β ⟨k, hk⟩ else 0) t

theorem paramControlFun_def (T : ℝ) (N : ℕ) (α : Fin N → EuclideanSpace ℝ (Fin du)) :
    paramControlFun T N α =
      Dynamics.clampedPiecewiseConstFun 0 T N (fun k ↦ if hk : k < N then α ⟨k, hk⟩ else 0) :=
  rfl

theorem paramSlackFun_def (T : ℝ) (N : ℕ) (β : Fin N → ℝ) :
    paramSlackFun T N β =
      Dynamics.clampedPiecewiseConstFun 0 T N (fun k ↦ if hk : k < N then β ⟨k, hk⟩ else 0) :=
  rfl

@[simp]
theorem paramControlFun_one (T : ℝ) (α : Fin 1 → EuclideanSpace ℝ (Fin du)) (t : ℝ) :
    paramControlFun T 1 α t = α 0 := by
  simp [paramControlFun_def, Dynamics.clampedPiecewiseConstFun_apply]

/-- Evaluation of `paramControlFun` on the `k`-th half-open grid interval. -/
theorem paramControlFun_eq_of_mem_Ico {T t : ℝ} {N k : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hk : k < N) (α : Fin N → EuclideanSpace ℝ (Fin du))
    (ht : t ∈ Ico (Dynamics.timeGridNode 0 T N k) (Dynamics.timeGridNode 0 T N (k + 1))) :
    paramControlFun T N α t = α ⟨k, hk⟩ := by
  rw [paramControlFun_def, Dynamics.clampedPiecewiseConstFun_apply_of_mem_Ico hT hN hk _ ht,
    dite_eq_left_of_eq_true (eq_true hk)]

@[simp]
theorem paramControlFun_eq_right {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) :
    paramControlFun T N α T = α ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  rw [paramControlFun_def, Dynamics.clampedPiecewiseConstFun_apply_right hT.ne hN _,
    dite_eq_left_of_eq_true (eq_true (Nat.sub_lt hN zero_lt_one))]

/-- Every value of `paramControlFun T N α` lies in the range of `α`. -/
theorem paramControlFun_mem_range {T : ℝ} {N : ℕ} (hN : 0 < N)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) (t : ℝ) :
    ∃ k : Fin N, paramControlFun T N α t = α k := by
  obtain ⟨k, hk, heq⟩ := Dynamics.clampedPiecewiseConstFun_mem_image hN
    (fun k ↦ if hk : k < N then α ⟨k, hk⟩ else 0) t
  exact ⟨⟨k, hk⟩, by rw [paramControlFun_def, heq, dite_eq_left_of_eq_true (eq_true hk)]⟩

/-- Each coefficient `α k` is attained by `paramControlFun T N α` at a point of `[0, T]`. -/
theorem exists_mem_Icc_paramControlFun_eq {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) (k : Fin N) :
    ∃ t ∈ Icc 0 T, paramControlFun T N α t = α k :=
  ⟨Dynamics.timeGridNode 0 T N k.1, Dynamics.timeGridNode_mem_Icc hT.le k.2.le,
    paramControlFun_eq_of_mem_Ico hT hN k.2 α
      ⟨le_rfl, Dynamics.strictMono_timeGridNode hT hN (Nat.lt_succ_self k.1)⟩⟩

/-- Evaluation of `paramSlackFun` on the `k`-th half-open grid interval. -/
theorem paramSlackFun_eq_of_mem_Ico {T t : ℝ} {N k : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hk : k < N) (β : Fin N → ℝ)
    (ht : t ∈ Ico (Dynamics.timeGridNode 0 T N k) (Dynamics.timeGridNode 0 T N (k + 1))) :
    paramSlackFun T N β t = β ⟨k, hk⟩ := by
  rw [paramSlackFun_def, Dynamics.clampedPiecewiseConstFun_apply_of_mem_Ico hT hN hk _ ht,
    dite_eq_left_of_eq_true (eq_true hk)]

/-- Every value of `paramSlackFun T N β` lies in the range of `β`. -/
theorem paramSlackFun_mem_range {T : ℝ} {N : ℕ} (hN : 0 < N) (β : Fin N → ℝ) (t : ℝ) :
    ∃ k : Fin N, paramSlackFun T N β t = β k := by
  obtain ⟨k, hk, heq⟩ := Dynamics.clampedPiecewiseConstFun_mem_image hN
    (fun k ↦ if hk : k < N then β ⟨k, hk⟩ else 0) t
  exact ⟨⟨k, hk⟩, by rw [paramSlackFun_def, heq, dite_eq_left_of_eq_true (eq_true hk)]⟩

/-- Each coefficient `β k` is attained by `paramSlackFun T N β` at a point of `[0, T]`. -/
theorem exists_mem_Icc_paramSlackFun_eq {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (β : Fin N → ℝ) (k : Fin N) :
    ∃ t ∈ Icc 0 T, paramSlackFun T N β t = β k :=
  ⟨Dynamics.timeGridNode 0 T N k.1, Dynamics.timeGridNode_mem_Icc hT.le k.2.le,
    paramSlackFun_eq_of_mem_Ico hT hN k.2 β
      ⟨le_rfl, Dynamics.strictMono_timeGridNode hT hN (Nat.lt_succ_self k.1)⟩⟩

/-- Piecewise continuity of `paramControlFun T N α` on `[0, T]`. -/
theorem isPiecewiseContinuousOn_paramControlFun {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) :
    IsPiecewiseContinuousOn (paramControlFun T N α) 0 T :=
  isPiecewiseContinuousOn_clampedPiecewiseConstFun hT hN _

/-- Piecewise continuity of `paramSlackFun T N β` on `[0, T]`. -/
theorem isPiecewiseContinuousOn_paramSlackFun {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (β : Fin N → ℝ) :
    IsPiecewiseContinuousOn (paramSlackFun T N β) 0 T :=
  isPiecewiseContinuousOn_clampedPiecewiseConstFun hT hN _

/-- Parametrized state trajectory `x(t; x₀, α)` driven by `paramControlFun P.T N α`. -/
@[expose]
noncomputable def AnnularLinearOCP.paramStateFun (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) (t : ℝ) : EuclideanSpace ℝ (Fin dx) :=
  P.stateTrajectory x0 (paramControlFun P.T N α) t

theorem AnnularLinearOCP.paramStateFun_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) (t : ℝ) :
    P.paramStateFun x0 N α t = P.stateTrajectory x0 (paramControlFun P.T N α) t := rfl

private noncomputable def basisControlVec {du N : ℕ} (j : Fin N) (i : Fin du) :
    Fin N → EuclideanSpace ℝ (Fin du) :=
  fun k ↦ if k = j then EuclideanSpace.single i (1 : ℝ) else 0

private noncomputable def basisForcingFun (P : AnnularLinearOCP dx du dr m) (N : ℕ)
    (j : Fin N) (i : Fin du) (τ : ℝ) : Fin dx → ℝ :=
  P.B *ᵥ (paramControlFun P.T N (basisControlVec j i) τ).ofLp

private lemma paramControlFun_decomp {du : ℕ} (T : ℝ) {N : ℕ} (hN : 0 < N)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) (τ : ℝ) :
    (paramControlFun T N α τ).ofLp = ∑ j : Fin N, ∑ i : Fin du,
      (α j).ofLp i • (paramControlFun T N (basisControlVec j i) τ).ofLp := by
  classical
  let k := min ⌊(τ - 0) / Dynamics.timeGridStep 0 T N⌋₊ (N - 1)
  have hk : k < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)
  have hα : (paramControlFun T N α τ).ofLp = (α ⟨k, hk⟩).ofLp := by
    rw [paramControlFun_def, Dynamics.clampedPiecewiseConstFun_apply,
      dite_eq_left_of_eq_true (eq_true hk)]
  have hbas : ∀ (j : Fin N) (i : Fin du),
      (paramControlFun T N (basisControlVec j i) τ).ofLp = (basisControlVec j i ⟨k, hk⟩).ofLp :=
    fun j i ↦ by
      rw [paramControlFun_def, Dynamics.clampedPiecewiseConstFun_apply,
        dite_eq_left_of_eq_true (eq_true hk)]
  rw [hα]; simp_rw [hbas]
  ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisControlVec]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp [EuclideanSpace.single]
  · intro j _ hjk; simp [hjk.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private noncomputable def zeroForceTrajectory (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (t : ℝ) : EuclideanSpace ℝ (Fin dx) :=
  WithLp.toLp 2 (Matrix.linearVariationOfConstants P.A (fun _ ↦ P.v.ofLp) 0 x0.ofLp t)

private noncomputable def basisStateResponse (P : AnnularLinearOCP dx du dr m) (N : ℕ)
    (j : Fin N) (i : Fin du) (t : ℝ) : EuclideanSpace ℝ (Fin dx) :=
  WithLp.toLp 2 (∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ)

private lemma intervalIntegrable_basisForcing (P : AnnularLinearOCP dx du dr m)
    (hT : 0 < P.T) {N : ℕ} (hN : 0 < N) (j : Fin N) (i : Fin du) :
    IntervalIntegrable (basisForcingFun P N j i) volume 0 P.T :=
  ((isPiecewiseContinuousOn_paramControlFun hT hN (basisControlVec j i)).comp_continuousOn
    (mapsTo_univ _ _) isClosed_univ (continuous_mulVec_ofLp P.B).continuousOn).intervalIntegrable
      hT.le

private lemma basisStateResponse_eq_linearVariationOfConstants (P : AnnularLinearOCP dx du dr m)
    (N : ℕ) (j : Fin N) (i : Fin du) (t : ℝ) :
    (basisStateResponse P N j i t).ofLp =
      Matrix.linearVariationOfConstants P.A (basisForcingFun P N j i) 0 0 t := by
  simp [basisStateResponse, Matrix.linearVariationOfConstants_def]

private lemma paramStateFun_decomp (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hT : 0 < P.T) (hN : 0 < N)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    P.paramStateFun x0 N α t = zeroForceTrajectory P x0 t +
      ∑ j : Fin N, ∑ i : Fin du, (α j).ofLp i • basisStateResponse P N j i t := by
  have hbas_int (j : Fin N) (i : Fin du) : IntervalIntegrable
      (fun τ ↦ NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ) volume 0 t :=
    intervalIntegrable_exp_mulVec P.A hT.le ht (intervalIntegrable_basisForcing P hT hN j i)
  have hv_int : IntervalIntegrable
      (fun τ ↦ NormedSpace.exp ((t - τ) • P.A) *ᵥ P.v.ofLp) volume 0 t :=
    intervalIntegrable_exp_mulVec P.A hT.le ht intervalIntegrable_const
  have h_pt (τ : ℝ) :
      NormedSpace.exp ((t - τ) • P.A) *ᵥ (P.B *ᵥ (paramControlFun P.T N α τ).ofLp + P.v.ofLp) =
        NormedSpace.exp ((t - τ) • P.A) *ᵥ P.v.ofLp +
          ∑ j : Fin N, ∑ i : Fin du,
            (α j).ofLp i • (NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ) := by
    rw [paramControlFun_decomp P.T hN α τ, Matrix.mulVec_sum, Matrix.mulVec_add,
      Matrix.mulVec_sum, add_comm]
    congr 1; simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul]; rfl
  apply (WithLp.equiv 2 (Fin dx → ℝ)).injective
  rw [WithLp.equiv_apply, WithLp.equiv_apply, WithLp.ofLp_add]
  have hsum_ofLp : (∑ j : Fin N, ∑ i : Fin du, (α j).ofLp i • basisStateResponse P N j i t).ofLp =
      ∑ j : Fin N, ∑ i : Fin du, (α j).ofLp i • (basisStateResponse P N j i t).ofLp := by
    ext r; simp
  rw [hsum_ofLp, AnnularLinearOCP.paramStateFun_def, AnnularLinearOCP.stateTrajectory_ofLp,
    Matrix.linearVariationOfConstants_def, zeroForceTrajectory,
    Matrix.linearVariationOfConstants_def]
  simp_rw [basisStateResponse]
  have hrow_int (j : Fin N) : IntervalIntegrable (fun τ ↦ ∑ i : Fin du, (α j).ofLp i •
      (NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ)) volume 0 t := by
    have heq : (fun τ ↦ ∑ i : Fin du, (α j).ofLp i •
        (NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ)) =
        ∑ i : Fin du, (α j).ofLp i •
          (fun τ ↦ NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ) := by
      funext τ; simp
    rw [heq]; exact IntervalIntegrable.sum Finset.univ fun i _ ↦ (hbas_int j i).smul ((α j).ofLp i)
  have hsum_int : IntervalIntegrable (fun τ ↦ ∑ j : Fin N, ∑ i : Fin du, (α j).ofLp i •
      (NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ)) volume 0 t := by
    have heq : (fun τ ↦ ∑ j : Fin N, ∑ i : Fin du, (α j).ofLp i •
        (NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ)) =
        ∑ j : Fin N, fun τ ↦ ∑ i : Fin du, (α j).ofLp i •
          (NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ) := by
      funext τ; simp
    rw [heq]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hrow_int j
  rw [intervalIntegral.integral_congr (a := (0 : ℝ)) (b := t) (μ := volume) fun τ _ ↦ h_pt τ,
    intervalIntegral.integral_add hv_int hsum_int,
    intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun j τ ↦ ∑ i : Fin du, (α j).ofLp i •
        (NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ)) fun j _ ↦ hrow_int j]
  have hinner (j : Fin N) :
      (∫ τ in (0 : ℝ)..t, ∑ i : Fin du, (α j).ofLp i •
        (NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ)) =
        ∑ i : Fin du, (α j).ofLp i • (∫ τ in (0 : ℝ)..t,
          NormedSpace.exp ((t - τ) • P.A) *ᵥ basisForcingFun P N j i τ) := by
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun i τ ↦ (α j).ofLp i • (NormedSpace.exp ((t - τ) • P.A) *ᵥ
        basisForcingFun P N j i τ)) fun i _ ↦ (hbas_int j i).smul ((α j).ofLp i)]
    exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_smul _ _
  simp_rw [hinner]; abel

private lemma paramStateFun_sub_zero (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hT : 0 < P.T) (hN : 0 < N)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    P.paramStateFun x0 N α t - P.paramStateFun x0 N 0 t =
      ∑ j : Fin N, ∑ i : Fin du, (α j).ofLp i • basisStateResponse P N j i t := by
  rw [paramStateFun_decomp P x0 hT hN α ht, paramStateFun_decomp P x0 hT hN 0 ht]
  have h0 : (∑ j : Fin N, ∑ i : Fin du, ((0 : Fin N → EuclideanSpace ℝ (Fin du)) j).ofLp i •
      basisStateResponse P N j i t) = 0 := by simp
  rw [h0, add_zero, add_sub_cancel_left]

private lemma paramStateFun_add (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hT : 0 < P.T) (hN : 0 < N)
    (α₁ α₂ : Fin N → EuclideanSpace ℝ (Fin du)) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    P.paramStateFun x0 N (α₁ + α₂) t =
      (P.paramStateFun x0 N α₁ t - P.paramStateFun x0 N 0 t) + P.paramStateFun x0 N α₂ t := by
  rw [paramStateFun_decomp P x0 hT hN (α₁ + α₂) ht, paramStateFun_sub_zero P x0 hT hN α₁ ht,
    paramStateFun_decomp P x0 hT hN α₂ ht]
  simp only [Pi.add_apply, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- The affine map `α ↦ P.paramStateFun x0 N α t` for fixed `t ∈ [0, P.T]`. -/
@[expose]
noncomputable def AnnularLinearOCP.paramStateAffineMap (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hT : 0 < P.T) (hN : 0 < N)
    (t : ℝ) (ht : t ∈ Icc 0 P.T) :
    (Fin N → EuclideanSpace ℝ (Fin du)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin dx) where
  toFun α := P.paramStateFun x0 N α t
  linear :=
    { toFun := fun α ↦ P.paramStateFun x0 N α t - P.paramStateFun x0 N 0 t
      map_add' := fun α₁ α₂ ↦ by
        rw [paramStateFun_sub_zero P x0 hT hN (α₁ + α₂) ht,
          paramStateFun_sub_zero P x0 hT hN α₁ ht, paramStateFun_sub_zero P x0 hT hN α₂ ht]
        simp only [Pi.add_apply, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c α ↦ by
        rw [paramStateFun_sub_zero P x0 hT hN (c • α) ht, paramStateFun_sub_zero P x0 hT hN α ht]
        simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl }
  map_vadd' α₁ α₂ := by rw [vadd_eq_add, vadd_eq_add, paramStateFun_add P x0 hT hN α₂ α₁ ht]; rfl

@[simp, grind =]
theorem AnnularLinearOCP.paramStateAffineMap_apply (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hT : 0 < P.T) (hN : 0 < N)
    (t : ℝ) (ht : t ∈ Icc 0 P.T) (α : Fin N → EuclideanSpace ℝ (Fin du)) :
    P.paramStateAffineMap x0 hT hN t ht α = P.paramStateFun x0 N α t := rfl

/-- Joint continuity of `(t, α) ↦ P.paramStateFun x0 N α t` on `Icc 0 P.T ×ˢ Set.univ`. -/
theorem AnnularLinearOCP.continuousOn_uncurry_paramStateFun (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hT : 0 < P.T) (hN : 0 < N) :
    ContinuousOn (fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin du)) ↦ P.paramStateFun x0 N p.2 p.1)
      (Icc 0 P.T ×ˢ Set.univ) := by
  have hzero_cont : ContinuousOn (zeroForceTrajectory P x0) (Icc 0 P.T) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin dx ↦ ℝ)).comp_continuousOn
      (Matrix.continuousOn_linearVariationOfConstants P.A x0.ofLp hT.le intervalIntegrable_const)
  have hbas_cont (j : Fin N) (i : Fin du) :
      ContinuousOn (basisStateResponse P N j i) (Icc 0 P.T) := by
    have hcont := Matrix.continuousOn_linearVariationOfConstants P.A 0 hT.le
      (intervalIntegrable_basisForcing P hT hN j i)
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin dx ↦ ℝ)).comp_continuousOn hcont).congr
      fun t _ ↦ (WithLp.equiv 2 (Fin dx → ℝ)).injective
        (basisStateResponse_eq_linearVariationOfConstants P N j i t)
  let F : ℝ × (Fin N → EuclideanSpace ℝ (Fin du)) → EuclideanSpace ℝ (Fin dx) :=
    fun p ↦ zeroForceTrajectory P x0 p.1 +
      ∑ j : Fin N, ∑ i : Fin du, (p.2 j).ofLp i • basisStateResponse P N j i p.1
  have hF_cont : ContinuousOn F (Icc 0 P.T ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin du)) ↦
        zeroForceTrajectory P x0 p.1) (Icc 0 P.T ×ˢ Set.univ) :=
      hzero_cont.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
    have h2 : ContinuousOn (fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin du)) ↦
        ∑ j : Fin N, ∑ i : Fin du, (p.2 j).ofLp i • basisStateResponse P N j i p.1)
        (Icc 0 P.T ×ˢ Set.univ) := by
      have hterm (j : Fin N) (i : Fin du) : ContinuousOn
          (fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin du)) ↦
            (p.2 j).ofLp i • basisStateResponse P N j i p.1) (Icc 0 P.T ×ˢ Set.univ) := by
        have hcoord : Continuous fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin du)) ↦ (p.2 j).ofLp i :=
          (PiLp.continuous_apply 2 (fun _ : Fin du ↦ ℝ) i).comp
            ((continuous_apply j).comp continuous_snd)
        exact hcoord.continuousOn.smul
          ((hbas_cont j i).comp continuous_fst.continuousOn (fun p hp ↦ hp.1))
      fun_prop
    exact h1.add h2
  exact hF_cont.congr fun p hp ↦ paramStateFun_decomp P x0 hT hN p.2 hp.1

/-- Continuity of `α ↦ P.paramStateFun x0 N α t` for fixed `t ∈ Icc 0 P.T`. -/
theorem AnnularLinearOCP.continuous_paramStateFun (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hT : 0 < P.T) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    Continuous fun α : Fin N → EuclideanSpace ℝ (Fin du) ↦ P.paramStateFun x0 N α t :=
  continuous_iff_continuousAt.mpr fun _ ↦
    ((P.continuousOn_uncurry_paramStateFun x0 hT hN).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun β _ ↦ ⟨ht, mem_univ β⟩)).continuousAt univ_mem

/-- The admissible parameter set `𝒮_{u,s}` enforcing control and slack bounds on each interval. -/
@[expose]
def AnnularLinearOCP.paramFeasSet (P : AnnularLinearOCP dx du dr m) (N : ℕ) :
    Set (ParamSpace du N) :=
  { w | ∀ k : Fin N, w.2 k ∈ Icc P.rho1 P.rho2 ∧
    (∀ j : Fin m, (P.C *ᵥ (w.1 k).ofLp) j ≤ P.d j) ∧ P.kappa (w.1 k) ≤ w.2 k }

theorem AnnularLinearOCP.paramFeasSet_def (P : AnnularLinearOCP dx du dr m) (N : ℕ) :
    P.paramFeasSet N = { w : ParamSpace du N | ∀ k : Fin N, w.2 k ∈ Icc P.rho1 P.rho2 ∧
      (∀ j : Fin m, (P.C *ᵥ (w.1 k).ofLp) j ≤ P.d j) ∧ P.kappa (w.1 k) ≤ w.2 k } := rfl

@[simp, grind =]
theorem AnnularLinearOCP.mem_paramFeasSet_iff {P : AnnularLinearOCP dx du dr m} {N : ℕ}
    {w : ParamSpace du N} :
    w ∈ P.paramFeasSet N ↔ ∀ k : Fin N, w.2 k ∈ Icc P.rho1 P.rho2 ∧
      (∀ j : Fin m, (P.C *ᵥ (w.1 k).ofLp) j ≤ P.d j) ∧ P.kappa (w.1 k) ≤ w.2 k := Iff.rfl

/-- Equivalence between finite parameter feasibility `w ∈ P.paramFeasSet N` and pointwise
continuous-time control–slack feasibility on `[0, P.T]` (`0 < P.T`, `0 < N`). -/
theorem AnnularLinearOCP.mem_paramFeasSet_iff_forall_mem_Icc
    {P : AnnularLinearOCP dx du dr m} (hT : 0 < P.T) {N : ℕ} (hN : 0 < N)
    {w : ParamSpace du N} :
    w ∈ P.paramFeasSet N ↔ ∀ t ∈ Icc 0 P.T,
      paramSlackFun P.T N w.2 t ∈ Icc P.rho1 P.rho2 ∧
      (∀ j : Fin m, (P.C *ᵥ (paramControlFun P.T N w.1 t).ofLp) j ≤ P.d j) ∧
      P.kappa (paramControlFun P.T N w.1 t) ≤ paramSlackFun P.T N w.2 t := by
  refine ⟨fun hw t _ ↦ ?_, fun ht k ↦ ?_⟩
  · obtain ⟨k, hk, heq⟩ := Dynamics.clampedPiecewiseConstFun_mem_image hN
      (fun j ↦ if hj : j < N then (w.1 ⟨j, hj⟩, w.2 ⟨j, hj⟩) else (0, 0)) t
    have hfst : paramControlFun P.T N w.1 t = w.1 ⟨k, hk⟩ := by
      have hev : paramControlFun P.T N w.1 t =
          (Dynamics.clampedPiecewiseConstFun 0 P.T N
            (fun j ↦ if hj : j < N then (w.1 ⟨j, hj⟩, w.2 ⟨j, hj⟩) else (0, 0)) t).1 := by
        simp only [paramControlFun_def, Dynamics.clampedPiecewiseConstFun_apply]
        split_ifs <;> rfl
      rw [hev, heq, dite_eq_left_of_eq_true (eq_true hk)]
    have hsnd : paramSlackFun P.T N w.2 t = w.2 ⟨k, hk⟩ := by
      have hev : paramSlackFun P.T N w.2 t =
          (Dynamics.clampedPiecewiseConstFun 0 P.T N
            (fun j ↦ if hj : j < N then (w.1 ⟨j, hj⟩, w.2 ⟨j, hj⟩) else (0, 0)) t).2 := by
        simp only [paramSlackFun_def, Dynamics.clampedPiecewiseConstFun_apply]
        split_ifs <;> rfl
      rw [hev, heq, dite_eq_left_of_eq_true (eq_true hk)]
    rw [hfst, hsnd]; exact hw ⟨k, hk⟩
  · let t := Dynamics.timeGridNode 0 P.T N k.1
    have ht_ico : t ∈ Ico (Dynamics.timeGridNode 0 P.T N k.1)
        (Dynamics.timeGridNode 0 P.T N (k.1 + 1)) :=
      ⟨le_rfl, Dynamics.strictMono_timeGridNode hT hN (Nat.lt_succ_self k.1)⟩
    simpa [paramControlFun_eq_of_mem_Ico hT hN k.2 w.1 ht_ico,
      paramSlackFun_eq_of_mem_Ico hT hN k.2 w.2 ht_ico] using
      ht t (Dynamics.timeGridNode_mem_Icc hT.le k.2.le)

/-- Compactness of `P.paramFeasSet N` under `P.IsRegular`. -/
theorem AnnularLinearOCP.isCompact_paramFeasSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (N : ℕ) : IsCompact (P.paramFeasSet N) := by
  have hrow_cont (k : Fin N) (j : Fin m) :
      Continuous fun w : ParamSpace du N ↦ (P.C *ᵥ (w.1 k).ofLp) j :=
    (continuous_apply j).comp ((continuous_mulVec_ofLp P.C).comp
      ((continuous_apply k).comp continuous_fst))
  have hclosed : IsClosed (P.paramFeasSet N) := by
    have heq : P.paramFeasSet N = ⋂ k : Fin N,
        ((fun w : ParamSpace du N ↦ w.2 k) ⁻¹' Icc P.rho1 P.rho2) ∩
        (⋂ j : Fin m, (fun w : ParamSpace du N ↦ (P.C *ᵥ (w.1 k).ofLp) j) ⁻¹' Iic (P.d j)) ∩
        ((fun w : ParamSpace du N ↦ P.kappa (w.1 k) - w.2 k) ⁻¹' Iic 0) := by
      ext w; simp only [mem_paramFeasSet_iff, mem_iInter, mem_inter_iff, mem_preimage, mem_Iic,
        sub_nonpos]
      exact ⟨fun hw k ↦ ⟨⟨(hw k).1, (hw k).2.1⟩, (hw k).2.2⟩,
        fun hw k ↦ ⟨(hw k).1.1, (hw k).1.2, (hw k).2⟩⟩
    have hsnd_cont (k : Fin N) : Continuous fun w : ParamSpace du N ↦ w.2 k :=
      (continuous_apply k).comp continuous_snd
    have hdiff_cont (k : Fin N) : Continuous fun w : ParamSpace du N ↦ P.kappa (w.1 k) - w.2 k :=
      (hP.continuous_kappa.comp ((continuous_apply k).comp continuous_fst)).sub (hsnd_cont k)
    rw [heq]
    refine isClosed_iInter fun k ↦ ?_
    have h1 : IsClosed ((fun w : ParamSpace du N ↦ w.2 k) ⁻¹' Icc P.rho1 P.rho2) :=
      isClosed_Icc.preimage (hsnd_cont k)
    have h2 : IsClosed
        (⋂ j : Fin m, (fun w : ParamSpace du N ↦ (P.C *ᵥ (w.1 k).ofLp) j) ⁻¹' Iic (P.d j)) :=
      isClosed_iInter fun j ↦ isClosed_Iic.preimage (hrow_cont k j)
    have h3 : IsClosed ((fun w : ParamSpace du N ↦ P.kappa (w.1 k) - w.2 k) ⁻¹' Iic 0) :=
      isClosed_Iic.preimage (hdiff_cont k)
    exact (h1.inter h2).inter h3
  obtain ⟨R, hR⟩ := hP.nearMonotone_kappa (P.rho2 + 1)
  refine (isCompact_closedBall (0 : ParamSpace du N) (max (max R 0) P.rho2)).of_isClosed_subset
    hclosed fun w hw ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  have hnn : 0 ≤ max (max R 0) P.rho2 := (le_max_right R 0).trans (le_max_left _ _)
  refine ⟨?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg hnn]
    intro k; by_contra hgt; push Not at hgt
    have hge := hR (w.1 k) ((le_max_left R 0).trans ((le_max_left _ P.rho2).trans hgt.le))
    linarith [(hw k).1.2, (hw k).2.2]
  · rw [pi_norm_le_iff_of_nonneg hnn]
    intro k; rw [Real.norm_eq_abs, abs_le]
    have hrho2_le : P.rho2 ≤ max (max R 0) P.rho2 := le_max_right _ _
    exact ⟨by linarith [(hw k).1.1, hP.rho1_pos, hP.rho1_lt_rho2, hrho2_le],
      (hw k).1.2.trans hrho2_le⟩

/-- Convexity of `P.paramFeasSet N` under `P.IsRegular`. -/
theorem AnnularLinearOCP.convex_paramFeasSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (N : ℕ) : Convex ℝ (P.paramFeasSet N) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab k
  have h1 := hw₁ k; have h2 := hw₂ k
  refine ⟨⟨?_, ?_⟩, fun j ↦ ?_, ?_⟩
  · change P.rho1 ≤ a * w₁.2 k + b * w₂.2 k
    calc P.rho1 = a * P.rho1 + b * P.rho1 := by rw [← add_mul, hab, one_mul]
      _ ≤ a * w₁.2 k + b * w₂.2 k :=
        add_le_add (mul_le_mul_of_nonneg_left h1.1.1 ha) (mul_le_mul_of_nonneg_left h2.1.1 hb)
  · change a * w₁.2 k + b * w₂.2 k ≤ P.rho2
    calc a * w₁.2 k + b * w₂.2 k ≤ a * P.rho2 + b * P.rho2 :=
        add_le_add (mul_le_mul_of_nonneg_left h1.1.2 ha) (mul_le_mul_of_nonneg_left h2.1.2 hb)
      _ = P.rho2 := by rw [← add_mul, hab, one_mul]
  · change (P.C *ᵥ (a • w₁.1 k + b • w₂.1 k).ofLp) j ≤ P.d j
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (P.C *ᵥ (w₁.1 k).ofLp) j + b * (P.C *ᵥ (w₂.1 k).ofLp) j ≤
        a * P.d j + b * P.d j :=
        add_le_add (mul_le_mul_of_nonneg_left (h1.2.1 j) ha)
          (mul_le_mul_of_nonneg_left (h2.2.1 j) hb)
      _ = P.d j := by rw [← add_mul, hab, one_mul]
  · have hkc := hP.convexOn_kappa.2 (mem_univ (w₁.1 k)) (mem_univ (w₂.1 k)) ha hb hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hkc ⊢
    exact hkc.trans (add_le_add (mul_le_mul_of_nonneg_left h1.2.2 ha)
      (mul_le_mul_of_nonneg_left h2.2.2 hb))

/-- The full semi-infinite CSIP feasible set enforcing terminal equality and continuous-time
state subspace containment on `[0, P.T]`. -/
@[expose]
def AnnularLinearOCP.csipFeasSet (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) : Set (ParamSpace du N) :=
  { w ∈ P.paramFeasSet N | P.rF (P.paramStateFun x0 N w.1 P.T) = 0 ∧
      ∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w.1 t ∈ P.stateSubspace }

theorem AnnularLinearOCP.csipFeasSet_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) :
    P.csipFeasSet x0 N = { w ∈ P.paramFeasSet N | P.rF (P.paramStateFun x0 N w.1 P.T) = 0 ∧
      ∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w.1 t ∈ P.stateSubspace } := rfl

@[simp, grind =]
theorem AnnularLinearOCP.mem_csipFeasSet_iff {P : AnnularLinearOCP dx du dr m}
    {x0 : EuclideanSpace ℝ (Fin dx)} {N : ℕ} {w : ParamSpace du N} :
    w ∈ P.csipFeasSet x0 N ↔ w ∈ P.paramFeasSet N ∧ P.rF (P.paramStateFun x0 N w.1 P.T) = 0 ∧
      ∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w.1 t ∈ P.stateSubspace := Iff.rfl

/-- Every `w = (α, β) ∈ P.csipFeasSet x0 N` induces a relaxed-feasible pair for the convexified
optimal control problem. -/
theorem AnnularLinearOCP.isRelaxedFeasible_of_mem_csipFeasSet
    {P : AnnularLinearOCP dx du dr m} (hT : 0 < P.T) {N : ℕ} (hN : 0 < N)
    {x0 : EuclideanSpace ℝ (Fin dx)} {w : ParamSpace du N} (hw : w ∈ P.csipFeasSet x0 N) :
    P.IsRelaxedFeasible x0 (paramControlFun P.T N w.1) (paramSlackFun P.T N w.2) :=
  ⟨isPiecewiseContinuousOn_paramControlFun hT hN w.1,
    isPiecewiseContinuousOn_paramSlackFun hT hN w.2, hw.2.1, hw.2.2,
    (P.mem_paramFeasSet_iff_forall_mem_Icc hT hN).mp hw.1⟩

/-- The parametrized objective `F_◦^d(x₀, α, β) = c_F(x(T; x₀, α)) + (T / N) ∑ c(β_k)`. -/
@[expose]
noncomputable def AnnularLinearOCP.paramObjective (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (w : ParamSpace du N) : ℝ :=
  P.cF (P.paramStateFun x0 N w.1 P.T) + (P.T / (N : ℝ)) * ∑ k : Fin N, P.c (w.2 k)

theorem AnnularLinearOCP.paramObjective_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (w : ParamSpace du N) :
    P.paramObjective x0 N w =
      P.cF (P.paramStateFun x0 N w.1 P.T) + (P.T / (N : ℝ)) * ∑ k : Fin N, P.c (w.2 k) := rfl

/-- Equivalence between `P.paramObjective` and `P.relaxedCost` along `(paramControlFun,
paramSlackFun)` (`0 < N`). -/
theorem AnnularLinearOCP.paramObjective_eq_relaxedCost (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) (w : ParamSpace du N) :
    P.paramObjective x0 N w =
      P.relaxedCost x0 (paramControlFun P.T N w.1) (paramSlackFun P.T N w.2) := by
  rw [paramObjective_def, relaxedCost_def, paramStateFun_def]
  congr 1
  have hint := Dynamics.integral_comp_clampedPiecewiseConstFun 0 P.T hN
    (fun k ↦ if hk : k < N then w.2 ⟨k, hk⟩ else 0) P.c
  rw [paramSlackFun_def, hint, smul_eq_mul, Dynamics.timeGridStep_apply, sub_zero]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ P.c (if hk : k < N then w.2 ⟨k, hk⟩ else 0)) N]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]

/-- Continuity of `P.paramObjective x0 N` on `P.paramFeasSet N` (`P.IsRegular`, `0 < N`). -/
theorem AnnularLinearOCP.continuousOn_paramObjective {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    ContinuousOn (P.paramObjective x0 N) (P.paramFeasSet N) := by
  have hstate : Continuous fun w : ParamSpace du N ↦ P.paramStateFun x0 N w.1 P.T :=
    (P.continuous_paramStateFun x0 hP.T_pos hN (right_mem_Icc.mpr hP.T_pos.le)).comp
      continuous_fst
  have hcF : Continuous fun w : ParamSpace du N ↦ P.cF (P.paramStateFun x0 N w.1 P.T) :=
    ((P.cF.linear.continuous_of_finiteDimensional.comp
      (hstate.sub (continuous_const (y := (0 : EuclideanSpace ℝ (Fin dx)))))).add
        (continuous_const (y := P.cF 0))).congr fun w ↦ by
      change P.cF.linear (P.paramStateFun x0 N w.1 P.T - 0) + P.cF 0 =
        P.cF (P.paramStateFun x0 N w.1 P.T)
      rw [← vsub_eq_sub, P.cF.linear_apply_vsub, vsub_eq_sub, sub_add_cancel]
  have hsum : ContinuousOn (fun w : ParamSpace du N ↦ ∑ k : Fin N, P.c (w.2 k))
      (P.paramFeasSet N) := by
    have hterm (k : Fin N) : ContinuousOn (fun w : ParamSpace du N ↦ P.c (w.2 k))
        (P.paramFeasSet N) :=
      hP.continuousOn_c.comp ((continuous_apply k).comp continuous_snd).continuousOn
        fun w hw ↦ le_trans hP.rho1_pos.le (hw k).1.1
    fun_prop
  exact hcF.continuousOn.add (continuousOn_const.mul hsum)

/-- Convexity of `P.paramObjective x0 N` on `P.paramFeasSet N` (`P.IsRegular`, `0 < N`). -/
theorem AnnularLinearOCP.convexOn_paramObjective {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    ConvexOn ℝ (P.paramFeasSet N) (P.paramObjective x0 N) := by
  refine ⟨P.convex_paramFeasSet hP N, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  let A_aff :=
    P.cF.comp (P.paramStateAffineMap x0 hP.T_pos hN P.T (right_mem_Icc.mpr hP.T_pos.le))
  have hb_eq : b = 1 - a := by linarith
  have haff_line : A_aff (a • w₁.1 + b • w₂.1) = a * A_aff w₁.1 + b * A_aff w₂.1 := by
    have hline : a • w₁.1 + b • w₂.1 = AffineMap.lineMap w₂.1 w₁.1 a := by
      rw [AffineMap.lineMap_apply_module, hb_eq, add_comm]
    rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul,
      hb_eq]
    ring
  have haff : P.cF (P.paramStateFun x0 N (a • w₁ + b • w₂).1 P.T) =
      a * P.cF (P.paramStateFun x0 N w₁.1 P.T) + b * P.cF (P.paramStateFun x0 N w₂.1 P.T) := by
    simpa only [A_aff, AffineMap.comp_apply, paramStateAffineMap_apply, Prod.fst_add,
      Prod.smul_fst] using haff_line
  have hsum : ∑ k : Fin N, P.c ((a • w₁ + b • w₂).2 k) ≤
      a * ∑ k : Fin N, P.c (w₁.2 k) + b * ∑ k : Fin N, P.c (w₂.2 k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa [smul_eq_mul] using hP.convexOn_c.2 (le_trans hP.rho1_pos.le (hw₁ k).1.1)
      (le_trans hP.rho1_pos.le (hw₂ k).1.1) ha hb hab
  have hTN : 0 ≤ P.T / (N : ℝ) := div_nonneg hP.T_pos.le (Nat.cast_nonneg N)
  simp only [paramObjective_def, smul_eq_mul]; nlinarith

/-- Optimal value `F_◦^*(x₀)` of the full semi-infinite CSIP. -/
@[expose]
noncomputable def AnnularLinearOCP.csipOptimalValue (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) : ℝ :=
  sInf (P.paramObjective x0 N '' P.csipFeasSet x0 N)

theorem AnnularLinearOCP.csipOptimalValue_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) :
    P.csipOptimalValue x0 N = sInf (P.paramObjective x0 N '' P.csipFeasSet x0 N) := rfl

/-- Sampled CSIP feasible set at `Ntilde = du * N + N` time instants `Tseq`. -/
@[expose]
def AnnularLinearOCP.sampledCsipFeasSet (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (Tseq : Fin (du * N + N) → ℝ) :
    Set (ParamSpace du N) :=
  { w ∈ P.paramFeasSet N | P.rF (P.paramStateFun x0 N w.1 P.T) = 0 ∧
      ∀ i : Fin (du * N + N), P.paramStateFun x0 N w.1 (Tseq i) ∈ P.stateSubspace }

theorem AnnularLinearOCP.sampledCsipFeasSet_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (Tseq : Fin (du * N + N) → ℝ) :
    P.sampledCsipFeasSet x0 N Tseq = { w ∈ P.paramFeasSet N |
      P.rF (P.paramStateFun x0 N w.1 P.T) = 0 ∧
      ∀ i : Fin (du * N + N), P.paramStateFun x0 N w.1 (Tseq i) ∈ P.stateSubspace } := rfl

@[simp, grind =]
theorem AnnularLinearOCP.mem_sampledCsipFeasSet_iff {P : AnnularLinearOCP dx du dr m}
    {x0 : EuclideanSpace ℝ (Fin dx)} {N : ℕ} {Tseq : Fin (du * N + N) → ℝ}
    {w : ParamSpace du N} :
    w ∈ P.sampledCsipFeasSet x0 N Tseq ↔ w ∈ P.paramFeasSet N ∧
      P.rF (P.paramStateFun x0 N w.1 P.T) = 0 ∧
      ∀ i : Fin (du * N + N), P.paramStateFun x0 N w.1 (Tseq i) ∈ P.stateSubspace := Iff.rfl

/-- Sampled optimal value function `𝒢(𝒯; x₀)` at a finite sample tuple `Tseq`. -/
@[expose]
noncomputable def AnnularLinearOCP.sampledValueFn (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (Tseq : Fin (du * N + N) → ℝ) : ℝ :=
  sInf (P.paramObjective x0 N '' P.sampledCsipFeasSet x0 N Tseq)

theorem AnnularLinearOCP.sampledValueFn_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (Tseq : Fin (du * N + N) → ℝ) :
    P.sampledValueFn x0 N Tseq =
      sInf (P.paramObjective x0 N '' P.sampledCsipFeasSet x0 N Tseq) := rfl

/-- Tikhonov-regularized parametrized objective `F_◦^d(x₀, α, β) + ε η(α, β)`. -/
@[expose]
noncomputable def AnnularLinearOCP.regParamObjective (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (η : ParamSpace du N → ℝ) (ε : ℝ)
    (w : ParamSpace du N) : ℝ :=
  P.paramObjective x0 N w + ε * η w

theorem AnnularLinearOCP.regParamObjective_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (η : ParamSpace du N → ℝ) (ε : ℝ)
    (w : ParamSpace du N) :
    P.regParamObjective x0 N η ε w = P.paramObjective x0 N w + ε * η w := rfl

/-- Tikhonov-regularized sampled optimal value function `𝒢(𝒯; x₀, ε)`. -/
@[expose]
noncomputable def AnnularLinearOCP.regSampledValueFn (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (η : ParamSpace du N → ℝ) (ε : ℝ)
    (Tseq : Fin (du * N + N) → ℝ) : ℝ :=
  sInf (P.regParamObjective x0 N η ε '' P.sampledCsipFeasSet x0 N Tseq)

theorem AnnularLinearOCP.regSampledValueFn_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (η : ParamSpace du N → ℝ) (ε : ℝ)
    (Tseq : Fin (du * N + N) → ℝ) :
    P.regSampledValueFn x0 N η ε Tseq =
      sInf (P.regParamObjective x0 N η ε '' P.sampledCsipFeasSet x0 N Tseq) := rfl

/-- Tikhonov-regularized CSIP optimal value `F_◦^*(x₀, ε)`. -/
@[expose]
noncomputable def AnnularLinearOCP.regCsipOptimalValue (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (η : ParamSpace du N → ℝ) (ε : ℝ) : ℝ :=
  sInf (P.regParamObjective x0 N η ε '' P.csipFeasSet x0 N)

theorem AnnularLinearOCP.regCsipOptimalValue_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (η : ParamSpace du N → ℝ) (ε : ℝ) :
    P.regCsipOptimalValue x0 N η ε =
      sInf (P.regParamObjective x0 N η ε '' P.csipFeasSet x0 N) := rfl

/-- Canonical continuous, positive, strictly convex Tikhonov regularizer `1 + ∑‖α_k‖² + ∑β_k²`. -/
@[expose]
noncomputable def canonicalRegularizer (du N : ℕ) (w : ParamSpace du N) : ℝ :=
  1 + (∑ k : Fin N, ‖w.1 k‖ ^ 2) + ∑ k : Fin N, (w.2 k) ^ 2

theorem canonicalRegularizer_def (du N : ℕ) (w : ParamSpace du N) :
    canonicalRegularizer du N w = 1 + (∑ k : Fin N, ‖w.1 k‖ ^ 2) + ∑ k : Fin N, (w.2 k) ^ 2 :=
  rfl

/-- Positivity of `canonicalRegularizer` everywhere on `ParamSpace du N`. -/
theorem canonicalRegularizer_pos (du N : ℕ) (w : ParamSpace du N) :
    0 < canonicalRegularizer du N w := by
  have h1 : 0 ≤ ∑ k : Fin N, ‖w.1 k‖ ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ k : Fin N, (w.2 k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  rw [canonicalRegularizer_def]; linarith

/-- Continuity of `canonicalRegularizer` on `ParamSpace du N`. -/
theorem continuous_canonicalRegularizer (du N : ℕ) : Continuous (canonicalRegularizer du N) := by
  unfold canonicalRegularizer; fun_prop

private lemma norm_combo_sq_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ} (hab : a + b = 1) (x y : H) :
    a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have ha : a = 1 - b := by linarith
  rw [h1, h2, ha]; ring

/-- Global strict convexity of `canonicalRegularizer` on `ParamSpace du N`. -/
theorem strictConvexOn_canonicalRegularizer (du N : ℕ) :
    StrictConvexOn ℝ Set.univ (canonicalRegularizer du N) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have h_le1 (k : Fin N) : ‖(a • u + b • v).1 k‖ ^ 2 ≤ a * ‖u.1 k‖ ^ 2 + b * ‖v.1 k‖ ^ 2 := by
    have hdiff := norm_combo_sq_identity hab (u.1 k) (v.1 k)
    have hpos : 0 ≤ a * b * ‖u.1 k - v.1 k‖ ^ 2 := by positivity
    change ‖a • u.1 k + b • v.1 k‖ ^ 2 ≤ _; linarith
  have h_le2 (k : Fin N) : ((a • u + b • v).2 k) ^ 2 ≤ a * (u.2 k) ^ 2 + b * (v.2 k) ^ 2 := by
    have hdiff := norm_combo_sq_identity hab (u.2 k) (v.2 k)
    have hpos : 0 ≤ a * b * ‖u.2 k - v.2 k‖ ^ 2 := by positivity
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at hdiff hpos
    linarith
  have h_ex : (∃ k : Fin N, u.1 k ≠ v.1 k) ∨ (∃ k : Fin N, u.2 k ≠ v.2 k) := by
    by_contra h_none; push Not at h_none; apply huv; ext k i
    · exact congrArg (fun z : EuclideanSpace ℝ (Fin du) ↦ z.ofLp i) (h_none.1 k)
    · exact h_none.2 k
  rcases h_ex with ⟨k₀, hk₀⟩ | ⟨k₀, hk₀⟩
  · have hstrict_k₀ : ‖(a • u + b • v).1 k₀‖ ^ 2 < a * ‖u.1 k₀‖ ^ 2 + b * ‖v.1 k₀‖ ^ 2 := by
      have hdiff := norm_combo_sq_identity hab (u.1 k₀) (v.1 k₀)
      have hpos : 0 < a * b * ‖u.1 k₀ - v.1 k₀‖ ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hk₀)))
      change ‖a • u.1 k₀ + b • v.1 k₀‖ ^ 2 < _; linarith
    have hs1 : ∑ k : Fin N, ‖(a • u + b • v).1 k‖ ^ 2 <
        a * ∑ k : Fin N, ‖u.1 k‖ ^ 2 + b * ∑ k : Fin N, ‖v.1 k‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_lt_sum (fun k _ ↦ h_le1 k) ⟨k₀, Finset.mem_univ k₀, hstrict_k₀⟩
    have hs2 : ∑ k : Fin N, ((a • u + b • v).2 k) ^ 2 ≤
        a * ∑ k : Fin N, (u.2 k) ^ 2 + b * ∑ k : Fin N, (v.2 k) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ h_le2 k
    simp only [canonicalRegularizer_def, smul_eq_mul]; linarith
  · have hstrict_k₀ : ((a • u + b • v).2 k₀) ^ 2 < a * (u.2 k₀) ^ 2 + b * (v.2 k₀) ^ 2 := by
      have hdiff := norm_combo_sq_identity hab (u.2 k₀) (v.2 k₀)
      have hpos : 0 < a * b * ‖u.2 k₀ - v.2 k₀‖ ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hk₀)))
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at hdiff hpos
      linarith
    have hs1 : ∑ k : Fin N, ‖(a • u + b • v).1 k‖ ^ 2 ≤
        a * ∑ k : Fin N, ‖u.1 k‖ ^ 2 + b * ∑ k : Fin N, ‖v.1 k‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ h_le1 k
    have hs2 : ∑ k : Fin N, ((a • u + b • v).2 k) ^ 2 <
        a * ∑ k : Fin N, (u.2 k) ^ 2 + b * ∑ k : Fin N, (v.2 k) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_lt_sum (fun k _ ↦ h_le2 k) ⟨k₀, Finset.mem_univ k₀, hstrict_k₀⟩
    simp only [canonicalRegularizer_def, smul_eq_mul]; linarith

/-- Ambient strict Slater feasibility requiring trajectories inside a nonempty open subset of
`interior P.stateSubspace` together with strict control and slack inequalities. -/
@[expose]
def AnnularLinearOCP.HasStrictSlater (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) : Prop :=
  ∃ (w : ParamSpace du N) (O : Set (EuclideanSpace ℝ (Fin dx))),
    IsOpen O ∧ O.Nonempty ∧ O ⊆ interior (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) ∧
    P.rF (P.paramStateFun x0 N w.1 P.T) = 0 ∧
    (∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w.1 t ∈ O) ∧
    (∀ k : Fin N, P.rho1 < w.2 k ∧ w.2 k < P.rho2 ∧
      (∀ j : Fin m, (P.C *ᵥ (w.1 k).ofLp) j < P.d j) ∧ P.kappa (w.1 k) < w.2 k)

theorem AnnularLinearOCP.hasStrictSlater_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) :
    P.HasStrictSlater x0 N = (∃ (w : ParamSpace du N) (O : Set (EuclideanSpace ℝ (Fin dx))),
      IsOpen O ∧ O.Nonempty ∧ O ⊆ interior (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) ∧
      P.rF (P.paramStateFun x0 N w.1 P.T) = 0 ∧
      (∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w.1 t ∈ O) ∧
      (∀ k : Fin N, P.rho1 < w.2 k ∧ w.2 k < P.rho2 ∧
        (∀ j : Fin m, (P.C *ᵥ (w.1 k).ofLp) j < P.d j) ∧ P.kappa (w.1 k) < w.2 k)) := rfl

/-- Relative Slater feasibility within `P.stateSubspace` with strict control and slack bounds. -/
@[expose]
def AnnularLinearOCP.HasRelativeSlater (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) : Prop :=
  ∃ w : ParamSpace du N, P.rF (P.paramStateFun x0 N w.1 P.T) = 0 ∧
    (∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w.1 t ∈ P.stateSubspace) ∧
    (∀ k : Fin N, P.rho1 < w.2 k ∧ w.2 k < P.rho2 ∧
      (∀ j : Fin m, (P.C *ᵥ (w.1 k).ofLp) j < P.d j) ∧ P.kappa (w.1 k) < w.2 k)

theorem AnnularLinearOCP.hasRelativeSlater_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) :
    P.HasRelativeSlater x0 N = (∃ w : ParamSpace du N, P.rF (P.paramStateFun x0 N w.1 P.T) = 0 ∧
      (∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w.1 t ∈ P.stateSubspace) ∧
      (∀ k : Fin N, P.rho1 < w.2 k ∧ w.2 k < P.rho2 ∧
        (∀ j : Fin m, (P.C *ᵥ (w.1 k).ofLp) j < P.d j) ∧ P.kappa (w.1 k) < w.2 k)) := rfl

/-- Ambient strict Slater implies relative Slater within `P.stateSubspace`. -/
theorem AnnularLinearOCP.HasStrictSlater.hasRelativeSlater {P : AnnularLinearOCP dx du dr m}
    {x0 : EuclideanSpace ℝ (Fin dx)} {N : ℕ} (h : P.HasStrictSlater x0 N) :
    P.HasRelativeSlater x0 N :=
  let ⟨w, _, _, _, hO_int, hrF, hx, hk⟩ := h
  ⟨w, hrF, fun t ht ↦ interior_subset (hO_int (hx t ht)), hk⟩

/-- Relative Slater implies nonemptiness of `P.csipFeasSet x0 N`. -/
theorem AnnularLinearOCP.HasRelativeSlater.nonempty_csipFeasSet {P : AnnularLinearOCP dx du dr m}
    {x0 : EuclideanSpace ℝ (Fin dx)} {N : ℕ} (h : P.HasRelativeSlater x0 N) :
    (P.csipFeasSet x0 N).Nonempty :=
  let ⟨w, hrF, hx, hk⟩ := h
  ⟨w, fun k ↦ ⟨⟨(hk k).1.le, (hk k).2.1.le⟩, fun j ↦ ((hk k).2.2.1 j).le,
    (hk k).2.2.2.le⟩, hrF, hx⟩

/-- Strict Slater feasibility (`O ⊆ interior P.stateSubspace` nonempty) forces `P.stateSubspace = ⊤`
since `P.stateSubspace` is a linear subspace. -/
theorem AnnularLinearOCP.stateSubspace_eq_top_of_hasStrictSlater
    {P : AnnularLinearOCP dx du dr m} {x0 : EuclideanSpace ℝ (Fin dx)} {N : ℕ}
    (h : P.HasStrictSlater x0 N) : P.stateSubspace = ⊤ := by
  rcases h with ⟨_, O, _, ⟨z, hzO⟩, hO_int, _⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z (hO_int hzO)
  have hz_mem : z ∈ P.stateSubspace := interior_subset (hO_int hzO)
  rw [eq_top_iff]; intro y _
  by_cases hy : y = 0
  · rw [hy]; exact P.stateSubspace.zero_mem
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let c : ℝ := r / (2 * ‖y‖)
    have hc_pos : 0 < c := by positivity
    have hmem_ball : z + c • y ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hc_pos.le]
      calc c * ‖y‖ = r / 2 := by simp [c]; field_simp
        _ < r := half_lt_self hr
    have hsum : z + c • y ∈ P.stateSubspace := interior_subset (hball hmem_ball)
    have hcy : c • y ∈ P.stateSubspace := by simpa using P.stateSubspace.sub_mem hsum hz_mem
    simpa [hc_pos.ne'] using P.stateSubspace.smul_mem c⁻¹ hcy

end ParametrizationAndCSIP

end Papers.arxiv_2607_12109
