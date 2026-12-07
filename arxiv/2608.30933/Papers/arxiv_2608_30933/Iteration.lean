module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schmelzer and Martin Stoll,
   "Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing",
   arXiv:2608.30933, https://arxiv.org/abs/2608.30933. Original paper copyright (c) 2026
   Thomas Schmelzer and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30933.Factorisation

import Mathlib.Algebra.Order.Star.Real

/-!
# Goldfarb–Idnani Single Iteration: Entering Selection, Search Directions, and Affine Path

Formalization of Section 4 (`sections/s4_iteration.tex`) of
Thomas Schmelzer and Martin Stoll, *Goldfarb-Idnani Revisited: Invariants, Certificates, and
the Limits of Guessing* (`arXiv:2608.30933v1`).

## Main declarations

- **Outer-iteration state invariant**: `Papers.arxiv_2608_30933.IsDualActiveState`,
  `IsDualActiveState.isStationaryGI`, `IsDualActiveState.isCompSlackGI`,
  `IsDualActiveState.forall_compSlack`, `IsDualActiveState.isDualFeasibleGI`,
  `IsDualActiveState.isKKTGI_of_isFeasibleGI`, `IsDualActiveState.isOptimalGI_of_isFeasibleGI`,
  `isDualActiveState_coldStart`.
- **Slacks, violation scoring, & scale invariance**: `constraintSlack`, `constraintViolation`,
  `isFeasibleGI_iff_forall_constraintViolation_le_zero`, `constraintSlack_act_eq_zero`,
  `constraintViolation_act_eq_zero`, `notMem_range_act_of_constraintViolation_pos`, `colNorm2`,
  `colNorm2_pos_iff`, `colNorm2_eq_zero_iff`, `scaledViolation`,
  `isFeasibleGI_iff_forall_scaledViolation_le_zero`, `scaleConstraintsC`, `scaleConstraintsB`,
  `isFeasibleGI_scaleConstraints_iff`, `feasibleSetGI_scaleConstraints`,
  `isOptimalGI_scaleConstraints_iff`, `constraintSlack_scaleConstraints`,
  `constraintViolation_scaleConstraints`, `colNorm2_scaleConstraints`,
  `scaledViolation_scaleConstraints`, `argmax_scaledViolation_scaleConstraints`,
  `isKKTGI_scaleConstraints_iff`, `scaleSingleConstraintC`, `scaleSingleConstraintB`,
  `singleConstraint_scale_invariance`.
- **Search directions, $G$-projection, & least squares**: `transpose_mulVec_giVecZ`,
  `dotProduct_giVecZ_eq_sq`, `giVecZ_dotProduct_G_mulVec`, `dotProduct_giVecZ_eq_quad`,
  `dotProduct_giVecZ_nonneg`, `giVecZ_eq_zero_iff_giVecD2_eq_zero`,
  `dotProduct_giVecZ_eq_zero_iff`, `dotProduct_giVecZ_pos_iff`, `G_mulVec_giVecZ`,
  `giVecZ_eq_inv_sub`, `giVecZ_eq_zero_iff_eq_mulVec_giVecR`, `giVecZ_eq_zero_iff_mem_range`,
  `giProjPi`, `giProjPi_mul_self`, `range_giProjPi_eq_ker_transpose`, `giProjPi_G_selfAdjoint`,
  `giVecZ_eq_giProjPi_mulVec`, `giVecR_leastSquares_JT`, `giVecR_leastSquares_JT_eq_iff`,
  `giVecR_leastSquares_Ginv`, `giVecR_leastSquares_Ginv_eq_iff`.
- **Affine path, step limits, updates, & reversed steps**: `affinePathX`, `affinePathU`,
  `affinePathUStar`, `affinePath_workingSet_eq`, `affinePath_stationarity`,
  `affinePath_slack_eq`, `dualBlockingIndices`, `dualStepBound`, `dualStepBound_eq_top_iff`,
  `affinePathU_nonneg_iff_le_dualStepBound`, `exists_mem_dualBlockingIndices_eq_dualStepBound`,
  `affinePath_partialStep_drop`, `primalStepSigned`, `primalStepBound`,
  `affinePath_slack_primalStepSigned`, `isDualActiveState_fullStep_snoc`,
  `affinePathU_nonneg_neg_iff_le_dualStepBound`, `affinePath_partialStep_drop_reverse`,
  `isDualActiveState_fullStep_snoc_reverse`.
- **Exact objective increment**: `qpObjGI_affinePath_sub`, `qpObjGI_affinePath_sub_giVecZ`,
  `qpObjGI_affinePath_sub_nonneg`, `qpObjGI_affinePath_sub_pos`.
- **Reversed-step counterexample**: `errata_algGI_reverse_min_counterexample`.

## Source correspondence

Anchored to Section 4 (`sections/s4_iteration.tex`):
- Outer-iteration invariant: `IsDualActiveState`, cold-start and KKT projections.
- Section 4.1, Proposition 4.1, Remark 4.1: `constraintSlack`, `constraintViolation`,
  `colNorm2`, `scaledViolation`, `scaleConstraints*` (theorem
  `isFeasibleGI_iff_forall_scaledViolation_le_zero` includes the nonzero-normal guard
  `colNorm2 C i ≠ 0`, while the zero-column case $n_* = 0$ is addressed in Section 5 after
  Proposition 5.1).
- Section 4.2, Lemma 4.1: `transpose_mulVec_giVecZ`, `dotProduct_giVecZ_eq_sq`,
  `giVecZ_dotProduct_G_mulVec`, `G_mulVec_giVecZ`, `giVecZ_eq_zero_iff_eq_mulVec_giVecR`,
  `giProjPi`, `giVecR_leastSquares_JT`, `giVecR_leastSquares_Ginv`.
- Section 4.3, Proposition 4.2, Remark 4.3, Algorithm 1: `affinePathX`, `affinePathU`,
  `affinePathUStar`, `dualBlockingIndices`, `dualStepBound`, `primalStepSigned`,
  `primalStepBound`, partial/full-step updates, and `errata_algGI_reverse_min_counterexample`
  (see `README.md` for details on step-length comparison under reversed equality steps).
- Section 4.4, Proposition 4.3: `qpObjGI_affinePath_sub`, `qpObjGI_affinePath_sub_giVecZ`,
  `qpObjGI_affinePath_sub_pos`.
-/

public section

open Matrix Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_30933

section Helpers
private lemma isSymm_of_posDef_local {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
private lemma isUnit_det_of_posDef_local {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
private lemma inv_mulVec_cancel_local {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (v : Fin n → ℝ) : G⁻¹ *ᵥ (G *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul G (isUnit_det_of_posDef_local hG), one_mulVec]
private lemma mulVec_inv_cancel_local {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (v : Fin n → ℝ) : G *ᵥ (G⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_det_of_posDef_local hG), one_mulVec]
private lemma mulVec_dotProduct_transpose_local {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
private lemma dotProduct_mulVec_transpose_local {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin n → ℝ) (u : Fin m → ℝ) : v ⬝ᵥ (A *ᵥ u) = (Aᵀ *ᵥ v) ⬝ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
private lemma sum_fin_split_local {n k : ℕ} (hkn : k ≤ n) (f : Fin n → ℝ) : ∑ i : Fin n, f i =
    (∑ i : Fin k, f (Fin.castLE hkn i)) + ∑ j : Fin (n - k), f ⟨k + j.1, by omega⟩ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_sum_type]; congr 1
private lemma dotProduct_self_eq_zero_iff_local {m : ℕ} (v : Fin m → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hle : v i * v i ≤ 0 := by
    have hsum : ∑ j : Fin m, v j * v j = 0 := h
    linarith [Finset.single_le_sum (f := fun j : Fin m ↦ v j * v j)
      (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)]
  exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
end Helpers

/-! ### 1. Outer-Iteration Dual Active-Set State Invariant (`eq:invariant`) -/

section DualActiveState
variable {n m k : ℕ}

/-- Outer-iteration state invariant (`eq:invariant`): `(x, u)` solves the equality subproblem on
`act`, and `0 ≤ u p` holds for every inequality `mEq ≤ (act p : ℕ)` in the working set. -/
def IsDualActiveState (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (act : Fin k → Fin m)
    (x : Fin n → ℝ) (u : Fin k → ℝ) : Prop :=
  IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u ∧
    ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ u p
lemma isDualActiveState_def (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (act : Fin k → Fin m)
    (x : Fin n → ℝ) (u : Fin k → ℝ) :
    IsDualActiveState mEq G a C b act x u =
      (IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u ∧
        ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ u p) := by rfl

section StateAPI
variable {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
  {b : Fin m → ℝ} {act : Fin k → Fin m} {x : Fin n → ℝ} {u : Fin k → ℝ}

@[grind =] lemma isDualActiveState_iff :
    IsDualActiveState mEq G a C b act x u ↔
      IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u ∧
        ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ u p := by exact Iff.rfl
/-- Working-set subproblem solution projection from `IsDualActiveState`. -/
theorem IsDualActiveState.subproblemSol (h : IsDualActiveState mEq G a C b act x u) :
    IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u := h.1
/-- Working-set inequality multiplier nonnegativity from `IsDualActiveState`. -/
theorem IsDualActiveState.nonneg_of_ge (h : IsDualActiveState mEq G a C b act x u) {p : Fin k}
    (hp : mEq ≤ (act p : ℕ)) : 0 ≤ u p := h.2 p hp
/-- Full stationarity `IsStationaryGI` of `(x, extendMultipliers act u)`. -/
theorem IsDualActiveState.isStationaryGI (h : IsDualActiveState mEq G a C b act x u) :
    IsStationaryGI G a C x (extendMultipliers act u) :=
  isStationaryGI_of_isSubproblemSol h.subproblemSol
/-- Full complementary slackness across all constraints `i : Fin m`. -/
theorem IsDualActiveState.forall_compSlack (h : IsDualActiveState mEq G a C b act x u)
    (i : Fin m) : extendMultipliers act u i * ((Cᵀ *ᵥ x) i - b i) = 0 :=
  forall_compSlack_of_isSubproblemSol h.subproblemSol i
/-- Inequality complementary slackness `IsCompSlackGI` of `(x, extendMultipliers act u)`. -/
theorem IsDualActiveState.isCompSlackGI (h : IsDualActiveState mEq G a C b act x u) :
    IsCompSlackGI mEq C b x (extendMultipliers act u) :=
  isCompSlackGI_of_isSubproblemSol h.subproblemSol
/-- Dual feasibility `IsDualFeasibleGI` for any `IsDualActiveState`. -/
theorem IsDualActiveState.isDualFeasibleGI (h : IsDualActiveState mEq G a C b act x u) :
    IsDualFeasibleGI mEq (extendMultipliers act u) := (isDualFeasibleGI_iff).mpr fun i hi ↦ by
  rw [extendMultipliers_def]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  split_ifs with hp
  · subst hp; exact h.nonneg_of_ge hi
  · exact le_rfl
/-- Dual objective equals primal objective at any `IsDualActiveState`. -/
theorem IsDualActiveState.dualObjGI_eq_qpObjGI (hG : G.PosDef)
    (h : IsDualActiveState mEq G a C b act x u) :
    dualObjGI G a b C (extendMultipliers act u) = qpObjGI G a x :=
  dualObjGI_eq_qpObjGI_of_isSubproblemSol hG h.subproblemSol
/-- Any primal-feasible `IsDualActiveState` forms a full KKT pair (`IsKKTGI`). -/
theorem IsDualActiveState.isKKTGI_of_isFeasibleGI (h : IsDualActiveState mEq G a C b act x u)
    (hfeas : IsFeasibleGI mEq C b x) : IsKKTGI G a mEq C b x (extendMultipliers act u) :=
  (isKKTGI_iff).mpr ⟨hfeas, h.isStationaryGI, h.isDualFeasibleGI, h.isCompSlackGI⟩
/-- Any primal-feasible `IsDualActiveState` is optimal (`IsOptimalGI`) when `G.PosDef`. -/
theorem IsDualActiveState.isOptimalGI_of_isFeasibleGI (hG : G.PosDef)
    (h : IsDualActiveState mEq G a C b act x u) (hfeas : IsFeasibleGI mEq C b x) :
    IsOptimalGI G a mEq C b x :=
  isOptimalGI_of_isKKTGI hG (h.isKKTGI_of_isFeasibleGI hfeas)
end StateAPI

/-- Cold-start state (`rem:cold`, `k = 0`): `(unconstrainedMinGI G a, u₀)` satisfies
`IsDualActiveState` for the empty working set `act : Fin 0 → Fin m`. -/
theorem isDualActiveState_coldStart {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (mEq : ℕ) (a : Fin n → ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (act : Fin 0 → Fin m) (u₀ : Fin 0 → ℝ) :
    IsDualActiveState mEq G a C b act (unconstrainedMinGI G a) u₀ := by
  refine (isDualActiveState_iff).mpr
    ⟨(isSubproblemSol_iff).mpr ⟨Subsingleton.elim _ _, ?_⟩, fun p ↦ Fin.elim0 p⟩
  rw [mulVec_unconstrainedMinGI hG a, sub_self]; ext r; simp [mulVec, dotProduct]
end DualActiveState

/-! ### 2. Slacks, Entering Selection, and Scale Invariance (`eq:select`, `prop:scale`) -/

section SlacksAndScaling
variable {n m k : ℕ}

/-- Constraint slack $s_i = c_i^\top x - b_i = (C^\top x)_i - b_i$. -/
def constraintSlack (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ)
    (i : Fin m) : ℝ := (Cᵀ *ᵥ x) i - b i
lemma constraintSlack_def (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ)
    (i : Fin m) : constraintSlack C b x i = (Cᵀ *ᵥ x) i - b i := by rfl
@[simp, grind =] lemma constraintSlack_zero_x (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (i : Fin m) : constraintSlack C b 0 i = -b i := by simp [constraintSlack_def]
/-- Violation score $v_i = |s_i|$ (`i < mEq`) and $v_i = -s_i$ (`mEq ≤ i`), as in `eq:select`. -/
def constraintViolation (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ)
    (i : Fin m) : ℝ :=
  if (i : ℕ) < mEq then |constraintSlack C b x i| else -constraintSlack C b x i
lemma constraintViolation_def (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (i : Fin m) : constraintViolation mEq C b x i =
      (if (i : ℕ) < mEq then |constraintSlack C b x i| else -constraintSlack C b x i) := by rfl
lemma constraintViolation_of_lt {mEq : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) {i : Fin m} (hi : (i : ℕ) < mEq) :
    constraintViolation mEq C b x i = |constraintSlack C b x i| := by
  simp [constraintViolation_def, hi]
lemma constraintViolation_of_ge {mEq : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) {i : Fin m} (hi : mEq ≤ (i : ℕ)) :
    constraintViolation mEq C b x i = -constraintSlack C b x i := by
  simp [constraintViolation_def, Nat.not_lt.mpr hi]
/-- Euclidean ($\ell^2$) norm $\lVert c_i \rVert_2$ of column `i` of `C`. -/
noncomputable def colNorm2 (C : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) : ℝ :=
  ‖WithLp.toLp 2 (fun r : Fin n ↦ C r i)‖
lemma colNorm2_def (C : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    colNorm2 C i = ‖WithLp.toLp 2 (fun r : Fin n ↦ C r i)‖ := by rfl
@[simp, grind =] lemma colNorm2_zero (i : Fin m) :
    colNorm2 (0 : Matrix (Fin n) (Fin m) ℝ) i = 0 := by
  rw [colNorm2_def, show (fun r : Fin n ↦ (0 : Matrix (Fin n) (Fin m) ℝ) r i) = 0 from rfl]; simp
lemma colNorm2_nonneg (C : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) : 0 ≤ colNorm2 C i :=
  norm_nonneg _
@[simp, grind =] lemma colNorm2_eq_zero_iff (C : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    colNorm2 C i = 0 ↔ (fun r : Fin n ↦ C r i) = 0 := by
  rw [colNorm2_def, norm_eq_zero, WithLp.toLp_eq_zero]
lemma colNorm2_pos_iff (C : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    0 < colNorm2 C i ↔ (fun r : Fin n ↦ C r i) ≠ 0 := by
  rw [colNorm2_def, norm_pos_iff, ne_eq, WithLp.toLp_eq_zero]
/-- Scale-normalized violation ratio $v_i / \lVert c_i \rVert_2$ from `eq:select`. -/
noncomputable def scaledViolation (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  constraintViolation mEq C b x i / colNorm2 C i
lemma scaledViolation_def (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (i : Fin m) :
    scaledViolation mEq C b x i = constraintViolation mEq C b x i / colNorm2 C i := by rfl

/-- Primal feasibility holds iff every constraint has nonpositive violation (`eq:select`). -/
theorem isFeasibleGI_iff_forall_constraintViolation_le_zero (mEq : ℕ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsFeasibleGI mEq C b x ↔ ∀ i : Fin m, constraintViolation mEq C b x i ≤ 0 := by
  rw [isFeasibleGI_iff]
  refine ⟨fun ⟨heq, hineq⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · rw [constraintViolation_def]; split_ifs with hi
    · rw [constraintSlack_def, heq i hi, sub_self, abs_zero]
    · rw [constraintSlack_def, neg_sub, sub_nonpos]; exact hineq i (Nat.le_of_not_lt hi)
  · have hi0 := h i; rw [constraintViolation_of_lt C b x hi, constraintSlack_def] at hi0
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi0 (abs_nonneg _)))
  · have hi0 := h i
    rwa [constraintViolation_of_ge C b x hi, constraintSlack_def, neg_sub, sub_nonpos] at hi0

/-- When every column of `C` has `colNorm2 C i ≠ 0`, primal feasibility holds iff every scaled
violation ratio is `≤ 0` (`max_i v_i / ‖c_i‖ ≤ 0` in `eq:select`). -/
theorem isFeasibleGI_iff_forall_scaledViolation_le_zero (mEq : ℕ)
    {C : Matrix (Fin n) (Fin m) ℝ} (hC : ∀ i : Fin m, colNorm2 C i ≠ 0)
    (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsFeasibleGI mEq C b x ↔ ∀ i : Fin m, scaledViolation mEq C b x i ≤ 0 := by
  rw [isFeasibleGI_iff_forall_constraintViolation_le_zero]
  refine forall_congr' fun i ↦ ?_
  have hpos : 0 < colNorm2 C i := lt_of_le_of_ne (colNorm2_nonneg C i) (hC i).symm
  rw [scaledViolation_def, div_nonpos_iff]
  exact ⟨fun h ↦ Or.inr ⟨h, hpos.le⟩,
    fun h ↦ h.elim (fun ⟨_, hle⟩ ↦ absurd hpos (not_lt_of_ge hle)) fun ⟨hle, _⟩ ↦ hle⟩

/-- Working-set constraints of a subproblem solution have zero slack (`alg:gi` line 256). -/
theorem constraintSlack_act_eq_zero {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {act : Fin k → Fin m} {x : Fin n → ℝ}
    {u : Fin k → ℝ} (hsol : IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u) (p : Fin k) :
    constraintSlack C b x (act p) = 0 := by
  have hrow : (Cᵀ *ᵥ x) (act p) = b (act p) := by
    simpa [mulVec, dotProduct, submatrix_apply] using congrFun hsol.primal_eq p
  rw [constraintSlack_def, hrow, sub_self]

/-- Working-set constraints of a subproblem solution have zero violation. -/
theorem constraintViolation_act_eq_zero {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {act : Fin k → Fin m}
    {x : Fin n → ℝ} {u : Fin k → ℝ}
    (hsol : IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u) (p : Fin k) :
    constraintViolation mEq C b x (act p) = 0 := by
  rw [constraintViolation_def, constraintSlack_act_eq_zero hsol p]; split_ifs <;> simp

/-- Any strictly violated constraint (`0 < constraintViolation mEq C b x iStar`) lies outside the
current working set `Set.range act`. -/
theorem notMem_range_act_of_constraintViolation_pos {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {act : Fin k → Fin m}
    {x : Fin n → ℝ} {u : Fin k → ℝ}
    (hsol : IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u) {iStar : Fin m}
    (hviol : 0 < constraintViolation mEq C b x iStar) : iStar ∉ Set.range act := by
  rintro ⟨p, rfl⟩; rw [constraintViolation_act_eq_zero hsol p] at hviol; exact lt_irrefl 0 hviol

/-- Columnwise rescaled constraint matrix `C_γ` with `(C_γ)_{r, i} = γ_i C_{r, i}`. -/
def scaleConstraintsC (γ : Fin m → ℝ) (C : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun r i ↦ γ i * C r i
lemma scaleConstraintsC_def (γ : Fin m → ℝ) (C : Matrix (Fin n) (Fin m) ℝ) :
    scaleConstraintsC γ C = Matrix.of fun r i ↦ γ i * C r i := by rfl
@[simp, grind =] lemma scaleConstraintsC_apply (γ : Fin m → ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (r : Fin n) (i : Fin m) : scaleConstraintsC γ C r i = γ i * C r i := by rfl
/-- Entrywise rescaled right-hand side `(b_γ)_i = γ_i b_i`. -/
def scaleConstraintsB (γ : Fin m → ℝ) (b : Fin m → ℝ) : Fin m → ℝ := fun i ↦ γ i * b i
lemma scaleConstraintsB_def (γ : Fin m → ℝ) (b : Fin m → ℝ) :
    scaleConstraintsB γ b = fun i ↦ γ i * b i := by rfl
@[simp, grind =] lemma scaleConstraintsB_apply (γ : Fin m → ℝ) (b : Fin m → ℝ) (i : Fin m) :
    scaleConstraintsB γ b i = γ i * b i := by rfl
/-- Single-constraint normal scaling: multiplies column `i₀` of `C` by `γ` (`prop:scale`). -/
noncomputable def scaleSingleConstraintC (i₀ : Fin m) (γ : ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  scaleConstraintsC (Function.update (fun _ ↦ 1) i₀ γ) C
lemma scaleSingleConstraintC_def (i₀ : Fin m) (γ : ℝ) (C : Matrix (Fin n) (Fin m) ℝ) :
    scaleSingleConstraintC i₀ γ C = scaleConstraintsC (Function.update (fun _ ↦ 1) i₀ γ) C := by rfl
/-- Single-constraint RHS scaling: multiplies `b i₀` by `γ` (`prop:scale`). -/
noncomputable def scaleSingleConstraintB (i₀ : Fin m) (γ : ℝ) (b : Fin m → ℝ) : Fin m → ℝ :=
  scaleConstraintsB (Function.update (fun _ ↦ 1) i₀ γ) b
lemma scaleSingleConstraintB_def (i₀ : Fin m) (γ : ℝ) (b : Fin m → ℝ) :
    scaleSingleConstraintB i₀ γ b = scaleConstraintsB (Function.update (fun _ ↦ 1) i₀ γ) b := by rfl

section ScaleInvarianceAPI
variable {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
  {b : Fin m → ℝ} {γ : Fin m → ℝ} {x : Fin n → ℝ}

/-- Constraint slack scales linearly as $s_i \mapsto \gamma_i s_i$. -/
theorem constraintSlack_scaleConstraints (γ : Fin m → ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin m) :
    constraintSlack (scaleConstraintsC γ C) (scaleConstraintsB γ b) x i =
      γ i * constraintSlack C b x i := by
  simp only [constraintSlack_def, mulVec, dotProduct, transpose_apply, scaleConstraintsC_apply,
    scaleConstraintsB_apply]
  have hsum : ∑ r : Fin n, γ i * C r i * x r = γ i * ∑ r : Fin n, C r i * x r := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum]; ring
/-- For positive scaling `γ_i > 0`, constraint violation scales as $v_i \mapsto \gamma_i v_i$. -/
theorem constraintViolation_scaleConstraints (hγ : ∀ i, 0 < γ i) (i : Fin m) :
    constraintViolation mEq (scaleConstraintsC γ C) (scaleConstraintsB γ b) x i =
      γ i * constraintViolation mEq C b x i := by
  rw [constraintViolation_def, constraintViolation_def, constraintSlack_scaleConstraints]
  split_ifs
  · rw [abs_mul, abs_of_pos (hγ i)]
  · ring
/-- For positive scaling `γ_i > 0`, column Euclidean norm scales as
$\lVert c_i \rVert_2 \mapsto \gamma_i \lVert c_i \rVert_2$. -/
theorem colNorm2_scaleConstraints (hγ : ∀ i, 0 < γ i) (i : Fin m) :
    colNorm2 (scaleConstraintsC γ C) i = γ i * colNorm2 C i := by
  have hsmul : WithLp.toLp 2 (fun r : Fin n ↦ scaleConstraintsC γ C r i) =
      γ i • WithLp.toLp 2 (fun r : Fin n ↦ C r i) := by ext r; simp
  rw [colNorm2_def, colNorm2_def, hsmul, norm_smul, Real.norm_of_nonneg (hγ i).le]
/-- **Proposition `prop:scale` (ratio invariance)**: for `γ_i > 0`, `scaledViolation` is unchanged
at every constraint `i : Fin m`. -/
theorem scaledViolation_scaleConstraints (hγ : ∀ i, 0 < γ i) (i : Fin m) :
    scaledViolation mEq (scaleConstraintsC γ C) (scaleConstraintsB γ b) x i =
      scaledViolation mEq C b x i := by
  rw [scaledViolation_def, scaledViolation_def, constraintViolation_scaleConstraints hγ,
    colNorm2_scaleConstraints hγ, mul_div_mul_left _ _ (hγ i).ne']
/-- **Proposition `prop:scale` (feasible-point invariance)**: positive constraint scaling
preserves `IsFeasibleGI`. -/
theorem isFeasibleGI_scaleConstraints_iff (hγ : ∀ i, 0 < γ i) :
    IsFeasibleGI mEq (scaleConstraintsC γ C) (scaleConstraintsB γ b) x ↔
      IsFeasibleGI mEq C b x := by
  rw [isFeasibleGI_iff_forall_constraintViolation_le_zero,
    isFeasibleGI_iff_forall_constraintViolation_le_zero]
  refine forall_congr' fun i ↦ ?_
  rw [constraintViolation_scaleConstraints hγ, mul_nonpos_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hle⟩ ↦ hle) fun ⟨hle, _⟩ ↦ absurd (hγ i) (not_lt_of_ge hle),
    fun h ↦ Or.inl ⟨(hγ i).le, h⟩⟩
/-- **Proposition `prop:scale` (feasible-set invariance)**: positive constraint scaling preserves
`feasibleSetGI`. -/
theorem feasibleSetGI_scaleConstraints (hγ : ∀ i, 0 < γ i) :
    feasibleSetGI mEq (scaleConstraintsC γ C) (scaleConstraintsB γ b) =
      feasibleSetGI mEq C b := by
  ext y; rw [mem_feasibleSetGI_iff, mem_feasibleSetGI_iff]
  exact isFeasibleGI_scaleConstraints_iff hγ
/-- **Proposition `prop:scale` (minimizer invariance)**: positive constraint scaling preserves
`IsOptimalGI`. -/
theorem isOptimalGI_scaleConstraints_iff (hγ : ∀ i, 0 < γ i) :
    IsOptimalGI G a mEq (scaleConstraintsC γ C) (scaleConstraintsB γ b) x ↔
      IsOptimalGI G a mEq C b x := by
  rw [isOptimalGI_iff, isOptimalGI_iff, isFeasibleGI_scaleConstraints_iff hγ]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦
    imp_congr_left (isFeasibleGI_scaleConstraints_iff hγ)
/-- **Proposition `prop:scale` (entering-choice invariance)**: positive constraint scaling
preserves the set of maximizers (`argmax`) of `scaledViolation` over any `S : Set (Fin m)`. -/
theorem argmax_scaledViolation_scaleConstraints (hγ : ∀ i, 0 < γ i) (S : Set (Fin m))
    (iStar : Fin m) :
    IsMaxOn (scaledViolation mEq (scaleConstraintsC γ C) (scaleConstraintsB γ b) x) S iStar ↔
      IsMaxOn (scaledViolation mEq C b x) S iStar := by
  rw [show scaledViolation mEq (scaleConstraintsC γ C) (scaleConstraintsB γ b) x =
    scaledViolation mEq C b x from funext (scaledViolation_scaleConstraints hγ)]
/-- **Multiplier scaling invariance (`s4_iteration.tex` lines 60–61)**: under `(c_i, b_i) ↦
(γ_i c_i, γ_i b_i)` with `γ_i > 0`, `(x, lam)` satisfies `IsKKTGI` for `(C, b)` iff
`(x, fun i ↦ lam i / γ i)` satisfies `IsKKTGI` for the rescaled constraints. -/
theorem isKKTGI_scaleConstraints_iff (hγ : ∀ i, 0 < γ i) (lam : Fin m → ℝ) :
    IsKKTGI G a mEq (scaleConstraintsC γ C) (scaleConstraintsB γ b) x (fun i ↦ lam i / γ i) ↔
      IsKKTGI G a mEq C b x lam := by
  have hmul : scaleConstraintsC γ C *ᵥ (fun i ↦ lam i / γ i) = C *ᵥ lam := by
    ext r; simp only [mulVec, dotProduct, scaleConstraintsC_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : γ i ≠ 0 := (hγ i).ne'; field_simp
  rw [isKKTGI_iff, isKKTGI_iff, isFeasibleGI_scaleConstraints_iff hγ, isStationaryGI_iff,
    isStationaryGI_iff, hmul, isDualFeasibleGI_iff, isDualFeasibleGI_iff, isCompSlackGI_iff,
    isCompSlackGI_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall_congr' fun i ↦ imp_congr_right fun _ ↦
      ⟨fun h ↦ by have := mul_nonneg h (hγ i).le; rwa [div_mul_cancel₀ _ (hγ i).ne'] at this,
       fun h ↦ div_nonneg h (hγ i).le⟩
  · refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
    have hslack := constraintSlack_scaleConstraints γ C b x i
    simp only [constraintSlack_def] at hslack
    have hcancel : lam i / γ i * (γ i * ((Cᵀ *ᵥ x) i - b i)) = lam i * ((Cᵀ *ᵥ x) i - b i) := by
      have hne : γ i ≠ 0 := (hγ i).ne'; field_simp
    rw [hslack, hcancel]
/-- Single-constraint specialization of `prop:scale` for constraint `i₀` and `γ > 0`. -/
theorem singleConstraint_scale_invariance (i₀ : Fin m) {γ : ℝ} (hγ : 0 < γ) :
    feasibleSetGI mEq (scaleSingleConstraintC i₀ γ C) (scaleSingleConstraintB i₀ γ b) =
        feasibleSetGI mEq C b ∧
      (IsOptimalGI G a mEq (scaleSingleConstraintC i₀ γ C) (scaleSingleConstraintB i₀ γ b) x ↔
        IsOptimalGI G a mEq C b x) ∧
      ∀ i : Fin m,
        scaledViolation mEq (scaleSingleConstraintC i₀ γ C) (scaleSingleConstraintB i₀ γ b) x i =
          scaledViolation mEq C b x i := by
  have hpos : ∀ i : Fin m, 0 < Function.update (fun _ : Fin m ↦ (1 : ℝ)) i₀ γ i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simpa using hγ
    · simp [hi]
  exact ⟨feasibleSetGI_scaleConstraints hpos, isOptimalGI_scaleConstraints_iff hpos,
    scaledViolation_scaleConstraints hpos⟩
end ScaleInvarianceAPI
end SlacksAndScaling

/-! ### 3. Search Directions, $G$-Projection, and $G^{-1}$-Least Squares (`lem:directions`) -/

section SearchDirectionsProperties
variable {n k : ℕ} {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin k) ℝ}
  {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}

/-- **Lemma `lem:directions`(i)**: `Aᵀ *ᵥ z = 0`, preserving working-set equalities. -/
theorem transpose_mulVec_giVecZ (h : IsGIInvariant hkn G A J R) (nStar : Fin n → ℝ) :
    Aᵀ *ᵥ giVecZ hkn J nStar = 0 := by
  rw [giVecZ_def, mulVec_mulVec, ← Matrix.transpose_transpose (Aᵀ * splitJ2 hkn J),
    Matrix.transpose_mul, Matrix.transpose_transpose, splitJ2_transpose_mul_A h,
    Matrix.transpose_zero, zero_mulVec]

/-- **Lemma `lem:directions`(ii), first identity**: `nStar ⬝ᵥ z = d₂ ⬝ᵥ d₂ = ‖d₂‖₂²`. -/
theorem dotProduct_giVecZ_eq_sq (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    nStar ⬝ᵥ giVecZ hkn J nStar = giVecD2 hkn J nStar ⬝ᵥ giVecD2 hkn J nStar := by
  rw [giVecZ_def, dotProduct_mulVec_transpose_local, ← giVecD2_def]
/-- **Lemma `lem:directions`(ii), second identity**: `z ⬝ᵥ (G *ᵥ z) = d₂ ⬝ᵥ d₂`. -/
theorem giVecZ_dotProduct_G_mulVec (h : IsGIInvariant hkn G A J R) (nStar : Fin n → ℝ) :
    giVecZ hkn J nStar ⬝ᵥ (G *ᵥ giVecZ hkn J nStar) =
      giVecD2 hkn J nStar ⬝ᵥ giVecD2 hkn J nStar := by
  rw [giVecZ_def, mulVec_dotProduct_transpose_local, mulVec_mulVec, mulVec_mulVec,
    splitJ2_transpose_mul_G_mul_splitJ2 h, one_mulVec]
/-- Combined equality `nStar ⬝ᵥ z = z ⬝ᵥ (G *ᵥ z)` from `lem:directions`(ii). -/
theorem dotProduct_giVecZ_eq_quad (h : IsGIInvariant hkn G A J R) (nStar : Fin n → ℝ) :
    nStar ⬝ᵥ giVecZ hkn J nStar = giVecZ hkn J nStar ⬝ᵥ (G *ᵥ giVecZ hkn J nStar) := by
  rw [dotProduct_giVecZ_eq_sq, giVecZ_dotProduct_G_mulVec h]
/-- Nonnegativity `0 ≤ nStar ⬝ᵥ giVecZ hkn J nStar` (`lem:directions`(ii)). -/
theorem dotProduct_giVecZ_nonneg (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    0 ≤ nStar ⬝ᵥ giVecZ hkn J nStar := by
  rw [dotProduct_giVecZ_eq_sq]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
/-- Under `IsGIInvariant`, `giVecZ hkn J nStar = 0 ↔ giVecD2 hkn J nStar = 0`. -/
theorem giVecZ_eq_zero_iff_giVecD2_eq_zero (h : IsGIInvariant hkn G A J R) (nStar : Fin n → ℝ) :
    giVecZ hkn J nStar = 0 ↔ giVecD2 hkn J nStar = 0 := by
  refine ⟨fun hz ↦ ?_, fun hd2 ↦ by rw [giVecZ_def, hd2, mulVec_zero]⟩
  have hmul := congrArg (((splitJ2 hkn J)ᵀ * G) *ᵥ ·) hz
  rwa [giVecZ_def, mulVec_mulVec, splitJ2_transpose_mul_G_mul_splitJ2 h, one_mulVec,
    mulVec_zero] at hmul
/-- **Lemma `lem:directions`(ii), equality characterization**: `nStar ⬝ᵥ z = 0 ↔ z = 0`. -/
theorem dotProduct_giVecZ_eq_zero_iff (h : IsGIInvariant hkn G A J R) (nStar : Fin n → ℝ) :
    nStar ⬝ᵥ giVecZ hkn J nStar = 0 ↔ giVecZ hkn J nStar = 0 := by
  rw [dotProduct_giVecZ_eq_sq, dotProduct_self_eq_zero_iff_local,
    giVecZ_eq_zero_iff_giVecD2_eq_zero h]
/-- Strict positivity `0 < nStar ⬝ᵥ z ↔ z ≠ 0` (`lem:directions`(ii)). -/
theorem dotProduct_giVecZ_pos_iff (h : IsGIInvariant hkn G A J R) (nStar : Fin n → ℝ) :
    0 < nStar ⬝ᵥ giVecZ hkn J nStar ↔ giVecZ hkn J nStar ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ hz ↦ hne ((dotProduct_giVecZ_eq_zero_iff h nStar).mpr hz).symm,
    fun hz ↦ ⟨dotProduct_giVecZ_nonneg hkn J nStar,
      fun h0 ↦ hz ((dotProduct_giVecZ_eq_zero_iff h nStar).mp h0.symm)⟩⟩
/-- **Lemma `lem:directions`(iii)**: `G *ᵥ z = nStar - A *ᵥ r` under `IsGIInvariant` and
`IsUnit R`. -/
theorem G_mulVec_giVecZ (h : IsGIInvariant hkn G A J R) (hR : IsUnit R) (nStar : Fin n → ℝ) :
    G *ᵥ giVecZ hkn J nStar = nStar - A *ᵥ giVecR hkn R J nStar := by
  rw [giVecZ_eq_closed h hR nStar, sub_mulVec, mulVec_sub, mulVec_inv_cancel_local h.posDef]
  congr 1
  calc G *ᵥ ((G⁻¹ * A * (Aᵀ * G⁻¹ * A)⁻¹ * Aᵀ * G⁻¹) *ᵥ nStar)
      = G *ᵥ (G⁻¹ *ᵥ (A *ᵥ ((Aᵀ * G⁻¹ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (G⁻¹ *ᵥ nStar))))) := by
        simp only [Matrix.mul_assoc, mulVec_mulVec]
    _ = A *ᵥ giVecR hkn R J nStar := by
        rw [mulVec_inv_cancel_local h.posDef, ← giVecR_eq_closed h hR nStar]
/-- Inverse-Hessian residual form `z = G⁻¹ *ᵥ (nStar - A *ᵥ r)` (`lem:directions`(iii)). -/
theorem giVecZ_eq_inv_sub (h : IsGIInvariant hkn G A J R) (hR : IsUnit R) (nStar : Fin n → ℝ) :
    giVecZ hkn J nStar = G⁻¹ *ᵥ (nStar - A *ᵥ giVecR hkn R J nStar) := by
  rw [← G_mulVec_giVecZ h hR nStar, inv_mulVec_cancel_local h.posDef]
/-- **Lemma `lem:directions`(iv), coordinate form**: `z = 0 ↔ nStar = A *ᵥ r`. -/
theorem giVecZ_eq_zero_iff_eq_mulVec_giVecR (h : IsGIInvariant hkn G A J R) (hR : IsUnit R)
    (nStar : Fin n → ℝ) : giVecZ hkn J nStar = 0 ↔ nStar = A *ᵥ giVecR hkn R J nStar := by
  refine ⟨fun hz ↦ ?_, fun hn ↦ ?_⟩
  · have hGz := G_mulVec_giVecZ h hR nStar
    rw [hz, mulVec_zero] at hGz; exact sub_eq_zero.mp hGz.symm
  · rw [giVecZ_eq_inv_sub h hR nStar, sub_eq_zero.mpr hn, mulVec_zero]
/-- **Lemma `lem:directions`(iv), subspace form**: `z = 0 ↔ nStar ∈ Set.range A.mulVec`. -/
theorem giVecZ_eq_zero_iff_mem_range (h : IsGIInvariant hkn G A J R) (hR : IsUnit R)
    (nStar : Fin n → ℝ) : giVecZ hkn J nStar = 0 ↔ nStar ∈ Set.range A.mulVec := by
  refine ⟨fun hz ↦
    ⟨giVecR hkn R J nStar, ((giVecZ_eq_zero_iff_eq_mulVec_giVecR h hR nStar).mp hz).symm⟩, ?_⟩
  rintro ⟨y, rfl⟩
  have hposD : (dualHessian G A).PosDef :=
    posDef_dualHessian_of_injective h.posDef (h.isUnit_R_iff_injective.mp hR)
  have hr : giVecR hkn R J (A *ᵥ y) = y := by
    calc giVecR hkn R J (A *ᵥ y)
        = (dualHessian G A)⁻¹ *ᵥ (dualHessian G A *ᵥ y) := by
          rw [giVecR_eq_closed h hR (A *ᵥ y), dualHessian_def]
          simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = y := inv_mulVec_cancel_local hposD y
  exact (giVecZ_eq_zero_iff_eq_mulVec_giVecR h hR (A *ᵥ y)).mpr (by rw [hr])
/-- The $G$-orthogonal projection $\Pi = J_2 J_2^\top G$ onto $\ker(A^\top)$. -/
def giProjPi (hkn : k ≤ n) (J G : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  splitJ2 hkn J * (splitJ2 hkn J)ᵀ * G
lemma giProjPi_def (hkn : k ≤ n) (J G : Matrix (Fin n) (Fin n) ℝ) :
    giProjPi hkn J G = splitJ2 hkn J * (splitJ2 hkn J)ᵀ * G := by rfl

/-- Idempotence $\Pi^2 = \Pi$ of `giProjPi` under `IsGIInvariant`. -/
theorem giProjPi_mul_self (h : IsGIInvariant hkn G A J R) :
    giProjPi hkn J G * giProjPi hkn J G = giProjPi hkn J G := by
  calc giProjPi hkn J G * giProjPi hkn J G
      = splitJ2 hkn J * ((splitJ2 hkn J)ᵀ * G * splitJ2 hkn J) * (splitJ2 hkn J)ᵀ * G := by
        simp only [giProjPi_def, Matrix.mul_assoc]
    _ = giProjPi hkn J G := by
        rw [splitJ2_transpose_mul_G_mul_splitJ2 h, Matrix.mul_one, giProjPi_def]

/-- Self-adjointness of `giProjPi` in the $G$-inner product. -/
theorem giProjPi_G_selfAdjoint (h : IsGIInvariant hkn G A J R) (v w : Fin n → ℝ) :
    (giProjPi hkn J G *ᵥ v) ⬝ᵥ (G *ᵥ w) = v ⬝ᵥ (G *ᵥ (giProjPi hkn J G *ᵥ w)) := by
  have hsymm : G.IsSymm := isSymm_of_posDef_local h.posDef
  have hmat : (giProjPi hkn J G)ᵀ * G = G * giProjPi hkn J G := by
    simp only [giProjPi_def, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm.eq,
      Matrix.mul_assoc]
  rw [mulVec_dotProduct_transpose_local, mulVec_mulVec, hmat, ← mulVec_mulVec]

/-- Range of `giProjPi` equals $\ker(A^\top)$ when `IsGIInvariant` and `IsUnit R`. -/
theorem range_giProjPi_eq_ker_transpose (h : IsGIInvariant hkn G A J R) (hR : IsUnit R) :
    LinearMap.range (giProjPi hkn J G).mulVecLin = LinearMap.ker Aᵀ.mulVecLin := by
  rw [← range_splitJ2_eq_ker_transpose h hR]
  ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨(splitJ2 hkn J)ᵀ *ᵥ (G *ᵥ w),
      by simp only [giProjPi_def, Matrix.mul_assoc, mulVec_mulVec]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨splitJ2 hkn J *ᵥ u, by
      calc giProjPi hkn J G *ᵥ (splitJ2 hkn J *ᵥ u)
          = splitJ2 hkn J *ᵥ (((splitJ2 hkn J)ᵀ * G * splitJ2 hkn J) *ᵥ u) := by
            simp only [giProjPi_def, Matrix.mul_assoc, mulVec_mulVec]
        _ = splitJ2 hkn J *ᵥ u := by rw [splitJ2_transpose_mul_G_mul_splitJ2 h, one_mulVec]⟩

/-- `z` equals `giProjPi` applied to `G⁻¹ *ᵥ nStar`. -/
theorem giVecZ_eq_giProjPi_mulVec (h : IsGIInvariant hkn G A J R) (nStar : Fin n → ℝ) :
    giVecZ hkn J nStar = giProjPi hkn J G *ᵥ (G⁻¹ *ᵥ nStar) := by
  calc giVecZ hkn J nStar = splitJ2 hkn J *ᵥ ((splitJ2 hkn J)ᵀ *ᵥ nStar) := by
        rw [giVecZ_def, giVecD2_def]
    _ = splitJ2 hkn J *ᵥ ((splitJ2 hkn J)ᵀ *ᵥ (G *ᵥ (G⁻¹ *ᵥ nStar))) := by
        rw [mulVec_inv_cancel_local h.posDef]
    _ = giProjPi hkn J G *ᵥ (G⁻¹ *ᵥ nStar) := by
        simp only [giProjPi_def, Matrix.mul_assoc, mulVec_mulVec]

private lemma leastSquares_JT_decomp (h : IsGIInvariant hkn G A J R) (hR : IsUnit R)
    (nStar : Fin n → ℝ) (y : Fin k → ℝ) :
    ((Jᵀ * A) *ᵥ y - Jᵀ *ᵥ nStar) ⬝ᵥ ((Jᵀ * A) *ᵥ y - Jᵀ *ᵥ nStar) =
      ((Jᵀ * A) *ᵥ giVecR hkn R J nStar - Jᵀ *ᵥ nStar) ⬝ᵥ
        ((Jᵀ * A) *ᵥ giVecR hkn R J nStar - Jᵀ *ᵥ nStar) +
      (R *ᵥ (y - giVecR hkn R J nStar)) ⬝ᵥ (R *ᵥ (y - giVecR hkn R J nStar)) := by
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRr : R *ᵥ giVecR hkn R J nStar = giVecD1 hkn J nStar := by
    rw [giVecR_def, mulVec_mulVec, Matrix.mul_nonsing_inv R hdetR, one_mulVec]
  have hi := ((isGIInvariant_iff hkn G A J R).mp h).2.2
  have htop : ∀ w : Fin k → ℝ, ∀ l : Fin k,
      ((Jᵀ * A) *ᵥ w) (Fin.castLE hkn l) = (R *ᵥ w) l := fun w l ↦ by
    simp [mulVec, dotProduct, hi (Fin.castLE hkn l), l.isLt]
  have hbot : ∀ w : Fin k → ℝ, ∀ j : Fin (n - k),
      ((Jᵀ * A) *ᵥ w) ⟨k + j.1, by omega⟩ = 0 := fun w j ↦ by
    have hnot : ¬ (k + j.1 < k) := by omega
    simp [mulVec, dotProduct, hi ⟨k + j.1, by omega⟩, hnot]
  have hd1 : ∀ l : Fin k, (Jᵀ *ᵥ nStar) (Fin.castLE hkn l) = giVecD1 hkn J nStar l :=
    fun l ↦ by rw [← giVecD_def, giVecD1_eq_giVecD_castLE]
  have heval : ∀ w : Fin k → ℝ,
      ((Jᵀ * A) *ᵥ w - Jᵀ *ᵥ nStar) ⬝ᵥ ((Jᵀ * A) *ᵥ w - Jᵀ *ᵥ nStar) =
        (R *ᵥ w - giVecD1 hkn J nStar) ⬝ᵥ (R *ᵥ w - giVecD1 hkn J nStar) +
          ∑ j : Fin (n - k),
            (Jᵀ *ᵥ nStar) ⟨k + j.1, by omega⟩ * (Jᵀ *ᵥ nStar) ⟨k + j.1, by omega⟩ := fun w ↦ by
    simp only [dotProduct]; rw [sum_fin_split_local hkn]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ ↦ by simp [htop w l, hd1 l])
      (Finset.sum_congr rfl fun j _ ↦ by simp [hbot w j])
  rw [heval y, heval (giVecR hkn R J nStar), hRr, sub_self, zero_dotProduct, zero_add,
    ← hRr, ← mulVec_sub, add_comm]

/-- **Equation `eq:lsq` (Euclidean normal-factor form)**: `r = giVecR hkn R J nStar` minimizes
`‖(Jᵀ * A) *ᵥ y - Jᵀ *ᵥ nStar‖₂²` over all `y : Fin k → ℝ`. -/
theorem giVecR_leastSquares_JT (h : IsGIInvariant hkn G A J R) (hR : IsUnit R)
    (nStar : Fin n → ℝ) (y : Fin k → ℝ) :
    ((Jᵀ * A) *ᵥ giVecR hkn R J nStar - Jᵀ *ᵥ nStar) ⬝ᵥ
        ((Jᵀ * A) *ᵥ giVecR hkn R J nStar - Jᵀ *ᵥ nStar) ≤
      ((Jᵀ * A) *ᵥ y - Jᵀ *ᵥ nStar) ⬝ᵥ ((Jᵀ * A) *ᵥ y - Jᵀ *ᵥ nStar) := by
  rw [leastSquares_JT_decomp h hR nStar y]
  linarith [show 0 ≤ (R *ᵥ (y - giVecR hkn R J nStar)) ⬝ᵥ (R *ᵥ (y - giVecR hkn R J nStar)) from
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _]

/-- Uniqueness of the minimizer in `giVecR_leastSquares_JT`. -/
theorem giVecR_leastSquares_JT_eq_iff (h : IsGIInvariant hkn G A J R) (hR : IsUnit R)
    (nStar : Fin n → ℝ) (y : Fin k → ℝ) :
    ((Jᵀ * A) *ᵥ y - Jᵀ *ᵥ nStar) ⬝ᵥ ((Jᵀ * A) *ᵥ y - Jᵀ *ᵥ nStar) =
      ((Jᵀ * A) *ᵥ giVecR hkn R J nStar - Jᵀ *ᵥ nStar) ⬝ᵥ
        ((Jᵀ * A) *ᵥ giVecR hkn R J nStar - Jᵀ *ᵥ nStar) ↔
      y = giVecR hkn R J nStar := by
  rw [leastSquares_JT_decomp h hR nStar y, add_eq_left, dotProduct_self_eq_zero_iff_local]
  have hinj : Function.Injective R.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hR
  exact ⟨fun h0 ↦ sub_eq_zero.mp (hinj (by rw [h0, mulVec_zero])),
    fun hy ↦ by rw [hy, sub_self, mulVec_zero]⟩

private lemma Ginv_quad_eq_JT_sq (h : IsGIInvariant hkn G A J R) (nStar : Fin n → ℝ)
    (y : Fin k → ℝ) :
    (A *ᵥ y - nStar) ⬝ᵥ (G⁻¹ *ᵥ (A *ᵥ y - nStar)) =
      ((Jᵀ * A) *ᵥ y - Jᵀ *ᵥ nStar) ⬝ᵥ ((Jᵀ * A) *ᵥ y - Jᵀ *ᵥ nStar) := by
  rw [← h.mul_transpose_eq_inv, ← mulVec_mulVec, dotProduct_mulVec_transpose_local,
    mulVec_sub, mulVec_mulVec]

/-- **Equation `eq:lsq` ($G^{-1}$-metric form)**: `r = giVecR hkn R J nStar` minimizes
$(A y - n_*)^\top G^{-1} (A y - n_*)$ over all `y : Fin k → ℝ`. -/
theorem giVecR_leastSquares_Ginv (h : IsGIInvariant hkn G A J R) (hR : IsUnit R)
    (nStar : Fin n → ℝ) (y : Fin k → ℝ) :
    (A *ᵥ giVecR hkn R J nStar - nStar) ⬝ᵥ (G⁻¹ *ᵥ (A *ᵥ giVecR hkn R J nStar - nStar)) ≤
      (A *ᵥ y - nStar) ⬝ᵥ (G⁻¹ *ᵥ (A *ᵥ y - nStar)) := by
  rw [Ginv_quad_eq_JT_sq h nStar (giVecR hkn R J nStar), Ginv_quad_eq_JT_sq h nStar y]
  exact giVecR_leastSquares_JT h hR nStar y

/-- Uniqueness of the $G^{-1}$-least-squares minimizer `r = giVecR hkn R J nStar` (`eq:lsq`). -/
theorem giVecR_leastSquares_Ginv_eq_iff (h : IsGIInvariant hkn G A J R) (hR : IsUnit R)
    (nStar : Fin n → ℝ) (y : Fin k → ℝ) :
    (A *ᵥ y - nStar) ⬝ᵥ (G⁻¹ *ᵥ (A *ᵥ y - nStar)) =
      (A *ᵥ giVecR hkn R J nStar - nStar) ⬝ᵥ (G⁻¹ *ᵥ (A *ᵥ giVecR hkn R J nStar - nStar)) ↔
      y = giVecR hkn R J nStar := by
  rw [Ginv_quad_eq_JT_sq h nStar y, Ginv_quad_eq_JT_sq h nStar (giVecR hkn R J nStar)]
  exact giVecR_leastSquares_JT_eq_iff h hR nStar y
end SearchDirectionsProperties

/-! ### 4. Affine Path, Step Limits, Updates, and Reversed Steps (`prop:path`, `eq:t1`, `eq:t2`) -/

section AffinePathAndSteps
variable {n m k : ℕ}

/-- Primal affine path $x(t) = x + t z$ (`eq:path`). -/
def affinePathX (x z : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := x + t • z
lemma affinePathX_def (x z : Fin n → ℝ) (t : ℝ) : affinePathX x z t = x + t • z := by rfl
@[simp, grind =] lemma affinePathX_zero (x z : Fin n → ℝ) : affinePathX x z 0 = x := by
  simp [affinePathX_def]
@[simp, grind =] lemma affinePathX_zero_dir (x : Fin n → ℝ) (t : ℝ) : affinePathX x 0 t = x := by
  simp [affinePathX_def]
/-- Working-set multiplier affine path $u(t) = u - t r$ (`eq:path`). -/
def affinePathU (u r : Fin k → ℝ) (t : ℝ) : Fin k → ℝ := u - t • r
lemma affinePathU_def (u r : Fin k → ℝ) (t : ℝ) : affinePathU u r t = u - t • r := by rfl
@[simp, grind =] lemma affinePathU_zero (u r : Fin k → ℝ) : affinePathU u r 0 = u := by
  simp [affinePathU_def]
@[simp, grind =] lemma affinePathU_zero_dir (u : Fin k → ℝ) (t : ℝ) : affinePathU u 0 t = u := by
  simp [affinePathU_def]
lemma affinePathU_apply (u r : Fin k → ℝ) (t : ℝ) (p : Fin k) :
    affinePathU u r t p = u p - t * r p := by rfl
/-- Entering-constraint multiplier affine path $u_*(t) = u_* + t$ (`eq:path`). -/
def affinePathUStar (uStar t : ℝ) : ℝ := uStar + t
lemma affinePathUStar_def (uStar t : ℝ) : affinePathUStar uStar t = uStar + t := by rfl
@[simp, grind =] lemma affinePathUStar_zero (uStar : ℝ) : affinePathUStar uStar 0 = uStar := by
  simp [affinePathUStar_def]
@[simp, grind =] lemma affinePathUStar_zero_left (t : ℝ) : affinePathUStar 0 t = t := by
  simp [affinePathUStar_def]
/-- **Proposition `prop:path` (working-set feasibility)**: $A^\top x = b_{\mathcal{A}}$ and
$A^\top z = 0$ imply $A^\top x(t) = b_{\mathcal{A}}$ for all $t \in \mathbb{R}$. -/
theorem affinePath_workingSet_eq {A : Matrix (Fin n) (Fin k) ℝ} {bAct : Fin k → ℝ}
    {x z : Fin n → ℝ} (hx : Aᵀ *ᵥ x = bAct) (hz : Aᵀ *ᵥ z = 0) (t : ℝ) :
    Aᵀ *ᵥ affinePathX x z t = bAct := by
  rw [affinePathX_def, mulVec_add, mulVec_smul, hx, hz, smul_zero, add_zero]
/-- **Proposition `prop:path` (`eq:pathstat`)**: $G x - a = A u + u_* n_*$ and $G z = n_* - A r$
imply $G x(t) - a = A u(t) + u_*(t) n_*$ for all $t \in \mathbb{R}$. -/
theorem affinePath_stationarity {G : Matrix (Fin n) (Fin n) ℝ} {a nStar : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {x z : Fin n → ℝ} {u r : Fin k → ℝ} {uStar : ℝ}
    (hstat : G *ᵥ x - a = A *ᵥ u + uStar • nStar) (hGz : G *ᵥ z = nStar - A *ᵥ r) (t : ℝ) :
    G *ᵥ affinePathX x z t - a =
      A *ᵥ affinePathU u r t + affinePathUStar uStar t • nStar := by
  rw [affinePathX_def, affinePathU_def, affinePathUStar_def, mulVec_add, mulVec_smul, mulVec_sub,
    mulVec_smul, add_sub_right_comm, hstat, hGz, smul_sub, add_smul]
  abel
/-- Entering slack along the path: $n_*^\top x(t) - b_* = (n_*^\top x - b_*) + t (n_*^\top z)$. -/
theorem affinePath_slack_eq (nStar : Fin n → ℝ) (bStar : ℝ) (x z : Fin n → ℝ) (t : ℝ) :
    nStar ⬝ᵥ affinePathX x z t - bStar = (nStar ⬝ᵥ x - bStar) + t * (nStar ⬝ᵥ z) := by
  rw [affinePathX_def, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
/-- Working-set inequality indices blocking positive steps (`mEq ≤ act p` and `0 < r p`). -/
noncomputable def dualBlockingIndices (mEq : ℕ) (act : Fin k → Fin m) (r : Fin k → ℝ) :
    Finset (Fin k) :=
  Finset.univ.filter fun p ↦ mEq ≤ (act p : ℕ) ∧ 0 < r p
lemma mem_dualBlockingIndices_iff {mEq : ℕ} {act : Fin k → Fin m} {r : Fin k → ℝ} {p : Fin k} :
    p ∈ dualBlockingIndices mEq act r ↔ mEq ≤ (act p : ℕ) ∧ 0 < r p := by
  simp [dualBlockingIndices]
@[simp, grind =] lemma dualBlockingIndices_zero (mEq : ℕ) (act : Fin 0 → Fin m) (r : Fin 0 → ℝ) :
    dualBlockingIndices mEq act r = ∅ := by ext p; exact Fin.elim0 p
/-- Dual ratio-test step limit $t_1 \in \mathbb{R}_{\ge 0}^\infty$ (`eq:t1`), equal to `⊤` (`+∞`)
when `dualBlockingIndices mEq act r` is empty. -/
noncomputable def dualStepBound (mEq : ℕ) (act : Fin k → Fin m) (u r : Fin k → ℝ) : ℝ≥0∞ :=
  (dualBlockingIndices mEq act r).inf fun p ↦ ENNReal.ofReal (u p / r p)
lemma dualStepBound_def (mEq : ℕ) (act : Fin k → Fin m) (u r : Fin k → ℝ) :
    dualStepBound mEq act u r =
      (dualBlockingIndices mEq act r).inf fun p ↦ ENNReal.ofReal (u p / r p) := by rfl
@[simp, grind =] lemma dualStepBound_empty_act (mEq : ℕ) (act : Fin 0 → Fin m) (u r : Fin 0 → ℝ) :
    dualStepBound mEq act u r = ⊤ := by simp [dualStepBound_def]

/-- `dualStepBound mEq act u r = ⊤` iff `r p ≤ 0` for every inequality `p` in the working set. -/
theorem dualStepBound_eq_top_iff {mEq : ℕ} {act : Fin k → Fin m} {u r : Fin k → ℝ} :
    dualStepBound mEq act u r = ⊤ ↔ ∀ p : Fin k, mEq ≤ (act p : ℕ) → r p ≤ 0 := by
  rw [dualStepBound_def, ← top_le_iff, Finset.le_inf_iff]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · by_contra hlt
    exact ENNReal.ofReal_ne_top
      (top_le_iff.mp (h p (mem_dualBlockingIndices_iff.mpr ⟨hp, lt_of_not_ge hlt⟩)))
  · obtain ⟨hm, hr⟩ := mem_dualBlockingIndices_iff.mp hp
    exact absurd hr (not_lt_of_ge (h p hm))

/-- **Ratio-test characterization (`eq:t1`)**: when `0 ≤ u p` on active inequalities and `0 ≤ t`,
every active inequality multiplier stays nonnegative iff `ENNReal.ofReal t ≤ dualStepBound`. -/
theorem affinePathU_nonneg_iff_le_dualStepBound {mEq : ℕ} {act : Fin k → Fin m}
    {u r : Fin k → ℝ} (hu : ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ u p) {t : ℝ} (ht : 0 ≤ t) :
    (∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ affinePathU u r t p) ↔
      ENNReal.ofReal t ≤ dualStepBound mEq act u r := by
  rw [dualStepBound_def, Finset.le_inf_iff]
  refine ⟨fun h p hp ↦ ?_, fun h p hm ↦ ?_⟩
  · obtain ⟨hm, hr⟩ := mem_dualBlockingIndices_iff.mp hp
    have hup := h p hm; rw [affinePathU_apply, sub_nonneg] at hup
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hr).mpr hup)
  · rw [affinePathU_apply, sub_nonneg]
    by_cases hr : 0 < r p
    · have hle := h p (mem_dualBlockingIndices_iff.mpr ⟨hm, hr⟩)
      exact (le_div_iff₀ hr).mp ((ENNReal.ofReal_le_ofReal_iff (div_nonneg (hu p hm) hr.le)).mp hle)
    · linarith [hu p hm, mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hr)]

/-- Attainment of finite `dualStepBound`: there exists `pDel ∈ dualBlockingIndices mEq act r` with
`t₁ = u pDel / r pDel ≥ 0` and `affinePathU u r t₁ pDel = 0` (`eq:t1`). -/
theorem exists_mem_dualBlockingIndices_eq_dualStepBound {mEq : ℕ} {act : Fin k → Fin m}
    {u r : Fin k → ℝ} (hu : ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ u p)
    (hfin : dualStepBound mEq act u r ≠ ⊤) :
    ∃ pDel ∈ dualBlockingIndices mEq act r,
      dualStepBound mEq act u r = ENNReal.ofReal (u pDel / r pDel) ∧
        0 ≤ u pDel / r pDel ∧ affinePathU u r (u pDel / r pDel) pDel = 0 := by
  have hne : (dualBlockingIndices mEq act r).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; exact hfin (by simp [dualStepBound_def, hemp])
  obtain ⟨pDel, hpDel, hmin⟩ := Finset.exists_min_image (dualBlockingIndices mEq act r)
    (fun p ↦ ENNReal.ofReal (u p / r p)) hne
  obtain ⟨hm, hr⟩ := mem_dualBlockingIndices_iff.mp hpDel
  refine ⟨pDel, hpDel, le_antisymm (Finset.inf_le hpDel) (Finset.le_inf hmin),
    div_nonneg (hu pDel hm) hr.le, ?_⟩
  rw [affinePathU_apply, div_mul_cancel₀ _ hr.ne', sub_self]

private lemma partialStep_drop_core {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {a nStar : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {act : Fin (k + 1) → Fin m} {x z : Fin n → ℝ} {u r : Fin (k + 1) → ℝ} {uStar t : ℝ}
    (hx : (C.submatrix id act)ᵀ *ᵥ x = b ∘ act) (hz : (C.submatrix id act)ᵀ *ᵥ z = 0)
    (hstat : G *ᵥ x - a = C.submatrix id act *ᵥ u + uStar • nStar)
    (hGz : G *ᵥ z = nStar - C.submatrix id act *ᵥ r)
    (hnonneg : ∀ p : Fin (k + 1), mEq ≤ (act p : ℕ) → 0 ≤ affinePathU u r t p)
    (pDel : Fin (k + 1)) (hzero : affinePathU u r t pDel = 0) :
    let act' := act ∘ pDel.succAbove
    let u' := affinePathU u r t ∘ pDel.succAbove
    (C.submatrix id act')ᵀ *ᵥ affinePathX x z t = b ∘ act' ∧
      G *ᵥ affinePathX x z t - a =
        C.submatrix id act' *ᵥ u' + affinePathUStar uStar t • nStar ∧
      (∀ q : Fin k, mEq ≤ (act' q : ℕ) → 0 ≤ u' q) := by
  have hwork := affinePath_workingSet_eq hx hz t
  have hpath := affinePath_stationarity hstat hGz t
  refine ⟨?_, ?_, fun q hq ↦ hnonneg (pDel.succAbove q) hq⟩
  · ext q
    simpa [mulVec, dotProduct, submatrix_apply, Function.comp_apply] using
      congrFun hwork (pDel.succAbove q)
  · have hmul : C.submatrix id act *ᵥ affinePathU u r t =
        C.submatrix id (act ∘ pDel.succAbove) *ᵥ (affinePathU u r t ∘ pDel.succAbove) := by
      ext row; simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
      rw [Fin.sum_univ_succAbove _ pDel, hzero, mul_zero, zero_add]
    rwa [hmul] at hpath

private lemma fullStep_snoc_subproblemSol {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {act : Fin k → Fin m} {iStar : Fin m}
    {x z : Fin n → ℝ} {u r : Fin k → ℝ} {uStar t : ℝ}
    (hx : (C.submatrix id act)ᵀ *ᵥ x = b ∘ act) (hz : (C.submatrix id act)ᵀ *ᵥ z = 0)
    (hstat : G *ᵥ x - a = C.submatrix id act *ᵥ u + uStar • fun row ↦ C row iStar)
    (hGz : G *ᵥ z = (fun row ↦ C row iStar) - C.submatrix id act *ᵥ r)
    (hit : (Cᵀ *ᵥ affinePathX x z t) iStar = b iStar) :
    IsSubproblemSol G a (C.submatrix id (Fin.snoc act iStar)) (b ∘ Fin.snoc act iStar)
      (affinePathX x z t) (Fin.snoc (affinePathU u r t) (affinePathUStar uStar t)) := by
  have hwork := affinePath_workingSet_eq hx hz t
  have hpath := affinePath_stationarity hstat hGz t
  rw [isSubproblemSol_iff]; refine ⟨?_, ?_⟩
  · ext p; refine Fin.lastCases ?_ (fun q ↦ ?_) p
    · simpa [mulVec, dotProduct, submatrix_apply, Fin.snoc_last] using hit
    · simpa [mulVec, dotProduct, submatrix_apply, Fin.snoc_castSucc] using congrFun hwork q
  · rw [hpath]; ext row
    simp only [mulVec, dotProduct, submatrix_apply, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]

/-- **Partial-step deletion (`s4_iteration.tex` lines 192–196)**: dropping a blocking index `pDel`
at `0 ≤ t` with `ENNReal.ofReal t ≤ dualStepBound` and `affinePathU u r t pDel = 0` preserves
working-set equalities, augmented stationarity (`eq:pathstat`), and inequality multiplier signs. -/
theorem affinePath_partialStep_drop {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {a nStar : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {act : Fin (k + 1) → Fin m} {x z : Fin n → ℝ} {u r : Fin (k + 1) → ℝ} {uStar t : ℝ}
    (hx : (C.submatrix id act)ᵀ *ᵥ x = b ∘ act) (hz : (C.submatrix id act)ᵀ *ᵥ z = 0)
    (hstat : G *ᵥ x - a = C.submatrix id act *ᵥ u + uStar • nStar)
    (hGz : G *ᵥ z = nStar - C.submatrix id act *ᵥ r)
    (hu : ∀ p : Fin (k + 1), mEq ≤ (act p : ℕ) → 0 ≤ u p)
    (ht : 0 ≤ t) (hle : ENNReal.ofReal t ≤ dualStepBound mEq act u r)
    (pDel : Fin (k + 1)) (hzero : affinePathU u r t pDel = 0) :
    let act' := act ∘ pDel.succAbove
    let u' := affinePathU u r t ∘ pDel.succAbove
    (C.submatrix id act')ᵀ *ᵥ affinePathX x z t = b ∘ act' ∧
      G *ᵥ affinePathX x z t - a =
        C.submatrix id act' *ᵥ u' + affinePathUStar uStar t • nStar ∧
      (∀ q : Fin k, mEq ≤ (act' q : ℕ) → 0 ≤ u' q) :=
  partialStep_drop_core hx hz hstat hGz
    ((affinePathU_nonneg_iff_le_dualStepBound hu ht).mpr hle) pDel hzero

/-- Signed primal step $t_2 = -s_{i_*} / (n_*^\top z)$ (`eq:t2` / `rem:reverse`). -/
noncomputable def primalStepSigned (sStar : ℝ) (nStar z : Fin n → ℝ) : ℝ :=
  -sStar / (nStar ⬝ᵥ z)
lemma primalStepSigned_def (sStar : ℝ) (nStar z : Fin n → ℝ) :
    primalStepSigned sStar nStar z = -sStar / (nStar ⬝ᵥ z) := by rfl
/-- Primal step magnitude bound $|t_2| \in \mathbb{R}_{\ge 0}^\infty$ (`eq:t2`), equal to `⊤`
when `z = 0`. -/
noncomputable def primalStepBound (sStar : ℝ) (nStar z : Fin n → ℝ) : ℝ≥0∞ := by
  classical exact if z = 0 then ⊤ else ENNReal.ofReal (|sStar| / (nStar ⬝ᵥ z))
lemma primalStepBound_of_eq_zero (sStar : ℝ) (nStar : Fin n → ℝ) {z : Fin n → ℝ} (hz : z = 0) :
    primalStepBound sStar nStar z = ⊤ := by classical simp [primalStepBound, hz]
lemma primalStepBound_of_ne_zero (sStar : ℝ) (nStar : Fin n → ℝ) {z : Fin n → ℝ} (hz : z ≠ 0) :
    primalStepBound sStar nStar z = ENNReal.ofReal (|sStar| / (nStar ⬝ᵥ z)) := by
  classical simp [primalStepBound, hz]
@[simp, grind =] lemma primalStepBound_zero_dir (sStar : ℝ) (nStar : Fin n → ℝ) :
    primalStepBound sStar nStar 0 = ⊤ := primalStepBound_of_eq_zero sStar nStar rfl
/-- When `sStar < 0`, `primalStepSigned sStar nStar z = |sStar| / (nStar ⬝ᵥ z)` (`eq:t2`). -/
theorem primalStepSigned_of_neg {sStar : ℝ} (hs : sStar < 0) (nStar z : Fin n → ℝ) :
    primalStepSigned sStar nStar z = |sStar| / (nStar ⬝ᵥ z) := by
  rw [primalStepSigned_def, abs_of_neg hs]
/-- Under `rem:reverse` (`0 < sStar`), `primalStepSigned` equals `-|sStar| / (nStar ⬝ᵥ z)`. -/
theorem primalStepSigned_of_pos {sStar : ℝ} (hs : 0 < sStar) (nStar z : Fin n → ℝ) :
    primalStepSigned sStar nStar z = -|sStar| / (nStar ⬝ᵥ z) := by
  rw [primalStepSigned_def, abs_of_pos hs]
/-- At `t = primalStepSigned (nStar ⬝ᵥ x - bStar) nStar z` with `nStar ⬝ᵥ z ≠ 0`, the entering
constraint's slack reaches zero (`nStar ⬝ᵥ affinePathX x z t = bStar`). -/
theorem affinePath_slack_primalStepSigned {nStar x z : Fin n → ℝ} {bStar : ℝ}
    (hnz : nStar ⬝ᵥ z ≠ 0) :
    nStar ⬝ᵥ affinePathX x z (primalStepSigned (nStar ⬝ᵥ x - bStar) nStar z) = bStar := by
  have h := affinePath_slack_eq nStar bStar x z (primalStepSigned (nStar ⬝ᵥ x - bStar) nStar z)
  rw [primalStepSigned_def, div_mul_cancel₀ _ hnz, add_neg_cancel] at h
  exact sub_eq_zero.mp h
/-- **Full-step insertion (`s4_iteration.tex` lines 187–192)**: appending `iStar` via `Fin.snoc` at
`0 ≤ t ≤ t₁` where `(Cᵀ *ᵥ affinePathX x z t) iStar = b iStar` restores `IsDualActiveState`. -/
theorem isDualActiveState_fullStep_snoc {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {a : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {act : Fin k → Fin m} {iStar : Fin m} {x z : Fin n → ℝ} {u r : Fin k → ℝ} {uStar t : ℝ}
    (hx : (C.submatrix id act)ᵀ *ᵥ x = b ∘ act) (hz : (C.submatrix id act)ᵀ *ᵥ z = 0)
    (hstat : G *ᵥ x - a = C.submatrix id act *ᵥ u + uStar • fun row ↦ C row iStar)
    (hGz : G *ᵥ z = (fun row ↦ C row iStar) - C.submatrix id act *ᵥ r)
    (hu : ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ u p)
    (ht : 0 ≤ t) (hle : ENNReal.ofReal t ≤ dualStepBound mEq act u r)
    (hit : (Cᵀ *ᵥ affinePathX x z t) iStar = b iStar)
    (huStar_nonneg : mEq ≤ (iStar : ℕ) → 0 ≤ affinePathUStar uStar t) :
    IsDualActiveState mEq G a C b (Fin.snoc act iStar) (affinePathX x z t)
      (Fin.snoc (affinePathU u r t) (affinePathUStar uStar t)) := by
  have hnonneg := (affinePathU_nonneg_iff_le_dualStepBound hu ht).mpr hle
  refine ⟨fullStep_snoc_subproblemSol hx hz hstat hGz hit, Fin.lastCases ?_ fun q ↦ ?_⟩
  · intro hp; rw [Fin.snoc_last] at hp ⊢; exact huStar_nonneg hp
  · intro hp; rw [Fin.snoc_castSucc] at hp ⊢; exact hnonneg q hp
/-- **Reversed ratio-test characterization (`rem:reverse`)**: for `t = -τ` (`0 ≤ τ`), active
inequality multipliers stay nonnegative iff `ENNReal.ofReal τ ≤ dualStepBound mEq act u (-r)`. -/
theorem affinePathU_nonneg_neg_iff_le_dualStepBound {mEq : ℕ} {act : Fin k → Fin m}
    {u r : Fin k → ℝ} (hu : ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ u p) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ affinePathU u r (-τ) p) ↔
      ENNReal.ofReal τ ≤ dualStepBound mEq act u (-r) := by
  rw [show affinePathU u r (-τ) = affinePathU u (-r) τ by ext p; simp [affinePathU_def]]
  exact affinePathU_nonneg_iff_le_dualStepBound hu hτ
/-- **Reversed partial-step deletion (`rem:reverse`)**: dropping `pDel` at negative step `t = -τ`
(`0 ≤ τ ≤ τ₁` against `-r`) preserves working-set equalities, stationarity, and multiplier signs. -/
theorem affinePath_partialStep_drop_reverse {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {a nStar : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {act : Fin (k + 1) → Fin m} {x z : Fin n → ℝ} {u r : Fin (k + 1) → ℝ} {uStar τ : ℝ}
    (hx : (C.submatrix id act)ᵀ *ᵥ x = b ∘ act) (hz : (C.submatrix id act)ᵀ *ᵥ z = 0)
    (hstat : G *ᵥ x - a = C.submatrix id act *ᵥ u + uStar • nStar)
    (hGz : G *ᵥ z = nStar - C.submatrix id act *ᵥ r)
    (hu : ∀ p : Fin (k + 1), mEq ≤ (act p : ℕ) → 0 ≤ u p)
    (hτ : 0 ≤ τ) (hle : ENNReal.ofReal τ ≤ dualStepBound mEq act u (-r))
    (pDel : Fin (k + 1)) (hzero : affinePathU u r (-τ) pDel = 0) :
    let act' := act ∘ pDel.succAbove
    let u' := affinePathU u r (-τ) ∘ pDel.succAbove
    (C.submatrix id act')ᵀ *ᵥ affinePathX x z (-τ) = b ∘ act' ∧
      G *ᵥ affinePathX x z (-τ) - a =
        C.submatrix id act' *ᵥ u' + affinePathUStar uStar (-τ) • nStar ∧
      (∀ q : Fin k, mEq ≤ (act' q : ℕ) → 0 ≤ u' q) :=
  partialStep_drop_core hx hz hstat hGz
    ((affinePathU_nonneg_neg_iff_le_dualStepBound hu hτ).mpr hle) pDel hzero
/-- **Reversed full-step insertion (`rem:reverse`)**: for an equality `(iStar : ℕ) < mEq` violated
from above, taking `t = -τ` (`0 ≤ τ ≤ τ₁` against `-r`) to zero slack gives `IsDualActiveState`. -/
theorem isDualActiveState_fullStep_snoc_reverse {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {a : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {act : Fin k → Fin m} {iStar : Fin m} (hiStar : (iStar : ℕ) < mEq)
    {x z : Fin n → ℝ} {u r : Fin k → ℝ} {uStar τ : ℝ}
    (hx : (C.submatrix id act)ᵀ *ᵥ x = b ∘ act) (hz : (C.submatrix id act)ᵀ *ᵥ z = 0)
    (hstat : G *ᵥ x - a = C.submatrix id act *ᵥ u + uStar • fun row ↦ C row iStar)
    (hGz : G *ᵥ z = (fun row ↦ C row iStar) - C.submatrix id act *ᵥ r)
    (hu : ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ u p)
    (hτ : 0 ≤ τ) (hle : ENNReal.ofReal τ ≤ dualStepBound mEq act u (-r))
    (hit : (Cᵀ *ᵥ affinePathX x z (-τ)) iStar = b iStar) :
    IsDualActiveState mEq G a C b (Fin.snoc act iStar) (affinePathX x z (-τ))
      (Fin.snoc (affinePathU u r (-τ)) (affinePathUStar uStar (-τ))) := by
  have hnonneg := (affinePathU_nonneg_neg_iff_le_dualStepBound hu hτ).mpr hle
  refine ⟨fullStep_snoc_subproblemSol hx hz hstat hGz hit, Fin.lastCases ?_ fun q ↦ ?_⟩
  · intro hp; rw [Fin.snoc_last] at hp; omega
  · intro hp; rw [Fin.snoc_castSucc] at hp ⊢; exact hnonneg q hp
end AffinePathAndSteps

/-! ### 5. Exact Quadratic Objective Increment (`eq:increment`, `prop:increment`) -/

section ObjectiveIncrement
variable {n k : ℕ}

/-- **Proposition `prop:increment` (`eq:increment`, abstract direction form)**: along
`affinePathX x z t`, whenever `G.IsSymm`, `Aᵀ *ᵥ z = 0`, `z ⬝ᵥ (G *ᵥ z) = nStar ⬝ᵥ z`, and
`G *ᵥ x - a = A *ᵥ u + uStar • nStar`,
$$f(x(t)) - f(x) = t \Bigl(\frac{t}{2} + u_*\Bigr) (n_*^\top z).$$ -/
theorem qpObjGI_affinePath_sub {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm)
    {a nStar x z : Fin n → ℝ} {A : Matrix (Fin n) (Fin k) ℝ} {u : Fin k → ℝ} {uStar : ℝ}
    (hzA : Aᵀ *ᵥ z = 0) (hzG : z ⬝ᵥ (G *ᵥ z) = nStar ⬝ᵥ z)
    (hstat : G *ᵥ x - a = A *ᵥ u + uStar • nStar) (t : ℝ) :
    qpObjGI G a (affinePathX x z t) - qpObjGI G a x =
      t * (t / 2 + uStar) * (nStar ⬝ᵥ z) := by
  have hlin : (G *ᵥ x - a) ⬝ᵥ (t • z) = t * uStar * (nStar ⬝ᵥ z) := by
    rw [hstat, dotProduct_smul, smul_eq_mul, add_dotProduct, mulVec_dotProduct_transpose_local,
      hzA, dotProduct_zero, zero_add, smul_dotProduct, smul_eq_mul, mul_assoc]
  have hquad : (t • z) ⬝ᵥ (G *ᵥ (t • z)) = t ^ 2 * (nStar ⬝ᵥ z) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hzG]; ring
  rw [affinePathX_def, qpObjGI_add hG a x (t • z), hlin, hquad]; ring

/-- **Proposition `prop:increment` (`eq:increment`, `giVecZ` form)**: under `IsGIInvariant`,
`qpObjGI G a (affinePathX x (giVecZ hkn J nStar) t) - qpObjGI G a x =
t * (t / 2 + uStar) * (nStar ⬝ᵥ giVecZ hkn J nStar)`. -/
theorem qpObjGI_affinePath_sub_giVecZ {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (h : IsGIInvariant hkn G A J R) {a nStar x : Fin n → ℝ} {u : Fin k → ℝ} {uStar : ℝ}
    (hstat : G *ᵥ x - a = A *ᵥ u + uStar • nStar) (t : ℝ) :
    qpObjGI G a (affinePathX x (giVecZ hkn J nStar) t) - qpObjGI G a x =
      t * (t / 2 + uStar) * (nStar ⬝ᵥ giVecZ hkn J nStar) :=
  qpObjGI_affinePath_sub (isSymm_of_posDef_local h.posDef) (transpose_mulVec_giVecZ h nStar)
    (dotProduct_giVecZ_eq_quad h nStar).symm hstat t

/-- Nonnegativity of the objective increment whenever `0 ≤ t * uStar`. -/
theorem qpObjGI_affinePath_sub_nonneg {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (h : IsGIInvariant hkn G A J R) {a nStar x : Fin n → ℝ} {u : Fin k → ℝ} {uStar t : ℝ}
    (hstat : G *ᵥ x - a = A *ᵥ u + uStar • nStar) (hsign : 0 ≤ t * uStar) :
    0 ≤ qpObjGI G a (affinePathX x (giVecZ hkn J nStar) t) - qpObjGI G a x := by
  rw [qpObjGI_affinePath_sub_giVecZ h hstat t]
  refine mul_nonneg ?_ (dotProduct_giVecZ_nonneg hkn J nStar)
  have hfactor : t * (t / 2 + uStar) = t ^ 2 / 2 + t * uStar := by ring
  rw [hfactor]; nlinarith [sq_nonneg t]

/-- **Proposition `prop:increment` (strict positivity)**: the objective increment is strictly
positive whenever `giVecZ hkn J nStar ≠ 0`, `t ≠ 0`, and `0 ≤ t * uStar` (covering both standard
steps `0 < t ∧ 0 ≤ uStar` and reversed equality steps `t < 0 ∧ uStar ≤ 0` of `rem:reverse`). -/
theorem qpObjGI_affinePath_sub_pos {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (h : IsGIInvariant hkn G A J R) {a nStar x : Fin n → ℝ} {u : Fin k → ℝ} {uStar t : ℝ}
    (hstat : G *ᵥ x - a = A *ᵥ u + uStar • nStar) (hz : giVecZ hkn J nStar ≠ 0) (ht : t ≠ 0)
    (hsign : 0 ≤ t * uStar) :
    0 < qpObjGI G a (affinePathX x (giVecZ hkn J nStar) t) - qpObjGI G a x := by
  rw [qpObjGI_affinePath_sub_giVecZ h hstat t]
  refine mul_pos ?_ ((dotProduct_giVecZ_pos_iff h nStar).mpr hz)
  have hfactor : t * (t / 2 + uStar) = t ^ 2 / 2 + t * uStar := by ring
  rw [hfactor]; nlinarith [sq_pos_of_ne_zero ht]
end ObjectiveIncrement

/-! ### 6. Reversed-Step Counterexample (Algorithm 1 under Remark 4.3) -/

section ReversedStepCounterexample

/-- **Reversed-step counterexample (Algorithm 1 under Remark 4.3)**: on a feasible,
positive definite, invertible-`C` `Fin 2` QP (`G = 1`, `C = Matrix.of ![![1, 0], ![-1, 1]]`,
`b = ![-3, 1]`, `mEq = 1`), starting from a valid working-set state `act = ![1]`, `x = ![0, 1]`,
`u = ![1]`, entering equality `0` has `s₀ = 2 > 0`, reversed dual limit `τ₁ = 1`, and primal
limit `τ₂ = 2`, so the step must be a partial drop of length `1` (`t = -1`). Evaluating
`min(t₁, t₂)` and `t₂ ≤ t₁` directly with signed `t₂ = -2` forces a full step `t = -2` and makes
the active inequality multiplier negative (`-1 < 0`). -/
theorem errata_algGI_reverse_min_counterexample :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (b : Fin 2 → ℝ) (act : Fin 1 → Fin 2) (J : Matrix (Fin 2) (Fin 2) ℝ)
      (R : Matrix (Fin 1) (Fin 1) ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      G.PosDef ∧ Function.Injective C.mulVec ∧ (feasibleSetGI 1 C b).Nonempty ∧
        IsGIInvariant (Nat.le_succ 1) G (C.submatrix id act) J R ∧ IsUnit R ∧
        IsDualActiveState 1 G a C b act x u ∧ 0 < constraintSlack C b x 0 ∧
        let nStar : Fin 2 → ℝ := fun row ↦ C row 0
        let z := giVecZ (Nat.le_succ 1) J nStar
        let r := giVecR (Nat.le_succ 1) R J nStar
        let t2 := primalStepSigned (constraintSlack C b x 0) nStar z
        z ≠ 0 ∧ t2 = -2 ∧ dualStepBound 1 act u (-r) = ENNReal.ofReal 1 ∧
          dualStepBound 1 act u (-r) < primalStepBound (constraintSlack C b x 0) nStar z ∧
          dualStepBound 1 act u r = ⊤ ∧
          (t2 ≤ 1 ∧ min (1 : ℝ) t2 = t2 ∧ affinePathU u r t2 0 < 0) ∧
          0 ≤ affinePathU u r (-1) 0 := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let a : Fin 2 → ℝ := 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![-1, 1]]
  let b : Fin 2 → ℝ := ![-3, 1]
  let act : Fin 1 → Fin 2 := ![1]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x : Fin 2 → ℝ := ![0, 1]
  let u : Fin 1 → ℝ := ![1]
  have hC_inj : Function.Injective C.mulVec := by
    intro v w hvw
    have h0 := congrFun hvw 0
    have h1 := congrFun hvw 1
    simp only [C, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at h0 h1
    norm_num at h0 h1
    ext i; fin_cases i <;> dsimp <;> linarith
  have hfeas : (feasibleSetGI 1 C b).Nonempty := by
    refine ⟨![-2, 1], (mem_feasibleSetGI_iff).mpr ((isFeasibleGI_iff).mpr ⟨fun i hi ↦ ?_,
      fun i hi ↦ ?_⟩)⟩
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; norm_num [C, b, mulVec, dotProduct, Fin.sum_univ_two]
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1; norm_num [C, b, mulVec, dotProduct, Fin.sum_univ_two]
  have hinv : IsGIInvariant (Nat.le_succ 1) G (C.submatrix id act) J R := by
    rw [isGIInvariant_def]
    refine ⟨?_, Matrix.blockTriangular_one, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, J, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j
      simp [J, C, act, R, splitJ1_def, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j
      simp [J, C, act, splitJ2_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hstate : IsDualActiveState 1 G a C b act x u := by
    rw [isDualActiveState_iff, isSubproblemSol_iff]
    refine ⟨⟨?_, ?_⟩, fun p _ ↦ by fin_cases p; simp [u]⟩
    · ext i; fin_cases i; simp [C, act, x, b, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;> simp [G, x, a, C, act, u, mulVec, dotProduct]
  have hs0 : constraintSlack C b x 0 = 2 := by
    norm_num [constraintSlack_def, C, b, x, mulVec, dotProduct, Fin.sum_univ_two]
  let nStar : Fin 2 → ℝ := fun row ↦ C row 0
  let z := giVecZ (Nat.le_succ 1) J nStar
  let r := giVecR (Nat.le_succ 1) R J nStar
  have hz_eq : z = ![1, 0] := by
    ext i; fin_cases i <;>
      norm_num [z, giVecZ_def, giVecD2_def, splitJ2_def, J, nStar, C, mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hr_eq : r = ![-1] := by
    ext i; fin_cases i
    simp [r, giVecR_def, giVecD1_def, splitJ1_def, J, R, nStar, C, mulVec, dotProduct,
      Fin.sum_univ_two]
  have hnz : nStar ⬝ᵥ z = 1 := by
    rw [hz_eq]; norm_num [nStar, C, dotProduct, Fin.sum_univ_two]
  have ht2 : primalStepSigned (constraintSlack C b x 0) nStar z = -2 := by
    rw [primalStepSigned_def, hs0, hnz]; norm_num
  have htau1 : dualStepBound 1 act u (-r) = ENNReal.ofReal 1 := by
    have hblk : dualBlockingIndices 1 act (-r) = Finset.univ := by
      ext p; fin_cases p; simp [mem_dualBlockingIndices_iff, act, hr_eq]
    rw [dualStepBound_def, hblk, Finset.univ_unique, Finset.inf_singleton]
    simp [u, hr_eq]
  have htau2 : primalStepBound (constraintSlack C b x 0) nStar z = ENNReal.ofReal 2 := by
    rw [primalStepBound_of_ne_zero _ _ (fun h0 ↦ by simpa [hz_eq] using congrFun h0 0),
      hs0, hnz]
    norm_num
  have ht1_top : dualStepBound 1 act u r = ⊤ :=
    dualStepBound_eq_top_iff.mpr fun p _ ↦ by fin_cases p; simp [hr_eq]
  refine ⟨G, a, C, b, act, J, R, x, u, Matrix.PosDef.one, hC_inj, hfeas, hinv, isUnit_one,
    hstate, by linarith, fun h0 ↦ ?_, ht2, htau1, ?_, ht1_top,
    ⟨by rw [ht2]; norm_num, by rw [ht2]; norm_num, ?_⟩, ?_⟩
  · have h0' : z = 0 := h0
    simpa [hz_eq] using congrFun h0' 0
  · rw [htau1, htau2, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
  · rw [affinePathU_apply, ht2]
    change u 0 - -2 * r 0 < 0
    rw [hr_eq]; norm_num [u]
  · rw [affinePathU_apply]
    change 0 ≤ u 0 - -1 * r 0
    rw [hr_eq]; norm_num [u]

end ReversedStepCounterexample

end Papers.arxiv_2608_30933
