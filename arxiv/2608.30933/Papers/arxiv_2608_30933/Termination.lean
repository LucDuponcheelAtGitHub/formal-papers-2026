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

public import Papers.arxiv_2608_30933.Iteration

import Mathlib.Algebra.Order.Star.Real
import Papers.arxiv_2608_30933.Updates

/-!
# Goldfarb–Idnani Termination and Farkas Infeasibility Certificates

Formalization of Section 5 (`sections/s5_termination.tex`) of
Thomas Schmelzer and Martin Stoll, *Goldfarb-Idnani Revisited: Invariants, Certificates, and
the Limits of Guessing* (`arXiv:2608.30933v1`): zero-normal constraint classification, empty
working-set guarantees, working-set subset invariance, Farkas infeasibility certificates with
strict-violation sharpness, constructive inner/outer algorithm loops (Algorithm 1), inner
pass-count bound (Proposition 5.1), strict ascent and finite outer termination (Proposition 5.2),
and zero-step degeneracy (Remark 5.1).

## Main declarations

- **Zero-normal constraint columns**: `Papers.arxiv_2608_30933.col_eq_zero_of_colNorm2_eq_zero`,
  `constraintSlack_eq_neg_of_colNorm2_eq_zero`, `zero_col_ineq_vacuous`, `zero_col_eq_vacuous`,
  `feasibleSetGI_eq_empty_of_zero_col_ineq`, `feasibleSetGI_eq_empty_of_zero_col_eq`,
  `feasibleSetGI_eq_empty_of_zero_col_violation`.
- **Empty working set ($k = 0$)**: `splitJ2_zero_eq`, `giVecD2_zero_act_eq`,
  `giVecZ_zero_act_eq_inv_mulVec`, `dotProduct_giVecZ_zero_act_pos`,
  `primalStepBound_lt_top_of_zero_act`, `primalStepBound_le_dualStepBound_of_zero_act`.
- **Subset invariance of working-set solutions**: `submatrix_transpose_mulVec_eq_iff_of_image_eq`,
  `subproblemPrimal_eq_of_image_eq`, `qpObjGI_eq_of_image_eq`.
- **Farkas infeasibility certificate & sharpness**: `feasibleSetGI_eq_empty_of_farkas_ineq`,
  `feasibleSetGI_eq_empty_of_farkas_eq_pos`,
  `farkas_infeasible_of_giVecZ_eq_zero`, `farkas_infeasible_of_both_bounds_top`,
  `farkas_requires_strict_violation_witness`.
- **Constructive inner loop (Proposition 5.1, Algorithm 1)**: `GIInnerOutcome`, `giInnerLoop`,
  `giInnerLoop_passes_le`, `giInnerLoop_fullStep_invariant`, `giInnerLoop_fullStep_ascent`,
  `giInnerLoop_infeasible_farkas`, `giInnerLoop_empty_workingSet_fullStep`.
- **Constructive outer loop, finite termination & degeneracy (Proposition 5.2, Remark 5.1)**:
  `selectEnteringConstraint`, `selectEnteringConstraint_scaleConstraints`,
  `selectEnteringConstraint_scaleSingleConstraint`, `GIOuterOutcome`, `giOuterStep`, `giTraceFrom`,
  `runGIFrom`, `runGI`, `giOuterStep_spec`, `runGIFrom_terminates`, `runGI_terminates`,
  `primalStepSigned_eq_zero_iff`, `remDegeneracy_zero_step_witness`.

## Source correspondence

Anchored to Section 5 (`sections/s5_termination.tex`):
- Proposition 5.1 ($n_* = 0$ discussion and $k = 0$ proof): `zero_col_ineq_vacuous`,
  `zero_col_eq_vacuous`, `feasibleSetGI_eq_empty_of_zero_col_ineq`,
  `feasibleSetGI_eq_empty_of_zero_col_eq`, `feasibleSetGI_eq_empty_of_zero_col_violation`,
  `splitJ2_zero_eq`, `giVecZ_zero_act_eq_inv_mulVec`, `dotProduct_giVecZ_zero_act_pos`,
  `giInnerLoop`, `giInnerLoop_passes_le`, `giInnerLoop_empty_workingSet_fullStep`.
- Proposition 5.2, Remark 5.1: `subproblemPrimal_eq_of_image_eq`,
  `qpObjGI_eq_of_image_eq`, `giInnerLoop_fullStep_ascent`, `selectEnteringConstraint`,
  `selectEnteringConstraint_scaleConstraints`, `selectEnteringConstraint_scaleSingleConstraint`,
  `giOuterStep`, `giTraceFrom`, `runGIFrom`, `runGI`, `runGIFrom_terminates`,
  `runGI_terminates`, `primalStepSigned_eq_zero_iff`, `remDegeneracy_zero_step_witness`.
- Proposition 5.3, Remark 5.2: `feasibleSetGI_eq_empty_of_farkas_ineq`,
  `feasibleSetGI_eq_empty_of_farkas_eq_pos`,
  `farkas_infeasible_of_giVecZ_eq_zero`, `farkas_infeasible_of_both_bounds_top`,
  `farkas_requires_strict_violation_witness`, `giInnerLoop_infeasible_farkas`.
-/

public section

open Matrix Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_30933

section Helpers
private lemma mulVec_dotProduct_transpose_t {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
private lemma appendCol_submatrix_eq {n m k : ℕ} (C : Matrix (Fin n) (Fin m) ℝ)
    (act : Fin k → Fin m) (iStar : Fin m) :
    appendCol (C.submatrix id act) (fun r ↦ C r iStar) = C.submatrix id (Fin.snoc act iStar) := by
  ext r p; refine Fin.lastCases ?_ (fun q ↦ ?_) p <;> simp
private lemma deleteCol_submatrix_eq {n m k : ℕ} (C : Matrix (Fin n) (Fin m) ℝ)
    (act : Fin (k + 1) → Fin m) (p : Fin (k + 1)) :
    deleteCol (C.submatrix id act) p = C.submatrix id (act ∘ p.succAbove) := by
  rw [deleteCol_def]; rfl
private lemma snoc_comp_eq {m k : ℕ} (b : Fin m → ℝ) (act : Fin k → Fin m) (iStar : Fin m) :
    Fin.snoc (b ∘ act) (b iStar) = b ∘ Fin.snoc act iStar := by
  ext p; refine Fin.lastCases ?_ (fun q ↦ ?_) p <;> simp
private lemma isGIInvariant_submatrix_snoc {n m k : ℕ} (hk1 : k + 1 ≤ n)
    {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (h : IsGIInvariant (Nat.le_of_succ_le hk1) G (C.submatrix id act) J R) (iStar : Fin m) :
    IsGIInvariant hk1 G (C.submatrix id (Fin.snoc act iStar))
      (insertJ hk1 J (fun r ↦ C r iStar)) (insertR hk1 J R (fun r ↦ C r iStar)) := by
  rw [← appendCol_submatrix_eq]; exact isGIInvariant_householderInsert hk1 h _
private lemma isGIInvariant_submatrix_delete {n m k : ℕ} (hk1 : k + 1 ≤ n)
    {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {act : Fin (k + 1) → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (h : IsGIInvariant hk1 G (C.submatrix id act) J R) (p : Fin (k + 1)) :
    IsGIInvariant (Nat.le_of_succ_le hk1) G (C.submatrix id (act ∘ p.succAbove))
      (deleteChaseJ hk1 J R p) (deleteChaseR R p) := by
  rw [← deleteCol_submatrix_eq]; exact isGIInvariant_delete hk1 h p
private lemma exists_min_dualBlocking {m k : ℕ} (mEq : ℕ) (act : Fin k → Fin m) (u r : Fin k → ℝ)
    (hfin : dualStepBound mEq act u r ≠ ⊤) :
    ∃ pDel ∈ dualBlockingIndices mEq act r,
      dualStepBound mEq act u r = ENNReal.ofReal (u pDel / r pDel) := by
  have hne : (dualBlockingIndices mEq act r).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; exact hfin (by simp [dualStepBound_def, hemp])
  obtain ⟨pDel, hpDel, hmin⟩ := Finset.exists_min_image (dualBlockingIndices mEq act r)
    (fun p ↦ ENNReal.ofReal (u p / r p)) hne
  exact ⟨pDel, hpDel, by
    rw [dualStepBound_def]
    exact le_antisymm (Finset.inf_le hpDel) (Finset.le_inf hmin)⟩
/-- Deterministic selection of the least-index blocking working-set inequality attaining
`dualStepBound` (`eq:t1`). -/
noncomputable def pickBlockingIdx {m k : ℕ} (mEq : ℕ) (act : Fin k → Fin m)
    (u r : Fin k → ℝ) (hfin : dualStepBound mEq act u r ≠ ⊤) : Fin k := by
  classical
  let S := (dualBlockingIndices mEq act r).filter fun p ↦
    ENNReal.ofReal (u p / r p) = dualStepBound mEq act u r
  have hS : S.Nonempty := by
    have hne : (dualBlockingIndices mEq act r).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp; exact hfin (by simp [dualStepBound_def, hemp])
    obtain ⟨pDel, hpDel, hmin⟩ := Finset.exists_min_image (dualBlockingIndices mEq act r)
      (fun p ↦ ENNReal.ofReal (u p / r p)) hne
    have hinf : dualStepBound mEq act u r = ENNReal.ofReal (u pDel / r pDel) := by
      rw [dualStepBound_def]
      exact le_antisymm (Finset.inf_le (f := fun p ↦ ENNReal.ofReal (u p / r p)) hpDel)
        (Finset.le_inf hmin)
    exact ⟨pDel, Finset.mem_filter.mpr ⟨hpDel, hinf.symm⟩⟩
  exact S.min' hS
private lemma pickBlockingIdx_spec {m k : ℕ} (mEq : ℕ) (act : Fin k → Fin m)
    (u r : Fin k → ℝ) (hfin : dualStepBound mEq act u r ≠ ⊤) :
    pickBlockingIdx mEq act u r hfin ∈ dualBlockingIndices mEq act r ∧
      dualStepBound mEq act u r =
        ENNReal.ofReal (u (pickBlockingIdx mEq act u r hfin) /
          r (pickBlockingIdx mEq act u r hfin)) := by
  classical
  let S := (dualBlockingIndices mEq act r).filter fun p ↦
    ENNReal.ofReal (u p / r p) = dualStepBound mEq act u r
  have hS : S.Nonempty := by
    obtain ⟨pDel, hpDel, hEq⟩ := exists_min_dualBlocking mEq act u r hfin
    exact ⟨pDel, Finset.mem_filter.mpr ⟨hpDel, hEq.symm⟩⟩
  have hmem := Finset.mem_filter.mp (Finset.min'_mem S hS)
  exact ⟨hmem.1, hmem.2.symm⟩
end Helpers

/-! ### 1. Zero-Normal Constraint Columns (`s5_termination.tex` lines 26–31) -/

section ZeroNormalColumns
variable {n m : ℕ}

/-- A constraint column with zero Euclidean norm (`colNorm2 C i = 0`) is identically zero. -/
theorem col_eq_zero_of_colNorm2_eq_zero {C : Matrix (Fin n) (Fin m) ℝ} {i : Fin m}
    (h0 : colNorm2 C i = 0) : (fun r : Fin n ↦ C r i) = 0 :=
  (colNorm2_eq_zero_iff C i).mp h0

/-- For any zero-normal column `i`, `(Cᵀ *ᵥ x) i = 0` for all `x`. -/
theorem transpose_mulVec_eq_zero_of_colNorm2_eq_zero {C : Matrix (Fin n) (Fin m) ℝ} {i : Fin m}
    (h0 : colNorm2 C i = 0) (x : Fin n → ℝ) : (Cᵀ *ᵥ x) i = 0 := by
  have hc := col_eq_zero_of_colNorm2_eq_zero h0
  simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [congrFun hc r, Pi.zero_apply, zero_mul]

/-- For a zero-normal column `i`, the slack `s_i` is identically `-b_i` for every `x`. -/
theorem constraintSlack_eq_neg_of_colNorm2_eq_zero {C : Matrix (Fin n) (Fin m) ℝ} {i : Fin m}
    (h0 : colNorm2 C i = 0) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    constraintSlack C b x i = -b i := by
  rw [constraintSlack_def, transpose_mulVec_eq_zero_of_colNorm2_eq_zero h0 x, zero_sub]

/-- A zero-normal inequality (`mEq ≤ i`, `b i ≤ 0`) is satisfied everywhere and never violated. -/
theorem zero_col_ineq_vacuous {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {i : Fin m} (hi : mEq ≤ (i : ℕ)) (h0 : colNorm2 C i = 0) (hb : b i ≤ 0) (x : Fin n → ℝ) :
    b i ≤ (Cᵀ *ᵥ x) i ∧ constraintViolation mEq C b x i ≤ 0 := by
  rw [transpose_mulVec_eq_zero_of_colNorm2_eq_zero h0 x,
    constraintViolation_of_ge C b x hi, constraintSlack_eq_neg_of_colNorm2_eq_zero h0]
  exact ⟨hb, by linarith⟩

/-- A zero-normal equality (`i < mEq`, `b i = 0`) is satisfied everywhere with zero violation. -/
theorem zero_col_eq_vacuous {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {i : Fin m} (hi : (i : ℕ) < mEq) (h0 : colNorm2 C i = 0) (hb : b i = 0) (x : Fin n → ℝ) :
    (Cᵀ *ᵥ x) i = b i ∧ constraintViolation mEq C b x i = 0 := by
  rw [transpose_mulVec_eq_zero_of_colNorm2_eq_zero h0 x,
    constraintViolation_of_lt C b x hi, constraintSlack_eq_neg_of_colNorm2_eq_zero h0, hb]
  simp

/-- A zero-normal inequality with `0 < b i` renders the feasible set empty. -/
theorem feasibleSetGI_eq_empty_of_zero_col_ineq {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
    {b : Fin m → ℝ} {i : Fin m} (hi : mEq ≤ (i : ℕ)) (h0 : colNorm2 C i = 0) (hb : 0 < b i) :
    feasibleSetGI mEq C b = ∅ := by
  ext x; simp only [mem_feasibleSetGI_iff, Set.mem_empty_iff_false, iff_false]
  intro hfeas
  have hle := hfeas.le_of_ge hi
  rw [transpose_mulVec_eq_zero_of_colNorm2_eq_zero h0 x] at hle
  linarith

/-- A zero-normal equality with `b i ≠ 0` renders the feasible set empty. -/
theorem feasibleSetGI_eq_empty_of_zero_col_eq {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
    {b : Fin m → ℝ} {i : Fin m} (hi : (i : ℕ) < mEq) (h0 : colNorm2 C i = 0) (hb : b i ≠ 0) :
    feasibleSetGI mEq C b = ∅ := by
  ext x; simp only [mem_feasibleSetGI_iff, Set.mem_empty_iff_false, iff_false]
  intro hfeas
  have heq := hfeas.eq_of_lt hi
  rw [transpose_mulVec_eq_zero_of_colNorm2_eq_zero h0 x] at heq
  exact hb heq.symm

/-- Whenever a zero-normal constraint exhibits positive violation at any point `x`, the entire
feasible set is empty (`s5_termination.tex` lines 26–31). -/
theorem feasibleSetGI_eq_empty_of_zero_col_violation {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} {i : Fin m} (h0 : colNorm2 C i = 0)
    (hviol : 0 < constraintViolation mEq C b x i) : feasibleSetGI mEq C b = ∅ := by
  by_cases hi : (i : ℕ) < mEq
  · rw [constraintViolation_of_lt C b x hi, constraintSlack_eq_neg_of_colNorm2_eq_zero h0] at hviol
    exact feasibleSetGI_eq_empty_of_zero_col_eq hi h0 (neg_ne_zero.mp (abs_pos.mp hviol))
  · have hge := Nat.le_of_not_lt hi
    rw [constraintViolation_of_ge C b x hge, constraintSlack_eq_neg_of_colNorm2_eq_zero h0,
      neg_neg] at hviol
    exact feasibleSetGI_eq_empty_of_zero_col_ineq hge h0 hviol

end ZeroNormalColumns

/-! ### 2. Empty Working Set ($k = 0$) (`prop:inner` proof) -/

section EmptyWorkingSet
variable {n m : ℕ}

/-- When `k = 0`, the trailing block `splitJ2 (Nat.zero_le n) J` equals `J`. -/
@[simp, grind =] theorem splitJ2_zero_eq (J : Matrix (Fin n) (Fin n) ℝ) :
    splitJ2 (Nat.zero_le n) J = J := by
  ext i j; simp [splitJ2_apply]

/-- When `k = 0`, `giVecD2 (Nat.zero_le n) J nStar` equals `giVecD J nStar`. -/
@[simp, grind =] theorem giVecD2_zero_act_eq (J : Matrix (Fin n) (Fin n) ℝ) (nStar : Fin n → ℝ) :
    giVecD2 (Nat.zero_le n) J nStar = giVecD J nStar := by
  ext j; simp [giVecD2_eq_giVecD_natAdd]

/-- When `k = 0` and `IsGIInvariant` holds, `giVecZ (Nat.zero_le n) J nStar = G⁻¹ *ᵥ nStar`. -/
theorem giVecZ_zero_act_eq_inv_mulVec {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin 0) ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin 0) (Fin 0) ℝ} (h : IsGIInvariant (Nat.zero_le n) G A J R)
    (nStar : Fin n → ℝ) : giVecZ (Nat.zero_le n) J nStar = G⁻¹ *ᵥ nStar := by
  rw [giVecZ_def, giVecD2_def, splitJ2_zero_eq, mulVec_mulVec, h.mul_transpose_eq_inv]

/-- When `k = 0`, `IsGIInvariant` holds, and `nStar ≠ 0`, `0 < nStar ⬝ᵥ z` and `z ≠ 0`
(`s5_termination.tex` lines 16–23). -/
theorem dotProduct_giVecZ_zero_act_pos {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin 0) ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin 0) (Fin 0) ℝ} (h : IsGIInvariant (Nat.zero_le n) G A J R)
    {nStar : Fin n → ℝ} (hn : nStar ≠ 0) :
    0 < nStar ⬝ᵥ giVecZ (Nat.zero_le n) J nStar ∧ giVecZ (Nat.zero_le n) J nStar ≠ 0 := by
  have hpos : 0 < nStar ⬝ᵥ giVecZ (Nat.zero_le n) J nStar := by
    rw [giVecZ_zero_act_eq_inv_mulVec h nStar]
    simpa using h.posDef.inv.dotProduct_mulVec_pos hn
  exact ⟨hpos, (dotProduct_giVecZ_pos_iff h nStar).mp hpos⟩

/-- When `k = 0`, `IsGIInvariant` holds, and `nStar ≠ 0`, `primalStepBound` is strictly finite. -/
theorem primalStepBound_lt_top_of_zero_act {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin 0) ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin 0) (Fin 0) ℝ} (h : IsGIInvariant (Nat.zero_le n) G A J R)
    (sStar : ℝ) {nStar : Fin n → ℝ} (hn : nStar ≠ 0) :
    primalStepBound sStar nStar (giVecZ (Nat.zero_le n) J nStar) < ⊤ := by
  rw [primalStepBound_of_ne_zero sStar nStar (dotProduct_giVecZ_zero_act_pos h hn).2]
  exact ENNReal.ofReal_lt_top

/-- When `k = 0` and `nStar ≠ 0`, `primalStepBound < ⊤` and the empty ratio test gives
`dualStepBound = ⊤`, so the step is unconditionally full (`primalStepBound ≤ dualStepBound`). -/
theorem primalStepBound_le_dualStepBound_of_zero_act {G : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin 0) ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin 0) (Fin 0) ℝ} (h : IsGIInvariant (Nat.zero_le n) G A J R)
    (mEq : ℕ) (act : Fin 0 → Fin m) (u r : Fin 0 → ℝ) (sStar : ℝ) {nStar : Fin n → ℝ}
    (hn : nStar ≠ 0) :
    primalStepBound sStar nStar (giVecZ (Nat.zero_le n) J nStar) < ⊤ ∧
      primalStepBound sStar nStar (giVecZ (Nat.zero_le n) J nStar) ≤ dualStepBound mEq act u r :=
  ⟨primalStepBound_lt_top_of_zero_act h sStar hn, by rw [dualStepBound_empty_act]; exact le_top⟩

end EmptyWorkingSet

/-! ### 3. Working-Set Subset Invariance (`prop:ascent` proof lines 46–48) -/

section SubsetInvariance
variable {n m k₁ k₂ : ℕ}

/-- Two active-set tuples `act₁` and `act₂` with the same image in `Fin m` define identical
working-set equality constraints `(C.submatrix id act)ᵀ *ᵥ y = b ∘ act`. -/
theorem submatrix_transpose_mulVec_eq_iff_of_image_eq (C : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) {act₁ : Fin k₁ → Fin m} {act₂ : Fin k₂ → Fin m}
    (himg : Finset.image act₁ Finset.univ = Finset.image act₂ Finset.univ) (y : Fin n → ℝ) :
    (C.submatrix id act₁)ᵀ *ᵥ y = b ∘ act₁ ↔ (C.submatrix id act₂)ᵀ *ᵥ y = b ∘ act₂ := by
  have hmem₁ : ∀ p : Fin k₁, ∃ q : Fin k₂, act₂ q = act₁ p := fun p ↦ by
    have hp : act₁ p ∈ Finset.image act₂ Finset.univ := by
      rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hp; exact ⟨q, hq⟩
  have hmem₂ : ∀ q : Fin k₂, ∃ p : Fin k₁, act₁ p = act₂ q := fun q ↦ by
    have hq : act₂ q ∈ Finset.image act₁ Finset.univ := by
      rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hq; exact ⟨p, hp⟩
  constructor
  · intro h
    have hy : ∀ p : Fin k₁, (Cᵀ *ᵥ y) (act₁ p) = b (act₁ p) := fun p ↦ by
      simpa [mulVec, dotProduct, submatrix_apply] using congrFun h p
    ext q; obtain ⟨p, hp⟩ := hmem₂ q
    simpa [mulVec, dotProduct, submatrix_apply, ← hp] using hy p
  · intro h
    have hy : ∀ q : Fin k₂, (Cᵀ *ᵥ y) (act₂ q) = b (act₂ q) := fun q ↦ by
      simpa [mulVec, dotProduct, submatrix_apply] using congrFun h q
    ext p; obtain ⟨q, hq⟩ := hmem₁ p
    simpa [mulVec, dotProduct, submatrix_apply, ← hq] using hy q

/-- **Subset uniqueness (`prop:ascent` proof)**: two full-column-rank working sets representing the
same subset `Finset.image act Finset.univ` produce the exact same subproblem primal iterate `x`. -/
theorem subproblemPrimal_eq_of_image_eq {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (a : Fin n → ℝ) {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {act₁ : Fin k₁ → Fin m} {act₂ : Fin k₂ → Fin m}
    (hA₁ : Function.Injective (C.submatrix id act₁).mulVec)
    (hA₂ : Function.Injective (C.submatrix id act₂).mulVec)
    (himg : Finset.image act₁ Finset.univ = Finset.image act₂ Finset.univ)
    {x₁ x₂ : Fin n → ℝ} {u₁ : Fin k₁ → ℝ} {u₂ : Fin k₂ → ℝ}
    (hsol₁ : IsSubproblemSol G a (C.submatrix id act₁) (b ∘ act₁) x₁ u₁)
    (hsol₂ : IsSubproblemSol G a (C.submatrix id act₂) (b ∘ act₂) x₂ u₂) : x₁ = x₂ := by
  have hx₁ := (isSubproblemSol_iff_eq hG a hA₁ (b ∘ act₁) x₁ u₁).mp hsol₁ |>.1
  have hx₂ := (isSubproblemSol_iff_eq hG a hA₂ (b ∘ act₂) x₂ u₂).mp hsol₂ |>.1
  have hopt₂ := isOptimal_subproblemPrimal hG a hA₂ (b ∘ act₂)
  have heq : x₂ = subproblemPrimal G a (C.submatrix id act₁) (b ∘ act₁) := by
    refine eq_subproblemPrimal_of_opt hG a hA₁ (b ∘ act₁) ?_ fun z hz ↦ ?_
    · rw [submatrix_transpose_mulVec_eq_iff_of_image_eq C b himg]; exact hx₂ ▸ hopt₂.1
    · rw [hx₂]; apply hopt₂.2
      rwa [← submatrix_transpose_mulVec_eq_iff_of_image_eq C b himg]
  exact hx₁.trans heq.symm

/-- Two full-column-rank working sets representing the same subset determine the same objective
value `qpObjGI G a x`. -/
theorem qpObjGI_eq_of_image_eq {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (a : Fin n → ℝ) {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {act₁ : Fin k₁ → Fin m} {act₂ : Fin k₂ → Fin m}
    (hA₁ : Function.Injective (C.submatrix id act₁).mulVec)
    (hA₂ : Function.Injective (C.submatrix id act₂).mulVec)
    (himg : Finset.image act₁ Finset.univ = Finset.image act₂ Finset.univ)
    {x₁ x₂ : Fin n → ℝ} {u₁ : Fin k₁ → ℝ} {u₂ : Fin k₂ → ℝ}
    (hsol₁ : IsSubproblemSol G a (C.submatrix id act₁) (b ∘ act₁) x₁ u₁)
    (hsol₂ : IsSubproblemSol G a (C.submatrix id act₂) (b ∘ act₂) x₂ u₂) :
    qpObjGI G a x₁ = qpObjGI G a x₂ := by
  rw [subproblemPrimal_eq_of_image_eq hG a hA₁ hA₂ himg hsol₁ hsol₂]

end SubsetInvariance

/-! ### 4. Farkas Infeasibility Certificates and Strict-Violation Sharpness (`prop:farkas`) -/

section FarkasCertificates
variable {n m k : ℕ}

private lemma farkas_sum_le {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {act : Fin k → Fin m} {xtilde : Fin n → ℝ} (hxtilde : IsFeasibleGI mEq C b xtilde)
    {r : Fin k → ℝ} (hr : ∀ p : Fin k, mEq ≤ (act p : ℕ) → r p ≤ 0) :
    (C.submatrix id act *ᵥ r) ⬝ᵥ xtilde ≤ r ⬝ᵥ (b ∘ act) := by
  rw [mulVec_dotProduct_transpose_t]
  simp only [dotProduct, Function.comp_apply]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hrow : ((C.submatrix id act)ᵀ *ᵥ xtilde) p = (Cᵀ *ᵥ xtilde) (act p) := by
    simp [mulVec, dotProduct, submatrix_apply]
  rw [hrow]
  by_cases hp : (act p : ℕ) < mEq
  · rw [hxtilde.eq_of_lt hp]
  · have hge := Nat.le_of_not_lt hp
    exact mul_le_mul_of_nonpos_left (hxtilde.le_of_ge hge) (hr p hge)

private lemma farkas_dot_lt {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {act : Fin k → Fin m} {x : Fin n → ℝ} {r : Fin k → ℝ} {nStar : Fin n → ℝ} {bStar : ℝ}
    (hact : (C.submatrix id act)ᵀ *ᵥ x = b ∘ act)
    (hspan : nStar = C.submatrix id act *ᵥ r)
    (hviol : nStar ⬝ᵥ x < bStar) : r ⬝ᵥ (b ∘ act) < bStar := by
  have heq : r ⬝ᵥ (b ∘ act) = nStar ⬝ᵥ x := by
    rw [← hact, ← mulVec_dotProduct_transpose_t, ← hspan]
  linarith

/-- **Core Farkas infeasibility certificate (`prop:farkas`, inequality / negative-slack case)**:
when `nStar = C_{·act} *ᵥ r`, active equalities hold `(C_{·act})ᵀ *ᵥ x = b ∘ act`, `r p ≤ 0` on
active inequalities, and `nStar ⬝ᵥ x < b iStar` for constraint `iStar`, any feasible `xtilde` yields
a contradiction unless `b iStar ≤ nStar ⬝ᵥ xtilde`, proving `feasibleSetGI mEq C b = ∅`. -/
theorem feasibleSetGI_eq_empty_of_farkas_ineq {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
    {b : Fin m → ℝ} {act : Fin k → Fin m} {x : Fin n → ℝ} {r : Fin k → ℝ}
    {iStar : Fin m} (hact : (C.submatrix id act)ᵀ *ᵥ x = b ∘ act)
    (hspan : (fun row ↦ C row iStar) = C.submatrix id act *ᵥ r)
    (hr : ∀ p : Fin k, mEq ≤ (act p : ℕ) → r p ≤ 0)
    (hviol : (Cᵀ *ᵥ x) iStar < b iStar) : feasibleSetGI mEq C b = ∅ := by
  ext xtilde; simp only [mem_feasibleSetGI_iff, Set.mem_empty_iff_false, iff_false]
  intro hxtilde
  have hle1 : (fun row ↦ C row iStar) ⬝ᵥ xtilde ≤ r ⬝ᵥ (b ∘ act) := by
    rw [hspan]; exact farkas_sum_le hxtilde hr
  have hviol' : (fun row ↦ C row iStar) ⬝ᵥ x < b iStar := by
    simpa [mulVec, dotProduct] using hviol
  have hlt := farkas_dot_lt hact hspan hviol'
  have hfeas : b iStar ≤ (fun row ↦ C row iStar) ⬝ᵥ xtilde := by
    simpa [mulVec, dotProduct] using hxtilde.le_all iStar
  linarith

/-- **Farkas infeasibility certificate for equalities violated from above (`rem:reverse` +
`prop:farkas`)**: when `(iStar : ℕ) < mEq`, `(Cᵀ *ᵥ x) iStar > b iStar`, `c_{iStar} = A *ᵥ r`, and
`0 ≤ r p` on active inequalities, applying Farkas to `-c_{iStar} x ≥ -b_{iStar}` proves
`feasibleSetGI mEq C b = ∅`. -/
theorem feasibleSetGI_eq_empty_of_farkas_eq_pos {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
    {b : Fin m → ℝ} {act : Fin k → Fin m} {x : Fin n → ℝ} {r : Fin k → ℝ}
    {iStar : Fin m} (hiStar : (iStar : ℕ) < mEq)
    (hact : (C.submatrix id act)ᵀ *ᵥ x = b ∘ act)
    (hspan : (fun row ↦ C row iStar) = C.submatrix id act *ᵥ r)
    (hr : ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ r p)
    (hviol : b iStar < (Cᵀ *ᵥ x) iStar) : feasibleSetGI mEq C b = ∅ := by
  ext xtilde; simp only [mem_feasibleSetGI_iff, Set.mem_empty_iff_false, iff_false]
  intro hxtilde
  have hspan_neg : -(fun row ↦ C row iStar) = C.submatrix id act *ᵥ (-r) := by
    rw [mulVec_neg, ← hspan]
  have hle1 : (-(fun row ↦ C row iStar)) ⬝ᵥ xtilde ≤ (-r) ⬝ᵥ (b ∘ act) := by
    rw [hspan_neg]; exact farkas_sum_le hxtilde fun p hp ↦ neg_nonpos.mpr (hr p hp)
  have hviol' : (-(fun row ↦ C row iStar)) ⬝ᵥ x < -b iStar := by
    rw [neg_dotProduct]; linarith [show (fun row ↦ C row iStar) ⬝ᵥ x = (Cᵀ *ᵥ x) iStar by
      simp [mulVec, dotProduct]]
  have hlt := farkas_dot_lt hact hspan_neg hviol'
  have hfeas : -b iStar ≤ (-(fun row ↦ C row iStar)) ⬝ᵥ xtilde := by
    rw [neg_dotProduct]; have heq := hxtilde.eq_of_lt hiStar
    linarith [show (fun row ↦ C row iStar) ⬝ᵥ xtilde = (Cᵀ *ᵥ xtilde) iStar by
      simp [mulVec, dotProduct]]
  linarith

/-- **Proposition `prop:farkas` (Goldfarb–Idnani iteration state)**: if the iteration reaches a
valid state `(J, R)` and `(x, u)` with `mEq ≤ (iStar : ℕ)`, `constraintSlack C b x iStar < 0`,
`giVecZ hkn J nStar = 0`, and `∀ p, mEq ≤ (act p : ℕ) → giVecR hkn R J nStar p ≤ 0`, then
`feasibleSetGI mEq C b = ∅`. -/
theorem farkas_infeasible_of_giVecZ_eq_zero {hkn : k ≤ n} {mEq : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {b : Fin m → ℝ} {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} {x : Fin n → ℝ} {u : Fin k → ℝ}
    (hinv : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R)
    (hstate : IsDualActiveState mEq G a C b act x u) {iStar : Fin m}
    (hs : constraintSlack C b x iStar < 0)
    (hz : giVecZ hkn J (fun row ↦ C row iStar) = 0)
    (hr : ∀ p : Fin k, mEq ≤ (act p : ℕ) → giVecR hkn R J (fun row ↦ C row iStar) p ≤ 0) :
    feasibleSetGI mEq C b = ∅ := by
  have hspan := (giVecZ_eq_zero_iff_eq_mulVec_giVecR hinv hR (fun row ↦ C row iStar)).mp hz
  rw [constraintSlack_def, sub_neg] at hs
  exact feasibleSetGI_eq_empty_of_farkas_ineq hstate.subproblemSol.primal_eq hspan hr hs

/-- **Unified `t₁ = ⊤ ∧ t₂ = ⊤` Farkas infeasibility theorem**: for any strictly violated
constraint (`0 < constraintViolation mEq C b x iStar`) under `IsGIInvariant`, `IsUnit R`, and
`IsDualActiveState`, if `primalStepBound = ⊤` and the signed `dualStepBound = ⊤`, then
`feasibleSetGI mEq C b = ∅`. -/
theorem farkas_infeasible_of_both_bounds_top {hkn : k ≤ n} {mEq : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {b : Fin m → ℝ} {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} {x : Fin n → ℝ} {u : Fin k → ℝ}
    (hinv : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R)
    (hstate : IsDualActiveState mEq G a C b act x u) {iStar : Fin m}
    (hviol : 0 < constraintViolation mEq C b x iStar)
    (hz : giVecZ hkn J (fun row ↦ C row iStar) = 0)
    (ht1 : dualStepBound mEq act u (let r := giVecR hkn R J (fun row ↦ C row iStar);
      if (iStar : ℕ) < mEq ∧ 0 < constraintSlack C b x iStar then -r else r) = ⊤) :
    feasibleSetGI mEq C b = ∅ := by
  let nStar : Fin n → ℝ := fun row ↦ C row iStar
  have hspan := (giVecZ_eq_zero_iff_eq_mulVec_giVecR hinv hR nStar).mp hz
  by_cases hrev : (iStar : ℕ) < mEq ∧ 0 < constraintSlack C b x iStar
  · simp only [hrev, and_self, ↓reduceIte] at ht1
    have hr := dualStepBound_eq_top_iff.mp ht1
    have hr_ge : ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ giVecR hkn R J nStar p :=
      fun p hp ↦ by simpa using hr p hp
    exact feasibleSetGI_eq_empty_of_farkas_eq_pos hrev.1 hstate.subproblemSol.primal_eq hspan
      hr_ge (sub_pos.mp (constraintSlack_def C b x iStar ▸ hrev.2))
  · simp only [hrev, ↓reduceIte] at ht1
    have hr := dualStepBound_eq_top_iff.mp ht1
    have hs : constraintSlack C b x iStar < 0 := by
      by_cases hi : (iStar : ℕ) < mEq
      · rw [constraintViolation_of_lt C b x hi] at hviol
        have hnotpos : ¬ 0 < constraintSlack C b x iStar := fun hp ↦ hrev ⟨hi, hp⟩
        rcases lt_or_eq_of_le (not_lt.mp hnotpos) with hlt | heq
        · exact hlt
        · simp [heq] at hviol
      · rw [constraintViolation_of_ge C b x (Nat.le_of_not_lt hi)] at hviol; linarith
    rw [constraintSlack_def, sub_neg] at hs
    exact feasibleSetGI_eq_empty_of_farkas_ineq hstate.subproblemSol.primal_eq hspan hr hs

/-- **Sharpness witness (`rem:spurious`)**: without genuine violation (`0 < constraintViolation`),
even a state satisfying `IsGIInvariant`, `IsUnit R`, `IsDualActiveState`, `z = 0`, and
`∀ p, r p ≤ 0` (`dualStepBound = ⊤`) can arise on a feasible QP (`s_{iStar} = 0`). -/
theorem farkas_requires_strict_violation_witness :
    ∃ (G : Matrix (Fin 1) (Fin 1) ℝ) (a : Fin 1 → ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ)
      (b : Fin 2 → ℝ) (act : Fin 1 → Fin 2) (J : Matrix (Fin 1) (Fin 1) ℝ)
      (R : Matrix (Fin 1) (Fin 1) ℝ) (x : Fin 1 → ℝ) (u : Fin 1 → ℝ),
      G.PosDef ∧ IsGIInvariant le_rfl G (C.submatrix id act) J R ∧ IsUnit R ∧
        IsDualActiveState 0 G a C b act x u ∧ constraintSlack C b x 1 = 0 ∧
        giVecZ le_rfl J (fun r ↦ C r 1) = 0 ∧
        dualStepBound 0 act u (giVecR le_rfl R J (fun r ↦ C r 1)) = ⊤ ∧
        (feasibleSetGI 0 C b).Nonempty := by
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let a : Fin 1 → ℝ := 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1]]
  let b : Fin 2 → ℝ := ![1, -1]
  let act : Fin 1 → Fin 2 := ![0]
  let J : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x : Fin 1 → ℝ := ![1]
  let u : Fin 1 → ℝ := ![1]
  have hinv : IsGIInvariant le_rfl G (C.submatrix id act) J R := by
    rw [isGIInvariant_def]; refine ⟨by simp [G, J], Matrix.blockTriangular_one, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [J, C, act, R, splitJ1_def]
    · ext i; exact Fin.elim0 i
  have hstate : IsDualActiveState 0 G a C b act x u := by
    rw [isDualActiveState_iff, isSubproblemSol_iff]
    refine ⟨⟨?_, ?_⟩, fun p _ ↦ by fin_cases p; simp [u]⟩
    · ext i; fin_cases i; simp [C, act, x, b, mulVec, dotProduct]
    · ext i; fin_cases i; simp [G, x, a, C, act, u, mulVec, dotProduct]
  have hs1 : constraintSlack C b x 1 = 0 := by
    norm_num [constraintSlack_def, C, b, x, mulVec, dotProduct]
  have hz : giVecZ le_rfl J (fun r ↦ C r 1) = 0 := by
    ext i; simp [giVecZ_def, giVecD2_def, splitJ2_def, mulVec, dotProduct]
  have ht1 : dualStepBound 0 act u (giVecR le_rfl R J (fun r ↦ C r 1)) = ⊤ :=
    dualStepBound_eq_top_iff.mpr fun p _ ↦ by
      fin_cases p; norm_num [giVecR_def, giVecD1_def, splitJ1_def, R, J, C, mulVec, dotProduct]
  have hfeas : (feasibleSetGI 0 C b).Nonempty := ⟨x, (mem_feasibleSetGI_iff).mpr
    ((isFeasibleGI_iff).mpr ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      fun i _ ↦ by fin_cases i <;> norm_num [C, b, x, mulVec, dotProduct]⟩)⟩
  exact ⟨G, a, C, b, act, J, R, x, u, Matrix.PosDef.one, hinv, isUnit_one, hstate, hs1, hz, ht1,
    hfeas⟩

end FarkasCertificates

/-! ### 5. Constructive Inner Loop and Termination (`alg:gi`, `prop:inner`) -/

section InnerLoop

/-- Outcome of running the inner Goldfarb–Idnani loop for a fixed entering constraint: either a
full step inserting the entering constraint (carrying the updated active set, factors `(J', R')`,
state `(x', u')`, inner pass count, and last step `tLast`), or an infeasibility verdict. -/
inductive GIInnerOutcome (n m : ℕ) where
  | fullStep (k' : ℕ) (hk' : k' ≤ n) (act' : Fin k' → Fin m)
      (J' : Matrix (Fin n) (Fin n) ℝ) (R' : Matrix (Fin k') (Fin k') ℝ)
      (x' : Fin n → ℝ) (u' : Fin k' → ℝ) (passes : ℕ) (tLast : ℝ)
  | infeasible (passes : ℕ)

/-- Constructive Goldfarb–Idnani inner loop (`alg:gi` lines 261–278) by structural recursion on
the working-set size `k : ℕ`. Handles both standard forward steps (`reverse = false`) and
reversed equality steps (`reverse = true` per `rem:reverse`). -/
noncomputable def giInnerLoop {n m : ℕ} (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (iStar : Fin m) (reverse : Bool) :
    ∀ k : ℕ, k ≤ n → (Fin k → Fin m) → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ →
      (Fin n → ℝ) → (Fin k → ℝ) → ℝ → GIInnerOutcome n m
  | k, hkn, act, J, R, x, u, uStar =>
    let nStar : Fin n → ℝ := fun row ↦ C row iStar
    let sStar : ℝ := constraintSlack C b x iStar
    let z : Fin n → ℝ := giVecZ hkn J nStar
    let r : Fin k → ℝ := giVecR hkn R J nStar
    let sgn : ℝ := cond reverse (-1 : ℝ) 1
    let rSigned : Fin k → ℝ := cond reverse (-r) r
    if hboth : dualStepBound mEq act u rSigned = ⊤ ∧ primalStepBound sStar nStar z = ⊤ then
      GIInnerOutcome.infeasible 1
    else if hle : primalStepBound sStar nStar z ≤ dualStepBound mEq act u rSigned then
      let hz : z ≠ 0 := fun hz0 ↦ by
        have htop : primalStepBound sStar nStar z = ⊤ := primalStepBound_of_eq_zero _ _ hz0
        rw [htop, top_le_iff] at hle
        exact hboth ⟨hle, htop⟩
      let hk1 : k + 1 ≤ n := lt_of_giVecZ_ne_zero hz
      let τ : ℝ := |sStar| / (nStar ⬝ᵥ z)
      let t : ℝ := sgn * τ
      GIInnerOutcome.fullStep (k + 1) hk1 (Fin.snoc act iStar) (insertJ hk1 J nStar)
        (insertR hk1 J R nStar) (affinePathX x z t)
        (Fin.snoc (affinePathU u r t) (affinePathUStar uStar t)) 1 t
    else
      match k, hkn, act, R, u, z, r, rSigned, hboth, hle with
      | 0, _, _, _, _, _, _, _, _, hle =>
        False.elim (hle (by rw [dualStepBound_empty_act]; exact le_top))
      | k₀ + 1, hkn, act, R, u, z, r, rSigned, _, hle =>
        let hfin : dualStepBound mEq act u rSigned ≠ ⊤ := fun htop ↦ hle (htop ▸ le_top)
        let pDel : Fin (k₀ + 1) := pickBlockingIdx mEq act u rSigned hfin
        let τ : ℝ := u pDel / rSigned pDel
        let t : ℝ := sgn * τ
        match giInnerLoop mEq G a C b iStar reverse k₀ (by omega) (act ∘ pDel.succAbove)
            (deleteChaseJ hkn J R pDel) (deleteChaseR R pDel) (affinePathX x z t)
            (affinePathU u r t ∘ pDel.succAbove) (affinePathUStar uStar t) with
        | GIInnerOutcome.fullStep k' hk' act' J' R' x' u' passes tLast =>
            GIInnerOutcome.fullStep k' hk' act' J' R' x' u' (passes + 1) tLast
        | GIInnerOutcome.infeasible passes => GIInnerOutcome.infeasible (passes + 1)

section InnerLoopTheorems
variable {n m : ℕ}

private lemma giInnerLoop_spec {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {iStar : Fin m} {reverse : Bool}
    (hrev : reverse = true → (iStar : ℕ) < mEq) :
    ∀ (k : ℕ) (hkn : k ≤ n) (act : Fin k → Fin m) (J : Matrix (Fin n) (Fin n) ℝ)
      (R : Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) (u : Fin k → ℝ) (uStar : ℝ),
      IsGIInvariant hkn G (C.submatrix id act) J R → IsUnit R →
      (C.submatrix id act)ᵀ *ᵥ x = b ∘ act →
      G *ᵥ x - a = C.submatrix id act *ᵥ u + uStar • (fun row ↦ C row iStar) →
      (∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ u p) →
      (if reverse then (-1 : ℝ) else 1) * constraintSlack C b x iStar ≤ 0 →
      0 ≤ (if reverse then (-1 : ℝ) else 1) * uStar →
      match giInnerLoop mEq G a C b iStar reverse k hkn act J R x u uStar with
      | GIInnerOutcome.fullStep _ hk' act' J' R' x' u' passes tLast =>
          1 ≤ passes ∧ passes ≤ k + 1 ∧
            IsGIInvariant hk' G (C.submatrix id act') J' R' ∧ IsUnit R' ∧
            IsDualActiveState mEq G a C b act' x' u' ∧
            0 ≤ (if reverse then (-1 : ℝ) else 1) * tLast ∧
            qpObjGI G a x ≤ qpObjGI G a x' ∧
            (tLast ≠ 0 → qpObjGI G a x < qpObjGI G a x') ∧
            (((if reverse then (-1 : ℝ) else 1) * constraintSlack C b x iStar < 0) → tLast ≠ 0)
      | GIInnerOutcome.infeasible passes =>
          1 ≤ passes ∧ passes ≤ k + 1 ∧
            ((if reverse then (-1 : ℝ) else 1) * constraintSlack C b x iStar < 0 →
              feasibleSetGI mEq C b = ∅) ∧
            ((fun row ↦ C row iStar) ≠ 0 → 1 ≤ k)
  | k, hkn, act, J, R, x, u, uStar, hinv, hR, hact, hstat, hu, hs_le, huStar => by
    let nStar : Fin n → ℝ := fun row ↦ C row iStar
    let sStar : ℝ := constraintSlack C b x iStar
    let z : Fin n → ℝ := giVecZ hkn J nStar
    let r : Fin k → ℝ := giVecR hkn R J nStar
    let sgn : ℝ := cond reverse (-1 : ℝ) 1
    let rSigned : Fin k → ℝ := cond reverse (-r) r
    have hsgn_eq : sgn = if reverse then (-1 : ℝ) else 1 := by cases reverse <;> rfl
    have hrSigned_eq : rSigned = if reverse then -r else r := by cases reverse <;> rfl
    have hs_le' : sgn * constraintSlack C b x iStar ≤ 0 := by rwa [hsgn_eq]
    have huStar' : 0 ≤ sgn * uStar := by rwa [hsgn_eq]
    have hsgn_sq : sgn * sgn = 1 := by cases reverse <;> norm_num [sgn]
    have hGz : G *ᵥ z = nStar - C.submatrix id act *ᵥ r := G_mulVec_giVecZ hinv hR nStar
    have hzA : (C.submatrix id act)ᵀ *ᵥ z = 0 := transpose_mulVec_giVecZ hinv nStar
    have hslack_abs : sgn * sStar = -|sStar| := by
      cases reverse
      · simp only [sgn, Bool.cond_false, one_mul] at hs_le' ⊢
        exact (abs_of_nonpos hs_le').symm ▸ (neg_neg sStar).symm
      · simp only [sgn, Bool.cond_true, neg_one_mul] at hs_le' ⊢
        have hs_nonneg : 0 ≤ sStar := by linarith
        rw [abs_of_nonneg hs_nonneg]
    rw [giInnerLoop]
    dsimp only
    by_cases hboth : dualStepBound mEq act u rSigned = ⊤ ∧ primalStepBound sStar nStar z = ⊤
    · have hboth' := hboth
      dsimp only [nStar, sStar, z, r, rSigned] at hboth'
      rw [dite_eq_left hboth']
      refine ⟨le_rfl, Nat.le_add_left 1 k, fun hs_lt ↦ ?_, fun hn0 ↦ ?_⟩
      · have hz0 : z = 0 := by
          by_contra hz_ne
          have htop : primalStepBound sStar nStar z = ⊤ := hboth.2
          rw [primalStepBound_of_ne_zero sStar nStar hz_ne] at htop
          exact ENNReal.ofReal_ne_top htop
        have hspan := (giVecZ_eq_zero_iff_eq_mulVec_giVecR hinv hR nStar).mp hz0
        have hr_le := dualStepBound_eq_top_iff.mp hboth.1
        cases hrev_b : reverse
        · simp only [hrev_b, Bool.false_eq_true, ↓reduceIte, one_mul,
            constraintSlack_def, sub_neg] at hs_lt
          simp only [rSigned, hrev_b, Bool.cond_false] at hr_le
          exact feasibleSetGI_eq_empty_of_farkas_ineq hact hspan hr_le hs_lt
        · simp only [hrev_b, ↓reduceIte, neg_one_mul, neg_lt_zero,
            constraintSlack_def, sub_pos] at hs_lt
          simp only [rSigned, hrev_b, Bool.cond_true, Pi.neg_apply, neg_nonpos] at hr_le
          exact feasibleSetGI_eq_empty_of_farkas_eq_pos (hrev hrev_b) hact hspan hr_le hs_lt
      · by_contra hk0
        have hk_eq : k = 0 := by omega
        subst hk_eq
        exact (dotProduct_giVecZ_zero_act_pos hinv hn0).2 (by
          by_contra hz_ne
          have htop : primalStepBound sStar nStar z = ⊤ := hboth.2
          rw [primalStepBound_of_ne_zero sStar nStar hz_ne] at htop
          exact ENNReal.ofReal_ne_top htop)
    · have hboth' := hboth
      dsimp only [nStar, sStar, z, r, rSigned] at hboth'
      rw [dite_eq_right hboth']
      by_cases hle : primalStepBound sStar nStar z ≤ dualStepBound mEq act u rSigned
      · have hle' := hle
        dsimp only [nStar, sStar, z, r, rSigned] at hle'
        rw [dite_eq_left hle']
        dsimp only
        have hz : z ≠ 0 := fun hz0 ↦ by
          have htop : primalStepBound sStar nStar z = ⊤ := primalStepBound_of_eq_zero _ _ hz0
          rw [htop, top_le_iff] at hle; exact hboth ⟨hle, htop⟩
        let hk1 : k + 1 ≤ n := lt_of_giVecZ_ne_zero hz
        have hnz_pos : 0 < nStar ⬝ᵥ z := (dotProduct_giVecZ_pos_iff hinv nStar).mpr hz
        let τ : ℝ := |sStar| / (nStar ⬝ᵥ z)
        let t : ℝ := sgn * τ
        have hτ_nonneg : 0 ≤ τ := div_nonneg (abs_nonneg _) hnz_pos.le
        have hit : (Cᵀ *ᵥ affinePathX x z t) iStar = b iStar := by
          have ht_eq : t = primalStepSigned sStar nStar z := by
            rw [primalStepSigned_def]; dsimp only [t, τ]
            rw [mul_div_assoc', show sgn * |sStar| = -sStar by
              calc sgn * |sStar| = sgn * (-(sgn * sStar)) := by rw [hslack_abs, neg_neg]
                _ = -(sgn * sgn * sStar) := by ring
                _ = -sStar := by rw [hsgn_sq, one_mul]]
          have hs_eq : nStar ⬝ᵥ x - b iStar = sStar := by
            simp [sStar, constraintSlack_def, nStar, mulVec, dotProduct]
          rw [ht_eq, ← hs_eq]
          simpa [nStar, mulVec, dotProduct] using
            affinePath_slack_primalStepSigned hnz_pos.ne' (x := x) (bStar := b iStar)
        have hinv' := isGIInvariant_submatrix_snoc hk1 hinv iStar
        have hR' : IsUnit (insertR hk1 J R nStar) := isUnit_insertR hk1 hinv hR hz
        have hstate' : IsDualActiveState mEq G a C b (Fin.snoc act iStar) (affinePathX x z t)
            (Fin.snoc (affinePathU u r t) (affinePathUStar uStar t)) := by
          cases hrev_b : reverse
          · have ht_nonneg : 0 ≤ t := by simpa [t, sgn, hrev_b] using hτ_nonneg
            have hle' : ENNReal.ofReal t ≤ dualStepBound mEq act u r := by
              simpa [t, sgn, hrev_b, τ, primalStepBound_of_ne_zero _ _ hz, rSigned]
                using hle
            have huStar_nonneg : mEq ≤ (iStar : ℕ) → 0 ≤ affinePathUStar uStar t := fun _ ↦ by
              rw [affinePathUStar_def]
              have hu0 : 0 ≤ uStar := by simpa [sgn, hrev_b] using huStar'
              linarith
            exact isDualActiveState_fullStep_snoc hact hzA hstat hGz hu ht_nonneg hle' hit
              huStar_nonneg
          · have hle' : ENNReal.ofReal τ ≤ dualStepBound mEq act u (-r) := by
              simpa [τ, primalStepBound_of_ne_zero _ _ hz, rSigned, hrev_b] using hle
            have hneg : affinePathX x z (-τ) = affinePathX x z t := by simp [t, sgn, hrev_b]
            have hnegu : affinePathU u r (-τ) = affinePathU u r t := by simp [t, sgn, hrev_b]
            have hnegs : affinePathUStar uStar (-τ) = affinePathUStar uStar t := by
              simp [t, sgn, hrev_b]
            rw [← hneg, ← hnegu, ← hnegs]
            exact isDualActiveState_fullStep_snoc_reverse (hrev hrev_b) hact hzA hstat hGz hu
              hτ_nonneg hle' (by simpa [hneg] using hit)
        have ht_sgn : 0 ≤ (if reverse then (-1 : ℝ) else 1) * t := by
          rw [← hsgn_eq]; dsimp only [t]; rw [← mul_assoc, hsgn_sq, one_mul]; exact hτ_nonneg
        have htuStar : 0 ≤ t * uStar := by
          have hst : 0 ≤ sgn * t := by rw [hsgn_eq]; exact ht_sgn
          have hmul : t * uStar = (sgn * t) * (sgn * uStar) := by
            calc t * uStar = (sgn * sgn) * (t * uStar) := by rw [hsgn_sq, one_mul]
              _ = (sgn * t) * (sgn * uStar) := by ring
          rw [hmul]; exact mul_nonneg hst huStar'
        have hobj_le : qpObjGI G a x ≤ qpObjGI G a (affinePathX x z t) :=
          sub_nonneg.mp (qpObjGI_affinePath_sub_nonneg hinv hstat htuStar)
        refine ⟨le_rfl, Nat.le_add_left 1 k, hinv', hR', hstate', ht_sgn, hobj_le, fun ht0 ↦ ?_,
          fun hs_lt ↦ ?_⟩
        · exact sub_pos.mp (qpObjGI_affinePath_sub_pos hinv hstat hz ht0 htuStar)
        · have hs_ne : sStar ≠ 0 := fun hs0 ↦ by simp [sStar, hs0] at hs_lt
          have hτ_pos : 0 < τ := div_pos (abs_pos.mpr hs_ne) hnz_pos
          intro ht0
          have hprod := congrArg (sgn * ·) ht0
          change sgn * (sgn * τ) = sgn * 0 at hprod
          rw [← mul_assoc, hsgn_sq, one_mul, mul_zero] at hprod
          exact hτ_pos.ne' hprod
      · have hle' := hle
        dsimp only [nStar, sStar, z, r, rSigned] at hle'
        rw [dite_eq_right hle']
        cases k with
        | zero =>
          exfalso
          exact hle (by rw [dualStepBound_empty_act]; exact le_top)
        | succ k₀ =>
          dsimp only
          have hfin : dualStepBound mEq act u rSigned ≠ ⊤ := fun htop ↦ hle (htop ▸ le_top)
          let pDel : Fin (k₀ + 1) := pickBlockingIdx mEq act u rSigned hfin
          have hpDel_spec := pickBlockingIdx_spec mEq act u rSigned hfin
          obtain ⟨hm_pDel, hr_pDel⟩ := mem_dualBlockingIndices_iff.mp hpDel_spec.1
          have hu_pDel : 0 ≤ u pDel := hu pDel hm_pDel
          let τ : ℝ := u pDel / rSigned pDel
          let t : ℝ := sgn * τ
          have hτ_nonneg : 0 ≤ τ := div_nonneg hu_pDel hr_pDel.le
          have hτ_eq : dualStepBound mEq act u rSigned = ENNReal.ofReal τ := hpDel_spec.2
          have hinv' := isGIInvariant_submatrix_delete hkn hinv pDel
          have hR' : IsUnit (deleteChaseR R pDel) := isUnit_deleteChaseR hkn hinv hR pDel
          have hdrop : (C.submatrix id (act ∘ pDel.succAbove))ᵀ *ᵥ affinePathX x z t =
              b ∘ (act ∘ pDel.succAbove) ∧
              G *ᵥ affinePathX x z t - a =
                C.submatrix id (act ∘ pDel.succAbove) *ᵥ (affinePathU u r t ∘ pDel.succAbove) +
                  affinePathUStar uStar t • nStar ∧
              (∀ q : Fin k₀, mEq ≤ ((act ∘ pDel.succAbove) q : ℕ) →
                0 ≤ (affinePathU u r t ∘ pDel.succAbove) q) := by
            cases reverse
            · have ht_nonneg : 0 ≤ t := by simpa [t, sgn] using hτ_nonneg
              have hle_t : ENNReal.ofReal t ≤ dualStepBound mEq act u r := by
                simpa [t, sgn, rSigned] using hτ_eq.ge
              have hzero : affinePathU u r t pDel = 0 := by
                have hrp_s : rSigned pDel ≠ 0 := hr_pDel.ne'
                have hrp : r pDel ≠ 0 := by
                  have h : rSigned pDel = r pDel := by simp [rSigned]
                  rwa [h] at hrp_s
                rw [affinePathU_apply]; simp [t, sgn, τ, rSigned, div_mul_cancel₀ _ hrp]
              exact affinePath_partialStep_drop hact hzA hstat hGz hu ht_nonneg hle_t pDel hzero
            · have hle_τ : ENNReal.ofReal τ ≤ dualStepBound mEq act u (-r) := by
                simpa [rSigned] using hτ_eq.ge
              have hzero : affinePathU u r (-τ) pDel = 0 := by
                have hrp_s : rSigned pDel ≠ 0 := hr_pDel.ne'
                have hrp : -r pDel ≠ 0 := by
                  have h : rSigned pDel = -r pDel := by simp [rSigned]
                  rwa [h] at hrp_s
                rw [affinePathU_apply]; dsimp only [τ, rSigned]
                simp only [Bool.cond_true, Pi.neg_apply]
                have hr0 : r pDel ≠ 0 := neg_ne_zero.mp hrp
                field_simp; ring
              simpa [t, sgn] using affinePath_partialStep_drop_reverse hact hzA hstat hGz hu
                hτ_nonneg hle_τ pDel hzero
          have htuStar : 0 ≤ t * uStar := by
            have ht_sgn : 0 ≤ sgn * t := by
              dsimp only [t]; rw [← mul_assoc, hsgn_sq, one_mul]; exact hτ_nonneg
            calc t * uStar = (sgn * t) * (sgn * uStar) := by
                  calc t * uStar = (sgn * sgn) * (t * uStar) := by rw [hsgn_sq, one_mul]
                    _ = (sgn * t) * (sgn * uStar) := by ring
              _ ≥ 0 := mul_nonneg ht_sgn huStar'
          have huStar' : 0 ≤ sgn * affinePathUStar uStar t := by
            rw [affinePathUStar_def, mul_add]
            have hst : 0 ≤ sgn * t := by
              dsimp only [t]; rw [← mul_assoc, hsgn_sq, one_mul]; exact hτ_nonneg
            linarith
          have hslack_step : constraintSlack C b (affinePathX x z t) iStar =
              sStar + t * (nStar ⬝ᵥ z) := by
            simpa [constraintSlack_def, sStar, nStar, mulVec, dotProduct] using
              affinePath_slack_eq nStar (b iStar) x z t
          have hsgn_step : sgn * constraintSlack C b (affinePathX x z t) iStar =
              sgn * sStar + τ * (nStar ⬝ᵥ z) := by
            rw [hslack_step, mul_add]; dsimp only [t]
            rw [← mul_assoc, ← mul_assoc, hsgn_sq, one_mul]
          have hs_le' : sgn * constraintSlack C b (affinePathX x z t) iStar ≤ 0 := by
            rw [hsgn_step]
            by_cases hz0 : z = 0
            · rw [hz0, dotProduct_zero, mul_zero, add_zero]; exact hs_le'
            · have hnz_pos : 0 < nStar ⬝ᵥ z := (dotProduct_giVecZ_pos_iff hinv nStar).mpr hz0
              have hlt_tau : τ < |sStar| / (nStar ⬝ᵥ z) := by
                have hlt' : ENNReal.ofReal τ < ENNReal.ofReal (|sStar| / (nStar ⬝ᵥ z)) := by
                  rw [← hτ_eq, ← primalStepBound_of_ne_zero sStar nStar hz0]; exact lt_of_not_ge hle
                have hdiv_pos : 0 < |sStar| / (nStar ⬝ᵥ z) := by
                  by_contra hle0
                  rw [not_lt] at hle0
                  have heq0 : |sStar| / (nStar ⬝ᵥ z) = 0 :=
                    le_antisymm hle0 (div_nonneg (abs_nonneg _) hnz_pos.le)
                  rw [heq0, ENNReal.ofReal_zero] at hlt'
                  exact not_lt_of_ge zero_le hlt'
                exact (ENNReal.ofReal_lt_ofReal_iff hdiv_pos).mp hlt'
              have hmul_lt := (lt_div_iff₀ hnz_pos).mp hlt_tau
              linarith [hslack_abs]
          have ih := giInnerLoop_spec hrev k₀ (by omega) (act ∘ pDel.succAbove)
            (deleteChaseJ hkn J R pDel) (deleteChaseR R pDel) (affinePathX x z t)
            (affinePathU u r t ∘ pDel.succAbove) (affinePathUStar uStar t) hinv' hR'
            hdrop.1 hdrop.2.1 hdrop.2.2 (by rw [← hsgn_eq]; exact hs_le')
            (by rw [← hsgn_eq]; exact huStar')
          have hobj_step : qpObjGI G a x ≤ qpObjGI G a (affinePathX x z t) :=
            sub_nonneg.mp (qpObjGI_affinePath_sub_nonneg hinv hstat htuStar)
          have hlt_pres : sgn * sStar < 0 →
              sgn * constraintSlack C b (affinePathX x z t) iStar < 0 := fun hs_lt ↦ by
            rw [hsgn_step]
            by_cases hz0 : z = 0
            · simp [hz0, hs_lt]
            · have hnz_pos : 0 < nStar ⬝ᵥ z := (dotProduct_giVecZ_pos_iff hinv nStar).mpr hz0
              have hlt_tau : τ < |sStar| / (nStar ⬝ᵥ z) := by
                have hlt' : ENNReal.ofReal τ < ENNReal.ofReal (|sStar| / (nStar ⬝ᵥ z)) := by
                  rw [← hτ_eq, ← primalStepBound_of_ne_zero sStar nStar hz0]; exact lt_of_not_ge hle
                exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (abs_pos.mpr fun hs0 ↦ by
                  simp [hs0] at hs_lt) hnz_pos)).mp hlt'
              have hmul_lt := (lt_div_iff₀ hnz_pos).mp hlt_tau
              linarith [hslack_abs]
          cases hrec : giInnerLoop mEq G a C b iStar reverse k₀ (by omega)
              (act ∘ pDel.succAbove) (deleteChaseJ hkn J R pDel) (deleteChaseR R pDel)
              (affinePathX x z t) (affinePathU u r t ∘ pDel.succAbove)
              (affinePathUStar uStar t) with
          | fullStep k' hk' act' J' R' x' u' passes tLast =>
            rw [hrec] at ih; dsimp only at ih ⊢
            rcases ih with ⟨hp1, hp2, hi1, hi2, hi3, hi4, hi5, hi6, hi7⟩
            refine ⟨by omega, by omega, hi1, hi2, hi3, hi4, hobj_step.trans hi5,
              fun ht0 ↦ lt_of_le_of_lt hobj_step (hi6 ht0),
              fun hs_lt ↦ hi7 (by rw [← hsgn_eq]; exact hlt_pres (by rw [hsgn_eq]; exact hs_lt))⟩
          | infeasible passes =>
            rw [hrec] at ih; dsimp only at ih ⊢
            rcases ih with ⟨hp1, hp2, hi1, hi2⟩
            refine ⟨by omega, by omega,
              fun hs_lt ↦ hi1 (by rw [← hsgn_eq]; exact hlt_pres (by rw [hsgn_eq]; exact hs_lt)),
              fun _ ↦ Nat.le_add_left 1 k₀⟩

/-- **Proposition `prop:inner` (inner pass bound)**: from any valid working-set state of size
`k`, `giInnerLoop` finishes in at most `k + 1` passes (whether exiting via a full step or
infeasibility). -/
theorem giInnerLoop_passes_le {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {iStar : Fin m} {reverse : Bool}
    (hrev : reverse = true → (iStar : ℕ) < mEq)
    {k : ℕ} (hkn : k ≤ n) {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} {x : Fin n → ℝ} {u : Fin k → ℝ}
    (hinv : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R)
    (hstate : IsDualActiveState mEq G a C b act x u)
    (hs_le : (if reverse then (-1 : ℝ) else 1) * constraintSlack C b x iStar ≤ 0) :
    match giInnerLoop mEq G a C b iStar reverse k hkn act J R x u 0 with
    | GIInnerOutcome.fullStep _ _ _ _ _ _ _ passes _ => 1 ≤ passes ∧ passes ≤ k + 1
    | GIInnerOutcome.infeasible passes => 1 ≤ passes ∧ passes ≤ k + 1 := by
  have hspec := giInnerLoop_spec hrev k hkn act J R x u 0 hinv hR hstate.subproblemSol.primal_eq
    (by simpa using hstate.subproblemSol.stationary) (fun _ hp ↦ hstate.nonneg_of_ge hp) hs_le
    (by simp)
  cases hres : giInnerLoop mEq G a C b iStar reverse k hkn act J R x u 0 with
  | fullStep k' hk' act' J' R' x' u' passes tLast =>
    rw [hres] at hspec; exact ⟨hspec.1, hspec.2.1⟩
  | infeasible passes =>
    rw [hres] at hspec; exact ⟨hspec.1, hspec.2.1⟩

/-- **Invariant & full-column-rank maintenance across `giInnerLoop`**: every `.fullStep` output
satisfies `IsGIInvariant`, `IsUnit R'`, `IsDualActiveState`, and full column rank. -/
theorem giInnerLoop_fullStep_invariant {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {iStar : Fin m} {reverse : Bool}
    (hrev : reverse = true → (iStar : ℕ) < mEq)
    {k : ℕ} (hkn : k ≤ n) {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} {x : Fin n → ℝ} {u : Fin k → ℝ}
    (hinv : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R)
    (hstate : IsDualActiveState mEq G a C b act x u)
    (hs_le : (if reverse then (-1 : ℝ) else 1) * constraintSlack C b x iStar ≤ 0)
    {k' : ℕ} {hk' : k' ≤ n} {act' : Fin k' → Fin m} {J' : Matrix (Fin n) (Fin n) ℝ}
    {R' : Matrix (Fin k') (Fin k') ℝ} {x' : Fin n → ℝ} {u' : Fin k' → ℝ}
    {passes : ℕ} {tLast : ℝ}
    (hres : giInnerLoop mEq G a C b iStar reverse k hkn act J R x u 0 =
      GIInnerOutcome.fullStep k' hk' act' J' R' x' u' passes tLast) :
    IsGIInvariant hk' G (C.submatrix id act') J' R' ∧ IsUnit R' ∧
      Function.Injective (C.submatrix id act').mulVec ∧
      IsDualActiveState mEq G a C b act' x' u' := by
  have hspec := giInnerLoop_spec hrev k hkn act J R x u 0 hinv hR hstate.subproblemSol.primal_eq
    (by simpa using hstate.subproblemSol.stationary) (fun _ hp ↦ hstate.nonneg_of_ge hp) hs_le
    (by simp)
  rw [hres] at hspec; dsimp only at hspec
  exact ⟨hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.1.isUnit_R_iff_injective.mp hspec.2.2.2.1,
    hspec.2.2.2.2.1⟩

/-- **Proposition `prop:ascent` (inner strict objective & dual ascent)**: whenever `giInnerLoop`
exits with `.fullStep` and `tLast ≠ 0` (which holds automatically whenever the entering constraint
is strictly violated at entry), both `qpObjGI G a x` and `dualObjGI G a b C` strictly increase. -/
theorem giInnerLoop_fullStep_ascent {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {iStar : Fin m} {reverse : Bool}
    (hrev : reverse = true → (iStar : ℕ) < mEq)
    {k : ℕ} (hkn : k ≤ n) {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} {x : Fin n → ℝ} {u : Fin k → ℝ}
    (hinv : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R)
    (hstate : IsDualActiveState mEq G a C b act x u)
    (hs_le : (if reverse then (-1 : ℝ) else 1) * constraintSlack C b x iStar ≤ 0)
    {k' : ℕ} {hk' : k' ≤ n} {act' : Fin k' → Fin m} {J' : Matrix (Fin n) (Fin n) ℝ}
    {R' : Matrix (Fin k') (Fin k') ℝ} {x' : Fin n → ℝ} {u' : Fin k' → ℝ}
    {passes : ℕ} {tLast : ℝ}
    (hres : giInnerLoop mEq G a C b iStar reverse k hkn act J R x u 0 =
      GIInnerOutcome.fullStep k' hk' act' J' R' x' u' passes tLast) :
    qpObjGI G a x ≤ qpObjGI G a x' ∧
      (tLast ≠ 0 → qpObjGI G a x < qpObjGI G a x' ∧
        dualObjGI G a b C (extendMultipliers act u) <
          dualObjGI G a b C (extendMultipliers act' u')) ∧
      ((if reverse then (-1 : ℝ) else 1) * constraintSlack C b x iStar < 0 → tLast ≠ 0) := by
  have hspec := giInnerLoop_spec hrev k hkn act J R x u 0 hinv hR hstate.subproblemSol.primal_eq
    (by simpa using hstate.subproblemSol.stationary) (fun _ hp ↦ hstate.nonneg_of_ge hp) hs_le
    (by simp)
  rw [hres] at hspec; dsimp only at hspec
  refine ⟨hspec.2.2.2.2.2.2.1, fun ht0 ↦ ?_, hspec.2.2.2.2.2.2.2.2⟩
  have hinc := hspec.2.2.2.2.2.2.2.1 ht0
  have hd1 := hstate.dualObjGI_eq_qpObjGI hinv.posDef
  have hd2 := hspec.2.2.2.2.1.dualObjGI_eq_qpObjGI hinv.posDef
  exact ⟨hinc, by linarith⟩

/-- **Infeasibility soundness (`prop:farkas`)**: when `iStar` is strictly violated on entry,
`giInnerLoop` returning `.infeasible` certifies `feasibleSetGI mEq C b = ∅`. -/
theorem giInnerLoop_infeasible_farkas {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {iStar : Fin m} {reverse : Bool}
    (hrev : reverse = true → (iStar : ℕ) < mEq)
    {k : ℕ} (hkn : k ≤ n) {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} {x : Fin n → ℝ} {u : Fin k → ℝ}
    (hinv : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R)
    (hstate : IsDualActiveState mEq G a C b act x u)
    (hs_lt : (if reverse then (-1 : ℝ) else 1) * constraintSlack C b x iStar < 0)
    {passes : ℕ}
    (hres : giInnerLoop mEq G a C b iStar reverse k hkn act J R x u 0 =
      GIInnerOutcome.infeasible passes) : feasibleSetGI mEq C b = ∅ := by
  have hspec := giInnerLoop_spec hrev k hkn act J R x u 0 hinv hR hstate.subproblemSol.primal_eq
    (by simpa using hstate.subproblemSol.stationary) (fun _ hp ↦ hstate.nonneg_of_ge hp) hs_lt.le
    (by simp)
  rw [hres] at hspec; exact hspec.2.2.1 hs_lt

/-- Starting `giInnerLoop` from an empty working set (`k = 0`) with `nStar ≠ 0` always takes a
full step in `1` pass (`prop:inner` base case). -/
theorem giInnerLoop_empty_workingSet_fullStep {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {a : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {iStar : Fin m}
    {reverse : Bool} (hrev : reverse = true → (iStar : ℕ) < mEq)
    {act : Fin 0 → Fin m} {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin 0) (Fin 0) ℝ}
    {x : Fin n → ℝ} {u : Fin 0 → ℝ} (hinv : IsGIInvariant (Nat.zero_le n) G
      (C.submatrix id act) J R) (hstate : IsDualActiveState mEq G a C b act x u)
    (hs_le : (if reverse then (-1 : ℝ) else 1) * constraintSlack C b x iStar ≤ 0)
    (hn0 : (fun row ↦ C row iStar) ≠ 0) :
    ∃ (hk1 : 1 ≤ n) (act' : Fin 1 → Fin m) (J' : Matrix (Fin n) (Fin n) ℝ)
      (R' : Matrix (Fin 1) (Fin 1) ℝ) (x' : Fin n → ℝ) (u' : Fin 1 → ℝ) (tLast : ℝ),
      giInnerLoop mEq G a C b iStar reverse 0 (Nat.zero_le n) act J R x u 0 =
        GIInnerOutcome.fullStep 1 hk1 act' J' R' x' u' 1 tLast := by
  have hR : IsUnit R := isUnit_of_subsingleton R
  have hspec := giInnerLoop_spec hrev 0 (Nat.zero_le n) act J R x u 0 hinv hR
    hstate.subproblemSol.primal_eq (by simpa using hstate.subproblemSol.stationary)
    (fun _ hp ↦ hstate.nonneg_of_ge hp) hs_le (by simp)
  cases hres : giInnerLoop mEq G a C b iStar reverse 0 (Nat.zero_le n) act J R x u 0 with
  | fullStep k' hk' act' J' R' x' u' passes tLast =>
    rw [hres] at hspec; obtain ⟨hp1, hp2, _⟩ := hspec
    have hk_eq : k' = 1 := by
      let nStar : Fin n → ℝ := fun row ↦ C row iStar
      let z := giVecZ (Nat.zero_le n) J nStar
      let r := giVecR (Nat.zero_le n) R J nStar
      let rSigned := cond reverse (-r) r
      have hz_ne : z ≠ 0 := (dotProduct_giVecZ_zero_act_pos hinv hn0).2
      have htau1 : dualStepBound mEq act u rSigned = ⊤ := dualStepBound_empty_act mEq act u rSigned
      have htau2 : primalStepBound (constraintSlack C b x iStar) nStar z ≠ ⊤ := by
        rw [primalStepBound_of_ne_zero _ _ hz_ne]; exact ENNReal.ofReal_ne_top
      have hz := hres
      rw [giInnerLoop] at hz
      change (if hboth : dualStepBound mEq act u rSigned = ⊤ ∧
          primalStepBound (constraintSlack C b x iStar) nStar z = ⊤ then _ else _) = _ at hz
      rw [dite_eq_right (fun h ↦ htau2 h.2), dite_eq_left (by rw [htau1]; exact le_top)] at hz
      injection hz with hk'; exact hk'.symm
    subst hk_eq
    have hp_eq : passes = 1 := by omega
    subst hp_eq
    exact ⟨hk', act', J', R', x', u', tLast, rfl⟩
  | infeasible passes =>
    rw [hres] at hspec; exfalso; have h10 := hspec.2.2.2 hn0; omega

end InnerLoopTheorems

end InnerLoop

/-! ### 6. Constructive Outer Loop, Finite Termination, and Degeneracy (`alg:gi`, `prop:ascent`) -/

section OuterLoop
variable {n m : ℕ}

/-- Entering-constraint selection rule (`eq:select` plus Section 5 zero-normal handling): returns
`none` when all constraints satisfy `constraintViolation ≤ 0` (`IsFeasibleGI`), otherwise selects
either a violated zero-normal constraint or a nonzero-normal constraint maximizing
`scaledViolation`, paired with `reverse : Bool` indicating `iStar < mEq ∧ 0 < s_{iStar}`. -/
noncomputable def selectEnteringConstraint (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) : Option (Fin m × Bool) := by
  classical
  let V := Finset.univ.filter fun i : Fin m ↦ 0 < constraintViolation mEq C b x i
  exact if hV : V.Nonempty then
    let Z := V.filter fun i : Fin m ↦ colNorm2 C i = 0
    if hZ : Z.Nonempty then
      let iStar := Z.min' hZ
      some (iStar, decide ((iStar : ℕ) < mEq ∧ 0 < constraintSlack C b x iStar))
    else
      let img := V.image (scaledViolation mEq C b x)
      let maxVal := img.max' (hV.image _)
      let M := V.filter fun i : Fin m ↦ scaledViolation mEq C b x i = maxVal
      have hM : M.Nonempty := by
        obtain ⟨i₀, hi₀, heq⟩ := Finset.mem_image.mp (img.max'_mem (hV.image _))
        exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, heq⟩⟩
      let iStar := M.min' hM
      some (iStar, decide ((iStar : ℕ) < mEq ∧ 0 < constraintSlack C b x iStar))
  else none

private lemma selectEnteringConstraint_none_iff (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) :
    selectEnteringConstraint mEq C b x = none ↔ IsFeasibleGI mEq C b x := by
  classical
  rw [selectEnteringConstraint, isFeasibleGI_iff_forall_constraintViolation_le_zero]
  dsimp only
  split_ifs with hV hZ
  · simp only [false_iff, not_forall, not_le]
    obtain ⟨i, hi⟩ := hV; exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · simp only [false_iff, not_forall, not_le]
    obtain ⟨i, hi⟩ := hV; exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · refine ⟨fun _ i ↦ not_lt.mp fun hlt ↦ hV ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩,
      fun _ ↦ rfl⟩

private lemma selectEnteringConstraint_some_spec {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} {iStar : Fin m} {reverse : Bool}
    (hsel : selectEnteringConstraint mEq C b x = some (iStar, reverse)) :
    0 < constraintViolation mEq C b x iStar ∧
      (reverse = true → (iStar : ℕ) < mEq) ∧
      (if reverse then (-1 : ℝ) else 1) * constraintSlack C b x iStar < 0 ∧
      (colNorm2 C iStar ≠ 0 →
        IsMaxOn (scaledViolation mEq C b x) {i : Fin m | colNorm2 C i ≠ 0} iStar) := by
  classical
  let V := Finset.univ.filter fun i : Fin m ↦ 0 < constraintViolation mEq C b x i
  have hsel' := hsel; rw [selectEnteringConstraint] at hsel'; dsimp only at hsel'
  split_ifs at hsel' with hV hZ
  · injection hsel' with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hZ)
    have hviol : 0 < constraintViolation mEq C b x
        (V.filter (fun i ↦ colNorm2 C i = 0) |>.min' hZ) :=
      (Finset.mem_filter.mp hmem.1).2
    refine ⟨hviol, fun hr ↦ (of_decide_eq_true hr).1, ?_, fun hne ↦ absurd hmem.2 hne⟩
    set j := (V.filter (fun i ↦ colNorm2 C i = 0)).min' hZ
    by_cases hj : (j : ℕ) < mEq ∧ 0 < constraintSlack C b x j
    · simp only [decide_eq_true_eq.mpr hj, ↓reduceIte, neg_one_mul, neg_lt_zero]; exact hj.2
    · simp only [decide_eq_false hj, Bool.false_eq_true, ↓reduceIte, one_mul]
      by_cases hlt : (j : ℕ) < mEq
      · rw [constraintViolation_of_lt C b x hlt] at hviol
        have hnotpos : ¬ 0 < constraintSlack C b x j := fun hp ↦ hj ⟨hlt, hp⟩
        rcases lt_or_eq_of_le (not_lt.mp hnotpos) with hneg | heq
        · exact hneg
        · simp [heq] at hviol
      · rw [constraintViolation_of_ge C b x (Nat.le_of_not_lt hlt)] at hviol; linarith
  · injection hsel' with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    let maxVal := (V.image (scaledViolation mEq C b x)).max' (hV.image _)
    let M := V.filter fun i : Fin m ↦ scaledViolation mEq C b x i = maxVal
    have hM : M.Nonempty := by
      obtain ⟨i₀, hi₀, heq⟩ :=
        Finset.mem_image.mp ((V.image (scaledViolation mEq C b x)).max'_mem (hV.image _))
      exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, heq⟩⟩
    have hmem := Finset.mem_filter.mp (Finset.min'_mem M hM)
    have hviol : 0 < constraintViolation mEq C b x (M.min' hM) := (Finset.mem_filter.mp hmem.1).2
    refine ⟨hviol, fun hr ↦ (of_decide_eq_true hr).1, ?_, fun _ i hi ↦ ?_⟩
    · set j := M.min' hM
      by_cases hj : (j : ℕ) < mEq ∧ 0 < constraintSlack C b x j
      · simp only [decide_eq_true_eq.mpr hj, ↓reduceIte, neg_one_mul, neg_lt_zero]; exact hj.2
      · simp only [decide_eq_false hj, Bool.false_eq_true, ↓reduceIte, one_mul]
        by_cases hlt : (j : ℕ) < mEq
        · rw [constraintViolation_of_lt C b x hlt] at hviol
          have hnotpos : ¬ 0 < constraintSlack C b x j := fun hp ↦ hj ⟨hlt, hp⟩
          rcases lt_or_eq_of_le (not_lt.mp hnotpos) with hneg | heq
          · exact hneg
          · simp [heq] at hviol
        · rw [constraintViolation_of_ge C b x (Nat.le_of_not_lt hlt)] at hviol; linarith
    · rw [hmem.2]
      by_cases hiV : i ∈ V
      · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hiV)
      · have hle0 : constraintViolation mEq C b x i ≤ 0 :=
          not_lt.mp fun hlt ↦ hiV (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        have hpos_i : 0 < colNorm2 C i := lt_of_le_of_ne (colNorm2_nonneg C i) hi.symm
        have hscaled_le0 : scaledViolation mEq C b x i ≤ 0 := by
          rw [scaledViolation_def]
          exact div_nonpos_of_nonpos_of_nonneg hle0 hpos_i.le
        have hne_j : colNorm2 C (M.min' hM) ≠ 0 := fun h0 ↦
          hZ ⟨M.min' hM, Finset.mem_filter.mpr ⟨hmem.1, h0⟩⟩
        have hpos_j : 0 < colNorm2 C (M.min' hM) :=
          lt_of_le_of_ne (colNorm2_nonneg C _) hne_j.symm
        have hscaled_pos : 0 < scaledViolation mEq C b x (M.min' hM) := by
          rw [scaledViolation_def]
          exact div_pos hviol hpos_j
        have hle_max : scaledViolation mEq C b x (M.min' hM) ≤ maxVal :=
          Finset.le_max' _ _ (Finset.mem_image_of_mem _ hmem.1)
        exact (hscaled_le0.trans hscaled_pos.le).trans hle_max

/-- **Proposition `prop:scale` (constructive choice invariance)**: for positive column scalings
`γ : Fin m → ℝ` (`0 < γ i`), `selectEnteringConstraint` returns the exact same `(iStar, reverse)`
(or `none`) on `(scaleConstraintsC γ C, scaleConstraintsB γ b)` as on `(C, b)`. -/
theorem selectEnteringConstraint_scaleConstraints {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ}
    {b : Fin m → ℝ} {γ : Fin m → ℝ} (hγ : ∀ i, 0 < γ i) (x : Fin n → ℝ) :
    selectEnteringConstraint mEq (scaleConstraintsC γ C) (scaleConstraintsB γ b) x =
      selectEnteringConstraint mEq C b x := by
  classical
  have hviol : ∀ i : Fin m, 0 < constraintViolation mEq (scaleConstraintsC γ C)
      (scaleConstraintsB γ b) x i ↔ 0 < constraintViolation mEq C b x i := fun i ↦ by
    rw [constraintViolation_scaleConstraints hγ]
    exact mul_pos_iff_of_pos_left (hγ i)
  have hcol0 : ∀ i : Fin m, colNorm2 (scaleConstraintsC γ C) i = 0 ↔ colNorm2 C i = 0 := fun i ↦ by
    rw [colNorm2_scaleConstraints hγ]
    exact mul_eq_zero.trans ⟨fun h ↦ h.resolve_left (hγ i).ne', fun h ↦ Or.inr h⟩
  have hslack : ∀ i : Fin m, 0 < constraintSlack (scaleConstraintsC γ C)
      (scaleConstraintsB γ b) x i ↔ 0 < constraintSlack C b x i := fun i ↦ by
    rw [constraintSlack_scaleConstraints]
    exact mul_pos_iff_of_pos_left (hγ i)
  have hV_eq : (Finset.univ.filter fun i : Fin m ↦
      0 < constraintViolation mEq (scaleConstraintsC γ C) (scaleConstraintsB γ b) x i) =
      (Finset.univ.filter fun i : Fin m ↦ 0 < constraintViolation mEq C b x i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hviol]
  have hZ_eq : ∀ V : Finset (Fin m),
      (V.filter fun i ↦ colNorm2 (scaleConstraintsC γ C) i = 0) =
      (V.filter fun i ↦ colNorm2 C i = 0) := fun V ↦ by
    ext i; simp only [Finset.mem_filter, hcol0]
  have hsc : scaledViolation mEq (scaleConstraintsC γ C) (scaleConstraintsB γ b) x =
      scaledViolation mEq C b x := funext (scaledViolation_scaleConstraints hγ)
  rw [selectEnteringConstraint, selectEnteringConstraint]
  dsimp only
  simp only [hV_eq, hZ_eq, hsc, hslack]

/-- Single-constraint choice invariance (`prop:scale`): scaling `(c_{i₀}, b_{i₀})` by `γ > 0`
leaves `selectEnteringConstraint` unchanged. -/
theorem selectEnteringConstraint_scaleSingleConstraint {mEq : ℕ} (i₀ : Fin m) {γ : ℝ}
    (hγ : 0 < γ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    selectEnteringConstraint mEq (scaleSingleConstraintC i₀ γ C)
      (scaleSingleConstraintB i₀ γ b) x = selectEnteringConstraint mEq C b x := by
  rw [scaleSingleConstraintC_def, scaleSingleConstraintB_def]
  refine selectEnteringConstraint_scaleConstraints (fun i ↦ ?_) x
  by_cases hi : i = i₀
  · subst hi; simpa using hγ
  · simp [hi]

/-- Outcome of one outer step or iterated run of Goldfarb–Idnani (`alg:gi`). -/
inductive GIOuterOutcome (n m : ℕ) where
  | step (k : ℕ) (hk : k ≤ n) (act : Fin k → Fin m)
      (J : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
      (x : Fin n → ℝ) (u : Fin k → ℝ) (tLast : ℝ)
  | optimal (k : ℕ) (act : Fin k → Fin m) (x : Fin n → ℝ) (u : Fin k → ℝ)
  | infeasible

/-- One outer iteration of `alg:gi`: checks feasibility via `selectEnteringConstraint`, and if
violated runs `giInnerLoop` starting from `uStar = 0`. -/
noncomputable def giOuterStep (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (k : ℕ) (hk : k ≤ n)
    (act : Fin k → Fin m) (J : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (x : Fin n → ℝ) (u : Fin k → ℝ) : GIOuterOutcome n m :=
  match selectEnteringConstraint mEq C b x with
  | none => GIOuterOutcome.optimal k act x u
  | some (iStar, reverse) =>
    match giInnerLoop mEq G a C b iStar reverse k hk act J R x u 0 with
    | GIInnerOutcome.fullStep k' hk' act' J' R' x' u' _ tLast =>
      GIOuterOutcome.step k' hk' act' J' R' x' u' tLast
    | GIInnerOutcome.infeasible _ => GIOuterOutcome.infeasible

/-- Correctness and strict ascent of a single outer iteration `giOuterStep`. -/
theorem giOuterStep_spec {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {k : ℕ} (hk : k ≤ n)
    {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    {x : Fin n → ℝ} {u : Fin k → ℝ}
    (hinv : IsGIInvariant hk G (C.submatrix id act) J R) (hR : IsUnit R)
    (hstate : IsDualActiveState mEq G a C b act x u) :
    match giOuterStep mEq G a C b k hk act J R x u with
    | GIOuterOutcome.step _ hk' act' J' R' x' u' tLast =>
      IsGIInvariant hk' G (C.submatrix id act') J' R' ∧ IsUnit R' ∧
        IsDualActiveState mEq G a C b act' x' u' ∧ tLast ≠ 0 ∧
        qpObjGI G a x < qpObjGI G a x' ∧
        dualObjGI G a b C (extendMultipliers act u) <
          dualObjGI G a b C (extendMultipliers act' u')
    | GIOuterOutcome.optimal _ act' x' u' =>
      IsDualActiveState mEq G a C b act' x' u' ∧
        IsKKTGI G a mEq C b x' (extendMultipliers act' u') ∧ IsOptimalGI G a mEq C b x'
    | GIOuterOutcome.infeasible => feasibleSetGI mEq C b = ∅ := by
  rw [giOuterStep]
  cases hsel : selectEnteringConstraint mEq C b x with
  | none =>
    dsimp only
    have hfeas := (selectEnteringConstraint_none_iff mEq C b x).mp hsel
    exact ⟨hstate, hstate.isKKTGI_of_isFeasibleGI hfeas,
      hstate.isOptimalGI_of_isFeasibleGI hinv.posDef hfeas⟩
  | some p =>
    dsimp only
    obtain ⟨_, hrev, hs_lt, _⟩ := selectEnteringConstraint_some_spec hsel
    cases hres : giInnerLoop mEq G a C b p.1 p.2 k hk act J R x u 0 with
    | fullStep k' hk' act' J' R' x' u' passes tLast =>
      dsimp only
      obtain ⟨hi1, hi2, _, hi4⟩ := giInnerLoop_fullStep_invariant hrev hk hinv hR hstate hs_lt.le
        hres
      obtain ⟨_, hasc, ht_ne⟩ := giInnerLoop_fullStep_ascent hrev hk hinv hR hstate hs_lt.le hres
      have ht0 := ht_ne hs_lt
      obtain ⟨hqp, hdual⟩ := hasc ht0
      exact ⟨hi1, hi2, hi4, ht0, hqp, hdual⟩
    | infeasible passes =>
      dsimp only
      exact giInnerLoop_infeasible_farkas hrev hk hinv hR hstate hs_lt hres

/-- Step-by-step execution trace of `giOuterStep` starting from an arbitrary valid state. -/
noncomputable def giTraceFrom (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (k₀ : ℕ) (hk₀ : k₀ ≤ n)
    (act₀ : Fin k₀ → Fin m) (J₀ : Matrix (Fin n) (Fin n) ℝ) (R₀ : Matrix (Fin k₀) (Fin k₀) ℝ)
    (x₀ : Fin n → ℝ) (u₀ : Fin k₀ → ℝ) : ℕ → GIOuterOutcome n m
  | 0 => GIOuterOutcome.step k₀ hk₀ act₀ J₀ R₀ x₀ u₀ 1
  | t + 1 =>
    match giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t with
    | GIOuterOutcome.step k hk act J R x u _ => giOuterStep mEq G a C b k hk act J R x u
    | GIOuterOutcome.optimal k act x u => GIOuterOutcome.optimal k act x u
    | GIOuterOutcome.infeasible => GIOuterOutcome.infeasible

/-- Warm-started Goldfarb–Idnani run evaluated at the `2^m` outer-iteration horizon
`Fintype.card (Finset (Fin m))`. -/
noncomputable def runGIFrom (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (k₀ : ℕ) (hk₀ : k₀ ≤ n)
    (act₀ : Fin k₀ → Fin m) (J₀ : Matrix (Fin n) (Fin n) ℝ) (R₀ : Matrix (Fin k₀) (Fin k₀) ℝ)
    (x₀ : Fin n → ℝ) (u₀ : Fin k₀ → ℝ) : GIOuterOutcome n m :=
  giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ (Fintype.card (Finset (Fin m)))

/-- Cold-start Goldfarb–Idnani dual active-set algorithm (`alg:gi`) starting from `k = 0`,
`J₀ = coldStartJ hG`, and `x_u = unconstrainedMinGI G a`. -/
noncomputable def runGI (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) : GIOuterOutcome n m :=
  runGIFrom mEq G a C b 0 (Nat.zero_le n) Fin.elim0 (coldStartJ hG) 0 (unconstrainedMinGI G a)
    Fin.elim0

private lemma giTraceFrom_invariant (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (k₀ : ℕ) (hk₀ : k₀ ≤ n)
    (act₀ : Fin k₀ → Fin m) (J₀ : Matrix (Fin n) (Fin n) ℝ) (R₀ : Matrix (Fin k₀) (Fin k₀) ℝ)
    (x₀ : Fin n → ℝ) (u₀ : Fin k₀ → ℝ)
    (hinv₀ : IsGIInvariant hk₀ G (C.submatrix id act₀) J₀ R₀) (hR₀ : IsUnit R₀)
    (hstate₀ : IsDualActiveState mEq G a C b act₀ x₀ u₀) :
    ∀ t : ℕ, match giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t with
      | GIOuterOutcome.step _ hk act J R x u _ =>
        IsGIInvariant hk G (C.submatrix id act) J R ∧ IsUnit R ∧
          IsDualActiveState mEq G a C b act x u
      | GIOuterOutcome.optimal _ act x u =>
        IsDualActiveState mEq G a C b act x u ∧
          IsKKTGI G a mEq C b x (extendMultipliers act u) ∧ IsOptimalGI G a mEq C b x
      | GIOuterOutcome.infeasible => feasibleSetGI mEq C b = ∅
  | 0 => ⟨hinv₀, hR₀, hstate₀⟩
  | t + 1 => by
    have ih := giTraceFrom_invariant mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ hinv₀ hR₀ hstate₀ t
    rw [giTraceFrom]
    cases htr : giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t with
    | step k hk act J R x u tLast =>
      rw [htr] at ih; dsimp only
      have hs := giOuterStep_spec hk ih.1 ih.2.1 ih.2.2
      cases hst : giOuterStep mEq G a C b k hk act J R x u with
      | step k' hk' act' J' R' x' u' tLast' =>
        rw [hst] at hs; exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
      | optimal k' act' x' u' => rw [hst] at hs; exact hs
      | infeasible => rw [hst] at hs; exact hs
    | optimal k act x u => rw [htr] at ih; dsimp only; exact ih
    | infeasible => rw [htr] at ih; dsimp only; exact ih

private lemma giTraceFrom_absorb (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (k₀ : ℕ) (hk₀ : k₀ ≤ n)
    (act₀ : Fin k₀ → Fin m) (J₀ : Matrix (Fin n) (Fin n) ℝ) (R₀ : Matrix (Fin k₀) (Fin k₀) ℝ)
    (x₀ : Fin n → ℝ) (u₀ : Fin k₀ → ℝ) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      (match giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t₁ with
        | GIOuterOutcome.step _ _ _ _ _ _ _ _ => False
        | _ => True) →
      giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t₂ =
        giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t₁ := by
  intro t₁ t₂ hle hnot
  induction hle with
  | refl => rfl
  | @step m' _ ih =>
    rw [giTraceFrom, ih]
    cases htr : giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t₁ with
    | step => rw [htr] at hnot; exact False.elim hnot
    | optimal => rfl
    | infeasible => rfl

private lemma giTraceFrom_step_obj_strictMono (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (k₀ : ℕ) (hk₀ : k₀ ≤ n)
    (act₀ : Fin k₀ → Fin m) (J₀ : Matrix (Fin n) (Fin n) ℝ) (R₀ : Matrix (Fin k₀) (Fin k₀) ℝ)
    (x₀ : Fin n → ℝ) (u₀ : Fin k₀ → ℝ)
    (hinv₀ : IsGIInvariant hk₀ G (C.submatrix id act₀) J₀ R₀) (hR₀ : IsUnit R₀)
    (hstate₀ : IsDualActiveState mEq G a C b act₀ x₀ u₀) :
    ∀ {t₁ t₂ : ℕ}, t₁ < t₂ →
      ∀ {k₁ hk₁ act₁ J₁ R₁ x₁ u₁ tl₁ k₂ hk₂ act₂ J₂ R₂ x₂ u₂ tl₂},
        giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t₁ =
          GIOuterOutcome.step k₁ hk₁ act₁ J₁ R₁ x₁ u₁ tl₁ →
        giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t₂ =
          GIOuterOutcome.step k₂ hk₂ act₂ J₂ R₂ x₂ u₂ tl₂ →
        qpObjGI G a x₁ < qpObjGI G a x₂ := by
  intro t₁ t₂ hlt
  induction hlt with
  | refl =>
    intro k₁ hk₁ act₁ J₁ R₁ x₁ u₁ tl₁ k₂ hk₂ act₂ J₂ R₂ x₂ u₂ tl₂ h1 h2
    have hinv1 := giTraceFrom_invariant mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ hinv₀ hR₀ hstate₀ t₁
    rw [h1] at hinv1
    have hs := giOuterStep_spec hk₁ hinv1.1 hinv1.2.1 hinv1.2.2
    rw [giTraceFrom, h1] at h2; dsimp only at h2; rw [h2] at hs; exact hs.2.2.2.2.1
  | @step m' hle ih =>
    intro k₁ hk₁ act₁ J₁ R₁ x₁ u₁ tl₁ k₂ hk₂ act₂ J₂ R₂ x₂ u₂ tl₂ h1 h2
    cases hm' : giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ m' with
    | step km hkm actm Jm Rm xm um tlm =>
      have h1m := ih h1 hm'
      have hinvm := giTraceFrom_invariant mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ hinv₀ hR₀
        hstate₀ m'
      rw [hm'] at hinvm
      have hs := giOuterStep_spec hkm hinvm.1 hinvm.2.1 hinvm.2.2
      rw [giTraceFrom, hm'] at h2; dsimp only at h2; rw [h2] at hs
      exact h1m.trans hs.2.2.2.2.1
    | optimal => rw [giTraceFrom, hm'] at h2; cases h2
    | infeasible => rw [giTraceFrom, hm'] at h2; cases h2

/-- **Proposition `prop:ascent` (warm-started finite termination in `≤ 2^m` outer iterations)**:
starting from any valid `(J₀, R₀, x₀, u₀)` satisfying `IsGIInvariant`, `IsUnit R₀`, and
`IsDualActiveState`, `runGIFrom` terminates within `Fintype.card (Finset (Fin m))` outer
iterations with either `.optimal` (producing `IsKKTGI` and `IsOptimalGI`) or `.infeasible`
(proving `feasibleSetGI mEq C b = ∅`). -/
theorem runGIFrom_terminates {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {k₀ : ℕ} (hk₀ : k₀ ≤ n)
    {act₀ : Fin k₀ → Fin m} {J₀ : Matrix (Fin n) (Fin n) ℝ} {R₀ : Matrix (Fin k₀) (Fin k₀) ℝ}
    {x₀ : Fin n → ℝ} {u₀ : Fin k₀ → ℝ}
    (hinv₀ : IsGIInvariant hk₀ G (C.submatrix id act₀) J₀ R₀) (hR₀ : IsUnit R₀)
    (hstate₀ : IsDualActiveState mEq G a C b act₀ x₀ u₀) :
    match runGIFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ with
    | GIOuterOutcome.step _ _ _ _ _ _ _ _ => False
    | GIOuterOutcome.optimal _ act x u =>
      IsDualActiveState mEq G a C b act x u ∧
        IsKKTGI G a mEq C b x (extendMultipliers act u) ∧ IsOptimalGI G a mEq C b x
    | GIOuterOutcome.infeasible => feasibleSetGI mEq C b = ∅ := by
  let N := Fintype.card (Finset (Fin m))
  have hinvN := giTraceFrom_invariant mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ hinv₀ hR₀ hstate₀ N
  cases hN : runGIFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ with
  | optimal k act x u =>
    change giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ N = _ at hN
    rw [hN] at hinvN; exact hinvN
  | infeasible =>
    change giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ N = _ at hN
    rw [hN] at hinvN; exact hinvN
  | step kN hkN actN JN RN xN uN tlN =>
    change giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ N = _ at hN
    let f : Fin (N + 1) → Finset (Fin m) := fun t ↦
      match giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t.1 with
      | GIOuterOutcome.step _ _ act _ _ _ _ _ => Finset.image act Finset.univ
      | _ => ∅
    have hcard : Fintype.card (Finset (Fin m)) < Fintype.card (Fin (N + 1)) := by
      simp [N]
    obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hall_step : ∀ t : Fin (N + 1), ∃ k hk act J R x u tl,
        giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t.1 =
          GIOuterOutcome.step k hk act J R x u tl := fun t ↦ by
      by_contra hnot
      have hnot' : match giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t.1 with
          | GIOuterOutcome.step _ _ _ _ _ _ _ _ => False
          | _ => True := by
        cases ht : giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t.1 with
        | step k hk act J R x u tl => exact hnot ⟨k, hk, act, J, R, x, u, tl, ht⟩
        | optimal => trivial
        | infeasible => trivial
      have hsame := giTraceFrom_absorb mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀
        (Nat.le_of_lt_succ t.isLt) hnot'
      rw [hN] at hsame; cases htr : giTraceFrom mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ t.1 <;>
        rw [htr] at hnot' hsame
      · exact hnot'
      · cases hsame
      · cases hsame
    obtain ⟨k₁, hk₁, act₁, J₁, R₁, x₁, u₁, tl₁, ht₁⟩ := hall_step t₁
    obtain ⟨k₂, hk₂, act₂, J₂, R₂, x₂, u₂, tl₂, ht₂⟩ := hall_step t₂
    have himg : Finset.image act₁ Finset.univ = Finset.image act₂ Finset.univ := by
      simpa [f, ht₁, ht₂] using heq
    have hi1 := giTraceFrom_invariant mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ hinv₀ hR₀ hstate₀ t₁.1
    have hi2 := giTraceFrom_invariant mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀ hinv₀ hR₀ hstate₀ t₂.1
    rw [ht₁] at hi1; rw [ht₂] at hi2
    have hobj_eq : qpObjGI G a x₁ = qpObjGI G a x₂ := qpObjGI_eq_of_image_eq hinv₀.posDef a
      (hi1.1.isUnit_R_iff_injective.mp hi1.2.1) (hi2.1.isUnit_R_iff_injective.mp hi2.2.1)
      himg hi1.2.2.subproblemSol hi2.2.2.subproblemSol
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact absurd hobj_eq (giTraceFrom_step_obj_strictMono mEq G a C b k₀ hk₀ act₀ J₀ R₀ x₀ u₀
        hinv₀ hR₀ hstate₀ hlt ht₁ ht₂).ne
    · exact absurd hobj_eq.symm (giTraceFrom_step_obj_strictMono mEq G a C b k₀ hk₀ act₀ J₀ R₀
        x₀ u₀ hinv₀ hR₀ hstate₀ hlt ht₂ ht₁).ne

/-- **Cold-start finite termination (`prop:ascent`, `alg:gi`)**: for any `G.PosDef`, `a`, `mEq`,
`C`, and `b`, `runGI` terminates in at most `2^m` outer iterations with either `.optimal`
(certifying `IsKKTGI` and `IsOptimalGI`) or `.infeasible` (proving `feasibleSetGI mEq C b = ∅`). -/
theorem runGI_terminates {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) :
    match runGI mEq G hG a C b with
    | GIOuterOutcome.step _ _ _ _ _ _ _ _ => False
    | GIOuterOutcome.optimal _ act x u =>
      IsDualActiveState mEq G a C b act x u ∧
        IsKKTGI G a mEq C b x (extendMultipliers act u) ∧ IsOptimalGI G a mEq C b x
    | GIOuterOutcome.infeasible => feasibleSetGI mEq C b = ∅ :=
  runGIFrom_terminates (Nat.zero_le n) (isGIInvariant_coldStart hG _ 0) (isUnit_of_subsingleton 0)
    (isDualActiveState_coldStart hG mEq a C b Fin.elim0 Fin.elim0)

/-- **Degeneracy characterization (`rem:degeneracy`)**: when `nStar ⬝ᵥ z ≠ 0`, a signed full step
`primalStepSigned sStar nStar z` equals zero iff `sStar = 0`, leaving `x` and `qpObjGI`
unchanged. -/
theorem primalStepSigned_eq_zero_iff (sStar : ℝ) {nStar z : Fin n → ℝ}
    (hnz : nStar ⬝ᵥ z ≠ 0) : primalStepSigned sStar nStar z = 0 ↔ sStar = 0 := by
  rw [primalStepSigned_def, div_eq_zero_iff, neg_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hnz, fun hs ↦ Or.inl hs⟩

/-- **Degeneracy witness (`rem:degeneracy`)**: on a `Fin 2` QP where two inequality constraints
intersect at the same active vertex `(1, 0)`, entering constraint `1` has zero slack `s₁ = 0` and
nonzero direction `z = (0, 1)`, so the full step has length `t₂ = 0`, adds constraint `1` to the
working set (`k = 1 → 2`), and leaves both `x` and `qpObjGI G a x` unchanged. -/
theorem remDegeneracy_zero_step_witness :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (b : Fin 2 → ℝ) (act : Fin 1 → Fin 2) (J : Matrix (Fin 2) (Fin 2) ℝ)
      (R : Matrix (Fin 1) (Fin 1) ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      G.PosDef ∧ IsGIInvariant (Nat.le_succ 1) G (C.submatrix id act) J R ∧ IsUnit R ∧
        IsDualActiveState 0 G a C b act x u ∧ constraintSlack C b x 1 = 0 ∧
        let nStar : Fin 2 → ℝ := fun r ↦ C r 1
        let z := giVecZ (Nat.le_succ 1) J nStar
        let t := primalStepSigned (constraintSlack C b x 1) nStar z
        z ≠ 0 ∧ t = 0 ∧ affinePathX x z t = x ∧
          qpObjGI G a (affinePathX x z t) = qpObjGI G a x := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let a : Fin 2 → ℝ := 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := ![1, 0]
  let act : Fin 1 → Fin 2 := ![0]
  let J : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x : Fin 2 → ℝ := ![1, 0]
  let u : Fin 1 → ℝ := ![1]
  have hinv : IsGIInvariant (Nat.le_succ 1) G (C.submatrix id act) J R := by
    rw [isGIInvariant_def]; refine ⟨by simp [G, J], Matrix.blockTriangular_one, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      simp [J, C, act, R, splitJ1_def, Matrix.mul_apply, Matrix.one_apply]
    · ext i j; fin_cases i; fin_cases j
      simp [J, C, act, splitJ2_def, Matrix.mul_apply, Matrix.one_apply]
  have hstate : IsDualActiveState 0 G a C b act x u := by
    rw [isDualActiveState_iff, isSubproblemSol_iff]
    refine ⟨⟨?_, ?_⟩, fun p _ ↦ by fin_cases p; simp [u]⟩
    · ext i; fin_cases i; simp [C, act, x, b, mulVec, dotProduct, Matrix.one_apply]
    · ext i; fin_cases i <;> simp [G, x, a, C, act, u, mulVec, dotProduct, Matrix.one_apply]
  have hs1 : constraintSlack C b x 1 = 0 := by
    norm_num [constraintSlack_def, C, b, x, mulVec, dotProduct, Matrix.one_apply]
  let nStar : Fin 2 → ℝ := fun r ↦ C r 1
  let z := giVecZ (Nat.le_succ 1) J nStar
  have hz_eq : z = ![0, 1] := by
    ext i; fin_cases i <;>
      simp [z, giVecZ_def, giVecD2_def, splitJ2_def, J, nStar, C, mulVec, dotProduct,
        Matrix.mul_apply, Matrix.one_apply]
  have ht : primalStepSigned (constraintSlack C b x 1) nStar z = 0 := by
    rw [primalStepSigned_def, hs1, neg_zero, zero_div]
  refine ⟨G, a, C, b, act, J, R, x, u, Matrix.PosDef.one, hinv, isUnit_one, hstate, hs1,
    fun hz0 ↦ ?_, ht, ?_, ?_⟩
  · have hz0' : z = 0 := hz0
    simpa [hz_eq] using congrFun hz0' 1
  · change affinePathX x z (primalStepSigned (constraintSlack C b x 1) nStar z) = x
    simp [ht]
  · change qpObjGI G a (affinePathX x z (primalStepSigned (constraintSlack C b x 1) nStar z)) =
      qpObjGI G a x
    simp [ht]

end OuterLoop

end Papers.arxiv_2608_30933
