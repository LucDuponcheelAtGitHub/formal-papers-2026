module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00499.FPCSifp

/-!
# Numerical Tuple Arithmetic and Group-Order Membership

Core logical machinery for Sections 4–5 of Anatole Dahan, *Subgroup Accessibility in Group Order
Logic* (`arXiv:2609.00499`):
1. Numerical domain and base-`(|A| + 1)` tuple arithmetic (`prelim.tex:28-30`).
2. Group-order membership test (`memClosureOrdF`, `SubgroupComputation.tex:127`).
-/

public section

namespace Papers.arxiv_2609_00499

universe u v

/-! ### Numerical Domain & Base-`(|A| + 1)` Tuple Arithmetic (`prelim.tex:28-30`) -/

section Arithmetic
variable {sig : TypedRelSig.{v}} {Δ : List (List VarSort)}

/-- `FO` formula over `[.numb]` asserting that the numerical variable equals `1`. -/
def oneNumbFormula : FPOrdFormula sig Δ [.numb] :=
  .and (.not zeroNumb) (.all .numb (.imp (ltNumb (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))
    (weakenRightFormula [.numb] [.numb] zeroNumb)))

lemma oneNumbFormula_isFO : IsFO (oneNumbFormula (sig := sig) (Δ := Δ)) :=
  and_isFO (not_isFO zeroNumb_isFO) (all_isFO (imp_isFO (ltNumb_isFO (var_isFrag _)
    (var_isFrag _)) (weakenRightFormula_isFO _ _ zeroNumb_isFO)))

lemma evalFormula_oneNumbFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (v : Tuple A [.numb]) :
    evalFormula A I (oneNumbFormula (sig := sig)) v ↔ (numbFin (v ⟨0, by decide⟩)).val = 1 := by
  simp only [oneNumbFormula, evalFormula_and, evalFormula_not, evalFormula_zeroNumb,
    evalFormula_all, evalFormula_imp, evalFormula_ltNumb, evalTerm_var]
  have hw : ∀ y : SortVal A .numb, evalFormula A I
      (weakenRightFormula (sig := sig) [.numb] [.numb] zeroNumb) (consTuple y v) ↔
      (numbFin y).val = 0 := fun y ↦ by
    have hv : consTuple y v = appendTuple (consTuple y nilTuple) v := by
      ext ⟨i, hi⟩; cases i <;> rfl
    rw [hv, evalFormula_weakenRightFormula, evalFormula_zeroNumb]; rfl
  constructor
  · rintro ⟨hne, hall⟩; have hlt := (numbFin (v ⟨0, by decide⟩)).isLt; by_contra h1
    have hge : 2 ≤ (numbFin (v ⟨0, by decide⟩)).val := by omega
    have h0 := (hw (mkNumb ⟨1, by omega⟩)).mp (hall _ (by
      simp only [consTuple_mk_zero, consTuple_mk_succ, numbFin_mkNumb]; omega))
    simp at h0
  · intro h1
    refine ⟨by omega, fun y hy ↦ (hw y).mpr ?_⟩
    simp only [consTuple_mk_zero, consTuple_mk_succ, h1] at hy
    omega

/-- `FO` formula over `[.numb]` asserting that the numerical variable equals `|A|`. -/
def maxNumbFormula : FPOrdFormula sig Δ [.numb] :=
  .all .numb (.leNumb (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))

lemma maxNumbFormula_isFO : IsFO (maxNumbFormula (sig := sig) (Δ := Δ)) :=
  all_isFO (leNumb_isFO (var_isFrag _) (var_isFrag _))

lemma evalFormula_maxNumbFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (v : Tuple A [.numb]) :
    evalFormula A I (maxNumbFormula (sig := sig)) v ↔
      (numbFin (v ⟨0, by decide⟩)).val = Fintype.card A := by
  simp only [maxNumbFormula, evalFormula_all, evalFormula_leNumb, evalTerm_var]
  refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
  · have hmax := h (mkNumb ⟨Fintype.card A, Nat.lt_succ_self _⟩)
    have hlt := (numbFin (v ⟨0, by decide⟩)).isLt
    simp only [consTuple_mk_zero, consTuple_mk_succ, numbFin_mkNumb] at hmax; omega
  · simp only [consTuple_mk_zero, consTuple_mk_succ, h]
    exact Nat.le_of_lt_succ (numbFin y).isLt

/-- `FO` formula over `List.replicate k .numb` asserting `numbTupleVal μ = 0`. -/
def tupleZeroFormula (k : ℕ) : FPOrdFormula sig Δ (List.replicate k .numb) :=
  conjList (List.ofFn fun i : Fin k ↦ atNumbIdx zeroNumb ⟨i.val, by simp⟩ (by simp))

lemma tupleZeroFormula_isFO (k : ℕ) : IsFO (tupleZeroFormula (sig := sig) (Δ := Δ) k) :=
  conjList_isFO fun _ h ↦ by
    rcases List.mem_ofFn.mp h with ⟨_, rfl⟩; exact mapVarFormula_isFO _ _ zeroNumb_isFO

lemma evalFormula_tupleZeroFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (μ : Tuple A (List.replicate k .numb)) :
    evalFormula A I (tupleZeroFormula (sig := sig) k) μ ↔ numbTupleVal μ = 0 := by
  simp only [tupleZeroFormula, evalFormula_conjList, List.mem_ofFn, forall_exists_index]
  rw [numbTupleVal_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ Fin.ext (by
      have hi := h _ i rfl; rwa [evalFormula_atNumbIdx, evalFormula_zeroNumb] at hi), ?_⟩
  rintro h _ i rfl
  rw [evalFormula_atNumbIdx, evalFormula_zeroNumb]
  have hi := congrArg Fin.val (congrFun h i)
  change (numbFin (cast _ (μ ⟨i.val, _⟩))).val = 0 at hi; exact hi

/-- `FO` formula over `List.replicate k .numb ++ List.replicate k .numb` asserting `μ = ν`. -/
def tupleEqFormula (k : ℕ) :
    FPOrdFormula sig Δ (List.replicate k .numb ++ List.replicate k .numb) :=
  let hmem : ∀ x ∈ List.replicate k VarSort.numb ++ List.replicate k VarSort.numb,
      x = VarSort.numb := by simp
  conjList (List.ofFn fun i : Fin k ↦ .eq
    (numbVar ⟨i.val, by simp only [List.length_append, List.length_replicate]; omega⟩
      (getElem_all_numb hmem _))
    (numbVar ⟨k + i.val, by simp only [List.length_append, List.length_replicate]; omega⟩
      (getElem_all_numb hmem _)))

lemma tupleEqFormula_isFO (k : ℕ) : IsFO (tupleEqFormula (sig := sig) (Δ := Δ) k) :=
  conjList_isFO fun _ h ↦ by
    rcases List.mem_ofFn.mp h with ⟨_, rfl⟩; exact eq_isFO (varAt_isFrag _ _) (varAt_isFrag _ _)

lemma evalFormula_tupleEqFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (μ ν : Tuple A (List.replicate k .numb)) :
    evalFormula A I (tupleEqFormula (sig := sig) k) (appendTuple μ ν) ↔ μ = ν := by
  simp only [tupleEqFormula, evalFormula_conjList, List.mem_ofFn, forall_exists_index]
  have hmem : ∀ x ∈ List.replicate k VarSort.numb ++ List.replicate k VarSort.numb,
      x = VarSort.numb := by simp
  have hl : ∀ (x y : Tuple A (List.replicate k .numb)) (i : Fin k) h1 h2,
      evalTerm A I (numbVar (sig := sig) ⟨i.val, h1⟩ h2) (appendTuple x y) =
        cast (congrArg (SortVal A) (by simp)) (x ⟨i.val, by simp⟩) := fun x y i _ _ ↦
    evalTerm_varAt_heq A I _ _ _ ((appendTuple_get_left_heq x y rfl).trans (cast_heq _ _).symm)
  have hr : ∀ (x y : Tuple A (List.replicate k .numb)) (i : Fin k) h1 h2,
      evalTerm A I (numbVar (sig := sig) ⟨k + i.val, h1⟩ h2) (appendTuple x y) =
        cast (congrArg (SortVal A) (by simp)) (y ⟨i.val, by simp⟩) := fun x y i _ _ ↦
    evalTerm_varAt_heq A I _ _ _ ((appendTuple_get_right_heq x y
      (j := ⟨i.val, by simp⟩) (by simp)).trans (cast_heq _ _).symm)
  refine ⟨fun h ↦ funext fun idx ↦ by
      have hi : idx.val < k := by simpa using idx.isLt
      have hq := h _ ⟨idx.val, hi⟩ rfl
      rw [evalFormula_eq, hl _ _ ⟨idx.val, hi⟩, hr _ _ ⟨idx.val, hi⟩] at hq
      simpa [cast_cast] using
        congrArg (cast (congrArg (SortVal A) (by simp : (List.replicate k VarSort.numb)[idx.val]'_ =
          VarSort.numb)).symm) hq, ?_⟩
  rintro h _ i rfl
  subst h; rw [evalFormula_eq, hl _ _ i, hr _ _ i]

/-- `FO` formula over `List.replicate k .numb ++ List.replicate k .numb` asserting
`numbTupleVal μ < numbTupleVal ν`. -/
def tupleLexLtFormula (k : ℕ) :
    FPOrdFormula sig Δ (List.replicate k .numb ++ List.replicate k .numb) :=
  let hmem : ∀ x ∈ List.replicate k VarSort.numb ++ List.replicate k VarSort.numb,
      x = VarSort.numb := by simp
  disjList (List.ofFn fun i : Fin k ↦ .and
    (conjList (List.ofFn fun j : Fin i.val ↦ .eq
      (numbVar ⟨j.val, by
          have := i.isLt; have := j.isLt
          simp only [List.length_append, List.length_replicate]; omega⟩
        (getElem_all_numb hmem _))
      (numbVar ⟨k + j.val, by
          have := i.isLt; have := j.isLt
          simp only [List.length_append, List.length_replicate]; omega⟩
        (getElem_all_numb hmem _))))
    (ltNumb
      (numbVar ⟨i.val, by simp only [List.length_append, List.length_replicate]; omega⟩
        (getElem_all_numb hmem _))
      (numbVar ⟨k + i.val, by simp only [List.length_append, List.length_replicate]; omega⟩
        (getElem_all_numb hmem _))))

lemma tupleLexLtFormula_isFO (k : ℕ) : IsFO (tupleLexLtFormula (sig := sig) (Δ := Δ) k) :=
  disjList_isFO fun _ h ↦ by
    rcases List.mem_ofFn.mp h with ⟨_, rfl⟩
    exact and_isFO (conjList_isFO fun _ h' ↦ by
      rcases List.mem_ofFn.mp h' with ⟨_, rfl⟩; exact eq_isFO (varAt_isFrag _ _) (varAt_isFrag _ _))
      (ltNumb_isFO (varAt_isFrag _ _) (varAt_isFrag _ _))

lemma evalFormula_tupleLexLtFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (μ ν : Tuple A (List.replicate k .numb)) :
    evalFormula A I (tupleLexLtFormula (sig := sig) k) (appendTuple μ ν) ↔
      numbTupleVal μ < numbTupleVal ν := by
  let a := tupleReplicateNumbEquiv A k μ; let b := tupleReplicateNumbEquiv A k ν
  have hlex : TupleLexLt a b ↔ numbTupleVal μ < numbTupleVal ν := by
    refine ⟨tupleVal_strictMono_lex (Fintype.card A), fun hlt ↦ ?_⟩
    rcases tupleLexLt_trichotomy (Fintype.card A) a b with h | heq | hgt
    · exact h
    · exact absurd hlt (by rw [numbTupleVal_congr_equiv heq]; exact lt_irrefl _)
    · exact absurd (lt_trans hlt (tupleVal_strictMono_lex (Fintype.card A) hgt)) (lt_irrefl _)
  rw [← hlex]
  have hl : ∀ (j : Fin k) h1 h2,
      evalTerm A I (numbVar (sig := sig) ⟨j.val, h1⟩ h2) (appendTuple μ ν) =
        cast (congrArg (SortVal A) (by simp)) (μ ⟨j.val, by simp⟩) := fun j _ _ ↦
    evalTerm_varAt_heq A I _ _ _ ((appendTuple_get_left_heq μ ν rfl).trans (cast_heq _ _).symm)
  have hr : ∀ (j : Fin k) h1 h2,
      evalTerm A I (numbVar (sig := sig) ⟨k + j.val, h1⟩ h2) (appendTuple μ ν) =
        cast (congrArg (SortVal A) (by simp)) (ν ⟨j.val, by simp⟩) := fun j _ _ ↦
    evalTerm_varAt_heq A I _ _ _ ((appendTuple_get_right_heq μ ν
      (j := ⟨j.val, by simp⟩) (by simp)).trans (cast_heq _ _).symm)
  have hfn : ∀ (x : Tuple A (List.replicate k .numb)) (j : Fin k),
      numbFin (cast (congrArg (SortVal A) (by simp)) (x ⟨j.val, by simp⟩)) =
        tupleReplicateNumbEquiv A k x j := fun x j ↦ numbFin_heq_replicate x j (cast_heq _ _).symm
  simp only [tupleLexLtFormula, evalFormula_disjList, List.mem_ofFn]; constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩; rw [evalFormula_and, evalFormula_conjList, evalFormula_ltNumb] at h
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · dsimp only [a, b]
      have heq := h.1 _ (List.mem_ofFn.mpr ⟨⟨j.val, hj⟩, rfl⟩)
      rw [evalFormula_eq, hl j, hr j] at heq; rw [← hfn μ j, ← hfn ν j, heq]
    · dsimp only [a, b]
      rw [hl i, hr i] at h; rw [← hfn μ i, ← hfn ν i]; exact h.2
  · rintro ⟨i, hj, hi⟩; refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [evalFormula_and, evalFormula_conjList, evalFormula_ltNumb]
    refine ⟨fun _ h' ↦ ?_, by rw [hl i, hr i]; rwa [hfn μ i, hfn ν i]⟩
    rcases List.mem_ofFn.mp h' with ⟨j, rfl⟩
    rw [evalFormula_eq, hl ⟨j.val, by omega⟩, hr ⟨j.val, by omega⟩]
    apply numbFin_injective; rw [hfn μ ⟨j.val, by omega⟩, hfn ν ⟨j.val, by omega⟩]
    exact hj ⟨j.val, by omega⟩ j.isLt

/-- `FO` formula asserting `numbTupleVal μ ≤ numbTupleVal ν`. -/
def tupleLeFormula (k : ℕ) :
    FPOrdFormula sig Δ (List.replicate k .numb ++ List.replicate k .numb) :=
  .or (tupleLexLtFormula k) (tupleEqFormula k)

lemma tupleLeFormula_isFO (k : ℕ) : IsFO (tupleLeFormula (sig := sig) (Δ := Δ) k) :=
  or_isFO (tupleLexLtFormula_isFO k) (tupleEqFormula_isFO k)

lemma evalFormula_tupleLeFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (μ ν : Tuple A (List.replicate k .numb)) :
    evalFormula A I (tupleLeFormula (sig := sig) k) (appendTuple μ ν) ↔
      numbTupleVal μ ≤ numbTupleVal ν := by
  rw [tupleLeFormula, evalFormula_or, evalFormula_tupleLexLtFormula, evalFormula_tupleEqFormula]
  exact ⟨fun h ↦ h.elim Nat.le_of_lt (fun heq ↦ heq ▸ le_rfl),
    fun h ↦ (lt_or_eq_of_le h).imp id (fun heq ↦ numbTupleVal_injective heq)⟩

/-- `FO` formula asserting `numbTupleVal μ + 1 = numbTupleVal ν`. -/
def tupleIsSuccFormula (k : ℕ) :
    FPOrdFormula sig Δ (List.replicate k .numb ++ List.replicate k .numb) :=
  let wk : List VarSort := List.replicate k .numb
  let hmem : ∀ x ∈ wk ++ (wk ++ wk), x = .numb := by simp [wk]
  .and (tupleLexLtFormula k) (.not (exTuple wk (.and
    (placeReplicate2 (Γ := wk ++ (wk ++ wk)) (tupleLexLtFormula k) k 0
      (by simp only [wk, List.length_append, List.length_replicate]; omega)
      (by simp only [wk, List.length_append, List.length_replicate]; omega)
      (fun _ ↦ hmem _ (List.getElem_mem _)) (fun _ ↦ hmem _ (List.getElem_mem _)))
    (placeReplicate2 (Γ := wk ++ (wk ++ wk)) (tupleLexLtFormula k) 0 (2 * k)
      (by simp only [wk, List.length_append, List.length_replicate]; omega)
      (by simp only [wk, List.length_append, List.length_replicate]; omega)
      (fun _ ↦ hmem _ (List.getElem_mem _)) (fun _ ↦ hmem _ (List.getElem_mem _))))))

lemma tupleIsSuccFormula_isFO (k : ℕ) : IsFO (tupleIsSuccFormula (sig := sig) (Δ := Δ) k) :=
  and_isFO (tupleLexLtFormula_isFO k) (not_isFO (exTuple_isFO (and_isFO
    (placeReplicate2_isFrag _ _ _ _ _ _ (tupleLexLtFormula_isFO k))
    (placeReplicate2_isFrag _ _ _ _ _ _ (tupleLexLtFormula_isFO k)))))

lemma evalFormula_tupleIsSuccFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (μ ν : Tuple A (List.replicate k .numb)) :
    evalFormula A I (tupleIsSuccFormula (sig := sig) k) (appendTuple μ ν) ↔
      numbTupleVal μ + 1 = numbTupleVal ν := by
  simp only [tupleIsSuccFormula, evalFormula_and, evalFormula_not, evalFormula_exTuple,
    evalFormula_tupleLexLtFormula]
  have hp : ∀ (ρ : Tuple A (List.replicate k .numb)) {h₁ h₂ hs₁ hs₂}, evalFormula A I
      (placeReplicate2 (tupleLexLtFormula (sig := sig) k) k 0 h₁ h₂ hs₁ hs₂)
        (appendTuple ρ (appendTuple μ ν)) ↔
      numbTupleVal μ < numbTupleVal ρ := fun ρ ↦
    (evalFormula_placeReplicate2 I _ k 0 _ _ _ _ _ μ ρ (fun i ↦ heq_b1 ρ μ ν (by simp))
      (fun i ↦ appendTuple_get_left_heq ρ _ (Nat.zero_add i.val))).trans
        (evalFormula_tupleLexLtFormula A I k μ ρ)
  have hq : ∀ (ρ : Tuple A (List.replicate k .numb)) {h₁ h₂ hs₁ hs₂}, evalFormula A I
      (placeReplicate2 (tupleLexLtFormula (sig := sig) k) 0 (2 * k) h₁ h₂ hs₁ hs₂)
        (appendTuple ρ (appendTuple μ ν)) ↔ numbTupleVal ρ < numbTupleVal ν := fun ρ ↦
    (evalFormula_placeReplicate2 I _ 0 (2 * k) _ _ _ _ _ ρ ν
      (fun i ↦ appendTuple_get_left_heq ρ _ (Nat.zero_add i.val))
      (fun i ↦ heq_tail2 ρ μ ν (by simp; omega))).trans (evalFormula_tupleLexLtFormula A I k ρ ν)
  constructor
  · rintro ⟨hlt, hno⟩; by_contra hne
    have hlt2 : numbTupleVal μ + 1 < numbTupleVal ν := by omega
    have hm : numbTupleVal μ + 1 < (Fintype.card A + 1) ^ k := hlt2.trans (numbTupleVal_lt ν)
    exact hno ⟨natToNumbTuple A k (numbTupleVal μ + 1),
      by rw [hp, numbTupleVal_natToNumbTuple hm]; omega,
      by rw [hq, numbTupleVal_natToNumbTuple hm]; exact hlt2⟩
  · intro heq; exact ⟨by omega, fun ⟨ρ, h1, h2⟩ ↦ by rw [hp] at h1; rw [hq] at h2; omega⟩

/-- `FO` formula asserting `numbTupleVal ν + 1 = numbTupleVal μ`. -/
def tupleIsPredFormula (k : ℕ) :
    FPOrdFormula sig Δ (List.replicate k .numb ++ List.replicate k .numb) :=
  let hmem : ∀ x ∈ List.replicate k VarSort.numb ++ List.replicate k VarSort.numb,
      x = VarSort.numb := by simp
  placeReplicate2 (Γ := List.replicate k VarSort.numb ++ List.replicate k VarSort.numb)
    (tupleIsSuccFormula k) k 0
    (by simp only [List.length_append, List.length_replicate]; omega)
    (by simp only [List.length_append, List.length_replicate]; omega)
    (fun _ ↦ hmem _ (List.getElem_mem _)) (fun _ ↦ hmem _ (List.getElem_mem _))

lemma tupleIsPredFormula_isFO (k : ℕ) : IsFO (tupleIsPredFormula (sig := sig) (Δ := Δ) k) := by
  unfold tupleIsPredFormula
  exact placeReplicate2_isFrag _ _ _ _ _ _ (tupleIsSuccFormula_isFO k)

lemma evalFormula_tupleIsPredFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (μ ν : Tuple A (List.replicate k .numb)) :
    evalFormula A I (tupleIsPredFormula (sig := sig) k) (appendTuple μ ν) ↔
      numbTupleVal ν + 1 = numbTupleVal μ := by
  unfold tupleIsPredFormula
  exact (evalFormula_placeReplicate2 I _ k 0 _ _ _ _ _ ν μ
    (fun i ↦ appendTuple_get_right_heq μ ν (by simp))
    (fun i ↦ appendTuple_get_left_heq μ ν (Nat.zero_add i.val))).trans
      (evalFormula_tupleIsSuccFormula A I k ν μ)

/-- `FO` formula over `List.replicate k .numb` asserting `numbTupleVal μ = 1`. -/
def tupleOneFormula (k : ℕ) : FPOrdFormula sig Δ (List.replicate k .numb) :=
  exTuple (List.replicate k .numb)
    (.and (weakenRightFormula _ _ (tupleZeroFormula k)) (tupleIsSuccFormula k))

lemma tupleOneFormula_isFO (k : ℕ) : IsFO (tupleOneFormula (sig := sig) (Δ := Δ) k) :=
  exTuple_isFO (and_isFO (weakenRightFormula_isFO _ _ (tupleZeroFormula_isFO k))
    (tupleIsSuccFormula_isFO k))

lemma evalFormula_tupleOneFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (μ : Tuple A (List.replicate k .numb)) :
    evalFormula A I (tupleOneFormula (sig := sig) k) μ ↔ numbTupleVal μ = 1 := by
  simp only [tupleOneFormula, evalFormula_exTuple, evalFormula_and, evalFormula_weakenRightFormula,
    evalFormula_tupleZeroFormula, evalFormula_tupleIsSuccFormula]
  exact ⟨fun ⟨z, hz, hs⟩ ↦ by omega, fun h ↦ ⟨natToNumbTuple A k 0,
    numbTupleVal_natToNumbTuple (pow_pos (Nat.succ_pos _) _), by
      rw [numbTupleVal_natToNumbTuple (pow_pos (Nat.succ_pos _) _), zero_add]; exact h.symm⟩⟩

/-- Three concatenated `k`-tuples of numerical variables. -/
abbrev wk3 (k : ℕ) : List VarSort :=
  List.replicate k .numb ++ (List.replicate k .numb ++ List.replicate k .numb)

private lemma card_tuple_wk3_ge (A : Type u) [Fintype A] (k : ℕ) :
    (Fintype.card A + 1) ^ k ≤ Fintype.card (Tuple A (wk3 k)) := by
  let wk := List.replicate k VarSort.numb
  have hc1 := Fintype.card_congr (tupleAppendEquiv A wk (wk ++ wk))
  have hc2 := Fintype.card_congr (tupleAppendEquiv A wk wk)
  simp only [Fintype.card_prod, card_tuple_replicate_numb, wk] at hc1 hc2
  have hcpos : 0 < (Fintype.card A + 1) ^ k := pow_pos (Nat.succ_pos _) k
  rw [hc1, hc2]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hcpos hcpos)

private def wk3StepRec (k : ℕ)
    (tail : FPOrdFormula sig (wk3 k :: Δ)
      (List.replicate k .numb ++ (List.replicate k .numb ++ (wk3 k ++ wk3 k)))) :
    FPOrdFormula sig (wk3 k :: Δ) (wk3 k ++ wk3 k) :=
  let wk : List VarSort := List.replicate k .numb
  let W : List VarSort := wk3 k
  let Γ4 : List VarSort := wk ++ (wk ++ (W ++ W))
  let hm4 : ∀ x ∈ Γ4, x = .numb := by simp [Γ4, W, wk3, wk]
  let hW : ∀ x ∈ W, x = .numb := by simp [W, wk3]
  exTuple wk (exTuple wk (.and
    (.predVar ⟨0, Nat.succ_pos _⟩ (fun i ↦
      varAt (pairIdx (w₁ := wk) (w₂ := wk ++ wk) (Γ := Γ4)
        (repIdx (k := k) (Γ := Γ4) (2 * k)
          (by simp only [Γ4, W, wk3, wk, List.length_append, List.length_replicate]; omega))
        (pairIdx (w₁ := wk) (w₂ := wk) (Γ := Γ4)
          (repIdx (k := k) (Γ := Γ4) k
            (by simp only [Γ4, W, wk3, wk, List.length_append, List.length_replicate]; omega))
          (repIdx (k := k) (Γ := Γ4) 0
            (by simp only [Γ4, W, wk3, wk, List.length_append, List.length_replicate]; omega))) i)
        ((getElem_all_numb hm4 _).trans (getElem_all_numb hW i).symm)))
    (.and (placeReplicate2 (Γ := Γ4) (tupleIsSuccFormula k) k (3 * k)
      (by simp only [Γ4, W, wk3, wk, List.length_append, List.length_replicate]; omega)
      (by simp only [Γ4, W, wk3, wk, List.length_append, List.length_replicate]; omega)
      (fun _ ↦ hm4 _ (List.getElem_mem _))
      (fun _ ↦ hm4 _ (List.getElem_mem _))) tail)))

private def wk3Ifp (k : ℕ) (base : FPOrdFormula sig (wk3 k :: Δ) (wk3 k ++ wk3 k))
    (tail : FPOrdFormula sig (wk3 k :: Δ)
      (List.replicate k .numb ++ (List.replicate k .numb ++ (wk3 k ++ wk3 k)))) :
    FPOrdFormula sig Δ (wk3 k) :=
  .ifp (wk3 k) (.or base (wk3StepRec k tail)) (fun i ↦ .var i)

private lemma wk3Ifp_isFP {k : ℕ} {base : FPOrdFormula sig (wk3 k :: Δ) (wk3 k ++ wk3 k)}
    {tail : FPOrdFormula sig (wk3 k :: Δ)
      (List.replicate k .numb ++ (List.replicate k .numb ++ (wk3 k ++ wk3 k)))}
    (hb : IsFP base) (ht : IsFP tail) : IsFP (wk3Ifp k base tail) :=
  ifp_isFP (or_isFP hb (exTuple_isFP (exTuple_isFP (and_isFP (predVar_isFO _ fun _ ↦
    varAt_isFrag _ _).toIsFP (and_isFP
      (placeReplicate2_isFrag _ _ _ _ _ _ (tupleIsSuccFormula_isFO k).toIsFP)
      ht))))) (fun _ ↦ var_isFrag _)

private lemma evalFormula_wk3Ifp (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (base : FPOrdFormula sig (wk3 k :: Δ) (wk3 k ++ wk3 k))
    (tail : FPOrdFormula sig (wk3 k :: Δ)
      (List.replicate k .numb ++ (List.replicate k .numb ++ (wk3 k ++ wk3 k))))
    (R T : ℕ → ℕ → ℕ → Prop)
    (hbase : ∀ (X : Tuple A (wk3 k) → Prop) (μ' ν' ρ' : Tuple A (List.replicate k .numb))
        (v : Tuple A (wk3 k)),
      evalFormula A (PredAssign.cons X I) base
          (appendTuple (appendTuple μ' (appendTuple ν' ρ')) v) ↔
        numbTupleVal ν' = 0 ∧ R (numbTupleVal μ') (numbTupleVal ν') (numbTupleVal ρ'))
    (htail : ∀ (X : Tuple A (wk3 k) → Prop) (ρ'' ν'' μ' ν' ρ' : Tuple A (List.replicate k .numb))
        (v : Tuple A (wk3 k)),
      evalFormula A (PredAssign.cons X I) tail (appendTuple ρ'' (appendTuple ν''
          (appendTuple (appendTuple μ' (appendTuple ν' ρ')) v))) ↔
        T (numbTupleVal ρ'') (numbTupleVal μ') (numbTupleVal ρ'))
    (hstep : ∀ a m c, c < (Fintype.card A + 1) ^ k →
      (R a (m + 1) c ↔ ∃ c', c' < (Fintype.card A + 1) ^ k ∧ R a m c' ∧ T c' a c))
    (μ ν ρ : Tuple A (List.replicate k .numb)) :
    evalFormula A I (wk3Ifp k base tail) (appendTuple μ (appendTuple ν ρ)) ↔
      R (numbTupleVal μ) (numbTupleVal ν) (numbTupleVal ρ) := by
  let wk : List VarSort := List.replicate k .numb
  let v := appendTuple μ (appendTuple ν ρ)
  rw [wk3Ifp, evalFormula_ifp]
  have hts : (fun i ↦ evalTerm A I (FPOrdTerm.var (sig := sig) i) v) = v := rfl
  rw [hts]
  let F := fun (X : Tuple A (wk3 k) → Prop) (a : Tuple A (wk3 k)) ↦
    evalFormula A (PredAssign.cons X I) (.or base (wk3StepRec k tail)) (appendTuple a v)
  have hiter : ∀ (t : ℕ) (μ' ν' ρ' : Tuple A wk),
      ifpIter F t (appendTuple μ' (appendTuple ν' ρ')) ↔
      numbTupleVal ν' < t ∧ R (numbTupleVal μ') (numbTupleVal ν') (numbTupleVal ρ') := by
    intro t; induction t with
    | zero => intro _ _ _; simp
    | succ t ih =>
      intro μ' ν' ρ'; rw [ifpIter_succ]
      have hF_or : F (ifpIter F t) (appendTuple μ' (appendTuple ν' ρ')) ↔
          evalFormula A (PredAssign.cons (ifpIter F t) I) base
            (appendTuple (appendTuple μ' (appendTuple ν' ρ')) v) ∨
          evalFormula A (PredAssign.cons (ifpIter F t) I) (wk3StepRec k tail)
            (appendTuple (appendTuple μ' (appendTuple ν' ρ')) v) :=
        evalFormula_or A (PredAssign.cons (ifpIter F t) I) base (wk3StepRec k tail) _
      rw [hF_or]
      have hrec : evalFormula A (PredAssign.cons (ifpIter F t) I) (wk3StepRec k tail)
          (appendTuple (appendTuple μ' (appendTuple ν' ρ')) v) ↔
          ∃ ν'' ρ'' : Tuple A wk, (numbTupleVal ν'' < t ∧
            R (numbTupleVal μ') (numbTupleVal ν'') (numbTupleVal ρ'')) ∧
            numbTupleVal ν'' + 1 = numbTupleVal ν' ∧
            T (numbTupleVal ρ'') (numbTupleVal μ') (numbTupleVal ρ') := by
        simp only [wk3StepRec, evalFormula_exTuple, evalFormula_and, evalFormula_predVar]
        refine exists_congr fun ν'' ↦ exists_congr fun ρ'' ↦ ?_
        let big := appendTuple ρ''
          (appendTuple ν'' (appendTuple (appendTuple μ' (appendTuple ν' ρ')) v))
        have hμ' : ∀ i : Fin k, HEq (big ⟨2 * k + i.val, by
              simp only [wk, List.length_append, List.length_replicate]; omega⟩)
            (μ' ⟨i.val, by simp [wk]⟩) := fun i ↦
          heq_b2 ρ'' ν'' (appendTuple μ' (appendTuple ν' ρ')) v
            (j := ⟨i.val, by simp only [wk, List.length_append, List.length_replicate]; omega⟩)
            (by simp only [List.length_replicate]; omega) |>.trans
            (appendTuple_get_left_heq μ' (appendTuple ν' ρ') rfl)
        have hν' : ∀ i : Fin k, HEq (big ⟨3 * k + i.val, by
              simp only [wk, List.length_append, List.length_replicate]; omega⟩)
            (ν' ⟨i.val, by simp [wk]⟩) := fun i ↦
          heq_b2 ρ'' ν'' (appendTuple μ' (appendTuple ν' ρ')) v
            (j := ⟨k + i.val, by simp only [wk, List.length_append, List.length_replicate]; omega⟩)
            (by simp only [List.length_replicate]; omega) |>.trans
            (heq_b1 μ' ν' ρ' (by simp only [wk, List.length_replicate]))
        have hν'' : ∀ i : Fin k, HEq (big ⟨k + i.val, by
              simp only [wk, List.length_append, List.length_replicate]; omega⟩)
            (ν'' ⟨i.val, by simp⟩) := fun i ↦
          heq_b1 ρ'' ν'' _ (by simp only [List.length_replicate])
        have hρ'' : ∀ i : Fin k, HEq (big ⟨0 + i.val, by
              simp only [wk, List.length_append, List.length_replicate]; omega⟩)
            (ρ'' ⟨i.val, by simp⟩) := fun i ↦
          appendTuple_get_left_heq ρ'' _ (Nat.zero_add i.val)
        let I_t := PredAssign.cons (ifpIter F t) I
        refine and_congr ?_ ?_
        · refine Iff.trans (iff_of_eq (congrArg (ifpIter F t) ?_)) (ih μ' ν'' ρ'')
          funext i
          exact evalTerm_varAt_heq (sig := sig) A I_t _ _ big
            (pairIdx_heq _ _ big μ' (appendTuple ν'' ρ'')
              (fun j ↦ hμ' ⟨j.val, by simpa [wk] using j.isLt⟩)
              (pairIdx_heq _ _ big ν'' ρ''
                (fun j ↦ hν'' ⟨j.val, by simpa [wk] using j.isLt⟩)
                (fun j ↦ hρ'' ⟨j.val, by simpa [wk] using j.isLt⟩)) i)
        · rw [(evalFormula_placeReplicate2 I_t (tupleIsSuccFormula (sig := sig) k) k (3 * k)
              _ _ _ _ big ν'' ν' hν'' hν').trans (evalFormula_tupleIsSuccFormula A I_t k ν'' ν'),
            htail _ ρ'' ν'' μ' ν' ρ' v]
      rw [ih μ' ν' ρ', hbase _ μ' ν' ρ' v, hrec]; constructor
      · rintro (⟨hlt, hR⟩ | ⟨h0, hR⟩ | ⟨ν'', ρ'', ⟨hlt, hR⟩, hsν, hT⟩)
        · exact ⟨by omega, hR⟩
        · exact ⟨by omega, hR⟩
        · refine ⟨by omega, ?_⟩
          rw [← hsν]
          exact (hstep _ _ _ (numbTupleVal_lt ρ')).mpr ⟨numbTupleVal ρ'', numbTupleVal_lt ρ'',
            hR, hT⟩
      · rintro ⟨hlt, hR⟩; rcases Nat.eq_zero_or_pos (numbTupleVal ν') with h0 | hpos
        · exact .inr (.inl ⟨h0, hR⟩)
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          have hmlt : m < (Fintype.card A + 1) ^ k := lt_trans (by omega) (numbTupleVal_lt ν')
          obtain ⟨c', hc'lt, hRc', hT⟩ := (hstep _ m _ (numbTupleVal_lt ρ')).mp (hm ▸ hR)
          refine .inr (.inr ⟨natToNumbTuple A k m, natToNumbTuple A k c', ?_⟩)
          simp [numbTupleVal_natToNumbTuple hmlt, numbTupleVal_natToNumbTuple hc'lt, hm,
            hRc', hT, show m < t by omega]
  have hcard : numbTupleVal ν < Fintype.card (Tuple A (wk3 k)) :=
    lt_of_lt_of_le (numbTupleVal_lt ν) (card_tuple_wk3_ge A k)
  simpa [F, v, hcard] using hiter (Fintype.card (Tuple A (wk3 k))) μ ν ρ

/-- `FP` formula over `wk3 k` asserting `numbTupleVal μ + numbTupleVal ν = numbTupleVal ρ`. -/
def tupleAddFormula (k : ℕ) : FPOrdFormula sig Δ (wk3 k) :=
  let wk : List VarSort := List.replicate k .numb
  let W : List VarSort := wk3 k
  let Γ2 : List VarSort := W ++ W
  let Γ4 : List VarSort := wk ++ (wk ++ (W ++ W))
  let hm2 : ∀ x ∈ Γ2, x = .numb := by simp [Γ2, W, wk3]
  let hm4 : ∀ x ∈ Γ4, x = .numb := by simp [Γ4, W, wk3, wk]
  wk3Ifp k
    (.and (placeReplicate (Γ := Γ2) (tupleZeroFormula k) k
        (by simp only [Γ2, W, wk3, List.length_append, List.length_replicate]; omega)
        (fun _ ↦ hm2 _ (List.getElem_mem _)))
      (placeReplicate2 (Γ := Γ2) (tupleEqFormula k) (2 * k) 0
        (by simp only [Γ2, W, wk3, List.length_append, List.length_replicate]; omega)
        (by simp only [Γ2, W, wk3, List.length_append, List.length_replicate]; omega)
        (fun _ ↦ hm2 _ (List.getElem_mem _))
        (fun _ ↦ hm2 _ (List.getElem_mem _))))
    (placeReplicate2 (Γ := Γ4) (tupleIsSuccFormula k) 0 (4 * k)
      (by simp only [Γ4, W, wk3, wk, List.length_append, List.length_replicate]; omega)
      (by simp only [Γ4, W, wk3, wk, List.length_append, List.length_replicate]; omega)
      (fun _ ↦ hm4 _ (List.getElem_mem _))
      (fun _ ↦ hm4 _ (List.getElem_mem _)))

lemma tupleAddFormula_isFP (k : ℕ) : IsFP (tupleAddFormula (sig := sig) (Δ := Δ) k) :=
  wk3Ifp_isFP (and_isFP (placeReplicate_isFrag _ _ _ (tupleZeroFormula_isFO k).toIsFP)
      (placeReplicate2_isFrag _ _ _ _ _ _ (tupleEqFormula_isFO k).toIsFP))
    (placeReplicate2_isFrag _ _ _ _ _ _ (tupleIsSuccFormula_isFO k).toIsFP)

lemma tupleAddFormula_isFPC (k : ℕ) : IsFPC (tupleAddFormula (sig := sig) (Δ := Δ) k) :=
  (tupleAddFormula_isFP k).toIsFPC

lemma evalFormula_tupleAddFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (μ ν ρ : Tuple A (List.replicate k .numb)) :
    evalFormula A I (tupleAddFormula (sig := sig) k) (appendTuple μ (appendTuple ν ρ)) ↔
      numbTupleVal μ + numbTupleVal ν = numbTupleVal ρ := by
  refine evalFormula_wk3Ifp (sig := sig) A I k _ _
    (fun a b c ↦ a + b = c) (fun c' _ c ↦ c' + 1 = c) ?_ ?_ ?_ μ ν ρ
  · intro X μ' ν' ρ' v
    rw [evalFormula_and, evalFormula_placeReplicate _ _ k _ _ _ ν'
        (fun i ↦ (appendTuple_get_left_heq (appendTuple μ' (appendTuple ν' ρ')) v
          (j := ⟨k + i.val, by simp only [List.length_append, List.length_replicate]; omega⟩)
          rfl).trans (heq_b1 μ' ν' ρ' (by simp))),
      evalFormula_tupleZeroFormula,
      evalFormula_placeReplicate2 _ _ (2 * k) 0 _ _ _ _ _ ρ' μ'
        (fun i ↦ (appendTuple_get_left_heq (appendTuple μ' (appendTuple ν' ρ')) v
          (j := ⟨2 * k + i.val, by simp only [List.length_append, List.length_replicate]; omega⟩)
          rfl).trans (heq_tail2 μ' ν' ρ' (by simp only [List.length_replicate]; omega)))
        (fun i ↦ (appendTuple_get_left_heq (appendTuple μ' (appendTuple ν' ρ')) v
          (j := ⟨i.val, by simp only [List.length_append, List.length_replicate]; omega⟩)
          (Nat.zero_add i.val)).trans
          (appendTuple_get_left_heq μ' (appendTuple ν' ρ') rfl)),
      evalFormula_tupleEqFormula]
    exact ⟨fun ⟨h0, hrm⟩ ↦ ⟨h0, by rw [h0, hrm, add_zero]⟩,
      fun ⟨h0, hadd⟩ ↦ ⟨h0, numbTupleVal_injective (by omega)⟩⟩
  · intro X ρ'' ν'' μ' ν' ρ' v
    refine (evalFormula_placeReplicate2 _ _ 0 (4 * k) _ _ _ _ _ ρ'' ρ'
      (fun i ↦ appendTuple_get_left_heq ρ'' _ (Nat.zero_add i.val))
      (fun i ↦ (heq_b2 ρ'' ν'' (appendTuple μ' (appendTuple ν' ρ')) v
        (j := ⟨2 * k + i.val, by simp only [List.length_append, List.length_replicate]; omega⟩)
        (by simp only [List.length_replicate]; omega)).trans
        (heq_tail2 μ' ν' ρ' (by simp only [List.length_replicate]; omega)))).trans
      (evalFormula_tupleIsSuccFormula A _ k ρ'' ρ')
  · intro a m c hc; refine ⟨fun h ↦ ⟨a + m, by omega, rfl, by omega⟩,
      fun ⟨_, _, h1, h2⟩ ↦ by omega⟩

/-- `FP` formula over `wk3 k` asserting `numbTupleVal μ * numbTupleVal ν = numbTupleVal ρ`. -/
def tupleMulFormula (k : ℕ) : FPOrdFormula sig Δ (wk3 k) :=
  let wk : List VarSort := List.replicate k .numb
  let W : List VarSort := wk3 k
  let Γ2 : List VarSort := W ++ W
  let Γ4 : List VarSort := wk ++ (wk ++ (W ++ W))
  let hm2 : ∀ x ∈ Γ2, x = .numb := by simp [Γ2, W, wk3]
  let hm4 : ∀ x ∈ Γ4, x = .numb := by simp [Γ4, W, wk3, wk]
  wk3Ifp k
    (.and (placeReplicate (Γ := Γ2) (tupleZeroFormula k) k
        (by simp only [Γ2, W, wk3, List.length_append, List.length_replicate]; omega)
        (fun _ ↦ hm2 _ (List.getElem_mem _)))
      (placeReplicate (Γ := Γ2) (tupleZeroFormula k) (2 * k)
        (by simp only [Γ2, W, wk3, List.length_append, List.length_replicate]; omega)
        (fun _ ↦ hm2 _ (List.getElem_mem _))))
    (placeReplicate3 (Γ := Γ4) (tupleAddFormula k) 0 (2 * k) (4 * k)
      (by simp only [Γ4, W, wk3, wk, List.length_append, List.length_replicate]; omega)
      (by simp only [Γ4, W, wk3, wk, List.length_append, List.length_replicate]; omega)
      (by simp only [Γ4, W, wk3, wk, List.length_append, List.length_replicate]; omega)
      (fun _ ↦ hm4 _ (List.getElem_mem _)) (fun _ ↦ hm4 _ (List.getElem_mem _))
      (fun _ ↦ hm4 _ (List.getElem_mem _)))

lemma tupleMulFormula_isFP (k : ℕ) : IsFP (tupleMulFormula (sig := sig) (Δ := Δ) k) :=
  wk3Ifp_isFP (and_isFP (placeReplicate_isFrag _ _ _ (tupleZeroFormula_isFO k).toIsFP)
      (placeReplicate_isFrag _ _ _ (tupleZeroFormula_isFO k).toIsFP))
    (placeReplicate3_isFrag _ _ _ _ _ _ _ _ _ (tupleAddFormula_isFP k))

lemma tupleMulFormula_isFPC (k : ℕ) : IsFPC (tupleMulFormula (sig := sig) (Δ := Δ) k) :=
  (tupleMulFormula_isFP k).toIsFPC

lemma evalFormula_tupleMulFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (μ ν ρ : Tuple A (List.replicate k .numb)) :
    evalFormula A I (tupleMulFormula (sig := sig) k) (appendTuple μ (appendTuple ν ρ)) ↔
      numbTupleVal μ * numbTupleVal ν = numbTupleVal ρ := by
  refine evalFormula_wk3Ifp (sig := sig) A I k _ _
    (fun a b c ↦ a * b = c) (fun c' a c ↦ c' + a = c) ?_ ?_ ?_ μ ν ρ
  · intro X μ' ν' ρ' v
    rw [evalFormula_and, evalFormula_placeReplicate _ _ k _ _ _ ν'
        (fun i ↦ (appendTuple_get_left_heq (appendTuple μ' (appendTuple ν' ρ')) v
          (j := ⟨k + i.val, by simp only [List.length_append, List.length_replicate]; omega⟩)
          rfl).trans (heq_b1 μ' ν' ρ' (by simp))),
      evalFormula_tupleZeroFormula,
      evalFormula_placeReplicate _ _ (2 * k) _ _ _ ρ'
        (fun i ↦ (appendTuple_get_left_heq (appendTuple μ' (appendTuple ν' ρ')) v
          (j := ⟨2 * k + i.val, by simp only [List.length_append, List.length_replicate]; omega⟩)
          rfl).trans (heq_tail2 μ' ν' ρ' (by simp only [List.length_replicate]; omega))),
      evalFormula_tupleZeroFormula]
    exact ⟨fun ⟨h0, hr0⟩ ↦ ⟨h0, by rw [h0, mul_zero, hr0]⟩,
      fun ⟨h0, hmul⟩ ↦ ⟨h0, by rw [h0, mul_zero] at hmul; exact hmul.symm⟩⟩
  · intro X ρ'' ν'' μ' ν' ρ' v
    refine (evalFormula_placeReplicate3 _ _ 0 (2 * k) (4 * k) _ _ _ _ _ _ _ ρ'' μ' ρ'
      (fun i ↦ appendTuple_get_left_heq ρ'' _ (Nat.zero_add i.val))
      (fun i ↦ (heq_b2 ρ'' ν'' (appendTuple μ' (appendTuple ν' ρ')) v
        (j := ⟨i.val, by simp only [List.length_append, List.length_replicate]; omega⟩)
        (by simp only [List.length_replicate]; omega)).trans
        (appendTuple_get_left_heq μ' (appendTuple ν' ρ') rfl))
      (fun i ↦ (heq_b2 ρ'' ν'' (appendTuple μ' (appendTuple ν' ρ')) v
        (j := ⟨2 * k + i.val, by simp only [List.length_append, List.length_replicate]; omega⟩)
        (by simp only [List.length_replicate]; omega)).trans
        (heq_tail2 μ' ν' ρ' (by simp only [List.length_replicate]; omega)))).trans
      (evalFormula_tupleAddFormula A _ k ρ'' μ' ρ')
  · intro a m c hc
    refine ⟨fun h ↦ ⟨a * m, ?_, rfl, by simpa [Nat.mul_succ] using h⟩,
      fun ⟨c', _, h1, h2⟩ ↦ by rw [Nat.mul_succ, h1, h2]⟩
    calc a * m ≤ a * m + a := Nat.le_add_right (a * m) a
      _ = c := by rw [← Nat.mul_succ, h]
      _ < (Fintype.card A + 1) ^ k := hc

private lemma cntLe_zero_eq {A : Type u} [Fintype A] {m : ℕ}
    (P : Tuple A (List.replicate m .numb) → Prop) [DecidablePred P]
    {q : Tuple A (List.replicate m .numb)} (hq : numbTupleVal q = 0) :
    (Finset.univ.filter fun q' : Tuple A (List.replicate m .numb) ↦
        numbTupleVal q' ≤ numbTupleVal q ∧ P q').card = if P q then 1 else 0 := by
  by_cases hp : P q <;> simp only [hp, ↓reduceIte]
  · have hs : Finset.univ.filter (fun q' : Tuple A (List.replicate m .numb) ↦
        numbTupleVal q' ≤ numbTupleVal q ∧ P q') = {q} := by
      ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hle, _⟩ ↦ numbTupleVal_injective (by omega), fun heq ↦ ⟨heq ▸ le_rfl, heq ▸ hp⟩⟩
    rw [hs, Finset.card_singleton]
  · have hs : Finset.univ.filter (fun q' : Tuple A (List.replicate m .numb) ↦
        numbTupleVal q' ≤ numbTupleVal q ∧ P q') = ∅ := by
      ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨hle, hp'⟩
      have hqq : q' = q := numbTupleVal_injective (by omega)
      exact hp (hqq ▸ hp')
    rw [hs, Finset.card_empty]

private lemma cntLe_step_eq {A : Type u} [Fintype A] {m : ℕ}
    (P : Tuple A (List.replicate m .numb) → Prop) [DecidablePred P]
    {q' q : Tuple A (List.replicate m .numb)} (hsq : numbTupleVal q' + 1 = numbTupleVal q) :
    (Finset.univ.filter fun r : Tuple A (List.replicate m .numb) ↦
        numbTupleVal r ≤ numbTupleVal q ∧ P r).card =
      if P q then (Finset.univ.filter fun r : Tuple A (List.replicate m .numb) ↦
          numbTupleVal r ≤ numbTupleVal q' ∧ P r).card + 1
      else (Finset.univ.filter fun r : Tuple A (List.replicate m .numb) ↦
          numbTupleVal r ≤ numbTupleVal q' ∧ P r).card := by
  classical
  by_cases hp : P q <;> simp only [hp, ↓reduceIte]
  · have hs : Finset.univ.filter (fun r : Tuple A (List.replicate m .numb) ↦
          numbTupleVal r ≤ numbTupleVal q ∧ P r) =
        insert q (Finset.univ.filter fun r : Tuple A (List.replicate m .numb) ↦
          numbTupleVal r ≤ numbTupleVal q' ∧ P r) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun ⟨hle, hpr⟩ ↦ (lt_or_eq_of_le hle).elim (fun h ↦ .inr ⟨by omega, hpr⟩)
          (fun h ↦ .inl (numbTupleVal_injective h)),
        fun h ↦ h.elim (fun h ↦ h.symm ▸ ⟨le_rfl, hp⟩) (fun ⟨hle, hpr⟩ ↦ ⟨by omega, hpr⟩)⟩
    have hn : q ∉ Finset.univ.filter (fun r : Tuple A (List.replicate m .numb) ↦
        numbTupleVal r ≤ numbTupleVal q' ∧ P r) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]; intro hle; omega
    rw [hs, Finset.card_insert_of_notMem hn]
  · congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hle, hpr⟩ ↦ ⟨?_, hpr⟩, fun ⟨hle, hpr⟩ ↦ ⟨by omega, hpr⟩⟩
    cases lt_or_eq_of_le hle with
    | inl hlt => omega
    | inr heq => exact absurd (numbTupleVal_injective heq ▸ hpr) hp

private def countLiftPhi {m k : ℕ} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate m .numb ++ Γ)) :
    FPOrdFormula sig ((List.replicate m .numb ++ List.replicate k .numb) :: Δ)
      ((List.replicate m .numb ++ List.replicate k .numb) ++
        (List.replicate m .numb ++ (List.replicate k .numb ++ Γ))) :=
  let wm : List VarSort := List.replicate m .numb
  let wk : List VarSort := List.replicate k .numb
  let φ' : FPOrdFormula sig ((wm ++ wk) :: Δ) (wm ++ Γ) := shiftPredFormula [wm ++ wk] φ
  castCtxFormula (List.append_assoc wm wk (wm ++ (wk ++ Γ))).symm
    (weakenMidFormula wm wk (wm ++ (wk ++ Γ))
      (weakenMidFormula wm wm (wk ++ Γ) (weakenMidFormula wm wk Γ φ')))

private lemma evalFormula_countLiftPhi {A : Type u} [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) {m k : ℕ} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate m .numb ++ Γ))
    (X : Tuple A (List.replicate m .numb ++ List.replicate k .numb) → Prop)
    (q qm : Tuple A (List.replicate m .numb)) (c μ : Tuple A (List.replicate k .numb))
    (v : Tuple A Γ) :
    evalFormula A (PredAssign.cons X I) (countLiftPhi φ)
        (appendTuple (appendTuple q c) (appendTuple qm (appendTuple μ v))) ↔
      evalFormula A I φ (appendTuple q v) := by
  rw [countLiftPhi, evalFormula_castCtxFormula, appendTuple_assoc,
    evalFormula_weakenMidFormula, evalFormula_weakenMidFormula, evalFormula_weakenMidFormula,
    ← appendPredAssign_cons_nil X I, evalFormula_shiftPredFormula]

private lemma getElem_numb_of_eq_append {L pre Γ : List VarSort} (heq : L = pre ++ Γ)
    (hpre : ∀ x ∈ pre, x = .numb) {idx : ℕ} (h1 : idx < pre.length) (h2 : idx < L.length) :
    L[idx]'h2 = .numb := by
  subst heq; rw [List.getElem_append_left h1]; exact hpre _ (List.getElem_mem h1)

private def countBase {m k : ℕ} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate m .numb ++ Γ)) :
    FPOrdFormula sig ((List.replicate m .numb ++ List.replicate k .numb) :: Δ)
      ((List.replicate m .numb ++ List.replicate k .numb) ++
        (List.replicate m .numb ++ (List.replicate k .numb ++ Γ))) :=
  let wm : List VarSort := List.replicate m .numb
  let wk : List VarSort := List.replicate k .numb
  let W : List VarSort := wm ++ wk
  let Γw : List VarSort := W ++ (wm ++ (wk ++ Γ))
  let preW : List VarSort := ((wm ++ wk) ++ wm) ++ wk
  let hEqW : Γw = preW ++ Γ := by simp only [Γw, W, preW, ← List.append_assoc]
  let hmg : ∀ x ∈ preW, x = .numb := by simp [preW, wm, wk]
  let φ₀ := countLiftPhi (k := k) φ
  .and
    (placeReplicate (Γ := Γw) (tupleZeroFormula m) 0
      (by simp only [Γw, W, wm, wk, List.length_append, List.length_replicate]; omega)
      (fun _ ↦ getElem_numb_of_eq_append hEqW hmg
        (by simp only [preW, wm, wk, List.length_append, List.length_replicate]; omega) _))
    (.or (.and φ₀ (placeReplicate (Γ := Γw) (tupleOneFormula k) m
        (by simp only [Γw, W, wm, wk, List.length_append, List.length_replicate]; omega)
        (fun _ ↦ getElem_numb_of_eq_append hEqW hmg
          (by simp only [preW, wm, wk, List.length_append, List.length_replicate]; omega) _)))
      (.and (.not φ₀) (placeReplicate (Γ := Γw) (tupleZeroFormula k) m
        (by simp only [Γw, W, wm, wk, List.length_append, List.length_replicate]; omega)
        (fun _ ↦ getElem_numb_of_eq_append hEqW hmg
          (by simp only [preW, wm, wk, List.length_append, List.length_replicate]; omega) _))))

private def countStepRec {m k : ℕ} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate m .numb ++ Γ)) :
    FPOrdFormula sig ((List.replicate m .numb ++ List.replicate k .numb) :: Δ)
      ((List.replicate m .numb ++ List.replicate k .numb) ++
        (List.replicate m .numb ++ (List.replicate k .numb ++ Γ))) :=
  let wm : List VarSort := List.replicate m .numb
  let wk : List VarSort := List.replicate k .numb
  let W : List VarSort := wm ++ wk
  let Γw : List VarSort := W ++ (wm ++ (wk ++ Γ))
  let Γs : List VarSort := wm ++ (wk ++ Γw)
  let preS : List VarSort := ((((wm ++ wk) ++ wm) ++ wk) ++ wm) ++ wk
  let hEqS : Γs = preS ++ Γ := by simp only [Γs, Γw, W, preS, ← List.append_assoc]
  let hms : ∀ x ∈ preS, x = .numb := by simp [preS, wm, wk]
  let φ₁ : FPOrdFormula sig (W :: Δ) Γs :=
    shiftFormula wm (shiftFormula wk (countLiftPhi (k := k) φ))
  exTuple wk (exTuple wm (.and
    (.predVar ⟨0, Nat.succ_pos _⟩ (fun i ↦
      varAt ⟨i.val, by
          have := i.isLt
          simp only [Fin.getElem_fin, List.getElem_cons_zero, List.length_append,
            List.length_replicate, wm, wk] at this ⊢
          omega⟩
        (getElem_append2_left wm wk Γw ⟨i.val, by
          have := i.isLt
          simp only [Fin.getElem_fin, List.getElem_cons_zero, List.length_append] at this ⊢
          exact this⟩)))
    (.and (placeReplicate2 (Γ := Γs) (tupleIsSuccFormula m) 0 (m + k)
        (by simp only [Γs, Γw, W, wm, wk, List.length_append, List.length_replicate]; omega)
        (by simp only [Γs, Γw, W, wm, wk, List.length_append, List.length_replicate]; omega)
        (fun _ ↦ getElem_numb_of_eq_append hEqS hms
          (by simp only [preS, wm, wk, List.length_append, List.length_replicate]; omega) _)
        (fun _ ↦ getElem_numb_of_eq_append hEqS hms
          (by simp only [preS, wm, wk, List.length_append, List.length_replicate]; omega) _))
      (.or (.and φ₁ (placeReplicate2 (Γ := Γs) (tupleIsSuccFormula k) m (2 * m + k)
          (by simp only [Γs, Γw, W, wm, wk, List.length_append, List.length_replicate]; omega)
          (by simp only [Γs, Γw, W, wm, wk, List.length_append, List.length_replicate]; omega)
          (fun _ ↦ getElem_numb_of_eq_append hEqS hms
            (by simp only [preS, wm, wk, List.length_append, List.length_replicate]; omega) _)
          (fun _ ↦ getElem_numb_of_eq_append hEqS hms
            (by simp only [preS, wm, wk, List.length_append, List.length_replicate]; omega) _)))
        (.and (.not φ₁) (placeReplicate2 (Γ := Γs) (tupleEqFormula k) m (2 * m + k)
          (by simp only [Γs, Γw, W, wm, wk, List.length_append, List.length_replicate]; omega)
          (by simp only [Γs, Γw, W, wm, wk, List.length_append, List.length_replicate]; omega)
          (fun _ ↦ getElem_numb_of_eq_append hEqS hms
            (by simp only [preS, wm, wk, List.length_append, List.length_replicate]; omega) _)
          (fun _ ↦ getElem_numb_of_eq_append hEqS hms
            (by simp only [preS, wm, wk, List.length_append, List.length_replicate]; omega) _)))))))

private def countIsMax (m k : ℕ) (Γ : List VarSort) :
    FPOrdFormula sig Δ
      (List.replicate m .numb ++ (List.replicate k .numb ++ Γ)) :=
  let wm : List VarSort := List.replicate m .numb
  let wk : List VarSort := List.replicate k .numb
  let Γm : List VarSort := wm ++ (wm ++ (wk ++ Γ))
  let preM : List VarSort := (wm ++ wm) ++ wk
  let hEqM : Γm = preM ++ Γ := by simp only [Γm, preM, ← List.append_assoc]
  let hmm : ∀ x ∈ preM, x = .numb := by simp [preM, wm, wk]
  allTuple wm
    (placeReplicate2 (Γ := Γm) (tupleLeFormula m) 0 m
      (by simp only [Γm, wm, wk, List.length_append, List.length_replicate]; omega)
      (by simp only [Γm, wm, wk, List.length_append, List.length_replicate]; omega)
      (fun _ ↦ getElem_numb_of_eq_append hEqM hmm
        (by simp only [preM, wm, wk, List.length_append, List.length_replicate]; omega) _)
      (fun _ ↦ getElem_numb_of_eq_append hEqM hmm
        (by simp only [preM, wm, wk, List.length_append, List.length_replicate]; omega) _))

/-- `FP`/`FPC` formula counting `q : List.replicate m .numb` satisfying `φ(q, v)` as `μ`. -/
def countNumbTupleFormula (m k : ℕ) {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate m .numb ++ Γ)) :
    FPOrdFormula sig Δ (List.replicate k .numb ++ Γ) :=
  let wm : List VarSort := List.replicate m .numb
  let wk : List VarSort := List.replicate k .numb
  let W : List VarSort := wm ++ wk
  let ts : ∀ i : Fin W.length, FPOrdTerm sig Δ (wm ++ (wk ++ Γ)) (W[i]) := fun i ↦
    varAt ⟨i.val, by
        have := i.isLt
        simp only [W, wm, wk, List.length_append, List.length_replicate] at *; omega⟩
      (getElem_append2_left wm wk Γ i)
  exTuple wm (.and (countIsMax m k Γ) (.ifp W (.or (countBase φ) (countStepRec φ)) ts))

lemma countNumbTupleFormula_isFrag {b : Bool} (m k : ℕ) {Γ : List VarSort}
    {φ : FPOrdFormula sig Δ (List.replicate m .numb ++ Γ)} (hφ : IsFormulaFrag true b φ) :
    IsFormulaFrag true b (countNumbTupleFormula m k φ) := by
  have hφ₀ : IsFormulaFrag true b (countLiftPhi (k := k) φ) :=
    castCtxFormula_isFrag _ (weakenMidFormula_isFrag _ _ _
      (weakenMidFormula_isFrag _ _ _
        (weakenMidFormula_isFrag _ _ _ (shiftPredFormula_isFrag _ hφ))))
  have hφ₁ : IsFormulaFrag true b
      (shiftFormula (List.replicate m .numb)
        (shiftFormula (List.replicate k .numb) (countLiftPhi (k := k) φ))) :=
    shiftFormula_isFrag _ (shiftFormula_isFrag _ hφ₀)
  refine exTuple_isFrag _ (and_isFrag
    (allTuple_isFrag _
      (placeReplicate2_isFrag _ _ _ _ _ _ (IsFormulaFrag.ofFO (tupleLeFormula_isFO m))))
    ⟨rfl, or_isFrag
      (and_isFrag
        (IsFormulaFrag.ofFO (placeReplicate_isFrag _ _ _ (tupleZeroFormula_isFO m)))
        (or_isFrag
          (and_isFrag hφ₀
            (IsFormulaFrag.ofFO (placeReplicate_isFrag _ _ _ (tupleOneFormula_isFO k))))
          (and_isFrag (not_isFrag hφ₀)
            (IsFormulaFrag.ofFO (placeReplicate_isFrag _ _ _ (tupleZeroFormula_isFO k))))))
      (exTuple_isFrag _ (exTuple_isFrag _ (and_isFrag (predVar_isFrag _ fun _ ↦ varAt_isFrag _ _)
        (and_isFrag
          (IsFormulaFrag.ofFO (placeReplicate2_isFrag _ _ _ _ _ _ (tupleIsSuccFormula_isFO m)))
          (or_isFrag
            (and_isFrag hφ₁
              (IsFormulaFrag.ofFO
                (placeReplicate2_isFrag _ _ _ _ _ _ (tupleIsSuccFormula_isFO k))))
            (and_isFrag (not_isFrag hφ₁)
              (IsFormulaFrag.ofFO
                (placeReplicate2_isFrag _ _ _ _ _ _ (tupleEqFormula_isFO k))))))))),
      fun _ ↦ varAt_isFrag _ _⟩)

lemma countNumbTupleFormula_isFP (m k : ℕ) {Γ : List VarSort}
    {φ : FPOrdFormula sig Δ (List.replicate m .numb ++ Γ)} (hφ : IsFP φ) :
    IsFP (countNumbTupleFormula m k φ) := countNumbTupleFormula_isFrag m k hφ

lemma countNumbTupleFormula_isFPC (m k : ℕ) {Γ : List VarSort}
    {φ : FPOrdFormula sig Δ (List.replicate m .numb ++ Γ)} (hφ : IsFPC φ) :
    IsFPC (countNumbTupleFormula m k φ) := countNumbTupleFormula_isFrag m k hφ

lemma evalFormula_countNumbTupleFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (m k : ℕ) {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate m .numb ++ Γ))
    (μ : Tuple A (List.replicate k .numb)) (v : Tuple A Γ)
    [DecidablePred fun q : Tuple A (List.replicate m .numb) ↦
      evalFormula A I φ (appendTuple q v)] :
    evalFormula A I (countNumbTupleFormula m k φ) (appendTuple μ v) ↔
      numbTupleVal μ = (Finset.univ.filter fun q : Tuple A (List.replicate m .numb) ↦
        evalFormula A I φ (appendTuple q v)).card := by
  let wm : List VarSort := List.replicate m .numb
  let wk : List VarSort := List.replicate k .numb
  let W : List VarSort := wm ++ wk
  let P : Tuple A wm → Prop := fun q ↦ evalFormula A I φ (appendTuple q v)
  let cntLe : ℕ → ℕ := fun n ↦ (Finset.univ.filter fun q : Tuple A wm ↦
    numbTupleVal q ≤ n ∧ P q).card
  rw [countNumbTupleFormula, evalFormula_exTuple]
  have hisMax : ∀ q_max : Tuple A wm, evalFormula A I (countIsMax (sig := sig) m k Γ)
      (appendTuple q_max (appendTuple μ v)) ↔
      ∀ q' : Tuple A wm, numbTupleVal q' ≤ numbTupleVal q_max := fun q_max ↦ by
    rw [countIsMax, evalFormula_allTuple]; refine forall_congr' fun q' ↦ ?_
    exact (evalFormula_placeReplicate2 I (tupleLeFormula (sig := sig) m) 0 m _ _ _ _ _ q' q_max
      (fun i ↦ appendTuple_get_left_heq q' _ (Nat.zero_add i.val))
      (fun _ ↦ heq_b1 q' q_max (appendTuple μ v) (by simp))).trans
        (evalFormula_tupleLeFormula A I m q' q_max)
  let stepF (q_max : Tuple A wm) : (Tuple A W → Prop) → Tuple A W → Prop :=
    fun X a ↦ evalFormula A (PredAssign.cons X I) (.or (countBase φ) (countStepRec φ))
      (appendTuple a (appendTuple q_max (appendTuple μ v)))
  let ts_w : ∀ i : Fin W.length, FPOrdTerm sig Δ (wm ++ (wk ++ Γ)) (W[i]) := fun i ↦
    varAt ⟨i.val, by
        have := i.isLt
        simp only [W, wm, wk, List.length_append, List.length_replicate] at *; omega⟩
      (getElem_append2_left wm wk Γ i)
  have hifp : ∀ q_max : Tuple A wm,
      evalFormula A I (.ifp W (.or (countBase φ) (countStepRec φ)) ts_w)
        (appendTuple q_max (appendTuple μ v)) ↔
        ifpIter (stepF q_max) (Fintype.card (Tuple A W)) (appendTuple q_max μ) := fun q_max ↦ by
    rw [evalFormula_ifp]
    apply iff_of_eq; congr 1; funext i
    dsimp only [ts_w]
    exact evalTerm_varAt_heq A I _ _ _ (by
      by_cases hi : i.val < m
      · exact (appendTuple_get_left_heq q_max (appendTuple μ v)
            (j := ⟨i.val, by simpa [wm] using hi⟩) rfl).trans
          (appendTuple_get_left_heq q_max μ (j := ⟨i.val, by simpa [wm] using hi⟩) rfl).symm
      · have hi' : i.val < m + k := by simpa [W, wm, wk] using i.isLt
        exact (heq_b1 q_max μ v (j := ⟨i.val - m, by simp; omega⟩) (by simp [wm]; omega)).trans
          (appendTuple_get_right_heq q_max μ (j := ⟨i.val - m, by simp; omega⟩)
            (by simp [wm]; omega)).symm)
  have hiter : ∀ (q_max : Tuple A wm) (t : ℕ) (q : Tuple A wm) (c : Tuple A wk),
      ifpIter (stepF q_max) t (appendTuple q c) ↔
        numbTupleVal q < t ∧ numbTupleVal c = cntLe (numbTupleVal q) := by
    intro q_max t; induction t with
    | zero => intro _ _; simp
    | succ t ih =>
      intro q c; rw [ifpIter_succ]
      have hstep_or : stepF q_max (ifpIter (stepF q_max) t) (appendTuple q c) ↔
          evalFormula A (PredAssign.cons (ifpIter (stepF q_max) t) I) (countBase φ)
            (appendTuple (appendTuple q c) (appendTuple q_max (appendTuple μ v))) ∨
          evalFormula A (PredAssign.cons (ifpIter (stepF q_max) t) I) (countStepRec φ)
            (appendTuple (appendTuple q c) (appendTuple q_max (appendTuple μ v))) :=
        evalFormula_or A _ _ _ _
      rw [hstep_or]
      have hbase : evalFormula A (PredAssign.cons (ifpIter (stepF q_max) t) I) (countBase φ)
          (appendTuple (appendTuple q c) (appendTuple q_max (appendTuple μ v))) ↔
          numbTupleVal q = 0 ∧ numbTupleVal c = cntLe (numbTupleVal q) := by
        let I_t := PredAssign.cons (ifpIter (stepF q_max) t) I
        let u_w := appendTuple (appendTuple q c) (appendTuple q_max (appendTuple μ v))
        dsimp only [countBase]
        simp only [evalFormula_and, evalFormula_or, evalFormula_not]
        rw [(evalFormula_placeReplicate I_t (tupleZeroFormula (sig := sig) m) 0 _ _ u_w q
              (fun i ↦ (appendTuple_get_left_heq (appendTuple q c) _
                  (j := ⟨i.val, by simp [wm]; omega⟩) (Nat.zero_add i.val)).trans
                (appendTuple_get_left_heq q c rfl))).trans
              (evalFormula_tupleZeroFormula A I_t m q),
          evalFormula_countLiftPhi (sig := sig) I φ _ q q_max c μ v,
          (evalFormula_placeReplicate I_t (tupleOneFormula (sig := sig) k) m _ _ u_w c
              (fun i ↦ (appendTuple_get_left_heq (appendTuple q c) _
                  (j := ⟨m + i.val, by simp [wm, wk]⟩) rfl).trans
                (appendTuple_get_right_heq q c (by simp [wm])))).trans
              (evalFormula_tupleOneFormula A I_t k c),
          (evalFormula_placeReplicate I_t (tupleZeroFormula (sig := sig) k) m _ _ u_w c
              (fun i ↦ (appendTuple_get_left_heq (appendTuple q c) _
                  (j := ⟨m + i.val, by simp [wm, wk]⟩) rfl).trans
                (appendTuple_get_right_heq q c (by simp [wm])))).trans
              (evalFormula_tupleZeroFormula A I_t k c)]
        constructor
        · rintro ⟨hqz, ⟨hp, hc⟩ | ⟨hnp, hc⟩⟩
          · refine ⟨hqz, ?_⟩
            dsimp only [cntLe]; rw [cntLe_zero_eq P hqz]; simp [P, hp, hc]
          · refine ⟨hqz, ?_⟩
            dsimp only [cntLe]; rw [cntLe_zero_eq P hqz]; simp [P, hnp, hc]
        · rintro ⟨hqz, hcnt⟩
          refine ⟨hqz, ?_⟩
          dsimp only [cntLe] at hcnt
          rw [cntLe_zero_eq P hqz] at hcnt
          by_cases hp : P q
          · exact .inl ⟨hp, by simp_all [P]⟩
          · exact .inr ⟨hp, by simp_all [P]⟩
      have hrec : evalFormula A (PredAssign.cons (ifpIter (stepF q_max) t) I) (countStepRec φ)
          (appendTuple (appendTuple q c) (appendTuple q_max (appendTuple μ v))) ↔
          ∃ c' : Tuple A wk, ∃ q' : Tuple A wm, (numbTupleVal q' < t ∧
            numbTupleVal c' = cntLe (numbTupleVal q')) ∧
            numbTupleVal q' + 1 = numbTupleVal q ∧
            ((P q ∧ numbTupleVal c' + 1 = numbTupleVal c) ∨ (¬ P q ∧ c' = c)) := by
        simp only [countStepRec, evalFormula_exTuple, evalFormula_and, evalFormula_or,
          evalFormula_not, evalFormula_predVar]
        refine exists_congr fun c' ↦ exists_congr fun q' ↦ ?_
        let rest := appendTuple (appendTuple q c)
          (appendTuple q_max (appendTuple μ v))
        let big := appendTuple q' (appendTuple c' rest)
        have hq' : ∀ i : Fin m, HEq (big ⟨0 + i.val, by simp [wm, wk]; omega⟩)
            (q' ⟨i.val, by simp⟩) := fun i ↦
          appendTuple_get_left_heq q' _ (Nat.zero_add i.val)
        have hc' : ∀ i : Fin k, HEq (big ⟨m + i.val, by simp [wm, wk]; omega⟩)
            (c' ⟨i.val, by simp⟩) := fun i ↦ heq_b1 q' c' _ (by simp)
        have hq : ∀ i : Fin m, HEq (big ⟨m + k + i.val, by simp [wm, wk]; omega⟩)
            (q ⟨i.val, by simp [wm]⟩) := fun i ↦
          heq_b2 q' c' (appendTuple q c) _
            (j := ⟨i.val, by
              simp only [wm, wk, List.length_append, List.length_replicate]
              omega⟩)
            (by simp only [List.length_replicate]) |>.trans
            (appendTuple_get_left_heq q c rfl)
        have hc : ∀ i : Fin k, HEq (big ⟨2 * m + k + i.val, by simp [wm, wk]; omega⟩)
            (c ⟨i.val, by simp [wk]⟩) := fun i ↦
          heq_b2 q' c' (appendTuple q c) _
            (j := ⟨m + i.val, by
              simp only [wm, wk, List.length_append, List.length_replicate]
              omega⟩)
            (by simp only [List.length_replicate]; omega) |>.trans
            (appendTuple_get_right_heq q c (by simp [wm]))
        let I_t := PredAssign.cons (ifpIter (stepF q_max) t) I
        have hφ₁ : evalFormula A I_t
            (shiftFormula wm (shiftFormula wk (countLiftPhi (k := k) φ))) big ↔ P q := by
          rw [evalFormula_shiftFormula, evalFormula_shiftFormula, evalFormula_countLiftPhi]
        refine and_congr ?_ ?_
        · refine Iff.trans (iff_of_eq (congrArg (ifpIter (stepF q_max) t) ?_)) (ih q' c')
          funext i
          exact evalTerm_varAt_heq (sig := sig) A I_t _ _ big (by
            by_cases hi : i.val < m
            · let j : Fin (List.replicate m VarSort.numb).length :=
                ⟨i.val, by simp only [List.length_replicate]; exact hi⟩
              exact HEq.trans (b := q' j)
                (appendTuple_get_left_heq q' (appendTuple c' rest) (j := j) rfl)
                (appendTuple_get_left_heq q' c' (i := i) (j := j) rfl).symm
            · have hi' : i.val < m + k := by
                have : i.val < W.length := i.isLt
                simp only [W, wm, wk, List.length_append, List.length_replicate] at this
                omega
              let j : Fin (List.replicate k VarSort.numb).length :=
                ⟨i.val - m, by simp only [List.length_replicate]; omega⟩
              let jr : Fin (List.replicate k VarSort.numb ++
                  ((wm ++ wk) ++ (wm ++ (List.replicate k VarSort.numb ++ Γ)))).length :=
                ⟨i.val - m, by simp only [List.length_append, List.length_replicate]; omega⟩
              exact HEq.trans (b := appendTuple c' rest jr)
                (appendTuple_get_right_heq q' (appendTuple c' rest) (j := jr)
                  (by change i.val = _; dsimp only [jr]; simp only [List.length_replicate]; omega))
                (HEq.trans (b := c' j)
                  (appendTuple_get_left_heq c' rest (i := jr) (j := j) rfl)
                  (appendTuple_get_right_heq q' c' (i := i) (j := j)
                    (by dsimp only [j]; simp only [List.length_replicate]; omega)).symm))
        · rw [(evalFormula_placeReplicate2 I_t (tupleIsSuccFormula (sig := sig) m) 0 (m + k)
              _ _ _ _ big q' q hq' hq).trans (evalFormula_tupleIsSuccFormula A I_t m q' q),
            hφ₁,
            (evalFormula_placeReplicate2 I_t (tupleIsSuccFormula (sig := sig) k) m (2 * m + k)
              _ _ _ _ big c' c hc' hc).trans (evalFormula_tupleIsSuccFormula A I_t k c' c),
            (evalFormula_placeReplicate2 I_t (tupleEqFormula (sig := sig) k) m (2 * m + k)
              _ _ _ _ big c' c hc' hc).trans (evalFormula_tupleEqFormula A I_t k c' c)]
      rw [ih q c, hbase, hrec]; constructor
      · rintro (⟨hlt, hcnt⟩ | ⟨hqz, hcnt⟩ | ⟨c', q', ⟨hlt, hcnt⟩, hsq, ⟨hp, hsc⟩ | ⟨hnp, rfl⟩⟩)
        · exact ⟨by omega, hcnt⟩
        · exact ⟨by omega, hcnt⟩
        · refine ⟨by omega, ?_⟩
          dsimp only [cntLe] at hcnt ⊢
          rw [cntLe_step_eq P hsq]; simp only [hp, ↓reduceIte]
          rw [← hsc, hcnt]
        · refine ⟨by omega, ?_⟩
          dsimp only [cntLe] at hcnt ⊢
          rw [cntLe_step_eq P hsq]; simp only [hnp, ↓reduceIte]; exact hcnt
      · rintro ⟨hlt, hcnt⟩; rcases Nat.eq_zero_or_pos (numbTupleVal q) with h0 | hpos
        · exact .inr (.inl ⟨h0, hcnt⟩)
        · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          have hrlt : r < (Fintype.card A + 1) ^ m := lt_trans (by omega) (numbTupleVal_lt q)
          let q' := natToNumbTuple A m r
          have hsq : numbTupleVal q' + 1 = numbTupleVal q := by
            simp [q', numbTupleVal_natToNumbTuple hrlt, hr]
          have hstep := cntLe_step_eq P hsq
          have hle_c : cntLe (numbTupleVal q') ≤ numbTupleVal c := by
            rw [hcnt]; dsimp only [cntLe]; rw [hstep]
            by_cases hp : P q
            · simp only [hp, ↓reduceIte]; exact Nat.le_succ _
            · simp only [hp, ↓reduceIte]; exact le_rfl
          have hclt : cntLe (numbTupleVal q') < (Fintype.card A + 1) ^ k :=
            lt_of_le_of_lt hle_c (numbTupleVal_lt c)
          let c' := natToNumbTuple A k (cntLe (numbTupleVal q'))
          refine .inr (.inr ⟨c', q', ⟨by simp [q', numbTupleVal_natToNumbTuple hrlt]; omega,
            numbTupleVal_natToNumbTuple hclt⟩, hsq, ?_⟩)
          by_cases hp : P q
          · left; refine ⟨hp, ?_⟩
            rw [numbTupleVal_natToNumbTuple hclt]; dsimp [cntLe] at hcnt ⊢
            rw [hstep] at hcnt; simp only [hp, ↓reduceIte] at hcnt; exact hcnt.symm
          · right; refine ⟨hp, numbTupleVal_injective ?_⟩
            rw [numbTupleVal_natToNumbTuple hclt]; dsimp [cntLe] at hcnt ⊢
            rw [hstep] at hcnt; simp only [hp, ↓reduceIte] at hcnt; exact hcnt.symm
  have hM : 0 < (Fintype.card A + 1) ^ m := pow_pos (Nat.succ_pos _) m
  let q_top : Tuple A wm := natToNumbTuple A m ((Fintype.card A + 1) ^ m - 1)
  have hq_top_val : numbTupleVal q_top = (Fintype.card A + 1) ^ m - 1 :=
    numbTupleVal_natToNumbTuple (Nat.sub_lt hM Nat.one_pos)
  have hcard : numbTupleVal q_top < Fintype.card (Tuple A W) := by
    have hc1 := Fintype.card_congr (tupleAppendEquiv A wm wk)
    simp only [Fintype.card_prod, card_tuple_replicate_numb, wm, wk] at hc1
    have hK : 1 ≤ (Fintype.card A + 1) ^ k := pow_pos (Nat.succ_pos _) k
    have hle : (Fintype.card A + 1) ^ m ≤ Fintype.card (Tuple A W) := by
      rw [hc1]; exact Nat.le_mul_of_pos_right _ hK
    omega
  have hcnt_top : cntLe (numbTupleVal q_top) = (Finset.univ.filter P).card := by
    dsimp [cntLe]; congr 1; ext q
    have hq : numbTupleVal q ≤ numbTupleVal q_top := by
      have := numbTupleVal_lt q; rw [hq_top_val]; omega
    simp [hq]
  refine ⟨fun ⟨q_max, h_and⟩ ↦ ?_, fun hμ ↦ ⟨q_top, (evalFormula_and _ _ _ _ _).mpr
    ⟨(hisMax _).mpr fun q' ↦ by
      have := numbTupleVal_lt q'; rw [hq_top_val]; omega, by
      rw [hifp, hiter, hcnt_top]; exact ⟨hcard, hμ⟩⟩⟩⟩
  rw [evalFormula_and, hisMax, hifp, hiter] at h_and
  rcases h_and with ⟨hm, hi⟩
  have hqm : q_max = q_top := numbTupleVal_injective (by
    have := hm q_top; have := numbTupleVal_lt q_max; omega)
  rw [hqm, hcnt_top] at hi; exact hi.2

private def allLtCardFormula (k : ℕ) : FPOrdFormula sig Δ (List.replicate k .numb) :=
  conjList (List.ofFn fun i : Fin k ↦ .not (atNumbIdx maxNumbFormula ⟨i.val, by simp⟩ (by simp)))

private lemma allLtCardFormula_isFO (k : ℕ) : IsFO (allLtCardFormula (sig := sig) (Δ := Δ) k) :=
  conjList_isFO fun _ h ↦ by
    rcases List.mem_ofFn.mp h with ⟨_,
      rfl⟩; exact not_isFO (mapVarFormula_isFO _ _ maxNumbFormula_isFO)

private lemma evalFormula_allLtCardFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (q : Tuple A (List.replicate k .numb)) :
    evalFormula A I (allLtCardFormula (sig := sig) k) q ↔
      ∀ i : Fin k, (tupleReplicateNumbEquiv A k q i).val < Fintype.card A := by
  simp only [allLtCardFormula, evalFormula_conjList, List.mem_ofFn, forall_exists_index]
  refine ⟨fun h i ↦ ?_, ?_⟩
  · have hi := h _ i rfl; rw [evalFormula_not, evalFormula_atNumbIdx,
    evalFormula_maxNumbFormula] at hi
    change (numbFin (cast _ (q ⟨i.val, by simp⟩))).val ≠ Fintype.card A at hi
    rw [numbFin_heq_replicate q i (cast_heq _ _).symm] at hi
    have hlt := (tupleReplicateNumbEquiv A k q i).isLt; omega
  · rintro h _ i rfl
    rw [evalFormula_not, evalFormula_atNumbIdx, evalFormula_maxNumbFormula]
    change (numbFin (cast _ (q ⟨i.val, by simp⟩))).val ≠ Fintype.card A
    rw [numbFin_heq_replicate q i (cast_heq _ _).symm]; exact Nat.ne_of_lt (h i)

/-- `FP`/`FPC` formula over `List.replicate k .numb` asserting `numbTupleVal μ = |A|^k`. -/
def tupleEqCardPowFormula : (k : ℕ) → FPOrdFormula sig Δ (List.replicate k .numb)
  | 0 => .falsum
  | k' + 1 => castCtxFormula (List.append_nil _) (countNumbTupleFormula (k' + 1) (k' + 1)
      (castCtxFormula (List.append_nil _).symm (allLtCardFormula (k' + 1))))

lemma tupleEqCardPowFormula_isFP (k : ℕ) : IsFP (tupleEqCardPowFormula (sig := sig) (Δ := Δ) k) :=
  match k with
  | 0 => falsum_isFrag
  | _ + 1 => castCtxFormula_isFP _ (countNumbTupleFormula_isFP _ _
      (castCtxFormula_isFO _ (allLtCardFormula_isFO _)).toIsFP)

lemma tupleEqCardPowFormula_isFPC (k : ℕ) : IsFPC (tupleEqCardPowFormula (sig := sig) (Δ := Δ) k) :=
  (tupleEqCardPowFormula_isFP k).toIsFPC

lemma evalFormula_tupleEqCardPowFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (μ : Tuple A (List.replicate k .numb)) :
    evalFormula A I (tupleEqCardPowFormula (sig := sig) k) μ ↔
      numbTupleVal μ = (Fintype.card A) ^ k := by
  cases k with
  | zero =>
    simp only [tupleEqCardPowFormula, evalFormula_falsum, pow_zero]
    rw [numbTupleVal_zero]; exact ⟨False.elim, fun h ↦ by omega⟩
  | succ k' =>
    classical
    let wk' := List.replicate (k' + 1) VarSort.numb
    have hcast : cast (congrArg (Tuple A) (List.append_nil wk').symm) μ =
        appendTuple μ nilTuple := by
      ext i
      refine eq_of_heq ((cast_tuple_heq (List.append_nil wk').symm μ i).trans
        (appendTuple_get_left_heq μ nilTuple rfl).symm)
    rw [tupleEqCardPowFormula, evalFormula_castCtxFormula, hcast, evalFormula_countNumbTupleFormula]
    have hcard : (Finset.univ.filter fun q : Tuple A wk' ↦
        evalFormula A I
          (castCtxFormula (List.append_nil wk').symm (allLtCardFormula (sig := sig) (k' + 1)))
          (appendTuple q nilTuple)).card = (Fintype.card A) ^ (k' + 1) := by
      let P := fun q : Tuple A wk' ↦
        ∀ i : Fin (k' + 1), (tupleReplicateNumbEquiv A (k' + 1) q i).val < Fintype.card A
      have hfil : Finset.univ.filter
          (fun q ↦ evalFormula A I
            (castCtxFormula (List.append_nil wk').symm (allLtCardFormula (sig := sig) (k' + 1)))
            (appendTuple q nilTuple)) = Finset.univ.filter P := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [evalFormula_castCtxFormula (sig := sig),
          show cast (congrArg (Tuple A) (List.append_nil wk'))
            (appendTuple q nilTuple) = q from by
          ext i; refine eq_of_heq ((cast_tuple_heq (List.append_nil wk') _ i).trans
            (appendTuple_get_left_heq q nilTuple rfl)), evalFormula_allLtCardFormula]
      rw [hfil]
      have hbij : (Finset.univ.filter P).card =
          (Finset.univ : Finset (Fin (k' + 1) → Fin (Fintype.card A))).card := by
        refine Finset.card_bij
          (fun q hq i ↦ ⟨(tupleReplicateNumbEquiv A (k' + 1) q i).val,
            (Finset.mem_filter.mp hq).2 i⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun q₁ _ q₂ _ h ↦ (tupleReplicateNumbEquiv A (k' + 1)).injective
            (funext fun i ↦ Fin.ext
              (congrArg (Fin.val : Fin (Fintype.card A) → ℕ) (congrFun h i))))
          (fun f _ ↦ ?_)
        let g : Fin (k' + 1) → Fin (Fintype.card A + 1) :=
          fun i ↦ ⟨(f i).val, Nat.lt_succ_of_lt (f i).isLt⟩
        refine ⟨(tupleReplicateNumbEquiv A (k' + 1)).symm g, ?_, by funext i; ext; simp [g]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Equiv.apply_symm_apply]
        intro i; exact (f i).isLt
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hcard]

/-- `FP`/`FPC` formula over `List.replicate k .numb` asserting `numbTupleVal μ < |A|^k`. -/
def tupleLtCardPowFormula : (k : ℕ) → FPOrdFormula sig Δ (List.replicate k .numb)
  | 0 => topFormula
  | k' + 1 =>
    let wk : List VarSort := List.replicate (k' + 1) .numb
    let hmem : ∀ x ∈ wk ++ wk, x = .numb := by simp [wk]
    exTuple wk (.and (weakenRightFormula wk wk (tupleEqCardPowFormula (k' + 1)))
      (placeReplicate2 (Γ := wk ++ wk) (tupleLexLtFormula (k' + 1)) (k' + 1) 0
        (by simp only [wk, List.length_append, List.length_replicate]; omega)
        (by simp only [wk, List.length_append, List.length_replicate]; omega)
        (fun _ ↦ hmem _ (List.getElem_mem _)) (fun _ ↦ hmem _ (List.getElem_mem _))))

lemma tupleLtCardPowFormula_isFP (k : ℕ) : IsFP (tupleLtCardPowFormula (sig := sig) (Δ := Δ) k) :=
  match k with
  | 0 => topFormula_isFP
  | _ + 1 => exTuple_isFP (and_isFP (weakenRightFormula_isFP _ _ (tupleEqCardPowFormula_isFP _))
      (placeReplicate2_isFrag _ _ _ _ _ _ (tupleLexLtFormula_isFO _).toIsFP))

lemma tupleLtCardPowFormula_isFPC (k : ℕ) : IsFPC (tupleLtCardPowFormula (sig := sig) (Δ := Δ) k) :=
  (tupleLtCardPowFormula_isFP k).toIsFPC

lemma evalFormula_tupleLtCardPowFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (k : ℕ) (μ : Tuple A (List.replicate k .numb)) :
    evalFormula A I (tupleLtCardPowFormula (sig := sig) k) μ ↔
      numbTupleVal μ < (Fintype.card A) ^ k := by
  cases k with
  | zero => simp [tupleLtCardPowFormula]
  | succ k' =>
    simp only [tupleLtCardPowFormula, evalFormula_exTuple, evalFormula_and,
      evalFormula_weakenRightFormula, evalFormula_tupleEqCardPowFormula]
    have hlt : ∀ (ν : Tuple A (List.replicate (k' + 1) .numb)) {h₁ h₂ hs₁ hs₂},
        evalFormula A I
            (placeReplicate2 (tupleLexLtFormula (sig := sig) (k' + 1)) (k' + 1) 0 h₁ h₂ hs₁ hs₂)
            (appendTuple ν μ) ↔ numbTupleVal μ < numbTupleVal ν := fun ν ↦
      (evalFormula_placeReplicate2 I _ (k' + 1) 0 _ _ _ _ _ μ ν
        (fun i ↦ appendTuple_get_right_heq ν μ (by simp))
        (fun i ↦ appendTuple_get_left_heq ν μ (Nat.zero_add i.val))).trans
        (evalFormula_tupleLexLtFormula A I (k' + 1) μ ν)
    refine ⟨fun ⟨ν, heq, hlt'⟩ ↦ by rw [hlt] at hlt'; omega, fun h ↦ ?_⟩
    have hpow : (Fintype.card A) ^ (k' + 1) < (Fintype.card A + 1) ^ (k' + 1) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero k')
    refine ⟨natToNumbTuple A (k' + 1) ((Fintype.card A) ^ (k' + 1)),
      numbTupleVal_natToNumbTuple hpow, ?_⟩
    rw [hlt, numbTupleVal_natToNumbTuple hpow]; exact h

end Arithmetic

/-! ### Group-Order Membership Test (`memClosureOrdF`, `SubgroupComputation.tex:127`) -/

lemma natCard_subgroup_perm_lt_two_pow {A : Type u} [Fintype A] (wt : List VarSort)
    (H : Subgroup (Equiv.Perm (Tuple A wt))) :
    Nat.card H < 2 ^ ((Fintype.card A + 1) ^ (2 * wt.length)) := by
  classical
  let n := Fintype.card A; let m := wt.length; let K := (n + 1) ^ m
  have hKpos : 1 ≤ K := pow_pos (Nat.succ_pos n) m
  have hN_le : Fintype.card (Tuple A wt) ≤ K := by
    change Fintype.card (∀ i : Fin wt.length, SortVal A (wt[i])) ≤ K
    rw [Fintype.card_pi]
    calc ∏ i : Fin m, Fintype.card (SortVal A (wt[i]))
        ≤ ∏ _ : Fin m, (n + 1) := Finset.prod_le_prod fun i _ ↦ by
          cases wt[i] with
          | elem => exact Nat.le_succ _
          | numb => change Fintype.card (ULift (Fin (n + 1))) ≤ n + 1; simp
      _ = (n + 1) ^ m := by simp
  have hcard_H : Nat.card H ≤ (Fintype.card (Tuple A wt)).factorial := by
    calc Nat.card H ≤ Nat.card (Equiv.Perm (Tuple A wt)) :=
          Nat.card_le_card_of_injective (Subtype.val : H → _) Subtype.val_injective
      _ = Fintype.card (Equiv.Perm (Tuple A wt)) := Nat.card_eq_fintype_card
      _ = (Fintype.card (Tuple A wt)).factorial := Fintype.card_perm
  have hfact_pow : ∀ r : ℕ, r.factorial ≤ r ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left _ (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ r) r))
  calc Nat.card H ≤ (Fintype.card (Tuple A wt)).factorial := hcard_H
    _ ≤ K.factorial := Nat.factorial_le hN_le
    _ ≤ K ^ K := hfact_pow K
    _ < (2 ^ K) ^ K := Nat.pow_lt_pow_left Nat.lt_two_pow_self (Nat.ne_of_gt hKpos)
    _ = 2 ^ (K * K) := (pow_mul 2 K K).symm
    _ = 2 ^ ((n + 1) ^ (2 * m)) := by rw [← pow_add, two_mul]

private def memUnionFormula {sig : TypedRelSig.{v}} {Δ : List (List VarSort)}
    {wp wt Γ : List VarSort}
    (φ_S : FPOrdFormula sig Δ ((wp ++ (wt ++ wt)) ++ Γ))
    (φ_σ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)) :
    FPOrdFormula sig Δ ((([.numb] ++ wp) ++ (wt ++ wt)) ++ Γ) :=
  let tag0 : FPOrdFormula sig Δ ((([.numb] ++ wp) ++ (wt ++ wt)) ++ Γ) :=
    atNumbIdx zeroNumb ⟨0, by simp⟩ rfl
  let φ_S_ext : FPOrdFormula sig Δ ((([.numb] ++ wp) ++ (wt ++ wt)) ++ Γ) :=
    shiftFormula [.numb] φ_S
  let φ_σ_ext : FPOrdFormula sig Δ ((([.numb] ++ wp) ++ (wt ++ wt)) ++ Γ) :=
    castCtxFormula (List.append_assoc (.numb :: wp) (wt ++ wt) Γ).symm
      (shiftFormula (.numb :: wp) φ_σ)
  .or (.and tag0 φ_S_ext) (.and (.not tag0) φ_σ_ext)

private lemma evalFormula_memUnionFormula {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {Δ : List (List VarSort)} {wp wt Γ : List VarSort}
    (I : PredAssign A Δ) (φ_S : FPOrdFormula sig Δ ((wp ++ (wt ++ wt)) ++ Γ))
    (φ_σ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)) (v : Tuple A Γ) (b : SortVal A .numb)
    (p : Tuple A wp) (st : Tuple A (wt ++ wt)) :
    evalFormula A I (memUnionFormula φ_S φ_σ) (appendTuple (appendTuple (consTuple b p) st) v) ↔
      ((numbFin b).val = 0 ∧ evalFormula A I φ_S (appendTuple (appendTuple p st) v)) ∨
      ((numbFin b).val ≠ 0 ∧ evalFormula A I φ_σ (appendTuple st v)) := by
  let u : Tuple A ((([.numb] ++ wp) ++ (wt ++ wt)) ++ Γ) :=
    appendTuple (appendTuple (consTuple b p) st) v
  have happ : u = consTuple b (appendTuple (appendTuple p st) v) := by
    dsimp only [u]
    rw [← consTuple_appendTuple b p st, ← consTuple_appendTuple b (appendTuple p st) v]
  have htag : evalFormula A I (atNumbIdx (sig := sig) (Δ := Δ)
      (Γ := ((([.numb] ++ wp) ++ (wt ++ wt)) ++ Γ)) zeroNumb ⟨0, by simp⟩ rfl)
      u ↔ (numbFin b).val = 0 := by
    rw [evalFormula_atNumbIdx, evalFormula_zeroNumb, happ]; rfl
  have hS : evalFormula A I (shiftFormula [.numb] φ_S) u ↔
      evalFormula A I φ_S (appendTuple (appendTuple p st) v) := by
    have hu : (u : Tuple A ([.numb] ++ ((wp ++ (wt ++ wt)) ++ Γ))) =
        appendTuple (consTuple b nilTuple) (appendTuple (appendTuple p st) v) := by
      rw [happ]; ext ⟨i, hi⟩; cases i <;> rfl
    rw [hu]
    exact evalFormula_shiftFormula A I [.numb] φ_S (consTuple b nilTuple)
      (appendTuple (appendTuple p st) v)
  have hsig : evalFormula A I (castCtxFormula (List.append_assoc (.numb :: wp) (wt ++ wt) Γ).symm
      (shiftFormula (.numb :: wp) φ_σ)) u ↔
      evalFormula A I φ_σ (appendTuple st v) := by
    dsimp only [u]
    rw [evalFormula_castCtxFormula, appendTuple_assoc]
    exact evalFormula_shiftFormula A I (.numb :: wp) φ_σ (consTuple b p) (appendTuple st v)
  change evalFormula A I (memUnionFormula φ_S φ_σ) u ↔ _
  simp only [memUnionFormula, evalFormula_or, evalFormula_and, evalFormula_not, htag, hS, hsig]

/-- `FP + ord` formula testing `σ ∈ ⟨S⟩` by comparing all binary bits of `|⟨S ∪ {σ}⟩|`
and `|⟨S⟩|` (`SubgroupComputation.tex:127`, Dahan Lemma III.3). -/
def memClosureOrdF {sig : TypedRelSig.{v}} {Δ : List (List VarSort)} {wp wt Γ : List VarSort}
    (φ_S : FPOrdFormula sig Δ ((wp ++ (wt ++ wt)) ++ Γ))
    (φ_σ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)) : FPOrdFormula sig Δ Γ :=
  let wb : List VarSort := List.replicate (2 * wt.length) .numb
  let hmw : ∀ x ∈ wb, x = .numb := by simp [wb]
  let ts : Fin (2 * wt.length) → FPOrdTerm sig Δ (wb ++ Γ) .numb := fun i ↦
    numbVar ⟨i.val, by simp only [wb, List.length_append, List.length_replicate]; omega⟩
      (getElem_append_left_numb hmw _ (by simp only [wb, List.length_replicate]; omega))
  .or (.not exElem) (allTuple wb (iffFormula
    (.ord wp wt (weakenMidFormula (wp ++ (wt ++ wt)) wb Γ φ_S) ts)
    (.ord (.numb :: wp) wt (weakenMidFormula ((.numb :: wp) ++ (wt ++ wt)) wb Γ
      (memUnionFormula φ_S φ_σ)) ts)))

theorem evalFormula_memClosureOrdF {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {Δ : List (List VarSort)} {wp wt Γ : List VarSort}
    (I : PredAssign A Δ) (φ_S : FPOrdFormula sig Δ ((wp ++ (wt ++ wt)) ++ Γ))
    (φ_σ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)) (v : Tuple A Γ)
    {σ : Equiv.Perm (Tuple A wt)}
    (hσ : IsPermGraph (fun st ↦ evalFormula A I φ_σ (appendTuple st v)) σ) :
    evalFormula A I (memClosureOrdF φ_S φ_σ) v ↔
      σ ∈ groupSpan (fun pst ↦ evalFormula A I φ_S (appendTuple pst v)) := by
  classical
  let R_S : Tuple A (wp ++ (wt ++ wt)) → Prop := fun pst ↦ evalFormula A I φ_S (appendTuple pst v)
  let wb : List VarSort := List.replicate (2 * wt.length) .numb
  rw [memClosureOrdF, evalFormula_or, evalFormula_not, evalFormula_exElem]
  by_cases hA : Nonempty A
  · simp only [hA, not_true_eq_false, false_or, evalFormula_allTuple, evalFormula_iff,
      evalFormula_ord]
    let R_U : Tuple A ((.numb :: wp) ++ (wt ++ wt)) → Prop :=
      fun pst ↦ evalFormula A I (memUnionFormula φ_S φ_σ) (appendTuple pst v)
    have hR_U : ∀ (b : SortVal A .numb) (p : Tuple A wp) (st : Tuple A (wt ++ wt)),
        R_U (appendTuple (consTuple b p) st) ↔
          ((numbFin b).val = 0 ∧ R_S (appendTuple p st)) ∨
          ((numbFin b).val ≠ 0 ∧ evalFormula A I φ_σ (appendTuple st v)) := fun b p st ↦
      evalFormula_memUnionFormula A I φ_S φ_σ v b p st
    have hle : groupSpan R_S ≤ groupSpan R_U := by
      rw [groupSpan_def, groupSpan_def, Subgroup.closure_le]
      rintro g ⟨p, hp⟩; refine Subgroup.subset_closure ?_; rw [mem_definedPermSet_iff]
      let c₀ : SortVal A .numb := mkNumb ⟨0, Nat.succ_pos _⟩
      refine ⟨consTuple c₀ p, fun s t ↦ ?_⟩
      dsimp only
      rw [hR_U c₀ p (appendTuple s t)]
      simpa [c₀] using hp s t
    have hσU : σ ∈ groupSpan R_U := by
      refine Subgroup.subset_closure ?_; rw [mem_definedPermSet_iff]
      obtain ⟨dp⟩ := tuple_nonempty_of_nonempty (A := A) wp
      let c₁ : SortVal A .numb := mkNumb ⟨1, by have := Fintype.card_pos (α := A); omega⟩
      have hc₁ : (numbFin c₁).val ≠ 0 := by simp [c₁]
      refine ⟨consTuple c₁ dp, fun s t ↦ ?_⟩
      dsimp only
      rw [hR_U c₁ dp (appendTuple s t)]
      simpa [hc₁] using hσ s t
    have hmem_iff : (∀ μ : Tuple A wb,
        Nat.testBit (Nat.card (groupSpan R_S)) (numbTupleVal μ) =
        Nat.testBit (Nat.card (groupSpan R_U)) (numbTupleVal μ)) ↔
        Nat.card (groupSpan R_S) = Nat.card (groupSpan R_U) := by
      refine ⟨fun h ↦ Nat.eq_of_testBit_eq fun b ↦ ?_, fun h μ ↦ by rw [h]⟩
      by_cases hb : b < (Fintype.card A + 1) ^ (2 * wt.length)
      · simpa [numbTupleVal_natToNumbTuple hb] using h (natToNumbTuple A (2 * wt.length) b)
      · have hb1 := Nat.testBit_lt_two_pow
          ((natCard_subgroup_perm_lt_two_pow wt (groupSpan R_S)).trans_le
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb)))
        have hb2 := Nat.testBit_lt_two_pow
          ((natCard_subgroup_perm_lt_two_pow wt (groupSpan R_U)).trans_le
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb)))
        rw [hb1, hb2]
    have hmw : ∀ x ∈ wb, x = .numb := by simp [wb]
    let ts_b : Fin (2 * wt.length) → FPOrdTerm sig Δ (wb ++ Γ) .numb := fun i ↦
      numbVar
        ⟨i.val, by
          simp only [wb, List.length_append, List.length_replicate]
          omega⟩
        (getElem_append_left_numb hmw _ (by
          simp only [wb, List.length_replicate]
          omega))
    have hlhs : (∀ μ : Tuple A wb,
        (Nat.testBit (Nat.card (groupSpan (wp := wp) (wt := wt) (fun pst ↦
          evalFormula A I (weakenMidFormula (wp ++ (wt ++ wt)) wb Γ φ_S)
            (appendTuple pst (appendTuple μ v)))))
          (tupleVal (Fintype.card A)
            (fun i ↦ numbFin (evalTerm A I (ts_b i) (appendTuple μ v)))) = true ↔
        Nat.testBit (Nat.card (groupSpan (wp := .numb :: wp) (wt := wt) (fun pst ↦
          evalFormula A I (weakenMidFormula ((.numb :: wp) ++ (wt ++ wt)) wb Γ
            (memUnionFormula φ_S φ_σ)) (appendTuple pst (appendTuple μ v)))))
          (tupleVal (Fintype.card A)
            (fun i ↦ numbFin (evalTerm A I (ts_b i) (appendTuple μ v)))) =
            true)) ↔
        (∀ μ : Tuple A wb, Nat.testBit (Nat.card (groupSpan R_S)) (numbTupleVal μ) =
          Nat.testBit (Nat.card (groupSpan R_U)) (numbTupleVal μ)) := by
      refine forall_congr' fun μ ↦ ?_
      have hpos : tupleVal (Fintype.card A) (fun i ↦ numbFin (evalTerm A I (ts_b i)
          (appendTuple μ v))) = numbTupleVal μ := by
        rw [numbTupleVal_def]; congr 1; funext i
        let j : Fin wb.length := ⟨i.val, by simp only [wb, List.length_replicate]; exact i.isLt⟩
        have hev : evalTerm A I (ts_b i) (appendTuple μ v) =
            cast (congrArg (SortVal A) (by simp [wb, j])) (μ j) := by
          dsimp only [ts_b]
          exact evalTerm_varAt_heq A I _ _ _
            ((appendTuple_get_left_heq μ v (j := j) rfl).trans (cast_heq _ _).symm)
        rw [hev]
        exact numbFin_heq_replicate μ i (cast_heq _ _).symm
      have hS' : (fun pst ↦ evalFormula A I (weakenMidFormula (wp ++ (wt ++ wt)) wb Γ φ_S)
          (appendTuple pst (appendTuple μ v))) = R_S := funext fun pst ↦
        propext (evalFormula_weakenMidFormula A I _ wb Γ φ_S pst μ v)
      have hU' : (fun pst ↦ evalFormula A I (weakenMidFormula ((.numb :: wp) ++ (wt ++ wt)) wb Γ
          (memUnionFormula φ_S φ_σ)) (appendTuple pst (appendTuple μ v))) = R_U :=
        funext fun pst ↦ propext (evalFormula_weakenMidFormula A I _ wb Γ _ pst μ v)
      rw [hpos, hS', hU']; exact Bool.coe_iff_coe
    rw [hlhs, hmem_iff]
    refine ⟨fun hcard ↦ by rw [Subgroup.eq_of_le_of_card_ge hle hcard.ge]; exact hσU, fun hσS ↦ ?_⟩
    have hge : groupSpan R_U ≤ groupSpan R_S := by
      rw [groupSpan_def, Subgroup.closure_le]
      rintro g ⟨p', hp'⟩
      let b := p' ⟨0, by simp⟩; let p : Tuple A wp := fun i ↦ p' i.succ
      have hp'eq : p' = consTuple b p := by ext ⟨i, hi⟩; cases i <;> rfl
      rw [hp'eq] at hp'
      by_cases hb : (numbFin b).val = 0
      · refine Subgroup.subset_closure ?_; rw [mem_definedPermSet_iff]
        refine ⟨p, fun s t ↦ ?_⟩
        have h1 : R_U (appendTuple (consTuple b p) (appendTuple s t)) ↔ g s = t := hp' s t
        rw [hR_U b p (appendTuple s t)] at h1
        simpa [hb] using h1
      · have hg_graph : IsPermGraph (fun st ↦ evalFormula A I φ_σ (appendTuple st v)) g := by
          intro s t
          have h1 : R_U (appendTuple (consTuple b p) (appendTuple s t)) ↔ g s = t := hp' s t
          rw [hR_U b p (appendTuple s t)] at h1
          simpa [hb] using h1
        rw [isPermGraph_unique hg_graph hσ]
        exact hσS
    rw [le_antisymm hle hge]
  · have hE : IsEmpty A := not_nonempty_iff.mp hA
    simp only [hA, not_false_eq_true, true_or, true_iff]
    have hsub : Subsingleton (Equiv.Perm (Tuple A wt)) :=
      ⟨fun σ₁ σ₂ ↦ Equiv.ext fun x ↦ by
        ext i; exact @Subsingleton.elim _ (sortVal_subsingleton_of_isEmpty hE (wt[i])) _ _⟩
    rw [@Subsingleton.elim _ hsub σ 1]; exact one_mem _

/-- At `|A| = 1` and `wt = [.numb, .numb, .numb]`, `|Sym(A^wt)| = 8! = 40320` has bit `15` set,
whereas the literal base-`|A|` index sum `∑ i : Fin 6, 1 ^ (5 - i) * μ_i` (`prelim.tex:96`) is
bounded above by `6 < 15`. Using base-`(|A| + 1)` `tupleVal` (`prelim.tex:29`) yields range
`0 .. 63` while remaining `FPC`-interdefinable with base-`|A|` for `|A| ≥ 2`. -/
lemma ord_base_card_one_insufficient :
    Nat.testBit (Nat.card (Equiv.Perm (Tuple (Fin 1) [.numb, .numb, .numb]))) 15 = true ∧
    ∀ μ : Fin (2 * 3) → Fin (Fintype.card (Fin 1) + 1),
      (∑ i : Fin (2 * 3), (Fintype.card (Fin 1)) ^ (2 * 3 - 1 - i.val) * (μ i).val) < 15 := by
  refine ⟨?_, fun μ ↦ ?_⟩
  · have hcard : Nat.card (Equiv.Perm (Tuple (Fin 1) [.numb, .numb, .numb])) = 40320 := by
      change Nat.card (Equiv.Perm (Tuple (Fin 1) (List.replicate 3 .numb))) = 40320
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_tuple_replicate_numb]
      decide
    rw [hcard]; decide
  · have hle : ∀ i : Fin 6, (Fintype.card (Fin 1)) ^ (5 - i.val) * (μ i).val ≤ 1 := fun i ↦ by
      have h1 : (μ i).val ≤ 1 := by have := (μ i).isLt; simp at this; omega
      simpa using h1
    have hsum := Finset.sum_le_sum fun (i : Fin 6) (_ : i ∈ Finset.univ) ↦ hle i
    simp at hsum ⊢; omega

end Papers.arxiv_2609_00499
