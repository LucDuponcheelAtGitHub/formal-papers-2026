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

public import Papers.arxiv_2609_00499.FPCSubst

/-!
# Tuple Placement Helpers and Simultaneous 3-ary Fixed Points (`sifp3`)

Shared context-placement helpers (`placeBinary`, `placeReplicate`, `placeReplicate2`,
`placeReplicate3`, `atNumbIdx`, `eqSlice`, `exElem`) and compilation of simultaneous 3-ary
inflationary fixed points (`sifp3_1`, `sifp3_2`, `sifp3Third`, `appendix.tex:149`) to single `ifp`
over `FPOrdFormula`, valid uniformly for all finite domains including empty domains.
-/

public section

namespace Papers.arxiv_2609_00499

universe u v

/-! ### Domain Cardinality & Context Placement Utilities -/

lemma tuple_nonempty_of_nonempty {A : Type u} [Fintype A] [Nonempty A] (w : List VarSort) :
    Nonempty (Tuple A w) := by
  have : ∀ i : Fin w.length, Nonempty (SortVal A (w[i])) := fun i ↦ by
    cases w[i] with
    | elem => exact ‹Nonempty A›
    | numb => exact ⟨mkNumb ⟨0, Nat.succ_pos _⟩⟩
  exact ⟨fun i ↦ Classical.arbitrary _⟩

lemma sortVal_subsingleton_of_isEmpty {A : Type u} [Fintype A] (hA : IsEmpty A) :
    ∀ s : VarSort, Subsingleton (SortVal A s)
  | .elem => ⟨fun a _ ↦ hA.elim a⟩
  | .numb => ⟨fun x y ↦ numbFin_injective (Fin.ext (by
      have hx := (numbFin x).isLt; have hy := (numbFin y).isLt
      have h0 : Fintype.card A = 0 := Fintype.card_eq_zero; omega))⟩

lemma card_tuple_le_one_of_isEmpty {A : Type u} [Fintype A] (hA : IsEmpty A) (w : List VarSort) :
    Fintype.card (Tuple A w) ≤ 1 :=
  Fintype.card_le_one_iff_subsingleton.mpr ⟨fun _ _ ↦ funext fun i ↦
    @Subsingleton.elim _ (sortVal_subsingleton_of_isEmpty hA (w[i])) _ _⟩

lemma numbTupleVal_injective {A : Type u} [Fintype A] {k : ℕ} :
    Function.Injective (numbTupleVal (A := A) (k := k)) :=
  fun _ _ h ↦ (tupleReplicateNumbEquiv A k).injective (tupleVal_injective (Fintype.card A) k h)

lemma numbFin_heq_replicate {A : Type u} [Fintype A] {k : ℕ}
    (μ : Tuple A (List.replicate k VarSort.numb)) (i : Fin k) {x : SortVal A .numb}
    (hx : HEq (μ ⟨i.val, by simp⟩) x) : numbFin x = tupleReplicateNumbEquiv A k μ i := by
  rw [tupleReplicateNumbEquiv_apply]; congr 1; exact eq_of_heq (hx.symm.trans (cast_heq _ _).symm)

section Place
variable {sig : TypedRelSig.{v}} {Δ : List (List VarSort)}

/-- Shorthand for a numerical variable term at index `i` in context `Γ`. -/
@[expose] def numbVar {Γ : List VarSort} (i : Fin Γ.length) (hi : Γ[i] = .numb) :
    FPOrdTerm sig Δ Γ .numb := varAt i hi

lemma evalTerm_numbVar_heq {A : Type u} [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) {Γ : List VarSort} (i : Fin Γ.length) (hi : Γ[i] = .numb)
    (v : Tuple A Γ) {x : SortVal A .numb} (hx : HEq (v i) x) :
    evalTerm A I (numbVar (sig := sig) i hi) v = x :=
  evalTerm_varAt_heq A I i hi v hx

/-- Contiguous slice index block `[offset, offset + k)` in `Fin len`. -/
@[expose] def blockFin (offset k : ℕ) {len : ℕ} (h : offset + k ≤ len) : Fin k → Fin len :=
  fun i ↦ ⟨offset + i.val, by omega⟩

lemma getElem_all_numb {l : List VarSort} (hl : ∀ x ∈ l, x = .numb) (i : Fin l.length) :
    l[i] = .numb := hl _ (List.getElem_mem i.isLt)

lemma getElem_append_left_numb {pre suf : List VarSort} (hp : ∀ x ∈ pre, x = .numb)
    (i : Fin (pre ++ suf).length) (hi : i.val < pre.length) : (pre ++ suf)[i] = .numb := by
  simp only [Fin.getElem_fin]; rw [List.getElem_append_left hi]; exact hp _ (List.getElem_mem hi)

lemma getElem_append2_left {α : Type*} (a b c : List α) (i : Fin (a ++ b).length) :
    (a ++ (b ++ c))[i.val]'(by
      have hi := i.isLt; simp only [List.length_append] at hi ⊢; omega) = (a ++ b)[i] := by
  have hi := i.isLt; simp only [List.length_append, Fin.getElem_fin] at hi ⊢
  by_cases h : i.val < a.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h]
  · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
      List.getElem_append_right (by omega)]

/-- Concatenate two index maps into `Γ` across `w₁ ++ w₂`. -/
@[expose] def pairIdx {w₁ w₂ Γ : List VarSort} (p₁ : Fin w₁.length → Fin Γ.length)
    (p₂ : Fin w₂.length → Fin Γ.length) (i : Fin (w₁ ++ w₂).length) : Fin Γ.length :=
  if h : i.val < w₁.length then p₁ ⟨i.val, h⟩
  else p₂ ⟨i.val - w₁.length, by have := i.isLt; simp only [List.length_append] at this; omega⟩

lemma pairIdx_sort {w₁ w₂ Γ : List VarSort} {p₁ : Fin w₁.length → Fin Γ.length}
    {p₂ : Fin w₂.length → Fin Γ.length} (hp₁ : ∀ i, Γ[p₁ i] = w₁[i])
    (hp₂ : ∀ i, Γ[p₂ i] = w₂[i]) (i : Fin (w₁ ++ w₂).length) :
    Γ[pairIdx p₁ p₂ i] = (w₁ ++ w₂)[i] := by
  by_cases h : i.val < w₁.length
  · simp [pairIdx, h, hp₁, List.getElem_append_left]
  · simp only [pairIdx, h, ↓reduceDIte]
    exact (hp₂ _).trans (List.getElem_append_right (Nat.le_of_not_lt h)).symm

lemma pairIdx_heq {A : Type u} [Fintype A] {w₁ w₂ Γ : List VarSort}
    (p₁ : Fin w₁.length → Fin Γ.length) (p₂ : Fin w₂.length → Fin Γ.length)
    (v : Tuple A Γ) (x₁ : Tuple A w₁) (x₂ : Tuple A w₂)
    (hx₁ : ∀ i, HEq (v (p₁ i)) (x₁ i)) (hx₂ : ∀ i, HEq (v (p₂ i)) (x₂ i))
    (i : Fin (w₁ ++ w₂).length) : HEq (v (pairIdx p₁ p₂ i)) (appendTuple x₁ x₂ i) := by
  by_cases h : i.val < w₁.length
  · have hp : pairIdx p₁ p₂ i = p₁ ⟨i.val, h⟩ := by simp [pairIdx, h]
    rw [hp]
    exact (hx₁ ⟨i.val, h⟩).trans (appendTuple_get_left_heq x₁ x₂ (j := ⟨i.val, h⟩) rfl).symm
  · have hi : i.val < w₁.length + w₂.length := by simpa [List.length_append] using i.isLt
    have hj : i.val - w₁.length < w₂.length := by omega
    have hp : pairIdx p₁ p₂ i = p₂ ⟨i.val - w₁.length, hj⟩ := by simp [pairIdx, h]
    rw [hp]
    exact (hx₂ ⟨i.val - w₁.length, hj⟩).trans
      (appendTuple_get_right_heq x₁ x₂ (j := ⟨i.val - w₁.length, hj⟩)
        (Nat.add_sub_of_le (Nat.le_of_not_lt h)).symm).symm

/-- Embed a formula on `w₁ ++ w₂` into `Γ` along maps `p₁` and `p₂`. -/
@[expose] def placeBinary {w₁ w₂ Γ : List VarSort} (φ : FPOrdFormula sig Δ (w₁ ++ w₂))
    (p₁ : Fin w₁.length → Fin Γ.length) (p₂ : Fin w₂.length → Fin Γ.length)
    (hp₁ : ∀ i, Γ[p₁ i] = w₁[i]) (hp₂ : ∀ i, Γ[p₂ i] = w₂[i]) : FPOrdFormula sig Δ Γ :=
  mapVarFormula (pairIdx p₁ p₂) (pairIdx_sort hp₁ hp₂) φ

lemma evalFormula_placeBinary {A : Type u} [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) {w₁ w₂ Γ : List VarSort} (φ : FPOrdFormula sig Δ (w₁ ++ w₂))
    (p₁ : Fin w₁.length → Fin Γ.length) (p₂ : Fin w₂.length → Fin Γ.length)
    (hp₁ : ∀ i, Γ[p₁ i] = w₁[i]) (hp₂ : ∀ i, Γ[p₂ i] = w₂[i])
    (v : Tuple A Γ) (x₁ : Tuple A w₁) (x₂ : Tuple A w₂)
    (hx₁ : ∀ i, HEq (v (p₁ i)) (x₁ i)) (hx₂ : ∀ i, HEq (v (p₂ i)) (x₂ i)) :
    evalFormula A I (placeBinary φ p₁ p₂ hp₁ hp₂) v ↔ evalFormula A I φ (appendTuple x₁ x₂) :=
  evalFormula_mapVarFormula_heq A I _ _ _ v (pairIdx_heq p₁ p₂ v x₁ x₂ hx₁ hx₂) φ

lemma placeBinary_isFrag {a b : Bool} {w₁ w₂ Γ : List VarSort}
    {φ : FPOrdFormula sig Δ (w₁ ++ w₂)}
    (p₁ : Fin w₁.length → Fin Γ.length) (p₂ : Fin w₂.length → Fin Γ.length)
    (hp₁ : ∀ i, Γ[p₁ i] = w₁[i]) (hp₂ : ∀ i, Γ[p₂ i] = w₂[i])
    (h : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (placeBinary φ p₁ p₂ hp₁ hp₂) :=
  mapVarFormula_isFrag _ _ h

/-- Slice index map for `k` consecutive numerical variables at offset `o`. -/
@[expose] def repIdx {k : ℕ} {Γ : List VarSort} (o : ℕ) (ho : o + k ≤ Γ.length) :
    Fin (List.replicate k VarSort.numb).length → Fin Γ.length :=
  fun i ↦ ⟨o + i.val, by have hi := i.isLt; simp only [List.length_replicate] at hi; omega⟩

lemma repSort {k : ℕ} {Γ : List VarSort} {o : ℕ} {ho : o + k ≤ Γ.length}
    (hs : ∀ i : Fin k, Γ[o + i.val]'(by omega) = .numb)
    (i : Fin (List.replicate k VarSort.numb).length) :
    Γ[repIdx o ho i] = (List.replicate k VarSort.numb)[i] := by
  have hi : i.val < k := by simpa [List.length_replicate] using i.isLt
  simpa only [repIdx, Fin.getElem_fin, List.getElem_replicate] using hs ⟨i.val, hi⟩

/-- Place a `k`-numerical formula at offset `off` inside context `Γ`. -/
@[expose] def placeReplicate {k : ℕ} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate k VarSort.numb)) (off : ℕ) (hoff : off + k ≤ Γ.length)
    (hs : ∀ i : Fin k, Γ[off + i.val]'(by omega) = .numb) : FPOrdFormula sig Δ Γ :=
  mapVarFormula (repIdx off hoff) (repSort hs) φ

lemma evalFormula_placeReplicate {A : Type u} [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) {k : ℕ} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate k VarSort.numb))
    (off : ℕ) (hoff : off + k ≤ Γ.length)
    (hs : ∀ i : Fin k, Γ[off + i.val]'(by omega) = .numb) (v : Tuple A Γ)
    (x : Tuple A (List.replicate k VarSort.numb))
    (hx : ∀ i : Fin k, HEq (v ⟨off + i.val, by omega⟩) (x ⟨i.val, by simp⟩)) :
    evalFormula A I (placeReplicate φ off hoff hs) v ↔ evalFormula A I φ x :=
  evalFormula_mapVarFormula_heq A I _ _ x v (fun ⟨i, hi⟩ ↦ hx ⟨i, by simpa using hi⟩) φ

lemma placeReplicate_isFrag {a b : Bool} {k : ℕ} {Γ : List VarSort}
    {φ : FPOrdFormula sig Δ (List.replicate k VarSort.numb)}
    (off : ℕ) (hoff : off + k ≤ Γ.length)
    (hs : ∀ i : Fin k, Γ[off + i.val]'(by omega) = .numb)
    (h : IsFormulaFrag a b φ) : IsFormulaFrag a b (placeReplicate φ off hoff hs) :=
  mapVarFormula_isFrag _ _ h

/-- Place a binary numerical-tuple formula at offsets `o₁, o₂` inside `Γ`. -/
@[expose] def placeReplicate2 {k₁ k₂ : ℕ} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate k₁ VarSort.numb ++ List.replicate k₂ VarSort.numb))
    (o₁ o₂ : ℕ) (h₁ : o₁ + k₁ ≤ Γ.length) (h₂ : o₂ + k₂ ≤ Γ.length)
    (hs₁ : ∀ i : Fin k₁, Γ[o₁ + i.val]'(by omega) = .numb)
    (hs₂ : ∀ i : Fin k₂, Γ[o₂ + i.val]'(by omega) = .numb) : FPOrdFormula sig Δ Γ :=
  placeBinary φ (repIdx o₁ h₁) (repIdx o₂ h₂) (repSort hs₁) (repSort hs₂)

lemma evalFormula_placeReplicate2 {A : Type u} [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) {k₁ k₂ : ℕ} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate k₁ VarSort.numb ++ List.replicate k₂ VarSort.numb))
    (o₁ o₂ : ℕ) (h₁ : o₁ + k₁ ≤ Γ.length) (h₂ : o₂ + k₂ ≤ Γ.length)
    (hs₁ : ∀ i : Fin k₁, Γ[o₁ + i.val]'(by omega) = .numb)
    (hs₂ : ∀ i : Fin k₂, Γ[o₂ + i.val]'(by omega) = .numb) (v : Tuple A Γ)
    (x₁ : Tuple A (List.replicate k₁ VarSort.numb))
    (x₂ : Tuple A (List.replicate k₂ VarSort.numb))
    (hx₁ : ∀ i : Fin k₁, HEq (v ⟨o₁ + i.val, by omega⟩) (x₁ ⟨i.val, by simp⟩))
    (hx₂ : ∀ i : Fin k₂, HEq (v ⟨o₂ + i.val, by omega⟩) (x₂ ⟨i.val, by simp⟩)) :
    evalFormula A I (placeReplicate2 φ o₁ o₂ h₁ h₂ hs₁ hs₂) v ↔
      evalFormula A I φ (appendTuple x₁ x₂) :=
  evalFormula_placeBinary I φ _ _ _ _ v x₁ x₂
    (fun ⟨i, hi⟩ ↦ hx₁ ⟨i, by simpa using hi⟩) (fun ⟨i, hi⟩ ↦ hx₂ ⟨i, by simpa using hi⟩)

lemma placeReplicate2_isFrag {a b : Bool} {k₁ k₂ : ℕ} {Γ : List VarSort}
    {φ : FPOrdFormula sig Δ (List.replicate k₁ VarSort.numb ++ List.replicate k₂ VarSort.numb)}
    (o₁ o₂ : ℕ) (h₁ : o₁ + k₁ ≤ Γ.length) (h₂ : o₂ + k₂ ≤ Γ.length)
    (hs₁ : ∀ i : Fin k₁, Γ[o₁ + i.val]'(by omega) = .numb)
    (hs₂ : ∀ i : Fin k₂, Γ[o₂ + i.val]'(by omega) = .numb) (h : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (placeReplicate2 φ o₁ o₂ h₁ h₂ hs₁ hs₂) :=
  mapVarFormula_isFrag _ _ h

/-- Place a ternary `k`-numerical-tuple formula at offsets `o₁, o₂, o₃` inside `Γ`. -/
@[expose] def placeReplicate3 {k : ℕ} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate k VarSort.numb ++
      (List.replicate k VarSort.numb ++ List.replicate k VarSort.numb)))
    (o₁ o₂ o₃ : ℕ) (h₁ : o₁ + k ≤ Γ.length) (h₂ : o₂ + k ≤ Γ.length) (h₃ : o₃ + k ≤ Γ.length)
    (hs₁ : ∀ i : Fin k, Γ[o₁ + i.val]'(by omega) = .numb)
    (hs₂ : ∀ i : Fin k, Γ[o₂ + i.val]'(by omega) = .numb)
    (hs₃ : ∀ i : Fin k, Γ[o₃ + i.val]'(by omega) = .numb) : FPOrdFormula sig Δ Γ :=
  placeBinary φ (repIdx o₁ h₁) (pairIdx (repIdx o₂ h₂) (repIdx o₃ h₃))
    (repSort hs₁) (pairIdx_sort (repSort hs₂) (repSort hs₃))

lemma evalFormula_placeReplicate3 {A : Type u} [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) {k : ℕ} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ (List.replicate k VarSort.numb ++
      (List.replicate k VarSort.numb ++ List.replicate k VarSort.numb)))
    (o₁ o₂ o₃ : ℕ) (h₁ : o₁ + k ≤ Γ.length) (h₂ : o₂ + k ≤ Γ.length) (h₃ : o₃ + k ≤ Γ.length)
    (hs₁ : ∀ i : Fin k, Γ[o₁ + i.val]'(by omega) = .numb)
    (hs₂ : ∀ i : Fin k, Γ[o₂ + i.val]'(by omega) = .numb)
    (hs₃ : ∀ i : Fin k, Γ[o₃ + i.val]'(by omega) = .numb) (v : Tuple A Γ)
    (x₁ x₂ x₃ : Tuple A (List.replicate k VarSort.numb))
    (hx₁ : ∀ i : Fin k, HEq (v ⟨o₁ + i.val, by omega⟩) (x₁ ⟨i.val, by simp⟩))
    (hx₂ : ∀ i : Fin k, HEq (v ⟨o₂ + i.val, by omega⟩) (x₂ ⟨i.val, by simp⟩))
    (hx₃ : ∀ i : Fin k, HEq (v ⟨o₃ + i.val, by omega⟩) (x₃ ⟨i.val, by simp⟩)) :
    evalFormula A I (placeReplicate3 φ o₁ o₂ o₃ h₁ h₂ h₃ hs₁ hs₂ hs₃) v ↔
      evalFormula A I φ (appendTuple x₁ (appendTuple x₂ x₃)) :=
  evalFormula_placeBinary I φ _ _ _ _ v x₁ (appendTuple x₂ x₃)
    (fun ⟨i, hi⟩ ↦ hx₁ ⟨i, by simpa using hi⟩)
    (pairIdx_heq _ _ v x₂ x₃ (fun ⟨i, hi⟩ ↦ hx₂ ⟨i, by simpa using hi⟩)
      (fun ⟨i, hi⟩ ↦ hx₃ ⟨i, by simpa using hi⟩))

lemma placeReplicate3_isFrag {a b : Bool} {k : ℕ} {Γ : List VarSort}
    {φ : FPOrdFormula sig Δ (List.replicate k VarSort.numb ++
      (List.replicate k VarSort.numb ++ List.replicate k VarSort.numb))}
    (o₁ o₂ o₃ : ℕ) (h₁ : o₁ + k ≤ Γ.length) (h₂ : o₂ + k ≤ Γ.length) (h₃ : o₃ + k ≤ Γ.length)
    (hs₁ : ∀ i : Fin k, Γ[o₁ + i.val]'(by omega) = .numb)
    (hs₂ : ∀ i : Fin k, Γ[o₂ + i.val]'(by omega) = .numb)
    (hs₃ : ∀ i : Fin k, Γ[o₃ + i.val]'(by omega) = .numb) (h : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (placeReplicate3 φ o₁ o₂ o₃ h₁ h₂ h₃ hs₁ hs₂ hs₃) :=
  mapVarFormula_isFrag _ _ h

/-- Place a unary numerical formula at variable index `i` inside `Γ`. -/
@[expose] def atNumbIdx {Γ : List VarSort} (φ : FPOrdFormula sig Δ [.numb]) (i : Fin Γ.length)
    (hi : Γ[i] = .numb) : FPOrdFormula sig Δ Γ :=
  mapVarFormula (fun _ ↦ i) (fun ⟨0, _⟩ ↦ hi) φ

lemma evalFormula_atNumbIdx {A : Type u} [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) {Γ : List VarSort} (φ : FPOrdFormula sig Δ [.numb])
    (i : Fin Γ.length) (hi : Γ[i] = .numb) (v : Tuple A Γ) :
    evalFormula A I (atNumbIdx φ i hi) v ↔
      evalFormula A I φ (consTuple (cast (congrArg (SortVal A) hi) (v i)) nilTuple) :=
  evalFormula_mapVarFormula_heq A I _ _ _ v (fun ⟨0, _⟩ ↦ (cast_heq _ _).symm) φ

lemma atNumbIdx_isFrag {a b : Bool} {Γ : List VarSort} {φ : FPOrdFormula sig Δ [.numb]}
    (i : Fin Γ.length) (hi : Γ[i] = .numb) (h : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (atNumbIdx φ i hi) :=
  mapVarFormula_isFrag _ _ h

/-- Conjunction equating two slices of sort profile `w_t` starting at `o₁` and `o₂` in `Γ`. -/
@[expose] def eqSlice {w_t Γ : List VarSort} (o₁ o₂ : ℕ) (h₁ : o₁ + w_t.length ≤ Γ.length)
    (h₂ : o₂ + w_t.length ≤ Γ.length)
    (hs₁ : ∀ i : Fin w_t.length, Γ[o₁ + i.val]'(by have := i.isLt; omega) = w_t[i])
    (hs₂ : ∀ i : Fin w_t.length, Γ[o₂ + i.val]'(by have := i.isLt; omega) = w_t[i]) :
    FPOrdFormula sig Δ Γ :=
  conjList (List.ofFn fun i : Fin w_t.length ↦
    .eq (varAt ⟨o₁ + i.val, by have := i.isLt; omega⟩ (hs₁ i))
        (varAt ⟨o₂ + i.val, by have := i.isLt; omega⟩ (hs₂ i)))

lemma eqSlice_isFrag {a b : Bool} {w_t Γ : List VarSort} {o₁ o₂ : ℕ}
    {h₁ : o₁ + w_t.length ≤ Γ.length} {h₂ : o₂ + w_t.length ≤ Γ.length}
    {hs₁ : ∀ i : Fin w_t.length, Γ[o₁ + i.val]'(by have := i.isLt; omega) = w_t[i]}
    {hs₂ : ∀ i : Fin w_t.length, Γ[o₂ + i.val]'(by have := i.isLt; omega) = w_t[i]} :
    IsFormulaFrag a b (eqSlice (sig := sig) (Δ := Δ) (w_t := w_t) (Γ := Γ)
      o₁ o₂ h₁ h₂ hs₁ hs₂) :=
  conjList_isFrag fun _ h ↦ by
    rcases List.mem_ofFn.mp h with ⟨_, rfl⟩; exact eq_isFrag (varAt_isFrag _ _) (varAt_isFrag _ _)

lemma evalFormula_eqSlice {A : Type u} [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) {w_t Γ : List VarSort} (o₁ o₂ : ℕ)
    (h₁ : o₁ + w_t.length ≤ Γ.length) (h₂ : o₂ + w_t.length ≤ Γ.length)
    (hs₁ : ∀ i : Fin w_t.length, Γ[o₁ + i.val]'(by have := i.isLt; omega) = w_t[i])
    (hs₂ : ∀ i : Fin w_t.length, Γ[o₂ + i.val]'(by have := i.isLt; omega) = w_t[i])
    (v : Tuple A Γ) (x₁ x₂ : Tuple A w_t)
    (hx₁ : ∀ i : Fin w_t.length, HEq (v ⟨o₁ + i.val, by have := i.isLt; omega⟩) (x₁ i))
    (hx₂ : ∀ i : Fin w_t.length, HEq (v ⟨o₂ + i.val, by have := i.isLt; omega⟩) (x₂ i)) :
    evalFormula A I (eqSlice (sig := sig) o₁ o₂ h₁ h₂ hs₁ hs₂) v ↔ x₁ = x₂ := by
  simp only [eqSlice, evalFormula_conjList, List.mem_ofFn, forall_exists_index]
  constructor
  · intro h; funext i; have hi := h _ i rfl
    rwa [evalFormula_eq, evalTerm_varAt_heq A I _ _ v (hx₁ i),
      evalTerm_varAt_heq A I _ _ v (hx₂ i)] at hi
  · rintro h _ i rfl
    rw [evalFormula_eq, evalTerm_varAt_heq A I _ _ v (hx₁ i),
      evalTerm_varAt_heq A I _ _ v (hx₂ i), h]

lemma heq_b1 {A : Type u} [Fintype A] {a b c : List VarSort}
    (xa : Tuple A a) (xb : Tuple A b) (xc : Tuple A c) {i : Fin (a ++ (b ++ c)).length}
    {j : Fin b.length} (hij : i.val = a.length + j.val) :
    HEq (appendTuple xa (appendTuple xb xc) i) (xb j) :=
  (appendTuple_get_right_heq xa _ (j := ⟨j.val, by simp; omega⟩) hij).trans
    (appendTuple_get_left_heq xb xc rfl)

lemma heq_b2 {A : Type u} [Fintype A] {a b c d : List VarSort}
    (xa : Tuple A a) (xb : Tuple A b) (xc : Tuple A c) (xd : Tuple A d)
    {i : Fin (a ++ (b ++ (c ++ d))).length} {j : Fin c.length}
    (hij : i.val = a.length + b.length + j.val) :
    HEq (appendTuple xa (appendTuple xb (appendTuple xc xd)) i) (xc j) :=
  (appendTuple_get_right_heq xa _ (j := ⟨b.length + j.val, by
      have := j.isLt; simp only [List.length_append]; omega⟩)
    (hij.trans (Nat.add_assoc _ _ _))).trans (heq_b1 xb xc xd rfl)

lemma heq_tail2 {A : Type u} [Fintype A] {a b c : List VarSort}
    (xa : Tuple A a) (xb : Tuple A b) (xc : Tuple A c) {i : Fin (a ++ (b ++ c)).length}
    {j : Fin c.length} (hij : i.val = a.length + b.length + j.val) :
    HEq (appendTuple xa (appendTuple xb xc) i) (xc j) :=
  (appendTuple_get_right_heq xa _ (j := ⟨b.length + j.val, by
      have := j.isLt; simp only [List.length_append]; omega⟩)
    (hij.trans (Nat.add_assoc _ _ _))).trans (appendTuple_get_right_heq xb xc rfl)

/-- `FO` formula asserting that the element domain `A` is nonempty (`∃ x : .elem, ⊤`). -/
@[expose] def exElem {Γ : List VarSort} : FPOrdFormula sig Δ Γ := .ex .elem topFormula

lemma exElem_isFO {Γ : List VarSort} : IsFO (exElem (sig := sig) (Δ := Δ) (Γ := Γ)) :=
  ex_isFO topFormula_isFO

lemma evalFormula_exElem {A : Type u} [Fintype A] [TypedStructure sig A]
    {Γ : List VarSort} (I : PredAssign A Δ) (v : Tuple A Γ) :
    evalFormula A I (exElem (sig := sig)) v ↔ Nonempty A :=
  ⟨fun ⟨a, _⟩ ↦ ⟨a⟩, fun ⟨a⟩ ↦ by rw [exElem, evalFormula_ex]; exact ⟨a, by simp⟩⟩

end Place

/-! ### Simultaneous 3-ary Inductive Fixed Points (`sifp3`, `appendix.tex:149`) -/

/-- Simultaneous 3-ary inflationary fixed-point iteration (`appendix.tex:149`). -/
@[expose]
def ifpIter3 {α₁ α₂ α₃ : Type*}
    (F₁ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₁ → Prop)
    (F₂ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₂ → Prop)
    (F₃ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₃ → Prop) :
    ℕ → (α₁ → Prop) × (α₂ → Prop) × (α₃ → Prop)
  | 0 => (fun _ ↦ False, fun _ ↦ False, fun _ ↦ False)
  | k + 1 => let (X₁, X₂, X₃) := ifpIter3 F₁ F₂ F₃ k
    (fun a ↦ X₁ a ∨ F₁ X₁ X₂ X₃ a, fun a ↦ X₂ a ∨ F₂ X₁ X₂ X₃ a, fun a ↦ X₃ a ∨ F₃ X₁ X₂ X₃ a)

@[simp] lemma ifpIter3_zero {α₁ α₂ α₃ : Type*}
    (F₁ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₁ → Prop)
    (F₂ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₂ → Prop)
    (F₃ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₃ → Prop) :
    ifpIter3 F₁ F₂ F₃ 0 = (fun _ ↦ False, fun _ ↦ False, fun _ ↦ False) := by rfl

lemma ifpIter3_succ {α₁ α₂ α₃ : Type*}
    (F₁ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₁ → Prop)
    (F₂ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₂ → Prop)
    (F₃ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₃ → Prop) (k : ℕ) :
    ifpIter3 F₁ F₂ F₃ (k + 1) =
      (fun a ↦ (ifpIter3 F₁ F₂ F₃ k).1 a ∨
          F₁ (ifpIter3 F₁ F₂ F₃ k).1 (ifpIter3 F₁ F₂ F₃ k).2.1 (ifpIter3 F₁ F₂ F₃ k).2.2 a,
       fun a ↦ (ifpIter3 F₁ F₂ F₃ k).2.1 a ∨
          F₂ (ifpIter3 F₁ F₂ F₃ k).1 (ifpIter3 F₁ F₂ F₃ k).2.1 (ifpIter3 F₁ F₂ F₃ k).2.2 a,
       fun a ↦ (ifpIter3 F₁ F₂ F₃ k).2.2 a ∨
          F₃ (ifpIter3 F₁ F₂ F₃ k).1 (ifpIter3 F₁ F₂ F₃ k).2.1
            (ifpIter3 F₁ F₂ F₃ k).2.2 a) := by rfl

private def ifpSumOp {α₁ α₂ α₃ : Type*}
    (F₁ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₁ → Prop)
    (F₂ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₂ → Prop)
    (F₃ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₃ → Prop)
    (X : α₁ ⊕ α₂ ⊕ α₃ → Prop) : α₁ ⊕ α₂ ⊕ α₃ → Prop
  | .inl a => F₁ (fun x ↦ X (.inl x)) (fun x ↦ X (.inr (.inl x))) (fun x ↦ X (.inr (.inr x))) a
  | .inr (.inl a) =>
    F₂ (fun x ↦ X (.inl x)) (fun x ↦ X (.inr (.inl x))) (fun x ↦ X (.inr (.inr x))) a
  | .inr (.inr a) =>
    F₃ (fun x ↦ X (.inl x)) (fun x ↦ X (.inr (.inl x))) (fun x ↦ X (.inr (.inr x))) a

private lemma ifpIter_ifpSumOp {α₁ α₂ α₃ : Type*}
    (F₁ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₁ → Prop)
    (F₂ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₂ → Prop)
    (F₃ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₃ → Prop) : ∀ k : ℕ,
      (∀ a, ifpIter (ifpSumOp F₁ F₂ F₃) k (.inl a) ↔ (ifpIter3 F₁ F₂ F₃ k).1 a) ∧
      (∀ a, ifpIter (ifpSumOp F₁ F₂ F₃) k (.inr (.inl a)) ↔ (ifpIter3 F₁ F₂ F₃ k).2.1 a) ∧
      (∀ a, ifpIter (ifpSumOp F₁ F₂ F₃) k (.inr (.inr a)) ↔ (ifpIter3 F₁ F₂ F₃ k).2.2 a)
  | 0 => ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  | k + 1 => by
    obtain ⟨ih₁, ih₂, ih₃⟩ := ifpIter_ifpSumOp F₁ F₂ F₃ k
    have h1 : (fun x ↦ ifpIter (ifpSumOp F₁ F₂ F₃) k (.inl x)) = (ifpIter3 F₁ F₂ F₃ k).1 :=
      funext fun x ↦ propext (ih₁ x)
    have h2 : (fun x ↦ ifpIter (ifpSumOp F₁ F₂ F₃) k (.inr (.inl x))) =
        (ifpIter3 F₁ F₂ F₃ k).2.1 := funext fun x ↦ propext (ih₂ x)
    have h3 : (fun x ↦ ifpIter (ifpSumOp F₁ F₂ F₃) k (.inr (.inr x))) =
        (ifpIter3 F₁ F₂ F₃ k).2.2 := funext fun x ↦ propext (ih₃ x)
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩ <;>
      · rw [ifpIter_succ]
        simp only [ifpSumOp, h1, h2, h3, ifpIter3]
        exact or_congr (by first | exact ih₁ a | exact ih₂ a | exact ih₃ a) Iff.rfl

lemma ifpIter3_mono {α₁ α₂ α₃ : Type*}
    (F₁ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₁ → Prop)
    (F₂ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₂ → Prop)
    (F₃ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₃ → Prop) {k m : ℕ} (hkm : k ≤ m) :
    (∀ a, (ifpIter3 F₁ F₂ F₃ k).1 a → (ifpIter3 F₁ F₂ F₃ m).1 a) ∧
    (∀ a, (ifpIter3 F₁ F₂ F₃ k).2.1 a → (ifpIter3 F₁ F₂ F₃ m).2.1 a) ∧
    (∀ a, (ifpIter3 F₁ F₂ F₃ k).2.2 a → (ifpIter3 F₁ F₂ F₃ m).2.2 a) := by
  have hk := ifpIter_ifpSumOp F₁ F₂ F₃ k; have hm := ifpIter_ifpSumOp F₁ F₂ F₃ m
  exact ⟨fun a ha ↦ (hm.1 a).mp (ifpIter_mono _ hkm ((hk.1 a).mpr ha)),
    fun a ha ↦ (hm.2.1 a).mp (ifpIter_mono _ hkm ((hk.2.1 a).mpr ha)),
    fun a ha ↦ (hm.2.2 a).mp (ifpIter_mono _ hkm ((hk.2.2 a).mpr ha))⟩

lemma ifpIter3_stabilizes {α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (F₁ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₁ → Prop)
    (F₂ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₂ → Prop)
    (F₃ : (α₁ → Prop) → (α₂ → Prop) → (α₃ → Prop) → α₃ → Prop) {m : ℕ}
    (hm : Fintype.card α₁ + Fintype.card α₂ + Fintype.card α₃ ≤ m) :
    (∀ a, (ifpIter3 F₁ F₂ F₃ m).1 a ↔
        (ifpIter3 F₁ F₂ F₃ (Fintype.card α₁ + Fintype.card α₂ + Fintype.card α₃)).1 a) ∧
    (∀ a, (ifpIter3 F₁ F₂ F₃ m).2.1 a ↔
        (ifpIter3 F₁ F₂ F₃ (Fintype.card α₁ + Fintype.card α₂ + Fintype.card α₃)).2.1 a) ∧
    (∀ a, (ifpIter3 F₁ F₂ F₃ m).2.2 a ↔
        (ifpIter3 F₁ F₂ F₃ (Fintype.card α₁ + Fintype.card α₂ + Fintype.card α₃)).2.2 a) := by
  have hc : Fintype.card (α₁ ⊕ α₂ ⊕ α₃) = Fintype.card α₁ + Fintype.card α₂ + Fintype.card α₃ := by
    simp [Fintype.card_sum, add_assoc]
  have hs := fun x ↦ ifpIter_stabilizes (ifpSumOp F₁ F₂ F₃) (hc ▸ hm) x
  have h1 := ifpIter_ifpSumOp F₁ F₂ F₃ (Fintype.card α₁ + Fintype.card α₂ + Fintype.card α₃)
  have h2 := ifpIter_ifpSumOp F₁ F₂ F₃ m
  refine ⟨fun a ↦ (h2.1 a).symm.trans (Iff.trans ?_ (h1.1 a)),
    fun a ↦ (h2.2.1 a).symm.trans (Iff.trans ?_ (h1.2.1 a)),
    fun a ↦ (h2.2.2 a).symm.trans (Iff.trans ?_ (h1.2.2 a))⟩ <;> simpa [hc] using hs _

/-- Simultaneously substitute `ψ₁, ψ₂, ψ₃` for predicate variables `0, 1, 2`. -/
def substPred3 {sig : TypedRelSig.{v}} {w₁ w₂ w₃ : List VarSort} {Δ : List (List VarSort)}
    {Γ : List VarSort} (ψ₁ : FPOrdFormula sig Δ (w₁ ++ Γ)) (ψ₂ : FPOrdFormula sig Δ (w₂ ++ Γ))
    (ψ₃ : FPOrdFormula sig Δ (w₃ ++ Γ)) (φ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) Γ) :
    FPOrdFormula sig Δ Γ :=
  substPred0 ψ₃ (substPred0 (shiftPredFormula [w₃] ψ₂)
    (substPred0 (shiftPredFormula [w₂, w₃] ψ₁) φ))

lemma evalFormula_substPred3 {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {w₁ w₂ w₃ : List VarSort} {Δ : List (List VarSort)}
    {Γ : List VarSort} (I : PredAssign A Δ) (ψ₁ : FPOrdFormula sig Δ (w₁ ++ Γ))
    (ψ₂ : FPOrdFormula sig Δ (w₂ ++ Γ)) (ψ₃ : FPOrdFormula sig Δ (w₃ ++ Γ))
    (φ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) Γ) (v : Tuple A Γ) :
    evalFormula A I (substPred3 ψ₁ ψ₂ ψ₃ φ) v ↔
      evalFormula A (PredAssign.cons (fun x ↦ evalFormula A I ψ₁ (appendTuple x v))
        (PredAssign.cons (fun x ↦ evalFormula A I ψ₂ (appendTuple x v))
          (PredAssign.cons (fun x ↦ evalFormula A I ψ₃ (appendTuple x v)) I))) φ v := by
  let X₁ : Tuple A w₁ → Prop := fun x ↦ evalFormula A I ψ₁ (appendTuple x v)
  let X₂ : Tuple A w₂ → Prop := fun x ↦ evalFormula A I ψ₂ (appendTuple x v)
  let X₃ : Tuple A w₃ → Prop := fun x ↦ evalFormula A I ψ₃ (appendTuple x v)
  rw [substPred3, evalFormula_substPred0, evalFormula_substPred0, evalFormula_substPred0]
  have h2 : (fun x ↦ evalFormula A (PredAssign.cons X₃ I) (shiftPredFormula [w₃] ψ₂)
      (appendTuple x v)) = X₂ := funext fun x ↦ propext (by
    rw [← appendPredAssign_cons_nil X₃ I, evalFormula_shiftPredFormula])
  have h1 : (fun x ↦ evalFormula A (PredAssign.cons X₂ (PredAssign.cons X₃ I))
      (shiftPredFormula [w₂, w₃] ψ₁) (appendTuple x v)) = X₁ := funext fun x ↦ propext (by
    have hpre : appendPredAssign (PredAssign.cons X₂ (PredAssign.cons X₃ PredAssign.nil)) I =
        PredAssign.cons X₂ (PredAssign.cons X₃ I) := by
      funext ⟨j, hj⟩; rcases j with _ | _ | _ <;> rfl
    rw [← hpre, evalFormula_shiftPredFormula])
  rw [h2, h1]

lemma substPred3_isFrag {a b : Bool} {sig : TypedRelSig.{v}} {w₁ w₂ w₃ : List VarSort}
    {Δ : List (List VarSort)} {Γ : List VarSort} {ψ₁ : FPOrdFormula sig Δ (w₁ ++ Γ)}
    {ψ₂ : FPOrdFormula sig Δ (w₂ ++ Γ)} {ψ₃ : FPOrdFormula sig Δ (w₃ ++ Γ)}
    {φ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) Γ} (h₁ : IsFormulaFrag a b ψ₁)
    (h₂ : IsFormulaFrag a b ψ₂) (h₃ : IsFormulaFrag a b ψ₃) (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (substPred3 ψ₁ ψ₂ ψ₃ φ) :=
  substPred0_isFrag h₃ (substPred0_isFrag (shiftPredFormula_isFrag _ h₂)
    (substPred0_isFrag (shiftPredFormula_isFrag _ h₁) hφ))

private def unrollSifp3 {sig : TypedRelSig.{v}} {w₁ w₂ w₃ : List VarSort}
    {Δ : List (List VarSort)} {Γ : List VarSort}
    (F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ))
    (F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ))
    (F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ)) :
    ℕ → FPOrdFormula sig Δ (w₁ ++ Γ) × FPOrdFormula sig Δ (w₂ ++ Γ) ×
        FPOrdFormula sig Δ (w₃ ++ Γ)
  | 0 => (.falsum, .falsum, .falsum)
  | k + 1 => let (U₁, U₂, U₃) := unrollSifp3 F₁ F₂ F₃ k
    (.or U₁ (substPred3 (weakenMidFormula w₁ w₁ Γ U₁) (weakenMidFormula w₂ w₁ Γ U₂)
        (weakenMidFormula w₃ w₁ Γ U₃) F₁),
     .or U₂ (substPred3 (weakenMidFormula w₁ w₂ Γ U₁) (weakenMidFormula w₂ w₂ Γ U₂)
        (weakenMidFormula w₃ w₂ Γ U₃) F₂),
     .or U₃ (substPred3 (weakenMidFormula w₁ w₃ Γ U₁) (weakenMidFormula w₂ w₃ Γ U₂)
        (weakenMidFormula w₃ w₃ Γ U₃) F₃))

private lemma evalFormula_unrollSifp3 {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {w₁ w₂ w₃ : List VarSort} {Δ : List (List VarSort)}
    {Γ : List VarSort} (I : PredAssign A Δ)
    (F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ))
    (F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ))
    (F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ)) (v : Tuple A Γ) : ∀ k : ℕ,
      let S := ifpIter3
        (fun X₁ X₂ X₃ a ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₁ (appendTuple a v))
        (fun X₁ X₂ X₃ a ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₂ (appendTuple a v))
        (fun X₁ X₂ X₃ a ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₃ (appendTuple a v)) k
      (∀ x, evalFormula A I (unrollSifp3 F₁ F₂ F₃ k).1 (appendTuple x v) ↔ S.1 x) ∧
      (∀ x, evalFormula A I (unrollSifp3 F₁ F₂ F₃ k).2.1 (appendTuple x v) ↔ S.2.1 x) ∧
      (∀ x, evalFormula A I (unrollSifp3 F₁ F₂ F₃ k).2.2 (appendTuple x v) ↔ S.2.2 x)
  | 0 => ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  | k + 1 => by
    obtain ⟨ih₁, ih₂, ih₃⟩ := evalFormula_unrollSifp3 A I F₁ F₂ F₃ v k
    have hw : ∀ {w w' : List VarSort} (U : FPOrdFormula sig Δ (w ++ Γ))
        (P : Tuple A w → Prop) (_ : ∀ y, evalFormula A I U (appendTuple y v) ↔ P y)
        (x : Tuple A w'), (fun y ↦ evalFormula A I (weakenMidFormula w w' Γ U)
          (appendTuple y (appendTuple x v))) = P := fun U P hU x ↦ funext fun y ↦
      propext ((evalFormula_weakenMidFormula A I _ _ Γ U y x v).trans (hU y))
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
      · simp only [unrollSifp3, evalFormula_or, evalFormula_substPred3, ifpIter3]
        rw [hw _ _ ih₁ x, hw _ _ ih₂ x, hw _ _ ih₃ x]
        exact or_congr (by first | exact ih₁ x | exact ih₂ x | exact ih₃ x) Iff.rfl

private lemma unrollSifp3_isFrag {a b : Bool} {sig : TypedRelSig.{v}} {w₁ w₂ w₃ : List VarSort}
    {Δ : List (List VarSort)} {Γ : List VarSort}
    {F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ)}
    {F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ)}
    {F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ)}
    (h₁ : IsFormulaFrag a b F₁) (h₂ : IsFormulaFrag a b F₂) (h₃ : IsFormulaFrag a b F₃) :
    ∀ k : ℕ, IsFormulaFrag a b (unrollSifp3 F₁ F₂ F₃ k).1 ∧
      IsFormulaFrag a b (unrollSifp3 F₁ F₂ F₃ k).2.1 ∧
      IsFormulaFrag a b (unrollSifp3 F₁ F₂ F₃ k).2.2
  | 0 => ⟨falsum_isFrag, falsum_isFrag, falsum_isFrag⟩
  | k + 1 => let ⟨ih₁, ih₂, ih₃⟩ := unrollSifp3_isFrag h₁ h₂ h₃ k
    ⟨or_isFrag ih₁ (substPred3_isFrag (weakenMidFormula_isFrag _ _ _ ih₁)
        (weakenMidFormula_isFrag _ _ _ ih₂) (weakenMidFormula_isFrag _ _ _ ih₃) h₁),
     or_isFrag ih₂ (substPred3_isFrag (weakenMidFormula_isFrag _ _ _ ih₁)
        (weakenMidFormula_isFrag _ _ _ ih₂) (weakenMidFormula_isFrag _ _ _ ih₃) h₂),
     or_isFrag ih₃ (substPred3_isFrag (weakenMidFormula_isFrag _ _ _ ih₁)
        (weakenMidFormula_isFrag _ _ _ ih₂) (weakenMidFormula_isFrag _ _ _ ih₃) h₃)⟩

private abbrev sifpBigWord (w₁ w₂ w₃ : List VarSort) : List VarSort :=
  [.numb, .numb] ++ (w₁ ++ (w₂ ++ w₃))

private def mkBig {A : Type u} [Fintype A] {w₁ w₂ w₃ : List VarSort}
    (b₁ b₂ : SortVal A .numb) (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (x₃ : Tuple A w₃) :
    Tuple A (sifpBigWord w₁ w₂ w₃) :=
  appendTuple (consTuple b₁ (consTuple b₂ nilTuple)) (appendTuple x₁ (appendTuple x₂ x₃))

private lemma split_mkBig {A : Type u} [Fintype A] {w₁ w₂ w₃ : List VarSort}
    (y : Tuple A (sifpBigWord w₁ w₂ w₃)) :
    let b := splitTupleLeft (w₁ := [.numb, .numb]) y
    let r := splitTupleRight (w₁ := [.numb, .numb]) y
    y = mkBig (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) (splitTupleLeft r)
      (splitTupleLeft (splitTupleRight r)) (splitTupleRight (splitTupleRight r)) := by
  intro b r
  have hb : consTuple (b ⟨0, by decide⟩) (consTuple (b ⟨1, by decide⟩) nilTuple) = b := by
    ext ⟨i, hi⟩; simp only [List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ <;> first | rfl | omega
  have hr : appendTuple (splitTupleLeft r)
      (appendTuple (splitTupleLeft (splitTupleRight r)) (splitTupleRight (splitTupleRight r))) =
      r := by
    rw [appendTuple_splitTuple (splitTupleRight r), appendTuple_splitTuple r]
  dsimp only [mkBig, b, r]; rw [hb, hr, appendTuple_splitTuple]

private def tagInBig {sig : TypedRelSig.{v}} {Δ' : List (List VarSort)}
    (w₁ w₂ w₃ suf : List VarSort) (z₁ z₂ : Bool) :
    FPOrdFormula sig Δ' (sifpBigWord w₁ w₂ w₃ ++ suf) :=
  let f0 : FPOrdFormula sig Δ' [.numb, .numb] := atNumbIdx zeroNumb ⟨0, by decide⟩ rfl
  let f1 : FPOrdFormula sig Δ' [.numb, .numb] := atNumbIdx zeroNumb ⟨1, by decide⟩ rfl
  castCtxFormula (List.append_assoc [.numb, .numb] (w₁ ++ (w₂ ++ w₃)) suf).symm
    (weakenRightFormula [.numb, .numb] ((w₁ ++ (w₂ ++ w₃)) ++ suf)
      (.and (cond z₁ f0 (.not f0)) (cond z₂ f1 (.not f1))))

private lemma tagInBig_isFrag {a b : Bool} {sig : TypedRelSig.{v}} {Δ' : List (List VarSort)}
    (w₁ w₂ w₃ suf : List VarSort) (z₁ z₂ : Bool) :
    IsFormulaFrag a b (tagInBig (sig := sig) (Δ' := Δ') w₁ w₂ w₃ suf z₁ z₂) := by
  have h0 : IsFormulaFrag a b (atNumbIdx (sig := sig) (Δ := Δ') (Γ := [.numb, .numb])
      zeroNumb ⟨0, by decide⟩ rfl) := atNumbIdx_isFrag _ _ (IsFormulaFrag.ofFO zeroNumb_isFO)
  have h1 : IsFormulaFrag a b (atNumbIdx (sig := sig) (Δ := Δ') (Γ := [.numb, .numb])
      zeroNumb ⟨1, by decide⟩ rfl) := atNumbIdx_isFrag _ _ (IsFormulaFrag.ofFO zeroNumb_isFO)
  unfold tagInBig
  refine castCtxFormula_isFrag _ (weakenRightFormula_isFrag _ _ ?_)
  cases z₁ <;> cases z₂ <;> simp only [cond]
  · exact and_isFrag (not_isFrag h0) (not_isFrag h1)
  · exact and_isFrag (not_isFrag h0) h1
  · exact and_isFrag h0 (not_isFrag h1)
  · exact and_isFrag h0 h1

private lemma evalFormula_tagInBig {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {Δ' : List (List VarSort)} (w₁ w₂ w₃ suf : List VarSort)
    (I' : PredAssign A Δ') (z₁ z₂ : Bool) (b₁ b₂ : SortVal A .numb)
    (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (x₃ : Tuple A w₃) (r : Tuple A suf) :
    evalFormula A I' (tagInBig (sig := sig) w₁ w₂ w₃ suf z₁ z₂)
        (appendTuple (mkBig b₁ b₂ x₁ x₂ x₃) r) ↔
      (if z₁ then (numbFin b₁).val = 0 else (numbFin b₁).val ≠ 0) ∧
      (if z₂ then (numbFin b₂).val = 0 else (numbFin b₂).val ≠ 0) := by
  rw [tagInBig, evalFormula_castCtxFormula]; dsimp only [mkBig]
  rw [appendTuple_assoc, evalFormula_weakenRightFormula, evalFormula_and]
  cases z₁ <;> cases z₂ <;>
    simp only [cond, evalFormula_not, evalFormula_atNumbIdx, evalFormula_zeroNumb] <;>
    exact Iff.rfl

private def sifpSelect {sig : TypedRelSig.{v}} {Δ' : List (List VarSort)}
    (w₁ w₂ w₃ w_t Γ : List VarSort) (z₁ z₂ : Bool) (off : ℕ)
    (hoff : off + w_t.length ≤ (sifpBigWord w₁ w₂ w₃).length)
    (hs : ∀ i : Fin w_t.length, (sifpBigWord w₁ w₂ w₃ ++ (w_t ++ Γ))[off + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil] at hoff ⊢; omega) =
        w_t[i])
    (body : FPOrdFormula sig Δ' (sifpBigWord w₁ w₂ w₃ ++ (w_t ++ Γ))) :
    FPOrdFormula sig Δ' (w_t ++ Γ) :=
  let W := sifpBigWord w₁ w₂ w₃
  exTuple W (.and (tagInBig w₁ w₂ w₃ (w_t ++ Γ) z₁ z₂) (.and
    (eqSlice off W.length
      (by simp only [W, List.length_append, List.length_cons, List.length_nil] at hoff ⊢; omega)
      (by simp only [List.length_append]; omega) hs (fun i ↦ by
        simp [List.getElem_append_right (Nat.le_add_right _ _)]))
    body))

private lemma sifpSelect_isFrag {a b : Bool} {sig : TypedRelSig.{v}} {Δ' : List (List VarSort)}
    {w₁ w₂ w₃ w_t Γ : List VarSort} {z₁ z₂ : Bool} {off : ℕ}
    {hoff : off + w_t.length ≤ (sifpBigWord w₁ w₂ w₃).length}
    {hs : ∀ i : Fin w_t.length, (sifpBigWord w₁ w₂ w₃ ++ (w_t ++ Γ))[off + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil] at hoff ⊢; omega) =
        w_t[i]}
    {body : FPOrdFormula sig Δ' (sifpBigWord w₁ w₂ w₃ ++ (w_t ++ Γ))}
    (hb : IsFormulaFrag a b body) :
    IsFormulaFrag a b (sifpSelect w₁ w₂ w₃ w_t Γ z₁ z₂ off hoff hs body) :=
  exTuple_isFrag _ (and_isFrag (tagInBig_isFrag _ _ _ _ _ _) (and_isFrag eqSlice_isFrag hb))

private lemma evalFormula_sifpSelect {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {Δ' : List (List VarSort)} (w₁ w₂ w₃ w_t Γ : List VarSort)
    (z₁ z₂ : Bool) (off : ℕ) (hoff : off + w_t.length ≤ (sifpBigWord w₁ w₂ w₃).length)
    (hs : ∀ i : Fin w_t.length, (sifpBigWord w₁ w₂ w₃ ++ (w_t ++ Γ))[off + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil] at hoff ⊢; omega) =
        w_t[i])
    (I' : PredAssign A Δ') (body : FPOrdFormula sig Δ' (sifpBigWord w₁ w₂ w₃ ++ (w_t ++ Γ)))
    (x_t : Tuple A w_t) (v : Tuple A Γ) (proj : Tuple A (sifpBigWord w₁ w₂ w₃) → Tuple A w_t)
    (hproj : ∀ (y : Tuple A (sifpBigWord w₁ w₂ w₃)) (i : Fin w_t.length),
      HEq (appendTuple y (appendTuple x_t v) ⟨off + i.val, by
        have := i.isLt
        simp only [List.length_append, List.length_cons, List.length_nil] at hoff ⊢; omega⟩)
        (proj y i)) :
    evalFormula A I' (sifpSelect w₁ w₂ w₃ w_t Γ z₁ z₂ off hoff hs body) (appendTuple x_t v) ↔
      ∃ y : Tuple A (sifpBigWord w₁ w₂ w₃),
        (if z₁ then (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨0, by decide⟩)).val = 0
         else (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨0, by decide⟩)).val ≠ 0) ∧
        (if z₂ then (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨1, by decide⟩)).val = 0
         else (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨1, by decide⟩)).val ≠ 0) ∧
        proj y = x_t ∧ evalFormula A I' body (appendTuple y (appendTuple x_t v)) := by
  simp only [sifpSelect, evalFormula_exTuple, evalFormula_and]; refine exists_congr fun y ↦ ?_
  have htag : evalFormula A I' (tagInBig (sig := sig) w₁ w₂ w₃ (w_t ++ Γ) z₁ z₂)
      (appendTuple y (appendTuple x_t v)) ↔
      (if z₁ then (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨0, by decide⟩)).val = 0
       else (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨0, by decide⟩)).val ≠ 0) ∧
      (if z₂ then (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨1, by decide⟩)).val = 0
       else (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨1, by decide⟩)).val ≠ 0) := by
    conv_lhs => rw [split_mkBig y]
    exact evalFormula_tagInBig A w₁ w₂ w₃ (w_t ++ Γ) I' z₁ z₂ _ _ _ _ _ (appendTuple x_t v)
  rw [htag, evalFormula_eqSlice I' off (sifpBigWord w₁ w₂ w₃).length _ _ _ _
    (appendTuple y (appendTuple x_t v)) (proj y) x_t (hproj y)
    (fun i ↦ (appendTuple_get_right_heq y (appendTuple x_t v)
      (j := ⟨i.val, by have := i.isLt; simp only [List.length_append]; omega⟩) rfl).trans
      (appendTuple_get_left_heq x_t v (j := i) rfl)), and_assoc]

private lemma sort_w1 (w₁ w₂ w₃ suf : List VarSort) (i : Fin w₁.length) :
    (sifpBigWord w₁ w₂ w₃ ++ suf)[2 + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil]; omega) = w₁[i] := by
  simp only [sifpBigWord, Fin.getElem_fin]
  have h1 : 2 + i.val < ([VarSort.numb, .numb] ++ (w₁ ++ (w₂ ++ w₃))).length := by
    have := i.isLt; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have h2 : ([VarSort.numb, .numb] : List VarSort).length ≤ 2 + i.val := by
    simp only [List.length_cons, List.length_nil]; omega
  have h3 : 2 + i.val - ([VarSort.numb, .numb] : List VarSort).length < w₁.length := by
    have := i.isLt; simp only [List.length_cons, List.length_nil]; omega
  rw [List.getElem_append_left h1, List.getElem_append_right h2, List.getElem_append_left h3]
  congr 1; simp only [List.length_cons, List.length_nil]; omega

private lemma sort_w2 (w₁ w₂ w₃ suf : List VarSort) (i : Fin w₂.length) :
    (sifpBigWord w₁ w₂ w₃ ++ suf)[2 + w₁.length + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil]; omega) = w₂[i] := by
  simp only [sifpBigWord, Fin.getElem_fin]
  have h1 : 2 + w₁.length + i.val < ([VarSort.numb, .numb] ++ (w₁ ++ (w₂ ++ w₃))).length := by
    have := i.isLt; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have h2 : ([VarSort.numb, .numb] : List VarSort).length ≤ 2 + w₁.length + i.val := by
    simp only [List.length_cons, List.length_nil]; omega
  have h3 : w₁.length ≤ 2 + w₁.length + i.val - ([VarSort.numb, .numb] : List VarSort).length := by
    simp only [List.length_cons, List.length_nil]; omega
  have h4 : 2 + w₁.length + i.val -
      ([VarSort.numb, .numb] : List VarSort).length - w₁.length < w₂.length := by
    have := i.isLt; simp only [List.length_cons, List.length_nil]; omega
  rw [List.getElem_append_left h1, List.getElem_append_right h2, List.getElem_append_right h3,
    List.getElem_append_left h4]
  congr 1; simp only [List.length_cons, List.length_nil]; omega

private lemma sort_w3 (w₁ w₂ w₃ suf : List VarSort) (i : Fin w₃.length) :
    (sifpBigWord w₁ w₂ w₃ ++ suf)[2 + w₁.length + w₂.length + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil]; omega) = w₃[i] := by
  simp only [sifpBigWord, Fin.getElem_fin]
  have h1 : 2 + w₁.length + w₂.length + i.val <
      ([VarSort.numb, .numb] ++ (w₁ ++ (w₂ ++ w₃))).length := by
    have := i.isLt; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have h2 : ([VarSort.numb, .numb] : List VarSort).length ≤
      2 + w₁.length + w₂.length + i.val := by
    simp only [List.length_cons, List.length_nil]; omega
  have h3 : w₁.length ≤ 2 + w₁.length + w₂.length + i.val -
      ([VarSort.numb, .numb] : List VarSort).length := by
    simp only [List.length_cons, List.length_nil]; omega
  have h4 : w₂.length ≤ 2 + w₁.length + w₂.length + i.val -
      ([VarSort.numb, .numb] : List VarSort).length - w₁.length := by
    simp only [List.length_cons, List.length_nil]; omega
  rw [List.getElem_append_left h1, List.getElem_append_right h2, List.getElem_append_right h3,
    List.getElem_append_right h4]
  congr 1; simp only [List.length_cons, List.length_nil]; omega

private lemma heq_big_w1 {A : Type u} [Fintype A] {w₁ w₂ w₃ suf : List VarSort}
    (b₁ b₂ : SortVal A .numb) (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (x₃ : Tuple A w₃)
    (r : Tuple A suf) (i : Fin w₁.length) :
    HEq (appendTuple (mkBig b₁ b₂ x₁ x₂ x₃) r
      ⟨2 + i.val, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩)
      (x₁ i) :=
  (appendTuple_get_left_heq (mkBig b₁ b₂ x₁ x₂ x₃) r
    (j := ⟨2 + i.val, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩)
    rfl).trans (heq_b1 (consTuple b₁ (consTuple b₂ nilTuple)) x₁ (appendTuple x₂ x₃) rfl)

private lemma heq_big_w2 {A : Type u} [Fintype A] {w₁ w₂ w₃ suf : List VarSort}
    (b₁ b₂ : SortVal A .numb) (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (x₃ : Tuple A w₃)
    (r : Tuple A suf) (i : Fin w₂.length) :
    HEq (appendTuple (mkBig b₁ b₂ x₁ x₂ x₃) r
      ⟨2 + w₁.length + i.val, by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩) (x₂ i) :=
  (appendTuple_get_left_heq (mkBig b₁ b₂ x₁ x₂ x₃) r
    (j := ⟨2 + w₁.length + i.val, by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩) rfl).trans
    (heq_b2 (consTuple b₁ (consTuple b₂ nilTuple)) x₁ x₂ x₃ rfl)

private lemma heq_big_w3 {A : Type u} [Fintype A] {w₁ w₂ w₃ suf : List VarSort}
    (b₁ b₂ : SortVal A .numb) (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (x₃ : Tuple A w₃)
    (r : Tuple A suf) (i : Fin w₃.length) :
    HEq (appendTuple (mkBig b₁ b₂ x₁ x₂ x₃) r
      ⟨2 + w₁.length + w₂.length + i.val, by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩) (x₃ i) :=
  (appendTuple_get_left_heq (mkBig b₁ b₂ x₁ x₂ x₃) r
    (j := ⟨2 + w₁.length + w₂.length + i.val, by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩) rfl).trans
    ((heq_tail2 (consTuple b₁ (consTuple b₂ nilTuple)) x₁ (appendTuple x₂ x₃)
      (j := ⟨w₂.length + i.val, by simp only [List.length_append]; omega⟩)
      (by simp only [List.length_cons, List.length_nil]; omega)).trans
      (appendTuple_get_right_heq x₂ x₃ (j := i) rfl))

private lemma heq_big_w1_split {A : Type u} [Fintype A] {w₁ w₂ w₃ suf : List VarSort}
    (y : Tuple A (sifpBigWord w₁ w₂ w₃)) (r : Tuple A suf) (i : Fin w₁.length) :
    HEq (appendTuple y r ⟨2 + i.val, by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩)
      (splitTupleLeft (splitTupleRight (w₁ := [.numb, .numb]) y) i) := by
  let b := splitTupleLeft (w₁ := [.numb, .numb]) y
  let t := splitTupleRight (w₁ := [.numb, .numb]) y
  conv_lhs => rw [split_mkBig y]
  exact heq_big_w1 (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) (splitTupleLeft t)
    (splitTupleLeft (splitTupleRight t)) (splitTupleRight (splitTupleRight t)) r i

private lemma heq_big_w2_split {A : Type u} [Fintype A] {w₁ w₂ w₃ suf : List VarSort}
    (y : Tuple A (sifpBigWord w₁ w₂ w₃)) (r : Tuple A suf) (i : Fin w₂.length) :
    HEq (appendTuple y r ⟨2 + w₁.length + i.val, by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩)
      (splitTupleLeft (splitTupleRight (splitTupleRight (w₁ := [.numb, .numb]) y)) i) := by
  let b := splitTupleLeft (w₁ := [.numb, .numb]) y
  let t := splitTupleRight (w₁ := [.numb, .numb]) y
  conv_lhs => rw [split_mkBig y]
  exact heq_big_w2 (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) (splitTupleLeft t)
    (splitTupleLeft (splitTupleRight t)) (splitTupleRight (splitTupleRight t)) r i

private lemma heq_big_w3_split {A : Type u} [Fintype A] {w₁ w₂ w₃ suf : List VarSort}
    (y : Tuple A (sifpBigWord w₁ w₂ w₃)) (r : Tuple A suf) (i : Fin w₃.length) :
    HEq (appendTuple y r ⟨2 + w₁.length + w₂.length + i.val, by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩)
      (splitTupleRight (splitTupleRight (splitTupleRight (w₁ := [.numb, .numb]) y)) i) := by
  let b := splitTupleLeft (w₁ := [.numb, .numb]) y
  let t := splitTupleRight (w₁ := [.numb, .numb]) y
  conv_lhs => rw [split_mkBig y]
  exact heq_big_w3 (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) (splitTupleLeft t)
    (splitTupleLeft (splitTupleRight t)) (splitTupleRight (splitTupleRight t)) r i

private def inclBig {sig : TypedRelSig.{v}} {Δ' : List (List VarSort)} {w_t : List VarSort}
    (w₁ w₂ w₃ Γ : List VarSort) (off : ℕ)
    (hoff : off + w_t.length ≤ 2 + w₁.length + w₂.length + w₃.length)
    (hsort : ∀ i : Fin w_t.length,
      (sifpBigWord w₁ w₂ w₃ ++ Γ)[off + i.val]'(by
        have := i.isLt
        simp only [List.length_append, List.length_cons, List.length_nil]; omega) = w_t[i])
    (φ : FPOrdFormula sig Δ' (w_t ++ Γ)) : FPOrdFormula sig Δ' (sifpBigWord w₁ w₂ w₃ ++ Γ) :=
  placeBinary φ (blockFin off w_t.length (by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega))
    (blockFin (2 + w₁.length + w₂.length + w₃.length) Γ.length (by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega))
    hsort (fun i ↦ by
      simp only [blockFin, Fin.getElem_fin]
      rw [List.getElem_append_right (by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
      congr 1; simp only [List.length_append, List.length_cons, List.length_nil]; omega)

private lemma evalFormula_inclBig {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {Δ' : List (List VarSort)} {w_t : List VarSort}
    (w₁ w₂ w₃ Γ : List VarSort) (off : ℕ)
    (hoff : off + w_t.length ≤ 2 + w₁.length + w₂.length + w₃.length)
    (hsort : ∀ i : Fin w_t.length, (sifpBigWord w₁ w₂ w₃ ++ Γ)[off + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil]; omega) = w_t[i])
    (I' : PredAssign A Δ') (φ : FPOrdFormula sig Δ' (w_t ++ Γ)) (b₁ b₂ : SortVal A .numb)
    (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (x₃ : Tuple A w₃) (x_t : Tuple A w_t) (v : Tuple A Γ)
    (hxt : ∀ i : Fin w_t.length, HEq (appendTuple (mkBig b₁ b₂ x₁ x₂ x₃) v
      ⟨off + i.val, by
        have := i.isLt
        simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩) (x_t i)) :
    evalFormula A I' (inclBig w₁ w₂ w₃ Γ off hoff hsort φ)
        (appendTuple (mkBig b₁ b₂ x₁ x₂ x₃) v) ↔ evalFormula A I' φ (appendTuple x_t v) :=
  evalFormula_placeBinary I' φ _ _ _ _ _ x_t v hxt (fun i ↦
    appendTuple_get_right_heq (mkBig b₁ b₂ x₁ x₂ x₃) v (j := i) (by
      simp only [blockFin, List.length_append, List.length_cons, List.length_nil]; omega))

private def shiftPastBig {sig : TypedRelSig.{v}} {w₁ w₂ w₃ : List VarSort}
    {Δ : List (List VarSort)} {Γ₀ : List VarSort} (W : List VarSort)
    (φ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) Γ₀) :
    FPOrdFormula sig ([w₁, w₂, w₃] ++ (W :: Δ)) Γ₀ :=
  mapPredFormula
    (fun j ↦ if hj : j.val < 3 then ⟨j.val, by
        have := j.isLt; simp only [List.length_append, List.length_cons]; omega⟩
      else ⟨j.val + 1, by
        have hj' := j.isLt; simp only [List.length_append, List.length_cons] at hj' ⊢; omega⟩)
    (fun ⟨j, hj⟩ ↦ by rcases j with _ | _ | _ | k <;> rfl) φ

private lemma evalFormula_shiftPastBig {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {w₁ w₂ w₃ : List VarSort} {Δ : List (List VarSort)}
    {Γ₀ : List VarSort} (W : List VarSort) (X₁ : Tuple A w₁ → Prop) (X₂ : Tuple A w₂ → Prop)
    (X₃ : Tuple A w₃ → Prop) (XW : Tuple A W → Prop) (I : PredAssign A Δ)
    (φ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) Γ₀) (u : Tuple A Γ₀) :
    evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂ (PredAssign.cons X₃
        (PredAssign.cons XW I)))) (shiftPastBig W φ) u ↔
      evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂ (PredAssign.cons X₃ I))) φ u :=
  evalFormula_mapPredFormula A _ _ _ _ (fun ⟨j, _⟩ _ ↦ by
    rcases j with _ | _ | _ | k <;> exact Iff.rfl) φ u

private def bigPredVar {sig : TypedRelSig.{v}} (W : List VarSort) (Δ : List (List VarSort))
    (suf : List VarSort) : FPOrdFormula sig (W :: Δ) (W ++ suf) :=
  .predVar ⟨0, Nat.succ_pos _⟩ fun i ↦
    let hi : i.val < W.length := i.isLt
    varAt ⟨i.val, (List.length_append (as := W) (bs := suf)) ▸
        Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
      (List.getElem_append_left hi)

private lemma bigPredVar_isFrag {a b : Bool} {sig : TypedRelSig.{v}} (W : List VarSort)
    (Δ : List (List VarSort)) (suf : List VarSort) :
    IsFormulaFrag a b (bigPredVar (sig := sig) W Δ suf) :=
  predVar_isFrag _ fun _ ↦ varAt_isFrag _ _

private lemma evalFormula_bigPredVar {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] (W : List VarSort) (Δ : List (List VarSort)) (suf : List VarSort)
    (X : Tuple A W → Prop) (I : PredAssign A Δ) (z : Tuple A W) (u : Tuple A suf) :
    evalFormula A (PredAssign.cons X I) (bigPredVar (sig := sig) W Δ suf) (appendTuple z u) ↔
      X z := by
  rw [bigPredVar, evalFormula_predVar]
  change X _ ↔ X z
  refine eq_iff_iff.mp (congrArg X (funext fun i ↦ ?_))
  exact evalTerm_varAt_heq A _ _ _ _ (appendTuple_get_left_heq z u rfl)

private def sifpSelect1 {sig : TypedRelSig.{v}} (w₁ w₂ w₃ : List VarSort)
    (Δ : List (List VarSort)) (Γ : List VarSort) :
    FPOrdFormula sig (sifpBigWord w₁ w₂ w₃ :: Δ) (w₁ ++ Γ) :=
  sifpSelect w₁ w₂ w₃ w₁ Γ true true 2
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (sort_w1 w₁ w₂ w₃ (w₁ ++ Γ)) (bigPredVar (sifpBigWord w₁ w₂ w₃) Δ (w₁ ++ Γ))

private def sifpSelect2 {sig : TypedRelSig.{v}} (w₁ w₂ w₃ : List VarSort)
    (Δ : List (List VarSort)) (Γ : List VarSort) :
    FPOrdFormula sig (sifpBigWord w₁ w₂ w₃ :: Δ) (w₂ ++ Γ) :=
  sifpSelect w₁ w₂ w₃ w₂ Γ false true (2 + w₁.length)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (sort_w2 w₁ w₂ w₃ (w₂ ++ Γ)) (bigPredVar (sifpBigWord w₁ w₂ w₃) Δ (w₂ ++ Γ))

private def sifpSelect3 {sig : TypedRelSig.{v}} (w₁ w₂ w₃ : List VarSort)
    (Δ : List (List VarSort)) (Γ : List VarSort) :
    FPOrdFormula sig (sifpBigWord w₁ w₂ w₃ :: Δ) (w₃ ++ Γ) :=
  sifpSelect w₁ w₂ w₃ w₃ Γ true false (2 + w₁.length + w₂.length)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (sort_w3 w₁ w₂ w₃ (w₃ ++ Γ)) (bigPredVar (sifpBigWord w₁ w₂ w₃) Δ (w₃ ++ Γ))

private def sifpBranch {sig : TypedRelSig.{v}} {w₁ w₂ w₃ w_t : List VarSort}
    {Δ : List (List VarSort)} {Γ : List VarSort} (off : ℕ)
    (hoff : off + w_t.length ≤ 2 + w₁.length + w₂.length + w₃.length)
    (hs : ∀ i : Fin w_t.length, (sifpBigWord w₁ w₂ w₃ ++ Γ)[off + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil]; omega) = w_t[i])
    (F : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w_t ++ Γ)) :
    FPOrdFormula sig (sifpBigWord w₁ w₂ w₃ :: Δ) (sifpBigWord w₁ w₂ w₃ ++ Γ) :=
  inclBig w₁ w₂ w₃ Γ off hoff hs
    (substPred3 (weakenMidFormula w₁ w_t Γ (sifpSelect1 w₁ w₂ w₃ Δ Γ))
      (weakenMidFormula w₂ w_t Γ (sifpSelect2 w₁ w₂ w₃ Δ Γ))
      (weakenMidFormula w₃ w_t Γ (sifpSelect3 w₁ w₂ w₃ Δ Γ))
      (shiftPastBig (sifpBigWord w₁ w₂ w₃) F))

private def sifpStep {sig : TypedRelSig.{v}} {w₁ w₂ w₃ : List VarSort}
    {Δ : List (List VarSort)} {Γ : List VarSort}
    (F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ))
    (F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ))
    (F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ)) :
    FPOrdFormula sig (sifpBigWord w₁ w₂ w₃ :: Δ) (sifpBigWord w₁ w₂ w₃ ++ Γ) :=
  disjList [.and (tagInBig w₁ w₂ w₃ Γ true true)
      (sifpBranch 2 (by omega) (sort_w1 w₁ w₂ w₃ Γ) F₁),
    .and (tagInBig w₁ w₂ w₃ Γ false true)
      (sifpBranch (2 + w₁.length) (by omega) (sort_w2 w₁ w₂ w₃ Γ) F₂),
    .and (tagInBig w₁ w₂ w₃ Γ true false)
      (sifpBranch (2 + w₁.length + w₂.length) (by omega) (sort_w3 w₁ w₂ w₃ Γ) F₃)]

private lemma sifpBranch_isFrag {b : Bool} {sig : TypedRelSig.{v}} {w₁ w₂ w₃ w_t : List VarSort}
    {Δ : List (List VarSort)} {Γ : List VarSort} (off : ℕ)
    (hoff : off + w_t.length ≤ 2 + w₁.length + w₂.length + w₃.length)
    (hs : ∀ i : Fin w_t.length, (sifpBigWord w₁ w₂ w₃ ++ Γ)[off + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil]; omega) = w_t[i])
    {F : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w_t ++ Γ)} (hF : IsFormulaFrag true b F) :
    IsFormulaFrag true b (sifpBranch off hoff hs F) :=
  mapVarFormula_isFrag _ _ (substPred3_isFrag
    (weakenMidFormula_isFrag _ _ _ (sifpSelect_isFrag (bigPredVar_isFrag _ _ _)))
    (weakenMidFormula_isFrag _ _ _ (sifpSelect_isFrag (bigPredVar_isFrag _ _ _)))
    (weakenMidFormula_isFrag _ _ _ (sifpSelect_isFrag (bigPredVar_isFrag _ _ _)))
    (mapPredFormula_isFrag _ _ hF))

private lemma sifpStep_isFrag {b : Bool} {sig : TypedRelSig.{v}} {w₁ w₂ w₃ : List VarSort}
    {Δ : List (List VarSort)} {Γ : List VarSort}
    {F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ)}
    {F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ)}
    {F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ)}
    (h₁ : IsFormulaFrag true b F₁) (h₂ : IsFormulaFrag true b F₂)
    (h₃ : IsFormulaFrag true b F₃) : IsFormulaFrag true b (sifpStep F₁ F₂ F₃) := by
  unfold sifpStep
  refine disjList_isFrag fun φ hφ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact and_isFrag (tagInBig_isFrag _ _ _ _ _ _) (sifpBranch_isFrag _ _ _ h₁)
  · exact and_isFrag (tagInBig_isFrag _ _ _ _ _ _) (sifpBranch_isFrag _ _ _ h₂)
  · exact and_isFrag (tagInBig_isFrag _ _ _ _ _ _) (sifpBranch_isFrag _ _ _ h₃)

private lemma eval_sifpBranch {sig : TypedRelSig.{v}} {A : Type u} [Fintype A]
    [TypedStructure sig A] {w₁ w₂ w₃ w_t : List VarSort} {Δ : List (List VarSort)}
    {Γ : List VarSort} {X : Tuple A (sifpBigWord w₁ w₂ w₃) → Prop} {I : PredAssign A Δ}
    {X₁ : Tuple A w₁ → Prop} {X₂ : Tuple A w₂ → Prop} {X₃ : Tuple A w₃ → Prop} {v : Tuple A Γ}
    (hp₁ : ∀ y, evalFormula A (PredAssign.cons X I) (sifpSelect1 (sig := sig) w₁ w₂ w₃ Δ Γ)
      (appendTuple y v) ↔ X₁ y)
    (hp₂ : ∀ y, evalFormula A (PredAssign.cons X I) (sifpSelect2 (sig := sig) w₁ w₂ w₃ Δ Γ)
      (appendTuple y v) ↔ X₂ y)
    (hp₃ : ∀ y, evalFormula A (PredAssign.cons X I) (sifpSelect3 (sig := sig) w₁ w₂ w₃ Δ Γ)
      (appendTuple y v) ↔ X₃ y)
    (off : ℕ) (hoff : off + w_t.length ≤ 2 + w₁.length + w₂.length + w₃.length)
    (hs : ∀ i : Fin w_t.length, (sifpBigWord w₁ w₂ w₃ ++ Γ)[off + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil]; omega) = w_t[i])
    (F : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w_t ++ Γ))
    (b₁ b₂ : SortVal A .numb) (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (x₃ : Tuple A w₃)
    (x_t : Tuple A w_t)
    (hxt : ∀ i : Fin w_t.length, HEq (appendTuple (mkBig b₁ b₂ x₁ x₂ x₃) v ⟨off + i.val, by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩) (x_t i)) :
    evalFormula A (PredAssign.cons X I) (sifpBranch off hoff hs F)
        (appendTuple (mkBig b₁ b₂ x₁ x₂ x₃) v) ↔
      evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂ (PredAssign.cons X₃ I)))
        F (appendTuple x_t v) := by
  have hw : ∀ {w : List VarSort} (p : FPOrdFormula sig (sifpBigWord w₁ w₂ w₃ :: Δ) (w ++ Γ))
      (P : Tuple A w → Prop),
      (∀ y, evalFormula A (PredAssign.cons X I) p (appendTuple y v) ↔ P y) →
      (fun y ↦ evalFormula A (PredAssign.cons X I) (weakenMidFormula w w_t Γ p)
        (appendTuple y (appendTuple x_t v))) = P := fun p P hp ↦ funext fun y ↦
    propext ((evalFormula_weakenMidFormula A (PredAssign.cons X I) _ _ Γ p y x_t v).trans (hp y))
  rw [sifpBranch, evalFormula_inclBig A w₁ w₂ w₃ Γ off hoff hs _ _ b₁ b₂ x₁ x₂ x₃ x_t v hxt,
    evalFormula_substPred3, hw _ _ hp₁, hw _ _ hp₂, hw _ _ hp₃, evalFormula_shiftPastBig]

private lemma sifp_step_or_iff (Z₁ Z₂ A₁ A₂ A₃ B₁ B₂ B₃ : Prop) :
    ((Z₁ ∧ Z₂ ∧ A₁) ∨ (¬ Z₁ ∧ Z₂ ∧ A₂) ∨ (Z₁ ∧ ¬ Z₂ ∧ A₃)) ∨
    ((Z₁ ∧ Z₂ ∧ B₁) ∨ (¬ Z₁ ∧ Z₂ ∧ B₂) ∨ (Z₁ ∧ ¬ Z₂ ∧ B₃)) ↔
    (Z₁ ∧ Z₂ ∧ (A₁ ∨ B₁)) ∨ (¬ Z₁ ∧ Z₂ ∧ (A₂ ∨ B₂)) ∨ (Z₁ ∧ ¬ Z₂ ∧ (A₃ ∨ B₃)) := by
  tauto

private lemma evalFormula_sifpStep_iter {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] [Nonempty A] {w₁ w₂ w₃ : List VarSort} {Δ : List (List VarSort)}
    {Γ : List VarSort} (I : PredAssign A Δ)
    (F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ))
    (F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ))
    (F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ)) (v : Tuple A Γ) : ∀ k : ℕ,
      let S := ifpIter3
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₁ (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₂ (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₃ (appendTuple x v)) k
      ∀ b₁ b₂ x₁ x₂ x₃,
        ifpIter (fun X a ↦ evalFormula A (PredAssign.cons X I) (sifpStep F₁ F₂ F₃)
            (appendTuple a v)) k (mkBig b₁ b₂ x₁ x₂ x₃) ↔
          ((numbFin b₁).val = 0 ∧ (numbFin b₂).val = 0 ∧ S.1 x₁) ∨
          ((numbFin b₁).val ≠ 0 ∧ (numbFin b₂).val = 0 ∧ S.2.1 x₂) ∨
          ((numbFin b₁).val = 0 ∧ (numbFin b₂).val ≠ 0 ∧ S.2.2 x₃)
  | 0, _, _, _, _, _ => by simp
  | k + 1, b₁, b₂, x₁, x₂, x₃ => by
    have ih := evalFormula_sifpStep_iter A I F₁ F₂ F₃ v k
    obtain ⟨d₁⟩ := tuple_nonempty_of_nonempty (A := A) w₁
    obtain ⟨d₂⟩ := tuple_nonempty_of_nonempty (A := A) w₂
    obtain ⟨d₃⟩ := tuple_nonempty_of_nonempty (A := A) w₃
    let c₀ : SortVal A .numb := mkNumb ⟨0, Nat.succ_pos _⟩
    let c₁ : SortVal A .numb := mkNumb ⟨1, by have := Fintype.card_pos (α := A); omega⟩
    have hc₀ : (numbFin c₀).val = 0 := rfl
    have hc₁ : (numbFin c₁).val ≠ 0 := by simp [c₁]
    let X := ifpIter (fun X a ↦ evalFormula A (PredAssign.cons X I) (sifpStep F₁ F₂ F₃)
      (appendTuple a v)) k
    let S := ifpIter3
      (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
        (PredAssign.cons X₃ I))) F₁ (appendTuple x v))
      (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
        (PredAssign.cons X₃ I))) F₂ (appendTuple x v))
      (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
        (PredAssign.cons X₃ I))) F₃ (appendTuple x v)) k
    have hvar : ∀ {w_t : List VarSort} (z : Tuple A (sifpBigWord w₁ w₂ w₃)) (x_t : Tuple A w_t),
        evalFormula A (PredAssign.cons X I) (bigPredVar (sifpBigWord w₁ w₂ w₃) Δ (w_t ++ Γ))
          (appendTuple z (appendTuple x_t v)) ↔ X z := fun z x_t ↦
      evalFormula_bigPredVar (sig := sig) A _ Δ _ X I z (appendTuple x_t v)
    have hp1 : ∀ y, evalFormula A (PredAssign.cons X I) (sifpSelect1 (sig := sig) w₁ w₂ w₃ Δ Γ)
        (appendTuple y v) ↔ S.1 y := fun y ↦ by
      rw [sifpSelect1, evalFormula_sifpSelect A w₁ w₂ w₃ _ Γ true true _ _ _ _ _ y v
        (fun z ↦ splitTupleLeft (splitTupleRight (w₁ := [.numb, .numb]) z))
        (fun z i ↦ heq_big_w1_split z (appendTuple y v) i)]
      refine ⟨fun ⟨z, h1, h2, hzeq, hX⟩ ↦ ?_, fun h ↦ ⟨mkBig c₀ c₀ y d₂ d₃, hc₀, hc₀,
        by simp [mkBig], (hvar _ y).mpr ((ih _ _ _ _ _).mpr (.inl ⟨hc₀, hc₀, h⟩))⟩⟩
      rw [hvar, split_mkBig z] at hX
      rcases (ih _ _ _ _ _).mp hX with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
      · rwa [← hzeq]
      · exact absurd h1 h
      · exact absurd h2 h
    have hp2 : ∀ y, evalFormula A (PredAssign.cons X I) (sifpSelect2 (sig := sig) w₁ w₂ w₃ Δ Γ)
        (appendTuple y v) ↔ S.2.1 y := fun y ↦ by
      rw [sifpSelect2, evalFormula_sifpSelect A w₁ w₂ w₃ _ Γ false true _ _ _ _ _ y v
        (fun z ↦ splitTupleLeft (splitTupleRight (splitTupleRight (w₁ := [.numb, .numb]) z)))
        (fun z i ↦ heq_big_w2_split z (appendTuple y v) i)]
      refine ⟨fun ⟨z, h1, h2, hzeq, hX⟩ ↦ ?_, fun h ↦ ⟨mkBig c₁ c₀ d₁ y d₃, hc₁, hc₀,
        by simp [mkBig], (hvar _ y).mpr ((ih _ _ _ _ _).mpr (.inr (.inl ⟨hc₁, hc₀, h⟩)))⟩⟩
      rw [hvar, split_mkBig z] at hX
      rcases (ih _ _ _ _ _).mp hX with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
      · exact absurd h h1
      · rwa [← hzeq]
      · exact absurd h2 h
    have hp3 : ∀ y, evalFormula A (PredAssign.cons X I) (sifpSelect3 (sig := sig) w₁ w₂ w₃ Δ Γ)
        (appendTuple y v) ↔ S.2.2 y := fun y ↦ by
      rw [sifpSelect3, evalFormula_sifpSelect A w₁ w₂ w₃ _ Γ true false _ _ _ _ _ y v
        (fun z ↦ splitTupleRight (splitTupleRight (splitTupleRight (w₁ := [.numb, .numb]) z)))
        (fun z i ↦ heq_big_w3_split z (appendTuple y v) i)]
      refine ⟨fun ⟨z, h1, h2, hzeq, hX⟩ ↦ ?_, fun h ↦ ⟨mkBig c₀ c₁ d₁ d₂ y, hc₀, hc₁,
        by simp [mkBig], (hvar _ y).mpr ((ih _ _ _ _ _).mpr (.inr (.inr ⟨hc₀, hc₁, h⟩)))⟩⟩
      rw [hvar, split_mkBig z] at hX
      rcases (ih _ _ _ _ _).mp hX with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
      · exact absurd h h2
      · exact absurd h1 h
      · rwa [← hzeq]
    have hstep : evalFormula A (PredAssign.cons X I) (sifpStep F₁ F₂ F₃)
        (appendTuple (mkBig b₁ b₂ x₁ x₂ x₃) v) ↔
        ((numbFin b₁).val = 0 ∧ (numbFin b₂).val = 0 ∧
          evalFormula A (PredAssign.cons S.1 (PredAssign.cons S.2.1 (PredAssign.cons S.2.2 I)))
            F₁ (appendTuple x₁ v)) ∨
        ((numbFin b₁).val ≠ 0 ∧ (numbFin b₂).val = 0 ∧
          evalFormula A (PredAssign.cons S.1 (PredAssign.cons S.2.1 (PredAssign.cons S.2.2 I)))
            F₂ (appendTuple x₂ v)) ∨
        ((numbFin b₁).val = 0 ∧ (numbFin b₂).val ≠ 0 ∧
          evalFormula A (PredAssign.cons S.1 (PredAssign.cons S.2.1 (PredAssign.cons S.2.2 I)))
            F₃ (appendTuple x₃ v)) := by
      simp only [sifpStep, evalFormula_disjList, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, evalFormula_and]
      rw [evalFormula_tagInBig, evalFormula_tagInBig, evalFormula_tagInBig,
        eval_sifpBranch hp1 hp2 hp3 _ _ _ F₁ b₁ b₂ x₁ x₂ x₃ x₁ (heq_big_w1 _ _ _ _ _ _),
        eval_sifpBranch hp1 hp2 hp3 _ _ _ F₂ b₁ b₂ x₁ x₂ x₃ x₂ (heq_big_w2 _ _ _ _ _ _),
        eval_sifpBranch hp1 hp2 hp3 _ _ _ F₃ b₁ b₂ x₁ x₂ x₃ x₃ (heq_big_w3 _ _ _ _ _ _)]
      simp only [Bool.false_eq_true, ↓reduceIte, and_assoc]
    change X (mkBig b₁ b₂ x₁ x₂ x₃) ∨
      evalFormula A (PredAssign.cons X I) (sifpStep F₁ F₂ F₃) (appendTuple (mkBig b₁ b₂ x₁ x₂ x₃) v)
      ↔ _
    dsimp only [X]
    rw [ih b₁ b₂ x₁ x₂ x₃, hstep, ifpIter3_succ]
    exact sifp_step_or_iff _ _ _ _ _ _ _ _

private lemma sifp_card_le {A : Type u} [Fintype A] [Nonempty A] (w₁ w₂ w₃ : List VarSort) :
    Fintype.card (Tuple A w₁) + Fintype.card (Tuple A w₂) + Fintype.card (Tuple A w₃) ≤
      Fintype.card (Tuple A (sifpBigWord w₁ w₂ w₃)) := by
  have h1 := Fintype.card_congr (tupleAppendEquiv A [.numb, .numb] (w₁ ++ (w₂ ++ w₃)))
  have h2 := Fintype.card_congr (tupleAppendEquiv A w₁ (w₂ ++ w₃))
  have h3 := Fintype.card_congr (tupleAppendEquiv A w₂ w₃)
  have h2n : Fintype.card (Tuple A [.numb, .numb]) = (Fintype.card A + 1) ^ 2 := by
    change Fintype.card (Tuple A (List.replicate 2 .numb)) = _; exact card_tuple_replicate_numb A 2
  simp only [Fintype.card_prod, h2n] at h1 h2 h3
  have hc₁ : 1 ≤ Fintype.card (Tuple A w₁) := @Fintype.card_pos _ _ (tuple_nonempty_of_nonempty w₁)
  have hc₂ : 1 ≤ Fintype.card (Tuple A w₂) := @Fintype.card_pos _ _ (tuple_nonempty_of_nonempty w₂)
  have hc₃ : 1 ≤ Fintype.card (Tuple A w₃) := @Fintype.card_pos _ _ (tuple_nonempty_of_nonempty w₃)
  have h4 : 4 ≤ (Fintype.card A + 1) ^ 2 := by
    have ha : 1 ≤ Fintype.card A := Fintype.card_pos
    calc 4 = 2 * 2 := by decide
      _ ≤ (Fintype.card A + 1) * (Fintype.card A + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (Fintype.card A + 1) ^ 2 := (sq _).symm
  let P := Fintype.card (Tuple A w₁) * (Fintype.card (Tuple A w₂) * Fintype.card (Tuple A w₃))
  have p1 : Fintype.card (Tuple A w₁) ≤ P :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hc₂ hc₃)
  have p2 : Fintype.card (Tuple A w₂) ≤ P := by
    dsimp [P]; rw [← mul_assoc]
    exact (Nat.le_mul_of_pos_left _ hc₁).trans (Nat.le_mul_of_pos_right _ hc₃)
  have p3 : Fintype.card (Tuple A w₃) ≤ P := by
    dsimp [P]; rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hc₁ hc₂)
  have hsum : Fintype.card (Tuple A w₁) + Fintype.card (Tuple A w₂) + Fintype.card (Tuple A w₃) ≤
      4 * P := by omega
  rw [h1, h2, h3]
  exact hsum.trans (Nat.mul_le_mul_right P h4)

private def sifpQueryCore {sig : TypedRelSig.{v}} (w₁ w₂ w₃ w_t Γ : List VarSort)
    {Δ : List (List VarSort)} (z₁ z₂ : Bool) (off : ℕ)
    (hoff : off + w_t.length ≤ (sifpBigWord w₁ w₂ w₃).length)
    (hs : ∀ i : Fin w_t.length, (sifpBigWord w₁ w₂ w₃ ++ (w_t ++ Γ))[off + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil] at hoff ⊢; omega) =
        w_t[i])
    (step : FPOrdFormula sig (sifpBigWord w₁ w₂ w₃ :: Δ) (sifpBigWord w₁ w₂ w₃ ++ Γ))
    (emptyBr : FPOrdFormula sig Δ (w_t ++ Γ))
    (ts : ∀ i : Fin w_t.length, FPOrdTerm sig Δ Γ (w_t[i])) : FPOrdFormula sig Δ Γ :=
  let W := sifpBigWord w₁ w₂ w₃
  let step' := castCtxFormula (congrArg (W ++ ·) (List.append_assoc W w_t Γ))
    (weakenMidFormula W (W ++ w_t) Γ step)
  let nbr := sifpSelect w₁ w₂ w₃ w_t Γ z₁ z₂ off hoff hs
    (.ifp W step' fun i ↦
      let hi : i.val < W.length := i.isLt
      varAt ⟨i.val, (List.length_append (as := W) (bs := w_t ++ Γ)) ▸
          Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
        (List.getElem_append_left hi))
  applyFormulaTerms (.or (.and exElem nbr) (.and (.not exElem) emptyBr)) ts

private lemma sifpQueryCore_isFrag {b : Bool} {sig : TypedRelSig.{v}}
    {w₁ w₂ w₃ w_t Γ : List VarSort} {Δ : List (List VarSort)} (z₁ z₂ : Bool) (off : ℕ)
    (hoff : off + w_t.length ≤ (sifpBigWord w₁ w₂ w₃).length)
    (hs : ∀ i : Fin w_t.length, (sifpBigWord w₁ w₂ w₃ ++ (w_t ++ Γ))[off + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil] at hoff ⊢; omega) =
        w_t[i])
    {step : FPOrdFormula sig (sifpBigWord w₁ w₂ w₃ :: Δ) (sifpBigWord w₁ w₂ w₃ ++ Γ)}
    {emptyBr : FPOrdFormula sig Δ (w_t ++ Γ)}
    {ts : ∀ i : Fin w_t.length, FPOrdTerm sig Δ Γ (w_t[i])}
    (hstep : IsFormulaFrag true b step) (he : IsFormulaFrag true b emptyBr)
    (hts : ∀ i, IsTermFrag true b (ts i)) :
    IsFormulaFrag true b (sifpQueryCore w₁ w₂ w₃ w_t Γ z₁ z₂ off hoff hs step emptyBr ts) :=
  applyFormulaTerms_isFrag (or_isFrag (and_isFrag (ex_isFrag topFormula_isFrag)
    (sifpSelect_isFrag ⟨rfl, castCtxFormula_isFrag _ (weakenMidFormula_isFrag _ _ _ hstep),
      fun _ ↦ varAt_isFrag _ _⟩))
    (and_isFrag (not_isFrag (ex_isFrag topFormula_isFrag)) he)) hts

private lemma evalFormula_sifpQueryCore {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {w₁ w₂ w₃ w_t Γ : List VarSort} {Δ : List (List VarSort)}
    (I : PredAssign A Δ) (z₁ z₂ : Bool) (off : ℕ)
    (hoff : off + w_t.length ≤ (sifpBigWord w₁ w₂ w₃).length)
    (hs : ∀ i : Fin w_t.length, (sifpBigWord w₁ w₂ w₃ ++ (w_t ++ Γ))[off + i.val]'(by
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil] at hoff ⊢; omega) =
        w_t[i])
    (F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ))
    (F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ))
    (F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ))
    (emptyBr : FPOrdFormula sig Δ (w_t ++ Γ))
    (ts : ∀ i : Fin w_t.length, FPOrdTerm sig Δ Γ (w_t[i])) (v : Tuple A Γ)
    (proj : Tuple A (sifpBigWord w₁ w₂ w₃) → Tuple A w_t)
    (hproj : ∀ [Nonempty A] (y : Tuple A (sifpBigWord w₁ w₂ w₃)) (x : Tuple A w_t)
      (i : Fin w_t.length),
      HEq (appendTuple y (appendTuple x v) ⟨off + i.val, by
        have := i.isLt
        simp only [List.length_append, List.length_cons, List.length_nil] at hoff ⊢; omega⟩)
        (proj y i))
    (S_tgt : Tuple A w_t → Prop)
    (hempty : ∀ [IsEmpty A] (x : Tuple A w_t), evalFormula A I emptyBr (appendTuple x v) ↔ S_tgt x)
    (hnonempty : ∀ [Nonempty A] (x : Tuple A w_t),
      let S := ifpIter3
        (fun X₁ X₂ X₃ a ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₁ (appendTuple a v))
        (fun X₁ X₂ X₃ a ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₂ (appendTuple a v))
        (fun X₁ X₂ X₃ a ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₃ (appendTuple a v))
        (Fintype.card (Tuple A w₁) + Fintype.card (Tuple A w₂) + Fintype.card (Tuple A w₃))
      (∃ y : Tuple A (sifpBigWord w₁ w₂ w₃),
        (if z₁ then (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨0, by decide⟩)).val = 0
         else (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨0, by decide⟩)).val ≠ 0) ∧
        (if z₂ then (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨1, by decide⟩)).val = 0
         else (numbFin (splitTupleLeft (w₁ := [.numb, .numb]) y ⟨1, by decide⟩)).val ≠ 0) ∧
        proj y = x ∧
        (let b := splitTupleLeft (w₁ := [.numb, .numb]) y
         let r := splitTupleRight (w₁ := [.numb, .numb]) y
         ((numbFin (b ⟨0, by decide⟩)).val = 0 ∧ (numbFin (b ⟨1, by decide⟩)).val = 0 ∧
            S.1 (splitTupleLeft r)) ∨
         ((numbFin (b ⟨0, by decide⟩)).val ≠ 0 ∧ (numbFin (b ⟨1, by decide⟩)).val = 0 ∧
            S.2.1 (splitTupleLeft (splitTupleRight r))) ∨
         ((numbFin (b ⟨0, by decide⟩)).val = 0 ∧ (numbFin (b ⟨1, by decide⟩)).val ≠ 0 ∧
            S.2.2 (splitTupleRight (splitTupleRight r))))) ↔ S_tgt x) :
    evalFormula A I
        (sifpQueryCore w₁ w₂ w₃ w_t Γ z₁ z₂ off hoff hs (sifpStep F₁ F₂ F₃) emptyBr ts) v ↔
      S_tgt (fun i ↦ evalTerm A I (ts i) v) := by
  rw [sifpQueryCore, evalFormula_applyFormulaTerms, evalFormula_or, evalFormula_and,
    evalFormula_and, evalFormula_not, evalFormula_exElem]
  by_cases hA : Nonempty A
  · simp only [hA, true_and, not_true_eq_false, false_and, or_false]
    let x : Tuple A w_t := fun i ↦ evalTerm A I (ts i) v
    rw [evalFormula_sifpSelect A w₁ w₂ w₃ w_t Γ z₁ z₂ off hoff hs I _ x v proj (@hproj hA · x)]
    refine Iff.trans ?_ (@hnonempty hA x)
    refine exists_congr fun y ↦ and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    simp only [evalFormula_ifp]
    rw [show (fun i ↦ evalTerm A I (varAt _ _) _) = y from
      funext fun i ↦ evalTerm_varAt_heq A I _ _ _ (appendTuple_get_left_heq y _ rfl)]
    have hst : ifpIter (fun X a ↦ evalFormula A (PredAssign.cons X I)
          (castCtxFormula (congrArg (sifpBigWord w₁ w₂ w₃ ++ ·)
            (List.append_assoc (sifpBigWord w₁ w₂ w₃) w_t Γ))
            (weakenMidFormula (sifpBigWord w₁ w₂ w₃) (sifpBigWord w₁ w₂ w₃ ++ w_t) Γ
              (sifpStep F₁ F₂ F₃)))
          (appendTuple a (appendTuple y (appendTuple x v))))
          (Fintype.card (Tuple A (sifpBigWord w₁ w₂ w₃))) y ↔
        ifpIter (fun X a ↦ evalFormula A (PredAssign.cons X I) (sifpStep F₁ F₂ F₃)
            (appendTuple a v)) (Fintype.card (Tuple A (sifpBigWord w₁ w₂ w₃))) y := by
      refine ifpIter_equiv (Equiv.refl _) _ _ (fun X Y hXY a ↦ ?_) _ _
      dsimp only [Equiv.refl_apply]
      rw [show Y = X from funext fun z ↦ propext (hXY z), evalFormula_castCtxFormula,
        appendTuple_cast_right (List.append_assoc (sifpBigWord w₁ w₂ w₃) w_t Γ).symm,
        cast_appendTuple_symm]
      exact evalFormula_weakenMidFormula A (PredAssign.cons X I) _ _ Γ _ a (appendTuple y x) v
    rw [hst]; conv_lhs => rw [split_mkBig y]
    rw [evalFormula_sifpStep_iter]
    have hstab := ifpIter3_stabilizes
      (fun X₁ X₂ X₃ a ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
        (PredAssign.cons X₃ I))) F₁ (appendTuple a v))
      (fun X₁ X₂ X₃ a ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
        (PredAssign.cons X₃ I))) F₂ (appendTuple a v))
      (fun X₁ X₂ X₃ a ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
        (PredAssign.cons X₃ I))) F₃ (appendTuple a v))
      (@sifp_card_le A _ hA w₁ w₂ w₃)
    rw [hstab.1 _, hstab.2.1 _, hstab.2.2 _]
  · have hE : IsEmpty A := not_nonempty_iff.mp hA
    simp only [hA, false_and, not_false_eq_true, true_and, false_or]; exact @hempty hE _

/-- First component of simultaneous 3-ary fixed point `sifp3` (`appendix.tex:149`). -/
def sifp3_1 {sig : TypedRelSig.{v}} {w₁ w₂ w₃ : List VarSort} {Δ : List (List VarSort)}
    {Γ : List VarSort} (F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ))
    (F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ))
    (F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ))
    (ts : ∀ i : Fin w₁.length, FPOrdTerm sig Δ Γ (w₁[i])) : FPOrdFormula sig Δ Γ :=
  sifpQueryCore w₁ w₂ w₃ w₁ Γ true true 2
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (sort_w1 w₁ w₂ w₃ (w₁ ++ Γ)) (sifpStep F₁ F₂ F₃) (unrollSifp3 F₁ F₂ F₃ 3).1 ts

/-- Second component of simultaneous 3-ary fixed point `sifp3` (`appendix.tex:149`). -/
def sifp3_2 {sig : TypedRelSig.{v}} {w₁ w₂ w₃ : List VarSort} {Δ : List (List VarSort)}
    {Γ : List VarSort} (F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ))
    (F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ))
    (F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ))
    (ts : ∀ i : Fin w₂.length, FPOrdTerm sig Δ Γ (w₂[i])) : FPOrdFormula sig Δ Γ :=
  sifpQueryCore w₁ w₂ w₃ w₂ Γ false true (2 + w₁.length)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (sort_w2 w₁ w₂ w₃ (w₂ ++ Γ)) (sifpStep F₁ F₂ F₃) (unrollSifp3 F₁ F₂ F₃ 3).2.1 ts

/-- Third component of simultaneous 3-ary fixed point `sifp3` (`appendix.tex:149`). -/
def sifp3Third {sig : TypedRelSig.{v}} {w₁ w₂ w₃ : List VarSort} {Δ : List (List VarSort)}
    {Γ : List VarSort} (F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ))
    (F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ))
    (F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ))
    (ts : ∀ i : Fin w₃.length, FPOrdTerm sig Δ Γ (w₃[i])) : FPOrdFormula sig Δ Γ :=
  sifpQueryCore w₁ w₂ w₃ w₃ Γ true false (2 + w₁.length + w₂.length)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (sort_w3 w₁ w₂ w₃ (w₃ ++ Γ)) (sifpStep F₁ F₂ F₃) (unrollSifp3 F₁ F₂ F₃ 3).2.2 ts

section Sifp3Frag
variable {sig : TypedRelSig.{v}} {w₁ w₂ w₃ : List VarSort} {Δ : List (List VarSort)}
  {Γ : List VarSort} {F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ)}
  {F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ)}
  {F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ)}

lemma sifp3_1_isFP (h₁ : IsFP F₁) (h₂ : IsFP F₂) (h₃ : IsFP F₃)
    {ts : ∀ i : Fin w₁.length, FPOrdTerm sig Δ Γ (w₁[i])}
    (hts : ∀ i, IsTermFrag true false (ts i)) : IsFP (sifp3_1 F₁ F₂ F₃ ts) :=
  sifpQueryCore_isFrag _ _ _ _ _ (sifpStep_isFrag h₁ h₂ h₃) (unrollSifp3_isFrag h₁ h₂ h₃ 3).1 hts
lemma sifp3_1_isFPC (h₁ : IsFPC F₁) (h₂ : IsFPC F₂) (h₃ : IsFPC F₃)
    {ts : ∀ i : Fin w₁.length, FPOrdTerm sig Δ Γ (w₁[i])}
    (hts : ∀ i, IsTermFrag true true (ts i)) : IsFPC (sifp3_1 F₁ F₂ F₃ ts) :=
  sifpQueryCore_isFrag _ _ _ _ _ (sifpStep_isFrag h₁ h₂ h₃) (unrollSifp3_isFrag h₁ h₂ h₃ 3).1 hts
lemma sifp3_2_isFP (h₁ : IsFP F₁) (h₂ : IsFP F₂) (h₃ : IsFP F₃)
    {ts : ∀ i : Fin w₂.length, FPOrdTerm sig Δ Γ (w₂[i])}
    (hts : ∀ i, IsTermFrag true false (ts i)) : IsFP (sifp3_2 F₁ F₂ F₃ ts) :=
  sifpQueryCore_isFrag _ _ _ _ _ (sifpStep_isFrag h₁ h₂ h₃) (unrollSifp3_isFrag h₁ h₂ h₃ 3).2.1 hts
lemma sifp3_2_isFPC (h₁ : IsFPC F₁) (h₂ : IsFPC F₂) (h₃ : IsFPC F₃)
    {ts : ∀ i : Fin w₂.length, FPOrdTerm sig Δ Γ (w₂[i])}
    (hts : ∀ i, IsTermFrag true true (ts i)) : IsFPC (sifp3_2 F₁ F₂ F₃ ts) :=
  sifpQueryCore_isFrag _ _ _ _ _ (sifpStep_isFrag h₁ h₂ h₃) (unrollSifp3_isFrag h₁ h₂ h₃ 3).2.1 hts
lemma sifp3Third_isFP (h₁ : IsFP F₁) (h₂ : IsFP F₂) (h₃ : IsFP F₃)
    {ts : ∀ i : Fin w₃.length, FPOrdTerm sig Δ Γ (w₃[i])}
    (hts : ∀ i, IsTermFrag true false (ts i)) : IsFP (sifp3Third F₁ F₂ F₃ ts) :=
  sifpQueryCore_isFrag _ _ _ _ _ (sifpStep_isFrag h₁ h₂ h₃) (unrollSifp3_isFrag h₁ h₂ h₃ 3).2.2 hts
lemma sifp3Third_isFPC (h₁ : IsFPC F₁) (h₂ : IsFPC F₂) (h₃ : IsFPC F₃)
    {ts : ∀ i : Fin w₃.length, FPOrdTerm sig Δ Γ (w₃[i])}
    (hts : ∀ i, IsTermFrag true true (ts i)) : IsFPC (sifp3Third F₁ F₂ F₃ ts) :=
  sifpQueryCore_isFrag _ _ _ _ _ (sifpStep_isFrag h₁ h₂ h₃) (unrollSifp3_isFrag h₁ h₂ h₃ 3).2.2 hts
end Sifp3Frag

private lemma sifp3_isEmpty_le_3 {A : Type u} [Fintype A] (hA : IsEmpty A)
    (w₁ w₂ w₃ : List VarSort) :
    Fintype.card (Tuple A w₁) + Fintype.card (Tuple A w₂) + Fintype.card (Tuple A w₃) ≤ 3 :=
  Nat.add_le_add (Nat.add_le_add (card_tuple_le_one_of_isEmpty hA w₁)
    (card_tuple_le_one_of_isEmpty hA w₂)) (card_tuple_le_one_of_isEmpty hA w₃)

section Sifp3Eval
variable {sig : TypedRelSig.{v}} (A : Type u) [Fintype A] [TypedStructure sig A]
  {w₁ w₂ w₃ : List VarSort} {Δ : List (List VarSort)} {Γ : List VarSort} (I : PredAssign A Δ)
  (F₁ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₁ ++ Γ))
  (F₂ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₂ ++ Γ))
  (F₃ : FPOrdFormula sig ([w₁, w₂, w₃] ++ Δ) (w₃ ++ Γ))

lemma evalFormula_sifp3_1 (ts : ∀ i : Fin w₁.length, FPOrdTerm sig Δ Γ (w₁[i])) (v : Tuple A Γ) :
    evalFormula A I (sifp3_1 F₁ F₂ F₃ ts) v ↔
      (ifpIter3
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₁ (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₂ (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₃ (appendTuple x v))
        (Fintype.card (Tuple A w₁) + Fintype.card (Tuple A w₂) + Fintype.card (Tuple A w₃))).1
        (fun i ↦ evalTerm A I (ts i) v) := by
  refine evalFormula_sifpQueryCore A I true true 2
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (sort_w1 w₁ w₂ w₃ (w₁ ++ Γ)) F₁ F₂ F₃ (unrollSifp3 F₁ F₂ F₃ 3).1 ts v
    (fun y ↦ splitTupleLeft (splitTupleRight (w₁ := [.numb, .numb]) y))
    (fun [Nonempty A] y x i ↦ heq_big_w1_split y (appendTuple x v) i) _
    (fun [IsEmpty A] x ↦ (evalFormula_unrollSifp3 A I F₁ F₂ F₃ v 3).1 x |>.trans
      ((ifpIter3_stabilizes _ _ _ (sifp3_isEmpty_le_3 ‹IsEmpty A› w₁ w₂ w₃)).1 x))
    (fun [Nonempty A] x ↦ ⟨fun ⟨_, h1, h2, hproj, hifp⟩ ↦ by
        rw [← hproj]
        exact hifp.elim (fun ⟨_, _, h⟩ ↦ h) (fun h ↦ h.elim (fun ⟨h, _⟩ ↦ absurd h1 h)
          (fun ⟨_, h, _⟩ ↦ absurd h2 h)),
      fun h ↦ by
        obtain ⟨d₂⟩ := tuple_nonempty_of_nonempty (A := A) w₂
        obtain ⟨d₃⟩ := tuple_nonempty_of_nonempty (A := A) w₃
        refine ⟨mkBig (mkNumb ⟨0, Nat.succ_pos _⟩) (mkNumb ⟨0, Nat.succ_pos _⟩) x d₂ d₃,
          rfl, rfl, show splitTupleLeft (splitTupleRight (w₁ := [.numb, .numb])
            (mkBig _ _ x d₂ d₃)) = x by simp [mkBig],
          .inl ⟨rfl, rfl, by simpa [mkBig] using h⟩⟩⟩)

lemma evalFormula_sifp3_2 (ts : ∀ i : Fin w₂.length, FPOrdTerm sig Δ Γ (w₂[i])) (v : Tuple A Γ) :
    evalFormula A I (sifp3_2 F₁ F₂ F₃ ts) v ↔
      (ifpIter3
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₁ (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₂ (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₃ (appendTuple x v))
        (Fintype.card (Tuple A w₁) + Fintype.card (Tuple A w₂) + Fintype.card (Tuple A w₃))).2.1
        (fun i ↦ evalTerm A I (ts i) v) := by
  refine evalFormula_sifpQueryCore A I false true (2 + w₁.length)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (sort_w2 w₁ w₂ w₃ (w₂ ++ Γ)) F₁ F₂ F₃ (unrollSifp3 F₁ F₂ F₃ 3).2.1 ts v
    (fun y ↦ splitTupleLeft (splitTupleRight (splitTupleRight (w₁ := [.numb, .numb]) y)))
    (fun [Nonempty A] y x i ↦ heq_big_w2_split y (appendTuple x v) i) _
    (fun [IsEmpty A] x ↦ (evalFormula_unrollSifp3 A I F₁ F₂ F₃ v 3).2.1 x |>.trans
      ((ifpIter3_stabilizes _ _ _ (sifp3_isEmpty_le_3 ‹IsEmpty A› w₁ w₂ w₃)).2.1 x))
    (fun [Nonempty A] x ↦ ⟨fun ⟨_, h1, h2, hproj, hifp⟩ ↦ by
        rw [← hproj]
        exact hifp.elim (fun ⟨h, _⟩ ↦ absurd h h1) (fun h ↦ h.elim (fun ⟨_, _, h⟩ ↦ h)
          (fun ⟨_, h, _⟩ ↦ absurd h2 h)),
      fun h ↦ by
        obtain ⟨d₁⟩ := tuple_nonempty_of_nonempty (A := A) w₁
        obtain ⟨d₃⟩ := tuple_nonempty_of_nonempty (A := A) w₃
        let c₁ : SortVal A .numb := mkNumb ⟨1, by have := Fintype.card_pos (α := A); omega⟩
        have hc₁ : (numbFin c₁).val ≠ 0 := by simp [c₁]
        refine ⟨mkBig c₁ (mkNumb ⟨0, Nat.succ_pos _⟩) d₁ x d₃, hc₁, rfl,
          show splitTupleLeft (splitTupleRight (splitTupleRight (w₁ := [.numb, .numb])
            (mkBig c₁ _ d₁ x d₃))) = x by simp [mkBig],
          .inr (.inl ⟨hc₁, rfl, by simpa [mkBig] using h⟩)⟩⟩)

lemma evalFormula_sifp3Third (ts : ∀ i : Fin w₃.length, FPOrdTerm sig Δ Γ (w₃[i])) (v : Tuple A Γ) :
    evalFormula A I (sifp3Third F₁ F₂ F₃ ts) v ↔
      (ifpIter3
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₁ (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₂ (appendTuple x v))
        (fun X₁ X₂ X₃ x ↦ evalFormula A (PredAssign.cons X₁ (PredAssign.cons X₂
          (PredAssign.cons X₃ I))) F₃ (appendTuple x v))
        (Fintype.card (Tuple A w₁) + Fintype.card (Tuple A w₂) + Fintype.card (Tuple A w₃))).2.2
        (fun i ↦ evalTerm A I (ts i) v) := by
  refine evalFormula_sifpQueryCore A I true false (2 + w₁.length + w₂.length)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (sort_w3 w₁ w₂ w₃ (w₃ ++ Γ)) F₁ F₂ F₃ (unrollSifp3 F₁ F₂ F₃ 3).2.2 ts v
    (fun y ↦ splitTupleRight (splitTupleRight (splitTupleRight (w₁ := [.numb, .numb]) y)))
    (fun [Nonempty A] y x i ↦ heq_big_w3_split y (appendTuple x v) i) _
    (fun [IsEmpty A] x ↦ (evalFormula_unrollSifp3 A I F₁ F₂ F₃ v 3).2.2 x |>.trans
      ((ifpIter3_stabilizes _ _ _ (sifp3_isEmpty_le_3 ‹IsEmpty A› w₁ w₂ w₃)).2.2 x))
    (fun [Nonempty A] x ↦ ⟨fun ⟨_, h1, h2, hproj, hifp⟩ ↦ by
        rw [← hproj]
        exact hifp.elim (fun ⟨_, h, _⟩ ↦ absurd h h2) (fun h ↦ h.elim (fun ⟨h, _⟩ ↦ absurd h1 h)
          (fun ⟨_, _, h⟩ ↦ h)),
      fun h ↦ by
        obtain ⟨d₁⟩ := tuple_nonempty_of_nonempty (A := A) w₁
        obtain ⟨d₂⟩ := tuple_nonempty_of_nonempty (A := A) w₂
        let c₁ : SortVal A .numb := mkNumb ⟨1, by have := Fintype.card_pos (α := A); omega⟩
        have hc₁ : (numbFin c₁).val ≠ 0 := by simp [c₁]
        refine ⟨mkBig (mkNumb ⟨0, Nat.succ_pos _⟩) c₁ d₁ d₂ x, rfl, hc₁,
          show splitTupleRight (splitTupleRight (splitTupleRight (w₁ := [.numb, .numb])
            (mkBig _ c₁ d₁ d₂ x))) = x by simp [mkBig],
          .inr (.inr ⟨rfl, hc₁, by simpa [mkBig] using h⟩)⟩⟩)

end Sifp3Eval

end Papers.arxiv_2609_00499
