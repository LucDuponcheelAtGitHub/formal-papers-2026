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

public import Papers.arxiv_2609_00499.ColouredGraphs

/-!
# `FPC` Parameter-Reindexing Reduction `oPBCG_{k₁, k₂} → oPBCG_{k₁}` (`rem:pcbgkk`)

Formalizes Remark `rem:pcbgkk` (`ColouredAut.tex:121-125`) and its proof in Appendix A
(`appendix.tex:272-282`) of Anatole Dahan, *Subgroup Accessibility in Group Order Logic*
(`arXiv:2609.00499`), including list-indexing helpers `getElem_append_eq_left` and
`getElem_append_eq_right`.
-/

public section

namespace Papers.arxiv_2609_00499

universe u

/-- Class `oPBCG_{k₁, k₂}` (`rem:pcbgkk`, `ColouredAut.tex:121-125`): coloured graphs over
`pbcgSig k₂` whose local groups `Γ_i` satisfy `|Γ_i| < |A|^{k₁}` while `Φ` uses `k₂ + 1` numerical
parameters. -/
structure IsOPBCGTwo (k₁ k₂ : ℕ) (A : Type u) [Fintype A] [TypedStructure (pbcgSig k₂) A] :
    Prop where
  /-- `⪯^A` is a total preorder on `A`. -/
  isTotalPreord : IsTotalPreorder (pbcgPreord k₂ A)
  /-- Every local group `Γ_i` contains `Aut(A_i)`. -/
  aut_le_local : ∀ i : Fin (numColours (pbcgPreord k₂ A)),
    localAutSubgroup k₂ A i ≤ localPhiGroup k₂ A i
  /-- Every local group satisfies the tighter bound `|Γ_i| < |A|^{k₁}`. -/
  card_local_lt_k1 : ∀ i : Fin (numColours (pbcgPreord k₂ A)),
    Nat.card (localPhiGroup k₂ A i) < (Fintype.card A) ^ k₁
  /-- Each slice `Φ^A(μ, ν)` is uniformly well-formed on `A_μ`. -/
  phi_well_formed :
    (∀ (μ : SortVal A VarSort.numb) (ν : Tuple A (List.replicate k₂ VarSort.numb)),
      (∀ s t : A, ¬ pbcgPhi k₂ A μ ν s t) ∨
      ∃ (_hμ : (numbFin μ).val < numColours (pbcgPreord k₂ A))
        (γ : Equiv.Perm ↥(colourClass k₂ A (numbFin μ).val)),
        ∀ s t : A, pbcgPhi k₂ A μ ν s t ↔
          ∃ (hs : s ∈ colourClass k₂ A (numbFin μ).val), (γ ⟨s, hs⟩).val = t) ∨
    (∀ (μ : SortVal A VarSort.numb) (ν : Tuple A (List.replicate k₂ VarSort.numb)),
      (∀ s t : A, ¬ pbcgPhi k₂ A μ ν s t) ∨
      ∃ (hμ : (numbFin μ).val < numColours (pbcgPreord k₂ A))
        (γ : Equiv.Perm ↥(colourClass k₂ A (numbFin μ).val)),
        ∀ s t : A, pbcgPhi k₂ A μ ν s t ↔
          singleColourPerm isTotalPreord ⟨(numbFin μ).val, hμ⟩ γ s = t)

section Reindex

/-- Index into the left part of a concatenated list `l₁ ++ l₂`. -/
lemma getElem_append_eq_left {α : Type*} (l₁ l₂ : List α) (i : ℕ)
    {h : i < (l₁ ++ l₂).length} (h₁ : i < l₁.length) :
    (l₁ ++ l₂)[i]'h = l₁[i]'h₁ :=
  List.getElem_append_left h₁

/-- Index into the right part of a concatenated list `l₁ ++ l₂` at `i = l₁.length + j`. -/
lemma getElem_append_eq_right {α : Type*} (l₁ l₂ : List α) (i j : ℕ)
    {h : i < (l₁ ++ l₂).length} (hj : j < l₂.length) (hij : i = l₁.length + j) :
    (l₁ ++ l₂)[i]'h = l₂[j]'hj := by
  subst hij
  simp

/-- Structural length synthesis for two-sorted context words `List VarSort`. -/
class HasLen (l : List VarSort) (n : outParam ℕ) : Prop where
  /-- Length equality `l.length = n`. -/
  len_eq : l.length = n

/-- Fallback `HasLen` instance for opaque or variable context lists. -/
instance (priority := low) instHasLenSelf (l : List VarSort) : HasLen l l.length := ⟨rfl⟩

/-- `HasLen` instance for the empty context `[]`. -/
instance instHasLenNil : HasLen [] 0 := ⟨rfl⟩

/-- `HasLen` instance for `s :: l`. -/
instance instHasLenCons (s : VarSort) (l : List VarSort) (n : ℕ) [h : HasLen l n] :
    HasLen (s :: l) (n + 1) := ⟨congrArg (· + 1) h.len_eq⟩

/-- `HasLen` instance for `List.replicate k s`. -/
instance instHasLenReplicate (k : ℕ) (s : VarSort) :
    HasLen (List.replicate k s) k := ⟨List.length_replicate⟩

/-- `HasLen` instance for `l₁ ++ l₂`. -/
instance instHasLenAppend (l₁ l₂ : List VarSort) (n₁ n₂ : ℕ)
    [h₁ : HasLen l₁ n₁] [h₂ : HasLen l₂ n₂] :
    HasLen (l₁ ++ l₂) (n₁ + n₂) :=
  ⟨by rw [List.length_append, h₁.len_eq, h₂.len_eq]⟩

/-- Prove `i < l.length` from `i < n` via `HasLen l n`. -/
lemma lt_len {l : List VarSort} {n : ℕ} [h : HasLen l n] {i : ℕ} (hi : i < n) :
    i < l.length := h.len_eq.symm ▸ hi

/-- Prove `m ≤ l.length` from `m ≤ n` via `HasLen l n`. -/
lemma le_len {l : List VarSort} {n : ℕ} [h : HasLen l n] {m : ℕ} (hm : m ≤ n) :
    m ≤ l.length := h.len_eq.symm ▸ hm

/-- Prove `i = l.length + j` from `i = n + j` via `HasLen l n`. -/
lemma eq_len_add {l : List VarSort} {n : ℕ} [h : HasLen l n] {i j : ℕ} (hij : i = n + j) :
    i = l.length + j := h.len_eq.symm ▸ hij

/-- Extract `j.val < n` from `j : Fin l.length` via `HasLen l n`. -/
lemma fin_lt_len {l : List VarSort} {n : ℕ} [h : HasLen l n] (j : Fin l.length) :
    j.val < n := h.len_eq ▸ j.isLt

/-- Typeclass witnessing that every sort in `l` is `VarSort.numb`. -/
class IsAllNumb (l : List VarSort) : Prop where
  /-- Every element of `l` equals `VarSort.numb`. -/
  out : ∀ x ∈ l, x = VarSort.numb

/-- `IsAllNumb` instance for `[]`. -/
instance instIsAllNumbNil : IsAllNumb [] := ⟨fun _ h ↦ False.elim (List.not_mem_nil h)⟩

/-- `IsAllNumb` instance for `VarSort.numb :: l`. -/
instance instIsAllNumbCons (l : List VarSort) [h : IsAllNumb l] :
    IsAllNumb (VarSort.numb :: l) :=
  ⟨fun _ hx ↦ (List.mem_cons.mp hx).elim id (h.out _)⟩

/-- `IsAllNumb` instance for `List.replicate n VarSort.numb`. -/
instance instIsAllNumbReplicate (n : ℕ) : IsAllNumb (List.replicate n VarSort.numb) :=
  ⟨fun _ hx ↦ (List.mem_replicate.mp hx).2⟩

/-- `IsAllNumb` instance for `l₁ ++ l₂`. -/
instance instIsAllNumbAppend (l₁ l₂ : List VarSort) [h₁ : IsAllNumb l₁]
    [h₂ : IsAllNumb l₂] : IsAllNumb (l₁ ++ l₂) :=
  ⟨fun _ hx ↦ (List.mem_append.mp hx).elim (h₁.out _) (h₂.out _)⟩

/-- Every element of an `IsAllNumb` context has sort `VarSort.numb`. -/
lemma getElem_isAllNumb {l : List VarSort} [h : IsAllNumb l] (i : Fin l.length) :
    l[i] = VarSort.numb :=
  getElem_all_numb h.out i

/-- Atomic formula `Φ(μ, ν, s, t)` placed at arbitrary variable positions in context `Γ`. -/
def phiRelAt {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    FPOrdFormula (pbcgSig k) Δ Γ :=
  let p_head : Fin ([VarSort.numb] : List VarSort).length → Fin Γ.length := fun _ ↦ i_μ
  let hp_head : ∀ j : Fin ([VarSort.numb] : List VarSort).length, Γ[p_head j] =
    ([VarSort.numb])[j] :=
    fun ⟨0, _⟩ ↦ h_μ
  let p_st : Fin ([VarSort.elem, VarSort.elem] : List VarSort).length → Fin Γ.length :=
    fun ⟨j, _⟩ ↦ match j with | 0 => i_s | 1 => i_t
  let hp_st : ∀ j : Fin ([VarSort.elem, VarSort.elem] : List VarSort).length, Γ[p_st j] =
    ([VarSort.elem, VarSort.elem])[j] :=
    fun ⟨j, _⟩ ↦ match j with | 0 => h_s | 1 => h_t
  .rel ((PBCGRel.phi (k := k)) :
    (pbcgSig k).Rel (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])) fun idx ↦
    varAt (pairIdx (pairIdx p_head p_ν) p_st idx)
      (pairIdx_sort (pairIdx_sort hp_head hp_ν) hp_st idx)

/-- `phiRelAt` belongs to `FO`. -/
lemma phiRelAt_isFO {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    IsFO (phiRelAt (k := k) (Δ := Δ) i_μ h_μ p_ν hp_ν i_s i_t h_s h_t) :=
  rel_isFO _ fun _ ↦ varAt_isFrag _ _

/-- `phiRelAt` belongs to `FPC`. -/
lemma phiRelAt_isFPC {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    IsFPC (phiRelAt (k := k) (Δ := Δ) i_μ h_μ p_ν hp_ν i_s i_t h_s h_t) :=
  rel_isFrag _ fun _ ↦ varAt_isFrag _ _

/-- Semantics of `phiRelAt`. -/
lemma eval_phiRelAt {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    {Δ : List (List VarSort)} {Γ : List VarSort} (I : PredAssign A Δ)
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem)
    (v : Tuple A Γ) (μ : SortVal A VarSort.numb) (ν : Tuple A (List.replicate k VarSort.numb))
    (s t : A)
    (hμv : HEq (v i_μ) μ) (hνv : ∀ j, HEq (v (p_ν j)) (ν j))
    (hsv : HEq (v i_s) s) (htv : HEq (v i_t) t) :
    evalFormula A I (phiRelAt (k := k) i_μ h_μ p_ν hp_ν i_s i_t h_s h_t) v ↔
      pbcgPhi k A μ ν s t := by
  rw [phiRelAt, evalFormula_rel, pbcgPhi_iff]
  have h1 : ∀ j : Fin ([VarSort.numb] : List VarSort).length,
      HEq (v i_μ) (consTuple μ nilTuple j) := fun ⟨0, _⟩ ↦ hμv
  have hcons : appendTuple (consTuple μ nilTuple) ν = consTuple μ ν := by
    ext ⟨j, _⟩; cases j <;> rfl
  rw [← hcons]
  apply iff_of_eq; congr 1; ext idx
  exact evalTerm_varAt_heq (sig := pbcgSig k) A I _ _ v
    (pairIdx_heq _ _ v (appendTuple (consTuple μ nilTuple) ν)
      (consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple))
      (pairIdx_heq _ _ v (consTuple μ nilTuple) ν h1 hνv)
      (fun ⟨j, _⟩ ↦ by match j with | 0 => exact hsv | 1 => exact htv) idx)

private def isNewPhiFormula (k₂ : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k₂) Δ (List.replicate k₂ VarSort.numb ++ [VarSort.numb]) :=
  let wk₂ : List VarSort := List.replicate k₂ VarSort.numb
  let Γ₀ : List VarSort := wk₂ ++ [VarSort.numb]
  let Γ₁ : List VarSort := [VarSort.elem, VarSort.elem] ++ Γ₀
  let Γ₂ : List VarSort := [VarSort.elem, VarSort.elem] ++ (wk₂ ++ Γ₀)
  let hnumb1 : ∀ j : Fin k₂,
      Γ₁[2 + j.val]'(lt_len (by have := j.isLt; omega)) = VarSort.numb := fun j ↦
    (getElem_append_eq_right [VarSort.elem, VarSort.elem] Γ₀ (2 + j.val) j.val
      (lt_len (by have := j.isLt; omega)) rfl).trans
      (getElem_isAllNumb ⟨j.val, lt_len (by have := j.isLt; omega)⟩)
  let hμ1 : Γ₁[2 + k₂]'(lt_len (by omega)) = VarSort.numb :=
    (getElem_append_eq_right [VarSort.elem, VarSort.elem] Γ₀ (2 + k₂) k₂
      (lt_len (by omega)) rfl).trans
      (getElem_isAllNumb ⟨k₂, lt_len (by omega)⟩)
  let hnumb2_q : ∀ j : Fin k₂,
      Γ₂[2 + j.val]'(lt_len (by have := j.isLt; omega)) = VarSort.numb := fun j ↦
    (getElem_append_eq_right [VarSort.elem, VarSort.elem] (wk₂ ++ Γ₀) (2 + j.val) j.val
      (lt_len (by have := j.isLt; omega)) rfl).trans
      (getElem_isAllNumb ⟨j.val, lt_len (by have := j.isLt; omega)⟩)
  let hnumb2_p : ∀ j : Fin k₂,
      Γ₂[2 + k₂ + j.val]'(lt_len (by have := j.isLt; omega)) = VarSort.numb := fun j ↦
    (getElem_append_eq_right [VarSort.elem, VarSort.elem] (wk₂ ++ Γ₀)
      (2 + k₂ + j.val) (k₂ + j.val)
      (lt_len (by have := j.isLt; omega)) (by dsimp; omega)).trans
      (getElem_isAllNumb ⟨k₂ + j.val, lt_len (by have := j.isLt; omega)⟩)
  let hμ2 : Γ₂[2 + 2 * k₂]'(lt_len (by omega)) = VarSort.numb :=
    (getElem_append_eq_right [VarSort.elem, VarSort.elem] (wk₂ ++ Γ₀) (2 + 2 * k₂) (2 * k₂)
      (lt_len (by omega)) rfl).trans
      (getElem_isAllNumb ⟨2 * k₂, lt_len (by omega)⟩)
  let hlex_q : ∀ j : Fin k₂,
      (wk₂ ++ Γ₀)[0 + j.val]'(lt_len (by have := j.isLt; omega)) = VarSort.numb :=
    fun j ↦ getElem_isAllNumb ⟨0 + j.val, lt_len (by have := j.isLt; omega)⟩
  let hlex_p : ∀ j : Fin k₂,
      (wk₂ ++ Γ₀)[k₂ + j.val]'(lt_len (by have := j.isLt; omega)) = VarSort.numb :=
    fun j ↦ getElem_isAllNumb ⟨k₂ + j.val, lt_len (by have := j.isLt; omega)⟩
  let φ_p2 := phiRelAt ⟨2 + 2 * k₂, lt_len (by omega)⟩ hμ2
    (repIdx (2 + k₂) (le_len (by omega))) (repSort hnumb2_p)
    ⟨0, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl
  let φ_q2 := phiRelAt ⟨2 + 2 * k₂, lt_len (by omega)⟩ hμ2
    (repIdx 2 (le_len (by omega))) (repSort hnumb2_q)
    ⟨0, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl
  .and
    (exTuple [VarSort.elem, VarSort.elem]
      (phiRelAt ⟨2 + k₂, lt_len (by omega)⟩ hμ1
        (repIdx 2 (le_len (by omega))) (repSort hnumb1)
        ⟨0, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl))
    (allTuple wk₂ (.imp
      (placeReplicate2 (tupleLexLtFormula k₂) 0 k₂
        (le_len (by omega)) (le_len (by omega)) hlex_q hlex_p)
      (exTuple [VarSort.elem, VarSort.elem]
        (.or (.and φ_p2 (.not φ_q2)) (.and (.not φ_p2) φ_q2)))))

private lemma isNewPhiFormula_isFO (k₂ : ℕ) {Δ : List (List VarSort)} :
    IsFO (isNewPhiFormula k₂ (Δ := Δ)) :=
  and_isFO (exTuple_isFO (phiRelAt_isFO _ _ _ _ _ _ rfl rfl))
    (allTuple_isFO (imp_isFO (placeReplicate2_isFrag _ _ _ _ _ _ (tupleLexLtFormula_isFO k₂))
      (exTuple_isFO (or_isFO
        (and_isFO (phiRelAt_isFO _ _ _ _ _ _ rfl rfl)
          (not_isFO (phiRelAt_isFO _ _ _ _ _ _ rfl rfl)))
        (and_isFO (not_isFO (phiRelAt_isFO _ _ _ _ _ _ rfl rfl))
          (phiRelAt_isFO _ _ _ _ _ _ rfl rfl))))))

private lemma eval_isNewPhiFormula {k₂ : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k₂) A] {Δ : List (List VarSort)} (I : PredAssign A Δ)
    (p : Tuple A (List.replicate k₂ VarSort.numb)) (μ : SortVal A VarSort.numb) :
    evalFormula A I (isNewPhiFormula k₂) (appendTuple p (consTuple μ nilTuple)) ↔
      (∃ s t : A, pbcgPhi k₂ A μ p s t) ∧
      ∀ q : Tuple A (List.replicate k₂ VarSort.numb), numbTupleVal q < numbTupleVal p →
        pbcgPhi k₂ A μ p ≠ pbcgPhi k₂ A μ q := by
  let wk₂ : List VarSort := List.replicate k₂ VarSort.numb
  let u₀ := appendTuple p (consTuple μ nilTuple)
  rw [isNewPhiFormula, evalFormula_and, evalFormula_exTuple, evalFormula_allTuple]
  refine and_congr ?_ (forall_congr' fun q ↦ ?_)
  · constructor
    · rintro ⟨st, hst⟩
      let s : A := st ⟨0, by decide⟩; let t : A := st ⟨1, by decide⟩
      refine ⟨s, t, Iff.mp ?_ hst⟩
      refine eval_phiRelAt (k := k₂) I _ _ _ _ _ _ rfl rfl (appendTuple st u₀) μ p s t ?_ ?_
        (appendTuple_get_left_heq st u₀ (j := ⟨0, by decide⟩) rfl)
        (appendTuple_get_left_heq st u₀ (j := ⟨1, by decide⟩) rfl)
      · exact (appendTuple_get_right_heq st u₀ (j := ⟨k₂, by simp +zetaDelta⟩) rfl).trans
          (appendTuple_get_right_heq p (consTuple μ nilTuple)
            (j := ⟨0, by simp⟩) (by simp +zetaDelta))
      · intro j
        exact (appendTuple_get_right_heq st u₀
          (j := ⟨j.val, lt_len (by have := fin_lt_len j; omega)⟩) rfl).trans
          (appendTuple_get_left_heq p (consTuple μ nilTuple) rfl)
    · rintro ⟨s, t, hst⟩
      let st : Tuple A [VarSort.elem, VarSort.elem] :=
        consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple)
      refine ⟨st, Iff.mpr ?_ hst⟩
      refine eval_phiRelAt (k := k₂) I _ _ _ _ _ _ rfl rfl (appendTuple st u₀) μ p s t ?_ ?_
        (appendTuple_get_left_heq st u₀ (j := ⟨0, by decide⟩) rfl)
        (appendTuple_get_left_heq st u₀ (j := ⟨1, by decide⟩) rfl)
      · exact (appendTuple_get_right_heq st u₀ (j := ⟨k₂, by simp +zetaDelta⟩) rfl).trans
          (appendTuple_get_right_heq p (consTuple μ nilTuple)
            (j := ⟨0, by simp⟩) (by simp +zetaDelta))
      · intro j
        exact (appendTuple_get_right_heq st u₀
          (j := ⟨j.val, lt_len (by have := fin_lt_len j; omega)⟩) rfl).trans
          (appendTuple_get_left_heq p (consTuple μ nilTuple) rfl)
  rw [evalFormula_imp, evalFormula_exTuple]
  apply imp_congr
  · refine Iff.trans ?_ (evalFormula_tupleLexLtFormula (sig := pbcgSig k₂) A I k₂ q p)
    exact evalFormula_placeReplicate2 (sig := pbcgSig k₂) I
      (tupleLexLtFormula k₂) 0 k₂ _ _ _ _ (appendTuple q u₀) q p
      (fun j ↦ appendTuple_get_left_heq q u₀ (Nat.zero_add j.val))
      (fun _ ↦ heq_b1 q p (consTuple μ nilTuple) (by simp +zetaDelta))
  refine Iff.trans (exists_congr fun st ↦ ?_)
    (show (∃ st : Tuple A [VarSort.elem, VarSort.elem],
        let s := st ⟨0, by decide⟩; let t := st ⟨1, by decide⟩
        (pbcgPhi k₂ A μ p s t ∧ ¬ pbcgPhi k₂ A μ q s t) ∨
        (¬ pbcgPhi k₂ A μ p s t ∧ pbcgPhi k₂ A μ q s t)) ↔
      pbcgPhi k₂ A μ p ≠ pbcgPhi k₂ A μ q from ?_)
  · let s := st ⟨0, by decide⟩; let t := st ⟨1, by decide⟩
    let w := appendTuple st (appendTuple q u₀)
    have hμw : HEq (w ⟨2 + 2 * k₂, lt_len (by omega)⟩) μ :=
      (appendTuple_get_right_heq st (appendTuple q u₀)
        (j := ⟨2 * k₂, lt_len (by omega)⟩) rfl).trans
        (heq_tail2 q p (consTuple μ nilTuple) (j := ⟨0, by simp⟩) (by simp +zetaDelta; omega))
    have hpw : ∀ j : Fin wk₂.length,
        HEq (w ⟨2 + k₂ + j.val, by have := j.isLt; simp +zetaDelta at *; omega⟩) (p j) :=
      fun j ↦ (appendTuple_get_right_heq st (appendTuple q u₀)
        (j := ⟨k₂ + j.val, by have := j.isLt; simp +zetaDelta at *; omega⟩)
        (by dsimp; omega)).trans (heq_b1 q p (consTuple μ nilTuple) (by simp +zetaDelta))
    have hqw : ∀ j : Fin wk₂.length,
        HEq (w ⟨2 + j.val, by have := j.isLt; simp +zetaDelta at *; omega⟩) (q j) :=
      fun j ↦ (appendTuple_get_right_heq st (appendTuple q u₀)
        (j := ⟨j.val, by have := j.isLt; simp +zetaDelta at *; omega⟩) rfl).trans
        (appendTuple_get_left_heq q u₀ rfl)
    have hsw : HEq (w ⟨0, by simp +zetaDelta⟩) s :=
      appendTuple_get_left_heq st (appendTuple q u₀) (j := ⟨0, by decide⟩) rfl
    have htw : HEq (w ⟨1, by simp +zetaDelta⟩) t :=
      appendTuple_get_left_heq st (appendTuple q u₀) (j := ⟨1, by decide⟩) rfl
    simp only [evalFormula_or, evalFormula_and, evalFormula_not]
    refine or_congr (and_congr ?_ (not_congr ?_)) (and_congr (not_congr ?_) ?_)
    · exact eval_phiRelAt (k := k₂) I _ _ _ _ _ _ rfl rfl w μ p s t hμw hpw hsw htw
    · exact eval_phiRelAt (k := k₂) I _ _ _ _ _ _ rfl rfl w μ q s t hμw hqw hsw htw
    · exact eval_phiRelAt (k := k₂) I _ _ _ _ _ _ rfl rfl w μ p s t hμw hpw hsw htw
    · exact eval_phiRelAt (k := k₂) I _ _ _ _ _ _ rfl rfl w μ q s t hμw hqw hsw htw
  · constructor
    · rintro ⟨st, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ heq
      · exact h2 (heq ▸ h1)
      · exact h1 (heq ▸ h2)
    · intro hne
      by_contra hno
      apply hne; funext s t; apply propext
      by_contra hiff
      apply hno
      let st : Tuple A [VarSort.elem, VarSort.elem] :=
        consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple)
      by_cases hp_st : pbcgPhi k₂ A μ p s t
      · exact ⟨st, Or.inl ⟨hp_st, fun hq_st ↦ hiff ⟨fun _ ↦ hq_st, fun _ ↦ hp_st⟩⟩⟩
      · have hq_st : pbcgPhi k₂ A μ q s t := by
          by_contra hnq; exact hiff ⟨fun h ↦ False.elim (hp_st h), fun h ↦ False.elim (hnq h)⟩
        exact ⟨st, Or.inr ⟨hp_st, hq_st⟩⟩

private def reindexCountPred (k₂ : ℕ) :
    FPOrdFormula (pbcgSig k₂) []
      (List.replicate k₂ VarSort.numb ++ (List.replicate k₂ VarSort.numb ++ [VarSort.numb])) :=
  let wk₂ : List VarSort := List.replicate k₂ VarSort.numb
  let hcnt_q : Fin (wk₂ ++ [VarSort.numb]).length → Fin (wk₂ ++ (wk₂ ++ [VarSort.numb])).length :=
    fun i ↦
      if h : i.val < k₂ then ⟨i.val, lt_len (by omega)⟩
      else ⟨2 * k₂, lt_len (by omega)⟩
  let hcnt_q_sort : ∀ i, (wk₂ ++ (wk₂ ++ [VarSort.numb]))[hcnt_q i] = (wk₂ ++ [VarSort.numb])[i] :=
    fun i ↦ (getElem_isAllNumb (hcnt_q i)).trans (getElem_isAllNumb i).symm
  let hlex_qp1 : ∀ j : Fin k₂,
      (wk₂ ++ (wk₂ ++ [VarSort.numb]))[0 + j.val]'(lt_len (by have := j.isLt; omega)) =
        VarSort.numb :=
    fun j ↦ getElem_isAllNumb ⟨0 + j.val, lt_len (by have := j.isLt; omega)⟩
  let hlex_qp2 : ∀ j : Fin k₂,
      (wk₂ ++ (wk₂ ++ [VarSort.numb]))[k₂ + j.val]'(lt_len (by have := j.isLt; omega)) =
        VarSort.numb :=
    fun j ↦ getElem_isAllNumb ⟨k₂ + j.val, lt_len (by have := j.isLt; omega)⟩
  .and (placeReplicate2 (tupleLexLtFormula k₂) 0 k₂
      (le_len (by omega)) (le_len (by omega)) hlex_qp1 hlex_qp2)
    (mapVarFormula hcnt_q hcnt_q_sort (isNewPhiFormula k₂))

/-- `FPC` parameter-reindexing formula `Φ'(μ, x, s, t)` (`rem:pcbgkk`, `appendix.tex:276-280`)
compressing `k₂ + 1` numerical parameters to `k₁ + 1` numerical parameters. -/
def reindexPhiFormula (k₁ k₂ : ℕ) :
    FPOrdFormula (pbcgSig k₂) [] (List.replicate (k₁ +
      1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :=
  let wk₁ : List VarSort := List.replicate k₁ VarSort.numb
  let wk₂ : List VarSort := List.replicate k₂ VarSort.numb
  let Γ_out : List VarSort := List.replicate (k₁ + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]
  let Γ_p : List VarSort := wk₂ ++ Γ_out
  let hΓp_numb : ∀ (m : ℕ) (_hm : m < k₂ + (k₁ + 1)) (h : m < Γ_p.length),
      Γ_p[m]'h = VarSort.numb := fun m hm h ↦ by
    by_cases hlt : m < k₂
    · exact (getElem_append_eq_left wk₂ Γ_out m (lt_len hlt)).trans
        (getElem_isAllNumb ⟨m, lt_len hlt⟩)
    · exact (getElem_append_eq_right wk₂ Γ_out m (m - k₂)
        (lt_len (by omega)) (eq_len_add (by omega))).trans
        ((getElem_append_eq_left (List.replicate (k₁ + 1) VarSort.numb)
          [VarSort.elem, VarSort.elem] (m - k₂) (lt_len (by omega))).trans
          (List.getElem_replicate _))
  let hnew_p : Fin (wk₂ ++ [VarSort.numb]).length → Fin Γ_p.length := fun i ↦
    if _ : i.val < k₂ then ⟨i.val, lt_len (by omega)⟩
    else ⟨k₂, lt_len (by omega)⟩
  let hnew_p_sort : ∀ i, Γ_p[hnew_p i] = (wk₂ ++ [VarSort.numb])[i] := fun i ↦
    (hΓp_numb (hnew_p i).val (by dsimp only [hnew_p]; split <;> (dsimp; omega))
      (hnew_p i).isLt).trans
      (getElem_isAllNumb i).symm
  let countF : FPOrdFormula (pbcgSig k₂) [] (wk₁ ++ (wk₂ ++ [VarSort.numb])) :=
    countNumbTupleFormula k₂ k₁ (reindexCountPred k₂)
  let hcnt_place : Fin (wk₁ ++ (wk₂ ++ [VarSort.numb])).length → Fin Γ_p.length := fun i ↦
    if _ : i.val < k₁ then ⟨k₂ + 1 + i.val, lt_len (by omega)⟩
    else if _ : i.val < k₁ + k₂ then ⟨i.val - k₁, lt_len (by omega)⟩
    else ⟨k₂, lt_len (by omega)⟩
  let hcnt_place_sort : ∀ i, Γ_p[hcnt_place i] = (wk₁ ++ (wk₂ ++ [VarSort.numb]))[i] := fun i ↦
    (hΓp_numb (hcnt_place i).val
      (by
        dsimp only [hcnt_place]
        split
        · dsimp; omega
        · split <;> (dsimp; omega))
      (hcnt_place i).isLt).trans (getElem_isAllNumb i).symm
  let hμ_p : Γ_p[k₂]'(lt_len (by omega)) = VarSort.numb :=
    hΓp_numb k₂ (by omega) (lt_len (by omega))
  let hp_p : ∀ j : Fin k₂,
      Γ_p[0 + j.val]'(lt_len (by have := j.isLt; omega)) = VarSort.numb :=
    fun j ↦ hΓp_numb (0 + j.val) (by have := j.isLt; omega)
      (lt_len (by have := j.isLt; omega))
  let hs_p : Γ_p[k₂ + k₁ + 1]'(lt_len (by omega)) = VarSort.elem :=
    (getElem_append_eq_right wk₂ Γ_out (k₂ + k₁ + 1) (k₁ + 1)
      (lt_len (by omega)) (eq_len_add (by omega))).trans
      (getElem_append_eq_right (List.replicate (k₁ + 1) VarSort.numb)
        [VarSort.elem, VarSort.elem] (k₁ + 1) 0 (by decide) (eq_len_add (by omega)))
  let ht_p : Γ_p[k₂ + k₁ + 2]'(lt_len (by omega)) = VarSort.elem :=
    (getElem_append_eq_right wk₂ Γ_out (k₂ + k₁ + 2) (k₁ + 2)
      (lt_len (by omega)) (eq_len_add (by omega))).trans
      (getElem_append_eq_right (List.replicate (k₁ + 1) VarSort.numb)
        [VarSort.elem, VarSort.elem] (k₁ + 2) 1 (by decide) (eq_len_add (by omega)))
  exTuple wk₂ (conjList [
    mapVarFormula hnew_p hnew_p_sort (isNewPhiFormula k₂),
    mapVarFormula hcnt_place hcnt_place_sort countF,
    phiRelAt ⟨k₂, lt_len (by omega)⟩ hμ_p
      (repIdx 0 (le_len (by omega))) (repSort hp_p)
      ⟨k₂ + k₁ + 1, lt_len (by omega)⟩
      ⟨k₂ + k₁ + 2, lt_len (by omega)⟩ hs_p ht_p
  ])

/-- `reindexPhiFormula k₁ k₂` belongs to `FPC`. -/
lemma reindexPhiFormula_isFPC (k₁ k₂ : ℕ) : IsFPC (reindexPhiFormula k₁ k₂) :=
  exTuple_isFPC (conjList_isFPC fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · exact mapVarFormula_isFPC _ _ (isNewPhiFormula_isFO k₂).toIsFPC
    · exact mapVarFormula_isFPC _ _ (countNumbTupleFormula_isFPC k₂ k₁
        (and_isFPC (placeReplicate2_isFrag _ _ _ _ _ _ (tupleLexLtFormula_isFO k₂).toIsFPC)
          (mapVarFormula_isFPC _ _ (isNewPhiFormula_isFO k₂).toIsFPC)))
    · exact phiRelAt_isFPC _ _ _ _ _ _ _ _)

/-- Reindexed `pbcgSig k₁`-structure induced on `A` by `reindexPhiFormula k₁ k₂`
(`rem:pcbgkk`, `ColouredAut.tex:121-125`). -/
@[instance_reducible]
noncomputable def reindexOPBCGStruct (k₁ k₂ : ℕ) (A : Type u) [Fintype A]
    [TypedStructure (pbcgSig k₂) A] : TypedStructure (pbcgSig k₁) A where
  relSet {w} R := {xs | match w, R with
    | _, .edge => TypedStructure.interp (sig := pbcgSig k₂) (PBCGRel.edge (k := k₂)) xs
    | _, .preord => TypedStructure.interp (sig := pbcgSig k₂) (PBCGRel.preord (k := k₂)) xs
    | _, .phi => evalFormula A PredAssign.nil (reindexPhiFormula k₁ k₂) xs}

/-- **Remark (`rem:pcbgkk`, `ColouredAut.tex:121-125`, `appendix.tex:272-282`)**: the `FPC`
interpretation `reindexPhiFormula k₁ k₂` maps every structure `A ∈ oPBCG_{k₁, k₂}` into `oPBCG_{k₁}`
while preserving the edge relation, colour preorder, local groups `Γ_i`, and global automorphism
group `Aut(A)`. -/
theorem rem_pcbgkk (k₁ k₂ : ℕ) :
    IsFPC (reindexPhiFormula k₁ k₂) ∧
    ∀ (A : Type u) [Fintype A] [TypedStructure (pbcgSig k₂) A],
      IsOPBCGTwo k₁ k₂ A →
      @IsOPBCG k₁ A _ (reindexOPBCGStruct k₁ k₂ A) ∧
      @autSubgroup (pbcgSig k₁) A _ (reindexOPBCGStruct k₁ k₂ A) = autSubgroup (pbcgSig k₂) A := by
  refine ⟨reindexPhiFormula_isFPC k₁ k₂, fun A _ _ h₂ ↦ ?_⟩
  classical
  let inst₁ := reindexOPBCGStruct k₁ k₂ A
  let wk₁ := List.replicate k₁ VarSort.numb
  let wk₂ := List.replicate k₂ VarSort.numb
  let isNew (μ : SortVal A VarSort.numb) (p : Tuple A wk₂) : Prop :=
    (∃ s t : A, pbcgPhi k₂ A μ p s t) ∧
    ∀ q : Tuple A wk₂, numbTupleVal q < numbTupleVal p → pbcgPhi k₂ A μ p ≠ pbcgPhi k₂ A μ q
  have hphi₁ : ∀ (μ : SortVal A VarSort.numb) (x : Tuple A wk₁) (s t : A),
      @pbcgPhi k₁ A _ inst₁ μ x s t ↔
        ∃ p : Tuple A wk₂, isNew μ p ∧
          numbTupleVal x = (Finset.univ.filter fun q : Tuple A wk₂ ↦
            numbTupleVal q < numbTupleVal p ∧ isNew μ q).card ∧
          pbcgPhi k₂ A μ p s t := by
    intro μ x s t
    change evalFormula A PredAssign.nil (reindexPhiFormula k₁ k₂)
      (appendTuple (consTuple μ x)
        (consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple))) ↔ _
    rw [reindexPhiFormula, evalFormula_exTuple]
    refine exists_congr fun p ↦ ?_
    let v_out := appendTuple (consTuple μ x)
      (consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple))
    let u := appendTuple p v_out
    simp only [evalFormula_conjList, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    apply and_congr
    · refine Iff.trans ?_ (eval_isNewPhiFormula PredAssign.nil p μ)
      refine evalFormula_mapVarFormula_heq (sig := pbcgSig k₂) A PredAssign.nil _ _
        (appendTuple p (consTuple μ nilTuple)) u (fun i ↦ ?_) (isNewPhiFormula k₂)
      by_cases h : i.val < k₂
      · exact (tuple_get_heq u (j := ⟨i.val, lt_len (by omega)⟩)
          (by simp +zetaDelta [h])).trans
          ((appendTuple_get_left_heq p v_out
            (i := ⟨i.val, lt_len (by omega)⟩)
            (j := ⟨i.val, lt_len h⟩) rfl).trans
            (appendTuple_get_left_heq p (consTuple μ nilTuple)
              (i := i) (j := ⟨i.val, lt_len h⟩) rfl).symm)
      · have hi : i.val = k₂ := by have := fin_lt_len i; omega
        exact (tuple_get_heq u (j := ⟨k₂, lt_len (by omega)⟩)
          (by simp +zetaDelta [h])).trans
          ((appendTuple_get_right_heq p v_out (j := ⟨0, lt_len (by omega)⟩)
              (eq_len_add (l := wk₂) rfl)).trans
            ((appendTuple_get_left_heq (consTuple μ x) _ (j := ⟨0, by simp⟩) rfl).trans
              (appendTuple_get_right_heq p (consTuple μ nilTuple) (i := i)
                (j := ⟨0, by simp⟩) (eq_len_add (by dsimp; omega))).symm))
    apply and_congr
    · refine Iff.trans ?_
        (Iff.trans
          (evalFormula_countNumbTupleFormula (sig := pbcgSig k₂) A PredAssign.nil k₂ k₁
            (reindexCountPred k₂) x (appendTuple p (consTuple μ nilTuple))) ?_)
      · exact evalFormula_mapVarFormula_heq (sig := pbcgSig k₂) A PredAssign.nil _ _
          (appendTuple x (appendTuple p (consTuple μ nilTuple))) u (fun i ↦ by
            by_cases hc1 : i.val < k₁
            · exact (tuple_get_heq u (j := ⟨k₂ + 1 + i.val, lt_len (by omega)⟩)
                (by simp +zetaDelta [hc1])).trans
                ((appendTuple_get_right_heq p v_out
                  (j := ⟨i.val + 1, lt_len (by omega)⟩)
                  (eq_len_add (by dsimp; omega))).trans
                  ((appendTuple_get_left_heq (consTuple μ x) _
                      (j := ⟨i.val + 1, lt_len (by omega)⟩) rfl).trans
                    (appendTuple_get_left_heq x (appendTuple p (consTuple μ nilTuple))
                      (i := i) (j := ⟨i.val, lt_len hc1⟩) rfl).symm))
            · by_cases hc2 : i.val < k₁ + k₂
              · exact (tuple_get_heq u (j := ⟨i.val - k₁, lt_len (by omega)⟩)
                  (by simp +zetaDelta [hc1, hc2])).trans
                  ((appendTuple_get_left_heq p v_out
                    (i := ⟨i.val - k₁, lt_len (by omega)⟩)
                    (j := ⟨i.val - k₁, lt_len (by omega)⟩) rfl).trans
                    ((heq_b1 x p (consTuple μ nilTuple)
                        (i := i) (j := ⟨i.val - k₁, lt_len (by omega)⟩)
                        (eq_len_add (by dsimp; omega))).symm))
              · have hi : i.val = k₁ + k₂ := by have := fin_lt_len i; omega
                exact (tuple_get_heq u (j := ⟨k₂, lt_len (by omega)⟩)
                  (by simp +zetaDelta [hc1, hc2])).trans
                  ((appendTuple_get_right_heq p v_out (j := ⟨0, lt_len (by omega)⟩)
                      (eq_len_add (l := wk₂) rfl)).trans
                    ((appendTuple_get_left_heq (consTuple μ x) _ (j := ⟨0, by simp⟩) rfl).trans
                      (heq_tail2 x p (consTuple μ nilTuple) (i := i)
                        (j := ⟨0, by simp⟩) (by simp +zetaDelta; omega)).symm)))
          (countNumbTupleFormula k₂ k₁ (reindexCountPred k₂))
      · apply iff_of_eq; congr 1; congr 1; ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, reindexCountPred, evalFormula_and]
        apply and_congr
        · refine Iff.trans ?_
            (evalFormula_tupleLexLtFormula (sig := pbcgSig k₂) A PredAssign.nil k₂ q p)
          exact evalFormula_placeReplicate2 (sig := pbcgSig k₂) PredAssign.nil
            (tupleLexLtFormula k₂) 0 k₂ _ _ _ _
            (appendTuple q (appendTuple p (consTuple μ nilTuple))) q p
            (fun j ↦ appendTuple_get_left_heq q _ (Nat.zero_add j.val))
            (fun _ ↦ heq_b1 q p (consTuple μ nilTuple) (by simp +zetaDelta))
        · refine Iff.trans ?_ (eval_isNewPhiFormula PredAssign.nil q μ)
          let u_qp := appendTuple q (appendTuple p (consTuple μ nilTuple))
          exact evalFormula_mapVarFormula_heq (sig := pbcgSig k₂) A PredAssign.nil _ _
            (appendTuple q (consTuple μ nilTuple)) u_qp (fun i ↦ by
              by_cases h : i.val < k₂
              · exact (tuple_get_heq u_qp (j := ⟨i.val, lt_len (by omega)⟩)
                  (by simp +zetaDelta [h])).trans
                  ((appendTuple_get_left_heq q (appendTuple p (consTuple μ nilTuple))
                    (i := ⟨i.val, lt_len (by omega)⟩)
                    (j := ⟨i.val, lt_len h⟩) rfl).trans
                    (appendTuple_get_left_heq q (consTuple μ nilTuple)
                      (i := i) (j := ⟨i.val, lt_len h⟩) rfl).symm)
              · have hi : i.val = k₂ := by have := fin_lt_len i; omega
                exact (tuple_get_heq u_qp (j := ⟨2 * k₂, lt_len (by omega)⟩)
                  (by simp +zetaDelta [h])).trans
                  ((heq_tail2 q p (consTuple μ nilTuple) (j := ⟨0, by simp⟩)
                      (by simp +zetaDelta; omega)).trans
                    (appendTuple_get_right_heq q (consTuple μ nilTuple) (i := i)
                      (j := ⟨0, by simp⟩) (eq_len_add (by dsimp; omega))).symm))
            (isNewPhiFormula k₂)
    · refine eval_phiRelAt (k := k₂) PredAssign.nil _ _ _ _ _ _ _ _ u μ p s t ?_ ?_ ?_ ?_
      · exact (appendTuple_get_right_heq p v_out (j := ⟨0, lt_len (by omega)⟩)
            (eq_len_add (l := wk₂) rfl)).trans
          (appendTuple_get_left_heq (consTuple μ x) _ (j := ⟨0, by simp⟩) rfl)
      · intro j; exact appendTuple_get_left_heq p v_out (Nat.zero_add j.val)
      · exact (appendTuple_get_right_heq p v_out
          (j := ⟨k₁ + 1, lt_len (by omega)⟩) (eq_len_add (by dsimp; omega))).trans
          (appendTuple_get_right_heq (consTuple μ x)
            (consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple))
            (j := ⟨0, by decide⟩) (eq_len_add rfl))
      · exact (appendTuple_get_right_heq p v_out
          (j := ⟨k₁ + 2, lt_len (by omega)⟩) (eq_len_add (by dsimp; omega))).trans
          (appendTuple_get_right_heq (consTuple μ x)
            (consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple))
            (j := ⟨1, by decide⟩) (eq_len_add rfl))
  have hp_uniq : ∀ (μ : SortVal A VarSort.numb) (x : Tuple A wk₁) (p₁ p₂ : Tuple A wk₂),
      isNew μ p₁ → isNew μ p₂ →
      numbTupleVal x = (Finset.univ.filter fun q : Tuple A wk₂ ↦
        numbTupleVal q < numbTupleVal p₁ ∧ isNew μ q).card →
      numbTupleVal x = (Finset.univ.filter fun q : Tuple A wk₂ ↦
        numbTupleVal q < numbTupleVal p₂ ∧ isNew μ q).card → p₁ = p₂ := by
    intro μ x p₁ p₂ hn₁ hn₂ hc₁ hc₂
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (numbTupleVal_injective h)) with hlt | hgt
    · have hssub : (Finset.univ.filter fun q : Tuple A wk₂ ↦
          numbTupleVal q < numbTupleVal p₁ ∧ isNew μ q) ⊂
          (Finset.univ.filter fun q : Tuple A wk₂ ↦
            numbTupleVal q < numbTupleVal p₂ ∧ isNew μ q) := by
        refine ⟨fun q hq ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨lt_trans hq.1 hlt, hq.2⟩
        · have hmem : p₁ ∈ Finset.univ.filter (fun q : Tuple A wk₂ ↦
              numbTupleVal q < numbTupleVal p₂ ∧ isNew μ q) := by simp [hlt, hn₁]
          exact lt_irrefl _ (Finset.mem_filter.mp (hsub hmem)).2.1
      have hclt := Finset.card_lt_card hssub; omega
    · have hssub : (Finset.univ.filter fun q : Tuple A wk₂ ↦
          numbTupleVal q < numbTupleVal p₂ ∧ isNew μ q) ⊂
          (Finset.univ.filter fun q : Tuple A wk₂ ↦
            numbTupleVal q < numbTupleVal p₁ ∧ isNew μ q) := by
        refine ⟨fun q hq ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨lt_trans hq.1 hgt, hq.2⟩
        · have hmem : p₂ ∈ Finset.univ.filter (fun q : Tuple A wk₂ ↦
              numbTupleVal q < numbTupleVal p₁ ∧ isNew μ q) := by simp [hgt, hn₂]
          exact lt_irrefl _ (Finset.mem_filter.mp (hsub hmem)).2.1
      have hclt := Finset.card_lt_card hssub; omega
  have hex_min_new : ∀ (μ : SortVal A VarSort.numb) (p₀ : Tuple A wk₂),
      (∃ s t : A, pbcgPhi k₂ A μ p₀ s t) →
      ∃ p : Tuple A wk₂, isNew μ p ∧ pbcgPhi k₂ A μ p = pbcgPhi k₂ A μ p₀ := by
    intro μ p₀ hne
    let hex_n : ∃ v : ℕ, ∃ p : Tuple A wk₂, numbTupleVal p = v ∧
        pbcgPhi k₂ A μ p = pbcgPhi k₂ A μ p₀ := ⟨numbTupleVal p₀, p₀, rfl, rfl⟩
    let p_m := (Nat.find_spec hex_n).choose
    have hp_val : numbTupleVal p_m = Nat.find hex_n := (Nat.find_spec hex_n).choose_spec.1
    have hp_eq : pbcgPhi k₂ A μ p_m = pbcgPhi k₂ A μ p₀ := (Nat.find_spec hex_n).choose_spec.2
    refine ⟨p_m, ⟨by rwa [hp_eq], fun q hlt hq_eq ↦ ?_⟩, hp_eq⟩
    rw [hp_val] at hlt
    exact Nat.find_min hex_n hlt ⟨q, rfl, hq_eq.symm.trans hp_eq⟩
  have hnew_card_lt : ∀ (i : Fin (numColours (pbcgPreord k₂ A))),
      let μ_i : SortVal A VarSort.numb :=
        mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
      (Finset.univ.filter fun q : Tuple A wk₂ ↦ isNew μ_i q).card < (Fintype.card A) ^ k₁ := by
    intro i μ_i
    let S_new := Finset.univ.filter fun q : Tuple A wk₂ ↦ isNew μ_i q
    rcases h₂.phi_well_formed with hwf_supp | hwf_ext
    · have hex_g : ∀ q : ↥S_new, ∃ γ : ↥(localPhiGroup k₂ A i),
          ∀ s t : A, pbcgPhi k₂ A μ_i q.1 s t ↔
            ∃ (hs : s ∈ colourClass k₂ A i.val), (γ.1 ⟨s, hs⟩).val = t := fun ⟨q, hq⟩ ↦ by
        have hnq := (Finset.mem_filter.mp hq).2
        rcases hwf_supp μ_i q with hemp | ⟨_hμ, γ, hsupp⟩
        · rcases hnq.1 with ⟨s, t, hst⟩; exact False.elim (hemp s t hst)
        · refine ⟨⟨γ, Subgroup.subset_closure ⟨q, fun a b ↦ ?_⟩⟩, hsupp⟩
          rw [hsupp a.val b.val]
          exact ⟨fun ⟨_, heq⟩ ↦ Subtype.ext heq, fun heq ↦ ⟨a.2, congrArg Subtype.val heq⟩⟩
      let f : ↥S_new → ↥(localPhiGroup k₂ A i) := fun q ↦ (hex_g q).choose
      have hinj : Function.Injective f := fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hf ↦ by
        have hrel_eq : pbcgPhi k₂ A μ_i q₁ = pbcgPhi k₂ A μ_i q₂ := by
          funext s t; apply propext
          rw [(hex_g ⟨q₁, hq₁⟩).choose_spec, (hex_g ⟨q₂, hq₂⟩).choose_spec,
            show (hex_g ⟨q₁, hq₁⟩).choose = (hex_g ⟨q₂, hq₂⟩).choose from hf]
        apply Subtype.ext
        rcases lt_trichotomy (numbTupleVal q₁) (numbTupleVal q₂) with hlt | heq | hgt
        · exact False.elim (((Finset.mem_filter.mp hq₂).2.2 q₁ hlt) hrel_eq.symm)
        · exact numbTupleVal_injective heq
        · exact False.elim (((Finset.mem_filter.mp hq₁).2.2 q₂ hgt) hrel_eq)
      calc S_new.card = Nat.card ↥S_new :=
          (Nat.card_eq_fintype_card.trans (Fintype.card_coe S_new)).symm
        _ ≤ Nat.card (localPhiGroup k₂ A i) := Nat.card_le_card_of_injective f hinj
        _ < (Fintype.card A) ^ k₁ := h₂.card_local_lt_k1 i
    · have hex_g : ∀ q : ↥S_new, ∃ γ : ↥(localPhiGroup k₂ A i),
          ∀ s t : A, pbcgPhi k₂ A μ_i q.1 s t ↔
            singleColourPerm h₂.isTotalPreord i γ.1 s = t := fun ⟨q, hq⟩ ↦ by
        have hnq := (Finset.mem_filter.mp hq).2
        rcases hwf_ext μ_i q with hemp | ⟨hμ, γ, hext⟩
        · rcases hnq.1 with ⟨s, t, hst⟩; exact False.elim (hemp s t hst)
        · let γ' : Equiv.Perm ↥(colourClass k₂ A i.val) := γ
          have hext' : ∀ s t : A, pbcgPhi k₂ A μ_i q s t ↔
              singleColourPerm h₂.isTotalPreord i γ' s = t := hext
          refine ⟨⟨γ', Subgroup.subset_closure ⟨q, fun a b ↦ ?_⟩⟩, hext'⟩
          rw [hext' a.val b.val, singleColourPerm_apply_same]
          exact Subtype.ext_iff.symm
      let f : ↥S_new → ↥(localPhiGroup k₂ A i) := fun q ↦ (hex_g q).choose
      have hinj : Function.Injective f := fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hf ↦ by
        have hrel_eq : pbcgPhi k₂ A μ_i q₁ = pbcgPhi k₂ A μ_i q₂ := by
          funext s t; apply propext
          rw [(hex_g ⟨q₁, hq₁⟩).choose_spec, (hex_g ⟨q₂, hq₂⟩).choose_spec,
            show (hex_g ⟨q₁, hq₁⟩).choose = (hex_g ⟨q₂, hq₂⟩).choose from hf]
        apply Subtype.ext
        rcases lt_trichotomy (numbTupleVal q₁) (numbTupleVal q₂) with hlt | heq | hgt
        · exact False.elim (((Finset.mem_filter.mp hq₂).2.2 q₁ hlt) hrel_eq.symm)
        · exact numbTupleVal_injective heq
        · exact False.elim (((Finset.mem_filter.mp hq₁).2.2 q₂ hgt) hrel_eq)
      calc S_new.card = Nat.card ↥S_new :=
          (Nat.card_eq_fintype_card.trans (Fintype.card_coe S_new)).symm
        _ ≤ Nat.card (localPhiGroup k₂ A i) := Nat.card_le_card_of_injective f hinj
        _ < (Fintype.card A) ^ k₁ := h₂.card_local_lt_k1 i
  -- Every slice pbcgPhi₁ μ x is either empty or equals pbcgPhi₂ μ p for a unique isNew p:
  have hslice_eq : ∀ (μ : SortVal A VarSort.numb) (x : Tuple A wk₁),
      (∀ s t : A, ¬ @pbcgPhi k₁ A _ inst₁ μ x s t) ∨
      ∃ p : Tuple A wk₂, isNew μ p ∧ @pbcgPhi k₁ A _ inst₁ μ x = pbcgPhi k₂ A μ p := by
    intro μ x
    by_cases hex : ∃ s t : A, @pbcgPhi k₁ A _ inst₁ μ x s t
    · right
      rcases hex with ⟨s₀, t₀, h0⟩
      obtain ⟨p, hnp, hxp, _⟩ := (hphi₁ μ x s₀ t₀).mp h0
      refine ⟨p, hnp, funext fun s ↦ funext fun t ↦ propext ?_⟩
      rw [hphi₁]
      exact ⟨fun ⟨p', hnp', hxp', hp'st⟩ ↦ (hp_uniq μ x p' p hnp' hnp hxp' hxp) ▸ hp'st,
        fun hpst ↦ ⟨p, hnp, hxp, hpst⟩⟩
    · left; intro s t h; exact hex ⟨s, t, h⟩
  -- Converse: every non-empty slice pbcgPhi₂ μ_i p₀ (for i < m) appears as pbcgPhi₁ μ_i x:
  have hslice_surj : ∀ (i : Fin (numColours (pbcgPreord k₂ A))) (p₀ : Tuple A wk₂),
      let μ_i : SortVal A VarSort.numb :=
        mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
      (∃ s t : A, pbcgPhi k₂ A μ_i p₀ s t) →
      ∃ x : Tuple A wk₁, @pbcgPhi k₁ A _ inst₁ μ_i x = pbcgPhi k₂ A μ_i p₀ := by
    intro i p₀ μ_i hne
    obtain ⟨p, hnp, hpeq⟩ := hex_min_new μ_i p₀ hne
    let c := (Finset.univ.filter fun q : Tuple A wk₂ ↦
      numbTupleVal q < numbTupleVal p ∧ isNew μ_i q).card
    have hc_lt : c < (Fintype.card A + 1) ^ k₁ := by
      have hssub : (Finset.univ.filter fun q : Tuple A wk₂ ↦
          numbTupleVal q < numbTupleVal p ∧ isNew μ_i q) ⊂
          (Finset.univ.filter fun q : Tuple A wk₂ ↦ isNew μ_i q) := by
        refine ⟨fun q hq ↦ ?_,
          fun hsub ↦ lt_irrefl _ (Finset.mem_filter.mp (hsub (by simp [hnp]))).2.1⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq.2
      exact lt_of_lt_of_le (lt_trans (Finset.card_lt_card hssub) (hnew_card_lt i))
        (Nat.pow_le_pow_left (Nat.le_succ _) k₁)
    let x := natToNumbTuple A k₁ c
    have hx_val : numbTupleVal x = c := numbTupleVal_natToNumbTuple hc_lt
    refine ⟨x, funext fun s ↦ funext fun t ↦ propext ?_⟩
    rw [hphi₁, ← hpeq]
    exact ⟨fun ⟨p', hnp', hxp', hp'st⟩ ↦ (hp_uniq μ_i x p' p hnp' hnp hxp' hx_val) ▸ hp'st,
      fun hpst ↦ ⟨p, hnp, hx_val, hpst⟩⟩
  -- Equality of localPhiGenSet, localPhiGroup, and localAutSubgroup:
  have hgen_eq : ∀ i : Fin (numColours (pbcgPreord k₂ A)),
      @localPhiGenSet k₁ A _ inst₁ i = localPhiGenSet k₂ A i := fun i ↦ by
    let μ_i : SortVal A VarSort.numb :=
      mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
    obtain ⟨a₀, ha₀⟩ := exists_colourRank_eq h₂.isTotalPreord i.isLt
    ext γ; constructor
    · rintro ⟨x, hx⟩
      have hne : ∃ s t : A, @pbcgPhi k₁ A _ inst₁ μ_i x s t :=
        ⟨a₀, (γ ⟨a₀, ha₀⟩).val, (hx ⟨a₀, ha₀⟩ (γ ⟨a₀, ha₀⟩)).mpr rfl⟩
      rcases hslice_eq μ_i x with hemp | ⟨p, _, hpeq⟩
      · rcases hne with ⟨s, t, hst⟩; exact False.elim (hemp s t hst)
      · refine ⟨p, fun a b ↦ ?_⟩
        change pbcgPhi k₂ A μ_i p a.val b.val ↔ γ a = b
        rw [← hpeq]; exact hx a b
    · rintro ⟨p₀, hp₀⟩
      have hne : ∃ s t : A, pbcgPhi k₂ A μ_i p₀ s t :=
        ⟨a₀, (γ ⟨a₀, ha₀⟩).val, (hp₀ ⟨a₀, ha₀⟩ (γ ⟨a₀, ha₀⟩)).mpr rfl⟩
      obtain ⟨x, hxeq⟩ := hslice_surj i p₀ hne
      refine ⟨x, fun a b ↦ ?_⟩
      change @pbcgPhi k₁ A _ inst₁ μ_i x a.val b.val ↔ γ a = b
      rw [hxeq]; exact hp₀ a b
  have hgrp_eq : ∀ i : Fin (numColours (pbcgPreord k₂ A)),
      @localPhiGroup k₁ A _ inst₁ i = localPhiGroup k₂ A i := fun i ↦ by
    rw [@localPhiGroup_eq_closure k₁ A _ inst₁ i, localPhiGroup_eq_closure, hgen_eq i]; rfl
  have haut_loc_eq : ∀ i : Fin (numColours (pbcgPreord k₂ A)),
      @localAutSubgroup k₁ A _ inst₁ i = localAutSubgroup k₂ A i := fun i ↦ by
    let μ_i : SortVal A VarSort.numb :=
      mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
    ext π; constructor
    · rintro ⟨he, hφ₁⟩
      refine ⟨he, fun p₀ a b ↦ ?_⟩
      change pbcgPhi k₂ A μ_i p₀ (π a).val (π b).val ↔ pbcgPhi k₂ A μ_i p₀ a.val b.val
      by_cases hne : ∃ s t : A, pbcgPhi k₂ A μ_i p₀ s t
      · obtain ⟨x, hxeq⟩ := hslice_surj i p₀ hne
        rw [← hxeq]; exact hφ₁ x a b
      · push Not at hne
        exact ⟨fun h ↦ False.elim (hne _ _ h), fun h ↦ False.elim (hne _ _ h)⟩
    · rintro ⟨he, hφ₂⟩
      refine ⟨he, fun x a b ↦ ?_⟩
      change @pbcgPhi k₁ A _ inst₁ μ_i x (π a).val (π b).val ↔
        @pbcgPhi k₁ A _ inst₁ μ_i x a.val b.val
      rcases hslice_eq μ_i x with hemp | ⟨p, _, hpeq⟩
      · exact ⟨fun h ↦ False.elim (hemp _ _ h), fun h ↦ False.elim (hemp _ _ h)⟩
      · rw [hpeq]; exact hφ₂ p a b
  have hwf₁ : @IsOPBCG k₁ A _ inst₁ :=
    { isTotalPreord := h₂.isTotalPreord
      aut_le_local := fun i ↦ by
        rw [haut_loc_eq i, hgrp_eq i]; exact h₂.aut_le_local i
      card_local_lt := fun i ↦ by
        rw [hgrp_eq i]; exact h₂.card_local_lt_k1 i
      phi_well_formed := by
        rcases h₂.phi_well_formed with hwf_supp | hwf_ext
        · left; intro μ x
          rcases hslice_eq μ x with hemp | ⟨p, hnp, hpeq⟩
          · exact Or.inl hemp
          · rcases hwf_supp μ p with hemp_p | ⟨hμ, γ, hsupp⟩
            · rcases hnp.1 with ⟨s, t, hst⟩; exact False.elim (hemp_p s t hst)
            · exact Or.inr ⟨hμ, γ, fun s t ↦ by rw [hpeq]; exact hsupp s t⟩
        · right; intro μ x
          rcases hslice_eq μ x with hemp | ⟨p, hnp, hpeq⟩
          · exact Or.inl hemp
          · rcases hwf_ext μ p with hemp_p | ⟨hμ, γ, hext⟩
            · rcases hnp.1 with ⟨s, t, hst⟩; exact False.elim (hemp_p s t hst)
            · exact Or.inr ⟨hμ, γ, fun s t ↦ by rw [hpeq]; exact hext s t⟩ }
  have haut_eq : @autSubgroup (pbcgSig k₁) A _ inst₁ = autSubgroup (pbcgSig k₂) A := by
    apply le_antisymm
    · intro σ hσ
      rw [mem_autSubgroup_iff]
      intro w R xs
      cases R with
      | edge => exact (@mem_autSubgroup_iff (pbcgSig k₁) A _ inst₁ σ).mp hσ PBCGRel.edge xs
      | preord => exact (@mem_autSubgroup_iff (pbcgSig k₁) A _ inst₁ σ).mp hσ PBCGRel.preord xs
      | phi =>
        let μ_ν := splitTupleLeft (w₁ := List.replicate (k₂ + 1) VarSort.numb) xs
        let xy := splitTupleRight (w₁ := List.replicate (k₂ + 1) VarSort.numb) xs
        let μ : SortVal A VarSort.numb := μ_ν ⟨0, by simp⟩
        let ν : Tuple A wk₂ := fun i ↦ μ_ν i.succ
        let s : A := xy ⟨0, by decide⟩; let t : A := xy ⟨1, by decide⟩
        have hxs : xs =
            appendTuple (consTuple μ ν)
              (consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple)) := by
          rw [← appendTuple_splitTuple xs]; congr 1
          · ext ⟨j, _⟩; cases j <;> rfl
          · ext ⟨j, _⟩; match j with | 0 => rfl | 1 => rfl
        have hm : mapTuple σ xs =
            appendTuple (consTuple μ ν)
              (consTuple (s := VarSort.elem) (σ s) (consTuple (s :=
                VarSort.elem) (σ t) nilTuple)) := by
          rw [hxs, mapTuple_append]; congr 1
          · exact mapTuple_replicate_numb_self (k := k₂ + 1) σ (consTuple μ ν)
          · ext ⟨j, _⟩; match j with | 0 => rfl | 1 => rfl
        rw [hm, hxs]; change pbcgPhi k₂ A μ ν (σ s) (σ t) ↔ pbcgPhi k₂ A μ ν s t
        by_cases hne : ∃ a b : A, pbcgPhi k₂ A μ ν a b
        · have hμ_lt : (numbFin μ).val < numColours (pbcgPreord k₂ A) := by
            rcases h₂.phi_well_formed with hwf | hwf <;>
              rcases hwf μ ν with hemp | ⟨hμ, _⟩
            · rcases hne with ⟨a, b, hab⟩; exact False.elim (hemp a b hab)
            · exact hμ
            · rcases hne with ⟨a, b, hab⟩; exact False.elim (hemp a b hab)
            · exact hμ
          let i : Fin (numColours (pbcgPreord k₂ A)) := ⟨(numbFin μ).val, hμ_lt⟩
          let μ_i : SortVal A VarSort.numb :=
            mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
          have hμ_eq : μ_i = μ := numbFin_injective (Fin.ext rfl)
          rw [← hμ_eq] at hne ⊢
          obtain ⟨x, hxeq⟩ := hslice_surj i ν hne
          rw [← hxeq]
          have hφ1 := (@mem_autSubgroup_iff (pbcgSig k₁) A _ inst₁ σ).mp hσ PBCGRel.phi
            (appendTuple (consTuple μ_i x)
              (consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple)))
          have hm1 : mapTuple σ (appendTuple (consTuple μ_i x)
              (consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple))) =
              appendTuple (consTuple μ_i x)
                (consTuple (s := VarSort.elem) (σ s) (consTuple (s :=
                  VarSort.elem) (σ t) nilTuple)) := by
            rw [mapTuple_append]; congr 1
            · exact mapTuple_replicate_numb_self (k := k₁ + 1) σ (consTuple μ_i x)
            · ext ⟨j, _⟩; match j with | 0 => rfl | 1 => rfl
          rwa [hm1] at hφ1
        · push Not at hne; simp [hne]
    · intro σ hσ
      rw [@mem_autSubgroup_iff (pbcgSig k₁) A _ inst₁]
      intro w R xs
      cases R with
      | edge => exact (mem_autSubgroup_iff.mp hσ) PBCGRel.edge xs
      | preord => exact (mem_autSubgroup_iff.mp hσ) PBCGRel.preord xs
      | phi =>
        have heqv := evalFormula_equiv (autToTypedEquiv ⟨σ, hσ⟩) PredAssign.nil
          (reindexPhiFormula k₁ k₂) xs
        rw [mapPredAssign_nil] at heqv
        exact heqv
  exact ⟨hwf₁, haut_eq⟩

/-- Without `phi_well_formed`, a `pbcgSig k₂`-structure with `k₁ = 1`, `k₂ = 3`, and
`|Γ_i| = 1 < |A|^{k₁}` (on `A = Fin 3`) can carry `5 > (|A| + 1)^{k₁} = 4` distinct non-empty
non-permutation slices in `Φ`, which cannot be reindexed into `k₁` numerical parameters without
dropping slices and altering `Φ`-automorphisms (`rem:pcbgkk`, `appendix.tex:274-281`). -/
lemma opbcgTwo_nonperm_slices_exceed_k1 :
    ∃ (Φ_slices : Fin 5 → Fin 3 → Fin 3 → Prop),
      Function.Injective Φ_slices ∧
      (∀ (idx : Fin 5) (γ : Equiv.Perm (Fin 3)), ¬ (∀ a b, Φ_slices idx a b ↔ γ a = b)) ∧
      (Fintype.card (Fin 3) + 1) ^ 1 < 5 := by
  let Φ_slices : Fin 5 → Fin 3 → Fin 3 → Prop := fun idx a b ↦
    match idx.val with
    | 0 => a = 0 ∧ b = 0
    | 1 => a = 0 ∧ b = 1
    | 2 => a = 0 ∧ b = 2
    | 3 => a = 1 ∧ b = 0
    | _ => a = 1 ∧ b = 1
  refine ⟨Φ_slices, fun i j hij ↦ ?_, fun idx γ h ↦ ?_, by decide⟩
  · fin_cases i <;> fin_cases j
    all_goals first | rfl | {
      have h00 := congrFun (congrFun hij 0) 0
      have h01 := congrFun (congrFun hij 0) 1
      have h02 := congrFun (congrFun hij 0) 2
      have h10 := congrFun (congrFun hij 1) 0
      simp [Φ_slices] at h00 h01 h02 h10 }
  · have h2 := (h 2 (γ 2)).mpr rfl
    fin_cases idx <;> simp [Φ_slices] at h2

/-- Place `colourRankFormula k` at variable positions `i_μ`, `i_x` in context `Γ`. -/
def colourRankAt {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ i_x : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb) (h_x : Γ[i_x] = VarSort.elem) :
    FPOrdFormula (pbcgSig k) Δ Γ :=
  mapVarFormula (fun ⟨j, _⟩ ↦ match j with | 0 => i_μ | 1 => i_x)
    (fun ⟨j, _⟩ ↦ by match j with | 0 => exact h_μ | 1 => exact h_x)
    (colourRankFormula k)

lemma colourRankAt_isFPC {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ i_x : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb) (h_x : Γ[i_x] = VarSort.elem) :
    IsFPC (colourRankAt (k := k) (Δ := Δ) i_μ i_x h_μ h_x) :=
  mapVarFormula_isFPC _ _ (colourRankFormula_isFPC k)

lemma eval_colourRankAt {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    {Δ : List (List VarSort)} {Γ : List VarSort} (I : PredAssign A Δ)
    (hR : IsTotalPreorder (pbcgPreord k A))
    (i_μ i_x : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb) (h_x : Γ[i_x] = VarSort.elem)
    (v : Tuple A Γ) (μ : SortVal A VarSort.numb) (x : A)
    (hμv : HEq (v i_μ) μ) (hxv : HEq (v i_x) x) :
    evalFormula A I (colourRankAt (k := k) i_μ i_x h_μ h_x) v ↔
      (numbFin μ).val = colourRank (pbcgPreord k A) x := by
  refine Iff.trans ?_ (evalFormula_colourRankFormula A I hR μ x)
  exact evalFormula_mapVarFormula_heq (sig := pbcgSig k) A I _ _
    (consTuple μ (consTuple (s := VarSort.elem) x nilTuple)) v
    (fun ⟨j, _⟩ ↦ by match j with | 0 => exact hμv | 1 => exact hxv)
    (colourRankFormula k)

/-- Normalized `FPC` local-generator formula `phiExtFormula(μ, p, s, t)` extending each non-empty
local generator `Φ(μ, p)` on colour class `A_μ` by the identity on `A \ A_μ`. -/
def phiExtFormula (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) Δ (List.replicate (k +
      1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :=
  let W : List VarSort := List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]
  let hW_μ : ∀ {pre : List VarSort},
      (pre ++ W)[pre.length]'(lt_len (by omega)) = VarSort.numb := fun {pre} ↦
    (getElem_append_eq_right pre W pre.length 0
      (lt_len (by omega)) (Nat.add_zero _).symm).trans
      ((getElem_append_eq_left (List.replicate (k + 1) VarSort.numb)
        [VarSort.elem, VarSort.elem] 0 (lt_len (by omega))).trans (List.getElem_replicate _))
  let hW_p : ∀ {pre : List VarSort} (j : Fin k),
      (pre ++ W)[pre.length + 1 + j.val]'(lt_len (by have := j.isLt; omega)) =
        VarSort.numb := fun {pre} j ↦
    (getElem_append_eq_right pre W (pre.length + 1 + j.val) (1 + j.val)
      (lt_len (by have := j.isLt; omega)) (by omega)).trans
      ((getElem_append_eq_left (List.replicate (k + 1) VarSort.numb)
        [VarSort.elem, VarSort.elem] (1 + j.val) (lt_len (by have := j.isLt; omega))).trans
        (List.getElem_replicate _))
  let hW_s : W[k + 1]'(lt_len (by omega)) = VarSort.elem :=
    getElem_append_eq_right (List.replicate (k + 1) VarSort.numb)
      [VarSort.elem, VarSort.elem] (k + 1) 0 (by decide) (eq_len_add (by omega))
  let hW_t : W[k + 2]'(lt_len (by omega)) = VarSort.elem :=
    getElem_append_eq_right (List.replicate (k + 1) VarSort.numb)
      [VarSort.elem, VarSort.elem] (k + 2) 1 (by decide) (eq_len_add (by omega))
  let validCol : FPOrdFormula (pbcgSig k) Δ W :=
    .ex VarSort.elem (colourRankAt ⟨1, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩
      (hW_μ (pre := [VarSort.elem])) rfl)
  let bij1 : FPOrdFormula (pbcgSig k) Δ W :=
    .all VarSort.elem (.imp
      (colourRankAt ⟨1, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩
        (hW_μ (pre := [VarSort.elem])) rfl)
      (.ex VarSort.elem (.and
        (colourRankAt ⟨2, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩
          (hW_μ (pre := [VarSort.elem, VarSort.elem])) rfl)
        (phiRelAt ⟨2, lt_len (by omega)⟩ (hW_μ (pre := [VarSort.elem, VarSort.elem]))
          (repIdx 3 (le_len (by omega)))
          (repSort (hW_p (pre := [VarSort.elem, VarSort.elem])))
          ⟨1, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl))))
  let bij2 : FPOrdFormula (pbcgSig k) Δ W :=
    .all VarSort.elem (.all VarSort.elem (.all VarSort.elem (.imp
      (conjList [
        colourRankAt ⟨3, lt_len (by omega)⟩ ⟨2, lt_len (by omega)⟩
          (hW_μ (pre := [VarSort.elem, VarSort.elem, VarSort.elem])) rfl,
        colourRankAt ⟨3, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩
          (hW_μ (pre := [VarSort.elem, VarSort.elem, VarSort.elem])) rfl,
        colourRankAt ⟨3, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩
          (hW_μ (pre := [VarSort.elem, VarSort.elem, VarSort.elem])) rfl,
        phiRelAt ⟨3, lt_len (by omega)⟩
          (hW_μ (pre := [VarSort.elem, VarSort.elem, VarSort.elem]))
          (repIdx 4 (le_len (by omega)))
          (repSort (hW_p (pre := [VarSort.elem, VarSort.elem, VarSort.elem])))
          ⟨2, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl,
        phiRelAt ⟨3, lt_len (by omega)⟩
          (hW_μ (pre := [VarSort.elem, VarSort.elem, VarSort.elem]))
          (repIdx 4 (le_len (by omega)))
          (repSort (hW_p (pre := [VarSort.elem, VarSort.elem, VarSort.elem])))
          ⟨2, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl
      ])
      (.eq (.var ⟨1, lt_len (by omega)⟩) (.var ⟨0, lt_len (by omega)⟩)))))
  let bij3 : FPOrdFormula (pbcgSig k) Δ W :=
    .all VarSort.elem (.imp
      (colourRankAt ⟨1, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩
        (hW_μ (pre := [VarSort.elem])) rfl)
      (.ex VarSort.elem (.and
        (colourRankAt ⟨2, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩
          (hW_μ (pre := [VarSort.elem, VarSort.elem])) rfl)
        (phiRelAt ⟨2, lt_len (by omega)⟩ (hW_μ (pre := [VarSort.elem, VarSort.elem]))
          (repIdx 3 (le_len (by omega)))
          (repSort (hW_p (pre := [VarSort.elem, VarSort.elem])))
          ⟨0, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl))))
  let hW0_μ : W[0]'(lt_len (by omega)) = VarSort.numb := hW_μ (pre := [])
  let hW0_p : ∀ j : Fin k,
      W[1 + j.val]'(lt_len (by have := j.isLt; omega)) = VarSort.numb := hW_p (pre := [])
  let graphExt : FPOrdFormula (pbcgSig k) Δ W :=
    .or
      (conjList [
        colourRankAt ⟨0, lt_len (by omega)⟩ ⟨k + 1, lt_len (by omega)⟩
          hW0_μ hW_s,
        colourRankAt ⟨0, lt_len (by omega)⟩ ⟨k + 2, lt_len (by omega)⟩
          hW0_μ hW_t,
        phiRelAt ⟨0, lt_len (by omega)⟩ hW0_μ
          (repIdx 1 (le_len (by omega))) (repSort hW0_p)
          ⟨k + 1, lt_len (by omega)⟩ ⟨k + 2, lt_len (by omega)⟩ hW_s hW_t
      ])
      (.and (.not (colourRankAt ⟨0, lt_len (by omega)⟩
          ⟨k + 1, lt_len (by omega)⟩ hW0_μ hW_s))
        (.eq (varAt ⟨k + 1, lt_len (by omega)⟩ hW_s)
          (varAt ⟨k + 2, lt_len (by omega)⟩ hW_t)))
  conjList [validCol, bij1, bij2, bij3, graphExt]

/-- `phiExtFormula k` belongs to the fragment `FPC`. -/
lemma phiExtFormula_isFPC (k : ℕ) {Δ : List (List VarSort)} :
    IsFPC (phiExtFormula k (Δ := Δ)) := by
  refine conjList_isFPC fun ψ hψ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl
  · exact ex_isFPC (colourRankAt_isFPC _ _ _ _)
  · exact all_isFPC (imp_isFPC (colourRankAt_isFPC _ _ _ _)
      (ex_isFPC (and_isFPC (colourRankAt_isFPC _ _ _ _) (phiRelAt_isFPC _ _ _ _ _ _ _ _))))
  · refine all_isFPC (all_isFPC (all_isFPC (imp_isFPC (conjList_isFPC fun χ hχ ↦ ?_)
      (eq_isFrag (var_isFrag _) (var_isFrag _)))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
    rcases hχ with rfl | rfl | rfl | rfl | rfl
    · exact colourRankAt_isFPC _ _ _ _
    · exact colourRankAt_isFPC _ _ _ _
    · exact colourRankAt_isFPC _ _ _ _
    · exact phiRelAt_isFPC _ _ _ _ _ _ _ _
    · exact phiRelAt_isFPC _ _ _ _ _ _ _ _
  · exact all_isFPC (imp_isFPC (colourRankAt_isFPC _ _ _ _)
      (ex_isFPC (and_isFPC (colourRankAt_isFPC _ _ _ _) (phiRelAt_isFPC _ _ _ _ _ _ _ _))))
  · refine or_isFPC (conjList_isFPC fun χ hχ ↦ ?_)
      (and_isFPC (not_isFPC (colourRankAt_isFPC _ _ _ _))
        (eq_isFrag (varAt_isFrag _ _) (varAt_isFrag _ _)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
    rcases hχ with rfl | rfl | rfl
    · exact colourRankAt_isFPC _ _ _ _
    · exact colourRankAt_isFPC _ _ _ _
    · exact phiRelAt_isFPC _ _ _ _ _ _ _ _

private lemma repIdx_val_eq {k : ℕ} {Γ : List VarSort} (o : ℕ) (ho : o + k ≤ Γ.length)
    (j : Fin (List.replicate k VarSort.numb).length) :
    (repIdx o ho j).val = o + j.val := rfl

lemma eval_phiExtFormula_of_on_colour {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] {Δ : List (List VarSort)} (I : PredAssign A Δ)
    (hR : IsTotalPreorder (pbcgPreord k A))
    (μ : SortVal A VarSort.numb) (p : Tuple A (List.replicate k VarSort.numb))
    (hμ : (numbFin μ).val < numColours (pbcgPreord k A))
    (γ : Equiv.Perm ↥(colourClass k A (numbFin μ).val))
    (hγ_on : ∀ x y : ↥(colourClass k A (numbFin μ).val),
      pbcgPhi k A μ p x.val y.val ↔ γ x = y) :
    ∀ s t : A, evalFormula A I (phiExtFormula k)
      (appendTuple (consTuple μ p) (consTuple (s := VarSort.elem) s (consTuple (s :=
        VarSort.elem) t nilTuple))) ↔
      singleColourPerm hR ⟨(numbFin μ).val, hμ⟩ γ s = t := by
  let wk : List VarSort := List.replicate k VarSort.numb
  let v (s t : A) := appendTuple (consTuple μ p) (consTuple (s := VarSort.elem) s (consTuple (s :=
    VarSort.elem) t nilTuple))
  have hμ_v : ∀ s t : A, HEq (v s t ⟨0, by simp +zetaDelta⟩) μ := fun s t ↦
    appendTuple_get_left_heq (consTuple μ p) _ (j := ⟨0, by simp⟩) rfl
  have hp_v : ∀ (s t : A) (j : Fin wk.length),
      HEq (v s t ⟨1 + j.val, by have := j.isLt; simp +zetaDelta at *; omega⟩) (p j) := fun s t j ↦
    appendTuple_get_left_heq (consTuple μ p) _
      (j := ⟨j.val + 1, by have := j.isLt; simp +zetaDelta at *; omega⟩) (Nat.add_comm 1 j.val)
  have hs_v : ∀ s t : A, HEq (v s t ⟨k + 1, by simp +zetaDelta⟩) s := fun s t ↦
    appendTuple_get_right_heq (consTuple μ p) (consTuple (s := VarSort.elem) s (consTuple (s :=
      VarSort.elem) t nilTuple))
      (j := ⟨0, by decide⟩) (by simp)
  have ht_v : ∀ s t : A, HEq (v s t ⟨k + 2, lt_len (by omega)⟩) t := fun s t ↦
    appendTuple_get_right_heq (consTuple μ p) (consTuple (s := VarSort.elem) s (consTuple (s :=
      VarSort.elem) t nilTuple))
      (j := ⟨1, by decide⟩) (by simp)
  intro s t
  simp only [phiExtFormula, evalFormula_conjList, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  obtain ⟨x₀, hx₀⟩ := exists_colourRank_eq hR hμ
  refine Iff.trans (and_iff_right ?_) (Iff.trans (and_iff_right ?_)
    (Iff.trans (and_iff_right ?_) (Iff.trans (and_iff_right ?_) ?_)))
  · rw [evalFormula_ex]
    refine ⟨x₀, Iff.mpr ?_ hx₀.symm⟩
    exact eval_colourRankAt (k := k) I hR _ _ _ _
      (consTuple (s := VarSort.elem) x₀ (v s t)) μ x₀ (hμ_v s t) HEq.rfl
  · rw [evalFormula_all]; intro x
    rw [evalFormula_imp]
    intro hcx_ev
    have hcx : (numbFin μ).val = colourRank (pbcgPreord k A) x := by
      refine Iff.mp ?_ hcx_ev
      exact eval_colourRankAt (k := k) I hR _ _ _ _
        (consTuple (s := VarSort.elem) x (v s t)) μ x (hμ_v s t) HEq.rfl
    let y_sub := γ ⟨x, hcx.symm⟩
    rw [evalFormula_ex]
    refine ⟨y_sub.val, ?_⟩
    let u₂ := consTuple (s := VarSort.elem) y_sub.val (consTuple (s := VarSort.elem) x (v s t))
    rw [evalFormula_and]
    refine ⟨Iff.mpr ?_ y_sub.2.symm, Iff.mpr ?_ ((hγ_on ⟨x, hcx.symm⟩ y_sub).mpr rfl)⟩
    · exact eval_colourRankAt (k := k) I hR _ _ _ _ u₂ μ y_sub.val (hμ_v s t) HEq.rfl
    · exact eval_phiRelAt (k := k) I _ _ _ _ _ _ _ _ u₂ μ p x y_sub.val
        (hμ_v s t)
        (fun j ↦ (tuple_get_heq u₂
          (j := ⟨(1 + j.val) + 2, by have := j.isLt; simp +zetaDelta at *; omega⟩)
          (by rw [repIdx_val_eq]; dsimp; omega)).trans (hp_v s t j))
        HEq.rfl HEq.rfl
  · rw [evalFormula_all]; intro x; rw [evalFormula_all]; intro y₁; rw [evalFormula_all]; intro y₂
    rw [evalFormula_imp, evalFormula_conjList]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      evalFormula_eq, evalTerm_var]
    let u₃ := consTuple (s := VarSort.elem) y₂ (consTuple (s := VarSort.elem) y₁ (consTuple (s :=
      VarSort.elem) x (v s t)))
    rintro ⟨h1, h2, h3, h4, h5⟩
    have hcx : (numbFin μ).val = colourRank (pbcgPreord k A) x := by
      refine Iff.mp ?_ h1
      exact eval_colourRankAt (k := k) I hR _ _ _ _ u₃ μ x (hμ_v s t) HEq.rfl
    have hcy₁ : (numbFin μ).val = colourRank (pbcgPreord k A) y₁ := by
      refine Iff.mp ?_ h2
      exact eval_colourRankAt (k := k) I hR _ _ _ _ u₃ μ y₁ (hμ_v s t) HEq.rfl
    have hcy₂ : (numbFin μ).val = colourRank (pbcgPreord k A) y₂ := by
      refine Iff.mp ?_ h3
      exact eval_colourRankAt (k := k) I hR _ _ _ _ u₃ μ y₂ (hμ_v s t) HEq.rfl
    have hp_u₃ : ∀ j : Fin wk.length,
        HEq (u₃ ⟨4 + j.val, by have := j.isLt; simp +zetaDelta at *; omega⟩) (p j) :=
      fun j ↦ (tuple_get_heq u₃
        (j := ⟨(1 + j.val) + 3, by have := j.isLt; simp +zetaDelta at *; omega⟩)
        (by dsimp; omega)).trans (hp_v s t j)
    have hp₁ : pbcgPhi k A μ p x y₁ := by
      refine Iff.mp ?_ h4
      exact eval_phiRelAt (k := k) I _ _ _ _ _ _ _ _ u₃ μ p x y₁
        (hμ_v s t)
        (fun j ↦ (tuple_get_heq u₃
          (j := ⟨4 + j.val, by have := j.isLt; simp +zetaDelta at *; omega⟩)
          (repIdx_val_eq _ _ j)).trans (hp_u₃ j))
        HEq.rfl HEq.rfl
    have hp₂ : pbcgPhi k A μ p x y₂ := by
      refine Iff.mp ?_ h5
      exact eval_phiRelAt (k := k) I _ _ _ _ _ _ _ _ u₃ μ p x y₂
        (hμ_v s t)
        (fun j ↦ (tuple_get_heq u₃
          (j := ⟨4 + j.val, by have := j.isLt; simp +zetaDelta at *; omega⟩)
          (repIdx_val_eq _ _ j)).trans (hp_u₃ j))
        HEq.rfl HEq.rfl
    have he1 := (hγ_on ⟨x, hcx.symm⟩ ⟨y₁, hcy₁.symm⟩).mp hp₁
    have he2 := (hγ_on ⟨x, hcx.symm⟩ ⟨y₂, hcy₂.symm⟩).mp hp₂
    exact congrArg Subtype.val (he1.symm.trans he2)
  · rw [evalFormula_all]; intro y
    rw [evalFormula_imp]
    intro hcy_ev
    have hcy : (numbFin μ).val = colourRank (pbcgPreord k A) y := by
      refine Iff.mp ?_ hcy_ev
      exact eval_colourRankAt (k := k) I hR _ _ _ _
        (consTuple (s := VarSort.elem) y (v s t)) μ y (hμ_v s t) HEq.rfl
    let x_sub := γ⁻¹ ⟨y, hcy.symm⟩
    rw [evalFormula_ex]
    refine ⟨x_sub.val, ?_⟩
    let u₂ := consTuple (s := VarSort.elem) x_sub.val (consTuple (s := VarSort.elem) y (v s t))
    rw [evalFormula_and]
    refine ⟨Iff.mpr ?_ x_sub.2.symm,
      Iff.mpr ?_ ((hγ_on x_sub ⟨y, hcy.symm⟩).mpr (γ.apply_symm_apply ⟨y, hcy.symm⟩))⟩
    · exact eval_colourRankAt (k := k) I hR _ _ _ _ u₂ μ x_sub.val (hμ_v s t) HEq.rfl
    · exact eval_phiRelAt (k := k) I _ _ _ _ _ _ _ _ u₂ μ p x_sub.val y
        (hμ_v s t)
        (fun j ↦ (tuple_get_heq u₂
          (j := ⟨(1 + j.val) + 2, by have := j.isLt; simp +zetaDelta at *; omega⟩)
          (by rw [repIdx_val_eq]; dsimp; omega)).trans (hp_v s t j))
        HEq.rfl HEq.rfl
  · rw [evalFormula_or, evalFormula_conjList, evalFormula_and, evalFormula_not, evalFormula_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine Iff.trans (or_congr
      (and_congr
        (eval_colourRankAt (k := k) I hR _ _ _ _ (v s t) μ s (hμ_v s t) (hs_v s t))
        (and_congr
          (eval_colourRankAt (k := k) I hR _ _ _ _ (v s t) μ t (hμ_v s t) (ht_v s t))
          (eval_phiRelAt (k := k) I _ _ _ _ _ _ _ _ (v s t) μ p s t
            (hμ_v s t) (fun j ↦ hp_v s t j) (hs_v s t) (ht_v s t))))
      (and_congr
        (not_congr
          (eval_colourRankAt (k := k) I hR _ _ _ _ (v s t) μ s (hμ_v s t) (hs_v s t)))
        (by rw [evalTerm_varAt_heq (sig := pbcgSig k) A I _ _ (v s t) (hs_v s t),
              evalTerm_varAt_heq (sig := pbcgSig k) A I _ _ (v s t) (ht_v s t)]))) ?_
    by_cases hs_in : s ∈ colourClass k A (numbFin μ).val
    · have hcs : (numbFin μ).val = colourRank (pbcgPreord k A) s := hs_in.symm
      rw [singleColourPerm_apply_same hR ⟨(numbFin μ).val, hμ⟩ γ ⟨s, hs_in⟩]
      simp only [hcs, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨hct, hp_st⟩
        exact congrArg Subtype.val
          ((hγ_on ⟨s, hs_in⟩ ⟨t, hct.symm.trans hs_in⟩).mp hp_st)
      · rintro rfl
        exact ⟨hs_in.trans (γ ⟨s, hs_in⟩).2.symm,
          (hγ_on ⟨s, hs_in⟩ (γ ⟨s, hs_in⟩)).mpr rfl⟩
    · have hncs : ¬ ((numbFin μ).val = colourRank (pbcgPreord k A) s) :=
        fun hc ↦ hs_in hc.symm
      rw [singleColourPerm_apply_ne hR ⟨(numbFin μ).val, hμ⟩ γ hs_in]
      simp only [hncs, not_false_eq_true, false_and, true_and, false_or]
      exact Iff.rfl

/-- On any `A ∈ oPBCG_k`, each slice `phiExtFormula(μ, p)` is either empty or the permutation
graph of `singleColourPerm h.isTotalPreord i γ` for a local generator `γ ∈ localPhiGenSet k A i`. -/
lemma eval_phiExtFormula_opbcg {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    {Δ : List (List VarSort)} (I : PredAssign A Δ) (h : IsOPBCG k A)
    (μ : SortVal A VarSort.numb) (p : Tuple A (List.replicate k VarSort.numb)) :
    (∀ s t : A, ¬ evalFormula A I (phiExtFormula k)
      (appendTuple (consTuple μ p) (consTuple (s := VarSort.elem) s (consTuple (s :=
        VarSort.elem) t nilTuple)))) ∨
    ∃ (hμ : (numbFin μ).val < numColours (pbcgPreord k A))
      (γ : Equiv.Perm ↥(colourClass k A (numbFin μ).val)),
      γ ∈ localPhiGenSet k A ⟨(numbFin μ).val, hμ⟩ ∧
      ∀ s t : A, evalFormula A I (phiExtFormula k)
        (appendTuple (consTuple μ p) (consTuple (s := VarSort.elem) s (consTuple (s :=
          VarSort.elem) t nilTuple))) ↔
        singleColourPerm h.isTotalPreord ⟨(numbFin μ).val, hμ⟩ γ s = t := by
  let wk : List VarSort := List.replicate k VarSort.numb
  let v (s t : A) := appendTuple (consTuple μ p) (consTuple (s := VarSort.elem) s (consTuple (s :=
    VarSort.elem) t nilTuple))
  have hμ_v : ∀ s t : A, HEq (v s t ⟨0, by simp +zetaDelta⟩) μ := fun s t ↦
    appendTuple_get_left_heq (consTuple μ p) _ (j := ⟨0, by simp⟩) rfl
  have hp_v : ∀ (s t : A) (j : Fin wk.length),
      HEq (v s t ⟨1 + j.val, by have := j.isLt; simp +zetaDelta at *; omega⟩) (p j) := fun s t j ↦
    appendTuple_get_left_heq (consTuple μ p) _
      (j := ⟨j.val + 1, by have := j.isLt; simp +zetaDelta at *; omega⟩) (Nat.add_comm 1 j.val)
  have hwf_single : (∀ s t : A, ¬ pbcgPhi k A μ p s t) ∨
      ∃ (hμ : (numbFin μ).val < numColours (pbcgPreord k A))
        (γ : Equiv.Perm ↥(colourClass k A (numbFin μ).val)),
        (∀ x y : ↥(colourClass k A (numbFin μ).val), pbcgPhi k A μ p x.val y.val ↔ γ x = y) := by
    rcases h.phi_well_formed with hwf_supp | hwf_ext
    · rcases hwf_supp μ p with hemp | ⟨hμ, γ, hsupp⟩
      · exact Or.inl hemp
      · refine Or.inr ⟨hμ, γ, fun a b ↦ ?_⟩
        rw [hsupp a.val b.val]
        exact ⟨fun ⟨_, heq⟩ ↦ Subtype.ext heq, fun heq ↦ ⟨a.2, congrArg Subtype.val heq⟩⟩
    · rcases hwf_ext μ p with hemp | ⟨hμ, γ, hext⟩
      · exact Or.inl hemp
      · refine Or.inr ⟨hμ, γ, fun a b ↦ ?_⟩
        rw [hext a.val b.val, singleColourPerm_apply_same]
        exact Subtype.ext_iff.symm
  rcases hwf_single with hemp | ⟨hμ, γ, hγ_on⟩
  · left; intro s t hev
    simp only [phiExtFormula, evalFormula_conjList, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hev
    rcases hev with ⟨hval, hbij1, _, _, _⟩
    rw [evalFormula_ex] at hval
    rcases hval with ⟨x₀, hx₀⟩
    have hx₀_c : (numbFin μ).val = colourRank (pbcgPreord k A) x₀ := by
      refine Iff.mp ?_ hx₀
      exact eval_colourRankAt (k := k) I h.isTotalPreord _ _ _ _
        (consTuple (s := VarSort.elem) x₀ (v s t)) μ x₀ (hμ_v s t) HEq.rfl
    rw [evalFormula_all] at hbij1
    have hx₀_imp := hbij1 x₀
    rw [evalFormula_imp] at hx₀_imp
    have hex_y := hx₀_imp (by
      refine Iff.mpr ?_ hx₀_c
      exact eval_colourRankAt (k := k) I h.isTotalPreord _ _ _ _
        (consTuple (s := VarSort.elem) x₀ (v s t)) μ x₀ (hμ_v s t) HEq.rfl)
    rw [evalFormula_ex] at hex_y
    rcases hex_y with ⟨y₀, hy₀⟩
    rw [evalFormula_and] at hy₀
    let u₂ := consTuple (s := VarSort.elem) y₀ (consTuple (s := VarSort.elem) x₀ (v s t))
    have hphi : pbcgPhi k A μ p x₀ y₀ := by
      refine Iff.mp ?_ hy₀.2
      exact eval_phiRelAt (k := k) I _ _ _ _ _ _ _ _ u₂ μ p x₀ y₀
        (hμ_v s t)
        (fun j ↦ (tuple_get_heq u₂
          (j := ⟨(1 + j.val) + 2, by have := j.isLt; simp +zetaDelta at *; omega⟩)
          (by rw [repIdx_val_eq]; dsimp; omega)).trans (hp_v s t j))
        HEq.rfl HEq.rfl
    exact hemp x₀ y₀ hphi
  · right
    have hμ_mk : mkNumb ⟨(numbFin μ).val, lt_of_lt_of_le hμ
        ((numColours_le_card _).trans (Nat.le_succ _))⟩ = μ :=
      numbFin_injective (Fin.ext rfl)
    refine ⟨hμ, γ, ⟨p, fun a b ↦ by rw [hμ_mk]; exact hγ_on a b⟩,
      eval_phiExtFormula_of_on_colour I h.isTotalPreord μ p hμ γ hγ_on⟩

end Reindex

end Papers.arxiv_2609_00499
