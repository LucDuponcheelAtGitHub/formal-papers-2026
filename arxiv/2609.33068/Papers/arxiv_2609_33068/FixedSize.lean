module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alistair Folster, "Counting Reachable
   Positions in a Simplified Model of Connect Four", arXiv:2609.33068 (v1),
   https://arxiv.org/abs/2609.33068, DOI: https://doi.org/10.61091/jcmcc131-04. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2609_33068.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Fixed-Size Counting, Reachability Threshold, and Column Asymptotics

Formalization of the fixed-size combinatorial and asymptotic results for the simplified Connect Four
state space in Alistair Folster, *Counting Reachable Positions in a Simplified Model of Connect
Four* (`arXiv:2609.33068v1`), proved under standard Lean axioms.

## Main results

- `Papers.«arxiv-2609.33068».card_positions_of_size` and
  `Papers.«arxiv-2609.33068».card_colorBalanced_of_size`: exact counts of size-`k` positions and
  size-`k` color-balanced positions on an `n`-column board, yielding the upper bound
  `Papers.«arxiv-2609.33068».F_le_choose_mul_choose`.
- `Papers.«arxiv-2609.33068».F_eq_sum_T`, `Papers.«arxiv-2609.33068».T_one_right`,
  `Papers.«arxiv-2609.33068».T_diag_eq`, and `Papers.«arxiv-2609.33068».exists_polynomial_F`:
  expansion of `F n k` in terms of `T k i` and proof that `F n k` is a polynomial in `n` of
  degree `k`.
- `Papers.«arxiv-2609.33068».reachable_of_crown_removal` and
  `Papers.«arxiv-2609.33068».reachable_of_two_mul_support_gt`: crown-token removal criterion and
  proof that every color-balanced position of size `k` with `i > k / 2` nonempty columns is
  reachable.
- `Papers.«arxiv-2609.33068».T_eq_choose_mul_choose`,
  `Papers.«arxiv-2609.33068».exists_polynomial_unreachable_colorBalanced`, and
  `Papers.«arxiv-2609.33068».F_isEquivalent_as_cols_tendsto_atTop`: exact formula for `T k i` when
  `i > k / 2`, degree-`⌊k / 2⌋` polynomiality of unreachable color-balanced positions for
  `k ≥ 2`, and asymptotic equivalence of `F n k` as `n → ∞`.
-/

public section

namespace Papers.arxiv_2609_33068

open scoped BigOperators Asymptotics

/-! ### Stars-and-Bars and Position Cardinality Identities -/

private lemma sum_range_choose_add_sub_one (n k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), Nat.choose (n + r - 1) r = Nat.choose (n + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    cases n with
    | zero =>
      simp only [zero_add, Nat.add_sub_cancel]
      have h1 : Nat.choose k (k + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)
      have h2 : Nat.choose (k + 1) (k + 1) = 1 := Nat.choose_self (k + 1)
      have h3 : Nat.choose k k = 1 := Nat.choose_self k
      omega
    | succ n =>
      have h1 : n + 1 + k = n + k + 1 := by omega
      have h2 : n + 1 + (k + 1) - 1 = n + k + 1 := by omega
      have h3 : n + 1 + (k + 1) = n + k + 2 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (n + k + 1) k]

private def weakCompSplitEquiv (n k : ℕ) :
    {l : Fin (n + 1) → ℕ // ∑ j, l j = k} ≃
      Σ m : Finset.range (k + 1), {l : Fin n → ℕ // ∑ j, l j = k - m.1} where
  toFun l :=
    ⟨⟨l.1 0, Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      have h0 : l.1 0 ≤ ∑ j : Fin (n + 1), l.1 j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
      omega))⟩,
     ⟨fun j ↦ l.1 j.succ, by
      have hsum := l.2; rw [Fin.sum_univ_succ] at hsum; dsimp only at *; omega⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.1 p.2.1, by
      rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      have hm : p.1.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp p.1.2)
      have htail := p.2.2; omega⟩
  left_inv l := by ext j; refine Fin.cases ?_ ?_ j <;> simp
  right_inv := fun ⟨⟨m, hm⟩, ⟨l, hl⟩⟩ ↦ rfl

private lemma finite_weakCompositions (n k : ℕ) :
    Finite {l : Fin n → ℕ // ∑ j, l j = k} :=
  Finite.of_injective
    (fun l (j : Fin n) ↦ (⟨l.1 j, Nat.lt_succ_of_le (by
      have h0 : l.1 j ≤ ∑ i : Fin n, l.1 i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega)⟩ : Fin (k + 1)))
    (fun l₁ l₂ h ↦ Subtype.ext (funext fun j ↦ congrArg Fin.val (congrFun h j)))

private lemma card_weakCompositions (n k : ℕ) :
    Nat.card {l : Fin n → ℕ // ∑ j, l j = k} = Nat.choose (n + k - 1) k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have : Unique {l : Fin 0 → ℕ // ∑ j, l j = 0} :=
        ⟨⟨fun j ↦ j.elim0, by simp⟩, fun l ↦ by ext j; exact j.elim0⟩
      simp
    | succ k =>
      have : IsEmpty {l : Fin 0 → ℕ // ∑ j, l j = k + 1} :=
        ⟨fun l ↦ by have := l.2; simp at this⟩
      rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt (by omega)]
  | succ n ih =>
    have (m : Finset.range (k + 1)) : Finite {l : Fin n → ℕ // ∑ j, l j = k - m.1} :=
      finite_weakCompositions n (k - m.1)
    rw [Nat.card_congr (weakCompSplitEquiv n k), Nat.card_sigma]
    simp_rw [ih]
    rw [Finset.sum_coe_sort (Finset.range (k + 1)) (fun m ↦ Nat.choose (n + (k - m) - 1) (k - m))]
    have href := Finset.sum_range_reflect (fun m ↦ Nat.choose (n + m - 1) m) (k + 1)
    simp only [Nat.add_sub_cancel] at href
    rw [href]
    simpa [Nat.add_sub_cancel] using sum_range_choose_add_sub_one n k

private def wordLenEquivFun (m : ℕ) :
    {w : FreeMonoid TokenColor // w.toList.length = m} ≃ (Fin m → TokenColor) where
  toFun w i := w.1.toList[i.1]'(by rw [w.2]; exact i.2)
  invFun f := ⟨FreeMonoid.ofList (List.ofFn f), by simp⟩
  left_inv w := by
    ext1; apply FreeMonoid.toListEquiv.injective
    change (FreeMonoid.ofList (List.ofFn _)).toList = w.1.toList
    rw [FreeMonoid.toList_ofList]
    exact List.ext_getElem (by simp [w.2]) fun i h1 h2 ↦ by simp
  right_inv f := funext fun _ ↦ by simp

private lemma card_word_of_length (m : ℕ) :
    Nat.card {w : FreeMonoid TokenColor // w.toList.length = m} = 2 ^ m := by
  rw [Nat.card_congr (wordLenEquivFun m), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, TokenColor.card_eq_two]

private def posProfileEquiv (n k : ℕ) :
    {P : Position n // size P = k} ≃
      Σ l : {l : Fin n → ℕ // ∑ j, l j = k},
        ∀ j : Fin n, {w : FreeMonoid TokenColor // w.toList.length = l.1 j} where
  toFun P := ⟨⟨fun j ↦ (P.1 j).toList.length, P.2⟩, fun j ↦ ⟨P.1 j, rfl⟩⟩
  invFun p := ⟨fun j ↦ (p.2 j).1, by
    rw [size_apply]
    simp_rw [fun j ↦ (p.2 j).2]
    exact p.1.2⟩
  left_inv P := by ext j; rfl
  right_inv := fun ⟨⟨l, hl⟩, w⟩ ↦ by
    refine Sigma.ext (Subtype.ext (funext fun j ↦ (w j).2)) ?_
    apply Function.hfunext rfl
    intro j₁ j₂ hj
    cases hj
    dsimp only
    exact (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [(w j₁).2])).mpr rfl

/-- Total number of size-`k` positions on an `n`-column board: `binom(n + k - 1, k) * 2 ^ k`. -/
theorem card_positions_of_size (n k : ℕ) :
    Nat.card {P : Position n // size P = k} = Nat.choose (n + k - 1) k * 2 ^ k := by
  have := finite_weakCompositions n k
  let : Fintype {l : Fin n → ℕ // ∑ j, l j = k} := Fintype.ofFinite _
  have (l : {l : Fin n → ℕ // ∑ j, l j = k}) :
      Finite (∀ j : Fin n, {w : FreeMonoid TokenColor // w.toList.length = l.1 j}) := by
    have (j : Fin n) : Finite {w : FreeMonoid TokenColor // w.toList.length = l.1 j} :=
      Finite.of_equiv _ (wordLenEquivFun (l.1 j)).symm
    exact Pi.finite
  rw [Nat.card_congr (posProfileEquiv n k), Nat.card_sigma]
  have hfiber (l : {l : Fin n → ℕ // ∑ j, l j = k}) :
      Nat.card (∀ j : Fin n, {w : FreeMonoid TokenColor // w.toList.length = l.1 j}) = 2 ^ k := by
    have (j : Fin n) : Finite {w : FreeMonoid TokenColor // w.toList.length = l.1 j} :=
      Finite.of_equiv _ (wordLenEquivFun (l.1 j)).symm
    rw [Nat.card_pi]
    simp_rw [card_word_of_length, Finset.prod_pow_eq_pow_sum, l.2]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, card_weakCompositions]

private def posStepCombineEquiv (n k : ℕ)
    (eQ : ∀ m, {Q : Position n // size Q = m} ≃
      {l : Fin n → ℕ // ∑ j, l j = m} × (Fin m → TokenColor)) :
    (Σ m : Finset.range (k + 1),
      {w : FreeMonoid TokenColor // w.toList.length = m.1} ×
        {Q : Position n // size Q = k - m.1}) ≃
    {l : Fin (n + 1) → ℕ // ∑ j, l j = k} × (Fin k → TokenColor) :=
  (Equiv.sigmaCongrRight fun (m : Finset.range (k + 1)) ↦
    let hm : m.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2)
    let idxEquiv : Fin m.1 ⊕ Fin (k - m.1) ≃ Fin k :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
    let A := Fin m.1 → TokenColor
    let B := {l : Fin n → ℕ // ∑ j, l j = k - m.1}
    let C := Fin (k - m.1) → TokenColor
    ((wordLenEquivFun m.1).prodCongr (eQ (k - m.1))).trans
      (((Equiv.prodAssoc A B C).symm.trans
        (((Equiv.prodComm A B).prodCongr (Equiv.refl C)).trans (Equiv.prodAssoc B A C))).trans
        ((Equiv.refl B).prodCongr
          ((Equiv.sumArrowEquivProdArrow (α := Fin m.1) (β := Fin (k - m.1))
            (γ := TokenColor)).symm.trans
            (Equiv.arrowCongr idxEquiv (Equiv.refl TokenColor)))))).trans
    ((Equiv.sigmaProdDistrib (fun m : Finset.range (k + 1) ↦
        {l : Fin n → ℕ // ∑ j, l j = k - m.1}) (Fin k → TokenColor)).symm.trans
      ((weakCompSplitEquiv n k).symm.prodCongr (Equiv.refl (Fin k → TokenColor))))

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] [DecidablePred fun a ↦ P (e a)] :
    (Finset.univ.filter P).card = (Finset.univ.filter fun a ↦ P (e a)).card := by
  refine (Finset.card_bij (fun a _ ↦ e a) ?_ ?_ ?_).symm
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha
  · intro _ _ _ _ h; exact e.injective h
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨e.symm b, by simp [hb], e.apply_symm_apply b⟩

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun a ↦ P (.inl a)).card +
      (Finset.univ.filter fun b ↦ P (.inr b)).card := by
  classical
  have huniv : (Finset.univ : Finset (α ⊕ β)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x; cases x <;> simp
  have hdisj : Disjoint
      ((Finset.univ.map Function.Embedding.inl).filter P)
      ((Finset.univ.map Function.Embedding.inr).filter P) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx1 hx2
    rcases hx1 with ⟨⟨_, rfl⟩, _⟩; rcases hx2 with ⟨⟨_, h⟩, _⟩; cases h
  rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
    Finset.filter_map, Finset.card_map, Finset.filter_map, Finset.card_map]
  rfl

private lemma prod_heq {α₁ α₂ : Type _} {β₁ β₂ : Type _} {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂}
    (ha : a₁ ≍ a₂) (hb : b₁ ≍ b₂) : (a₁, b₁) ≍ (a₂, b₂) := by
  cases ha; cases hb; rfl

private def posToLenAndColorSucc (n k : ℕ)
    (ih : ∀ m, Σ' e : {Q : Position n // size Q = m} ≃
        {l : Fin n → ℕ // ∑ j, l j = m} × (Fin m → TokenColor),
      (∀ Q : {Q : Position n // size Q = m},
        redCount Q.1 = (Finset.univ.filter fun idx : Fin m ↦ (e Q).2 idx = .red).card) ∧
      (∀ (Q : {Q : Position n // size Q = m}) (j : Fin n),
        (e Q).1.1 j = (Q.1 j).toList.length)) :
    Σ' e : {P : Position (n + 1) // size P = k} ≃
        {l : Fin (n + 1) → ℕ // ∑ j, l j = k} × (Fin k → TokenColor),
      (∀ P : {P : Position (n + 1) // size P = k},
        redCount P.1 = (Finset.univ.filter fun idx : Fin k ↦ (e P).2 idx = .red).card) ∧
      (∀ (P : {P : Position (n + 1) // size P = k}) (j : Fin (n + 1)),
        (e P).1.1 j = (P.1 j).toList.length) := by
  let eSplit : {P : Position (n + 1) // size P = k} ≃
      Σ m : Finset.range (k + 1),
        {w : FreeMonoid TokenColor // w.toList.length = m.1} ×
          {Q : Position n // size Q = k - m.1} :=
    { toFun := fun P ↦
        ⟨⟨(P.1 0).toList.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          have h := P.2; rw [size_apply, Fin.sum_univ_succ] at h; omega))⟩,
         ⟨⟨P.1 0, rfl⟩, ⟨fun j ↦ P.1 j.succ, by
          have h := P.2; rw [size_apply, Fin.sum_univ_succ] at h; rw [size_apply]
          dsimp only at *; omega⟩⟩⟩
      invFun := fun p ↦
        ⟨Fin.cons p.2.1.1 p.2.2.1, by
          rw [size_apply, Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
          have hm : p.1.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp p.1.2)
          have hw := p.2.1.2; have hq := p.2.2.2; rw [size_apply] at hq; omega⟩
      left_inv := fun P ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
      right_inv := fun ⟨⟨m, hm⟩, ⟨⟨w, hw⟩, ⟨Q, hQ⟩⟩⟩ ↦ by
        ext1
        · dsimp only; simp [hw]
        · dsimp only
          exact prod_heq ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hw])).mpr (by simp))
            ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hw])).mpr (by funext j; simp)) }
  let eStep := posStepCombineEquiv n k (fun m ↦ (ih m).1)
  refine ⟨eSplit.trans eStep, ⟨fun P ↦ ?_, fun P j ↦ ?_⟩⟩
  · set p := eSplit P
    have hm : p.1.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp p.1.2)
    let idxEquiv : Fin p.1.1 ⊕ Fin (k - p.1.1) ≃ Fin k :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
    have hred0 : (P.1 0).toList.count .red =
        (Finset.univ.filter fun i : Fin p.1.1 ↦ wordLenEquivFun p.1.1 p.2.1 i = .red).card := by
      have hw : p.2.1.1 = FreeMonoid.ofList (List.ofFn (wordLenEquivFun p.1.1 p.2.1)) :=
        (congrArg Subtype.val ((wordLenEquivFun p.1.1).left_inv p.2.1)).symm
      have h0 : P.1 0 = p.2.1.1 := rfl
      rw [h0, hw, FreeMonoid.toList_ofList, List.count_ofFn]
    have hredQ : redCount p.2.2.1 =
        (Finset.univ.filter fun i : Fin (k - p.1.1) ↦
          ((ih (k - p.1.1)).1 p.2.2).2 i = .red).card := (ih (k - p.1.1)).2.1 p.2.2
    have hsum : redCount P.1 = (P.1 0).toList.count .red + redCount p.2.2.1 := by
      rw [redCount_apply, Fin.sum_univ_succ, redCount_apply]; rfl
    have hcard :
        (Finset.univ.filter fun idx : Fin k ↦ ((eSplit.trans eStep) P).2 idx = .red).card =
        (Finset.univ.filter fun i : Fin p.1.1 ↦ wordLenEquivFun p.1.1 p.2.1 i = .red).card +
        (Finset.univ.filter fun i : Fin (k - p.1.1) ↦
          ((ih (k - p.1.1)).1 p.2.2).2 i = .red).card := by
      rw [card_filter_equiv idxEquiv, card_filter_sum]
      congr 1
      · congr 1; refine Finset.filter_congr fun i _ ↦ ?_
        change Sum.elim (wordLenEquivFun p.1.1 p.2.1) ((ih (k - p.1.1)).1 p.2.2).2
          (idxEquiv.symm (idxEquiv (.inl i))) = .red ↔ _
        rw [Equiv.symm_apply_apply, Sum.elim_inl]
      · congr 1; refine Finset.filter_congr fun i _ ↦ ?_
        change Sum.elim (wordLenEquivFun p.1.1 p.2.1) ((ih (k - p.1.1)).1 p.2.2).2
          (idxEquiv.symm (idxEquiv (.inr i))) = .red ↔ _
        rw [Equiv.symm_apply_apply, Sum.elim_inr]
    rw [hsum, hred0, hredQ, hcard]
  · refine Fin.cases ?_ ?_ j
    · rfl
    · intro j'; exact (ih (k - (P.1 0).toList.length)).2.2 _ j'

private def posToLenAndColorEquiv (n k : ℕ) :
    Σ' e : {P : Position n // size P = k} ≃
        {l : Fin n → ℕ // ∑ j, l j = k} × (Fin k → TokenColor),
      (∀ P : {P : Position n // size P = k},
        redCount P.1 = (Finset.univ.filter fun idx : Fin k ↦ (e P).2 idx = .red).card) ∧
      (∀ (P : {P : Position n // size P = k}) (j : Fin n),
        (e P).1.1 j = (P.1 j).toList.length) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      let l0 : {l : Fin 0 → ℕ // ∑ j, l j = 0} := ⟨fun j ↦ j.elim0, by simp⟩
      let p0 : {P : Position 0 // size P = 0} := ⟨1, size_one 0⟩
      have : Subsingleton {P : Position 0 // size P = 0} :=
        ⟨fun P₁ P₂ ↦ by ext j; exact j.elim0⟩
      have : Subsingleton ({l : Fin 0 → ℕ // ∑ j, l j = 0} × (Fin 0 → TokenColor)) :=
        ⟨fun p₁ p₂ ↦ Prod.ext (by ext j; exact j.elim0) (funext fun i ↦ i.elim0)⟩
      let e0 : {P : Position 0 // size P = 0} ≃
          {l : Fin 0 → ℕ // ∑ j, l j = 0} × (Fin 0 → TokenColor) :=
        { toFun := fun _ ↦ (l0, fun i ↦ i.elim0), invFun := fun _ ↦ p0,
          left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _ }
      exact ⟨e0, ⟨fun P ↦ by simp [redCount_apply], fun _ j ↦ j.elim0⟩⟩
    | succ k =>
      have : IsEmpty {P : Position 0 // size P = k + 1} :=
        ⟨fun P ↦ by have := P.2; simp [size_apply] at this⟩
      have : IsEmpty ({l : Fin 0 → ℕ // ∑ j, l j = k + 1} × (Fin (k + 1) → TokenColor)) :=
        ⟨fun p ↦ by have := p.1.2; simp at this⟩
      exact ⟨Equiv.equivOfIsEmpty _ _, ⟨fun P ↦ False.elim (IsEmpty.false P), fun _ j ↦ j.elim0⟩⟩
  | succ n ih => exact posToLenAndColorSucc n k ih

private def funRedSupportEquiv (k r : ℕ) :
    {f : Fin k → TokenColor // (Finset.univ.filter fun i ↦ f i = .red).card = r} ≃
      {S : Finset (Fin k) // S.card = r} where
  toFun f := ⟨Finset.univ.filter fun i ↦ f.1 i = .red, f.2⟩
  invFun S := ⟨fun i ↦ if i ∈ S.1 then .red else .yellow, by
    have h : (Finset.univ.filter fun i : Fin k ↦
        (if i ∈ S.1 then TokenColor.red else .yellow) = .red) = S.1 := by ext i; simp
    rw [h, S.2]⟩
  left_inv f := by
    ext1; funext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases f.1 i <;> simp
  right_inv S := by ext1; ext i; simp

private lemma card_finset_of_card (k r : ℕ) :
    Nat.card {S : Finset (Fin k) // S.card = r} = Nat.choose k r := by
  let e : {S : Finset (Fin k) // S.card = r} ≃
      Finset.powersetCard r (Finset.univ : Finset (Fin k)) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private lemma card_fun_red_count (k r : ℕ) :
    Nat.card {f : Fin k → TokenColor // (Finset.univ.filter fun i ↦ f i = .red).card = r} =
      Nat.choose k r := by
  rw [Nat.card_congr (funRedSupportEquiv k r), card_finset_of_card]

/-- Total number of size-`k` color-balanced positions on an `n`-column board:
`binom(n + k - 1, k) * binom(k, ⌈k / 2⌉)`. -/
theorem card_colorBalanced_of_size (n k : ℕ) :
    Nat.card {P : Position n // size P = k ∧ IsColorBalanced P} =
      Nat.choose (n + k - 1) k * Nat.choose k ((k + 1) / 2) := by
  obtain ⟨e, he, _⟩ := posToLenAndColorEquiv n k
  let eBal : {P : Position n // size P = k ∧ IsColorBalanced P} ≃
      {l : Fin n → ℕ // ∑ j, l j = k} ×
        {f : Fin k → TokenColor // (Finset.univ.filter fun i ↦ f i = .red).card = (k + 1) / 2} :=
    { toFun := fun P ↦
        ⟨(e ⟨P.1, P.2.1⟩).1, ⟨(e ⟨P.1, P.2.1⟩).2, by
          rw [← he ⟨P.1, P.2.1⟩]; have hbal := P.2.2; rw [isColorBalanced_iff, P.2.1] at hbal
          exact hbal⟩⟩
      invFun := fun p ↦
        ⟨(e.symm (p.1, p.2.1)).1, ⟨(e.symm (p.1, p.2.1)).2, by
          rw [isColorBalanced_iff, (e.symm (p.1, p.2.1)).2, he, e.apply_symm_apply]
          exact p.2.2⟩⟩
      left_inv := fun P ↦
        Subtype.ext (congrArg (fun x : {P : Position n // size P = k} ↦ x.1)
          (e.symm_apply_apply ⟨P.1, P.2.1⟩))
      right_inv := fun ⟨l, ⟨f, hf⟩⟩ ↦ by
        have h := e.apply_symm_apply (l, f)
        have h1 : (e (e.symm (l, f))).1 = l := congrArg Prod.fst h
        have h2 : (e (e.symm (l, f))).2 = f := congrArg Prod.snd h
        exact Prod.ext h1 (Subtype.ext h2) }
  rw [Nat.card_congr eBal, Nat.card_prod, card_weakCompositions, card_fun_red_count]

/-- Preliminary upper bound (Eq. 1): `F(n, k) ≤ binom(n + k - 1, k) * binom(k, ⌈k / 2⌉)`. -/
theorem F_le_choose_mul_choose (n k : ℕ) :
    F n k ≤ Nat.choose (n + k - 1) k * Nat.choose k ((k + 1) / 2) := by
  let emb : {P : Position n // size P = k ∧ IsColorBalanced P} →
      {P : Position n // size P = k} := fun P ↦ ⟨P.1, P.2.1⟩
  have : Finite {P : Position n // size P = k ∧ IsColorBalanced P} :=
    Finite.of_injective emb fun _ _ h ↦
      Subtype.ext (congrArg (fun x : {P : Position n // size P = k} ↦ x.1) h)
  rw [F_def, ← card_colorBalanced_of_size n k]
  exact Nat.card_le_card_of_injective (fun P ↦ ⟨P.1, ⟨P.2.1, P.2.2.isColorBalanced⟩⟩)
    (fun _ _ h ↦
      Subtype.ext (congrArg (fun x : {P : Position n // size P = k ∧ IsColorBalanced P} ↦ x.1) h))

/-! ### Expansion of `F(n, k)` in `T_{k, i}` and Polynomiality -/

private lemma toList_length_applyMoves (n : ℕ) (moves : List (Fin n)) (j : Fin n) :
    (applyMoves n moves j).toList.length = moves.count j := by
  induction moves with
  | nil => simp
  | cons a as ih =>
    rw [applyMoves_cons, Pi.mul_apply, FreeMonoid.toList_mul, List.length_append,
      colorInvertPos_apply, FreeMonoid.toList_map, List.length_map, ih, List.count_cons]
    by_cases hja : a = j
    · subst hja; simp; omega
    · have hja' : j ≠ a := Ne.symm hja; simp [hja, hja']

private def extendByEquiv {n i : ℕ} (S : Finset (Fin n)) (e : Fin i ≃ S) (Q : Position i) :
    Position n :=
  fun j ↦ if hj : j ∈ S then Q (e.symm ⟨j, hj⟩) else 1

private def restrictByEquiv {n i : ℕ} (S : Finset (Fin n)) (e : Fin i ≃ S) (P : Position n) :
    Position i :=
  fun r ↦ P (e r).1

private lemma extendByEquiv_applyMoves {n i : ℕ} (S : Finset (Fin n)) (e : Fin i ≃ S)
    (moves : List (Fin i)) :
    extendByEquiv S e (applyMoves i moves) = applyMoves n (moves.map fun r ↦ (e r).1) := by
  induction moves with
  | nil => funext j; simp [extendByEquiv]
  | cons r rs ih =>
    simp only [List.map_cons, applyMoves_cons, ← ih]
    funext j
    by_cases hj : j ∈ S
    · simp only [extendByEquiv, hj, ↓reduceDIte, Pi.mul_apply, colorInvertPos_apply,
        Pi.mulSingle_apply]
      by_cases hjr : e.symm ⟨j, hj⟩ = r
      · have hje : j = (e r).1 := (congrArg Subtype.val (e.eq_symm_apply.mp hjr.symm)).symm
        simp [hje]
      · have hje : j ≠ (e r).1 := fun h ↦ hjr (e.symm_apply_eq.mpr (Subtype.ext h))
        simp [hjr, hje]
    · have hje : j ≠ (e r).1 := fun h ↦ hj (h ▸ (e r).2)
      simp [extendByEquiv, hj, hje]

private lemma reachable_extendByEquiv_iff {n i : ℕ} (S : Finset (Fin n)) (e : Fin i ≃ S)
    (Q : Position i) :
    Reachable (extendByEquiv S e Q) ↔ Reachable Q := by
  refine ⟨?_, ?_⟩
  · rintro ⟨moves, hmoves⟩
    have hmem : ∀ j ∈ moves, j ∈ S := by
      intro j hj; by_contra hjS
      have hcnt : 0 < moves.count j := List.count_pos_iff.mpr hj
      have hlen := toList_length_applyMoves n moves j
      rw [hmoves] at hlen; simp [extendByEquiv, hjS] at hlen; omega
    have hex : ∃ moves' : List (Fin i), moves'.map (fun r ↦ (e r).1) = moves := by
      clear hmoves
      induction moves with
      | nil => exact ⟨[], rfl⟩
      | cons a as ih =>
        obtain ⟨as', has'⟩ := ih (fun j hj ↦ hmem j (List.mem_cons_of_mem _ hj))
        exact ⟨e.symm ⟨a, hmem a List.mem_cons_self⟩ :: as', by simp [has']⟩
    obtain ⟨moves', rfl⟩ := hex
    refine ⟨moves', ?_⟩
    funext r
    have h1 := congrFun (extendByEquiv_applyMoves S e moves' |>.trans hmoves) (e r).1
    simpa [extendByEquiv, (e r).2] using h1
  · rintro ⟨moves, rfl⟩
    exact ⟨moves.map (fun r ↦ (e r).1), (extendByEquiv_applyMoves S e moves).symm⟩

private lemma size_extendByEquiv {n i : ℕ} (S : Finset (Fin n)) (e : Fin i ≃ S) (Q : Position i) :
    size (extendByEquiv S e Q) = size Q := by
  simp only [size_apply, extendByEquiv]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have h1 : ∑ x ∈ S, (if hj : x ∈ S then Q (e.symm ⟨x, hj⟩) else 1).toList.length =
        ∑ x : S, (Q (e.symm x)).toList.length := by
      rw [← Finset.sum_coe_sort S
        (fun x ↦ (if hj : x ∈ S then Q (e.symm ⟨x, hj⟩) else 1).toList.length)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [x.2]
    rw [h1]
    exact Fintype.sum_equiv e.symm _ (fun r ↦ (Q r).toList.length) (fun _ ↦ rfl)
  · intro j _ hjS; simp [hjS]

private lemma supportCols_extendByEquiv_eq_iff {n i : ℕ} (S : Finset (Fin n)) (e : Fin i ≃ S)
    (Q : Position i) :
    supportCols (extendByEquiv S e Q) = S ↔ ∀ r : Fin i, Q r ≠ 1 := by
  refine ⟨fun h r ↦ ?_, fun h ↦ ?_⟩
  · have hmem : (e r).1 ∈ supportCols (extendByEquiv S e Q) := by rw [h]; exact (e r).2
    rw [mem_supportCols] at hmem
    simpa [extendByEquiv, (e r).2] using hmem
  · ext j; rw [mem_supportCols]
    by_cases hj : j ∈ S <;> simp [extendByEquiv, hj, h]

private noncomputable def supportFiberEquiv {n i : ℕ}
    (S : {S : Finset (Fin n) // S.card = i}) (k : ℕ) :
    {P : Position n // size P = k ∧ Reachable P ∧ supportCols P = S.1} ≃
      {Q : Position i // size Q = k ∧ Reachable Q ∧ ∀ r : Fin i, Q r ≠ 1} :=
  let e : Fin i ≃ S.1 := (S.1.equivFinOfCardEq S.2).symm
  { toFun := fun P ↦
      ⟨restrictByEquiv S.1 e P.1, by
        have hext : extendByEquiv S.1 e (restrictByEquiv S.1 e P.1) = P.1 := by
          funext j
          by_cases hj : j ∈ S.1
          · simp [extendByEquiv, restrictByEquiv, hj]
          · have hnot : j ∉ supportCols P.1 := by rw [P.2.2.2]; exact hj
            rw [mem_supportCols, not_not] at hnot
            simp [extendByEquiv, hj, hnot]
        refine ⟨?_, ?_, ?_⟩
        · rw [← size_extendByEquiv S.1 e, hext]; exact P.2.1
        · rw [← reachable_extendByEquiv_iff S.1 e, hext]; exact P.2.2.1
        · rw [← supportCols_extendByEquiv_eq_iff S.1 e, hext]; exact P.2.2.2⟩
    invFun := fun Q ↦
      ⟨extendByEquiv S.1 e Q.1,
       ⟨(size_extendByEquiv S.1 e Q.1).trans Q.2.1,
        (reachable_extendByEquiv_iff S.1 e Q.1).mpr Q.2.2.1,
        (supportCols_extendByEquiv_eq_iff S.1 e Q.1).mpr Q.2.2.2⟩⟩
    left_inv := fun P ↦ by
      ext1; funext j
      by_cases hj : j ∈ S.1
      · simp [extendByEquiv, restrictByEquiv, hj]
      · have hnot : j ∉ supportCols P.1 := by rw [P.2.2.2]; exact hj
        rw [mem_supportCols, not_not] at hnot
        simp [extendByEquiv, hj, hnot]
    right_inv := fun Q ↦ by ext1; funext r; simp [extendByEquiv, restrictByEquiv, (e r).2] }

private lemma card_supportCols_le_size {n : ℕ} (P : Position n) :
    (supportCols P).card ≤ size P := by
  have h1 : (supportCols P).card = ∑ _j ∈ supportCols P, 1 := by simp
  rw [h1, size_apply]
  calc
    ∑ _j ∈ supportCols P, 1 ≤ ∑ j ∈ supportCols P, (P j).toList.length := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [mem_supportCols] at hj
      cases h : (P j).toList with
      | nil => exfalso; exact hj (FreeMonoid.toListEquiv.injective h)
      | cons _ _ => simp
    _ ≤ ∑ j : Fin n, (P j).toList.length :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Expansion of `F(n, k)` in terms of nonempty-column counts `T_{k, i}`:
`F(n, k) = ∑_{i = 0}^k T_{k, i} * binom(n, i)`. -/
theorem F_eq_sum_T (n k : ℕ) :
    F n k = ∑ i ∈ Finset.range (k + 1), T k i * Nat.choose n i := by
  let e : {P : Position n // size P = k ∧ Reachable P} ≃
      Σ i : Finset.range (k + 1),
        Σ S : {S : Finset (Fin n) // S.card = i.1},
          {P : Position n // size P = k ∧ Reachable P ∧ supportCols P = S.1} :=
    { toFun := fun P ↦
        ⟨⟨(supportCols P.1).card, Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((card_supportCols_le_size P.1).trans_eq P.2.1))⟩,
         ⟨⟨supportCols P.1, rfl⟩, ⟨P.1, P.2.1, P.2.2, rfl⟩⟩⟩
      invFun := fun p ↦ ⟨p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨i, hi⟩, ⟨⟨S, hS⟩, ⟨P, h1, h2, h3⟩⟩⟩ ↦ by
        dsimp only at hS h3; subst hS h3; rfl }
  have (i : Finset.range (k + 1)) (S : {S : Finset (Fin n) // S.card = i.1}) :
      Finite {P : Position n // size P = k ∧ Reachable P ∧ supportCols P = S.1} := by
    let emb : {P : Position n // size P = k ∧ Reachable P ∧ supportCols P = S.1} →
        {P : Position n // size P = k} := fun P ↦ ⟨P.1, P.2.1⟩
    exact Finite.of_injective emb fun _ _ h ↦
      Subtype.ext (congrArg (fun x : {P : Position n // size P = k} ↦ x.1) h)
  have (i : Finset.range (k + 1)) :
      Finite (Σ S : {S : Finset (Fin n) // S.card = i.1},
        {P : Position n // size P = k ∧ Reachable P ∧ supportCols P = S.1}) :=
    Finite.instSigma
  rw [F_def]; dsimp only; rw [Nat.card_congr e, Nat.card_sigma]
  have hfiber (i : Finset.range (k + 1)) :
      Nat.card (Σ S : {S : Finset (Fin n) // S.card = i.1},
          {P : Position n // size P = k ∧ Reachable P ∧ supportCols P = S.1}) =
        T k i.1 * Nat.choose n i.1 := by
    rw [Nat.card_sigma]
    have hconst (S : {S : Finset (Fin n) // S.card = i.1}) :
        Nat.card {P : Position n // size P = k ∧ Reachable P ∧ supportCols P = S.1} =
          T k i.1 := by
      rw [Nat.card_congr (supportFiberEquiv S k), T_def]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_finset_of_card,
      smul_eq_mul, mul_comm]
  simp_rw [hfiber]
  rw [Finset.sum_coe_sort (Finset.range (k + 1)) (fun i ↦ T k i * Nat.choose n i)]

/-- Positive-size expansion (Eq. 2): for `k > 0`, `F(n, k) = ∑_{i = 1}^k T_{k, i} * binom(n, i)`. -/
theorem F_eq_sum_T_Icc {k : ℕ} (hk : 0 < k) (n : ℕ) :
    F n k = ∑ i ∈ Finset.Icc 1 k, T k i * Nat.choose n i := by
  rw [F_eq_sum_T]
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hT0 : T k 0 = 0 := by
    have hempty : IsEmpty {P : Position 0 // size P = k ∧ Reachable P ∧ ∀ j : Fin 0, P j ≠ 1} :=
      ⟨fun P ↦ by have := P.2.1; simp [size_apply] at this; omega⟩
    rw [T_def]; exact Nat.card_of_isEmpty
  rw [hrange, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), hT0, zero_mul, zero_add]

/-- Single-column coefficient: `T_{k, 1} = 1` for every `k > 0`. -/
theorem T_one_right {k : ℕ} (hk : 0 < k) : T k 1 = 1 := by
  rw [T_def]
  have hne : Nonempty {P : Position 1 // size P = k ∧ Reachable P ∧ ∀ j : Fin 1, P j ≠ 1} := by
    refine ⟨⟨applyMoves 1 (List.replicate k 0), by simp, ⟨List.replicate k 0, rfl⟩, fun j ↦ ?_⟩⟩
    fin_cases j; intro h1
    have h0 : applyMoves 1 (List.replicate k 0) 0 = 1 := h1
    have hlen := toList_length_applyMoves 1 (List.replicate k 0) 0
    rw [h0, FreeMonoid.toList_one, List.length_nil, List.count_replicate_self] at hlen; omega
  have hsub : Subsingleton {P : Position 1 // size P = k ∧ Reachable P ∧ ∀ j : Fin 1, P j ≠ 1} := by
    refine ⟨fun P₁ P₂ ↦ ?_⟩
    obtain ⟨m₁, hm₁⟩ := P₁.2.2.1; obtain ⟨m₂, hm₂⟩ := P₂.2.2.1
    have hlen : m₁.length = m₂.length := by
      rw [← size_applyMoves 1 m₁, hm₁, P₁.2.1, ← size_applyMoves 1 m₂, hm₂, P₂.2.1]
    have hmeq : m₁ = m₂ := List.ext_getElem hlen fun idx _ _ ↦ Subsingleton.elim _ _
    ext1; rw [← hm₁, ← hm₂, hmeq]
  exact Nat.card_unique

/-! ### Crown Removal and Reachability Threshold (`i > k / 2`) -/

/-- Lemma 2 (`lem:removal`): if removing a token from the crown of a color-balanced position `P`
yields a reachable position `P'`, then `P` is reachable. -/
theorem reachable_of_crown_removal {n : ℕ} {P P' : Position n} {j : Fin n} {c : TokenColor}
    (hbal : IsColorBalanced P) (hcol : P j = P' j * FreeMonoid.of c)
    (hother : ∀ l ≠ j, P l = P' l) (hreach : Reachable P') : Reachable P := by
  have hP : P = P' * Pi.mulSingle j (FreeMonoid.of c) := by
    funext l; by_cases hlj : l = j
    · subst hlj; simp [hcol]
    · simp [hlj, hother l hlj]
  have hsize : size P = size P' + 1 := by
    rw [hP, size_mul, size_mulSingle, FreeMonoid.toList_of, List.length_singleton]
  have hredP' : redCount P' = (size P' + 1) / 2 := hreach.isColorBalanced
  have hredP : redCount P = (size P' + 2) / 2 := by
    have h1 : redCount P = (size P + 1) / 2 := hbal; rw [hsize] at h1; exact h1
  have hredDiff : redCount P = redCount P' + (FreeMonoid.of c).toList.count .red := by
    rw [hP, redCount_mul, redCount_mulSingle]
  have hc : c = moveColor (size P') := by
    by_cases hev : Even (size P')
    · rcases hev with ⟨m, hm⟩
      have hm2 : size P' = 2 * m := by omega
      rw [hm2] at hredP' hredP
      have hd1 : (2 * m + 1) / 2 = m := by
        rw [Nat.mul_add_div (by decide : 0 < 2)]; simp
      have hd2 : (2 * m + 2) / 2 = m + 1 := by
        have h : 2 * m + 2 = 2 * (m + 1) := by ring
        rw [h, Nat.mul_div_cancel_left _ (by decide)]
      rw [hd1] at hredP'; rw [hd2] at hredP
      rw [moveColor_even ⟨m, hm⟩]
      cases c
      · rfl
      · change redCount P = redCount P' + 0 at hredDiff; omega
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
      rw [hm] at hredP' hredP
      have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by
        have h : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
        rw [h, Nat.mul_div_cancel_left _ (by decide)]
      have hd2 : (2 * m + 1 + 2) / 2 = m + 1 := by
        have h : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
        rw [h, Nat.mul_add_div (by decide : 0 < 2)]
      rw [hd1] at hredP'; rw [hd2] at hredP
      rw [moveColor_odd ⟨m, hm⟩]
      cases c
      · change redCount P = redCount P' + 1 at hredDiff; omega
      · rfl
  rw [hP, hc]
  exact reachable_mul_single_of_reachable hreach j

private def interleaveMoves {α : Type*} : List α → List α → List α
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => x :: y :: interleaveMoves xs ys

private lemma length_interleaveMoves {α : Type*} (xs ys : List α) :
    (interleaveMoves xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [interleaveMoves]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interleaveMoves]
    | cons y ys => simp only [interleaveMoves, List.length_cons, ih]; omega

private lemma mem_interleaveMoves {α : Type*} {a : α} {xs ys : List α} :
    a ∈ interleaveMoves xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [interleaveMoves]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interleaveMoves]
    | cons y ys => simp only [interleaveMoves, List.mem_cons, ih]; tauto

private lemma nodup_interleaveMoves {α : Type*} {xs ys : List α} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hdisj : List.Disjoint xs ys) : (interleaveMoves xs ys).Nodup := by
  induction xs generalizing ys with
  | nil => simpa [interleaveMoves] using hys
  | cons x xs ih =>
    cases ys with
    | nil => simpa [interleaveMoves] using hxs
    | cons y ys =>
      rw [List.nodup_cons] at hxs hys
      simp only [interleaveMoves, List.nodup_cons, List.mem_cons, mem_interleaveMoves, not_or]
      have hxy : x ≠ y := fun h ↦ hdisj (h ▸ List.mem_cons_self) List.mem_cons_self
      refine ⟨⟨hxy, hxs.1, fun hy ↦ hdisj List.mem_cons_self (List.mem_cons_of_mem _ hy)⟩,
        ⟨fun hx ↦ hdisj (List.mem_cons_of_mem _ hx) List.mem_cons_self, hys.1⟩,
        ih hxs.2 hys.2 (fun a ha1 ha2 ↦
          hdisj (List.mem_cons_of_mem _ ha1) (List.mem_cons_of_mem _ ha2))⟩

private lemma getElem?_interleaveMoves_even {α : Type*} {xs ys : List α}
    (hlen : ys.length ≤ xs.length) (m : ℕ) (hm : 2 * m < (interleaveMoves xs ys).length) :
    ∃ x ∈ xs, (interleaveMoves xs ys)[2 * m]? = some x := by
  induction xs generalizing ys m with
  | nil => simp at hlen; subst ys; simp [interleaveMoves] at hm
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [interleaveMoves, List.length_cons] at hm ⊢
      exact ⟨(x :: xs)[2 * m], List.getElem_mem hm, List.getElem?_eq_some_iff.mpr ⟨hm, rfl⟩⟩
    | cons y ys =>
      cases m with
      | zero => exact ⟨x, List.mem_cons_self, rfl⟩
      | succ m =>
        simp only [interleaveMoves, List.length_cons, length_interleaveMoves] at hlen hm ⊢
        have hm' : 2 * m < (interleaveMoves xs ys).length := by rw [length_interleaveMoves]; omega
        have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [hidx]
        obtain ⟨z, hz1, hz2⟩ := ih (by omega) m hm'
        exact ⟨z, List.mem_cons_of_mem _ hz1, hz2⟩

private lemma getElem?_interleaveMoves_odd {α : Type*} {xs ys : List α}
    (hlen : xs.length ≤ ys.length + 1) (m : ℕ) (hm : 2 * m + 1 < (interleaveMoves xs ys).length) :
    ∃ y ∈ ys, (interleaveMoves xs ys)[2 * m + 1]? = some y := by
  induction xs generalizing ys m with
  | nil =>
    simp only [interleaveMoves] at hm ⊢
    exact ⟨ys[2 * m + 1], List.getElem_mem hm, List.getElem?_eq_some_iff.mpr ⟨hm, rfl⟩⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen hm
      rw [length_interleaveMoves] at hm; simp at hm; omega
    | cons y ys =>
      cases m with
      | zero => exact ⟨y, List.mem_cons_self, rfl⟩
      | succ m =>
        simp only [interleaveMoves, List.length_cons, length_interleaveMoves] at hlen hm ⊢
        have hm' : 2 * m + 1 < (interleaveMoves xs ys).length := by
          rw [length_interleaveMoves]; omega
        have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        rw [hidx]
        obtain ⟨z, hz1, hz2⟩ := ih (by omega) m hm'
        exact ⟨z, List.mem_cons_of_mem _ hz1, hz2⟩

private lemma applyMoves_of_nodup {n : ℕ} {moves : List (Fin n)} (hnodup : moves.Nodup) :
    ∀ (idx : ℕ) (j : Fin n), moves[idx]? = some j →
      applyMoves n moves j = FreeMonoid.of (moveColor idx) := by
  induction moves with
  | nil => intro idx j h; simp at h
  | cons a as ih =>
    rw [List.nodup_cons] at hnodup
    intro idx j h
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      rw [applyMoves_cons, Pi.mul_apply, Pi.mulSingle_eq_same, colorInvertPos_apply, moveColor_zero]
      have hcnt := toList_length_applyMoves n as a
      rw [List.count_eq_zero.mpr hnodup.1, List.length_eq_zero_iff] at hcnt
      have ha1 : applyMoves n as a = 1 := FreeMonoid.toListEquiv.injective hcnt
      simp [ha1]
    | succ idx =>
      simp only [List.getElem?_cons_succ] at h
      have hja : j ≠ a := fun heq ↦ hnodup.1 (heq ▸ List.mem_of_getElem? h)
      rw [applyMoves_cons, Pi.mul_apply, Pi.mulSingle_eq_of_ne hja, one_mul,
        colorInvertPos_apply, ih hnodup.2 idx j h, FreeMonoid.map_of, invert_moveColor]

private lemma reachable_of_no_stacking {n : ℕ} {P : Position n} (hbal : IsColorBalanced P)
    (hflat : ∀ j : Fin n, (P j).toList.length ≤ 1) : Reachable P := by
  classical
  let R : Finset (Fin n) := Finset.univ.filter fun j ↦ P j = FreeMonoid.of .red
  let Y : Finset (Fin n) := Finset.univ.filter fun j ↦ P j = FreeMonoid.of .yellow
  have hcolForm : ∀ j : Fin n,
      P j = 1 ∨ P j = FreeMonoid.of .red ∨ P j = FreeMonoid.of .yellow := by
    intro j; have hlen := hflat j
    cases h : (P j).toList with
    | nil => left; exact FreeMonoid.toListEquiv.injective h
    | cons c cs =>
      rw [h, List.length_cons] at hlen
      have hcs : cs = [] := List.length_eq_zero_iff.mp (by omega)
      subst hcs
      have hpj : P j = FreeMonoid.of c := FreeMonoid.toListEquiv.injective h
      cases c
      · right; left; exact hpj
      · right; right; exact hpj
  have hne_ry : FreeMonoid.of TokenColor.red ≠ FreeMonoid.of TokenColor.yellow := by
    intro h; have hlist := congrArg FreeMonoid.toList h; simp at hlist
  have hRcard : R.card = redCount P := by
    rw [redCount_apply]
    have h1 : R.card = ∑ j : Fin n, if P j = FreeMonoid.of .red then 1 else 0 := by simp [R]
    rw [h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hcolForm j with h | h | h
    · simp [h]
    · simp [h]
    · simp [h, hne_ry.symm]
  have hYcard : Y.card = yellowCount P := by
    rw [yellowCount_apply]
    have h1 : Y.card = ∑ j : Fin n, if P j = FreeMonoid.of .yellow then 1 else 0 := by simp [Y]
    rw [h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hcolForm j with h | h | h
    · simp [h]
    · simp [h, hne_ry]
    · simp [h]
  have hsum := redCount_add_yellowCount P
  have hred : redCount P = (size P + 1) / 2 := hbal
  let rs := R.toList
  let ys := Y.toList
  let moves := interleaveMoves rs ys
  have hnodup : moves.Nodup := by
    refine nodup_interleaveMoves (Finset.nodup_toList R) (Finset.nodup_toList Y) ?_
    intro j hjR hjY
    rw [Finset.mem_toList, Finset.mem_filter] at hjR hjY
    exact hne_ry (hjR.2.symm.trans hjY.2)
  refine ⟨moves, ?_⟩
  funext j
  rcases hcolForm j with hj1 | hjR | hjY
  · have hnot : j ∉ moves := by
      rw [mem_interleaveMoves, Finset.mem_toList, Finset.mem_toList]; simp [R, Y, hj1]
    have hcnt := toList_length_applyMoves n moves j
    rw [List.count_eq_zero.mpr hnot, List.length_eq_zero_iff] at hcnt
    rw [hj1]; exact FreeMonoid.toListEquiv.injective hcnt
  · have hjmem : j ∈ moves := by
      rw [mem_interleaveMoves]; left; rw [Finset.mem_toList]; simp [R, hjR]
    obtain ⟨idx, hget⟩ := List.mem_iff_getElem?.mp hjmem
    have hidx : idx < moves.length := (List.getElem?_eq_some_iff.mp hget).1
    have hcol := applyMoves_of_nodup hnodup idx j hget
    by_cases hev : Even idx
    · rw [hcol, moveColor_even hev, hjR]
    · exfalso
      obtain ⟨m, rfl⟩ : ∃ m, idx = 2 * m + 1 := Nat.not_even_iff_odd.mp hev
      have hlen : rs.length ≤ ys.length + 1 := by simp only [rs, ys, Finset.length_toList]; omega
      obtain ⟨y, hy, hyget⟩ := getElem?_interleaveMoves_odd hlen m hidx
      rw [hget, Option.some.injEq] at hyget
      rw [← hyget, Finset.mem_toList, Finset.mem_filter] at hy
      exact hne_ry (hjR.symm.trans hy.2)
  · have hjmem : j ∈ moves := by
      rw [mem_interleaveMoves]; right; rw [Finset.mem_toList]; simp [Y, hjY]
    obtain ⟨idx, hget⟩ := List.mem_iff_getElem?.mp hjmem
    have hidx : idx < moves.length := (List.getElem?_eq_some_iff.mp hget).1
    have hcol := applyMoves_of_nodup hnodup idx j hget
    by_cases hev : Even idx
    · exfalso
      obtain ⟨m, rfl⟩ : ∃ m, idx = 2 * m := even_iff_two_dvd.mp hev
      have hlen : ys.length ≤ rs.length := by simp only [rs, ys, Finset.length_toList]; omega
      obtain ⟨r, hr, hrget⟩ := getElem?_interleaveMoves_even hlen m hidx
      rw [hget, Option.some.injEq] at hrget
      rw [← hrget, Finset.mem_toList, Finset.mem_filter] at hr
      exact hne_ry (hr.2.symm.trans hjY)
    · rw [hcol, moveColor_odd (Nat.not_even_iff_odd.mp hev), hjY]

private lemma split_crown_token (w : FreeMonoid TokenColor) (hw : w ≠ 1) :
    ∃ (w' : FreeMonoid TokenColor) (c : TokenColor), w = w' * FreeMonoid.of c := by
  have hne : w.toList ≠ [] := fun h ↦ hw (FreeMonoid.toListEquiv.injective h)
  have hlist : (FreeMonoid.ofList w.toList.dropLast *
      FreeMonoid.of (w.toList.getLast hne)).toList = w.toList := by
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
      List.dropLast_append_getLast hne]
  exact ⟨FreeMonoid.ofList w.toList.dropLast, w.toList.getLast hne,
    FreeMonoid.toListEquiv.injective hlist.symm⟩

private lemma isColorBalanced_of_mul_single {n : ℕ} {P' : Position n} {j : Fin n}
    {c : TokenColor} (hbal : IsColorBalanced (P' * Pi.mulSingle j (FreeMonoid.of c)))
    (hc : c = if Odd (size (P' * Pi.mulSingle j (FreeMonoid.of c))) then .red else .yellow) :
    IsColorBalanced P' := by
  rw [isColorBalanced_iff, redCount_mul, redCount_mulSingle, size_mul, size_mulSingle,
    FreeMonoid.toList_of, List.length_singleton] at hbal
  rw [size_mul, size_mulSingle, FreeMonoid.toList_of, List.length_singleton] at hc
  rw [isColorBalanced_iff]
  by_cases hodd : Odd (size P' + 1)
  · rcases hodd with ⟨m, hm⟩
    simp only [show Odd (size P' + 1) from ⟨m, hm⟩, ↓reduceIte] at hc
    subst hc
    have hcntR : ([TokenColor.red]).count .red = 1 := rfl
    rw [hcntR] at hbal; omega
  · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd
    simp only [hodd, ↓reduceIte] at hc
    subst hc
    have hcntY : ([TokenColor.yellow]).count .red = 0 := rfl
    rw [hcntY] at hbal; omega

/-- Theorem 3 (`thm:reachability`): any color-balanced position of size `k` with `i > k / 2`
nonempty columns is reachable. -/
theorem reachable_of_two_mul_support_gt {n : ℕ} {P : Position n}
    (hbal : IsColorBalanced P) (hsupp : size P < 2 * (supportCols P).card) : Reachable P := by
  induction hsz : size P using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    subst hsz
    by_cases hflat : ∀ j : Fin n, (P j).toList.length ≤ 1
    · exact reachable_of_no_stacking hbal hflat
    · push Not at hflat
      obtain ⟨j₀, hj₀⟩ := hflat
      let cNeed : TokenColor := if Odd (size P) then .red else .yellow
      have hexCrown : ∃ j₁ ∈ supportCols P, ∃ w₁ : FreeMonoid TokenColor,
          P j₁ = w₁ * FreeMonoid.of cNeed := by
        by_contra hno
        push Not at hno
        have hotherCrown : ∀ j ∈ supportCols P, ∃ w : FreeMonoid TokenColor,
            P j = w * FreeMonoid.of (TokenColor.invert cNeed) := by
          intro j hj
          obtain ⟨w, c, hwc⟩ := split_crown_token (P j) (mem_supportCols.mp hj)
          refine ⟨w, ?_⟩
          have hcne : c ≠ cNeed := fun h ↦ hno j hj w (h ▸ hwc)
          by_cases hodd : Odd (size P)
          · cases c <;> simp only [cNeed, hodd, ↓reduceIte, TokenColor.invert_red, ne_eq,
              not_true_eq_false, reduceCtorEq] at hcne ⊢
            exact hwc
          · cases c <;> simp only [cNeed, hodd, ↓reduceIte, TokenColor.invert_yellow, ne_eq,
              not_true_eq_false, reduceCtorEq] at hcne ⊢
            exact hwc
        by_cases hodd : Odd (size P)
        · have hleY : (supportCols P).card ≤ yellowCount P := by
            have h1 : (supportCols P).card = ∑ _j ∈ supportCols P, 1 := by simp
            rw [h1, yellowCount_apply]
            calc
              ∑ _j ∈ supportCols P, 1 ≤ ∑ j ∈ supportCols P, (P j).toList.count .yellow := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                obtain ⟨w, hw⟩ := hotherCrown j hj
                simp [cNeed, hodd, hw, FreeMonoid.toList_mul]
              _ ≤ ∑ j : Fin n, (P j).toList.count .yellow :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          have hY := hbal.yellowCount_eq
          rcases hodd with ⟨m, hm⟩
          omega
        · have hleR : (supportCols P).card ≤ redCount P := by
            have h1 : (supportCols P).card = ∑ _j ∈ supportCols P, 1 := by simp
            rw [h1, redCount_apply]
            calc
              ∑ _j ∈ supportCols P, 1 ≤ ∑ j ∈ supportCols P, (P j).toList.count .red := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                obtain ⟨w, hw⟩ := hotherCrown j hj
                simp [cNeed, hodd, hw, FreeMonoid.toList_mul]
              _ ≤ ∑ j : Fin n, (P j).toList.count .red :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          have hR : redCount P = (size P + 1) / 2 := hbal
          obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd
          omega
      have hj₀ne : P j₀ ≠ 1 := by
        intro h1
        rw [h1, FreeMonoid.toList_one, List.length_nil] at hj₀
        omega
      obtain ⟨w₀, t, hP₀⟩ := split_crown_token (P j₀) hj₀ne
      have hw₀ne : w₀ ≠ 1 := by
        intro h1
        rw [hP₀, h1, one_mul, FreeMonoid.toList_of, List.length_singleton] at hj₀
        omega
      by_cases ht : t = cNeed
      · let P₁ : Position n := fun l ↦ if l = j₀ then w₀ else P l
        have hP₁j₀ : P j₀ = P₁ j₀ * FreeMonoid.of cNeed := by simp [P₁, hP₀, ht]
        have hP₁other : ∀ l ≠ j₀, P l = P₁ l := fun l h ↦ by simp [P₁, h]
        have hdecomp : P = P₁ * Pi.mulSingle j₀ (FreeMonoid.of cNeed) := by
          funext l
          by_cases hlj : l = j₀ <;> simp [P₁, hlj, hP₀, ht]
        have hsize₁ : size P = size P₁ + 1 := by
          rw [hdecomp, size_mul, size_mulSingle, FreeMonoid.toList_of, List.length_singleton]
        have hbal₁ : IsColorBalanced P₁ :=
          isColorBalanced_of_mul_single (hdecomp ▸ hbal) (by rw [← hdecomp])
        have hsuppEq : supportCols P₁ = supportCols P := by
          ext l
          rw [mem_supportCols, mem_supportCols]
          by_cases hlj : l = j₀
          · subst hlj; simp [P₁, hw₀ne, hj₀ne]
          · simp [P₁, hlj]
        have hreach₁ : Reachable P₁ :=
          ih (size P₁) (by omega) hbal₁ (by rw [hsuppEq]; omega) rfl
        exact reachable_of_crown_removal (j := j₀) (c := cNeed) hbal hP₁j₀ hP₁other hreach₁
      · obtain ⟨j₁, hj₁mem, w₁, hP₁col⟩ := hexCrown
        have hj₁ne : j₁ ≠ j₀ := by
          intro heq
          subst heq
          rw [hP₀] at hP₁col
          have hlist := congrArg FreeMonoid.toList hP₁col
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hlist
          have hlast := congrArg List.getLast? hlist
          simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
            Option.some.injEq] at hlast
          exact ht hlast
        let P₁ : Position n := fun l ↦ if l = j₁ then w₁ else P l
        let P₂ : Position n := fun l ↦ if l = j₀ then w₀ else P₁ l
        have hdecomp₁ : P = P₁ * Pi.mulSingle j₁ (FreeMonoid.of cNeed) := by
          funext l
          by_cases hlj : l = j₁ <;> simp [P₁, hlj, hP₁col]
        have hdecomp₂ : P₁ = P₂ * Pi.mulSingle j₀ (FreeMonoid.of t) := by
          funext l
          by_cases hlj : l = j₀
          · subst hlj; simp [P₂, P₁, hj₁ne.symm, hP₀]
          · simp [P₂, hlj]
        have hsize₁ : size P = size P₁ + 1 := by
          rw [hdecomp₁, size_mul, size_mulSingle, FreeMonoid.toList_of, List.length_singleton]
        have hsize₂ : size P₁ = size P₂ + 1 := by
          rw [hdecomp₂, size_mul, size_mulSingle, FreeMonoid.toList_of, List.length_singleton]
        have hbal₁ : IsColorBalanced P₁ :=
          isColorBalanced_of_mul_single (hdecomp₁ ▸ hbal) (by rw [← hdecomp₁])
        have hbal₂ : IsColorBalanced P₂ := by
          refine isColorBalanced_of_mul_single (hdecomp₂ ▸ hbal₁) ?_
          rw [← hdecomp₂, hsize₂]
          by_cases hodd : Odd (size P)
          · rcases hodd with ⟨m, hm⟩
            have hodd' : ¬ Odd (size P₂ + 1) := by rintro ⟨r, hr⟩; omega
            cases t <;> simp [cNeed, show Odd (size P) from ⟨m, hm⟩, hodd'] at ht ⊢
          · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd
            have hodd' : Odd (size P₂ + 1) := ⟨m - 1, by omega⟩
            cases t <;> simp [cNeed, hodd, hodd'] at ht ⊢
        have hsupp₂ : (supportCols P).card ≤ (supportCols P₂).card + 1 := by
          have hsub : supportCols P ⊆ insert j₁ (supportCols P₂) := by
            intro l hl
            rw [mem_supportCols] at hl
            rw [Finset.mem_insert, mem_supportCols]
            by_cases hlj₁ : l = j₁
            · left; exact hlj₁
            · right
              by_cases hlj₀ : l = j₀
              · subst hlj₀; simpa [P₂] using hw₀ne
              · simpa [P₂, P₁, hlj₀, hlj₁] using hl
          calc
            (supportCols P).card ≤ (insert j₁ (supportCols P₂)).card := Finset.card_le_card hsub
            _ ≤ (supportCols P₂).card + 1 := Finset.card_insert_le _ _
        have hreach₂ : Reachable P₂ :=
          ih (size P₂) (by omega) hbal₂ (by omega) rfl
        have hreach₁ : Reachable P₁ :=
          reachable_of_crown_removal (j := j₀) (c := t) hbal₁
            (by simp [P₂, P₁, hj₁ne.symm, hP₀]) (fun l h ↦ by simp [P₂, h]) hreach₂
        exact reachable_of_crown_removal (j := j₁) (c := cNeed) hbal
          (by simp [P₁, hP₁col]) (fun l h ↦ by simp [P₁, h]) hreach₁

/-! ### Corollaries 4, 5, 6 and Polynomial Degree Proofs -/

private def posCompShiftEquiv (i k : ℕ) (hik : i ≤ k) :
    {l : Fin i → ℕ // ∑ j, l j = k ∧ ∀ j, 1 ≤ l j} ≃
      {m : Fin i → ℕ // ∑ j, m j = k - i} where
  toFun l :=
    ⟨fun j ↦ l.1 j - 1, by
      set s := ∑ j : Fin i, (l.1 j - 1)
      have hsum : s + ∑ _j : Fin i, 1 = ∑ j : Fin i, l.1 j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := l.2.2 j
        omega
      have hl : ∑ j : Fin i, l.1 j = k := l.2.1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
      omega⟩
  invFun m :=
    ⟨fun j ↦ m.1 j + 1,
     ⟨by
        have hm : ∑ j : Fin i, m.1 j = k - i := m.2
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega,
      fun _ ↦ Nat.succ_pos _⟩⟩
  left_inv l := by ext j; have := l.2.2 j; dsimp only; omega
  right_inv _ := by ext j; rfl

private lemma card_nonempty_colorBalanced {i k : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    Nat.card {P : Position i // size P = k ∧ IsColorBalanced P ∧ ∀ j : Fin i, P j ≠ 1} =
      Nat.choose (k - 1) (i - 1) * Nat.choose k ((k + 1) / 2) := by
  obtain ⟨e, he, hfst⟩ := posToLenAndColorEquiv i k
  let eNonempty : {P : Position i // size P = k ∧ IsColorBalanced P ∧ ∀ j : Fin i, P j ≠ 1} ≃
      {l : Fin i → ℕ // ∑ j, l j = k ∧ ∀ j, 1 ≤ l j} ×
        {f : Fin k → TokenColor //
          (Finset.univ.filter fun idx ↦ f idx = .red).card = (k + 1) / 2} :=
    { toFun := fun P ↦
        ⟨⟨(e ⟨P.1, P.2.1⟩).1.1, (e ⟨P.1, P.2.1⟩).1.2, fun j ↦ by
            rw [hfst ⟨P.1, P.2.1⟩ j]
            have hne := P.2.2.2 j
            cases h : (P.1 j).toList with
            | nil => exfalso; exact hne (FreeMonoid.toListEquiv.injective h)
            | cons _ _ => simp⟩,
         ⟨(e ⟨P.1, P.2.1⟩).2, by
            rw [← he ⟨P.1, P.2.1⟩]
            have hbal := P.2.2.1
            rw [isColorBalanced_iff, P.2.1] at hbal
            exact hbal⟩⟩
      invFun := fun p ↦
        ⟨(e.symm (⟨p.1.1, p.1.2.1⟩, p.2.1)).1,
         ⟨(e.symm (⟨p.1.1, p.1.2.1⟩, p.2.1)).2,
          by
            rw [isColorBalanced_iff, (e.symm (⟨p.1.1, p.1.2.1⟩, p.2.1)).2, he,
              e.apply_symm_apply]
            exact p.2.2,
          fun j h1 ↦ by
            have h := e.apply_symm_apply (⟨p.1.1, p.1.2.1⟩, p.2.1)
            have hl : (e (e.symm (⟨p.1.1, p.1.2.1⟩, p.2.1))).1.1 j = p.1.1 j :=
              congrFun (congrArg Subtype.val (congrArg Prod.fst h)) j
            rw [hfst, h1, FreeMonoid.toList_one, List.length_nil] at hl
            have hge := p.1.2.2 j; omega⟩⟩
      left_inv := fun P ↦
        Subtype.ext (show (e.symm (e ⟨P.1, P.2.1⟩)).1 = P.1 from
          congrArg Subtype.val (e.symm_apply_apply ⟨P.1, P.2.1⟩))
      right_inv := fun ⟨⟨l, hl1, hl2⟩, ⟨f, hf⟩⟩ ↦ by
        have h := e.apply_symm_apply (⟨l, hl1⟩, f)
        exact Prod.ext
          (Subtype.ext (show (e (e.symm (⟨l, hl1⟩, f))).1.1 = l from
            congrArg Subtype.val (congrArg Prod.fst h)))
          (Subtype.ext (show (e (e.symm (⟨l, hl1⟩, f))).2 = f from congrArg Prod.snd h)) }
  rw [Nat.card_congr eNonempty, Nat.card_prod, Nat.card_congr (posCompShiftEquiv i k hik),
    card_weakCompositions, card_fun_red_count]
  have h1 : i + (k - i) - 1 = k - 1 := by omega
  have h2 : i - 1 ≤ k - 1 := by omega
  have h3 : (k - 1) - (i - 1) = k - i := by omega
  rw [h1, ← h3, Nat.choose_symm h2]

/-- Corollary 4 (`cor:partial-T-formula`): for `k > 0` and `i > k / 2`,
`T_{k, i} = binom(k - 1, i - 1) * binom(k, ⌈k / 2⌉)`. -/
theorem T_eq_choose_mul_choose {k i : ℕ} (hk : 0 < k) (hi : k < 2 * i) :
    T k i = Nat.choose (k - 1) (i - 1) * Nat.choose k ((k + 1) / 2) := by
  by_cases hik : i ≤ k
  · let e : {P : Position i // size P = k ∧ Reachable P ∧ ∀ j : Fin i, P j ≠ 1} ≃
        {P : Position i // size P = k ∧ IsColorBalanced P ∧ ∀ j : Fin i, P j ≠ 1} :=
      Equiv.subtypeEquivRight fun P ↦ by
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.isColorBalanced, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ?_, h3⟩⟩
        have hsupp : (supportCols P).card = i := by
          have huniv : supportCols P = Finset.univ := by ext j; simp [mem_supportCols, h3 j]
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        exact reachable_of_two_mul_support_gt h2 (by omega)
    rw [T_def]; dsimp only
    rw [Nat.card_congr e, card_nonempty_colorBalanced (by omega) hik]
  · have hki : k < i := lt_of_not_ge hik
    have hempty : IsEmpty {P : Position i // size P = k ∧ Reachable P ∧ ∀ j : Fin i, P j ≠ 1} := by
      refine ⟨fun P ↦ ?_⟩
      have hsupp : (supportCols P.1).card = i := by
        have huniv : supportCols P.1 = Finset.univ := by
          ext j; simp [mem_supportCols, P.2.2.2 j]
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      have hle := card_supportCols_le_size P.1
      rw [hsupp, P.2.1] at hle
      omega
    rw [T_def]; dsimp only
    rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt (by omega), zero_mul]

/-- Counterexample at `k = 0, i = 1` showing why `0 < k` is required in Corollary 4
(`cor:partial-T-formula`): `T_{0, 1} = 0` whereas `binom(0 - 1, 1 - 1) * binom(0, 0) = 1`. -/
theorem T_zero_one_ne_choose :
    T 0 1 ≠ Nat.choose (0 - 1) (1 - 1) * Nat.choose 0 ((0 + 1) / 2) := by
  have hempty : IsEmpty {P : Position 1 // size P = 0 ∧ Reachable P ∧ ∀ j : Fin 1, P j ≠ 1} := by
    refine ⟨fun P ↦ ?_⟩
    have h0 : P.1 0 ≠ 1 := P.2.2.2 0
    have hpos : 0 < (P.1 0).toList.length := by
      cases h : (P.1 0).toList with
      | nil => exact absurd (FreeMonoid.toListEquiv.injective h) h0
      | cons _ _ => simp
    have hsz : size P.1 = (P.1 0).toList.length := by
      simp [size_apply]
    have h0' := P.2.1
    omega
  rw [T_def]; dsimp only
  rw [Nat.card_of_isEmpty]
  norm_num

/-- Diagonal coefficient: `T_{k, k} = binom(k, ⌈k / 2⌉)` for all `k`. -/
theorem T_diag_eq (k : ℕ) : T k k = Nat.choose k ((k + 1) / 2) := by
  cases k with
  | zero =>
    have : Unique {P : Position 0 // size P = 0 ∧ Reachable P ∧ ∀ j : Fin 0, P j ≠ 1} :=
      ⟨⟨1, size_one 0, reachable_one 0, fun j ↦ j.elim0⟩, fun P ↦ by ext j; exact j.elim0⟩
    rw [T_def]; dsimp only; rw [Nat.card_unique]; simp
  | succ k => rw [T_eq_choose_mul_choose (Nat.succ_pos k) (by omega)]; simp

private noncomputable def polyF (k : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (k + 1),
    Polynomial.C ((T k i : ℚ) * (Nat.factorial i : ℚ)⁻¹) * descPochhammer ℚ i

private lemma natDegree_descPochhammer_rat (i : ℕ) : (descPochhammer ℚ i).natDegree = i :=
  descPochhammer_natDegree (R := ℚ) i

private lemma coeff_descPochhammer_rat_self (k : ℕ) : (descPochhammer ℚ k).coeff k = 1 := by
  induction k with
  | zero => simp [descPochhammer_zero]
  | succ k ih =>
    have hlc : (descPochhammer ℚ k).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, natDegree_descPochhammer_rat, ih]
    have hne : descPochhammer ℚ k ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlc
      exact zero_ne_one hlc
    have hdeg : (descPochhammer ℚ k * (Polynomial.X - Polynomial.C (k : ℚ))).natDegree = k + 1 := by
      rw [Polynomial.natDegree_mul hne (Polynomial.X_sub_C_ne_zero _),
        natDegree_descPochhammer_rat, Polynomial.natDegree_X_sub_C]
    have hlc_mul :
        (descPochhammer ℚ k * (Polynomial.X - Polynomial.C (k : ℚ))).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, hlc, mul_one]
    rw [descPochhammer_succ_right, ← hdeg]
    exact hlc_mul

private lemma natDegree_polyF (k : ℕ) : (polyF k).natDegree = k := by
  cases k with
  | zero => simp [polyF, descPochhammer_zero]
  | succ k =>
    rw [polyF, Finset.sum_range_succ]
    have htop : (Polynomial.C ((T (k + 1) (k + 1) : ℚ) * (Nat.factorial (k + 1) : ℚ)⁻¹) *
        descPochhammer ℚ (k + 1)).natDegree = k + 1 := by
      have hTpos : 0 < T (k + 1) (k + 1) := by rw [T_diag_eq]; exact Nat.choose_pos (by omega)
      have hc : (T (k + 1) (k + 1) : ℚ) * (Nat.factorial (k + 1) : ℚ)⁻¹ ≠ 0 := by positivity
      rw [Polynomial.natDegree_C_mul hc, natDegree_descPochhammer_rat]
    have hlow : (∑ i ∈ Finset.range (k + 1),
        Polynomial.C ((T (k + 1) i : ℚ) * (Nat.factorial i : ℚ)⁻¹) *
          descPochhammer ℚ i).natDegree < k + 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.zero_lt_succ k, fun i hi ↦ ?_⟩
      rw [Finset.mem_range] at hi
      dsimp only [Function.comp_apply]
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
        ((natDegree_descPochhammer_rat i).trans_lt hi)
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (hlow.trans_eq htop.symm), htop]

private lemma leadingCoeff_polyF (k : ℕ) :
    (polyF k).leadingCoeff = (T k k : ℚ) * (Nat.factorial k : ℚ)⁻¹ := by
  have hdeg := natDegree_polyF k
  rw [Polynomial.leadingCoeff, hdeg, polyF, Finset.sum_range_succ, Polynomial.coeff_add]
  have hlow : (∑ i ∈ Finset.range k,
      Polynomial.C ((T k i : ℚ) * (Nat.factorial i : ℚ)⁻¹) * descPochhammer ℚ i).coeff k = 0 := by
    cases k with
    | zero => simp
    | succ k =>
      refine Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_sum_le _ _).trans_lt ?_)
      rw [Finset.fold_max_lt]
      refine ⟨Nat.zero_lt_succ k, fun i hi ↦ ?_⟩
      rw [Finset.mem_range] at hi
      dsimp only [Function.comp_apply]
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
        ((natDegree_descPochhammer_rat i).trans_lt hi)
  rw [hlow, zero_add, Polynomial.coeff_C_mul, coeff_descPochhammer_rat_self, mul_one]

private lemma eval_polyF (k n : ℕ) : (polyF k).eval (n : ℚ) = (F n k : ℚ) := by
  rw [polyF, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc,
    ← div_eq_inv_mul, ← Nat.cast_choose_eq_descPochhammer_div (K := ℚ)]
  rw [F_eq_sum_T, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul]

/-- Theorem 1 (`thm:polynomiality`): for each `k`, `F(n, k)` is given by a polynomial in `n` of
degree `k`. -/
theorem exists_polynomial_F (k : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree = k ∧ ∀ n : ℕ, (F n k : ℚ) = P.eval (n : ℚ) :=
  ⟨polyF k, natDegree_polyF k, fun n ↦ (eval_polyF k n).symm⟩

private lemma choose_add_sub_one_eq_sum (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.choose (n + k - 1) k =
      ∑ i ∈ Finset.Icc 1 k, Nat.choose (k - 1) (i - 1) * Nat.choose n i := by
  have h1 : n + k - 1 = (k - 1) + n := by omega
  rw [h1, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  have href := Finset.sum_range_reflect (fun i ↦ Nat.choose (k - 1) i * Nat.choose n (k - i)) k.succ
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at href
  rw [← href]
  have hrange : Finset.range k.succ = insert 0 (Finset.Icc 1 k) := by
    ext i
    simp only [Nat.succ_eq_add_one, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : Nat.choose (k - 1) (k - 0) * Nat.choose n (k - (k - 0)) = 0 := by
    rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hle : k - i ≤ k - 1 := by omega
  have hsub : (k - 1) - (k - i) = i - 1 := by omega
  have hki : k - (k - i) = i := by omega
  rw [hki, ← Nat.choose_symm hle, hsub]

private lemma T_le_choose_mul_choose {k i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    T k i ≤ Nat.choose (k - 1) (i - 1) * Nat.choose k ((k + 1) / 2) := by
  let embedSize : {P : Position i // size P = k ∧ IsColorBalanced P ∧ ∀ j : Fin i, P j ≠ 1} →
      {P : Position i // size P = k} := fun P ↦ ⟨P.1, P.2.1⟩
  have hfin : Finite {P : Position i // size P = k ∧ IsColorBalanced P ∧ ∀ j : Fin i, P j ≠ 1} :=
    Finite.of_injective embedSize fun P₁ P₂ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)
  let g : {P : Position i // size P = k ∧ Reachable P ∧ ∀ j : Fin i, P j ≠ 1} →
      {P : Position i // size P = k ∧ IsColorBalanced P ∧ ∀ j : Fin i, P j ≠ 1} :=
    fun P ↦ ⟨P.1, P.2.1, P.2.2.1.isColorBalanced, P.2.2.2⟩
  have hginj : Function.Injective g := fun P₁ P₂ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)
  rw [T_def]
  dsimp only
  rw [← card_nonempty_colorBalanced hi hik]
  exact Nat.card_le_card_of_injective g hginj

private lemma T_lt_choose_mul_choose_half {k : ℕ} (hk : 2 ≤ k) :
    T k (k / 2) < Nat.choose (k - 1) (k / 2 - 1) * Nat.choose k ((k + 1) / 2) := by
  set m := k / 2
  have hmpos : 0 < m := by omega
  have hmk : m ≤ k := by omega
  rw [T_def]; dsimp only; rw [← card_nonempty_colorBalanced hmpos hmk]
  let j₀ : Fin m := ⟨0, hmpos⟩
  let P₀ : Position m := fun j ↦
    if j = j₀ then FreeMonoid.of .yellow * FreeMonoid.ofList (List.replicate ((k + 1) / 2) .red)
    else FreeMonoid.of .yellow
  have hP₀size : size P₀ = k := by
    rw [size_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h0 : (P₀ j₀).toList.length = 1 + (k + 1) / 2 := by
      simp only [P₀, ↓reduceIte, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
        List.length_singleton, List.length_replicate]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, (P₀ j).toList.length = m - 1 := by
      have hconst : ∀ j ∈ Finset.univ.erase j₀, (P₀ j).toList.length = 1 := fun j hj ↦ by
        simp [P₀, (Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    rw [h0, hrest]; omega
  have hP₀bal : IsColorBalanced P₀ := by
    rw [isColorBalanced_iff, hP₀size, redCount_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h0 : (P₀ j₀).toList.count .red = (k + 1) / 2 := by simp [P₀, FreeMonoid.toList_mul]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, (P₀ j).toList.count .red = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [P₀, (Finset.mem_erase.mp hj).1]
    rw [h0, hrest, add_zero]
  have hP₀ne : ∀ j : Fin m, P₀ j ≠ 1 := by
    intro j h1
    have hlen := congrArg (fun w : FreeMonoid TokenColor ↦ w.toList.length) h1
    by_cases hjj₀ : j = j₀ <;> simp [P₀, hjj₀, FreeMonoid.toList_mul] at hlen
  have hP₀notReach : ¬ Reachable P₀ := by
    rintro ⟨moves, hmoves⟩
    cases moves with
    | nil => rw [applyMoves_nil] at hmoves; exact hP₀ne j₀ (hmoves ▸ rfl)
    | cons a as =>
      have hcol := congrFun hmoves a
      have hhead : (applyMoves m (a :: as) a).toList.head? = some .red := by
        rw [applyMoves_cons, Pi.mul_apply, Pi.mulSingle_eq_same, FreeMonoid.toList_mul,
          FreeMonoid.toList_of, List.singleton_append, List.head?_cons]
      rw [hcol] at hhead
      by_cases haj₀ : a = j₀ <;> simp [P₀, haj₀, FreeMonoid.toList_mul] at hhead
  let ReachPred := {P : Position m // size P = k ∧ Reachable P ∧ ∀ j : Fin m, P j ≠ 1}
  let BalPred := {P : Position m // size P = k ∧ IsColorBalanced P ∧ ∀ j : Fin m, P j ≠ 1}
  let embedSize : BalPred → {P : Position m // size P = k} := fun P ↦ ⟨P.1, P.2.1⟩
  have hfin : Finite BalPred :=
    Finite.of_injective embedSize fun P₁ P₂ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)
  let f : ReachPred → BalPred := fun P ↦ ⟨P.1, P.2.1, P.2.2.1.isColorBalanced, P.2.2.2⟩
  have hinj : Function.Injective f := fun P₁ P₂ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)
  have hnotMem : (⟨P₀, hP₀size, hP₀bal, hP₀ne⟩ : BalPred) ∉ Set.range f := by
    rintro ⟨Q, hQ⟩
    have hQP₀ : Q.1 = P₀ := congrArg (fun x : BalPred ↦ x.1) hQ
    have hreachQ := Q.2.2.1
    rw [hQP₀] at hreachQ
    exact hP₀notReach hreachQ
  have hssub : Set.range f ⊂ (Set.univ : Set BalPred) :=
    ⟨Set.subset_univ _, fun huniv ↦ hnotMem (huniv (Set.mem_univ _))⟩
  calc
    Nat.card ReachPred = (Set.range f).ncard := (Set.ncard_range_of_injective hinj).symm
    _ < (Set.univ : Set BalPred).ncard := Set.ncard_lt_ncard hssub
    _ = Nat.card BalPred := Set.ncard_univ BalPred

/-- Number of unreachable color-balanced positions of size `k` on an `n`-column board:
`binom(n + k - 1, k) * binom(k, ⌈k / 2⌉) - F(n, k)`. -/
theorem card_unreachable_colorBalanced_of_size (n k : ℕ) :
    Nat.card {P : Position n // size P = k ∧ IsColorBalanced P ∧ ¬ Reachable P} =
      Nat.choose (n + k - 1) k * Nat.choose k ((k + 1) / 2) - F n k := by
  classical
  have : Finite {P : Position n // size P = k ∧ Reachable P} :=
    Finite.of_injective
      (fun P : {P : Position n // size P = k ∧ Reachable P} ↦
        (⟨P.1, P.2.1⟩ : {P : Position n // size P = k}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : {P : Position n // size P = k} ↦ z.1) h)
  have : Finite {P : Position n // size P = k ∧ IsColorBalanced P ∧ ¬ Reachable P} :=
    Finite.of_injective
      (fun P : {P : Position n // size P = k ∧ IsColorBalanced P ∧ ¬ Reachable P} ↦
        (⟨P.1, P.2.1⟩ : {P : Position n // size P = k}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : {P : Position n // size P = k} ↦ z.1) h)
  let e : {P : Position n // size P = k ∧ IsColorBalanced P} ≃
      {P : Position n // size P = k ∧ Reachable P} ⊕
        {P : Position n // size P = k ∧ IsColorBalanced P ∧ ¬ Reachable P} :=
    { toFun := fun P ↦
        if hr : Reachable P.1 then .inl ⟨P.1, P.2.1, hr⟩
        else .inr ⟨P.1, P.2.1, P.2.2, hr⟩
      invFun := fun
        | .inl Q => ⟨Q.1, Q.2.1, Q.2.2.isColorBalanced⟩
        | .inr Q => ⟨Q.1, Q.2.1, Q.2.2.1⟩
      left_inv := fun P ↦ by
        by_cases hr : Reachable P.1 <;> simp [hr]
      right_inv := fun
        | .inl Q => by simp [Q.2.2]
        | .inr Q => by simp [Q.2.2.2] }
  have hcard := Nat.card_congr e
  rw [card_colorBalanced_of_size, Nat.card_sum] at hcard
  rw [F_def]
  dsimp only
  omega

/-- Corollary 5: for `k ≥ 2`, the number of unreachable color-balanced positions of size `k` on
an `n`-column board is given by a polynomial in `n` of degree `⌊k / 2⌋`. -/
theorem exists_polynomial_unreachable_colorBalanced {k : ℕ} (hk : 2 ≤ k) :
    ∃ P : Polynomial ℚ, P.natDegree = k / 2 ∧
      ∀ n : ℕ,
        (Nat.card {Q : Position n // size Q = k ∧ IsColorBalanced Q ∧ ¬ Reachable Q} : ℚ) =
          P.eval (n : ℚ) := by
  let coeff (i : ℕ) : ℕ :=
    Nat.choose (k - 1) (i - 1) * Nat.choose k ((k + 1) / 2) - T k i
  let P : Polynomial ℚ :=
    ∑ i ∈ Finset.Icc 1 (k / 2),
      Polynomial.C ((coeff i : ℚ) * (Nat.factorial i : ℚ)⁻¹) * descPochhammer ℚ i
  refine ⟨P, ?_, ?_⟩
  · have hsplit : Finset.Icc 1 (k / 2) = insert (k / 2) (Finset.Ico 1 (k / 2)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnotmem : k / 2 ∉ Finset.Ico 1 (k / 2) := by simp
    rw [show P = ∑ i ∈ Finset.Icc 1 (k / 2),
      Polynomial.C ((coeff i : ℚ) * (Nat.factorial i : ℚ)⁻¹) * descPochhammer ℚ i from rfl,
      hsplit, Finset.sum_insert hnotmem]
    have htopPos : 0 < coeff (k / 2) := Nat.sub_pos_of_lt (T_lt_choose_mul_choose_half hk)
    have htopC : (coeff (k / 2) : ℚ) * (Nat.factorial (k / 2) : ℚ)⁻¹ ≠ 0 := by positivity
    have htopDeg :
        (Polynomial.C ((coeff (k / 2) : ℚ) * (Nat.factorial (k / 2) : ℚ)⁻¹) *
          descPochhammer ℚ (k / 2)).natDegree = k / 2 := by
      rw [Polynomial.natDegree_C_mul htopC, natDegree_descPochhammer_rat]
    have hlowDeg : (∑ i ∈ Finset.Ico 1 (k / 2),
        Polynomial.C ((coeff i : ℚ) * (Nat.factorial i : ℚ)⁻¹) *
          descPochhammer ℚ i).natDegree < k / 2 := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun i hi ↦ ?_⟩
      rw [Finset.mem_Ico] at hi
      dsimp only [Function.comp_apply]
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
        ((natDegree_descPochhammer_rat i).trans_lt hi.2)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (hlowDeg.trans_eq htopDeg.symm), htopDeg]
  · intro n
    have hdiff : Nat.choose (n + k - 1) k * Nat.choose k ((k + 1) / 2) - F n k =
        ∑ i ∈ Finset.Icc 1 (k / 2), coeff i * Nat.choose n i := by
      refine Nat.sub_eq_of_eq_add ?_
      rw [choose_add_sub_one_eq_sum n (by omega), Finset.sum_mul, F_eq_sum_T_Icc (by omega)]
      have hpad : ∑ i ∈ Finset.Icc 1 (k / 2), coeff i * Nat.choose n i =
          ∑ i ∈ Finset.Icc 1 k, coeff i * Nat.choose n i := by
        refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
        · simp only [Finset.mem_Icc] at hi ⊢; omega
        · simp only [Finset.mem_Icc, not_and_or, not_le] at hi hnot
          have hgt : k / 2 < i := by omega
          have hlt : k < 2 * i := by omega
          have hTeq := T_eq_choose_mul_choose (by omega) hlt
          have hc0 : coeff i = 0 := Nat.sub_eq_zero_of_le (by omega)
          simp [hc0]
      rw [hpad, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hle := T_le_choose_mul_choose (by omega) hi.2
      dsimp [coeff]
      have hcomm : Nat.choose (k - 1) (i - 1) * Nat.choose n i * Nat.choose k ((k + 1) / 2) =
          Nat.choose (k - 1) (i - 1) * Nat.choose k ((k + 1) / 2) * Nat.choose n i := by ring
      rw [hcomm, ← Nat.add_mul, Nat.sub_add_cancel hle]
    rw [card_unreachable_colorBalanced_of_size, hdiff, Nat.cast_sum]
    dsimp [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Nat.cast_mul, Polynomial.eval_mul, Polynomial.eval_C,
      mul_assoc, ← div_eq_inv_mul, ← Nat.cast_choose_eq_descPochhammer_div (K := ℚ)]

/-- Factorial identity for the leading coefficient:
`binom(k, ⌈k / 2⌉) / k! = (⌈k / 2⌉! * ⌊k / 2⌋!)⁻¹`. -/
theorem choose_div_factorial_eq (k : ℕ) :
    (Nat.choose k ((k + 1) / 2) : ℝ) / (Nat.factorial k : ℝ) =
      (((Nat.factorial ((k + 1) / 2) * Nat.factorial (k / 2) : ℕ) : ℝ))⁻¹ := by
  have hle : (k + 1) / 2 ≤ k := by omega
  have hsub : k - (k + 1) / 2 = k / 2 := by omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub, mul_assoc] at hfac
  have hfacR : (Nat.choose k ((k + 1) / 2) : ℝ) *
      ((Nat.factorial ((k + 1) / 2) * Nat.factorial (k / 2) : ℕ) : ℝ) = (Nat.factorial k : ℝ) := by
    exact_mod_cast hfac
  have hk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hd0 : ((Nat.factorial ((k + 1) / 2) * Nat.factorial (k / 2) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; linarith

/-- Corollary 6: for each fixed `k`, as `n → ∞`,
`F(n, k) ~ (binom(k, ⌈k / 2⌉) / k!) * n^k`. -/
theorem F_isEquivalent_as_cols_tendsto_atTop (k : ℕ) :
    (fun n : ℕ ↦ (F n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ ((Nat.choose k ((k + 1) / 2) : ℝ) / (Nat.factorial k : ℝ)) * (n : ℝ) ^ k) := by
  let PR : Polynomial ℝ := (polyF k).map (Rat.castHom ℝ)
  have hinj : Function.Injective (Rat.castHom ℝ) := Rat.cast_injective
  have hdeg : PR.natDegree = k := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, natDegree_polyF]
  have hlead : PR.leadingCoeff = (Nat.choose k ((k + 1) / 2) : ℝ) / (Nat.factorial k : ℝ) := by
    rw [Polynomial.leadingCoeff_map_of_injective hinj, leadingCoeff_polyF, T_diag_eq,
      Rat.coe_castHom, Rat.cast_mul, Rat.cast_natCast, Rat.cast_inv, Rat.cast_natCast,
      div_eq_mul_inv]
  have heval : ∀ n : ℕ, PR.eval (n : ℝ) = (F n k : ℝ) := fun n ↦ by
    dsimp only [PR, polyF]
    rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum, F_eq_sum_T, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C,
      descPochhammer_map, Polynomial.eval_mul, Polynomial.eval_C, Rat.coe_castHom,
      Rat.cast_mul, Rat.cast_natCast, Rat.cast_inv, Nat.cast_mul, mul_assoc,
      ← div_eq_inv_mul, ← Nat.cast_choose_eq_descPochhammer_div (K := ℝ)]
  have hpoly : (fun n : ℕ ↦ PR.eval (n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ PR.leadingCoeff * (n : ℝ) ^ PR.natDegree) :=
    PR.isEquivalent_atTop_lead.comp_tendsto tendsto_natCast_atTop_atTop
  simpa only [heval, hlead, hdeg] using hpoly

end Papers.arxiv_2609_33068
