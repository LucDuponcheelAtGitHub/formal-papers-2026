module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jagiella,
   "On canonicity of almost linear minimal orders", arXiv:2609.36313 (v2),
   https://arxiv.org/abs/2609.36313v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36313.MinimalOrders

/-!
# The Non-Linear `Type(ω)` Minimal Order `{(i, n) : i < n}`

This module formalizes the classic example of a non-linear `Type(ω)` minimal strict partial order
from Section 2 (`minimal2.tex`, line 230) of Grzegorz Jagiella, *On canonicity of almost linear
minimal orders* (`arXiv:2609.36313v2`), under standard Lean axioms.

## Main declarations

- `TrianglePair`, `trianglePairEquivSubtype`, `instLTTrianglePair`, `trianglePair_lt_iff`,
  `instIsStrictOrderTrianglePair`, `instInfiniteTrianglePair`: the carrier
  `{(i, n) : n ∈ ℕ ∧ i < n}` equipped with `(i, n) < (i', n') ↔ n < n'`.
- `exists_incomparable_trianglePair`, `not_trichotomous_trianglePair`, `not_total_trianglePair`:
  non-linearity (`∃ x y, x ≠ y ∧ ¬ x < y ∧ ¬ y < x`, `¬ Std.Trichotomous (· < ·)`, and
  `¬ IsStrictTotalOrder TrianglePair (· < ·)`) of `TrianglePair`.
- `incompSet_trianglePair`, `trianglePairLevelEquivFin`, `incompSetEquivFin`,
  `finite_incompSet_trianglePair`: characterization and finiteness of the incomparable fibers
  `Inc_<((i, n)) = {(j, n) : j < n} ≃ Fin n`.
- `orderInterprets_nat_trianglePair`, `interpretsOmega_trianglePair`: `<` on `TrianglePair`
  interprets `(ℕ, <)`.
- `lowerPart_trianglePair`, `isTypeOm_trianglePair`, `isNormalized_trianglePair`: `TrianglePair`
  is a normalized `Type(ω)` order.
- `isMinimal_trianglePair`: minimality of `(TrianglePair, <)` in `Language.strictOrder`, proved via
  an Ehrenfeucht–Fraïssé invariant for `BoundedFormula` realization.

## Source correspondence

- Section 2 (`minimal2.tex:230`): `TrianglePair`, `exists_incomparable_trianglePair`,
  `not_trichotomous_trianglePair`, `not_total_trianglePair`, `incompSet_trianglePair`,
  `incompSetEquivFin`, `orderInterprets_nat_trianglePair`, `isTypeOm_trianglePair`,
  `isMinimal_trianglePair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-! ### 1. Carrier, Strict Order, Non-Linearity, and Incomparable Fibers -/

section CarrierAndFibers

/-- Elements `(i, n)` of the triangle order `{(i, n) : n ∈ ℕ ∧ i < n}`. -/
@[ext]
structure TrianglePair where
  /-- First coordinate `i`. -/
  fst : ℕ
  /-- Second coordinate `n` (strictly greater than `fst`). -/
  snd : ℕ
  /-- Witness that `fst < snd`. -/
  fst_lt_snd : fst < snd

/-- Canonical equivalence between `TrianglePair` and `{p : ℕ × ℕ // p.1 < p.2}`. -/
@[expose]
def trianglePairEquivSubtype : TrianglePair ≃ {p : ℕ × ℕ // p.1 < p.2} where
  toFun x := ⟨(x.fst, x.snd), x.fst_lt_snd⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩

/-- Definitional unfolding of `trianglePairEquivSubtype`. -/
theorem trianglePairEquivSubtype_def :
    trianglePairEquivSubtype =
      { toFun := fun x ↦ ⟨(x.fst, x.snd), x.fst_lt_snd⟩
        invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by
  rfl

/-- Forward application of `trianglePairEquivSubtype`. -/
@[simp]
theorem trianglePairEquivSubtype_apply (x : TrianglePair) :
    trianglePairEquivSubtype x = ⟨(x.fst, x.snd), x.fst_lt_snd⟩ := rfl

/-- Inverse application of `trianglePairEquivSubtype`. -/
@[simp]
theorem trianglePairEquivSubtype_symm_apply (p : {p : ℕ × ℕ // p.1 < p.2}) :
    trianglePairEquivSubtype.symm p = ⟨p.1.1, p.1.2, p.2⟩ := rfl

/-- The strict order on `TrianglePair` comparing second coordinates: `(i, n) < (i', n') ↔ n < n'`.
-/
@[instance_reducible]
instance instLTTrianglePair : LT TrianglePair := ⟨fun x y ↦ x.snd < y.snd⟩

/-- Characterization of `<` on `TrianglePair`. -/
@[simp, grind =]
theorem trianglePair_lt_iff (x y : TrianglePair) : x < y ↔ x.snd < y.snd := Iff.rfl

/-- `(TrianglePair, <)` is a strict partial order. -/
instance instIsStrictOrderTrianglePair : IsStrictOrder TrianglePair (· < ·) where
  irrefl x := Nat.lt_irrefl x.snd
  trans _ _ _ := Nat.lt_trans

/-- `TrianglePair` is infinite, witnessed by `n ↦ (0, n + 1)`. -/
instance instInfiniteTrianglePair : Infinite TrianglePair :=
  Infinite.of_injective (fun n : ℕ ↦ ⟨0, n + 1, Nat.zero_lt_succ n⟩) fun _ _ h ↦
    Nat.succ.inj (congrArg TrianglePair.snd h)

/-- `(TrianglePair, <)` has distinct incomparable elements `(0, 2)` and `(1, 2)`. -/
theorem exists_incomparable_trianglePair :
    ∃ x y : TrianglePair, x ≠ y ∧ ¬ x < y ∧ ¬ y < x :=
  ⟨⟨0, 2, by omega⟩, ⟨1, 2, by omega⟩,
    ⟨fun h ↦ Nat.zero_ne_one (congrArg TrianglePair.fst h),
     Nat.lt_irrefl 2, Nat.lt_irrefl 2⟩⟩

/-- `(TrianglePair, <)` is not trichotomous: `(0, 2)` and `(1, 2)` are distinct and
`<`-incomparable. -/
theorem not_trichotomous_trianglePair :
    ¬ Std.Trichotomous ((· < ·) : TrianglePair → TrianglePair → Prop) := by
  intro h
  obtain ⟨x, y, hne, hxy, hyx⟩ := exists_incomparable_trianglePair
  exact hne (h.trichotomous x y hxy hyx)

/-- `(TrianglePair, <)` is not a strict total (linear) order: `(0, 2)` and `(1, 2)` are
distinct and `<`-incomparable. -/
theorem not_total_trianglePair : ¬ IsStrictTotalOrder TrianglePair (· < ·) := by
  intro h
  exact not_trichotomous_trianglePair h.toTrichotomous

/-- The incomparable set of `a = (i, n)` consists of all pairs with second coordinate `n`:
`Inc_<((i, n)) = {(j, n) : j < n}`. -/
theorem incompSet_trianglePair (a : TrianglePair) :
    incompSet ((· < ·) : TrianglePair → TrianglePair → Prop) a =
      {b : TrianglePair | b.snd = a.snd} := by
  ext b
  simp only [mem_incompSet_iff, relIncomp_iff, trianglePair_lt_iff, mem_ofPred_eq]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ Nat.le_antisymm (Nat.not_lt.mp h₂) (Nat.not_lt.mp h₁),
    fun h ↦ h.symm ▸ ⟨Nat.lt_irrefl a.snd, Nat.lt_irrefl a.snd⟩⟩

/-- Explicit bijection between the level set `{b : TrianglePair | b.snd = n}` and `Fin n`. -/
@[expose]
def trianglePairLevelEquivFin (n : ℕ) : ↥({b : TrianglePair | b.snd = n}) ≃ Fin n where
  toFun b := ⟨b.1.fst, lt_of_lt_of_eq b.1.fst_lt_snd (mem_ofPred_eq.mp b.2)⟩
  invFun i := ⟨⟨i.1, n, i.2⟩, rfl⟩
  left_inv b := Subtype.ext (TrianglePair.ext rfl (mem_ofPred_eq.mp b.2).symm)
  right_inv _ := Fin.ext rfl

/-- Definitional unfolding of `trianglePairLevelEquivFin`. -/
theorem trianglePairLevelEquivFin_def (n : ℕ) :
    trianglePairLevelEquivFin n =
      { toFun := fun b ↦ ⟨b.1.fst, lt_of_lt_of_eq b.1.fst_lt_snd (mem_ofPred_eq.mp b.2)⟩
        invFun := fun i ↦ ⟨⟨i.1, n, i.2⟩, rfl⟩
        left_inv := fun b ↦ Subtype.ext (TrianglePair.ext rfl (mem_ofPred_eq.mp b.2).symm)
        right_inv := fun _ ↦ Fin.ext rfl } := by
  rfl

/-- Forward application of `trianglePairLevelEquivFin`. -/
@[simp]
theorem trianglePairLevelEquivFin_apply (n : ℕ) (b : ↥({b : TrianglePair | b.snd = n})) :
    (trianglePairLevelEquivFin n b).1 = b.1.fst := by
  rfl

/-- Inverse application of `trianglePairLevelEquivFin`. -/
@[simp]
theorem trianglePairLevelEquivFin_symm_apply (n : ℕ) (i : Fin n) :
    ((trianglePairLevelEquivFin n).symm i).1 = ⟨i.1, n, i.2⟩ := by
  rfl

/-- Explicit bijection between `incompSet (· < ·) a` and `Fin a.snd`. -/
@[expose]
def incompSetEquivFin (a : TrianglePair) :
    ↥(incompSet ((· < ·) : TrianglePair → TrianglePair → Prop) a) ≃ Fin a.snd where
  toFun b := ⟨b.1.fst, lt_of_lt_of_eq b.1.fst_lt_snd
    (Eq.mp (congrArg (b.1 ∈ ·) (incompSet_trianglePair a)) b.2)⟩
  invFun i := ⟨⟨i.1, a.snd, i.2⟩,
    Eq.mpr (congrArg (⟨i.1, a.snd, i.2⟩ ∈ ·) (incompSet_trianglePair a)) rfl⟩
  left_inv b := Subtype.ext (TrianglePair.ext rfl
    (Eq.mp (congrArg (b.1 ∈ ·) (incompSet_trianglePair a)) b.2).symm)
  right_inv _ := Fin.ext rfl

/-- Definitional unfolding of `incompSetEquivFin`. -/
theorem incompSetEquivFin_def (a : TrianglePair) :
    incompSetEquivFin a =
      { toFun := fun b ↦ ⟨b.1.fst, lt_of_lt_of_eq b.1.fst_lt_snd
          (Eq.mp (congrArg (b.1 ∈ ·) (incompSet_trianglePair a)) b.2)⟩
        invFun := fun i ↦ ⟨⟨i.1, a.snd, i.2⟩,
          Eq.mpr (congrArg (⟨i.1, a.snd, i.2⟩ ∈ ·) (incompSet_trianglePair a)) rfl⟩
        left_inv := fun b ↦ Subtype.ext (TrianglePair.ext rfl
          (Eq.mp (congrArg (b.1 ∈ ·) (incompSet_trianglePair a)) b.2).symm)
        right_inv := fun _ ↦ Fin.ext rfl } := by
  rfl

/-- Forward application of `incompSetEquivFin`. -/
@[simp]
theorem incompSetEquivFin_apply (a : TrianglePair)
    (b : ↥(incompSet ((· < ·) : TrianglePair → TrianglePair → Prop) a)) :
    (incompSetEquivFin a b).1 = b.1.fst := rfl

/-- Inverse application of `incompSetEquivFin`. -/
@[simp]
theorem incompSetEquivFin_symm_apply (a : TrianglePair) (i : Fin a.snd) :
    ((incompSetEquivFin a).symm i).1 = ⟨i.1, a.snd, i.2⟩ := rfl

/-- Every incomparable fiber `incompSet (· < ·) a` is finite. -/
theorem finite_incompSet_trianglePair (a : TrianglePair) :
    (incompSet ((· < ·) : TrianglePair → TrianglePair → Prop) a).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (incompSetEquivFin a).symm)

private lemma finite_setOf_snd_le (n : ℕ) : {b : TrianglePair | b.snd ≤ n}.Finite := by
  have hinj : Function.Injective (fun b : TrianglePair ↦ (b.fst, b.snd)) := fun _ _ h ↦
    TrianglePair.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
  refine ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).finite_toSet.preimage hinj.injOn).subset
    fun b hb ↦ ?_
  simp only [mem_preimage, Finset.mem_coe, Finset.mem_product, Finset.mem_range,
    mem_ofPred_eq] at hb ⊢
  have hlt := b.fst_lt_snd
  omega

end CarrierAndFibers

/-! ### 2. Interpreting `(ℕ, <)` and `Type(ω)` Classification -/

section InterpretsAndTypeOm

/-- The strict order `<` on `TrianglePair` interprets `(ℕ, <)` via the level map
`(i, n) ↦ n - 1`. -/
theorem orderInterprets_nat_trianglePair :
    @OrderInterprets Language.strictOrder TrianglePair
      (strictOrderStructure TrianglePair) (· < ·) ℕ _ := by
  let _ : Language.strictOrder.Structure TrianglePair := strictOrderStructure TrianglePair
  rw [orderInterprets_iff_exists_surjective]
  refine ⟨definableRel₂_lt Set.univ, instIsStrictOrderTrianglePair,
    fun x ↦ x.snd - 1, fun n ↦ ⟨⟨0, n + 1, Nat.zero_lt_succ n⟩, Nat.add_sub_cancel n 1⟩,
    fun x y ↦ ?_⟩
  have hx := x.fst_lt_snd
  have hy := y.fst_lt_snd
  simp only [trianglePair_lt_iff]
  omega

/-- `(TrianglePair, <)` satisfies `InterpretsOmega`. -/
theorem interpretsOmega_trianglePair :
    @InterpretsOmega Language.strictOrder TrianglePair (strictOrderStructure TrianglePair) :=
  ⟨(· < ·), orderInterprets_nat_trianglePair⟩

/-- Every element of `TrianglePair` lies in `lowerPart (· < ·)`. -/
theorem lowerPart_trianglePair :
    lowerPart ((· < ·) : TrianglePair → TrianglePair → Prop) = Set.univ := by
  ext a
  simp only [mem_lowerPart_iff, mem_univ, iff_true]
  refine (finite_setOf_snd_le a.snd).subset fun x hx ↦ ?_
  simp only [mem_compl_iff, mem_ofPred_eq, trianglePair_lt_iff, not_lt] at hx ⊢
  exact hx

/-- `(TrianglePair, <)` is of `Type(ω)`. -/
theorem isTypeOm_trianglePair : IsTypeOm ((· < ·) : TrianglePair → TrianglePair → Prop) := by
  simp only [isTypeOm_iff, lowerPart_trianglePair, compl_univ]
  exact Set.finite_empty

/-- `(TrianglePair, <)` is normalized (`L_<(TrianglePair) = TrianglePair`). -/
theorem isNormalized_trianglePair :
    IsNormalized ((· < ·) : TrianglePair → TrianglePair → Prop) :=
  Or.inl ⟨isTypeOm_trianglePair, lowerPart_trianglePair⟩

end InterpretsAndTypeOm

/-! ### 3. Ehrenfeucht–Fraïssé Proof of Minimality -/

section MinimalityProof

universe u v

private def qDepth {L : Language.{u, v}} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ₁ φ₂ => max (qDepth φ₁) (qDepth φ₂)
  | _, .all φ => qDepth φ + 1

private def triBound : ℕ → ℕ → ℕ
  | 0, m => m
  | r + 1, m => 2 * triBound r (m + 1) + 2

private lemma le_triBound (r m : ℕ) : m ≤ triBound r m := by
  induction r generalizing m with
  | zero => exact le_rfl
  | succ r ih =>
    simp only [triBound]
    have h := ih (m + 1)
    omega

private lemma triBound_mono_left {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (m : ℕ) :
    triBound r₁ m ≤ triBound r₂ m := by
  induction r₂ generalizing r₁ m with
  | zero =>
    obtain rfl : r₁ = 0 := Nat.le_zero.mp h
    exact le_rfl
  | succ r₂ ih =>
    cases r₁ with
    | zero => exact le_triBound (r₂ + 1) m
    | succ r₁ =>
      simp only [triBound]
      have h1 := ih (Nat.succ_le_succ_iff.mp h) (m + 1)
      omega

private def toOpt {α : Type*} {n : ℕ} : α ⊕ Fin (n + 1) → Option (α ⊕ Fin n)
  | Sum.inl a => some (Sum.inl a)
  | Sum.inr i => Fin.lastCases none (fun j ↦ some (Sum.inr j)) i

private lemma sum_elim_snoc_eq {M : Type*} {α : Type*} {n : ℕ}
    (u : α → M) (xs : Fin n → M) (z : M) :
    Sum.elim u (Fin.snoc xs z) = Option.elim' z (Sum.elim u xs) ∘ toOpt := by
  ext (a | i)
  · rfl
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [toOpt]

private def SameTriCfg {α : Type*} (K : ℕ) (u v : α → TrianglePair) : Prop :=
  (∀ i j : α, u i = u j ↔ v i = v j) ∧
  (∀ i j : α, u i < u j ↔ v i < v j) ∧
  (∀ i : α, min K (u i).snd = min K (v i).snd) ∧
  (∀ i j : α, (u i).snd ≤ (u j).snd →
    min K ((u j).snd - (u i).snd) = min K ((v j).snd - (v i).snd))

private lemma SameTriCfg.mono {α : Type*} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {u v : α → TrianglePair}
    (h : SameTriCfg K₂ u v) : SameTriCfg K₁ u v := by
  refine ⟨h.1, h.2.1, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hi := h.2.2.1 i
    omega
  · have hij' := h.2.2.2 i j hij
    omega

private lemma SameTriCfg.symm {α : Type*} {K : ℕ} {u v : α → TrianglePair}
    (h : SameTriCfg K u v) : SameTriCfg K v u := by
  refine ⟨fun i j ↦ (h.1 i j).symm, fun i j ↦ (h.2.1 i j).symm,
    fun i ↦ (h.2.2.1 i).symm, fun i j hv ↦ ?_⟩
  have hu : (u i).snd ≤ (u j).snd := by
    by_contra hlt
    simp only [not_le] at hlt
    have hvlt : v j < v i := (h.2.1 j i).mp hlt
    simp only [trianglePair_lt_iff] at hvlt
    omega
  exact (h.2.2.2 i j hu).symm

private lemma SameTriCfg.comp {α β : Type*} {K : ℕ} {u v : α → TrianglePair}
    (h : SameTriCfg K u v) (f : β → α) : SameTriCfg K (u ∘ f) (v ∘ f) :=
  ⟨fun i j ↦ h.1 (f i) (f j), fun i j ↦ h.2.1 (f i) (f j),
    fun i ↦ h.2.2.1 (f i), fun i j hij ↦ h.2.2.2 (f i) (f j) hij⟩

private lemma min_add_min {K a b a' b' : ℕ}
    (ha : min K a = min K a') (hb : min K b = min K b') :
    min K (a + b) = min K (a' + b') := by
  omega

private lemma exists_between_min_eq {K a b x₀ y₀ : ℕ}
    (hx₀ : 1 ≤ x₀) (hy₀ : 1 ≤ y₀)
    (hmin : min (2 * K + 2) (x₀ + y₀) = min (2 * K + 2) (b - a))
    (hab : a < b) :
    ∃ c : ℕ, a < c ∧ c < b ∧ min K (c - a) = min K x₀ ∧ min K (b - c) = min K y₀ := by
  by_cases hx : x₀ ≤ K
  · refine ⟨a + x₀, by omega, by omega, by simp, ?_⟩
    by_cases hsum : x₀ + y₀ < 2 * K + 2 <;> omega
  · by_cases hy : y₀ ≤ K
    · refine ⟨b - y₀, ?_, by omega, ?_, ?_⟩
      · by_cases hsum : x₀ + y₀ < 2 * K + 2 <;> omega
      · by_cases hsum : x₀ + y₀ < 2 * K + 2 <;> omega
      · by_cases hsum : x₀ + y₀ < 2 * K + 2 <;> omega
    · refine ⟨a + (K + 1), by omega, by omega, by omega, by omega⟩

private lemma sameTriCfg_option_of_level {β : Type*} {K : ℕ} {u v : β → TrianglePair}
    (huv : SameTriCfg (2 * K + 2) u v) {a b : TrianglePair}
    (hneq : ∀ i : β, a ≠ u i ↔ b ≠ v i)
    (hltL : ∀ i : β, (u i).snd < a.snd ↔ (v i).snd < b.snd)
    (hltR : ∀ i : β, a.snd < (u i).snd ↔ b.snd < (v i).snd)
    (hmin0 : min K a.snd = min K b.snd)
    (hminL : ∀ i : β, (u i).snd ≤ a.snd →
      min K (a.snd - (u i).snd) = min K (b.snd - (v i).snd))
    (hminR : ∀ i : β, a.snd ≤ (u i).snd →
      min K ((u i).snd - a.snd) = min K ((v i).snd - b.snd)) :
    SameTriCfg K (Option.elim' a u) (Option.elim' b v) := by
  have huvK := huv.mono (by omega : K ≤ 2 * K + 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · simp only [Option.elim']
    · simpa [Option.elim'] using not_iff_not.mp (hneq j)
    · simpa [Option.elim', eq_comm] using not_iff_not.mp (hneq i)
    · exact huvK.1 i j
  · rintro (i | i) (j | j)
    · simp only [Option.elim', trianglePair_lt_iff, lt_irrefl]
    · exact hltR j
    · exact hltL i
    · exact huvK.2.1 i j
  · rintro (i | i)
    · exact hmin0
    · exact huvK.2.2.1 i
  · rintro (i | i) (j | j) hle
    · simp [Option.elim']
    · exact hminR j hle
    · exact hminL i hle
    · exact huvK.2.2.2 i j hle

private lemma sameTriCfg_extend {β : Type*} [Fintype β] {K : ℕ}
    (hK : Fintype.card β + 1 ≤ K) {u v : β → TrianglePair}
    (huv : SameTriCfg (2 * K + 2) u v) (a : TrianglePair) :
    ∃ b : TrianglePair, SameTriCfg K (Option.elim' a u) (Option.elim' b v) := by
  classical
  by_cases hhit : ∃ i : β, a = u i
  · obtain ⟨i, rfl⟩ := hhit
    refine ⟨v i, sameTriCfg_option_of_level huv (fun j ↦ not_congr (huv.1 i j))
      (fun j ↦ huv.2.1 j i) (fun j ↦ huv.2.1 i j) ?_ ?_ ?_⟩
    · have hi := huv.2.2.1 i; omega
    · intro j hj; have h := huv.2.2.2 j i hj; omega
    · intro j hj; have h := huv.2.2.2 i j hj; omega
  · push Not at hhit
    by_cases hsameSnd : ∃ i₀ : β, a.snd = (u i₀).snd
    · obtain ⟨i₀, ha_eq⟩ := hsameSnd
      have hsnd_iff : ∀ j : β, (u j).snd = (u i₀).snd ↔ (v j).snd = (v i₀).snd := fun j ↦ by
        have h1 := huv.2.1 j i₀
        have h2 := huv.2.1 i₀ j
        simp only [trianglePair_lt_iff] at h1 h2
        omega
      have hex_f0 : ∃ f₀ : ℕ,
          f₀ < (v i₀).snd ∧ ∀ j : β, (v j).snd = (v i₀).snd → f₀ ≠ (v j).fst := by
        by_cases hsmall : (u i₀).snd < 2 * K + 2
        · have hvi0 : (v i₀).snd = (u i₀).snd := by
            have := huv.2.2.1 i₀; omega
          let S : Finset β := Finset.univ.filter fun j ↦ (u j).snd = (u i₀).snd
          let img_u : Finset ℕ := S.image fun j ↦ (u j).fst
          let img_v : Finset ℕ := S.image fun j ↦ (v j).fst
          have himg_u_sub : img_u ⊆ Finset.range (u i₀).snd := fun k hk ↦ by
            obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hk
            have hj := (Finset.mem_filter.mp hjS).2
            exact Finset.mem_range.mpr (hj ▸ (u j).fst_lt_snd)
          have ha_nmem : a.fst ∉ img_u := fun hmem ↦ by
            obtain ⟨j, hjS, hjfst⟩ := Finset.mem_image.mp hmem
            have hjsnd := (Finset.mem_filter.mp hjS).2
            exact hhit j (TrianglePair.ext hjfst.symm (ha_eq.trans hjsnd.symm))
          have hcard_u : img_u.card < (u i₀).snd := by
            rw [← Finset.card_range (u i₀).snd]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨himg_u_sub, fun heq ↦
                ha_nmem (heq ▸ Finset.mem_range.mpr (ha_eq ▸ a.fst_lt_snd))⟩)
          let φ : ℕ → ℕ := fun x ↦
            if h : ∃ j ∈ S, (v j).fst = x then (u h.choose).fst else 0
          have hcard_vu : img_v.card ≤ img_u.card := by
            refine Finset.card_le_card_of_injOn φ (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
            · obtain ⟨j, hjS, hxj⟩ := Finset.mem_image.mp hx
              have hex : ∃ j ∈ S, (v j).fst = x := ⟨j, hjS, hxj⟩
              dsimp only [φ]
              rw [dite_eq_left hex]
              exact Finset.mem_image_of_mem _ hex.choose_spec.1
            · obtain ⟨j₁, hj₁S, hxj₁⟩ := Finset.mem_image.mp hx
              obtain ⟨j₂, hj₂S, hyj₂⟩ := Finset.mem_image.mp hy
              have hex₁ : ∃ j ∈ S, (v j).fst = x := ⟨j₁, hj₁S, hxj₁⟩
              have hex₂ : ∃ j ∈ S, (v j).fst = y := ⟨j₂, hj₂S, hyj₂⟩
              dsimp only [φ] at hxy
              rw [dite_eq_left hex₁, dite_eq_left hex₂] at hxy
              have hS₁ := (Finset.mem_filter.mp hex₁.choose_spec.1).2
              have hS₂ := (Finset.mem_filter.mp hex₂.choose_spec.1).2
              have hueq : u hex₁.choose = u hex₂.choose :=
                TrianglePair.ext hxy (hS₁.trans hS₂.symm)
              have hveq : v hex₁.choose = v hex₂.choose := (huv.1 _ _).mp hueq
              calc
                x = (v hex₁.choose).fst := hex₁.choose_spec.2.symm
                _ = (v hex₂.choose).fst := congrArg TrianglePair.fst hveq
                _ = y := hex₂.choose_spec.2
          have hns : ¬ Finset.range (v i₀).snd ⊆ img_v := fun hsub ↦ by
            have hle := Finset.card_le_card hsub
            rw [Finset.card_range, hvi0] at hle
            omega
          obtain ⟨f₀, hf₀r, hf₀n⟩ := Finset.not_subset.mp hns
          refine ⟨f₀, Finset.mem_range.mp hf₀r, fun j hj heq ↦ hf₀n ?_⟩
          exact Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsnd_iff j).mpr hj⟩, heq.symm⟩
        · have hvi0 : 2 * K + 2 ≤ (v i₀).snd := by
            have := huv.2.2.1 i₀; omega
          let img_v : Finset ℕ := Finset.univ.image fun j ↦ (v j).fst
          have hcard_v : img_v.card < (v i₀).snd := by
            have hle : img_v.card ≤ Fintype.card β :=
              Finset.card_image_le.trans_eq Finset.card_univ
            omega
          have hns : ¬ Finset.range (v i₀).snd ⊆ img_v := fun hsub ↦ by
            have hle := Finset.card_le_card hsub
            rw [Finset.card_range] at hle
            omega
          obtain ⟨f₀, hf₀r, hf₀n⟩ := Finset.not_subset.mp hns
          exact ⟨f₀, Finset.mem_range.mp hf₀r, fun j _ heq ↦
            hf₀n (Finset.mem_image_of_mem _ (Finset.mem_univ j) |> fun h ↦ heq ▸ h)⟩
      obtain ⟨f₀, hf₀_lt, hf₀_ne⟩ := hex_f0
      let b : TrianglePair := ⟨f₀, (v i₀).snd, hf₀_lt⟩
      refine ⟨b, sameTriCfg_option_of_level huv ?_ ?_ ?_ ?_ ?_ ?_⟩
      · intro j
        refine ⟨fun _ heq ↦ ?_, fun _ heq ↦ hhit j heq⟩
        exact hf₀_ne j (congrArg TrianglePair.snd heq).symm (congrArg TrianglePair.fst heq)
      · intro j
        simpa only [trianglePair_lt_iff, ha_eq] using huv.2.1 j i₀
      · intro j
        simpa only [trianglePair_lt_iff, ha_eq] using huv.2.1 i₀ j
      · have := huv.2.2.1 i₀; simp only [b, ha_eq]; omega
      · intro j hj
        have h := huv.2.2.2 j i₀ (ha_eq ▸ hj)
        simp only [b, ha_eq]; omega
      · intro j hj
        have h := huv.2.2.2 i₀ j (ha_eq ▸ hj)
        simp only [b, ha_eq]; omega
    · push Not at hsameSnd
      let S_L : Finset β := Finset.univ.filter fun i ↦ (u i).snd < a.snd
      let S_R : Finset β := Finset.univ.filter fun j ↦ a.snd < (u j).snd
      have hpart : ∀ i : β, i ∈ S_L ∨ i ∈ S_R := fun i ↦ by
        simp only [S_L, S_R, Finset.mem_filter, Finset.mem_univ, true_and]
        have hne := hsameSnd i
        omega
      have hex_n' : ∃ n' : ℕ, 1 ≤ n' ∧
          (∀ i ∈ S_L, (v i).snd < n' ∧ min K (a.snd - (u i).snd) = min K (n' - (v i).snd)) ∧
          (∀ j ∈ S_R, n' < (v j).snd ∧ min K ((u j).snd - a.snd) = min K ((v j).snd - n')) ∧
          min K a.snd = min K n' := by
        by_cases hL : S_L.Nonempty
        · obtain ⟨i_L, hi_L_mem, hi_L_max⟩ := S_L.exists_max_image (fun i ↦ (u i).snd) hL
          have hi_L_lt : (u i_L).snd < a.snd := (Finset.mem_filter.mp hi_L_mem).2
          by_cases hR : S_R.Nonempty
          · obtain ⟨i_R, hi_R_mem, hi_R_min⟩ := S_R.exists_min_image (fun j ↦ (u j).snd) hR
            have hi_R_gt : a.snd < (u i_R).snd := (Finset.mem_filter.mp hi_R_mem).2
            have hv_LR : (v i_L).snd < (v i_R).snd :=
              (huv.2.1 i_L i_R).mp (hi_L_lt.trans hi_R_gt)
            have hdiff := huv.2.2.2 i_L i_R (hi_L_lt.trans hi_R_gt).le
            have hsum_eq : (a.snd - (u i_L).snd) + ((u i_R).snd - a.snd) =
                (u i_R).snd - (u i_L).snd := by omega
            obtain ⟨n', hn'L, hn'R, hminL, hminR⟩ := exists_between_min_eq
              (by omega : 1 ≤ a.snd - (u i_L).snd) (by omega : 1 ≤ (u i_R).snd - a.snd)
              (hsum_eq ▸ hdiff) hv_LR
            have hv_iL : 1 ≤ (v i_L).snd := by have := (v i_L).fst_lt_snd; omega
            refine ⟨n', by omega, fun i hi ↦ ?_, fun j hj ↦ ?_, ?_⟩
            · have hi_le : (u i).snd ≤ (u i_L).snd := hi_L_max i hi
              have hv_i : (v i).snd ≤ (v i_L).snd := by
                by_contra hgt
                have hv_gt : v i_L < v i := Nat.lt_of_not_ge hgt
                have hu_gt : u i_L < u i := (huv.2.1 i_L i).mpr hv_gt
                simp only [trianglePair_lt_iff] at hu_gt
                omega
              have hdiff_i := huv.2.2.2 i i_L hi_le
              have hmin_i := min_add_min (by omega : min K ((u i_L).snd - (u i).snd) =
                min K ((v i_L).snd - (v i).snd)) hminL.symm
              refine ⟨by omega, ?_⟩
              have h1 : (u i_L).snd - (u i).snd + (a.snd - (u i_L).snd) =
                  a.snd - (u i).snd := by
                have := (Finset.mem_filter.mp hi).2; omega
              have h2 : (v i_L).snd - (v i).snd + (n' - (v i_L).snd) =
                  n' - (v i).snd := by
                omega
              omega
            · have hj_ge : (u i_R).snd ≤ (u j).snd := hi_R_min j hj
              have hv_j : (v i_R).snd ≤ (v j).snd := by
                by_contra hgt
                have hv_gt : v j < v i_R := Nat.lt_of_not_ge hgt
                have hu_gt : u j < u i_R := (huv.2.1 j i_R).mpr hv_gt
                simp only [trianglePair_lt_iff] at hu_gt
                omega
              have hdiff_j := huv.2.2.2 i_R j hj_ge
              have hmin_j := min_add_min hminR.symm
                (by omega : min K ((u j).snd - (u i_R).snd) = min K ((v j).snd - (v i_R).snd))
              refine ⟨by omega, ?_⟩
              have h1 : (u i_R).snd - a.snd + ((u j).snd - (u i_R).snd) =
                  (u j).snd - a.snd := by
                have := (Finset.mem_filter.mp hj).2; omega
              have h2 : (v i_R).snd - n' + ((v j).snd - (v i_R).snd) =
                  (v j).snd - n' := by
                omega
              omega
            · have h0 := min_add_min (by have := huv.2.2.1 i_L; omega :
                min K (u i_L).snd = min K (v i_L).snd) hminL.symm
              have h1 : (u i_L).snd + (a.snd - (u i_L).snd) = a.snd := by omega
              have h2 : (v i_L).snd + (n' - (v i_L).snd) = n' := by omega
              omega
          · refine ⟨(v i_L).snd + (a.snd - (u i_L).snd), by have := (v i_L).fst_lt_snd; omega,
              fun i hi ↦ ?_, fun j hj ↦ (hR ⟨j, hj⟩).elim, ?_⟩
            · have hi_le : (u i).snd ≤ (u i_L).snd := hi_L_max i hi
              have hv_i : (v i).snd ≤ (v i_L).snd := by
                by_contra hgt
                have hu_gt : u i_L < u i := (huv.2.1 i_L i).mpr (Nat.lt_of_not_ge hgt)
                simp only [trianglePair_lt_iff] at hu_gt
                omega
              have hdiff_i := huv.2.2.2 i i_L hi_le
              have hminL : min K (a.snd - (u i_L).snd) =
                  min K ((v i_L).snd + (a.snd - (u i_L).snd) - (v i_L).snd) := by simp
              have hmin_i := min_add_min (by omega : min K ((u i_L).snd - (u i).snd) =
                min K ((v i_L).snd - (v i).snd)) hminL
              refine ⟨by omega, ?_⟩
              have := (Finset.mem_filter.mp hi).2
              omega
            · have h0 := min_add_min (by have := huv.2.2.1 i_L; omega :
                min K (u i_L).snd = min K (v i_L).snd) (rfl : min K (a.snd - (u i_L).snd) =
                  min K (a.snd - (u i_L).snd))
              have h1 : (u i_L).snd + (a.snd - (u i_L).snd) = a.snd := by omega
              omega
        · by_cases hR : S_R.Nonempty
          · obtain ⟨i_R, hi_R_mem, hi_R_min⟩ := S_R.exists_min_image (fun j ↦ (u j).snd) hR
            have hi_R_gt : a.snd < (u i_R).snd := (Finset.mem_filter.mp hi_R_mem).2
            have ha_pos : 1 ≤ a.snd := by have := a.fst_lt_snd; omega
            have hv_pos : 0 < (v i_R).snd := by have := (v i_R).fst_lt_snd; omega
            have h0 := huv.2.2.1 i_R
            have hsum_eq : a.snd + ((u i_R).snd - a.snd) = (u i_R).snd := by omega
            obtain ⟨n', hn'0, hn'R, hmin0, hminR⟩ := exists_between_min_eq ha_pos
              (by omega : 1 ≤ (u i_R).snd - a.snd) (by simpa [hsum_eq] using h0) hv_pos
            refine ⟨n', hn'0, fun i hi ↦ (hL ⟨i, hi⟩).elim, fun j hj ↦ ?_, ?_⟩
            · have hj_ge : (u i_R).snd ≤ (u j).snd := hi_R_min j hj
              have hv_j : (v i_R).snd ≤ (v j).snd := by
                by_contra hgt
                have hu_gt : u j < u i_R := (huv.2.1 j i_R).mpr (Nat.lt_of_not_ge hgt)
                simp only [trianglePair_lt_iff] at hu_gt
                omega
              have hdiff_j := huv.2.2.2 i_R j hj_ge
              have hmin_j := min_add_min hminR.symm
                (by omega : min K ((u j).snd - (u i_R).snd) = min K ((v j).snd - (v i_R).snd))
              refine ⟨by omega, ?_⟩
              have := (Finset.mem_filter.mp hj).2
              omega
            · simpa using hmin0.symm
          · exact ⟨a.snd, by have := a.fst_lt_snd; omega, fun i hi ↦ (hL ⟨i, hi⟩).elim,
              fun j hj ↦ (hR ⟨j, hj⟩).elim, rfl⟩
      obtain ⟨n', hn'_pos, hn'L, hn'R, hmin0⟩ := hex_n'
      let b : TrianglePair := ⟨0, n', hn'_pos⟩
      refine ⟨b, sameTriCfg_option_of_level huv ?_ ?_ ?_ hmin0 ?_ ?_⟩
      · intro i
        refine ⟨fun _ heq ↦ ?_, fun _ heq ↦ hhit i heq⟩
        rcases hpart i with hi | hi
        · have := (hn'L i hi).1
          have heq' := congrArg TrianglePair.snd heq
          dsimp only [b] at heq'
          omega
        · have := (hn'R i hi).1
          have heq' := congrArg TrianglePair.snd heq
          dsimp only [b] at heq'
          omega
      · intro i
        rcases hpart i with hi | hi
        · have hL1 : (u i).snd < a.snd := (Finset.mem_filter.mp hi).2
          have hL2 : (v i).snd < b.snd := (hn'L i hi).1
          exact iff_of_true hL1 hL2
        · have hR1 : ¬ (u i).snd < a.snd := by
            have := (Finset.mem_filter.mp hi).2; omega
          have hR2 : ¬ (v i).snd < b.snd := by
            have := (hn'R i hi).1; dsimp only [b]; omega
          exact iff_of_false hR1 hR2
      · intro i
        rcases hpart i with hi | hi
        · have hL1 : ¬ a.snd < (u i).snd := by
            have := (Finset.mem_filter.mp hi).2; omega
          have hL2 : ¬ b.snd < (v i).snd := by
            have := (hn'L i hi).1; dsimp only [b]; omega
          exact iff_of_false hL1 hL2
        · have hR1 : a.snd < (u i).snd := (Finset.mem_filter.mp hi).2
          have hR2 : b.snd < (v i).snd := (hn'R i hi).1
          exact iff_of_true hR1 hR2
      · intro i hi_le
        rcases hpart i with hi | hi
        · exact (hn'L i hi).2
        · have := (Finset.mem_filter.mp hi).2; omega
      · intro j hj_le
        rcases hpart j with hj | hj
        · have := (Finset.mem_filter.mp hj).2; omega
        · exact (hn'R j hj).2

private lemma realize_boundedFormula_iff_of_sameTriCfg {α : Type*} [Fintype α] :
    ∀ {n : ℕ} (φ : Language.strictOrder.BoundedFormula α n)
      (u v : α → TrianglePair) (xs ys : Fin n → TrianglePair),
      SameTriCfg (triBound (qDepth φ) (Fintype.card α + n)) (Sum.elim u xs) (Sum.elim v ys) →
      (@BoundedFormula.Realize Language.strictOrder TrianglePair
          (strictOrderStructure TrianglePair) α n φ u xs ↔
        @BoundedFormula.Realize Language.strictOrder TrianglePair
          (strictOrderStructure TrianglePair) α n φ v ys)
  | _, .falsum, _, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, u, v, xs, ys, hcfg => by
    let _ : Language.strictOrder.Structure TrianglePair := strictOrderStructure TrianglePair
    change t₁.realize (Sum.elim u xs) = t₂.realize (Sum.elim u xs) ↔
      t₁.realize (Sum.elim v ys) = t₂.realize (Sum.elim v ys)
    rw [← strictOrder.Term.var_toVar t₁, ← strictOrder.Term.var_toVar t₂]
    exact hcfg.1 (strictOrder.Term.toVar t₁) (strictOrder.Term.toVar t₂)
  | _, .rel R ts, u, v, xs, ys, hcfg => by
    let _ : Language.strictOrder.Structure TrianglePair := strictOrderStructure TrianglePair
    cases R
    change RelMap (ltSymb : Language.strictOrder.Relations 2)
        (fun i ↦ (ts i).realize (Sum.elim u xs)) ↔
      RelMap (ltSymb : Language.strictOrder.Relations 2)
        (fun i ↦ (ts i).realize (Sum.elim v ys))
    simp only [relMap_ltSymb]
    rw [← strictOrder.Term.var_toVar (ts 0), ← strictOrder.Term.var_toVar (ts 1)]
    exact hcfg.2.1 (strictOrder.Term.toVar (ts 0)) (strictOrder.Term.toVar (ts 1))
  | _, .imp φ₁ φ₂, u, v, xs, ys, hcfg => by
    have h₁ := realize_boundedFormula_iff_of_sameTriCfg φ₁ u v xs ys
      (hcfg.mono (triBound_mono_left (le_max_left _ _) _))
    have h₂ := realize_boundedFormula_iff_of_sameTriCfg φ₂ u v xs ys
      (hcfg.mono (triBound_mono_left (le_max_right _ _) _))
    exact imp_congr h₁ h₂
  | n, .all φ, u, v, xs, ys, hcfg => by
    let _ : Language.strictOrder.Structure TrianglePair := strictOrderStructure TrianglePair
    change (∀ z : TrianglePair, φ.Realize u (Fin.snoc xs z)) ↔
      (∀ w : TrianglePair, φ.Realize v (Fin.snoc ys w))
    have hK : Fintype.card (α ⊕ Fin n) + 1 ≤
        triBound (qDepth φ) (Fintype.card α + (n + 1)) := by
      have h1 := le_triBound (qDepth φ) (Fintype.card α + (n + 1))
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
    have hcfg' : SameTriCfg (2 * triBound (qDepth φ) (Fintype.card α + (n + 1)) + 2)
        (Sum.elim u xs) (Sum.elim v ys) := by
      simpa only [qDepth, triBound, Nat.add_assoc] using hcfg
    constructor
    · intro h w
      obtain ⟨z, hz⟩ := sameTriCfg_extend hK hcfg'.symm w
      have hzw := hz.symm.comp toOpt
      rw [← sum_elim_snoc_eq u xs z, ← sum_elim_snoc_eq v ys w] at hzw
      exact (realize_boundedFormula_iff_of_sameTriCfg φ u v (Fin.snoc xs z)
        (Fin.snoc ys w) hzw).mp (h z)
    · intro h z
      obtain ⟨w, hw⟩ := sameTriCfg_extend hK hcfg' z
      have hzw := hw.comp toOpt
      rw [← sum_elim_snoc_eq u xs z, ← sum_elim_snoc_eq v ys w] at hzw
      exact (realize_boundedFormula_iff_of_sameTriCfg φ u v (Fin.snoc xs z)
        (Fin.snoc ys w) hzw).mpr (h w)

/-- `(TrianglePair, <)` is a minimal first-order structure in `Language.strictOrder`. -/
theorem isMinimal_trianglePair :
    @Language.IsMinimal Language.strictOrder TrianglePair (strictOrderStructure TrianglePair) := by
  let _ : Language.strictOrder.Structure TrianglePair := strictOrderStructure TrianglePair
  refine ⟨instInfiniteTrianglePair, fun D hD ↦ ?_⟩
  obtain ⟨A₀, -, hD₀⟩ := Set.definable_iff_finitely_definable.mp hD
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hD₀
  let K : ℕ := triBound (qDepth φ) (Fintype.card (↥(A₀ : Set TrianglePair) ⊕ Fin 1) + 0)
  let M_max : ℕ := A₀.sup TrianglePair.snd + K
  have hequiv : ∀ x y : TrianglePair, M_max < x.snd → M_max < y.snd → (x ∈ D ↔ y ∈ D) := by
    intro x y hx hy
    have hmem : ∀ z : TrianglePair, z ∈ D ↔ BoundedFormula.Realize φ
        (Sum.elim (Subtype.val : ↥(A₀ : Set TrianglePair) → TrianglePair) ![z]) default :=
      fun z ↦ by
        have hv := (congr_arg (![z] ∈ ·) hφ).to_iff
        simpa only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Formula.Realize] using hv
    rw [hmem x, hmem y]
    refine realize_boundedFormula_iff_of_sameTriCfg φ _ _ default default ?_
    have hsup : ∀ a : ↥(A₀ : Set TrianglePair), a.1.snd ≤ A₀.sup TrianglePair.snd := fun a ↦
      Finset.le_sup (f := TrianglePair.snd) a.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ((a | i) | i0) ((b | j) | j0)
      · exact Iff.rfl
      · obtain rfl : j = 0 := Fin.eq_zero j
        have ha := hsup a
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
        exact iff_of_false (fun h ↦ by have := congrArg TrianglePair.snd h; omega)
          (fun h ↦ by have := congrArg TrianglePair.snd h; omega)
      · exact Fin.elim0 j0
      · obtain rfl : i = 0 := Fin.eq_zero i
        have hb := hsup b
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
        exact iff_of_false (fun h ↦ by have := congrArg TrianglePair.snd h; omega)
          (fun h ↦ by have := congrArg TrianglePair.snd h; omega)
      · obtain rfl : i = 0 := Fin.eq_zero i
        obtain rfl : j = 0 := Fin.eq_zero j
        exact iff_of_true rfl rfl
      · exact Fin.elim0 j0
      · exact Fin.elim0 i0
      · exact Fin.elim0 i0
      · exact Fin.elim0 i0
    · rintro ((a | i) | i0) ((b | j) | j0)
      · exact Iff.rfl
      · obtain rfl : j = 0 := Fin.eq_zero j
        have ha := hsup a
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, trianglePair_lt_iff]
        exact iff_of_true (by omega) (by omega)
      · exact Fin.elim0 j0
      · obtain rfl : i = 0 := Fin.eq_zero i
        have hb := hsup b
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, trianglePair_lt_iff]
        exact iff_of_false (by omega) (by omega)
      · obtain rfl : i = 0 := Fin.eq_zero i
        obtain rfl : j = 0 := Fin.eq_zero j
        exact iff_of_false (irrefl _) (irrefl _)
      · exact Fin.elim0 j0
      · exact Fin.elim0 i0
      · exact Fin.elim0 i0
      · exact Fin.elim0 i0
    · rintro ((a | i) | i0)
      · rfl
      · obtain rfl : i = 0 := Fin.eq_zero i
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]; omega
      · exact Fin.elim0 i0
    · rintro ((a | i) | i0) ((b | j) | j0) hle
      · rfl
      · obtain rfl : j = 0 := Fin.eq_zero j
        have ha := hsup a
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero] at hle ⊢
        omega
      · exact Fin.elim0 j0
      · obtain rfl : i = 0 := Fin.eq_zero i
        have hb := hsup b
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero] at hle
        omega
      · obtain rfl : i = 0 := Fin.eq_zero i
        obtain rfl : j = 0 := Fin.eq_zero j
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Nat.sub_self]
      · exact Fin.elim0 j0
      · exact Fin.elim0 i0
      · exact Fin.elim0 i0
      · exact Fin.elim0 i0
  let x₀ : TrianglePair := ⟨0, M_max + 1, Nat.zero_lt_succ M_max⟩
  have hx₀ : M_max < x₀.snd := Nat.lt_succ_self M_max
  by_cases hD0 : x₀ ∈ D
  · right
    refine (finite_setOf_snd_le M_max).subset fun y hy ↦ ?_
    simp only [mem_compl_iff, mem_ofPred_eq] at hy ⊢
    by_contra hgt
    exact hy ((hequiv x₀ y hx₀ (Nat.lt_of_not_ge hgt)).mp hD0)
  · left
    refine (finite_setOf_snd_le M_max).subset fun y hy ↦ ?_
    simp only [mem_ofPred_eq]
    by_contra hgt
    exact hD0 ((hequiv x₀ y hx₀ (Nat.lt_of_not_ge hgt)).mpr hy)

end MinimalityProof

end Papers.arxiv_2609_36313
