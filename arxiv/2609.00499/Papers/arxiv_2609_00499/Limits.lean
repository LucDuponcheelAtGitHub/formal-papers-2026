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

public import Papers.arxiv_2609_00499.FPC
public import Papers.arxiv_2609_00499.SchreierSims
public import Papers.arxiv_2609_00499.PermEncoding

import Mathlib.Tactic.FinCases

/-!
# Undefinability of Canonical Generating Sets (`sec:limits`)

Formalizes Section 3 (`limits.tex:1-156`) of Anatole Dahan, *Subgroup Accessibility in Group
Order Logic* (`arXiv:2609.00499`):

## Source correspondence

- `limits.tex:12-24` (`lem:canonical_generating_set`):
  `lem_canonical_generating_set_strict_lt_false`, `lem_canonical_generating_set_nonvacuous`.
- `limits.tex:29-56` (`lem:symmetric_generators_limit`):
  `IsKnnGraph`, `IsCanonicalPermSet`, `lem_symmetric_generators_limit_lower`,
  `lem_symmetric_generators_limit_no_logic`, `lem_symmetric_generators_limit`.
- `limits.tex:76-156` (`thm:strong_limit`):
  `colourGraphSig`, `AnStruct`, `StrongLimitClass`, `strongLimitG`, `strongLimitH`,
  `strongLimitGFormula`, `strongLimitAccessFormula`, `strongLimit_witnessesAccessibility`,
  `strongLimit_canonical_lower_bound`, `thm_strong_limit`, `strongLimit_no_logic`.
-/

public section
namespace Papers.arxiv_2609_00499
open Turing.MultiTapeTM
universe u u' s

/-! ### Single-Element Tuple Equivalences and Permutation Transport -/

private lemma fin_one_eq_zero (i : Fin ([VarSort.elem].length)) : i = ⟨0, Nat.succ_pos _⟩ :=
  Fin.ext (Nat.lt_one_iff.mp i.isLt)

/-- Canonical equivalence between `Tuple A [.elem]` and `A`. -/
def elemTupleEquiv (A : Type u) [Fintype A] : Tuple A [.elem] ≃ A where
  toFun x := x ⟨0, Nat.succ_pos _⟩
  invFun a | ⟨0, _⟩ => a
  left_inv x := by ext i; rw [fin_one_eq_zero i]
  right_inv _ := rfl
@[simp] lemma elemTupleEquiv_apply {A : Type u} [Fintype A] (x : Tuple A [.elem]) :
    elemTupleEquiv A x = x ⟨0, Nat.succ_pos _⟩ := by rfl
@[simp] lemma elemTupleEquiv_symm_apply {A : Type u} [Fintype A] (a : A) :
    (elemTupleEquiv A).symm a 0 = a := by rfl
lemma mapTuple_elemTupleEquiv {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    (f : A ≃ B) (x : Tuple A [.elem]) :
    elemTupleEquiv B (mapTuple f x) = f (elemTupleEquiv A x) := by rfl
lemma mapTuple_elemTupleEquiv_symm {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    (f : A ≃ B) (a : A) :
    mapTuple f ((elemTupleEquiv A).symm a) = (elemTupleEquiv B).symm (f a) := by
  ext i; rw [fin_one_eq_zero i]; rfl

private lemma mapTuple_elem_symm {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    (f : A ≃ B) (y : Tuple B [.elem]) : (mapTuple f).symm y = mapTuple f.symm y := by
  ext i; rw [fin_one_eq_zero i]; rfl
private lemma mapTuple_pair {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    (f : A ≃ B) (x y : A) :
    mapTuple f ((tupleReplicateElemEquiv A 2).symm ![x, y]) =
      (tupleReplicateElemEquiv B 2).symm ![f x, f y] := by
  rw [mapTuple_tupleReplicateElemEquiv_symm]; congr 1; funext j; fin_cases j <;> rfl

/-- Group isomorphism `Equiv.Perm A ≃* Equiv.Perm (Tuple A [.elem])` induced by
`mapTupleHom [.elem] A`. -/
def permElemTupleIso (A : Type u) [Fintype A] :
    Equiv.Perm A ≃* Equiv.Perm (Tuple A [.elem]) where
  toFun := mapTupleHom [.elem] A
  invFun := Equiv.permCongr (elemTupleEquiv A)
  left_inv τ := Equiv.ext fun a ↦ by
    change elemTupleEquiv A (mapTuple τ ((elemTupleEquiv A).symm a)) = τ a
    rw [mapTuple_elemTupleEquiv, Equiv.apply_symm_apply]
  right_inv σ := Equiv.ext fun x ↦ (elemTupleEquiv A).injective (by
    change elemTupleEquiv A (mapTuple (Equiv.permCongr (elemTupleEquiv A) σ) x) = _
    rw [mapTuple_elemTupleEquiv, Equiv.permCongr_apply, (elemTupleEquiv A).symm_apply_apply])
  map_mul' := (mapTupleHom [.elem] A).map_mul
@[simp] lemma permElemTupleIso_apply {A : Type u} [Fintype A] (τ : Equiv.Perm A) :
    permElemTupleIso A τ = mapTupleHom [.elem] A τ := by rfl

private abbrev elemCons {A : Type u} [Fintype A] {Γ : List VarSort}
    (a : A) (v : Tuple A Γ) : Tuple A (.elem :: Γ) := consTuple (s := .elem) a v
private noncomputable def evalElem {sig : TypedRelSig.{0}} {A : Type u} [Fintype A]
    [TypedStructure sig A] {Δ Γ} (I : PredAssign A Δ)
    (t : FPOrdTerm sig Δ Γ .elem) (v : Tuple A Γ) : A := evalTerm A I t v
private lemma consTuple_at_zero {A : Type u} [Fintype A] {s : VarSort} {Γ : List VarSort}
    (a : SortVal A s) (v : Tuple A Γ) (h : 0 < (s :: Γ).length) : consTuple a v ⟨0, h⟩ = a := rfl
private lemma consTuple_at_succ {A : Type u} [Fintype A] {s : VarSort} {Γ : List VarSort}
    (a : SortVal A s) (v : Tuple A Γ) (k : ℕ) (h : k + 1 < (s :: Γ).length) :
    consTuple a v ⟨k + 1, h⟩ = v ⟨k, Nat.lt_of_succ_lt_succ h⟩ := rfl
private lemma predAssign_cons_at_zero {A : Type u} [Fintype A] {w Δ}
    (X : Tuple A w → Prop) (I : PredAssign A Δ) (h : 0 < (w :: Δ).length) :
    PredAssign.cons X I ⟨0, h⟩ = X := rfl
private lemma isFrag_ltNumb {a₁ a₂ : Bool} {sig : TypedRelSig.{0}} {Δ Γ}
    {t₁ t₂ : FPOrdTerm sig Δ Γ .numb} (h₁ : IsFragTerm a₁ a₂ t₁) (h₂ : IsFragTerm a₁ a₂ t₂) :
    IsFragFormula a₁ a₂ (ltNumb t₁ t₂) := ⟨⟨h₁, h₂⟩, h₁, h₂⟩
private lemma isFrag_iffFormula {a₁ a₂ : Bool} {sig : TypedRelSig.{0}} {Δ Γ}
    {φ₁ φ₂ : FPOrdFormula sig Δ Γ} (h₁ : IsFragFormula a₁ a₂ φ₁) (h₂ : IsFragFormula a₁ a₂ φ₂) :
    IsFragFormula a₁ a₂ (iffFormula φ₁ φ₂) := ⟨⟨h₁, h₂⟩, h₂, h₁⟩
private lemma one_ne_mapTuple_swap {A : Type u} [Fintype A] [DecidableEq A] {a b : A}
    (hab : a ≠ b) : (1 : Equiv.Perm (Tuple A [.elem])) ≠ mapTupleHom [.elem] A (Equiv.swap a b) :=
  fun heq ↦ hab <| by
    have h0 := congrArg (fun σ : Equiv.Perm (Tuple A [.elem]) ↦
      elemTupleEquiv A (σ ((elemTupleEquiv A).symm a))) heq
    rwa [Equiv.Perm.one_apply, mapTupleHom_apply, mapTuple_elemTupleEquiv,
      Equiv.apply_symm_apply, Equiv.swap_apply_left] at h0
private lemma mulEquiv_permCongr_relIndex {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (Ψ : G₁ ≃* G₂) (H₁ H₂ : Subgroup G₂) :
    (Subgroup.comap Ψ.toMonoidHom H₂).relIndex (Subgroup.comap Ψ.toMonoidHom H₁) =
      H₂.relIndex H₁ :=
  Nat.card_congr <| Equiv.ofBijective
    (Quotient.map' (fun x : ↥(Subgroup.comap Ψ.toMonoidHom H₁) ↦ (⟨Ψ x.1, x.2⟩ : ↥H₁))
      fun x y hxy ↦ by
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hxy ⊢
        change (Ψ x.1)⁻¹ * Ψ y.1 ∈ H₂; rwa [← map_inv, ← map_mul])
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂' q₁ q₂ (fun x y hxy ↦ Quotient.sound' (by
      have h := Quotient.exact' hxy
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at h ⊢
      change Ψ (x.1⁻¹ * y.1) ∈ H₂; simpa using h)) hq,
    fun q ↦ Quotient.inductionOn' q fun y ↦ ⟨Quotient.mk'' ⟨Ψ.symm y.1, by simp [y.2]⟩,
      Quotient.sound' (by rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]; simp)⟩⟩
private lemma eval_transpositionFormula_iff {sig : TypedRelSig.{0}} {A : Type u} [Fintype A]
    [DecidableEq A] [TypedStructure sig A] (a b : A) (s t : Tuple A [.elem]) :
    evalFormula A PredAssign.nil (transpositionFormula (sig := sig))
        (appendTuple (elemCons a (elemCons b nilTuple)) (appendTuple s t)) ↔
      mapTupleHom [.elem] A (Equiv.swap a b) s = t := by
  let v := appendTuple (elemCons a (elemCons b nilTuple)) (appendTuple s t)
  have hv : v ⟨0, by decide⟩ = a ∧ v ⟨1, by decide⟩ = b ∧
      v ⟨2, by decide⟩ = elemTupleEquiv A s ∧ v ⟨3, by decide⟩ = elemTupleEquiv A t := by
    dsimp only [v]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [appendTuple_apply_left _ _ _ (by decide)]; rfl
    · rw [appendTuple_apply_left _ _ _ (by decide)]; rfl
    · rw [appendTuple_apply_right _ _ _ (by decide), appendTuple_apply_left _ _ _ (by decide)]; rfl
    · rw [appendTuple_apply_right _ _ _ (by decide), appendTuple_apply_right _ _ _ (by decide)]; rfl
  change ((v ⟨2, by decide⟩ = v ⟨0, by decide⟩ ∧ v ⟨3, by decide⟩ = v ⟨1, by decide⟩) ∨
    (v ⟨2, by decide⟩ = v ⟨1, by decide⟩ ∧ v ⟨3, by decide⟩ = v ⟨0, by decide⟩) ∨
    (v ⟨2, by decide⟩ = v ⟨3, by decide⟩ ∧ ¬ v ⟨2, by decide⟩ = v ⟨0, by decide⟩ ∧
      ¬ v ⟨2, by decide⟩ = v ⟨1, by decide⟩) ∨ False) ↔ _
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, or_false,
    show (mapTupleHom [.elem] A (Equiv.swap a b) s = t) ↔
      Equiv.swap a b (elemTupleEquiv A s) = elemTupleEquiv A t from
    ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ (elemTupleEquiv A).injective h⟩, Equiv.swap_apply_def]
  split_ifs with hsa hsb <;> exact ⟨by rintro (⟨ha, ht⟩ | ⟨hb, ht⟩ | ⟨hst, h1, h2⟩) <;>
    first | exact absurd ha hsa | exact absurd hb hsb | exact absurd hsa h1 |
      exact absurd hsb h2 | exact ht.symm | exact (ht.trans (hsa.symm.trans hb)).symm | exact hst,
    fun h ↦ by first | exact Or.inl ⟨hsa, h.symm⟩ | exact Or.inr (Or.inl ⟨hsb, h.symm⟩) |
      exact Or.inr (Or.inr ⟨h, hsa, hsb⟩)⟩

/-! ### Sharp Repair and Strict-Inequality Counterexample for `lem:canonical_generating_set` -/

/-- Unary relational signature `{P}` with a single predicate of sort profile `[.elem]`. -/
@[expose] def unaryPredSig : TypedRelSig.{0} where Rel w := PLift (w = [.elem])

/-- Concrete `unaryPredSig`-structure on `Fin 2` with `P 0 = True` and `P 1 = False`. -/
@[instance_reducible]
def unaryPredStruct : TypedStructure unaryPredSig (Fin 2) where
  relSet {w} R := {xs | match w, R with
    | _, ⟨hw⟩ => elemTupleEquiv (Fin 2) (cast (congrArg (Tuple (Fin 2)) hw) xs) = 0}

/-- First-order formula `φ(p, s, t) := (P(p) ∧ s = t) ∨ (¬ P(p) ∧ s ≠ t)` over `unaryPredSig`. -/
def unaryPermFormula : FPOrdFormula unaryPredSig [] [.elem, .elem, .elem] :=
  let Pp : FPOrdFormula unaryPredSig [] [.elem, .elem, .elem] :=
    .rel ⟨rfl⟩ fun i ↦ match i with | ⟨0, _⟩ => .var ⟨0, by decide⟩
  .or (.and Pp (.eq (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩)))
    (.and (.not Pp) (neFormula (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩)))
lemma unaryPermFormula_isFO : IsFO unaryPermFormula :=
  ⟨⟨fun i ↦ by fin_cases i; trivial, trivial, trivial⟩,
    ⟨fun i ↦ by fin_cases i; trivial, trivial, trivial⟩⟩

private lemma eval_unaryPermFormula (p₀ s₀ t₀ : Tuple (Fin 2) [.elem]) :
    @evalFormula unaryPredSig (Fin 2) _ unaryPredStruct [] [.elem, .elem, .elem]
        PredAssign.nil unaryPermFormula (appendTuple p₀ (appendTuple s₀ t₀)) ↔
      (elemTupleEquiv (Fin 2) p₀ = 0 ∧ s₀ = t₀) ∨
        (elemTupleEquiv (Fin 2) p₀ ≠ 0 ∧ s₀ ≠ t₀) := by
  let _ : TypedStructure unaryPredSig (Fin 2) := unaryPredStruct
  let v := appendTuple p₀ (appendTuple s₀ t₀)
  have h0 : elemTupleEquiv (Fin 2) (fun i ↦ match i with | ⟨0, _⟩ => v ⟨0, by decide⟩) =
      elemTupleEquiv (Fin 2) p₀ := by
    change v ⟨0, by decide⟩ = _; dsimp [v]; rw [appendTuple_apply_left p₀ _ _ (by decide)]; rfl
  have h1 : v ⟨1, by decide⟩ = elemTupleEquiv (Fin 2) s₀ := by
    dsimp [v]; rw [appendTuple_apply_right p₀ _ _ (by decide),
      appendTuple_apply_left s₀ t₀ _ (by decide)]; rfl
  have h2 : v ⟨2, by decide⟩ = elemTupleEquiv (Fin 2) t₀ := by
    dsimp [v]; rw [appendTuple_apply_right p₀ _ _ (by decide),
      appendTuple_apply_right s₀ t₀ _ (by decide)]; rfl
  change (elemTupleEquiv (Fin 2) (fun i ↦ match i with | ⟨0, _⟩ => v ⟨0, by decide⟩) = 0 ∧
      v ⟨1, by decide⟩ = v ⟨2, by decide⟩) ∨
    (¬ elemTupleEquiv (Fin 2) (fun i ↦ match i with | ⟨0, _⟩ => v ⟨0, by decide⟩) = 0 ∧
      v ⟨1, by decide⟩ ≠ v ⟨2, by decide⟩) ↔ _
  rw [h0, h1, h2]; exact or_congr (and_congr Iff.rfl (elemTupleEquiv (Fin 2)).injective.eq_iff)
    (and_congr Iff.rfl (not_congr (elemTupleEquiv (Fin 2)).injective.eq_iff))

/-- On `(Fin 2, unaryPredStruct)`, `unaryPermFormula` defines `{1, (0 1)*}` of size `2 = 2^1`. -/
theorem unaryPermFormula_definedPermSet_eq :
    @definedPermSet (Fin 2) _ [.elem] [.elem]
        (@evalFormula unaryPredSig (Fin 2) _ unaryPredStruct [] [.elem, .elem, .elem]
          PredAssign.nil unaryPermFormula) =
      {1, mapTupleHom [.elem] (Fin 2) (Equiv.swap 0 1)} := by
  let _ : TypedStructure unaryPredSig (Fin 2) := unaryPredStruct; ext σ
  simp only [mem_definedPermSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨p₀, hp⟩; have hp' := fun s t ↦ (eval_unaryPermFormula p₀ s t).symm.trans (hp s t)
    by_cases hp0 : elemTupleEquiv (Fin 2) p₀ = 0
    · left; ext s i; rw [fin_one_eq_zero i]
      exact congrFun ((hp' s s).mp (Or.inl ⟨hp0, rfl⟩)) ⟨0, Nat.succ_pos _⟩
    · right; refine Equiv.ext fun s ↦ (elemTupleEquiv (Fin 2)).injective ?_
      have hne : elemTupleEquiv (Fin 2) (σ s) ≠ elemTupleEquiv (Fin 2) s := fun heq ↦ by
        rcases (hp' s s).mpr ((elemTupleEquiv (Fin 2)).injective heq) with ⟨h0, _⟩ | ⟨_, hn⟩ <;>
          first | exact hp0 h0 | exact hn rfl
      change elemTupleEquiv (Fin 2) (σ s) = Equiv.swap (0 : Fin 2) 1 (elemTupleEquiv (Fin 2) s)
      generalize elemTupleEquiv (Fin 2) s = a at hne ⊢
      generalize elemTupleEquiv (Fin 2) (σ s) = b at hne ⊢; fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨(elemTupleEquiv (Fin 2)).symm 0,
        fun s t ↦ (eval_unaryPermFormula _ s t).trans (by simp)⟩
    · refine ⟨(elemTupleEquiv (Fin 2)).symm 1, fun s t ↦ (eval_unaryPermFormula _ s t).trans ?_⟩
      simp only [Equiv.apply_symm_apply, ne_eq, Fin.isValue, one_ne_zero, not_false_eq_true,
        true_and, false_and, false_or, ← (elemTupleEquiv (Fin 2)).injective.eq_iff]
      change elemTupleEquiv (Fin 2) s ≠ elemTupleEquiv (Fin 2) t ↔
        Equiv.swap (0 : Fin 2) 1 (elemTupleEquiv (Fin 2) s) = elemTupleEquiv (Fin 2) t
      generalize elemTupleEquiv (Fin 2) s = a; generalize elemTupleEquiv (Fin 2) t = b
      fin_cases a <;> fin_cases b <;> decide

theorem lem_canonical_generating_set_counterexample_ncard :
    (@definedPermSet (Fin 2) _ [.elem] [.elem]
      (@evalFormula unaryPredSig (Fin 2) _ unaryPredStruct [] [.elem, .elem, .elem]
        PredAssign.nil unaryPermFormula)).ncard =
      (Fintype.card (Fin 2)) ^ 1 := by
  rw [unaryPermFormula_definedPermSet_eq,
    Set.ncard_pair (one_ne_mapTuple_swap (by decide : (0 : Fin 2) ≠ 1)), Fintype.card_fin, pow_one]

/-- **Strict-inequality counterexample for `lem:canonical_generating_set` (`limits.tex:17`)**:
the literal claim `|S| < |A|^k` is false because `|S| = |A|^k` is attained (`FO` on `Fin 2` with a
unary predicate, `k = 1`). -/
theorem lem_canonical_generating_set_strict_lt_false :
    ¬ ∀ (ℒ : TypedLogic.{0, 0, 0}) (sig : TypedRelSig.{0}) (k : ℕ) (wt : List VarSort)
      (φ : ℒ.Formula sig (List.replicate k .elem ++ (wt ++ wt)))
      (A : Type) [Fintype A] [TypedStructure sig A],
      (definedPermSet (ℒ.Realize A φ)).ncard < (Fintype.card A) ^ k := by
  intro hall; have h := @hall foLogic.{0, 0} unaryPredSig 1 [.elem]
    ⟨unaryPermFormula, unaryPermFormula_isFO⟩ (Fin 2) _ unaryPredStruct
  change (@definedPermSet (Fin 2) _ [.elem] [.elem]
    (@evalFormula unaryPredSig (Fin 2) _ unaryPredStruct [] [.elem, .elem, .elem]
      PredAssign.nil unaryPermFormula)).ncard < (Fintype.card (Fin 2)) ^ 1 at h
  rw [lem_canonical_generating_set_counterexample_ncard] at h; exact Nat.lt_irrefl _ h

/-- **Joint non-vacuity of the repaired `lem:canonical_generating_set` (`Logics.lean`)**:
exhibits both the sharp equality case (`|S| = 2 = |A|^1`) and a nontrivial graph with nontrivial
`Aut(A)` and nontrivial `S` (`|S| ≤ |A|^k` and `S^τ = S`). -/
theorem lem_canonical_generating_set_nonvacuous :
    (∃ φ₁ : foLogic.{0, 0}.Formula unaryPredSig (List.replicate 1 .elem ++ ([.elem] ++ [.elem])),
      let S₁ := @definedPermSet (Fin 2) _ [.elem] [.elem]
        (@TypedLogic.Realize foLogic.{0, 0} unaryPredSig _ (Fin 2) _ unaryPredStruct φ₁);
      S₁.ncard = (Fintype.card (Fin 2)) ^ 1 ∧ S₁.ncard ≤ (Fintype.card (Fin 2)) ^ 1) ∧
    (∃ φ₂ : foLogic.{0, 0}.Formula graphSig (List.replicate 2 .elem ++ ([.elem] ++ [.elem])),
      let G := (⊤ : SimpleGraph (Fin 3));
      let S₂ := @definedPermSet (Fin 3) _ [.elem, .elem] [.elem]
        (@TypedLogic.Realize foLogic.{0, 0} graphSig _ (Fin 3) _ (typedStructOfGraph G) φ₂);
      Nontrivial (@autSubgroup graphSig (Fin 3) _ (typedStructOfGraph G)) ∧
      1 < S₂.ncard ∧ S₂.ncard ≤ (Fintype.card (Fin 3)) ^ 2 ∧
      ∀ τ ∈ @autSubgroup graphSig (Fin 3) _ (typedStructOfGraph G),
        ∀ σ : Equiv.Perm (Tuple (Fin 3) [.elem]),
          σ ∈ S₂ ↔
            mapTupleHom [.elem] (Fin 3) τ * σ * (mapTupleHom [.elem] (Fin 3) τ)⁻¹ ∈ S₂) := by
  refine ⟨⟨⟨unaryPermFormula, unaryPermFormula_isFO⟩,
      lem_canonical_generating_set_counterexample_ncard,
      (@lem_canonical_generating_set foLogic.{0, 0} unaryPredSig 1 [.elem]
        ⟨unaryPermFormula, unaryPermFormula_isFO⟩ (Fin 2) _ unaryPredStruct).1⟩, ?_⟩
  let G : SimpleGraph (Fin 3) := ⊤; let _ : TypedStructure graphSig (Fin 3) := typedStructOfGraph G
  let φ : foLogic.{0, 0}.Formula graphSig (List.replicate 2 .elem ++ ([.elem] ++ [.elem])) :=
    ⟨transpositionFormula, transpositionFormula_isFO⟩
  have hcan := lem_canonical_generating_set foLogic.{0, 0} φ (Fin 3)
  refine ⟨φ, ⟨1, ⟨Equiv.swap 0 1, (mem_autSubgroup_graph_iff G _).mpr fun _ _ ↦ by simp [G]⟩,
      fun h ↦ by have h0 := congrArg (fun x : autSubgroup graphSig (Fin 3) ↦ x.1 0) h; simp at h0⟩,
    (Set.ncard_pair (one_ne_mapTuple_swap (by decide : (0 : Fin 3) ≠ 1))).symm.trans_le
      (Set.ncard_le_ncard (by
        rintro x (rfl | rfl)
        · exact ⟨elemCons (0 : Fin 3) (elemCons 0 nilTuple), fun s t ↦
            (eval_transpositionFormula_iff (sig := graphSig) (0 : Fin 3) 0 s t).trans (by simp)⟩
        · exact ⟨elemCons (0 : Fin 3) (elemCons 1 nilTuple),
            fun s t ↦ eval_transpositionFormula_iff (sig := graphSig) (0 : Fin 3) 1 s t⟩)
        (Set.toFinite _)),
    hcan.1, hcan.2⟩

/-! ### Lower Bound for Canonical Generating Sets of `Aut(K_{n,n})` -/

/-- `G` is isomorphic to the complete bipartite graph `K_{n,n}` on `2 * n` vertices
(`limits.tex:38`). -/
def IsKnnGraph {A : Type u} [Fintype A] (n : ℕ) (G : SimpleGraph A) : Prop :=
  Fintype.card A = 2 * n ∧ ∃ C D : Finset A, C.card = n ∧ D.card = n ∧
    ∀ x y : A, G.Adj x y ↔ (x ∈ C ∧ y ∈ D) ∨ (x ∈ D ∧ y ∈ C)
lemma isKnnGraph_def {A : Type u} [Fintype A] (n : ℕ) (G : SimpleGraph A) :
    IsKnnGraph n G = (Fintype.card A = 2 * n ∧ ∃ C D : Finset A, C.card = n ∧ D.card = n ∧
      ∀ x y : A, G.Adj x y ↔ (x ∈ C ∧ y ∈ D) ∨ (x ∈ D ∧ y ∈ C)) := by rfl

/-- A set of permutations `T ⊆ G` is canonical with respect to `H ≤ G` if `T` is closed under
conjugation by every `τ ∈ H` (`limits.tex:10`). -/
def IsCanonicalPermSet {G : Type u} [Group G] (H : Subgroup G) (T : Set G) : Prop :=
  ∀ τ ∈ H, ∀ σ ∈ T, τ * σ * τ⁻¹ ∈ T
lemma isCanonicalPermSet_def {G : Type u} [Group G] (H : Subgroup G) (T : Set G) :
    IsCanonicalPermSet H T = (∀ τ ∈ H, ∀ σ ∈ T, τ * σ * τ⁻¹ ∈ T) := by rfl

private lemma canonical_pullback {G₁ G₂ : Type*} [Group G₁] [Group G₂] (Ψ : G₁ ≃* G₂)
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (hH : Subgroup.comap Ψ.toMonoidHom H₂ = H₁)
    {S : Set G₂} (hgen : Subgroup.closure S = H₂) (hcan : IsCanonicalPermSet H₂ S) :
    let T : Set G₁ := Ψ ⁻¹' S
    Subgroup.closure T = H₁ ∧ IsCanonicalPermSet H₁ T ∧ T.ncard = S.ncard := by
  intro T; have himg : (Ψ : G₁ → G₂) '' T = S := Set.image_preimage_eq S Ψ.surjective
  refine ⟨?_, fun τ hτ σ hσ ↦ ?_,
    by rw [← himg]; exact (Set.ncard_image_of_injective T Ψ.injective).symm⟩
  · apply Subgroup.map_injective (f := Ψ.toMonoidHom) Ψ.injective
    rw [MonoidHom.map_closure, show Ψ.toMonoidHom '' T = S from himg, hgen, ← hH,
      Subgroup.map_comap_eq_self_of_surjective Ψ.surjective]
  · change Ψ (τ * σ * τ⁻¹) ∈ S; rw [map_mul, map_mul, map_inv]
    exact hcan (Ψ τ) (by rw [← hH] at hτ; exact hτ) (Ψ σ) hσ

/-- **Canonical generating-set lower bound for `K_{n,n}` (`limits.tex:34, 52-55`)**:
for `n ≥ 1`, any canonical generating set `T` of `Aut(K_{n,n})` has size at least `(|A|/2)!`. -/
theorem lem_symmetric_generators_limit_lower {n : ℕ} (hn : 1 ≤ n)
    {A : Type u} [Fintype A] {G : SimpleGraph A} (hG : IsKnnGraph n G)
    {T : Set (Equiv.Perm A)}
    (hgen : Subgroup.closure T = @autSubgroup graphSig A _ (typedStructOfGraph G))
    (hcan : IsCanonicalPermSet (@autSubgroup graphSig A _ (typedStructOfGraph G)) T) :
    (Fintype.card A / 2).factorial ≤ T.ncard := by
  classical
  rcases hG with ⟨hcard, C, D, hC, hD, hAdj⟩
  have hdisj : Disjoint C D := Finset.disjoint_left.mpr fun x hxC hxD ↦
    G.loopless.irrefl x ((hAdj x x).mpr (Or.inl ⟨hxC, hxD⟩))
  have hunion : C ∪ D = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_union_of_disjoint hdisj, hC, hD, hcard]; omega)
  have hpart : ∀ x : A, x ∈ C ↔ x ∉ D := fun x ↦
    ⟨fun hxC hxD ↦ Finset.disjoint_left.mp hdisj hxC hxD, fun hxD ↦
      (by simpa [← hunion] using Finset.mem_univ x : x ∈ C ∨ x ∈ D).resolve_right hxD⟩
  have hpart' : ∀ x : A, x ∈ D ↔ x ∉ C := fun x ↦ by rw [hpart x, not_not]
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  let eCD : ↥C ≃ ↥D := (Fintype.equivFinOfCardEq (n := n) (by simp [hC])).trans
    (Fintype.equivFinOfCardEq (n := n) (by simp [hD])).symm
  let fFun (x : A) : A :=
    if hx : x ∈ C then (eCD ⟨x, hx⟩).1 else (eCD.symm ⟨x, (hpart' x).mpr hx⟩).1
  have hf_invol : Function.Involutive fFun := fun x ↦ by
    dsimp only [fFun]; split_ifs with _ h1 h2 <;> first | simp |
      exact absurd h1 (Finset.disjoint_left.mp hdisj.symm (eCD _).2) |
      exact absurd (eCD.symm _).2 h2
  have hf_CD : ∀ x : A, hf_invol.toPerm fFun x ∈ C ↔ x ∈ D := fun x ↦ by
    change fFun x ∈ C ↔ x ∈ D; dsimp only [fFun]; split_ifs with hxC
    · exact iff_of_false (Finset.disjoint_left.mp hdisj.symm (eCD _).2) ((hpart x).mp hxC)
    · exact iff_of_true (eCD.symm _).2 ((hpart' x).mpr hxC)
  have hf_aut : hf_invol.toPerm fFun ∈ @autSubgroup graphSig A _ (typedStructOfGraph G) := by
    rw [mem_autSubgroup_graph_iff]; intro x y; rw [hAdj, hAdj]
    have hf_DC : ∀ z, hf_invol.toPerm fFun z ∈ D ↔ z ∈ C := fun z ↦ by rw [hpart', hf_CD z, ← hpart]
    simp only [hf_CD, hf_DC]; exact or_comm
  let sidePres : Subgroup (Equiv.Perm A) :=
    { carrier := {τ | ∀ x : A, τ x ∈ C ↔ x ∈ C}, one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun h₁ h₂ x ↦ (h₁ _).trans (h₂ x)
      inv_mem' := fun {τ} h x ↦ by simpa using (h (τ⁻¹ x)).symm }
  obtain ⟨σ, hσT, hσnot⟩ := Set.not_subset.mp fun hsub ↦ by
    have hle : Subgroup.closure T ≤ sidePres := (Subgroup.closure_le _).mpr hsub
    rw [hgen] at hle; exact (hpart c₀).mp hc₀ ((hf_CD c₀).mp ((hle hf_aut c₀).mpr hc₀))
  have hσaut := (mem_autSubgroup_graph_iff G σ).mp
    (by rw [← hgen]; exact Subgroup.subset_closure hσT)
  have hy0 : ∀ y, ((σ c₀ ∈ C ∧ σ y ∈ D) ∨ (σ c₀ ∈ D ∧ σ y ∈ C)) ↔ y ∈ D := fun y ↦ by
    have h1 := hσaut c₀ y; rw [hAdj, hAdj] at h1; simpa [hc₀, (hpart c₀).mp hc₀] using h1
  have hσc₀_D : σ c₀ ∈ D := by_contra fun hnd ↦ hσnot fun y ↦ by
    have hy := hy0 y; simp only [hnd, (hpart (σ c₀)).mpr hnd, false_and, or_false, true_and] at hy
    rw [← not_iff_not] at hy; simpa [← hpart] using hy
  have hσCD : ∀ x : A, σ x ∈ D ↔ x ∈ C := fun y ↦ by
    have hy := hy0 y; simp only [hσc₀_D, Finset.disjoint_left.mp hdisj.symm hσc₀_D,
      false_and, false_or, true_and] at hy
    rw [hpart' (σ y), hy, ← hpart y]
  have hα_aut : ∀ α : Equiv.Perm ↥C,
      Equiv.Perm.ofSubtype α ∈ @autSubgroup graphSig A _ (typedStructOfGraph G) := fun α ↦ by
    have hmemC : ∀ x : A, Equiv.Perm.ofSubtype α x ∈ C ↔ x ∈ C := fun x ↦ by
      by_cases hx : x ∈ C <;> [simp [Equiv.Perm.ofSubtype_apply_of_mem α hx, hx, (α ⟨x, hx⟩).2];
        simp [Equiv.Perm.ofSubtype_apply_of_not_mem α hx, hx]]
    rw [mem_autSubgroup_graph_iff]; intro x y; rw [hAdj, hAdj]; simp only [hpart', hmemC]
  let injMap : Equiv.Perm ↥C → T := fun α ↦
    ⟨Equiv.Perm.ofSubtype α * σ * (Equiv.Perm.ofSubtype α)⁻¹, hcan _ (hα_aut α) σ hσT⟩
  have hinj : Function.Injective injMap := fun α₁ α₂ heq ↦ inv_injective <| Equiv.ext fun c ↦
    Subtype.ext <| σ.injective <| by
      have heval (α : Equiv.Perm ↥C) :
          (Equiv.Perm.ofSubtype α * σ * (Equiv.Perm.ofSubtype α)⁻¹) c.1 = σ (α⁻¹ c).1 := by
        change Equiv.Perm.ofSubtype α (σ ((Equiv.Perm.ofSubtype α)⁻¹ c.1)) = _
        rw [← map_inv (Equiv.Perm.ofSubtype (p := (· ∈ C))) α,
          Equiv.Perm.ofSubtype_apply_of_mem α⁻¹ c.2]
        exact Equiv.Perm.ofSubtype_apply_of_not_mem α
          fun hc ↦ Finset.disjoint_left.mp hdisj hc ((hσCD (α⁻¹ c).1).mpr (α⁻¹ c).2)
      have hc := congrArg (fun τ : Equiv.Perm A ↦ τ c.1) (congrArg Subtype.val heq)
      rwa [heval α₁, heval α₂] at hc
  have hle := Nat.card_le_card_of_injective injMap hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe, hC, Nat.card_coe_set_eq] at hle
  rwa [show Fintype.card A / 2 = n by omega]

private lemma factorial_two_mul_ge_pow_self (m : ℕ) : m ^ m ≤ (2 * m).factorial := by
  have hprod : ∀ j,
      (m + j).factorial = m.factorial * ∏ i ∈ Finset.range j, (m + 1 + i) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, Nat.factorial_succ, ih, Finset.prod_range_succ]; ring
  have hle : m ^ m ≤ ∏ i ∈ Finset.range m, (m + 1 + i) :=
    (by simp : m ^ m = ∏ _i ∈ Finset.range m, m).le.trans
      (Finset.prod_le_prod fun i (_ : i ∈ Finset.range m) ↦ (by omega : m ≤ m + 1 + i))
  exact (hle.trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m))).trans
    (by simpa [two_mul] using (hprod m).symm.le)
private lemma exists_knn_factorial_gt (k : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ (2 * n) ^ k < n.factorial := by
  have h4pos : 0 < 4 ^ k := pow_pos (by decide) k; let m : ℕ := 4 ^ k + k + 1
  have hm : 0 < m := by dsimp [m]; omega
  refine ⟨2 * m, by omega, lt_of_lt_of_le ?_ (factorial_two_mul_ge_pow_self m)⟩
  have h1 : (2 * (2 * m)) ^ k < m ^ (k + 1) := by
    rw [show 2 * (2 * m) = 4 * m by omega, mul_pow, pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by dsimp [m]; omega) (pow_pos hm k)
  exact h1.trans_le (Nat.pow_le_pow_right hm (by dsimp [m]; omega))

/-- **No logic defines `Aut(K_{n,n})` (`limits.tex:29-56`)**: for any isomorphism-invariant
logic `ℒ` and parameter count `k`, no `ℒ`-formula defines a generating set for `Aut(G)` on every
`K_{n,n}` (`n ≥ 1`). -/
theorem lem_symmetric_generators_limit_no_logic (ℒ : TypedLogic.{0, u, s}) (k : ℕ) :
    ¬ ∃ φ : ℒ.Formula graphSig (List.replicate k .elem ++ ([.elem] ++ [.elem])),
      ∀ {n : ℕ}, 1 ≤ n → ∀ (A : Type u) [Fintype A] (G : SimpleGraph A), IsKnnGraph n G →
        @groupSpan A _ (List.replicate k .elem) [.elem]
          (@TypedLogic.Realize ℒ graphSig _ A _ (typedStructOfGraph G) φ) =
          Subgroup.map (mapTupleHom [.elem] A)
            (@autSubgroup graphSig A _ (typedStructOfGraph G)) := by
  rintro ⟨φ, hφ⟩; obtain ⟨n, hn, hbig⟩ := exists_knn_factorial_gt k
  let A : Type u := ULift.{u} (Fin 2 × Fin n)
  let side (b : Fin 2) : Finset A := Finset.univ.map
    ⟨fun j ↦ ULift.up (b, j), fun _ _ h ↦ (Prod.ext_iff.mp (ULift.up.inj h)).2⟩
  let G : SimpleGraph A :=
    { Adj := fun x y ↦ x.down.1 ≠ y.down.1,
      symm := ⟨fun _ _ ↦ Ne.symm⟩, loopless := ⟨fun _ h ↦ h rfl⟩ }
  have hmem : ∀ b (x : A), x ∈ side b ↔ x.down.1 = b := fun b ⟨⟨a, j⟩⟩ ↦ by
    simp only [side, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ (congrArg (fun p : A ↦ p.down.1) h).symm, fun ha ↦ ⟨j, by subst ha; rfl⟩⟩
  have hKnn : IsKnnGraph n G := ⟨by simp [A, Fintype.card_fin], side 0, side 1,
    by simp [side], by simp [side], fun ⟨⟨a, _⟩⟩ ⟨⟨b, _⟩⟩ ↦ by
      change (a ≠ b) ↔ _; simp only [hmem]; fin_cases a <;> fin_cases b <;> simp⟩
  let _ : TypedStructure graphSig A := typedStructOfGraph G
  have hcan := @lem_canonical_generating_set ℒ graphSig k [.elem] φ A _ (typedStructOfGraph G)
  have hcomap : Subgroup.comap (permElemTupleIso A).toMonoidHom
      (Subgroup.map (mapTupleHom [.elem] A) (@autSubgroup graphSig A _ (typedStructOfGraph G))) =
      @autSubgroup graphSig A _ (typedStructOfGraph G) := by
    ext τ; simp only [Subgroup.mem_comap, Subgroup.mem_map]
    exact ⟨fun ⟨τ', hτ', heq⟩ ↦ (permElemTupleIso A).injective heq ▸ hτ', fun hτ ↦ ⟨τ, hτ, rfl⟩⟩
  obtain ⟨hT_gen, hT_can, hT_card⟩ := canonical_pullback (permElemTupleIso A) hcomap
    (hφ hn A G hKnn) fun τ hτ σ hσ ↦ by rcases hτ with ⟨τ', hτ', rfl⟩; exact (hcan.2 τ' hτ' σ).mp hσ
  have hlow := lem_symmetric_generators_limit_lower hn hKnn hT_gen hT_can
  have hupp : (@definedPermSet A _ (List.replicate k .elem) [.elem]
      (@TypedLogic.Realize ℒ graphSig _ A _ (typedStructOfGraph G) φ)).ncard ≤ (2 * n) ^ k := by
    simpa [show Fintype.card A = 2 * n by simp [A]] using hcan.1
  rw [show Fintype.card A / 2 = n by simp [A], hT_card] at hlow
  exact Nat.not_le_of_lt hbig (hlow.trans hupp)

/-- **Lemma (`lem:symmetric_generators_limit`, `limits.tex:29-56`)**:
1) Deterministic polynomial-time algorithm computing a generating set for `Aut(G)` on `K_{n,n}`.
2) Every canonical generating set `T` of `Aut(G)` on `K_{n,n}` (`n ≥ 1`) has size `≥ (|A| / 2)!`.
3) No isomorphism-invariant logic defines a generating set for `Aut(G)` across `K_{n,n}`. -/
theorem lem_symmetric_generators_limit :
    (∃ alg : List Bool → List ℕ,
      ComputableInPolyTime alg encBits encNatList ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ (G : SimpleGraph (Fin (2 * n))), IsKnnGraph n G →
        Subgroup.closure (decodePermFinset (2 * n) (alg (encodeGraphAdj G)) : Set _) =
          @autSubgroup graphSig (Fin (2 * n)) _ (typedStructOfGraph G)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {A : Type u} [Fintype A] {G : SimpleGraph A}, IsKnnGraph n G →
      ∀ {T : Set (Equiv.Perm A)},
        Subgroup.closure T = @autSubgroup graphSig A _ (typedStructOfGraph G) →
        IsCanonicalPermSet (@autSubgroup graphSig A _ (typedStructOfGraph G)) T →
        (Fintype.card A / 2).factorial ≤ T.ncard) ∧
    (∀ (ℒ : TypedLogic.{0, u, s}) (k : ℕ),
      ¬ ∃ φ : ℒ.Formula graphSig (List.replicate k .elem ++ ([.elem] ++ [.elem])),
        ∀ {n : ℕ}, 1 ≤ n → ∀ (A : Type u) [Fintype A] (G : SimpleGraph A), IsKnnGraph n G →
          @groupSpan A _ (List.replicate k .elem) [.elem]
            (@TypedLogic.Realize ℒ graphSig _ A _ (typedStructOfGraph G) φ) =
            Subgroup.map (mapTupleHom [.elem] A)
              (@autSubgroup graphSig A _ (typedStructOfGraph G))) :=
  ⟨by obtain ⟨alg, hfp, hok⟩ := lem_symmetric_generators_limit_poly
      exact ⟨alg, hfp, fun hn G ⟨_, C, D, hC, hD, hAdj⟩ ↦ hok hn G C D hC hD hAdj⟩,
    fun hn _ _ _ hG _ hgen hcan ↦ lem_symmetric_generators_limit_lower hn hG hgen hcan,
    lem_symmetric_generators_limit_no_logic⟩

/-- **Boundary counterexample at `n = 0` for `lem:symmetric_generators_limit` (`limits.tex:38`)**:
for `K_{0,0}` on `Fin 0`, `T = ∅` is a canonical generating set of `Aut(K_{0,0})` of size
`0 < (0 / 2)! = 1`, necessitating the `1 ≤ n` domain guard. -/
theorem lem_symmetric_generators_limit_n_zero_false :
    let G : SimpleGraph (Fin 0) := ⊥
    let T : Set (Equiv.Perm (Fin 0)) := ∅
    IsKnnGraph 0 G ∧
      Subgroup.closure T = @autSubgroup graphSig (Fin 0) _ (typedStructOfGraph G) ∧
      IsCanonicalPermSet (@autSubgroup graphSig (Fin 0) _ (typedStructOfGraph G)) T ∧
      ¬ (Fintype.card (Fin 0) / 2).factorial ≤ T.ncard := by
  refine ⟨⟨rfl, ∅, ∅, rfl, rfl, fun x ↦ Fin.elim0 x⟩, ?_, fun _ _ _ h ↦ False.elim h, by simp⟩
  ext σ; simp [Subsingleton.elim σ 1]

/-! ### Strong Limit (`thm:strong_limit`): Structures `A_n`, Groups `G` and `H` -/

/-- Relation symbols `{preord, edge}` (`{⪯, E}`) of the coloured graph signature. -/
inductive ColourGraphRel : Type | preord | edge deriving DecidableEq, Repr

/-- Typed relational signature `{⪯, E}` with two binary domain-element relations. -/
@[expose] def colourGraphSig : TypedRelSig.{0} where
  Rel w := ColourGraphRel × PLift (w = [.elem, .elem])

private def rPreord : colourGraphSig.Rel [.elem, .elem] := (.preord, ⟨rfl⟩)

/-- Colour preorder relation `x ⪯ y` in a `colourGraphSig`-structure. -/
def colourPreord (A : Type u) [Fintype A] [TypedStructure colourGraphSig A] (x y : A) : Prop :=
  TypedStructure.interp (sig := colourGraphSig) (.preord, ⟨rfl⟩)
    ((tupleReplicateElemEquiv A 2).symm ![x, y])

/-- Edge relation `E(x, y)` in a `colourGraphSig`-structure. -/
def colourEdge (A : Type u) [Fintype A] [TypedStructure colourGraphSig A] (x y : A) : Prop :=
  TypedStructure.interp (sig := colourGraphSig) (.edge, ⟨rfl⟩)
    ((tupleReplicateElemEquiv A 2).symm ![x, y])

private lemma colourPreord_map_equiv {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    [TypedStructure colourGraphSig A] [TypedStructure colourGraphSig B]
    (e : TypedEquiv colourGraphSig A B) (x y : A) :
    colourPreord B (e.toEquiv x) (e.toEquiv y) ↔ colourPreord A x y := by
  have h := e.map_rel (.preord, ⟨rfl⟩) ((tupleReplicateElemEquiv A 2).symm ![x, y])
  rwa [mapTuple_pair] at h

/-- The explicit `4n`-vertex coloured complete bipartite structure `A_n` on `Fin n × Fin 4`
(`limits.tex:88-95`, `figures/theorem3-3-colour-classes.pdf`). -/
@[instance_reducible]
def AnStruct (n : ℕ) : TypedStructure colourGraphSig (Fin n × Fin 4) where
  relSet {w} R := {xs | match w, R with
    | _, (.preord, ⟨hw⟩) =>
      let p := tupleReplicateElemEquiv (Fin n × Fin 4) 2 (cast (congrArg (Tuple _) hw) xs)
      (p 0).1 ≤ (p 1).1
    | _, (.edge, ⟨hw⟩) =>
      let p := tupleReplicateElemEquiv (Fin n × Fin 4) 2 (cast (congrArg (Tuple _) hw) xs)
      ((p 0).2.val < 2 ∧ 2 ≤ (p 1).2.val) ∨ (2 ≤ (p 0).2.val ∧ (p 1).2.val < 2)}

lemma anStruct_colourPreord (n : ℕ) (a b : Fin n × Fin 4) :
    @colourPreord (Fin n × Fin 4) _ (AnStruct n) a b ↔ a.1 ≤ b.1 := by
  change (tupleReplicateElemEquiv (Fin n × Fin 4) 2
      ((tupleReplicateElemEquiv (Fin n × Fin 4) 2).symm ![a, b]) 0).1 ≤ _ ↔ _
  rw [(tupleReplicateElemEquiv (Fin n × Fin 4) 2).apply_symm_apply ![a, b]]; rfl
lemma anStruct_colourEdge (n : ℕ) (a b : Fin n × Fin 4) :
    @colourEdge (Fin n × Fin 4) _ (AnStruct n) a b ↔
      (a.2.val < 2 ∧ 2 ≤ b.2.val) ∨ (2 ≤ a.2.val ∧ b.2.val < 2) := by
  change ((tupleReplicateElemEquiv (Fin n × Fin 4) 2
      ((tupleReplicateElemEquiv (Fin n × Fin 4) 2).symm ![a, b]) 0).2.val < 2 ∧ _) ∨ _ ↔ _
  rw [(tupleReplicateElemEquiv (Fin n × Fin 4) 2).apply_symm_apply ![a, b]]; rfl

/-- Isomorphism-closed class `K = {A_n | n ≥ 1}` (`limits.tex:87, 105`). -/
def StrongLimitClass (A : Type u) [Fintype A] [TypedStructure colourGraphSig A] : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ Nonempty (@TypedEquiv colourGraphSig A (Fin n × Fin 4) _ _ _ (AnStruct n))
lemma strongLimitClass_def (A : Type u) [Fintype A] [TypedStructure colourGraphSig A] :
    StrongLimitClass A =
      ∃ n : ℕ, 1 ≤ n ∧ Nonempty (@TypedEquiv colourGraphSig A (Fin n × Fin 4) _ _ _ (AnStruct n)) :=
  by rfl

private def SameClassRel (A : Type u) [Fintype A] [TypedStructure colourGraphSig A] (x y : A) :
    Prop := (∀ z : A, colourPreord A x z ↔ colourPreord A y z) ∧
      (∀ z : A, colourPreord A z x ↔ colourPreord A z y)

/-- Ambient colour-class-preserving subgroup `G(A) ≤ Sym(A^[.elem])` (`limits.tex:109`). -/
def strongLimitG (A : Type u) [Fintype A] [TypedStructure colourGraphSig A] :
    Subgroup (Equiv.Perm (Tuple A [.elem])) where
  carrier := {σ | ∀ x : Tuple A [.elem],
    SameClassRel A (elemTupleEquiv A (σ x)) (elemTupleEquiv A x)}
  one_mem' _ := ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  mul_mem' h₁ h₂ x :=
    ⟨fun z ↦ (h₁ _).1 z |>.trans ((h₂ x).1 z), fun z ↦ (h₁ _).2 z |>.trans ((h₂ x).2 z)⟩
  inv_mem' {σ} h x := ⟨fun z ↦ ((h (σ⁻¹ x)).1 z).symm.trans (by simp),
    fun z ↦ ((h (σ⁻¹ x)).2 z).symm.trans (by simp)⟩

/-- Automorphism subgroup `H(A) = Aut(A)` transferred onto `Tuple A [.elem]`
(`limits.tex:82, 109`). -/
def strongLimitH (A : Type u) [Fintype A] [TypedStructure colourGraphSig A] :
    Subgroup (Equiv.Perm (Tuple A [.elem])) :=
  Subgroup.map (mapTupleHom [.elem] A) (autSubgroup colourGraphSig A)

private lemma anStruct_sameClassRel_iff (n : ℕ) (a b : Fin n × Fin 4) :
    @SameClassRel (Fin n × Fin 4) _ (AnStruct n) a b ↔ a.1 = b.1 := by
  let _ : TypedStructure colourGraphSig (Fin n × Fin 4) := AnStruct n
  refine ⟨fun ⟨h1, h2⟩ ↦ le_antisymm
    ((anStruct_colourPreord n _ _).mp ((h2 a).mp ((anStruct_colourPreord n _ _).mpr le_rfl)))
    ((anStruct_colourPreord n _ _).mp ((h1 a).mp ((anStruct_colourPreord n _ _).mpr le_rfl))),
    fun hab ↦ ⟨fun _ ↦ by simp only [anStruct_colourPreord, hab],
      fun _ ↦ by simp only [anStruct_colourPreord, hab]⟩⟩
private lemma sameClassRel_map_equiv {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    [TypedStructure colourGraphSig A] [TypedStructure colourGraphSig B]
    (e : TypedEquiv colourGraphSig A B) (x y : A) :
    SameClassRel B (e.toEquiv x) (e.toEquiv y) ↔ SameClassRel A x y := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun z ↦ ?_, fun z ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun z ↦ ?_, fun z ↦ ?_⟩⟩ <;>
    first | simpa only [colourPreord_map_equiv] using h1 (e.toEquiv z) |
      simpa only [colourPreord_map_equiv] using h2 (e.toEquiv z) |
      (rw [← e.toEquiv.apply_symm_apply z, colourPreord_map_equiv, colourPreord_map_equiv];
        first | exact h1 _ | exact h2 _)
private lemma sameColour_iff_sameClassRel_of_an {A : Type u} [Fintype A]
    [TypedStructure colourGraphSig A] {n : ℕ}
    (e : @TypedEquiv colourGraphSig A (Fin n × Fin 4) _ _ _ (AnStruct n)) (x y : A) :
    (colourPreord A x y ∧ colourPreord A y x) ↔ SameClassRel A x y := by
  let _ : TypedStructure colourGraphSig (Fin n × Fin 4) := AnStruct n
  rw [← sameClassRel_map_equiv e x y, anStruct_sameClassRel_iff, ← colourPreord_map_equiv e x y,
    ← colourPreord_map_equiv e y x, anStruct_colourPreord, anStruct_colourPreord]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨le_of_eq h, le_of_eq h.symm⟩⟩
private lemma anStruct_autSubgroup_pres_first {n : ℕ} {τ : Equiv.Perm (Fin n × Fin 4)}
    (hτ : τ ∈ @autSubgroup colourGraphSig (Fin n × Fin 4) _ (AnStruct n))
    (a : Fin n × Fin 4) : (τ a).1 = a.1 := by
  let _ : TypedStructure colourGraphSig (Fin n × Fin 4) := AnStruct n
  have hrel : ∀ x y : Fin n × Fin 4, (τ x).1 ≤ (τ y).1 ↔ x.1 ≤ y.1 := fun x y ↦ by
    have h := (mem_autSubgroup_iff.mp hτ) (.preord, ⟨rfl⟩)
      ((tupleReplicateElemEquiv (Fin n × Fin 4) 2).symm ![x, y])
    rw [mapTuple_pair] at h
    change colourPreord (Fin n × Fin 4) (τ x) (τ y) ↔ colourPreord (Fin n × Fin 4) x y at h
    rwa [anStruct_colourPreord, anStruct_colourPreord] at h
  have hcard_eq : (Finset.univ.filter fun x : Fin n × Fin 4 ↦ x.1 ≤ a.1).card =
      (Finset.univ.filter fun y : Fin n × Fin 4 ↦ y.1 ≤ (τ a).1).card :=
    Finset.card_bij (fun x _ ↦ τ x)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hrel x a).mpr (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ τ.injective h)
      (fun y hy ↦ ⟨τ⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrel (τ⁻¹ y) a).mp (by
        rw [show τ (τ⁻¹ y) = y from τ.apply_symm_apply y]; exact (Finset.mem_filter.mp hy).2)⟩,
        τ.apply_symm_apply y⟩)
  have hlt : ∀ {j k : Fin n}, j < k →
      (Finset.univ.filter fun x : Fin n × Fin 4 ↦ x.1 ≤ j).card <
      (Finset.univ.filter fun x : Fin n × Fin 4 ↦ x.1 ≤ k).card := fun {j k} hjk ↦
    Finset.card_lt_card ⟨fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hx).2 hjk.le⟩,
      fun hsub ↦ absurd (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (k, 0), le_rfl⟩))).2 (not_le_of_gt hjk)⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;>
    first | exact absurd hcard_eq (hlt h).ne' | exact absurd hcard_eq (hlt h).ne
private lemma anStruct_mem_autSubgroup_iff {n : ℕ} (τ : Equiv.Perm (Fin n × Fin 4)) :
    τ ∈ @autSubgroup colourGraphSig (Fin n × Fin 4) _ (AnStruct n) ↔
      (∀ x : Fin n × Fin 4, (τ x).1 = x.1) ∧
      (∀ x y : Fin n × Fin 4, @colourEdge (Fin n × Fin 4) _ (AnStruct n) (τ x) (τ y) ↔
        @colourEdge (Fin n × Fin 4) _ (AnStruct n) x y) := by
  let _ : TypedStructure colourGraphSig (Fin n × Fin 4) := AnStruct n; constructor
  · intro hτ; refine ⟨anStruct_autSubgroup_pres_first hτ, fun x y ↦ ?_⟩
    have h := (mem_autSubgroup_iff.mp hτ) (.edge, ⟨rfl⟩)
      ((tupleReplicateElemEquiv (Fin n × Fin 4) 2).symm ![x, y])
    rwa [mapTuple_pair] at h
  · rintro ⟨h1, hedge⟩; rw [mem_autSubgroup_iff]; intro w R xs
    rcases R with ⟨r, ⟨hw⟩⟩; subst hw; let E := tupleReplicateElemEquiv (Fin n × Fin 4) 2
    let xs' : Tuple (Fin n × Fin 4) (List.replicate 2 .elem) := xs
    have hp := tupleReplicateElemEquiv_mapTuple (k := 2) τ xs'; cases r with
    | preord =>
      change (E (cast _ (mapTuple τ xs')) 0).1 ≤ (E (cast _ (mapTuple τ xs')) 1).1 ↔
        (E xs' 0).1 ≤ (E xs' 1).1; dsimp only [E]; rw [cast_eq, hp 0, hp 1, h1, h1]
    | edge =>
      have h0 := hedge (E xs' 0) (E xs' 1); simp only [anStruct_colourEdge] at h0
      change ((E (cast _ (mapTuple τ xs')) 0).2.val < 2 ∧
        2 ≤ (E (cast _ (mapTuple τ xs')) 1).2.val) ∨ (2 ≤ (E (cast _ (mapTuple τ xs')) 0).2.val ∧
        (E (cast _ (mapTuple τ xs')) 1).2.val < 2) ↔ _
      dsimp only [E]; rw [cast_eq, hp 0, hp 1]; exact h0
private lemma mapTuple_permCongr {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {w : List VarSort} (e : A ≃ B) (τ : Equiv.Perm A) (xs : Tuple A w) :
    mapTuple (Equiv.permCongr e τ) (mapTuple e xs) = mapTuple e (mapTuple τ xs) := by
  have hf : e.trans (Equiv.permCongr e τ) = τ.trans e :=
    Equiv.ext fun a ↦ by simp [Equiv.permCongr_apply]
  rw [← mapTuple_trans, ← mapTuple_trans, hf]
private lemma autSubgroup_permCongr_mem {X : Type u} {Y : Type u'} [Fintype X] [Fintype Y]
    [TypedStructure colourGraphSig X] [TypedStructure colourGraphSig Y]
    (f : TypedEquiv colourGraphSig X Y) {σ : Equiv.Perm X}
    (hσ : σ ∈ autSubgroup colourGraphSig X) :
    Equiv.permCongr f.toEquiv σ ∈ autSubgroup colourGraphSig Y := by
  rw [mem_autSubgroup_iff]; intro w R xs
  have hsym : mapTuple f.toEquiv (mapTuple f.toEquiv.symm xs) = xs := by
    rw [← mapTuple_trans, Equiv.symm_trans_self, mapTuple_refl]
  (conv_lhs => rw [← hsym]); rw [mapTuple_permCongr, f.map_rel, mem_autSubgroup_iff.mp hσ R]
  (conv_rhs => rw [← hsym]); exact (f.map_rel R _).symm
private lemma equiv_permCongr_autSubgroup {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    [TypedStructure colourGraphSig A] [TypedStructure colourGraphSig B]
    (e : TypedEquiv colourGraphSig A B) (τ : Equiv.Perm A) :
    Equiv.permCongr e.toEquiv τ ∈ autSubgroup colourGraphSig B ↔
      τ ∈ autSubgroup colourGraphSig A := by
  refine ⟨fun h ↦ ?_, autSubgroup_permCongr_mem e⟩
  rw [show τ = Equiv.permCongr e.symm.toEquiv (Equiv.permCongr e.toEquiv τ) from
    Equiv.ext fun x ↦ by
      have hs : e.symm.toEquiv = e.toEquiv.symm := rfl
      simp only [Equiv.permCongr_apply, hs, Equiv.symm_apply_apply, Equiv.apply_symm_apply]]
  exact autSubgroup_permCongr_mem e.symm h
private lemma strongLimit_iso_commute {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    [TypedStructure colourGraphSig A] [TypedStructure colourGraphSig B]
    (e : TypedEquiv colourGraphSig A B) :
    let Ψ : Equiv.Perm (Tuple A [.elem]) ≃* Equiv.Perm (Tuple B [.elem]) :=
      Equiv.permCongrHom (mapTuple e.toEquiv)
    Subgroup.comap Ψ.toMonoidHom (strongLimitG B) = strongLimitG A ∧
      Subgroup.comap Ψ.toMonoidHom (strongLimitH B) = strongLimitH A := by
  intro Ψ; have hsym : ∀ x : Tuple B [.elem], mapTuple e.toEquiv (mapTuple e.toEquiv.symm x) = x :=
    fun x ↦ by rw [← mapTuple_trans, Equiv.symm_trans_self, mapTuple_refl]
  refine ⟨Subgroup.ext fun σ ↦ ?_, Subgroup.ext fun σ ↦ ?_⟩
  · have hL : ∀ x, elemTupleEquiv B (Ψ σ (mapTuple e.toEquiv x)) =
        e.toEquiv (elemTupleEquiv A (σ x)) := fun x ↦ by
      change elemTupleEquiv B (mapTuple e.toEquiv
        (σ ((mapTuple e.toEquiv).symm (mapTuple e.toEquiv x)))) = _
      rw [(mapTuple e.toEquiv).symm_apply_apply, mapTuple_elemTupleEquiv]
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, strongLimitG]
    refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
    · have hx := h (mapTuple e.toEquiv x)
      rwa [hL x, mapTuple_elemTupleEquiv, sameClassRel_map_equiv e] at hx
    · rw [← hsym y, hL, mapTuple_elemTupleEquiv, sameClassRel_map_equiv e]
      exact h (mapTuple e.toEquiv.symm y)
  · simp only [Subgroup.mem_comap, strongLimitH, Subgroup.mem_map]
    have hconj : ∀ τ : Equiv.Perm A, Ψ (mapTupleHom [.elem] A τ) =
        mapTupleHom [.elem] B (Equiv.permCongr e.toEquiv τ) := fun τ ↦ Equiv.ext fun x ↦ by
      change mapTuple e.toEquiv (mapTuple τ ((mapTuple e.toEquiv).symm x)) = _
      rw [mapTuple_elem_symm, ← mapTuple_permCongr e.toEquiv τ, hsym]; rfl
    have hid : ∀ τ : Equiv.Perm B, Equiv.permCongr e.toEquiv (Equiv.permCongr e.toEquiv.symm τ) =
        τ := fun _ ↦ Equiv.ext fun _ ↦ by simp
    constructor
    · rintro ⟨τB, hτB, hτeq⟩; refine ⟨Equiv.permCongr e.toEquiv.symm τB,
        by rwa [← equiv_permCongr_autSubgroup e, hid], Ψ.injective (by rw [hconj, hid]; exact hτeq)⟩
    · rintro ⟨τA, hτA, rfl⟩; exact ⟨_, (equiv_permCongr_autSubgroup e τA).mpr hτA, (hconj τA).symm⟩

/-- On any structure `A` in `StrongLimitClass`, `strongLimitH A ≤ strongLimitG A`. -/
lemma strongLimitH_le_strongLimitG (A : Type u) [Fintype A] [TypedStructure colourGraphSig A]
    (hA : StrongLimitClass A) : strongLimitH A ≤ strongLimitG A := by
  rcases hA with ⟨n, _, ⟨e⟩⟩; let _ : TypedStructure colourGraphSig (Fin n × Fin 4) := AnStruct n
  obtain ⟨hG, hH⟩ := strongLimit_iso_commute e; rw [← hG, ← hH]; refine Subgroup.comap_mono ?_
  rintro _ ⟨τ, hτ, rfl⟩ x; rw [anStruct_sameClassRel_iff]
  change (elemTupleEquiv (Fin n × Fin 4) (mapTuple τ x)).1 = (elemTupleEquiv (Fin n × Fin 4) x).1
  rw [mapTuple_elemTupleEquiv]; exact anStruct_autSubgroup_pres_first hτ _

/-! ### `FO` Generating-Set Formula for `strongLimitG` -/

private def rel2Terms {sig : TypedRelSig.{0}} {Δ Γ} (t₁ t₂ : FPOrdTerm sig Δ Γ .elem) :
    ∀ i : Fin ([VarSort.elem, VarSort.elem].length),
      FPOrdTerm sig Δ Γ ([VarSort.elem, VarSort.elem][i])
  | ⟨0, _⟩ => t₁ | ⟨1, _⟩ => t₂
private lemma rel2Terms_isFrag {a₁ a₂ : Bool} {sig : TypedRelSig.{0}} {Δ Γ}
    {t₁ t₂ : FPOrdTerm sig Δ Γ .elem} (h₁ : IsFragTerm a₁ a₂ t₁) (h₂ : IsFragTerm a₁ a₂ t₂) :
    ∀ i : Fin ([VarSort.elem, VarSort.elem].length), IsFragTerm a₁ a₂ (rel2Terms t₁ t₂ i)
  | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₂
private lemma eval_colourPreordFormula {A : Type u} [Fintype A] [TypedStructure colourGraphSig A]
    {Δ Γ} (I : PredAssign A Δ) (t₁ t₂ : FPOrdTerm colourGraphSig Δ Γ .elem) (v : Tuple A Γ) :
    evalFormula A I (.rel rPreord (rel2Terms t₁ t₂)) v ↔
      colourPreord A (evalElem I t₁ v) (evalElem I t₂ v) := by
  rw [evalFormula_rel, show (fun i ↦ evalTerm A I (rel2Terms t₁ t₂ i) v) =
      (tupleReplicateElemEquiv A 2).symm ![evalElem I t₁ v, evalElem I t₂ v] by
    ext i; fin_cases i <;> rfl]; rfl

/-- Explicit `FO` (hence `FPC`) formula `φ_G(p, q, s, t)` defining a generating set for
`strongLimitG` (`limits.tex:113-121`). -/
def strongLimitGFormula : FPOrdFormula colourGraphSig [] [.elem, .elem, .elem, .elem] :=
  .and (.rel rPreord (rel2Terms (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)))
    (.and (.rel rPreord (rel2Terms (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩)))
      transpositionFormula)
lemma strongLimitGFormula_isFO : IsFO strongLimitGFormula :=
  ⟨rel2Terms_isFrag trivial trivial, ⟨rel2Terms_isFrag trivial trivial, transpositionFormula_isFO⟩⟩
lemma strongLimitGFormula_isFPC : IsFPC strongLimitGFormula := strongLimitGFormula_isFO.toIsFPC

private lemma strongLimitGFormula_definedPermSet {A : Type u} [Fintype A] [DecidableEq A]
    [TypedStructure colourGraphSig A] :
    definedPermSet (wp := [.elem, .elem]) (wt := [.elem])
        (evalFormula A PredAssign.nil strongLimitGFormula) =
      {σ | ∃ a b : A, colourPreord A a b ∧ colourPreord A b a ∧
        σ = mapTupleHom [.elem] A (Equiv.swap a b)} := by
  have heval : ∀ (a b : A) (s t : Tuple A [.elem]),
      evalFormula A PredAssign.nil strongLimitGFormula
          (appendTuple (elemCons a (elemCons b nilTuple)) (appendTuple s t)) ↔
        colourPreord A a b ∧ colourPreord A b a ∧ mapTupleHom [.elem] A (Equiv.swap a b) s = t :=
    fun a b s t ↦ by
      dsimp only [strongLimitGFormula]
      rw [evalFormula_and, evalFormula_and, eval_colourPreordFormula, eval_colourPreordFormula]
      simp only [evalElem, evalTerm_var]
      have h0 : appendTuple (elemCons a (elemCons b nilTuple)) (appendTuple s t) ⟨0, by decide⟩ =
          a := by rw [appendTuple_apply_left _ _ _ (by decide)]; rfl
      have h1 : appendTuple (elemCons a (elemCons b nilTuple)) (appendTuple s t) ⟨1, by decide⟩ =
          b := by rw [appendTuple_apply_left _ _ _ (by decide)]; rfl
      rw [h0, h1, eval_transpositionFormula_iff (sig := colourGraphSig)]
  ext σ; simp only [mem_definedPermSet_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨p₀, hp⟩; let a : A := p₀ ⟨0, by decide⟩; let b : A := p₀ ⟨1, by decide⟩
    have hp₀ : p₀ = elemCons a (elemCons b nilTuple) := by ext i; fin_cases i <;> rfl
    have hst := (hp ((elemTupleEquiv A).symm a) (σ ((elemTupleEquiv A).symm a))).mpr rfl
    dsimp only at hst; rw [hp₀, heval] at hst; exact ⟨a, b, hst.1, hst.2.1,
      isPermGraph_unique hp fun s t ↦ by rw [hp₀, heval]; simp [hst.1, hst.2.1]⟩
  · rintro ⟨a, b, hab, hba, rfl⟩
    exact ⟨elemCons a (elemCons b nilTuple), fun s t ↦ (heval a b s t).trans (by simp [hab, hba])⟩
private lemma perm_fin_mem_closure_swaps {n : ℕ} (σ : Equiv.Perm (Fin n × Fin 4))
    (hpres : ∀ x, (σ x).1 = x.1) :
    σ ∈ Subgroup.closure
      {τ : Equiv.Perm (Fin n × Fin 4) | ∃ a b : Fin n × Fin 4, a.1 = b.1 ∧ τ = Equiv.swap a b} := by
  classical
  let S : Set (Equiv.Perm (Fin n × Fin 4)) :=
    {ρ | ∃ a b : Fin n × Fin 4, a.1 = b.1 ∧ ρ = Equiv.swap a b}
  have hrec : ∀ k : ℕ, ∀ τ : Equiv.Perm (Fin n × Fin 4),
      (Finset.univ.filter fun y ↦ τ y ≠ y).card ≤ k →
      (∀ y, (τ y).1 = y.1) → τ ∈ Subgroup.closure S := fun k ↦ by
    induction k with
    | zero =>
      intro τ hk _; have h1 : τ = 1 := Equiv.ext fun y ↦ by_contra fun (hne : τ y ≠ y) ↦ by
        have hpos : 0 < (Finset.univ.filter fun y ↦ τ y ≠ y).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩⟩
        omega
      exact h1 ▸ one_mem _
    | succ k ih =>
      intro τ hk hτ_pres; by_cases h1 : ∀ y, τ y = y
      · exact (Equiv.ext h1 : τ = 1) ▸ one_mem _
      · push Not at h1; obtain ⟨x, hx⟩ := h1; let s := Equiv.swap x (τ⁻¹ x)
        have hxeq : x.1 = (τ⁻¹ x).1 := by
          have := hτ_pres (τ⁻¹ x); rwa [show τ (τ⁻¹ x) = x from τ.apply_symm_apply x] at this
        have hxB : x ∈ Finset.univ.filter fun y ↦ τ y ≠ y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        have hsub : (Finset.univ.filter fun y ↦ (τ * s) y ≠ y) ⊆
            (Finset.univ.filter fun y ↦ τ y ≠ y).erase x := fun y hy ↦ by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have hyx : y ≠ x := fun h ↦ hy (by
            change τ (Equiv.swap x (τ⁻¹ x) y) = y
            rw [h, Equiv.swap_apply_left]; exact τ.apply_symm_apply x)
          refine ⟨hyx, fun hfix ↦ hy ?_⟩
          have hyinv : y ≠ τ⁻¹ x := fun h ↦ hx <| by
            have hτy : τ y = x := h ▸ τ.apply_symm_apply x; exact (hτy.symm.trans hfix) ▸ hfix
          change τ (Equiv.swap x (τ⁻¹ x) y) = y; rw [Equiv.swap_apply_of_ne_of_ne hyx hyinv, hfix]
        have hcard : (Finset.univ.filter fun y ↦ (τ * s) y ≠ y).card ≤ k :=
          (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hxB]; omega)
        have hs_pres : ∀ y, (s y).1 = y.1 := fun y ↦ by
          dsimp [s]; rw [Equiv.swap_apply_def]; split_ifs with h1' h2' <;> simp_all [eq_comm]
        rw [show τ = (τ * s) * s⁻¹ from (mul_inv_cancel_right τ s).symm]
        exact Subgroup.mul_mem _
          (ih (τ * s) hcard fun y ↦ by change (τ (s y)).1 = y.1; rw [hτ_pres, hs_pres])
          (inv_mem (Subgroup.subset_closure ⟨x, τ⁻¹ x, hxeq, rfl⟩))
  exact hrec _ σ le_rfl hpres

/-- `strongLimitGFormula` defines a generating set for `strongLimitG` on `StrongLimitClass`
(`limits.tex:110-121`). -/
theorem strongLimitGFormula_correct (A : Type u) [Fintype A] [TypedStructure colourGraphSig A]
    (hA : StrongLimitClass A) :
    groupSpan (wp := [.elem, .elem]) (wt := [.elem])
        (evalFormula A PredAssign.nil strongLimitGFormula) = strongLimitG A := by
  classical
  rcases hA with ⟨n, _, ⟨e⟩⟩
  let _ : TypedStructure colourGraphSig (Fin n × Fin 4) := AnStruct n
  rw [groupSpan_def, strongLimitGFormula_definedPermSet]; apply le_antisymm
  · rw [Subgroup.closure_le]; rintro _ ⟨a, b, hab, hba, rfl⟩ x
    have hsc := (sameColour_iff_sameClassRel_of_an e a b).mp ⟨hab, hba⟩
    change SameClassRel A (Equiv.swap a b (elemTupleEquiv A x)) (elemTupleEquiv A x)
    by_cases hxa : elemTupleEquiv A x = a
    · rw [hxa, Equiv.swap_apply_left]; exact ⟨fun z ↦ (hsc.1 z).symm, fun z ↦ (hsc.2 z).symm⟩
    · by_cases hxb : elemTupleEquiv A x = b
      · rw [hxb, Equiv.swap_apply_right]; exact hsc
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  · intro σ hσ
    let Φ : Equiv.Perm (Fin n × Fin 4) ≃* Equiv.Perm (Tuple A [.elem]) :=
      (Equiv.permCongrHom e.toEquiv.symm).trans (permElemTupleIso A)
    let τ : Equiv.Perm (Fin n × Fin 4) := Φ.symm σ
    have hτ_pres : ∀ x : Fin n × Fin 4, (τ x).1 = x.1 := fun x ↦ by
      have hsc := hσ ((elemTupleEquiv A).symm (e.toEquiv.symm x))
      rwa [Equiv.apply_symm_apply, ← sameClassRel_map_equiv e, e.toEquiv.apply_symm_apply,
        anStruct_sameClassRel_iff] at hsc
    have hmap := Subgroup.mem_map_of_mem Φ.toMonoidHom (perm_fin_mem_closure_swaps τ hτ_pres)
    change Φ (Φ.symm σ) ∈ Subgroup.map Φ.toMonoidHom _ at hmap
    rw [Φ.apply_symm_apply, MonoidHom.map_closure] at hmap; refine Subgroup.closure_mono ?_ hmap
    rintro _ ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩; have hpre : ∀ u v : Fin n × Fin 4, u.1 = v.1 →
        colourPreord A (e.toEquiv.symm u) (e.toEquiv.symm v) := fun u v huv ↦ by
      rw [← colourPreord_map_equiv e, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply,
        anStruct_colourPreord]; exact le_of_eq huv
    refine ⟨e.toEquiv.symm a, e.toEquiv.symm b, hpre a b hab, hpre b a hab.symm, ?_⟩
    change mapTupleHom [.elem] A (Equiv.permCongr e.toEquiv.symm (Equiv.swap a b)) = _
    congr 1; ext y; rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.swap_apply_def,
      Equiv.swap_apply_def]
    simp only [apply_ite e.toEquiv.symm, e.toEquiv.eq_symm_apply, e.toEquiv.symm_apply_apply]

/-! ### `FPC` Witnessed Accessibility (`strongLimitAccessFormula`) -/

/-- Extended signature `sigExtendRel colourGraphSig [.elem, .elem]` carrying the second-order
permutation-graph predicate variable `X`. -/
abbrev colourGraphExtSig : TypedRelSig.{0} := sigExtendRel colourGraphSig [.elem, .elem]

private abbrev toPerm4 {m : ℕ} (σ : Equiv.Perm (Tuple (Fin m × Fin 4) [.elem])) :
    Equiv.Perm (Fin m × Fin 4) := (permElemTupleIso (Fin m × Fin 4)).symm σ
private abbrev extStruct {A : Type u} [Fintype A] [TypedStructure colourGraphSig A]
    (σ : Equiv.Perm (Tuple A [.elem])) : TypedStructure colourGraphExtSig A :=
  structExtendRel (permGraphTuple σ)
private abbrev anExtStruct (m : ℕ) (σ : Equiv.Perm (Tuple (Fin m × Fin 4) [.elem])) :
    TypedStructure colourGraphExtSig (Fin m × Fin 4) :=
  @structExtendRel colourGraphSig (Fin m × Fin 4) _ (AnStruct m) [.elem, .elem] (permGraphTuple σ)
private def extPreord {Δ Γ} (t₁ t₂ : FPOrdTerm colourGraphExtSig Δ Γ .elem) :
    FPOrdFormula colourGraphExtSig Δ Γ := .rel (Sum.inl rPreord) (rel2Terms t₁ t₂)
private def extEdge {Δ Γ} (t₁ t₂ : FPOrdTerm colourGraphExtSig Δ Γ .elem) :
    FPOrdFormula colourGraphExtSig Δ Γ := .rel (Sum.inl (.edge, ⟨rfl⟩)) (rel2Terms t₁ t₂)
private def extPerm {Δ Γ} (t₁ t₂ : FPOrdTerm colourGraphExtSig Δ Γ .elem) :
    FPOrdFormula colourGraphExtSig Δ Γ := .rel (Sum.inr ⟨⟨rfl⟩⟩) (rel2Terms t₁ t₂)
private lemma rel2Terms_eval_eq {sig : TypedRelSig.{0}} {A : Type u} [Fintype A]
    [TypedStructure sig A] {Δ Γ} (I : PredAssign A Δ)
    (t₁ t₂ : FPOrdTerm sig Δ Γ .elem) (v : Tuple A Γ) :
    (fun i ↦ evalTerm A I (rel2Terms t₁ t₂ i) v) =
      (tupleReplicateElemEquiv A 2).symm ![evalElem I t₁ v, evalElem I t₂ v] := by
  ext i; fin_cases i <;> rfl
private lemma eval_extPreord {A : Type u} [Fintype A] [TypedStructure colourGraphSig A]
    {σ : Equiv.Perm (Tuple A [.elem])} {Δ Γ} (I : PredAssign A Δ)
    (t₁ t₂ : FPOrdTerm colourGraphExtSig Δ Γ .elem) (v : Tuple A Γ) :
    @evalFormula colourGraphExtSig A _ (extStruct σ) Δ Γ I (extPreord t₁ t₂) v ↔
      colourPreord A (@evalElem colourGraphExtSig A _ (extStruct σ) Δ Γ I t₁ v)
        (@evalElem colourGraphExtSig A _ (extStruct σ) Δ Γ I t₂ v) := by
  let _ := extStruct σ; change TypedStructure.interp (sig := colourGraphExtSig)
    (Sum.inl rPreord : colourGraphExtSig.Rel [.elem, .elem])
    (fun i ↦ evalTerm A I (rel2Terms t₁ t₂ i) v) ↔ _; rw [rel2Terms_eval_eq]; rfl
private lemma eval_extEdge {A : Type u} [Fintype A] [TypedStructure colourGraphSig A]
    {σ : Equiv.Perm (Tuple A [.elem])} {Δ Γ} (I : PredAssign A Δ)
    (t₁ t₂ : FPOrdTerm colourGraphExtSig Δ Γ .elem) (v : Tuple A Γ) :
    @evalFormula colourGraphExtSig A _ (extStruct σ) Δ Γ I (extEdge t₁ t₂) v ↔
      colourEdge A (@evalElem colourGraphExtSig A _ (extStruct σ) Δ Γ I t₁ v)
        (@evalElem colourGraphExtSig A _ (extStruct σ) Δ Γ I t₂ v) := by
  let _ := extStruct σ; change TypedStructure.interp (sig := colourGraphExtSig)
    (Sum.inl (.edge, ⟨rfl⟩) : colourGraphExtSig.Rel [.elem, .elem])
    (fun i ↦ evalTerm A I (rel2Terms t₁ t₂ i) v) ↔ _; rw [rel2Terms_eval_eq]; rfl
private lemma eval_extPerm {A : Type u} [Fintype A] [TypedStructure colourGraphSig A]
    {σ : Equiv.Perm (Tuple A [.elem])} {Δ Γ} (I : PredAssign A Δ)
    (t₁ t₂ : FPOrdTerm colourGraphExtSig Δ Γ .elem) (v : Tuple A Γ) :
    @evalFormula colourGraphExtSig A _ (extStruct σ) Δ Γ I (extPerm t₁ t₂) v ↔
      elemTupleEquiv A (σ ((elemTupleEquiv A).symm
        (@evalElem colourGraphExtSig A _ (extStruct σ) Δ Γ I t₁ v))) =
        (@evalElem colourGraphExtSig A _ (extStruct σ) Δ Γ I t₂ v) := by
  let _ := extStruct σ
  let xs : Tuple A [.elem, .elem] := fun i ↦ evalTerm A I (rel2Terms t₁ t₂ i) v
  have hxs : xs = appendTuple ((elemTupleEquiv A).symm (evalElem I t₁ v))
      ((elemTupleEquiv A).symm (evalElem I t₂ v)) := by
    ext i; fin_cases i <;> first | (rw [appendTuple_apply_left _ _ _ (by decide)]; rfl) |
      (rw [appendTuple_apply_right _ _ _ (by decide)]; rfl)
  change permGraphTuple σ (cast _ xs) ↔ _
  rw [cast_eq, hxs, permGraphTuple_append, (elemTupleEquiv A).eq_symm_apply]
private def rankPredTerms {Δ Γ} :
    ∀ i : Fin (([VarSort.numb, VarSort.elem] :: Δ)[0]).length,
      FPOrdTerm colourGraphExtSig ([VarSort.numb, VarSort.elem] :: Δ)
        (.elem :: .numb :: ([VarSort.numb, VarSort.elem] ++ Γ))
        (([VarSort.numb, VarSort.elem] :: Δ)[0][i])
  | ⟨0, _⟩ => .var ⟨1, by simp⟩ | ⟨1, _⟩ => .var ⟨0, by simp⟩
private def rankStep {Δ Γ} :
    FPOrdFormula colourGraphExtSig ([VarSort.numb, VarSort.elem] :: Δ)
      ([VarSort.numb, VarSort.elem] ++ Γ) :=
  .or (.and (.all .numb (.leNumb (.var ⟨1, by simp⟩) (.var ⟨0, by simp⟩)))
      (.all .elem (.imp (extPreord (.var ⟨0, by simp⟩) (.var ⟨2, by simp⟩))
        (extPreord (.var ⟨2, by simp⟩) (.var ⟨0, by simp⟩)))))
    (.ex .numb (.ex .elem (.and
      (.and (ltNumb (.var ⟨1, by simp⟩) (.var ⟨2, by simp⟩))
        (.all .numb (.imp (ltNumb (.var ⟨2, by simp⟩) (.var ⟨0, by simp⟩))
          (.leNumb (.var ⟨3, by simp⟩) (.var ⟨0, by simp⟩)))))
      (.and (.predVar ⟨0, Nat.succ_pos _⟩ rankPredTerms)
        (.and (extPreord (.var ⟨0, by simp⟩) (.var ⟨3, by simp⟩))
          (.and (.not (extPreord (.var ⟨3, by simp⟩) (.var ⟨0, by simp⟩)))
            (.all .elem (.imp (.and (extPreord (.var ⟨1, by simp⟩) (.var ⟨0, by simp⟩))
                (.and (.not (extPreord (.var ⟨0, by simp⟩) (.var ⟨1, by simp⟩)))
                  (extPreord (.var ⟨0, by simp⟩) (.var ⟨4, by simp⟩))))
              (extPreord (.var ⟨4, by simp⟩) (.var ⟨0, by simp⟩))))))))))
private lemma rankStep_isFO {Δ Γ} : IsFO (rankStep (Δ := Δ) (Γ := Γ)) :=
  ⟨⟨⟨trivial, trivial⟩, ⟨rel2Terms_isFrag trivial trivial, rel2Terms_isFrag trivial trivial⟩⟩,
    ⟨isFrag_ltNumb trivial trivial, ⟨isFrag_ltNumb trivial trivial, trivial, trivial⟩⟩,
    (fun i ↦ by fin_cases i <;> trivial), rel2Terms_isFrag trivial trivial,
    rel2Terms_isFrag trivial trivial, ⟨⟨rel2Terms_isFrag trivial trivial,
      rel2Terms_isFrag trivial trivial, rel2Terms_isFrag trivial trivial⟩,
      rel2Terms_isFrag trivial trivial⟩⟩

/-- Inductive `ifp` formula `Rank(r, x)` expressing that `r` equals the 0-based colour-class rank
of element `x` (`limits.tex:128-134`). -/
def rankFormula {Δ Γ} (tr : FPOrdTerm colourGraphExtSig Δ Γ .numb)
    (tx : FPOrdTerm colourGraphExtSig Δ Γ .elem) : FPOrdFormula colourGraphExtSig Δ Γ :=
  .ifp [.numb, .elem] rankStep fun i ↦ match i with | ⟨0, _⟩ => tr | ⟨1, _⟩ => tx

private lemma rankFormula_isFP {Δ Γ} {tr : FPOrdTerm colourGraphExtSig Δ Γ .numb}
    {tx : FPOrdTerm colourGraphExtSig Δ Γ .elem}
    (htr : IsFragTerm true false tr) (htx : IsFragTerm true false tx) :
    IsFP (rankFormula tr tx) :=
  ⟨rfl, rankStep_isFO.toIsFP, fun i ↦ by fin_cases i <;> assumption⟩
private lemma eval_extPreord_anStruct {m : ℕ}
    {σ : Equiv.Perm (Tuple (Fin m × Fin 4) [.elem])} {Δ Γ} (I : PredAssign (Fin m × Fin 4) Δ)
    (t₁ t₂ : FPOrdTerm colourGraphExtSig Δ Γ .elem) (v : Tuple (Fin m × Fin 4) Γ) :
    @evalFormula colourGraphExtSig (Fin m × Fin 4) _ (anExtStruct m σ) Δ Γ I
        (extPreord t₁ t₂) v ↔
      (@evalElem colourGraphExtSig (Fin m × Fin 4) _ (anExtStruct m σ) Δ Γ I t₁ v).1.val ≤
      (@evalElem colourGraphExtSig (Fin m × Fin 4) _ (anExtStruct m σ) Δ Γ I t₂ v).1.val := by
  let _ : TypedStructure colourGraphSig (Fin m × Fin 4) := AnStruct m
  rw [eval_extPreord, anStruct_colourPreord]; rfl
private lemma eval_rankFormula_anStruct {m : ℕ} (hm : 1 ≤ m)
    (σ : Equiv.Perm (Tuple (Fin m × Fin 4) [.elem])) {Δ Γ} (I : PredAssign (Fin m × Fin 4) Δ)
    (tr : FPOrdTerm colourGraphExtSig Δ Γ .numb)
    (tx : FPOrdTerm colourGraphExtSig Δ Γ .elem) (v : Tuple (Fin m × Fin 4) Γ) :
    @evalFormula colourGraphExtSig (Fin m × Fin 4) _ (anExtStruct m σ) Δ Γ I
        (rankFormula tr tx) v ↔
      (numbFin (@evalTerm colourGraphExtSig (Fin m × Fin 4) _ (anExtStruct m σ)
        Δ Γ .numb I tr v)).val =
        (@evalElem colourGraphExtSig (Fin m × Fin 4) _ (anExtStruct m σ) Δ Γ I tx v).1.val := by
  let _ : TypedStructure colourGraphSig (Fin m × Fin 4) := AnStruct m
  let _ : TypedStructure colourGraphExtSig (Fin m × Fin 4) := anExtStruct m σ
  let F : (Tuple (Fin m × Fin 4) [.numb, .elem] → Prop) → Tuple (Fin m × Fin 4) [.numb, .elem] →
      Prop := fun X a ↦ evalFormula (Fin m × Fin 4) (PredAssign.cons X I) rankStep (appendTuple a v)
  have hstep_iff : ∀ (X : Tuple (Fin m × Fin 4) [.numb, .elem] → Prop)
      (a : Tuple (Fin m × Fin 4) [.numb, .elem]), F X a ↔
        ((numbFin (a ⟨0, by decide⟩)).val = 0 ∧ (a ⟨1, by decide⟩ : Fin m × Fin 4).1.val = 0) ∨
        (∃ (r' : SortVal (Fin m × Fin 4) .numb) (y : Fin m × Fin 4),
          (numbFin (a ⟨0, by decide⟩)).val = (numbFin r').val + 1 ∧
            X (consTuple (s := .numb) r' (elemCons y nilTuple)) ∧
            (a ⟨1, by decide⟩ : Fin m × Fin 4).1.val = y.1.val + 1) := fun X a ↦ by
    have ha0 : ∀ h, appendTuple a v ⟨0, h⟩ = a ⟨0, by decide⟩ :=
      fun _ ↦ by rw [appendTuple_apply_left a v _ (by simp)]; rfl
    have ha1 : ∀ h, appendTuple a v ⟨1, h⟩ = (a ⟨1, by decide⟩ : Fin m × Fin 4) :=
      fun _ ↦ by rw [appendTuple_apply_left a v _ (by simp)]; rfl
    have hXeq : ∀ (r' : SortVal (Fin m × Fin 4) .numb) (y : SortVal (Fin m × Fin 4) .elem),
        (fun i ↦ evalTerm (Fin m × Fin 4) (PredAssign.cons X I) (rankPredTerms i)
          (consTuple y (consTuple r' (appendTuple a v)))) =
          consTuple (s := .numb) r' (elemCons y nilTuple) := fun _ _ ↦ by ext i; fin_cases i <;> rfl
    dsimp only [F, rankStep]
    simp only [evalFormula_or, evalFormula_and, evalFormula_ex, evalFormula_all, evalFormula_imp,
      evalFormula_not, evalFormula_leNumb, evalFormula_ltNumb, evalFormula_predVar,
      eval_extPreord_anStruct, evalElem, evalTerm_var, consTuple_at_zero, consTuple_at_succ,
      predAssign_cons_at_zero, ha0, ha1]
    refine ⟨?_, ?_⟩
    · rintro (⟨hr0, hx0⟩ | ⟨r', y, ⟨hrlt, hrs⟩, hX, hyx, hxy, hmin⟩)
      · have h0 := hr0 (mkNumb ⟨0, Nat.succ_pos _⟩); simp only [numbFin_mkNumb] at h0
        exact Or.inl ⟨by omega, Nat.eq_zero_of_le_zero (hx0 (⟨0, hm⟩, 0) (Nat.zero_le _))⟩
      · have hs := hrs (mkNumb ⟨(numbFin r').val + 1,
          lt_of_le_of_lt hrlt (numbFin (a ⟨0, by decide⟩)).isLt⟩)
        simp only [numbFin_mkNumb] at hs; have hle := hmin (⟨(y : Fin m × Fin 4).1.val + 1,
          lt_of_le_of_lt (by omega) (a ⟨1, by decide⟩ : Fin m × Fin 4).1.isLt⟩, 0) (by
          dsimp only; exact ⟨Nat.le_succ _, not_le_of_gt (Nat.lt_succ_self _), by omega⟩)
        change (a ⟨1, by decide⟩ : Fin m × Fin 4).1.val ≤ _ at hle; dsimp only at hle
        exact Or.inr ⟨r', y, by have := hs (Nat.lt_succ_self _); omega,
          (congrArg X (hXeq r' y)).mp hX, by omega⟩
    · rintro (⟨hr0, hx0⟩ | ⟨r', y, _, hX, _⟩)
      · exact Or.inl ⟨fun _ ↦ by omega, fun _ _ ↦ by omega⟩
      · exact Or.inr ⟨r', y, ⟨by omega, fun _ _ ↦ by omega⟩, (congrArg X (hXeq r' y)).mpr hX,
          by omega, by omega, fun _ _ ↦ by omega⟩
  have hiter : ∀ (k : ℕ) (a : Tuple (Fin m × Fin 4) [.numb, .elem]),
      ifpIter F k a ↔ (numbFin (a ⟨0, by decide⟩)).val = (a ⟨1, by decide⟩ : Fin m × Fin 4).1.val ∧
        (a ⟨1, by decide⟩ : Fin m × Fin 4).1.val < k := fun k ↦ by
    induction k with
    | zero => intro a; change False ↔ _; simp
    | succ k ih =>
      intro a; change (ifpIter F k a ∨ F (ifpIter F k) a) ↔ _; rw [ih a, hstep_iff]
      refine ⟨?_, fun ⟨hrx, hxk⟩ ↦ ?_⟩
      · rintro (⟨hrx, hxk⟩ | ⟨hr0, hx0⟩ | ⟨r', y, _, hX, _⟩)
        · exact ⟨hrx, Nat.lt_succ_of_lt hxk⟩
        · exact ⟨hr0.trans hx0.symm, by omega⟩
        · rw [ih] at hX; change (numbFin r').val = y.1.val ∧ y.1.val < k at hX; omega
      · by_cases hxlt : (a ⟨1, by decide⟩ : Fin m × Fin 4).1.val < k
        · exact Or.inl ⟨hrx, hxlt⟩
        · rcases k with _ | k'; · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          have hk' : k' < Fintype.card (Fin m × Fin 4) + 1 := by simp; omega
          refine Or.inr (Or.inr ⟨mkNumb ⟨k', hk'⟩,
            (⟨k', by have := (a ⟨1, by decide⟩ : Fin m × Fin 4).1.isLt; omega⟩, 0),
            by simp only [numbFin_mkNumb]; omega, ?_, by change _ = k' + 1; omega⟩)
          rw [ih]; change (numbFin (mkNumb ⟨k', hk'⟩)).val = k' ∧ k' < k' + 1
          simp only [numbFin_mkNumb]; exact ⟨trivial, Nat.lt_succ_self k'⟩
  have hlt : (@evalElem colourGraphExtSig (Fin m × Fin 4) _ _ Δ Γ I tx v).1.val <
      Fintype.card (Tuple (Fin m × Fin 4) [.numb, .elem]) :=
    lt_of_lt_of_le (@evalElem colourGraphExtSig (Fin m × Fin 4) _ _ Δ Γ I tx v).1.isLt <|
      (by simp; omega : m ≤ Fintype.card (Fin m × Fin 4)).trans (Fintype.card_le_of_injective
        (fun x ↦ consTuple (s := .numb) (mkNumb ⟨0, Nat.succ_pos _⟩) (elemCons x nilTuple))
        fun _ _ h ↦ congrFun h ⟨1, by decide⟩)
  dsimp only [rankFormula]; rw [evalFormula_ifp (Fin m × Fin 4)]; refine (hiter _ _).trans ?_
  change (numbFin (evalTerm (Fin m × Fin 4) I tr v)).val =
      (evalElem I tx v).1.val ∧ (evalElem I tx v).1.val < _ ↔ _; simp only [hlt, and_true]

/-- Explicit `FP` (hence `FPC`) formula `φ_∈(μ₀, μ₁, μ₂, X)` witnessing `3`-accessibility of
`strongLimitH` from `strongLimitG` on `StrongLimitClass` (`limits.tex:128-134`). -/
def strongLimitAccessFormula : FPOrdFormula colourGraphExtSig [] [.numb, .numb, .numb] :=
  let nz2 : FPOrdFormula colourGraphExtSig [] [.elem, .elem, .numb, .numb, .numb] :=
    .ex .numb (ltNumb (.var ⟨0, by decide⟩) (.var ⟨3, by decide⟩))
  let nz3 : FPOrdFormula colourGraphExtSig [] [.elem, .elem, .numb, .numb, .numb] :=
    .ex .numb (ltNumb (.var ⟨0, by decide⟩) (.var ⟨4, by decide⟩))
  let inPrefixX : FPOrdFormula colourGraphExtSig [] [.elem, .elem, .numb, .numb, .numb] :=
    .or nz2 (.or nz3 (.ex .numb (.and (rankFormula (.var ⟨0, by decide⟩) (.var ⟨2, by decide⟩))
      (.leNumb (.var ⟨0, by decide⟩) (.var ⟨5, by decide⟩)))))
  let inPrefixY : FPOrdFormula colourGraphExtSig [] [.elem, .elem, .numb, .numb, .numb] :=
    .or nz2 (.or nz3 (.ex .numb (.and (rankFormula (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))
      (.leNumb (.var ⟨0, by decide⟩) (.var ⟨5, by decide⟩)))))
  let edgePres :
      FPOrdFormula colourGraphExtSig [] [.elem, .elem, .elem, .elem, .numb, .numb, .numb] :=
    conjList [extPerm (.var ⟨3, by decide⟩) (.var ⟨1, by decide⟩),
      extPerm (.var ⟨2, by decide⟩) (.var ⟨0, by decide⟩),
      iffFormula (extEdge (.var ⟨3, by decide⟩) (.var ⟨2, by decide⟩))
        (extEdge (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩))]
  .all .elem (.all .elem (.imp (.and inPrefixX inPrefixY) (.ex .elem (.ex .elem edgePres))))
lemma strongLimitAccessFormula_isFP : IsFP strongLimitAccessFormula :=
  ⟨⟨⟨isFrag_ltNumb trivial trivial, isFrag_ltNumb trivial trivial,
      rankFormula_isFP trivial trivial, trivial, trivial⟩,
    ⟨isFrag_ltNumb trivial trivial, isFrag_ltNumb trivial trivial,
      rankFormula_isFP trivial trivial, trivial, trivial⟩⟩,
    ⟨rel2Terms_isFrag trivial trivial, rel2Terms_isFrag trivial trivial,
      isFrag_iffFormula (rel2Terms_isFrag trivial trivial) (rel2Terms_isFrag trivial trivial),
      trivial⟩⟩
lemma strongLimitAccessFormula_isFPC : IsFPC strongLimitAccessFormula :=
  strongLimitAccessFormula_isFP.toIsFPC

private lemma eval_strongLimitAccessFormula_anStruct {m : ℕ} (hm : 1 ≤ m)
    (σ : Equiv.Perm (Tuple (Fin m × Fin 4) [.elem]))
    (i : Fin ((Fintype.card (Fin m × Fin 4)) ^ 3)) :
    @evalFormula colourGraphExtSig (Fin m × Fin 4) _ (anExtStruct m σ) []
        [.numb, .numb, .numb] PredAssign.nil strongLimitAccessFormula
        (natToNumbTuple (Fin m × Fin 4) 3 i.val) ↔
      ∀ x y : Fin m × Fin 4, x.1.val ≤ i.val → y.1.val ≤ i.val →
        (@colourEdge (Fin m × Fin 4) _ (AnStruct m) x y ↔
          @colourEdge (Fin m × Fin 4) _ (AnStruct m) (toPerm4 σ x) (toPerm4 σ y)) := by
  let _ : TypedStructure colourGraphSig (Fin m × Fin 4) := AnStruct m
  let _ : TypedStructure colourGraphExtSig (Fin m × Fin 4) := anExtStruct m σ
  set μ := natToNumbTuple (Fin m × Fin 4) 3 i.val; let n := Fintype.card (Fin m × Fin 4)
  have hval_expand : i.val = (n + 1) ^ 2 * (numbFin (μ ⟨0, by decide⟩)).val +
      (n + 1) * (numbFin (μ ⟨1, by decide⟩)).val + (numbFin (μ ⟨2, by decide⟩)).val := by
    have hμ0 : (tupleReplicateNumbEquiv _ 3 μ 0).val = (numbFin (μ ⟨0, by decide⟩)).val := by
      change (numbFin (cast _ (μ ⟨0, by decide⟩))).val = _; rw [cast_eq]
    have hμ1 : (tupleReplicateNumbEquiv _ 3 μ 1).val = (numbFin (μ ⟨1, by decide⟩)).val := by
      change (numbFin (cast _ (μ ⟨1, by decide⟩))).val = _; rw [cast_eq]
    have hμ2 : (tupleReplicateNumbEquiv _ 3 μ 2).val = (numbFin (μ ⟨2, by decide⟩)).val := by
      change (numbFin (cast _ (μ ⟨2, by decide⟩))).val = _; rw [cast_eq]
    have hsum := numbTupleVal_natToNumbTuple (A := Fin m × Fin 4) (k := 3) (m := i.val)
      (lt_of_lt_of_le i.isLt (Nat.pow_le_pow_left (Nat.le_succ n) 3))
    change tupleVal n (tupleReplicateNumbEquiv (Fin m × Fin 4) 3 μ) = i.val at hsum
    rw [tupleVal_succ, tupleVal_succ, tupleVal_succ, tupleVal_zero] at hsum
    change (n + 1) ^ 2 * (tupleReplicateNumbEquiv _ 3 μ 0).val +
      ((n + 1) ^ 1 * (tupleReplicateNumbEquiv _ 3 μ 1).val +
      ((n + 1) ^ 0 * (tupleReplicateNumbEquiv _ 3 μ 2).val + 0)) = i.val at hsum
    rw [hμ0, hμ1, hμ2, pow_zero, pow_one, one_mul, add_zero] at hsum; omega
  have hpre_iff : ∀ z : Fin m × Fin 4,
      (0 < (numbFin (μ ⟨0, by decide⟩)).val ∨ 0 < (numbFin (μ ⟨1, by decide⟩)).val ∨
        z.1.val ≤ (numbFin (μ ⟨2, by decide⟩)).val) ↔ z.1.val ≤ i.val := fun z ↦ by
    have hz := z.1.isLt; have hmn : m ≤ n := by simp [n]; omega
    rcases Nat.eq_zero_or_pos (numbFin (μ ⟨0, by decide⟩)).val with h0 | h0 <;>
      rcases Nat.eq_zero_or_pos (numbFin (μ ⟨1, by decide⟩)).val with h1 | h1
    · have hi : i.val = (numbFin (μ ⟨2, by decide⟩)).val := by rw [hval_expand, h0, h1]; simp
      exact ⟨fun h ↦ by rcases h with h | h | h <;> omega, fun h ↦ Or.inr (Or.inr (hi ▸ h))⟩
    · have := Nat.le_mul_of_pos_right (n + 1) h1
      exact iff_of_true (Or.inr (Or.inl h1)) (by omega)
    all_goals have := Nat.le_mul_of_pos_right ((n + 1) ^ 2) h0
    all_goals have := Nat.le_self_pow (by decide : 2 ≠ 0) (n + 1)
    all_goals exact iff_of_true (Or.inl h0) (by omega)
  have hnotz : ∀ a : Fin (n + 1),
      (∃ z : SortVal (Fin m × Fin 4) .numb, (numbFin z).val < a.val) ↔ 0 < a.val := fun a ↦
    ⟨fun ⟨_, hz⟩ ↦ Nat.lt_of_le_of_lt (Nat.zero_le _) hz, fun ha ↦ ⟨mkNumb ⟨0, Nat.succ_pos n⟩, ha⟩⟩
  have hrank_le : ∀ z : Fin m × Fin 4,
      (∃ r : SortVal (Fin m × Fin 4) .numb,
        (numbFin r).val = z.1.val ∧ (numbFin r).val ≤ (numbFin (μ ⟨2, by decide⟩)).val) ↔
      z.1.val ≤ (numbFin (μ ⟨2, by decide⟩)).val := fun z ↦
    ⟨fun ⟨_, hrz, hrle⟩ ↦ hrz ▸ hrle, fun hle ↦ ⟨mkNumb ⟨z.1.val, by
      have := z.1.isLt; simp only [Fintype.card_prod, Fintype.card_fin]; omega⟩, rfl, hle⟩⟩
  dsimp only [strongLimitAccessFormula]
  simp only [evalFormula_all, evalFormula_imp, evalFormula_and, evalFormula_or,
    evalFormula_ex, evalFormula_conjList, evalFormula_ltNumb, evalFormula_leNumb,
    eval_rankFormula_anStruct hm σ, evalElem, evalTerm_var, consTuple_at_zero, consTuple_at_succ,
    List.mem_cons, List.mem_nil_iff, or_false]
  constructor
  · intro h x y hx hy
    obtain ⟨x', y', hpx⟩ := h x y
      ⟨by simpa only [← hnotz, ← hrank_le x] using (hpre_iff x).mpr hx,
       by simpa only [← hnotz, ← hrank_le y] using (hpre_iff y).mpr hy⟩
    have h1 := hpx _ (Or.inl rfl); have h2 := hpx _ (Or.inr (Or.inl rfl))
    have h3 := hpx _ (Or.inr (Or.inr rfl))
    rw [eval_extPerm] at h1 h2; rw [evalFormula_iff, eval_extEdge, eval_extEdge] at h3
    change toPerm4 σ x = x' at h1; change toPerm4 σ y = y' at h2
    change @colourEdge (Fin m × Fin 4) _ (AnStruct m) x y ↔
      @colourEdge (Fin m × Fin 4) _ (AnStruct m) x' y' at h3; rw [h1, h2]; exact h3
  · refine fun h x y ⟨hx, hy⟩ ↦ ⟨toPerm4 σ x, toPerm4 σ y, fun _ hmem ↦ ?_⟩
    rcases hmem with rfl | rfl | rfl <;> first | (rw [eval_extPerm]; rfl) | {
      rw [evalFormula_iff, eval_extEdge, eval_extEdge]
      exact h x y ((hpre_iff x).mp (by simpa only [hnotz, hrank_le x] using hx))
        ((hpre_iff y).mp (by simpa only [hnotz, hrank_le y] using hy)) }
private lemma anStruct_g_pres_val {m : ℕ} {σ : Equiv.Perm (Tuple (Fin m × Fin 4) [.elem])}
    (hG : σ ∈ @strongLimitG (Fin m × Fin 4) _ (AnStruct m)) (z : Fin m × Fin 4) :
    (toPerm4 σ z).1 = z.1 := by
  have hsc := hG ((elemTupleEquiv _).symm z); rwa [anStruct_sameClassRel_iff] at hsc
private def AnChain (m i : ℕ) : Subgroup (Equiv.Perm (Tuple (Fin m × Fin 4) [.elem])) where
  carrier := {σ | σ ∈ @strongLimitG (Fin m × Fin 4) _ (AnStruct m) ∧
    ∀ x y : Fin m × Fin 4, x.1.val < i → y.1.val < i →
      (@colourEdge (Fin m × Fin 4) _ (AnStruct m) (toPerm4 σ x) (toPerm4 σ y) ↔
        @colourEdge (Fin m × Fin 4) _ (AnStruct m) x y)}
  one_mem' := ⟨(@strongLimitG (Fin m × Fin 4) _ (AnStruct m)).one_mem, fun _ _ _ _ ↦ by simp⟩
  mul_mem' {σ₁ σ₂} h₁ h₂ := ⟨(@strongLimitG (Fin m × Fin 4) _ (AnStruct m)).mul_mem h₁.1 h₂.1,
    fun x y hx hy ↦ by
      have h1 := fun z ↦ congrArg Fin.val (anStruct_g_pres_val h₂.1 z)
      rw [show toPerm4 (σ₁ * σ₂) = toPerm4 σ₁ * toPerm4 σ₂ from
        map_mul (permElemTupleIso _).symm σ₁ σ₂, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact (h₁.2 _ _ (h1 x ▸ hx) (h1 y ▸ hy)).trans (h₂.2 x y hx hy)⟩
  inv_mem' {σ} h :=
    have hinvG := (@strongLimitG (Fin m × Fin 4) _ (AnStruct m)).inv_mem h.1
    ⟨hinvG, fun x y hx hy ↦ by
      have h1 := fun z ↦ congrArg Fin.val (anStruct_g_pres_val hinvG z)
      have hb := (h.2 _ _ (h1 x ▸ hx) (h1 y ▸ hy)).symm
      rw [show toPerm4 σ⁻¹ = (toPerm4 σ)⁻¹ from map_inv (permElemTupleIso _).symm σ] at hb
      rwa [show toPerm4 σ ((toPerm4 σ)⁻¹ x) = x from (toPerm4 σ).apply_symm_apply x,
        show toPerm4 σ ((toPerm4 σ)⁻¹ y) = y from (toPerm4 σ).apply_symm_apply y] at hb⟩
private lemma anChain_zero (m : ℕ) :
    AnChain m 0 = @strongLimitG (Fin m × Fin 4) _ (AnStruct m) := by ext σ; simp [AnChain]
private lemma anChain_of_ge {m i : ℕ} (hi : m ≤ i) :
    AnChain m i = @strongLimitH (Fin m × Fin 4) _ (AnStruct m) := by
  let _ : TypedStructure colourGraphSig (Fin m × Fin 4) := AnStruct m
  ext σ; simp only [AnChain, Subgroup.mem_mk, strongLimitH, Subgroup.mem_map]; constructor
  · rintro ⟨hG, hE⟩; exact ⟨toPerm4 σ, (anStruct_mem_autSubgroup_iff _).mpr ⟨anStruct_g_pres_val hG,
      fun x y ↦ hE x y (x.1.isLt.trans_le hi) (y.1.isLt.trans_le hi)⟩,
      (permElemTupleIso _).apply_symm_apply σ⟩
  · rintro ⟨τ, hτ, rfl⟩; rw [anStruct_mem_autSubgroup_iff] at hτ
    refine ⟨fun x ↦ ?_, fun x y _ _ ↦ ?_⟩
    · rw [anStruct_sameClassRel_iff]
      change (elemTupleEquiv _ (mapTuple τ x)).1 = (elemTupleEquiv _ x).1
      rw [mapTuple_elemTupleEquiv]; exact hτ.1 _
    · rw [show toPerm4 (mapTupleHom [.elem] (Fin m × Fin 4) τ) = τ from
        (permElemTupleIso (Fin m × Fin 4)).symm_apply_apply τ]; exact hτ.2 x y
private lemma anChain_relIndex_le {m i : ℕ} (hm : 1 ≤ m) :
    (AnChain m (i + 1)).relIndex (AnChain m i) ≤ (4 * m) ^ 3 := by
  classical
  by_cases him : i < m
  · let a₀ : Fin m × Fin 4 := (⟨0, hm⟩, 0)
    let blockPerm : AnChain m i → Bool × Equiv.Perm (Fin 4) := fun ⟨σ, hσ⟩ ↦
      let π := toPerm4 σ
      (decide ((π a₀).2.val < 2), Equiv.ofBijective (fun c ↦ (π (⟨i, him⟩, c)).2) <|
        Finite.injective_iff_bijective.mp fun c₁ c₂ heq ↦ congrArg Prod.snd <| π.injective <|
          Prod.ext ((anStruct_g_pres_val hσ.1 (⟨i, him⟩, c₁)).trans
            (anStruct_g_pres_val hσ.1 (⟨i, him⟩, c₂)).symm) heq)
    let Q := ↥(AnChain m i) ⧸ (AnChain m (i + 1)).subgroupOf (AnChain m i)
    let g : Q → Bool × Equiv.Perm (Fin 4) := fun q ↦ blockPerm (Quotient.out q)
    have hginj : Function.Injective g := fun q₁ q₂ heq ↦ by
      let s₁ := Quotient.out q₁; let s₂ := Quotient.out q₂
      let π₁ := toPerm4 s₁.1; let π₂ := toPerm4 s₂.1; let ρ := π₁⁻¹ * π₂
      have h12 : (π₁ a₀).2.val < 2 ↔ (π₂ a₀).2.val < 2 := decide_eq_true_iff.symm.trans
        ((congrArg (· = true) (congrArg Prod.fst heq)).to_iff.trans decide_eq_true_iff)
      have hf : ∀ c : Fin 4, (π₁ (⟨i, him⟩, c)).2 = (π₂ (⟨i, him⟩, c)).2 :=
        fun c ↦ congrArg (fun p : Bool × Equiv.Perm (Fin 4) ↦ p.2 c) heq
      have hρ_pres : ∀ x, (ρ x).1 = x.1 := fun x ↦ by
        have h1 := anStruct_g_pres_val s₁.2.1 (ρ x); change (π₁ (π₁⁻¹ (π₂ x))).1 = _ at h1
        rw [show π₁ (π₁⁻¹ (π₂ x)) = π₂ x from π₁.apply_symm_apply _] at h1
        exact h1.symm.trans (anStruct_g_pres_val s₂.2.1 x)
      have hside (s : AnChain m i) (z : Fin m × Fin 4) (hz : z.1.val < i) :
          (toPerm4 s.1 z).2.val < 2 ↔ ((toPerm4 s.1 a₀).2.val < 2 ↔ z.2.val < 2) := by
        have h := s.2.2 a₀ z (Nat.lt_of_le_of_lt (Nat.zero_le _) hz) hz
        simp only [anStruct_colourEdge, a₀, Fin.val_zero] at h; dsimp only [a₀]; omega
      have hρ_lt2 (x : Fin m × Fin 4) (hx : x.1.val < i + 1) : (ρ x).2.val < 2 ↔ x.2.val < 2 := by
        by_cases hxi : x.1.val = i
        · have he : π₂ x = π₁ x := by
            rw [show x = (⟨i, him⟩, x.2) from Prod.ext (Fin.ext hxi) rfl]
            exact Prod.ext ((anStruct_g_pres_val s₂.2.1 _).trans
              (anStruct_g_pres_val s₁.2.1 _).symm) (hf x.2).symm
          rw [show ρ x = x by change π₁⁻¹ (π₂ x) = x; rw [he]; simp]
        · have h1 := hside s₁ (ρ x) (by rw [hρ_pres x]; omega); have h2 := hside s₂ x (by omega)
          rw [show toPerm4 s₁.1 (ρ x) = π₂ x from π₁.apply_symm_apply (π₂ x)] at h1; tauto
      have hmem : s₁.1⁻¹ * s₂.1 ∈ AnChain m (i + 1) := by
        refine ⟨((AnChain m i).mul_mem ((AnChain m i).inv_mem s₁.2) s₂.2).1, fun x y hx hy ↦ ?_⟩
        rw [show toPerm4 (s₁.1⁻¹ * s₂.1) = ρ from by
          dsimp only [toPerm4, ρ, π₁, π₂]; rw [map_mul, map_inv]]
        simp only [anStruct_colourEdge]; have := hρ_lt2 x hx; have := hρ_lt2 y hy; omega
      have hq : (QuotientGroup.mk s₁ : Q) = QuotientGroup.mk s₂ := QuotientGroup.eq.mpr hmem
      change Quotient.mk _ (Quotient.out q₁) = Quotient.mk _ (Quotient.out q₂) at hq
      rwa [Quotient.out_eq, Quotient.out_eq] at hq
    have h48 : Nat.card (Bool × Equiv.Perm (Fin 4)) = 48 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_perm,
        Fintype.card_fin]; decide
    exact ((Nat.card_le_card_of_injective g hginj).trans_eq h48).trans
      (by have : 4 ^ 3 ≤ (4 * m) ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega)
  · have hge : m ≤ i := Nat.le_of_not_lt him
    rw [anChain_of_ge (Nat.le_succ_of_le hge), anChain_of_ge hge, Subgroup.relIndex_self]
    exact Nat.one_le_pow 3 (4 * m) (by omega)

/-- `strongLimitAccessFormula` witnesses `3`-accessibility of `strongLimitH` from `strongLimitG`
in `FPC` on `StrongLimitClass` (`limits.tex:123-135`). -/
theorem strongLimit_witnessesAccessibility :
    WitnessesAccessibility fpcLogic.{u, 0} StrongLimitClass 3 [.elem]
      strongLimitG strongLimitH := by
  rw [witnessesAccessibility_def]
  refine ⟨⟨strongLimitAccessFormula, strongLimitAccessFormula_isFPC⟩, fun A _ _ hA ↦ ?_⟩
  rcases hA with ⟨m, hm, ⟨e⟩⟩; let _ : TypedStructure colourGraphSig (Fin m × Fin 4) := AnStruct m
  have hcard : Fintype.card A = 4 * m := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  let Ψ : Equiv.Perm (Tuple A [.elem]) ≃* Equiv.Perm (Tuple (Fin m × Fin 4) [.elem]) :=
    Equiv.permCongrHom (mapTuple e.toEquiv)
  let C : Fin ((Fintype.card A) ^ 3 + 1) → Subgroup (Equiv.Perm (Tuple A [.elem])) :=
    fun i ↦ Subgroup.comap Ψ.toMonoidHom (AnChain m i.val)
  obtain ⟨hG_iso, hH_iso⟩ := strongLimit_iso_commute e; refine ⟨C, ?_, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · change Subgroup.comap Ψ.toMonoidHom (AnChain m 0) = _; rw [anChain_zero]; exact hG_iso
  · ext σ; simp only [C, Fin.val_succ, Fin.val_castSucc, SetLike.mem_coe, Subgroup.mem_comap]
    have hreal : @evalFormula colourGraphExtSig A _ (structExtendRel (permGraphTuple σ)) []
          [.numb, .numb, .numb] PredAssign.nil strongLimitAccessFormula (natToNumbTuple A 3 i.val) ↔
        @evalFormula colourGraphExtSig (Fin m × Fin 4) _ (anExtStruct m (Ψ σ)) []
          [.numb, .numb, .numb] PredAssign.nil strongLimitAccessFormula
          (natToNumbTuple (Fin m × Fin 4) 3 i.val) := by
      let _ : TypedStructure (sigExtendRel colourGraphSig ([.elem] ++ [.elem])) A :=
        structExtendRel (permGraphTuple σ)
      let _ : TypedStructure (sigExtendRel colourGraphSig ([.elem] ++ [.elem])) (Fin m × Fin 4) :=
        structExtendRel (permGraphTuple (Ψ σ))
      have heqv := evalFormula_equiv (typedEquivExtendPerm e σ) PredAssign.nil
        strongLimitAccessFormula (natToNumbTuple A 3 i.val)
      rw [show (typedEquivExtendPerm e σ).toEquiv = e.toEquiv from rfl,
        mapPredAssign_nil, natToNumbTuple_mapTuple e.toEquiv 3 i.val] at heqv; exact heqv.symm
    change Ψ.toMonoidHom σ ∈ AnChain m (i.val + 1) ↔ Ψ.toMonoidHom σ ∈ AnChain m i.val ∧
      @evalFormula colourGraphExtSig A _ (structExtendRel (permGraphTuple σ)) []
        [.numb, .numb, .numb] PredAssign.nil strongLimitAccessFormula (natToNumbTuple A 3 i.val)
    rw [hreal, eval_strongLimitAccessFormula_anStruct hm (Ψ σ) ⟨i.val, by
      simpa [hcard, Fintype.card_prod, Fintype.card_fin, mul_comm] using i.isLt⟩]
    simp only [AnChain, Subgroup.mem_mk]; exact ⟨fun ⟨hG, hE⟩ ↦ ⟨⟨hG, fun x y hx hy ↦
        hE x y (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hy)⟩,
      fun x y hx hy ↦ (hE x y (Nat.lt_succ_of_le hx) (Nat.lt_succ_of_le hy)).symm⟩,
      fun ⟨⟨hG, _⟩, hstep⟩ ↦ ⟨hG, fun x y hx hy ↦
        (hstep x y (Nat.lt_succ_iff.mp hx) (Nat.lt_succ_iff.mp hy)).symm⟩⟩
  · change Subgroup.comap Ψ.toMonoidHom (AnChain m ((Fintype.card A) ^ 3)) = strongLimitH A
    rw [anChain_of_ge (by
      rw [hcard]; exact (by omega : m ≤ 4 * m).trans (Nat.le_self_pow (by decide) _))]
    exact hH_iso
  · change (Subgroup.comap Ψ.toMonoidHom (AnChain m (i.val + 1))).relIndex
        (Subgroup.comap Ψ.toMonoidHom (AnChain m i.val)) ≤ (Fintype.card A) ^ 3
    rw [mulEquiv_permCongr_relIndex Ψ (AnChain m i.val) (AnChain m (i.val + 1))]
    exact (anChain_relIndex_le hm).trans_eq (by rw [hcard])

/-! ### Exponential Lower Bound for `strongLimitH` (`limits.tex:136-156`) -/

private lemma anStruct_canonical_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {T : Set (Equiv.Perm (Fin n × Fin 4))}
    (hgen : Subgroup.closure T = @autSubgroup colourGraphSig (Fin n × Fin 4) _ (AnStruct n))
    (hcan : IsCanonicalPermSet (@autSubgroup colourGraphSig (Fin n × Fin 4) _ (AnStruct n)) T) :
    2 ^ n ≤ T.ncard := by
  classical
  let sidePres : Subgroup (Equiv.Perm (Fin n × Fin 4)) :=
    { carrier := {τ | ∀ x, (τ x).2.val < 2 ↔ x.2.val < 2}, one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun h₁ h₂ x ↦ (h₁ _).trans (h₂ x)
      inv_mem' := fun {τ} h x ↦ by simpa using (h (τ⁻¹ x)).symm }
  let swap02_13 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let swapAll : Equiv.Perm (Fin n × Fin 4) :=
    ⟨fun p ↦ (p.1, swap02_13 p.2), fun p ↦ (p.1, swap02_13⁻¹ p.2), fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hswapAll_aut : swapAll ∈ @autSubgroup colourGraphSig (Fin n × Fin 4) _ (AnStruct n) := by
    have hlt2 : ∀ c : Fin 4, (swap02_13 c).val < 2 ↔ 2 ≤ c.val := fun c ↦ by fin_cases c <;> decide
    rw [anStruct_mem_autSubgroup_iff]; refine ⟨fun _ ↦ rfl, fun x y ↦ ?_⟩
    simp only [anStruct_colourEdge]; have := hlt2 x.2; have := hlt2 y.2
    change ((swap02_13 x.2).val < 2 ∧ 2 ≤ (swap02_13 y.2).val) ∨
      (2 ≤ (swap02_13 x.2).val ∧ (swap02_13 y.2).val < 2) ↔ _; omega
  obtain ⟨σ, hσT, hσnot⟩ := Set.not_subset.mp fun hsub ↦ absurd
    ((((Subgroup.closure_le sidePres).mpr hsub) (by rw [hgen]; exact hswapAll_aut)
      (⟨0, hn⟩, 0)).mpr (by simp) : (swap02_13 0).val < 2) (by decide)
  have hσaut := (anStruct_mem_autSubgroup_iff σ).mp
    (by rw [← hgen]; exact Subgroup.subset_closure hσT)
  have hy0 : ∀ y, (((σ (⟨0, hn⟩, 0)).2.val < 2 ∧ 2 ≤ (σ y).2.val) ∨
      (2 ≤ (σ (⟨0, hn⟩, 0)).2.val ∧ (σ y).2.val < 2)) ↔ 2 ≤ y.2.val := fun y ↦ by
    have := hσaut.2 (⟨0, hn⟩, 0) y; simp only [anStruct_colourEdge, Fin.val_zero] at this
    constructor <;> intro <;> omega
  have h0 : 2 ≤ (σ (⟨0, hn⟩, 0)).2.val := by_contra fun hlt2 ↦ hσnot fun z ↦ by
    have := hy0 z; constructor <;> intro <;> omega
  have hσSwap : ∀ x : Fin n × Fin 4, (σ x).2.val < 2 ↔ 2 ≤ x.2.val := fun y ↦ by
    have := hy0 y; constructor <;> intro <;> omega
  have hσ_pres : ∀ x : Fin n × Fin 4, (σ x).1 = x.1 := hσaut.1
  let θ (J : Finset (Fin n)) : Equiv.Perm (Fin n × Fin 4) :=
    ⟨fun p ↦ if p.1 ∈ J then (p.1, Equiv.swap 0 1 p.2) else p,
     fun p ↦ if p.1 ∈ J then (p.1, Equiv.swap 0 1 p.2) else p,
     fun ⟨i, _⟩ ↦ by by_cases hi : i ∈ J <;> simp [hi],
     fun ⟨i, _⟩ ↦ by by_cases hi : i ∈ J <;> simp [hi]⟩
  have hθ_aut (J : Finset (Fin n)) :
      θ J ∈ @autSubgroup colourGraphSig (Fin n × Fin 4) _ (AnStruct n) := by
    have hsw : ∀ c : Fin 4, (Equiv.swap (0 : Fin 4) 1 c).val < 2 ↔ c.val < 2 :=
      fun c ↦ by fin_cases c <;> decide
    have hlt2 : ∀ z : Fin n × Fin 4, (θ J z).2.val < 2 ↔ z.2.val < 2 :=
      fun ⟨i, c⟩ ↦ by by_cases hi : i ∈ J <;> [simp [θ, hi, hsw c]; simp [θ, hi]]
    rw [anStruct_mem_autSubgroup_iff]; exact ⟨fun ⟨i, _⟩ ↦ by by_cases hi : i ∈ J <;> simp [θ, hi],
      fun x y ↦ by simp only [anStruct_colourEdge]; have := hlt2 x; have := hlt2 y; omega⟩
  let conjMap : Finset (Fin n) → T := fun J ↦ ⟨θ J * σ * (θ J)⁻¹, hcan (θ J) (hθ_aut J) σ hσT⟩
  have hinj : Function.Injective conjMap := fun J₁ J₂ heq ↦ Finset.ext fun i ↦ by
    have heval (J : Finset (Fin n)) : (θ J * σ * (θ J)⁻¹) (i, 0) =
        if i ∈ J then (i, Equiv.swap 0 1 (σ (i, 1)).2) else σ (i, 0) := by
      change θ J (σ ((θ J)⁻¹ (i, 0))) = _
      by_cases hi : i ∈ J <;> [rw [show (θ J)⁻¹ (i, 0) = (i, 1) from by simp [θ, hi]];
        rw [show (θ J)⁻¹ (i, 0) = (i, 0) from by simp [θ, hi]]] <;>
        [change (if (σ (i, 1)).1 ∈ J then _ else _) = _;
          change (if (σ (i, 0)).1 ∈ J then _ else _) = _] <;> simp [hi, hσ_pres]
    have hge2_1 : 2 ≤ (σ (i, 1)).2.val := by_contra fun hlt2 ↦
      absurd ((hσSwap (i, 1)).mp (by omega)) (by decide : ¬ 2 ≤ (1 : Fin 4).val)
    have hsw1 : Equiv.swap (0 : Fin 4) 1 (σ (i, 1)).2 = (σ (i, 1)).2 :=
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ by omega) (fun h ↦ by omega)
    have h01 : (i, (σ (i, 1)).2) ≠ σ (i, 0) := fun h ↦ by
      have := congrArg Prod.snd
        (σ.injective ((Prod.ext (hσ_pres (i, 1)) rfl : σ (i, 1) = (i, (σ (i, 1)).2)).trans h))
      simp at this
    have hc := congrArg (fun ρ : Equiv.Perm (Fin n × Fin 4) ↦ ρ (i, 0)) (congrArg Subtype.val heq)
    rw [heval J₁, heval J₂] at hc
    by_cases h1 : i ∈ J₁ <;> by_cases h2 : i ∈ J₂ <;> simp only [h1, h2, ↓reduceIte, hsw1] at hc <;>
      first | exact iff_of_true h1 h2 | exact iff_of_false h1 h2 |
        exact absurd hc h01 | exact absurd hc.symm h01
  have hle := Nat.card_le_card_of_injective conjMap hinj
  rwa [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin, Nat.card_coe_set_eq] at hle

/-- For any `n ≥ 1`, any canonical generating set `T` of `strongLimitH A` on `A ≃ AnStruct n`
has size at least `2 ^ (|A| / 4)` (`limits.tex:136-156`). -/
theorem strongLimit_canonical_lower_bound (A : Type u) [Fintype A]
    [TypedStructure colourGraphSig A] (hA : StrongLimitClass A)
    {T : Set (Equiv.Perm (Tuple A [.elem]))}
    (hgen : Subgroup.closure T = strongLimitH A)
    (hcan : IsCanonicalPermSet (strongLimitH A) T) :
    2 ^ (Fintype.card A / 4) ≤ T.ncard := by
  classical
  rcases hA with ⟨n, hn, ⟨e⟩⟩
  let _ : TypedStructure colourGraphSig (Fin n × Fin 4) := AnStruct n
  let Φ : Equiv.Perm (Fin n × Fin 4) ≃* Equiv.Perm (Tuple A [.elem]) :=
    (permElemTupleIso (Fin n × Fin 4)).trans (Equiv.permCongrHom (mapTuple e.toEquiv)).symm
  have hcomap : Subgroup.comap Φ.toMonoidHom (strongLimitH A) =
      @autSubgroup colourGraphSig (Fin n × Fin 4) _ (AnStruct n) := by
    ext τ; change Φ τ ∈ strongLimitH A ↔ _; rw [← (strongLimit_iso_commute e).2, Subgroup.mem_comap]
    change Equiv.permCongrHom (mapTuple e.toEquiv) (Φ τ) ∈
      @strongLimitH (Fin n × Fin 4) _ (AnStruct n) ↔ _
    simp only [Φ, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, permElemTupleIso_apply,
      strongLimitH, Subgroup.mem_map]
    exact ⟨fun ⟨_, h, heq⟩ ↦ (permElemTupleIso _).injective heq ▸ h, fun h ↦ ⟨τ, h, rfl⟩⟩
  obtain ⟨hT'_gen, hT'_can, hT'_eq⟩ := canonical_pullback Φ hcomap hgen hcan
  rw [show Fintype.card A / 4 = n by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega,
    ← hT'_eq]; exact anStruct_canonical_lower_bound hn hT'_gen hT'_can

/-- **Theorem (`thm:strong_limit`, `limits.tex:76-156`)**:
1) There is an `FPC` (in fact `FO`) formula defining a generating set for `strongLimitG` on
   `StrongLimitClass`.
2) `FPC` witnesses the `3`-accessibility of `strongLimitH` from `strongLimitG` on
   `StrongLimitClass`.
3) Every canonical generating set for `strongLimitH` on any `A ∈ StrongLimitClass` has size at
   least `2 ^ (|A| / 4)`. -/
theorem thm_strong_limit :
    (∃ φG : fpcLogic.{u, 0}.Formula colourGraphSig [.elem, .elem, .elem, .elem],
      ∀ (A : Type u) [Fintype A] [TypedStructure colourGraphSig A], StrongLimitClass A →
        groupSpan (wp := [.elem, .elem]) (wt := [.elem]) (fpcLogic.Realize A φG) =
          strongLimitG A) ∧
    WitnessesAccessibility fpcLogic.{u, 0} StrongLimitClass 3 [.elem]
      strongLimitG strongLimitH ∧
    (∀ (A : Type u) [Fintype A] [TypedStructure colourGraphSig A], StrongLimitClass A →
      ∀ T : Set (Equiv.Perm (Tuple A [.elem])),
        Subgroup.closure T = strongLimitH A →
        IsCanonicalPermSet (strongLimitH A) T →
        2 ^ (Fintype.card A / 4) ≤ T.ncard) :=
  ⟨⟨⟨strongLimitGFormula, strongLimitGFormula_isFPC⟩, fun A _ _ hA ↦
      strongLimitGFormula_correct A hA⟩,
    strongLimit_witnessesAccessibility,
    fun A _ _ hA _ hgen hcan ↦ strongLimit_canonical_lower_bound A hA hgen hcan⟩

private lemma exists_pow_two_gt_four_mul_pow (k : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ (4 * n) ^ k < 2 ^ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · exact ⟨1, le_rfl, by decide⟩
  have hbig : ∀ m : ℕ, 9 ≤ m → 4 * m ^ 2 < 2 ^ m := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have : 9 * m ≤ m * m := Nat.mul_le_mul_right m hm
      have hstep : 4 * (m + 1) ^ 2 ≤ 4 * m ^ 2 * 2 := by
        rw [sq, sq, show 4 * ((m + 1) * (m + 1)) = 4 * (m * m + (2 * m + 1)) by ring]; omega
      rw [pow_succ]; exact lt_of_le_of_lt hstep (Nat.mul_lt_mul_of_pos_right ih (by decide))
  refine ⟨(k + 9) ^ 2, Nat.one_le_pow 2 _ (by omega), (Nat.pow_lt_pow_left
    (hbig (k + 9) (by omega)) (Nat.ne_of_gt hk)).trans_le ?_⟩
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide)
    (by rw [sq]; exact Nat.mul_le_mul_left (k + 9) (by omega))

/-- **No logic defines `strongLimitH` (`limits.tex:26, 76-156`)**: no isomorphism-invariant logic
defines a generating set for `strongLimitH` across all structures in `StrongLimitClass`. -/
theorem strongLimit_no_logic (ℒ : TypedLogic.{0, u, s}) (k : ℕ) :
    ¬ ∃ φ : ℒ.Formula colourGraphSig (List.replicate k .elem ++ ([.elem] ++ [.elem])),
      ∀ (A : Type u) [Fintype A] [TypedStructure colourGraphSig A], StrongLimitClass A →
        groupSpan (wp := List.replicate k .elem) (wt := [.elem]) (ℒ.Realize A φ) =
          strongLimitH A := by
  rintro ⟨φ, hφ⟩; obtain ⟨n, hn, hbig⟩ := exists_pow_two_gt_four_mul_pow k
  let A : Type u := ULift.{u} (Fin n × Fin 4)
  let _ : TypedStructure colourGraphSig (Fin n × Fin 4) := AnStruct n
  let _ : TypedStructure colourGraphSig A :=
    { relSet := fun R ↦
        {xs | TypedStructure.interp (sig := colourGraphSig) R (mapTuple Equiv.ulift xs)} }
  let e : @TypedEquiv colourGraphSig A (Fin n × Fin 4) _ _ _ (AnStruct n) :=
    { toEquiv := Equiv.ulift, map_rel := fun _ _ ↦ Iff.rfl }
  have hA : StrongLimitClass A := ⟨n, hn, ⟨e⟩⟩; have hcan := lem_canonical_generating_set ℒ φ A
  have hlow := strongLimit_canonical_lower_bound A hA (hφ A hA)
    (fun _ hτ ↦ by rcases hτ with ⟨τ, hτ, rfl⟩; exact fun σ hσ ↦ (hcan.2 τ hτ σ).mp hσ)
  have hcard : Fintype.card A = 4 * n := by simp [A, mul_comm]
  rw [hcard, Nat.mul_div_cancel_left n (by decide)] at hlow; rw [hcard] at hcan
  have := hlow.trans hcan.1; omega

/-- **Boundary counterexample at `n = 0` for `thm:strong_limit` (`limits.tex:87`)**:
on `AnStruct 0` (`Fin 0 × Fin 4`), `T = ∅` is a canonical generating set of `strongLimitH` of
size `0 < 2 ^ (0 / 4) = 1`, necessitating `1 ≤ n` in `StrongLimitClass`. -/
theorem thm_strong_limit_n_zero_false :
    let _ : TypedStructure colourGraphSig (Fin 0 × Fin 4) := AnStruct 0
    let T : Set (Equiv.Perm (Tuple (Fin 0 × Fin 4) [.elem])) := ∅
    Subgroup.closure T = strongLimitH (Fin 0 × Fin 4) ∧
      IsCanonicalPermSet (strongLimitH (Fin 0 × Fin 4)) T ∧
      ¬ 2 ^ (Fintype.card (Fin 0 × Fin 4) / 4) ≤ T.ncard := by
  let _ : TypedStructure colourGraphSig (Fin 0 × Fin 4) := AnStruct 0
  have hsub : Subsingleton (Equiv.Perm (Tuple (Fin 0 × Fin 4) [.elem])) :=
    ⟨fun σ₁ σ₂ ↦ Equiv.ext fun x ↦ funext fun i ↦ Fin.elim0 ((elemTupleEquiv _ x).1)⟩
  refine ⟨?_, fun _ _ _ h ↦ False.elim h, by simp⟩
  ext σ; simp [Subsingleton.elim σ 1]

end Papers.arxiv_2609_00499
