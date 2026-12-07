module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar A. Valenzuela Nuncio, "Compactness via
   Consistency Properties", arXiv:2609.26509v2, https://arxiv.org/abs/2609.26509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.StronglyCompact
public import Papers.arxiv_2609_26509.ConsistencyDefs
import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Small-Subset Consistency Properties and Scale-Generalized Lift Machinery

Develops the scale-generalized infrastructure for Theorem 4 (Compactness) of
`arXiv:2609.26509v2` at an arbitrary regular cardinal parameter `μ`: fine-ultrafilter slicing and
choice stabilization on `< μ`-sized sets when `μ ≤ Order.succ lam`, constant-permutation witness
extension across `Cardinal.FineSubsets κ lam`, the `< κ`-satisfiable `< μ`-sized family
`smallSatFamily`, the forward `(1) → (2)` restriction `InfConsistencyProperty.smallSubsetsFamily`,
and the non-ultrafilter backward `(2) → (1)` closure clauses `(c1)`–`(c4)`, `(c7)`, and `(c8)`.

## Main declarations

- `Papers.«arxiv-2609.26509».exists_fineSubsets_slice`, `cardinal_iInter_mem_lift`,
  `exists_ultrafilter_choice`, `exists_witness_perm_of_fineSubsets`: fine-ultrafilter slicing,
  `κ`-complete choice stabilization, and constant-permutation witness extension at scale `μ`.
- `Papers.«arxiv-2609.26509».smallSatFamily`, `isSmallSaturated_smallSatFamily`,
  `isTheorySubsetClosed_smallSatFamily`, `isConstPermInvariant_smallSatFamily`,
  `mem_smallSubsetsSet_smallSatFamily_iff`: `< μ`-sized `< κ`-satisfiable theory family.
- `Papers.«arxiv-2609.26509».InfConsistencyProperty.smallSubsetsFamily`: Theorem 4 `(1) → (2)`.
- `Papers.«arxiv-2609.26509».smallSat_no_contradiction`, `smallSat_not_mem`, `smallSat_iInf_mem`,
  `smallSat_all_mem`, `smallSat_eq_symm`, `smallSat_eq_subst`: non-ultrafilter `(2) → (1)` clauses.

## Source correspondence

- Compiled source: `main_1_.tex` (`arXiv:2609.26509v2`), Section 2,
  Theorem 4 (Compactness). See `README.md#formalization-notes` for formalization notes.
-/

public section

universe u v uι uκ uC uμ u' u'' w

namespace Papers.arxiv_2609_26509

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaInf Cardinal Filter

/-! ### Cardinality, Fine-Ultrafilter, and Constant-Permutation Helpers -/

section HelpersAndUltrafilterTransfer

private theorem hasCardinalLT_of_lift_le {X : Type*} {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}}
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) (h : HasCardinalLT X κ) :
    HasCardinalLT X μ :=
  (hasCardinalLT_lift_iff X μ).mp (((hasCardinalLT_lift_iff X κ).mpr h).of_le hκμ)

private theorem hasCardinalLT_of_subset {α : Type*} {κ : Cardinal.{uκ}} {s t : Set α}
    (ht : HasCardinalLT t κ) (h : s ⊆ t) : HasCardinalLT s κ :=
  ht.of_injective (Set.inclusion h) (Set.inclusion_injective h)

private theorem hasCardinalLT_image_lt {α β : Type*} {κ : Cardinal.{uκ}} {s : Set α}
    (hs : HasCardinalLT s κ) (f : α → β) : HasCardinalLT (f '' s : Set β) κ :=
  hs.of_surjective (fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩) fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

private theorem hasCardinalLT_setOf_exists {α β : Type*} {κ : Cardinal.{uκ}} {s : Set α}
    (hs : HasCardinalLT s κ) (f : α → β) : HasCardinalLT {b | ∃ a ∈ s, b = f a} κ :=
  hs.of_surjective (fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩) fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

private theorem hasCardinalLT_of_mapsTo_inj {α β : Type*} {κ : Cardinal.{uκ}}
    {σ : Set β} (hσ : HasCardinalLT σ κ) {S : Set α} {f : α → β}
    (hf : Function.Injective f) (hS : ∀ x ∈ S, f x ∈ σ) : HasCardinalLT S κ :=
  hσ.of_injective (fun x ↦ ⟨f x.1, hS x.1 x.2⟩)
    fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

private theorem not_injective {L : Language.{u, v}} {ι : Type uι} {α : Type*} {n : ℕ} :
    Function.Injective (BoundedFormulaInf.not : L.BoundedFormulaInf ι α n → _) :=
  fun _ _ h ↦ (BoundedFormulaInf.imp.inj h).1

private theorem equal_con_injective {L : Language.{u, v}} {ι : Type uι} {C : Type uC} :
    Function.Injective (fun p : C × C ↦
      (BoundedFormulaInf.equal (L.con p.1).term (L.con p.2).term : L[[C]].SentenceInf ι)) := by
  rintro ⟨c₁, c₂⟩ ⟨d₁, d₂⟩ h
  obtain ⟨h₁, h₂⟩ := BoundedFormulaInf.equal.inj h
  exact Prod.ext (Sum.inr_injective (eq_of_heq (Term.func.inj h₁).2.1))
    (Sum.inr_injective (eq_of_heq (Term.func.inj h₂).2.1))

/-- Under regularity of `μ`, a union over a `< μ`-sized index set `A` of `< μ`-sized sets has
cardinality strictly less than `μ`. -/
theorem card_biUnion_lt_of_isRegular {α : Type u'} {β : Type u''} {μ : Cardinal.{uμ}}
    (hμ : μ.IsRegular) {A : Set α}
    (hA : Cardinal.lift.{uμ, u'} #A < Cardinal.lift.{u', uμ} μ) (F : α → Set β)
    (hF : ∀ a ∈ A, Cardinal.lift.{uμ, u''} #(F a) < Cardinal.lift.{u'', uμ} μ) :
    Cardinal.lift.{uμ, u''} #(⋃ a ∈ A, F a : Set β) < Cardinal.lift.{u'', uμ} μ := by
  have : Fact μ.IsRegular := ⟨hμ⟩
  refine (hasCardinalLT_iUnion (fun x : A ↦ F x.1) hA fun x ↦ hF x.1 x.2).of_surjective
    (fun ⟨y, hy⟩ ↦ ⟨y, by simpa only [Set.mem_iUnion, Subtype.exists] using hy⟩) fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨a, ha, hmem⟩ := Set.mem_iUnion₂.mp hy
  exact ⟨⟨y, Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hmem⟩⟩, rfl⟩

/-- Any carrier `C` whose cardinality is at least a regular cardinal `μ` is nonempty. -/
theorem nonempty_of_lift_le {C : Type uC} {μ : Cardinal.{uμ}}
    (hμ : μ.IsRegular) (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C) :
    Nonempty C := by
  have h0 : Cardinal.lift.{uC, uμ} 0 < Cardinal.lift.{uC, uμ} μ := Cardinal.lift_lt.mpr hμ.pos
  have hgoal : Cardinal.lift.{uμ, uC} 0 < Cardinal.lift.{uμ, uC} #C := by
    rw [Cardinal.lift_zero] at h0 ⊢; exact h0.trans_le hC
  exact Cardinal.mk_ne_zero_iff.mp (ne_of_gt (Cardinal.lift_lt.mp hgoal))

private theorem card_biUnion_iInf_lt {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}}
    {C : Type uC} {μ : Cardinal.{uμ}} (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {σ : L[[C]].TheoryInf ι} (hinf : ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : HasCardinalLT σ μ) {S : Set (ι → L[[C]].SentenceInf ι)}
    (hS : ∀ φs ∈ S, (BoundedFormulaInf.iInf φs : L[[C]].SentenceInf ι) ∈ σ) :
    HasCardinalLT (⋃ φs ∈ S, Set.range φs : Set (L[[C]].SentenceInf ι)) μ :=
  card_biUnion_lt_of_isRegular hμ
    (hasCardinalLT_of_mapsTo_inj hcard (fun _ _ ↦ BoundedFormulaInf.iInf.inj) hS) Set.range
    fun φs hφs ↦ hasCardinalLT_of_lift_le hκμ (isInfFormula_iInf_iff.mp (hinf _ (hS φs hφs))).2

/-- Given a `< μ`-sized set `S` with `μ ≤ Order.succ lam`, `S` admits `< κ`-sized slices indexed
by `Cardinal.FineSubsets κ lam` that cover every element of `S` along any fine filter. -/
theorem exists_fineSubsets_slice {α : Type u'} {κ lam : Cardinal.{uκ}} {μ : Cardinal.{uμ}}
    {S : Set α} (hS : Cardinal.lift.{uμ, u'} #S < Cardinal.lift.{u', uμ} μ)
    (hμ_le : Cardinal.lift.{uκ, uμ} μ ≤ Cardinal.lift.{uμ, uκ} (Order.succ lam)) :
    ∃ slice : FineSubsets κ lam → Set α,
      (∀ s, slice s ⊆ S) ∧
      (∀ s, Cardinal.lift.{uκ, u'} #(slice s) < Cardinal.lift.{u', uκ} κ) ∧
      (∀ (U : Filter (FineSubsets κ lam)),
        (∀ a : lam.ord.ToType, {s : FineSubsets κ lam | a ∈ s.1} ∈ U) →
        ∀ x ∈ S, {s : FineSubsets κ lam | x ∈ slice s} ∈ U) := by
  have hS_succ : HasCardinalLT S (Order.succ lam) := hasCardinalLT_of_lift_le hμ_le hS
  have hemb : Nonempty (S ↪ lam.ord.ToType) := by
    dsimp [HasCardinalLT] at hS_succ
    rwa [Cardinal.lift_succ, Order.lt_succ_iff, ← Cardinal.mk_ord_toType lam,
      Cardinal.lift_mk_le'] at hS_succ
  obtain ⟨e⟩ := hemb
  refine ⟨fun s ↦ {x | ∃ hx : x ∈ S, e ⟨x, hx⟩ ∈ s.1},
    fun _ _ h ↦ h.1, fun s ↦ ?_, fun U hfine x hx ↦ ?_⟩
  · refine ((hasCardinalLT_iff_cardinal_mk_lt s.1 κ).mpr s.2).of_injective
      (fun ψ ↦ (⟨e ⟨ψ.1, ψ.2.1⟩, ψ.2.2⟩ : s.1)) fun x y h ↦ ?_
    exact Subtype.ext (congrArg (fun z : S ↦ z.1) (e.injective (congrArg (fun z : s.1 ↦ z.1) h)))
  · exact U.sets_of_superset (hfine (e ⟨x, hx⟩)) fun _ hs ↦ ⟨hx, hs⟩

/-- A `κ`-complete filter is closed under intersections indexed by any universe-polymorphic type
`X` of lifted cardinality strictly less than `κ`. -/
theorem cardinal_iInter_mem_lift {α : Type uκ} {κ : Cardinal.{uκ}} {X : Type u'}
    (l : Filter α) [CardinalInterFilter l κ]
    (hX : Cardinal.lift.{uκ, u'} #X < Cardinal.lift.{u', uκ} κ) (s : X → Set α) :
    (⋂ x : X, s x) ∈ l ↔ ∀ x : X, s x ∈ l := by
  rw [← Set.sInter_range]
  have hgoal : Cardinal.lift.{u', uκ} #(Set.range s) < Cardinal.lift.{u', uκ} κ :=
    Cardinal.mk_range_le_lift.trans_lt hX
  exact (cardinal_sInter_mem (Cardinal.lift_lt.mp hgoal)).trans Set.forall_mem_range

private theorem exists_mem_inter_eq_of_cardinalInter {α : Type uκ} {κ : Cardinal.{uκ}}
    (U : Ultrafilter α) [CardinalInterFilter (U : Filter α) κ]
    {Y : Type u'} {R : Set Y} (hR : HasCardinalLT R κ)
    {A : Set α} (hA : A ∈ U) (g : α → Y) (hg : ∀ x ∈ A, g x ∈ R) :
    ∃ y ∈ R, (A ∩ {x | g x = y}) ∈ U := by
  by_contra hnone; push Not at hnone
  have hinter : (⋂ y : R, {x : α | ¬ (x ∈ A ∧ g x = y.1)}) ∈ (U : Filter α) :=
    (cardinal_iInter_mem_lift (U : Filter α) hR _).mpr fun y ↦
      U.sets_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr (hnone y.1 y.2)) fun _ hx ↦
        by simpa only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq] using hx
  obtain ⟨x, hxA, hxinter⟩ := U.nonempty_of_mem (Filter.inter_mem hA hinter)
  exact (Set.mem_iInter.mp hxinter ⟨g x, hg x hxA⟩) ⟨hxA, rfl⟩

/-- Given a `κ`-complete ultrafilter `U`, local choices `χ_s s i ∈ R i` on `U`-large sets `A i`
for each `i ∈ S` where `#(R i) < κ` stabilize along `U` to a global choice `χ : I → Y` agreeing
with `χ_s s` on every `< κ`-sized subset `S_t ⊆ S`. -/
theorem exists_ultrafilter_choice {α : Type uκ} {κ : Cardinal.{uκ}}
    (U : Ultrafilter α) [CardinalInterFilter (U : Filter α) κ]
    {I : Type u'} {Y : Type u''} (y₀ : Y) (S : Set I) (R : I → Set Y)
    (hR : ∀ i ∈ S, Cardinal.lift.{uκ, u''} #(R i) < Cardinal.lift.{u'', uκ} κ)
    (A : I → Set α) (hA : ∀ i ∈ S, A i ∈ U)
    (χ_s : α → I → Y) (hχ_s : ∀ s, ∀ i ∈ S, s ∈ A i → χ_s s i ∈ R i) :
    ∃ χ : I → Y, (∀ i ∈ S, χ i ∈ R i) ∧
      ∀ (S_t : Set I) {B : Set α}, S_t ⊆ S →
        Cardinal.lift.{uκ, u'} #S_t < Cardinal.lift.{u', uκ} κ → B ∈ U →
        ∃ s ∈ B, ∀ i ∈ S_t, s ∈ A i ∧ χ_s s i = χ i := by
  classical
  have hfiber : ∀ i : S, ∃ y ∈ R i.1, (A i.1 ∩ {s : α | χ_s s i.1 = y}) ∈ U := fun i ↦
    exists_mem_inter_eq_of_cardinalInter U (hR i.1 i.2) (hA i.1 i.2) (fun s ↦ χ_s s i.1)
      fun s hs ↦ hχ_s s i.1 i.2 hs
  let χ : I → Y := fun i ↦ if h : i ∈ S then Classical.choose (hfiber ⟨i, h⟩) else y₀
  refine ⟨χ, fun i hi ↦ by
      dsimp [χ]; simp only [hi, dite_true]; exact (Classical.choose_spec (hfiber ⟨i, hi⟩)).1,
    fun S_t {B} hSt_sub hSt_lt hB ↦ ?_⟩
  have hU_St : (⋂ i : S_t, A i.1 ∩ {s : α | χ_s s i.1 = χ i.1}) ∈ (U : Filter α) :=
    (cardinal_iInter_mem_lift (U : Filter α) hSt_lt _).mpr fun i ↦ by
      have hi : i.1 ∈ S := hSt_sub i.2
      have hχ_eq : χ i.1 = Classical.choose (hfiber ⟨i.1, hi⟩) := by
        dsimp [χ]; simp only [hi, dite_true]
      exact hχ_eq ▸ (Classical.choose_spec (hfiber ⟨i.1, hi⟩)).2
  obtain ⟨s, hsB, hsSt⟩ := U.nonempty_of_mem (U.inter_sets hB hU_St)
  exact ⟨s, hsB, fun i hi ↦ Set.mem_iInter.mp hsSt ⟨i, hi⟩⟩

private theorem exists_inj_to_compl {C : Type uC} {μ : Cardinal.{uμ}} {T : Type u'}
    (hμ : μ.IsRegular) (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C)
    {A : Set C} (hA : HasCardinalLT A μ) (hT : HasCardinalLT T μ) :
    Nonempty (T ↪ (Aᶜ : Set C)) := by
  by_contra hzero
  rw [not_nonempty_iff, ← Cardinal.mk_eq_zero_iff,
    Cardinal.mk_embedding_eq_zero_iff_lift_lt] at hzero
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hzero.le
  have huniv := hasCardinalLT_union hμ.aleph0_le hA (hT.of_injective e e.injective)
  exact not_lt_of_ge hC
    (huniv.of_injective (fun c ↦ ⟨c, em (c ∈ A)⟩) fun _ _ h ↦ congrArg Subtype.val h)

private theorem extend_perm_of_witness_bij {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}}
    {C : Type uC} {A : Type u'} (hκ : κ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C)
    (A_t : Set A) (C_fix : Set C) (hAt : HasCardinalLT A_t κ) (hCfix : HasCardinalLT C_fix κ)
    (w_s w : A → C)
    (claimA : ∀ a ∈ A_t, ∀ b ∈ A_t, w a = w b ↔ w_s a = w_s b)
    (claimB : ∀ a ∈ A_t, ∀ c ∈ C_fix, w a = c ↔ w_s a = c) :
    ∃ π : Equiv.Perm C, (∀ c ∈ C_fix, π c = c) ∧ (∀ a ∈ A_t, π (w_s a) = w a) := by
  classical
  let D_s : Set C := C_fix ∪ w_s '' A_t
  have hDs : HasCardinalLT D_s κ :=
    hasCardinalLT_union hκ.aleph0_le hCfix (hasCardinalLT_image_lt hAt w_s)
  have hDs_C : #D_s < #C := by
    have hgoal : Cardinal.lift.{uμ, uC} #D_s < Cardinal.lift.{uμ, uC} #C :=
      lt_of_lt_of_le (hasCardinalLT_of_lift_le hκμ hDs) hC
    exact Cardinal.lift_lt.mp hgoal
  let f : D_s → C := fun x ↦
    if hx : x.1 ∈ C_fix then x.1
    else w (Classical.choose (show ∃ a ∈ A_t, w_s a = x.1 from x.2.resolve_left hx))
  have hf_val : ∀ x : D_s, (x.1 ∈ C_fix ∧ f x = x.1) ∨
      ∃ a ∈ A_t, w_s a = x.1 ∧ f x = w a := by
    rintro ⟨x, hx⟩; dsimp [f]; split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · have hs := Classical.choose_spec (show ∃ a ∈ A_t, w_s a = x from hx.resolve_left h)
      exact Or.inr ⟨_, hs.1, hs.2, rfl⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    rcases hf_val ⟨x, hx⟩ with ⟨hxf, hfx⟩ | ⟨a, ha, hax, hfx⟩ <;>
      rcases hf_val ⟨y, hy⟩ with ⟨hyf, hfy⟩ | ⟨b, hb, hby, hfy⟩
    · exact Subtype.ext (hfx.symm.trans (hxy.trans hfy))
    · exact Subtype.ext
        (hby ▸ ((claimB b hb x hxf).mp (hfx.symm.trans (hxy.trans hfy)).symm).symm)
    · exact Subtype.ext (hax.symm.trans ((claimB a ha y hyf).mp (hfx.symm.trans (hxy.trans hfy))))
    · exact Subtype.ext
        (hax.symm.trans (((claimA a ha b hb).mp (hfx.symm.trans (hxy.trans hfy))).trans hby))
  obtain ⟨π, hπ⟩ := Cardinal.extend_function_of_lt ⟨f, hf_inj⟩ hDs_C ⟨Equiv.refl C⟩
  refine ⟨π, fun c hc ↦ (hπ ⟨c, Or.inl hc⟩).trans ?_,
    fun a ha ↦ (hπ ⟨w_s a, Or.inr ⟨a, ha, rfl⟩⟩).trans ?_⟩
  · rcases hf_val ⟨c, Or.inl hc⟩ with ⟨_, h⟩ | ⟨a, ha, hws, hf⟩
    exacts [h, hf.trans ((claimB a ha c hc).mpr hws)]
  · rcases hf_val ⟨w_s a, Or.inr ⟨a, ha, rfl⟩⟩ with ⟨hc, hf⟩ | ⟨b, hb, hws, hf⟩
    · exact hf.trans ((claimB a ha (w_s a) hc).mpr rfl).symm
    · exact hf.trans ((claimA b hb a ha).mpr hws)

/-- Ultrafilter-guided constant witness selection and `< κ`-support permutation extension over
`Cardinal.FineSubsets κ lam` at arbitrary regular scale `μ` (`κ ≤ μ ≤ #C`), factoring the
constant-renaming step for clauses `(c6)` and `(c9)`. -/
theorem exists_witness_perm_of_fineSubsets
    {κ lam : Cardinal.{uκ}} {μ : Cardinal.{uμ}} {C : Type uC} {A : Type u'}
    (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    (hC : Cardinal.lift.{uC, uμ} μ ≤ Cardinal.lift.{uμ, uC} #C)
    (U : Ultrafilter (FineSubsets κ lam))
    [CardinalInterFilter (U : Filter (FineSubsets κ lam)) κ]
    (hA : Cardinal.lift.{uμ, u'} #A < Cardinal.lift.{u', uμ} μ)
    (C₀ : Set C) (hC₀ : Cardinal.lift.{uμ, uC} #C₀ < Cardinal.lift.{uC, uμ} μ)
    (w_s : FineSubsets κ lam → A → C) :
    ∃ w : A → C,
      ∀ (A_t : Set A) (C_fix : Set C) {ιE : Type u''} (E : ιE → Set (FineSubsets κ lam)),
        Cardinal.lift.{uκ, u'} #A_t < Cardinal.lift.{u', uκ} κ →
        C_fix ⊆ C₀ →
        Cardinal.lift.{uκ, uC} #C_fix < Cardinal.lift.{uC, uκ} κ →
        Cardinal.lift.{uκ, u''} #ιE < Cardinal.lift.{u'', uκ} κ →
        (∀ i, E i ∈ U) →
        ∃ (s : FineSubsets κ lam) (π : Equiv.Perm C),
          (∀ i, s ∈ E i) ∧ (∀ c ∈ C_fix, π c = c) ∧ (∀ a ∈ A_t, π (w_s s a) = w a) := by
  classical
  let isConst : A → Prop := fun a ↦ ∃ c : C, {s : FineSubsets κ lam | w_s s a = c} ∈ U
  let C₁ : Set C := {c | ∃ a : A, ∃ ha : isConst a, Classical.choose ha = c}
  have hC₁ : HasCardinalLT C₁ μ :=
    (HasCardinalLT.of_injective hA Subtype.val Subtype.coe_injective).of_surjective
      (fun a ↦ ⟨Classical.choose a.2, a.1, a.2, rfl⟩) fun ⟨_, a, ha, rfl⟩ ↦ ⟨⟨a, ha⟩, rfl⟩
  let B := {a : A // ¬ isConst a}
  let r : B → B → Prop := fun a b ↦ {s : FineSubsets κ lam | w_s s a.1 = w_s s b.1} ∈ U
  have heqv : Equivalence r :=
    ⟨fun x ↦ U.sets_of_superset Filter.univ_mem fun _ _ ↦ rfl,
     fun hab ↦ by simpa only [r, eq_comm] using hab,
     fun hab hbc ↦ U.sets_of_superset (U.inter_sets hab hbc) fun _ ⟨h1, h2⟩ ↦ h1.trans h2⟩
  let S_B : Setoid B := ⟨r, heqv⟩
  have hQ : HasCardinalLT (Quotient S_B) μ :=
    (HasCardinalLT.of_injective hA Subtype.val Subtype.coe_injective).of_surjective
      (Quotient.mk S_B) Quotient.mk_surjective
  obtain ⟨j⟩ := exists_inj_to_compl hμ hC (hasCardinalLT_union hμ.aleph0_le hC₀ hC₁) hQ
  let w : A → C := fun a ↦
    if ha : isConst a then Classical.choose ha else (j (Quotient.mk S_B ⟨a, ha⟩)).1
  have hw_nc : ∀ {x : A} (hx : ¬ isConst x), w x = (j (Quotient.mk S_B ⟨x, hx⟩)).1 :=
    fun hx ↦ by dsimp [w]; simp only [hx, dite_false]
  refine ⟨w, fun A_t C_fix ιE E hAt hCfix_sub hCfix hιE hE ↦ ?_⟩
  have hS_E : (⋂ i : ιE, E i) ∈ (U : Filter (FineSubsets κ lam)) :=
    (cardinal_iInter_mem_lift (U : Filter (FineSubsets κ lam)) hιE E).mpr hE
  let A_const : Set A := {a ∈ A_t | isConst a}
  have hA_const : HasCardinalLT A_const κ := hasCardinalLT_of_subset hAt fun _ h ↦ h.1
  have hS_const : (⋂ a : A_const, {s : FineSubsets κ lam | w_s s a.1 = w a.1}) ∈
      (U : Filter (FineSubsets κ lam)) :=
    (cardinal_iInter_mem_lift (U : Filter (FineSubsets κ lam)) hA_const _).mpr fun a ↦ by
      have ha : isConst a.1 := a.2.2
      have hwa : w a.1 = Classical.choose ha := by dsimp [w]; simp only [ha, dite_true]
      exact hwa ▸ Classical.choose_spec ha
  let A_nc : Set A := {a ∈ A_t | ¬ isConst a}
  have hA_nc : HasCardinalLT A_nc κ := hasCardinalLT_of_subset hAt fun _ h ↦ h.1
  let eqSet : A_nc × A_nc → Set (FineSubsets κ lam) := fun p ↦
    if r ⟨p.1.1, p.1.2.2⟩ ⟨p.2.1, p.2.2.2⟩
    then {s | w_s s p.1.1 = w_s s p.2.1} else {s | w_s s p.1.1 ≠ w_s s p.2.1}
  have hS_eq : (⋂ p : A_nc × A_nc, eqSet p) ∈ (U : Filter (FineSubsets κ lam)) :=
    (cardinal_iInter_mem_lift (U : Filter (FineSubsets κ lam))
      (hasCardinalLT_prod hκ.aleph0_le hA_nc hA_nc) eqSet).mpr fun p ↦ by
      dsimp [eqSet]; split_ifs with hp
      · exact hp
      · exact Ultrafilter.compl_mem_iff_notMem.mpr hp
  have hS_avoid : (⋂ p : A_nc × ↥(C_fix ∪ w '' A_const),
      {s : FineSubsets κ lam | w_s s p.1.1 ≠ p.2.1}) ∈ (U : Filter (FineSubsets κ lam)) :=
    (cardinal_iInter_mem_lift (U : Filter (FineSubsets κ lam))
      (hasCardinalLT_prod hκ.aleph0_le hA_nc
        (hasCardinalLT_union hκ.aleph0_le hCfix (hasCardinalLT_image_lt hA_const w))) _).mpr
      fun p ↦ Ultrafilter.compl_mem_iff_notMem.mpr fun hmem ↦ p.1.2.2 ⟨p.2.1, hmem⟩
  obtain ⟨s, hsE, hsconst, hseq, hsavoid⟩ := U.nonempty_of_mem
    (U.inter_sets hS_E (U.inter_sets hS_const (U.inter_sets hS_eq hS_avoid)))
  have hws_const : ∀ {a : A}, a ∈ A_t → ∀ ha : isConst a, w_s s a = w a := fun {a} ha_t ha ↦
    Set.mem_iInter.mp hsconst ⟨a, ha_t, ha⟩
  have hw_nc_nmem : ∀ {a : A} (ha : ¬ isConst a), w a ∉ C₀ ∪ C₁ := fun ha ↦
    hw_nc ha ▸ (j (Quotient.mk S_B ⟨_, ha⟩)).2
  have hmixed : ∀ {a b : A}, a ∈ A_t → b ∈ A_t → isConst a → ¬ isConst b →
      w a ≠ w b ∧ w_s s a ≠ w_s s b := fun {a b} ha hb hca hcb ↦ by
    have hwa_mem : w a ∈ C₀ ∪ C₁ := Or.inr ⟨a, hca, by dsimp [w]; simp only [hca, dite_true]⟩
    have havoid : w_s s b ≠ w a := Set.mem_iInter.mp hsavoid
      (⟨b, hb, hcb⟩, ⟨w a, Or.inr ⟨a, ⟨ha, hca⟩, rfl⟩⟩)
    exact ⟨fun h ↦ hw_nc_nmem hcb (h ▸ hwa_mem), by rw [hws_const ha hca]; exact havoid.symm⟩
  have claimA : ∀ a ∈ A_t, ∀ b ∈ A_t, w a = w b ↔ w_s s a = w_s s b := by
    intro a ha b hb
    by_cases hca : isConst a <;> by_cases hcb : isConst b
    · rw [hws_const ha hca, hws_const hb hcb]
    · obtain ⟨h1, h2⟩ := hmixed ha hb hca hcb; exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
    · obtain ⟨h1, h2⟩ := hmixed hb ha hcb hca
      exact ⟨fun h ↦ (h1 h.symm).elim, fun h ↦ (h2 h.symm).elim⟩
    · have hp := Set.mem_iInter.mp hseq (⟨a, ha, hca⟩, ⟨b, hb, hcb⟩); dsimp [eqSet] at hp
      have hr : r ⟨a, hca⟩ ⟨b, hcb⟩ ↔ w_s s a = w_s s b := by
        split_ifs at hp with h
        · exact ⟨fun _ ↦ hp, fun _ ↦ h⟩
        · exact ⟨fun h1 ↦ (h h1).elim, fun h1 ↦ (hp h1).elim⟩
      refine (Iff.intro (fun h ↦ ?_) (fun h ↦ ?_)).trans hr
      · exact Quotient.exact
          (j.injective (Subtype.ext ((hw_nc hca).symm.trans (h.trans (hw_nc hcb)))))
      · exact (hw_nc hca).trans
          ((congrArg Subtype.val (congrArg j (Quotient.sound h))).trans (hw_nc hcb).symm)
  have claimB : ∀ a ∈ A_t, ∀ c ∈ C_fix, w a = c ↔ w_s s a = c := by
    intro a ha c hc
    by_cases hca : isConst a
    · rw [hws_const ha hca]
    · have hne_ws : w_s s a ≠ c := Set.mem_iInter.mp hsavoid (⟨a, ha, hca⟩, ⟨c, Or.inl hc⟩)
      exact ⟨fun h ↦ (hw_nc_nmem hca (h ▸ Or.inl (hCfix_sub hc))).elim, fun h ↦ (hne_ws h).elim⟩
  obtain ⟨π, hπfix, hπw⟩ :=
    extend_perm_of_witness_bij hκ hκμ hC A_t C_fix hAt hCfix (w_s s) w claimA claimB
  exact ⟨s, π, fun i ↦ Set.mem_iInter.mp hsE i, hπfix, hπw⟩

end HelpersAndUltrafilterTransfer

/-! ### The `< κ`-Satisfiable `< μ`-Sized Theory Family -/

section SmallSatFamily

/-- The family of `< μ`-sized $\mathcal{L}_{\kappa\omega}(L[[C]])$ theories whose `< κ`-sized
subtheories are satisfiable in `Type w`. -/
def smallSatFamily (L : Language.{u, v}) (ι : Type uι) (κ : Cardinal.{uκ})
    (μ : Cardinal.{uμ}) (C : Type uC) : Set (L[[C]].TheoryInf ι) :=
  {σ | (∀ φ ∈ σ, IsInfFormula κ φ) ∧
    Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ ∧
    ∀ s ⊆ σ, Cardinal.lift.{uκ, max u uC v uι} #s < Cardinal.lift.{max u uC v uι, uκ} κ →
      s.IsSatisfiableIn.{max u uC, v, uι, w}}

/-- Definitional unfolding of `smallSatFamily`. -/
theorem smallSatFamily_def (L : Language.{u, v}) (ι : Type uι) (κ : Cardinal.{uκ})
    (μ : Cardinal.{uμ}) (C : Type uC) :
    smallSatFamily.{u, v, uι, uκ, uC, uμ, w} L ι κ μ C =
      {σ : L[[C]].TheoryInf ι | (∀ φ ∈ σ, IsInfFormula κ φ) ∧
        Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ ∧
        ∀ s ⊆ σ, Cardinal.lift.{uκ, max u uC v uι} #s < Cardinal.lift.{max u uC v uι, uκ} κ →
          s.IsSatisfiableIn.{max u uC, v, uι, w}} :=
  Eq.symm rfl

@[simp]
theorem mem_smallSatFamily_iff {L : Language.{u, v}} {ι : Type uι}
    {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}} {C : Type uC} {σ : L[[C]].TheoryInf ι} :
    σ ∈ smallSatFamily.{u, v, uι, uκ, uC, uμ, w} L ι κ μ C ↔
      (∀ φ ∈ σ, IsInfFormula κ φ) ∧
      Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ ∧
      ∀ s ⊆ σ, Cardinal.lift.{uκ, max u uC v uι} #s < Cardinal.lift.{max u uC v uι, uκ} κ →
        s.IsSatisfiableIn.{max u uC, v, uι, w} :=
  Iff.rfl

/-- `smallSatFamily` is `(κ, μ)`-small-saturated. -/
theorem isSmallSaturated_smallSatFamily {L : Language.{u, v}} {ι : Type uι}
    {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}} {C : Type uC} :
    IsSmallSaturated κ μ (smallSatFamily.{u, v, uι, uκ, uC, uμ, w} L ι κ μ C) := by
  rw [isSmallSaturated_iff]
  intro σ hinf hcard hsub
  refine mem_smallSatFamily_iff.mpr ⟨hinf, hcard, fun s hs hscard ↦ ?_⟩
  obtain ⟨τ, hτ, hsτ, _⟩ := mem_smallSubsetsSet_iff.mp (hsub s hs hscard)
  exact (mem_smallSatFamily_iff.mp hτ).2.2 s hsτ hscard

/-- `smallSatFamily` is downward subset-closed. -/
theorem isTheorySubsetClosed_smallSatFamily {L : Language.{u, v}} {ι : Type uι}
    {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}} {C : Type uC} :
    IsTheorySubsetClosed (smallSatFamily.{u, v, uι, uκ, uC, uμ, w} L ι κ μ C) :=
  isSmallSaturated_smallSatFamily.isTheorySubsetClosed
    (fun _ hσ ↦ (mem_smallSatFamily_iff.mp hσ).1)
    (fun _ hσ ↦ (mem_smallSatFamily_iff.mp hσ).2.1)

/-- `smallSatFamily` is constant-permutation invariant. -/
theorem isConstPermInvariant_smallSatFamily {L : Language.{u, v}} {ι : Type uι}
    {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}} {C : Type uC} :
    IsConstPermInvariant (smallSatFamily.{u, v, uι, uκ, uC, uμ, w} L ι κ μ C) := by
  rw [isConstPermInvariant_iff]
  intro π σ hσ
  rw [mem_smallSatFamily_iff] at hσ ⊢
  refine ⟨fun ψ ⟨φ, hφ, hψ⟩ ↦ hψ ▸ (hσ.1 φ hφ).onBoundedFormulaInf _,
    (Cardinal.lift_le.mpr Cardinal.mk_image_le).trans_lt hσ.2.1, fun s hs hscard ↦ ?_⟩
  let gInv : L[[C]].SentenceInf ι → L[[C]].SentenceInf ι :=
    (withConstantsPerm L π).invLHom.onBoundedFormulaInf
  let s₀ : L[[C]].TheoryInf ι := gInv '' s
  have hs₀_sub : s₀ ⊆ σ := by
    rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := hs hψ
    simpa only [gInv, inv_to_withConstantsPerm_onBoundedFormulaInf] using hφ
  have hs_eq : (withConstantsPerm L π).toLHom.onBoundedFormulaInf '' s₀ = s := by
    ext ψ; constructor
    · rintro ⟨_, ⟨χ, hχ, rfl⟩, rfl⟩
      simpa only [gInv, to_inv_withConstantsPerm_onBoundedFormulaInf] using hχ
    · exact fun hψ ↦ ⟨gInv ψ, ⟨ψ, hψ, rfl⟩, to_inv_withConstantsPerm_onBoundedFormulaInf π ψ⟩
  rw [← hs_eq, isSatisfiableIn_image_withConstantsPerm_iff]
  exact hσ.2.2 s₀ hs₀_sub (hasCardinalLT_image_lt hscard gInv)

/-- Whenever `κ ≤ μ`, the `< κ`-sized subsets of `smallSatFamily L ι κ μ C` are precisely the
`< κ`-sized $\mathcal{L}_{\kappa\omega}(L[[C]])$ theories that are satisfiable in `Type w`. -/
theorem mem_smallSubsetsSet_smallSatFamily_iff {L : Language.{u, v}} {ι : Type uι}
    {κ : Cardinal.{uκ}} {μ : Cardinal.{uμ}} {C : Type uC}
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {s : L[[C]].TheoryInf ι} :
    s ∈ smallSubsetsSet (smallSatFamily.{u, v, uι, uκ, uC, uμ, w} L ι κ μ C) κ ↔
      (∀ φ ∈ s, IsInfFormula κ φ) ∧
      Cardinal.lift.{uκ, max u uC v uι} #s < Cardinal.lift.{max u uC v uι, uκ} κ ∧
      s.IsSatisfiableIn.{max u uC, v, uι, w} := by
  rw [mem_smallSubsetsSet_iff]
  refine ⟨fun ⟨σ, hσ, hsσ, hs_card⟩ ↦ ?_, fun ⟨hs_inf, hs_card, hs_sat⟩ ↦
    ⟨s, mem_smallSatFamily_iff.mpr
      ⟨hs_inf, hasCardinalLT_of_lift_le hκμ hs_card, fun t ht _ ↦ hs_sat.mono ht⟩,
      subset_rfl, hs_card⟩⟩
  rw [mem_smallSatFamily_iff] at hσ
  exact ⟨fun φ hφ ↦ hσ.1 φ (hsσ hφ), hs_card, hσ.2.2 s hsσ hs_card⟩

end SmallSatFamily

/-! ### Forward `(1) → (2)`: Small-Subset Consistency Properties -/

namespace InfConsistencyProperty

section SmallSubsetsFamily

variable {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}} {C : Type uC}
  {μ : Cardinal.{uμ}}

private theorem mem_smallSubsetsSet_union (hκ : κ.IsRegular)
    {sets : Set (L[[C]].TheoryInf ι)} {s σ Δ : L[[C]].TheoryInf ι}
    (hsσ : s ⊆ σ) (hscard : HasCardinalLT s κ) (hσΔ : σ ∪ Δ ∈ sets) (hΔ : HasCardinalLT Δ κ) :
    s ∪ Δ ∈ smallSubsetsSet sets κ :=
  mem_smallSubsetsSet_iff.mpr
    ⟨σ ∪ Δ, hσΔ, Set.union_subset_union_left _ hsσ, hasCardinalLT_union hκ.aleph0_le hscard hΔ⟩

/-- Theorem 4 `(1) → (2)` (Compactness): `< κ`-sized subsets of a `μ`-consistency property
form a `κ`-consistency property whenever `κ` is regular and `κ ≤ μ`. -/
def smallSubsetsFamily (P : InfConsistencyProperty L ι κ C μ) (hκ : κ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) :
    InfConsistencyProperty L ι κ C κ where
  sets := smallSubsetsSet P.sets κ
  isInf s hs φ hφ := by
    obtain ⟨σ, hσ, hsσ, _⟩ := mem_smallSubsetsSet_iff.mp hs; exact P.isInf σ hσ φ (hsσ hφ)
  card_lt s hs := (mem_smallSubsetsSet_iff.mp hs).choose_spec.2.2
  no_contradiction s hs φ hφ hnφ := by
    obtain ⟨σ, hσ, hsσ, _⟩ := mem_smallSubsetsSet_iff.mp hs
    exact P.no_contradiction σ hσ φ (hsσ hφ) (hsσ hnφ)
  not_mem s hs S hS := by
    obtain ⟨σ, hσ, hsσ, hscard⟩ := mem_smallSubsetsSet_iff.mp hs
    exact mem_smallSubsetsSet_union hκ hsσ hscard (P.not_mem σ hσ S fun φ hφ ↦ hsσ (hS φ hφ))
      (hasCardinalLT_image_lt (hasCardinalLT_of_mapsTo_inj hscard not_injective hS) moveNeg)
  iInf_mem s hs S hS := by
    obtain ⟨σ, hσ, hsσ, hscard⟩ := mem_smallSubsetsSet_iff.mp hs
    exact mem_smallSubsetsSet_union hκ hsσ hscard (P.iInf_mem σ hσ S fun φs hφs ↦ hsσ (hS φs hφs))
      (card_biUnion_iInf_lt hκ le_rfl (fun φ hφ ↦ P.isInf σ hσ φ (hsσ hφ)) hscard hS)
  all_mem s hs S hS D hD := by
    obtain ⟨σ, hσ, hsσ, hscard⟩ := mem_smallSubsetsSet_iff.mp hs
    have hprod := hasCardinalLT_prod hκ.aleph0_le
      (hasCardinalLT_of_mapsTo_inj hscard (fun _ _ ↦ BoundedFormulaInf.all.inj) hS) hD
    exact mem_smallSubsetsSet_union hκ hsσ hscard
      (P.all_mem σ hσ S (fun φ hφ ↦ hsσ (hS φ hφ)) D (hasCardinalLT_of_lift_le hκμ hD))
      (hprod.of_surjective
        (fun p ↦ ⟨p.1.1.inst (L.con p.2.1).term, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩)
        fun ⟨_, φ, hφ, c, hc, rfl⟩ ↦ ⟨(⟨φ, hφ⟩, ⟨c, hc⟩), rfl⟩)
  iSup_mem s hs S hS := by
    obtain ⟨σ, hσ, hsσ, hscard⟩ := mem_smallSubsetsSet_iff.mp hs
    obtain ⟨χ, hχ_range, hχ_mem⟩ := P.iSup_mem σ hσ S fun φs hφs ↦ hsσ (hS φs hφs)
    exact ⟨χ, hχ_range, mem_smallSubsetsSet_union hκ hsσ hscard hχ_mem
      (hasCardinalLT_image_lt
        (hasCardinalLT_of_mapsTo_inj hscard (fun _ _ ↦ BoundedFormulaInf.iSup.inj) hS) χ)⟩
  ex_mem s hs S hS := by
    obtain ⟨σ, hσ, hsσ, hscard⟩ := mem_smallSubsetsSet_iff.mp hs
    obtain ⟨w, hw_mem⟩ := P.ex_mem σ hσ S fun φ hφ ↦ hsσ (hS φ hφ)
    have hex :
        Function.Injective (BoundedFormulaInf.ex : L[[C]].BoundedFormulaInf ι Empty 1 → _) :=
      fun _ _ h ↦ not_injective (BoundedFormulaInf.all.inj (not_injective h))
    exact ⟨w, mem_smallSubsetsSet_union hκ hsσ hscard hw_mem
      (hasCardinalLT_setOf_exists (hasCardinalLT_of_mapsTo_inj hscard hex hS)
        fun φ ↦ φ.inst (L.con (w φ)).term)⟩
  eq_symm s hs S hS := by
    obtain ⟨σ, hσ, hsσ, hscard⟩ := mem_smallSubsetsSet_iff.mp hs
    exact mem_smallSubsetsSet_union hκ hsσ hscard (P.eq_symm σ hσ S fun p hp ↦ hsσ (hS p hp))
      (hasCardinalLT_setOf_exists (hasCardinalLT_of_mapsTo_inj hscard equal_con_injective hS)
        fun p ↦ BoundedFormulaInf.equal (L.con p.2).term (L.con p.1).term)
  eq_subst s hs S hS_card hS := by
    obtain ⟨σ, hσ, hsσ, hscard⟩ := mem_smallSubsetsSet_iff.mp hs
    exact mem_smallSubsetsSet_union hκ hsσ hscard
      (P.eq_subst σ hσ S (hasCardinalLT_of_lift_le hκμ hS_card)
        fun t ht ↦ ⟨(hS t ht).1, hsσ (hS t ht).2.1, hsσ (hS t ht).2.2⟩)
      (hasCardinalLT_setOf_exists hS_card fun t ↦ t.1.inst (L.con t.2.1).term)
  eq_name s hs T hT := by
    obtain ⟨σ, hσ, hsσ, hscard⟩ := mem_smallSubsetsSet_iff.mp hs
    obtain ⟨w, hw⟩ := P.eq_name σ hσ T (hasCardinalLT_of_lift_le hκμ hT)
    exact ⟨w, mem_smallSubsetsSet_union hκ hsσ hscard hw
      (hasCardinalLT_setOf_exists hT fun t ↦ BoundedFormulaInf.equal (L.con (w t)).term t)⟩

/-- Underlying set family of `smallSubsetsFamily`. -/
theorem smallSubsetsFamily_sets (P : InfConsistencyProperty L ι κ C μ)
    (hκ : κ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) :
    (P.smallSubsetsFamily hκ hκμ).sets = smallSubsetsSet P.sets κ := Eq.symm rfl

@[simp]
theorem mem_smallSubsetsFamily_iff (P : InfConsistencyProperty L ι κ C μ)
    (hκ : κ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {s : L[[C]].TheoryInf ι} :
    s ∈ P.smallSubsetsFamily hκ hκμ ↔ s ∈ smallSubsetsSet P.sets κ := Iff.rfl

/-- `smallSubsetsFamily` is downward subset-closed. -/
theorem isTheorySubsetClosed_smallSubsetsFamily (P : InfConsistencyProperty L ι κ C μ)
    (hκ : κ.IsRegular) (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ) :
    IsTheorySubsetClosed (P.smallSubsetsFamily hκ hκμ).sets :=
  isTheorySubsetClosed_smallSubsetsSet P.sets κ

end SmallSubsetsFamily

end InfConsistencyProperty

/-! ### Non-Ultrafilter Closure Clauses for `(2) → (1)` at General Regular Scale `μ` -/

section NonUltrafilterClauses

variable {L : Language.{u, v}} {ι : Type uι} {κ : Cardinal.{uκ}} {C : Type uC}
  {μ : Cardinal.{uμ}}

private theorem smallSat_adjoin_of_local {α : Type*}
    (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ)
    {σ Δ : L[[C]].TheoryInf ι} (hσ : σ ∈ sets)
    (hinf : ∀ φ ∈ σ, IsInfFormula κ φ) (hcard : HasCardinalLT σ μ)
    (hΔ_inf : ∀ ψ ∈ Δ, IsInfFormula κ ψ) (hΔ_card : HasCardinalLT Δ μ)
    (Idx : Set α) (req out : α → L[[C]].TheoryInf ι)
    (hcov : ∀ ψ ∈ Δ, ∃ x ∈ Idx, ψ ∈ out x)
    (hreq_sub : ∀ x ∈ Idx, req x ⊆ σ) (hreq_lt : ∀ x ∈ Idx, HasCardinalLT (req x) κ)
    (hQ_step : ∀ (I_t : Set α) (σ_t : L[[C]].TheoryInf ι),
      I_t ⊆ Idx → HasCardinalLT I_t κ → σ_t ∈ Q.sets → (∀ x ∈ I_t, req x ⊆ σ_t) →
      ∃ τ ∈ Q.sets, σ_t ⊆ τ ∧ ∀ x ∈ I_t, out x ⊆ τ) :
    σ ∪ Δ ∈ sets ∧ (∀ ψ ∈ σ ∪ Δ, IsInfFormula κ ψ) ∧ HasCardinalLT (σ ∪ Δ : Set _) μ := by
  classical
  have hinf' : ∀ ψ ∈ σ ∪ Δ, IsInfFormula κ ψ := fun ψ hψ ↦ hψ.elim (hinf ψ) (hΔ_inf ψ)
  have hcard' : HasCardinalLT (σ ∪ Δ : Set _) μ := hasCardinalLT_union hμ.aleph0_le hcard hΔ_card
  refine ⟨(isSmallSaturated_iff κ μ sets).mp hsat _ hinf' hcard' fun t htσ htκ ↦ ?_, hinf', hcard'⟩
  let t₂ : L[[C]].TheoryInf ι := t \ σ
  have hex : ∀ ψ : t₂, ∃ x ∈ Idx, ψ.1 ∈ out x :=
    fun ψ ↦ hcov ψ.1 ((htσ ψ.2.1).resolve_left ψ.2.2)
  let I_t : Set α := Set.range fun ψ : t₂ ↦ Classical.choose (hex ψ)
  have hIt_sub : I_t ⊆ Idx := fun _ ⟨ψ, hψ⟩ ↦ hψ ▸ (Classical.choose_spec (hex ψ)).1
  have hIt_lt : HasCardinalLT I_t κ :=
    (hasCardinalLT_of_subset htκ Set.sdiff_subset).of_surjective
      (fun ψ ↦ ⟨Classical.choose (hex ψ), ψ, rfl⟩) fun ⟨_, ψ, rfl⟩ ↦ ⟨ψ, rfl⟩
  let σ_t : L[[C]].TheoryInf ι := (t ∩ σ) ∪ ⋃ x ∈ I_t, req x
  have hσt_sub : σ_t ⊆ σ := by
    rintro ψ (hψ | hψ)
    · exact hψ.2
    · obtain ⟨x, hx, hψx⟩ := Set.mem_iUnion₂.mp hψ
      exact hreq_sub x (hIt_sub hx) hψx
  have hσt_mem : σ_t ∈ Q.sets := by
    rw [hQ, mem_smallSubsetsSet_iff]
    refine ⟨σ, hσ, hσt_sub, hasCardinalLT_union hκ.aleph0_le
      (hasCardinalLT_of_subset htκ Set.inter_subset_left) ?_⟩
    exact card_biUnion_lt_of_isRegular hκ hIt_lt req fun x hx ↦ hreq_lt x (hIt_sub hx)
  obtain ⟨τ, hτ_mem, hσt_τ, hout_τ⟩ := hQ_step I_t σ_t hIt_sub hIt_lt hσt_mem
    fun x hx ψ hψ ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨x, hx, hψ⟩)
  rw [hQ] at hτ_mem
  refine (isTheorySubsetClosed_iff _).mp (isTheorySubsetClosed_smallSubsetsSet sets κ)
    (fun ψ hψ ↦ ?_) hτ_mem
  by_cases hψσ : ψ ∈ σ
  · exact hσt_τ (Or.inl ⟨hψ, hψσ⟩)
  · exact hout_τ (Classical.choose (hex ⟨ψ, hψ, hψσ⟩)) ⟨⟨ψ, hψ, hψσ⟩, rfl⟩
      (Classical.choose_spec (hex ⟨ψ, hψ, hψσ⟩)).2

private theorem hasCardinalLT_finite_set {α : Type*} (hκ : κ.IsRegular) (s : Set α)
    (hs : s.Finite) : HasCardinalLT s κ := by
  have : Finite s := hs.to_subtype
  exact hasCardinalLT_of_finite s κ hκ.aleph0_le

/-- Clause `(c1)` (`no_contradiction`) for the `(2) → (1)` lift under `κ.IsRegular`. -/
theorem smallSat_no_contradiction (hκ : κ.IsRegular) {sets : Set (L[[C]].TheoryInf ι)}
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ sets)
    (φ : L[[C]].SentenceInf ι) (hφ : φ ∈ σ) (hnφ : φ.not ∈ σ) : False := by
  have hs_mem : ({φ, φ.not} : L[[C]].TheoryInf ι) ∈ Q.sets := by
    rw [hQ, mem_smallSubsetsSet_iff]
    refine ⟨σ, hσ, ?_, hasCardinalLT_finite_set hκ _ ((Set.finite_singleton _).insert _)⟩
    rintro ψ (rfl | rfl) <;> assumption
  exact Q.no_contradiction _ hs_mem φ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)

/-- Clause `(c2)` (`not_mem`) for the `(2) → (1)` lift under `IsSmallSaturated κ μ`. -/
theorem smallSat_not_mem (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ sets) (hinf : ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ)
    (S : Set (L[[C]].SentenceInf ι)) (hS : ∀ φ ∈ S, φ.not ∈ σ) :
    σ ∪ moveNeg '' S ∈ sets ∧ (∀ ψ ∈ σ ∪ moveNeg '' S, IsInfFormula κ ψ) ∧
      Cardinal.lift.{uμ, max u uC v uι} #(σ ∪ moveNeg '' S : Set _) <
        Cardinal.lift.{max u uC v uι, uμ} μ :=
  smallSat_adjoin_of_local hκ hμ hsat Q hQ hσ hinf hcard
    (by
      rintro _ ⟨φ, hφ, rfl⟩
      exact isInfFormula_moveNeg (isInfFormula_not_iff.mp (hinf _ (hS φ hφ))))
    (hasCardinalLT_image_lt (hasCardinalLT_of_mapsTo_inj hcard not_injective hS) moveNeg)
    S (fun φ ↦ {φ.not}) (fun φ ↦ {moveNeg φ})
    (by rintro _ ⟨φ, hφ, rfl⟩; exact ⟨φ, hφ, rfl⟩)
    (fun φ hφ _ h ↦ h ▸ hS φ hφ) (fun _ _ ↦ hasCardinalLT_finite_set hκ _ (Set.finite_singleton _))
    fun I_t σ_t _ _ hσt hreq ↦
      ⟨_, Q.not_mem σ_t hσt I_t fun φ hφ ↦ hreq φ hφ rfl, Set.subset_union_left,
        fun φ hφ _ h ↦ Or.inr ⟨φ, hφ, h.symm⟩⟩

/-- Clause `(c3)` (`iInf_mem`) for the `(2) → (1)` lift under `IsSmallSaturated κ μ`. -/
theorem smallSat_iInf_mem (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    (hκμ : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ sets) (hinf : ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ)
    (S : Set (ι → L[[C]].SentenceInf ι))
    (hS : ∀ φs ∈ S, (BoundedFormulaInf.iInf φs : L[[C]].SentenceInf ι) ∈ σ) :
    σ ∪ (⋃ φs ∈ S, Set.range φs) ∈ sets ∧
      (∀ ψ ∈ σ ∪ (⋃ φs ∈ S, Set.range φs), IsInfFormula κ ψ) ∧
      Cardinal.lift.{uμ, max u uC v uι} #(σ ∪ (⋃ φs ∈ S, Set.range φs) : Set _) <
        Cardinal.lift.{max u uC v uι, uμ} μ :=
  smallSat_adjoin_of_local hκ hμ hsat Q hQ hσ hinf hcard
    (fun ψ hψ ↦ by
      obtain ⟨φs, hφs, i, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_range] using hψ
      exact (isInfFormula_iInf_iff.mp (hinf _ (hS φs hφs))).1 i)
    (card_biUnion_iInf_lt hμ hκμ hinf hcard hS)
    S (fun φs ↦ {BoundedFormulaInf.iInf φs}) Set.range
    (fun _ hψ ↦ by simpa only [Set.mem_iUnion, exists_prop] using hψ)
    (fun φs hφs _ h ↦ h ▸ hS φs hφs)
    (fun _ _ ↦ hasCardinalLT_finite_set hκ _ (Set.finite_singleton _))
    fun I_t σ_t _ _ hσt hreq ↦
      ⟨_, Q.iInf_mem σ_t hσt I_t fun φs hφs ↦ hreq φs hφs rfl, Set.subset_union_left,
        fun φs hφs _ h ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨φs, hφs, h⟩)⟩

/-- Clause `(c4)` (`all_mem`) for the `(2) → (1)` lift under `IsSmallSaturated κ μ`. -/
theorem smallSat_all_mem (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ sets) (hinf : ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ)
    (S : Set (L[[C]].BoundedFormulaInf ι Empty 1)) (hS : ∀ φ ∈ S, φ.all ∈ σ)
    (D : Set C) (hD : Cardinal.lift.{uμ, uC} #D < Cardinal.lift.{uC, uμ} μ) :
    σ ∪ {ψ | ∃ φ ∈ S, ∃ c ∈ D, ψ = φ.inst (L.con c).term} ∈ sets ∧
      (∀ ψ ∈ σ ∪ {ψ | ∃ φ ∈ S, ∃ c ∈ D, ψ = φ.inst (L.con c).term}, IsInfFormula κ ψ) ∧
      Cardinal.lift.{uμ, max u uC v uι}
          #(σ ∪ {ψ | ∃ φ ∈ S, ∃ c ∈ D, ψ = φ.inst (L.con c).term} : Set _) <
        Cardinal.lift.{max u uC v uι, uμ} μ :=
  smallSat_adjoin_of_local hκ hμ hsat Q hQ hσ hinf hcard
    (by rintro _ ⟨φ, hφ, _, _, rfl⟩; exact (isInfFormula_all_iff.mp (hinf _ (hS φ hφ))).inst _)
    ((hasCardinalLT_prod hμ.aleph0_le
      (hasCardinalLT_of_mapsTo_inj hcard (fun _ _ ↦ BoundedFormulaInf.all.inj) hS)
      hD).of_surjective
      (fun p ↦ ⟨p.1.1.inst (L.con p.2.1).term, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩)
      fun ⟨_, φ, hφ, c, hc, rfl⟩ ↦ ⟨(⟨φ, hφ⟩, ⟨c, hc⟩), rfl⟩)
    {p : L[[C]].BoundedFormulaInf ι Empty 1 × C | p.1 ∈ S ∧ p.2 ∈ D}
    (fun p ↦ {p.1.all}) (fun p ↦ {p.1.inst (L.con p.2).term})
    (by rintro _ ⟨φ, hφ, c, hc, rfl⟩; exact ⟨(φ, c), ⟨hφ, hc⟩, rfl⟩)
    (fun p hp _ h ↦ h ▸ hS p.1 hp.1)
    (fun _ _ ↦ hasCardinalLT_finite_set hκ _ (Set.finite_singleton _))
    fun I_t σ_t _ hIt_lt hσt hreq ↦
      ⟨_, Q.all_mem σ_t hσt (Prod.fst '' I_t) (by rintro _ ⟨p, hp, rfl⟩; exact hreq p hp rfl)
        (Prod.snd '' I_t) (hasCardinalLT_image_lt hIt_lt Prod.snd),
        Set.subset_union_left, fun p hp _ h ↦ Or.inr ⟨p.1, ⟨p, hp, rfl⟩, p.2, ⟨p, hp, rfl⟩, h⟩⟩

/-- Clause `(c7)` (`eq_symm`) for the `(2) → (1)` lift under `IsSmallSaturated κ μ`. -/
theorem smallSat_eq_symm (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ sets) (hinf : ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ)
    (S : Set (C × C))
    (hS : ∀ p ∈ S, (BoundedFormulaInf.equal (L.con p.1).term (L.con p.2).term :
      L[[C]].SentenceInf ι) ∈ σ) :
    σ ∪ {ψ | ∃ p ∈ S, ψ = BoundedFormulaInf.equal (L.con p.2).term (L.con p.1).term} ∈ sets ∧
      (∀ ψ ∈ σ ∪ {ψ | ∃ p ∈ S,
          ψ = BoundedFormulaInf.equal (L.con p.2).term (L.con p.1).term},
        IsInfFormula κ ψ) ∧
      Cardinal.lift.{uμ, max u uC v uι}
          #(σ ∪ {ψ | ∃ p ∈ S,
            ψ = BoundedFormulaInf.equal (L.con p.2).term (L.con p.1).term} : Set _) <
        Cardinal.lift.{max u uC v uι, uμ} μ :=
  smallSat_adjoin_of_local hκ hμ hsat Q hQ hσ hinf hcard
    (by rintro _ ⟨_, _, rfl⟩; exact isInfFormula_equal _ _)
    (hasCardinalLT_setOf_exists (hasCardinalLT_of_mapsTo_inj hcard equal_con_injective hS)
      fun p ↦ BoundedFormulaInf.equal (L.con p.2).term (L.con p.1).term)
    S (fun p ↦ {BoundedFormulaInf.equal (L.con p.1).term (L.con p.2).term})
    (fun p ↦ {BoundedFormulaInf.equal (L.con p.2).term (L.con p.1).term})
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)
    (fun p hp _ h ↦ h ▸ hS p hp)
    (fun _ _ ↦ hasCardinalLT_finite_set hκ _ (Set.finite_singleton _))
    fun I_t σ_t _ _ hσt hreq ↦
      ⟨_, Q.eq_symm σ_t hσt I_t fun p hp ↦ hreq p hp rfl, Set.subset_union_left,
        fun p hp _ h ↦ Or.inr ⟨p, hp, h⟩⟩

/-- Clause `(c8)` (`eq_subst`) for the `(2) → (1)` lift under `IsSmallSaturated κ μ`. -/
theorem smallSat_eq_subst (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    {sets : Set (L[[C]].TheoryInf ι)} (hsat : IsSmallSaturated κ μ sets)
    (Q : InfConsistencyProperty L ι κ C κ) (hQ : Q.sets = smallSubsetsSet sets κ)
    {σ : L[[C]].TheoryInf ι} (hσ : σ ∈ sets) (hinf : ∀ φ ∈ σ, IsInfFormula κ φ)
    (hcard : Cardinal.lift.{uμ, max u uC v uι} #σ < Cardinal.lift.{max u uC v uι, uμ} μ)
    (S : Set (L[[C]].BoundedFormulaInf ι Empty 1 × C × L[[C]].Term (Empty ⊕ Fin 0)))
    (hS_card : Cardinal.lift.{uμ, max u uC v uι} #S < Cardinal.lift.{max u uC v uι, uμ} μ)
    (hS : ∀ t ∈ S, IsInfFormula κ t.1 ∧ t.1.inst t.2.2 ∈ σ ∧
      (BoundedFormulaInf.equal (L.con t.2.1).term t.2.2 : L[[C]].SentenceInf ι) ∈ σ) :
    σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (L.con t.2.1).term} ∈ sets ∧
      (∀ ψ ∈ σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (L.con t.2.1).term}, IsInfFormula κ ψ) ∧
      Cardinal.lift.{uμ, max u uC v uι}
          #(σ ∪ {ψ | ∃ t ∈ S, ψ = t.1.inst (L.con t.2.1).term} : Set _) <
        Cardinal.lift.{max u uC v uι, uμ} μ :=
  smallSat_adjoin_of_local hκ hμ hsat Q hQ hσ hinf hcard
    (by rintro _ ⟨t, ht, rfl⟩; exact (hS t ht).1.inst _)
    (hasCardinalLT_setOf_exists hS_card fun t ↦ t.1.inst (L.con t.2.1).term)
    S (fun t ↦ {t.1.inst t.2.2, BoundedFormulaInf.equal (L.con t.2.1).term t.2.2})
    (fun t ↦ {t.1.inst (L.con t.2.1).term})
    (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩)
    (by rintro t ht _ (rfl | rfl); exacts [(hS t ht).2.1, (hS t ht).2.2])
    (fun _ _ ↦ hasCardinalLT_finite_set hκ _ ((Set.finite_singleton _).insert _))
    fun I_t σ_t hIt_sub hIt_lt hσt hreq ↦
      ⟨_, Q.eq_subst σ_t hσt I_t hIt_lt fun t ht ↦
        ⟨(hS t (hIt_sub ht)).1, hreq t ht (Set.mem_insert _ _),
          hreq t ht (Set.mem_insert_of_mem _ rfl)⟩,
        Set.subset_union_left, fun t ht _ h ↦ Or.inr ⟨t, ht, h⟩⟩

end NonUltrafilterClauses

end Papers.arxiv_2609_26509
