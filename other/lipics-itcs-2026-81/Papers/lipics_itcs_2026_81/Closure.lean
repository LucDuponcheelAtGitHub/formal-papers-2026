module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Alexander Knop,
   "Supercritical Tradeoff Between Size and Depth for Resolution over Parities",
   lipics-itcs-2026-81, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_81.ResXor
import Papers.lipics_itcs_2026_81.SubspaceTransversal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Closure (`Cl`) and Safeness (`Lemmas 7, 8`)

This module formalizes Section 2.4 (Part I) of `lipics-itcs-2026-81`:
* Block columns (`colVec`, `blockSpan`) and safeness (`IsSafe`) over `𝔽₂` (`ZMod 2`).
* Uniqueness and basic properties of closure (`closure`, `Lemmas 7, 8`).
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `Bool ≃ ZMod 2` equivalence sending `false ↦ 0` and `true ↦ 1`. -/
@[expose] def boolToZMod2Equiv : Bool ≃ ZMod 2 where
  toFun := boolToZMod2
  invFun := zmod2ToBool
  left_inv := zmod2ToBool_boolToZMod2
  right_inv := boolToZMod2_zmod2ToBool

theorem finrank_zmod2_card {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] [Fintype E] :
    Fintype.card E = 2 ^ Module.finrank (ZMod 2) E := by
  let b := Module.finBasis (ZMod 2) E
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem submodule_card_eq_two_pow {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (K : Submodule (ZMod 2) E) [Fintype K] :
    Fintype.card K = 2 ^ Module.finrank (ZMod 2) K :=
  finrank_zmod2_card

/-- Set of linear forms occurring in linear system `Ψ`. -/
@[expose] def LinearSystem.formSet {V : Type*} (Ψ : LinearSystem V) : Set (LinearForm V) :=
  { f | ∃ e ∈ Ψ, e.form = f }

theorem LinearSystem.mem_formSet_iff {V : Type*} {Ψ : LinearSystem V} {f : LinearForm V} :
    f ∈ Ψ.formSet ↔ ∃ e ∈ Ψ, e.form = f := Iff.rfl

theorem LinearSystem.formSet_eq_coe_forms {V : Type*} [DecidableEq V] (Ψ : LinearSystem V) :
    Ψ.formSet = (Ψ.forms : Set (LinearForm V)) := by
  ext f
  rw [Finset.mem_coe, LinearSystem.mem_forms_iff]
  rfl

/-! ### Block Columns, Safeness, and Closure (`Cl`) -/

section ClosureSection

variable {V : Type*} {ℓ : ℕ}

/-- Column `(i, j)` of the coefficient matrix of `F`, as an element of the dual space
`Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F)`. -/
@[expose] noncomputable def colVec (F : Set (LinearForm (V × Fin ℓ))) (x : V × Fin ℓ) :
    Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F) where
  toFun f := f.1 x
  map_add' f g := by simp
  map_smul' a f := by simp

theorem colVec_apply (F : Set (LinearForm (V × Fin ℓ))) (x : V × Fin ℓ)
    (f : Submodule.span (ZMod 2) F) :
    colVec F x f = f.1 x := rfl

/-- Subspace `⟨M_i⟩` spanned by the columns in block `i : V`. -/
@[expose] noncomputable def blockSpan (F : Set (LinearForm (V × Fin ℓ))) (i : V) :
    Submodule (ZMod 2) (Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F)) :=
  Submodule.span (ZMod 2) (Set.range fun j : Fin ℓ => colVec F (i, j))

theorem blockSpan_eq_span (F : Set (LinearForm (V × Fin ℓ))) (i : V) :
    blockSpan F i = Submodule.span (ZMod 2) (Set.range fun j : Fin ℓ => colVec F (i, j)) := rfl

theorem colVec_mem_blockSpan (F : Set (LinearForm (V × Fin ℓ))) (i : V) (j : Fin ℓ) :
    colVec F (i, j) ∈ blockSpan F i :=
  Submodule.subset_span ⟨j, rfl⟩

noncomputable instance instFiniteSpan [Finite V] (F : Set (LinearForm (V × Fin ℓ))) :
    FiniteDimensional (ZMod 2) (Submodule.span (ZMod 2) F) := by
  let _ : Fintype V := Fintype.ofFinite V
  let emb : Submodule.span (ZMod 2) F →ₗ[ZMod 2] (V × Fin ℓ → ZMod 2) :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (V × Fin ℓ)).toLinearMap.comp
      (Submodule.subtype _)
  have hemb : Function.Injective emb :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (V × Fin ℓ)).injective.comp
      Subtype.coe_injective
  exact Module.Finite.of_injective emb hemb

/-- A block subset `I : Finset V` is **safe** for `F` if there exist `A ⊆ I` and columns
`colVec F (a, j a) ∈ M_a` (`a ∈ A`) forming a basis of `I.sup (blockSpan F)`. -/
@[expose] def IsSafe (F : Set (LinearForm (V × Fin ℓ))) (I : Finset V) : Prop :=
  ∃ (A : Finset V) (_ : A ⊆ I) (j : A → Fin ℓ),
    LinearIndependent (ZMod 2) (fun a => colVec F (a.1, j a)) ∧
    Submodule.span (ZMod 2) (Set.range fun a : A => colVec F (a.1, j a)) = I.sup (blockSpan F)

theorem isSafe_empty (F : Set (LinearForm (V × Fin ℓ))) : IsSafe F ∅ :=
  ⟨∅, Finset.Subset.rfl, fun a => (Finset.notMem_empty a.1 a.2).elim,
    linearIndependent_empty_type, by simp⟩

/-- Dual restriction linear map `(span F₁)^* ← (span F₂)^*` for `span F₁ ≤ span F₂`. -/
@[expose] noncomputable def dualRestrict {F₁ F₂ : Set (LinearForm (V × Fin ℓ))}
    (hsub : Submodule.span (ZMod 2) F₁ ≤ Submodule.span (ZMod 2) F₂) :
    Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F₂) →ₗ[ZMod 2]
      Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F₁) :=
  LinearMap.dualMap (Submodule.inclusion hsub)

@[simp] theorem dualRestrict_colVec {F₁ F₂ : Set (LinearForm (V × Fin ℓ))}
    (hsub : Submodule.span (ZMod 2) F₁ ≤ Submodule.span (ZMod 2) F₂) (x : V × Fin ℓ) :
    dualRestrict hsub (colVec F₂ x) = colVec F₁ x := by
  ext f
  rfl

theorem dualRestrict_surjective {F₁ F₂ : Set (LinearForm (V × Fin ℓ))}
    (hsub : Submodule.span (ZMod 2) F₁ ≤ Submodule.span (ZMod 2) F₂) :
    Function.Surjective (dualRestrict hsub) :=
  LinearMap.dualMap_surjective_of_injective (Submodule.inclusion_injective hsub)

@[simp] theorem map_dualRestrict_blockSpan {F₁ F₂ : Set (LinearForm (V × Fin ℓ))}
    (hsub : Submodule.span (ZMod 2) F₁ ≤ Submodule.span (ZMod 2) F₂) (i : V) :
    (blockSpan F₂ i).map (dualRestrict hsub) = blockSpan F₁ i := by
  rw [blockSpan, blockSpan, Submodule.map_span, ← Set.range_comp]
  simp [Function.comp_def]

@[simp] theorem map_dualRestrict_sup_blockSpan {F₁ F₂ : Set (LinearForm (V × Fin ℓ))}
    (hsub : Submodule.span (ZMod 2) F₁ ≤ Submodule.span (ZMod 2) F₂) (I : Finset V) :
    (I.sup (blockSpan F₂)).map (dualRestrict hsub) = I.sup (blockSpan F₁) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.sup_insert, Submodule.map_sup, ih, map_dualRestrict_blockSpan, Finset.sup_insert]

/-- **Lemma 7 (union of safe sets)**: if `I₁` and `I₂` are safe for `F`, then `I₁ ∪ I₂` is safe. -/
theorem lemma7_isSafe_union [DecidableEq V] {F : Set (LinearForm (V × Fin ℓ))} {I₁ I₂ : Finset V}
    (h₁ : IsSafe F I₁) (h₂ : IsSafe F I₂) : IsSafe F (I₁ ∪ I₂) := by
  classical
  obtain ⟨A₁, hA₁I, j₁, hind₁, hspan₁⟩ := h₁
  obtain ⟨A₂, hA₂I, j₂, hind₂, hspan₂⟩ := h₂
  let E := Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F)
  let W₁ : Submodule (ZMod 2) E := I₁.sup (blockSpan F)
  let W₂ : Submodule (ZMod 2) E := I₂.sup (blockSpan F)
  let W₁₂ : Submodule (ZMod 2) E := (I₁ ∪ I₂).sup (blockSpan F)
  have hW₁₂ : W₁₂ = W₁ ⊔ W₂ := Finset.sup_union
  let q := W₁.mkQ
  let imgA₂ : Set E := Set.range fun a : A₂ => colVec F (a.1, j₂ a)
  let Q_sub : Submodule (ZMod 2) (E ⧸ W₁) := W₁₂.map q
  have hQ_sub_span : Submodule.span (ZMod 2) (q '' imgA₂) = Q_sub := by
    rw [← Submodule.map_span, hspan₂]
    refine le_antisymm (Submodule.map_mono (by rw [hW₁₂]; exact le_sup_right)) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ W₁ ⊔ W₂ := hW₁₂ ▸ hv
    rw [Submodule.mem_sup] at hv'
    rcases hv' with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W₁).2 hv₁, zero_add]
    exact Submodule.mem_map_of_mem hv₂
  obtain ⟨B_sub, hB_sub_img, hB_span, hB_ind⟩ :=
    exists_linearIndependent (ZMod 2) (q '' imgA₂)
  have hB_span' : Submodule.span (ZMod 2) B_sub = Q_sub := hB_span.trans hQ_sub_span
  have hB_fin : Finite B_sub := Set.Finite.to_subtype
    (((Set.finite_range _).image q).subset hB_sub_img)
  let _ : Fintype B_sub := Fintype.ofFinite B_sub
  have hchoose : ∀ x : B_sub, ∃ a : A₂, q (colVec F (a.1, j₂ a)) = x.1 := fun x => by
    obtain ⟨y, hy, hyq⟩ := hB_sub_img x.2
    obtain ⟨a, ha⟩ := hy
    dsimp only at ha
    exact ⟨a, by rw [ha]; exact hyq⟩
  choose a_of ha_of using hchoose
  let A₂' : Finset V := (Finset.univ : Finset B_sub).image (fun x => (a_of x).1)
  have hA₂'_sub : A₂' ⊆ A₂ := Finset.image_subset_iff.2 fun x _ => (a_of x).2
  have hA₂'_disj : Disjoint I₁ A₂' := Finset.disjoint_left.2 fun v hv₁ hv₂ => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hv₂
    have hvW₁ : colVec F ((a_of x).1, j₂ (a_of x)) ∈ W₁ :=
      Finset.le_sup (f := blockSpan F) hv₁ (colVec_mem_blockSpan F _ _)
    have hq0 : (x : E ⧸ W₁) = 0 := by
      rw [← ha_of x]
      exact (Submodule.Quotient.mk_eq_zero W₁).2 hvW₁
    exact hB_ind.ne_zero x hq0
  have hA₁₂_disj : Disjoint A₁ A₂' := Finset.disjoint_of_subset_left hA₁I hA₂'_disj
  have hex_x : ∀ a : A₂', ∃ x : B_sub, (a_of x).1 = a.1 := fun a => by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.1 a.2
    exact ⟨x, hx⟩
  choose x_of hx_of using hex_x
  have hx_of_inj : Function.Injective x_of := fun a₁ a₂ heq => by
    apply Subtype.ext
    rw [← hx_of a₁, ← hx_of a₂, heq]
  let j_comb : ↑(A₁ ∪ A₂') → Fin ℓ := fun a =>
    if ha₁ : a.1 ∈ A₁ then j₁ ⟨a.1, ha₁⟩
    else j₂ ⟨a.1, hA₂'_sub ((Finset.mem_union.1 a.2).resolve_left ha₁)⟩
  refine ⟨A₁ ∪ A₂', Finset.union_subset (hA₁I.trans Finset.subset_union_left)
      ((hA₂'_sub.trans hA₂I).trans Finset.subset_union_right), j_comb, ?_, ?_⟩
  · rw [linearIndependent_iff']
    intro s g hrel a ha
    let s₁ := s.filter fun b => b.1 ∈ A₁
    let s₂ := s.filter fun b => b.1 ∉ A₁
    have hs₁_sum_in : (∑ b ∈ s₁, g b • colVec F (b.1, j_comb b)) ∈ W₁ := by
      refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
      have hb₁ : b.1 ∈ A₁ := (Finset.mem_filter.1 hb).2
      have hjb : j_comb b = j₁ ⟨b.1, hb₁⟩ := dite_eq_left hb₁
      rw [hjb]
      exact Finset.le_sup (f := blockSpan F) (hA₁I hb₁) (colVec_mem_blockSpan F _ _)
    have hq_rel : ∑ b ∈ s₂, g b • q (colVec F (b.1, j_comb b)) = 0 := by
      have hsum_split : ∑ b ∈ s, g b • colVec F (b.1, j_comb b) =
          (∑ b ∈ s₁, g b • colVec F (b.1, j_comb b)) +
          (∑ b ∈ s₂, g b • colVec F (b.1, j_comb b)) := by
        simpa [s₁, s₂] using (Finset.sum_filter_add_sum_filter_not s (fun b => b.1 ∈ A₁)
          (fun b => g b • colVec F (b.1, j_comb b))).symm
      rw [hsum_split] at hrel
      have hq := congrArg q hrel
      rw [map_zero, map_add, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero W₁).2 hs₁_sum_in, zero_add, map_sum] at hq
      simpa only [map_smul] using hq
    let map₂ : {b // b ∈ s₂} → B_sub := fun b =>
      x_of ⟨b.1.1, (Finset.mem_union.1 b.1.2).resolve_left (Finset.mem_filter.1 b.2).2⟩
    have hmap₂_inj : Function.Injective map₂ := fun b₁ b₂ heq => by
      have h : b₁.1.1 = b₂.1.1 := congrArg (Subtype.val : A₂' → V) (hx_of_inj heq)
      exact Subtype.ext (Subtype.ext h)
    have hind_s₂ : LinearIndependent (ZMod 2) (fun b : {b // b ∈ s₂} => (map₂ b : E ⧸ W₁)) :=
      hB_ind.comp map₂ hmap₂_inj
    have hq_rel_sub : ∑ b ∈ s₂.attach, g b.1 • (map₂ b : E ⧸ W₁) = 0 := by
      rw [← hq_rel, ← Finset.sum_attach s₂ (fun b => g b • q (colVec F (b.1, j_comb b)))]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have hb_not : b.1.1 ∉ A₁ := (Finset.mem_filter.1 b.2).2
      have hb_in : b.1.1 ∈ A₂' := (Finset.mem_union.1 b.1.2).resolve_left hb_not
      have hjb : j_comb b.1 = j₂ ⟨b.1.1, hA₂'_sub hb_in⟩ := dite_eq_right hb_not
      have hax : a_of (map₂ b) = ⟨b.1.1, hA₂'_sub hb_in⟩ := Subtype.ext (hx_of ⟨b.1.1, hb_in⟩)
      have hcol : colVec F (b.1.1, j_comb b.1) =
          colVec F ((a_of (map₂ b)).1, j₂ (a_of (map₂ b))) := by
        rw [hjb]
        exact congrArg (fun z : A₂ => colVec F (z.1, j₂ z)) hax.symm
      rw [hcol, ha_of]
    have hs₂_zero : ∀ b ∈ s₂, g b = 0 := fun b hb =>
      (linearIndependent_iff'.1 hind_s₂) Finset.univ (fun b' => g b'.1)
        (by simpa using hq_rel_sub) ⟨b, hb⟩ (Finset.mem_univ _)
    let map₁ : {b // b ∈ s₁} → A₁ := fun b => ⟨b.1.1, (Finset.mem_filter.1 b.2).2⟩
    have hmap₁_inj : Function.Injective map₁ := fun b₁ b₂ heq => by
      have h : b₁.1.1 = b₂.1.1 := congrArg (Subtype.val : A₁ → V) heq
      exact Subtype.ext (Subtype.ext h)
    have hind_s₁ : LinearIndependent (ZMod 2)
        (fun b : {b // b ∈ s₁} => colVec F ((map₁ b).1, j₁ (map₁ b))) :=
      hind₁.comp map₁ hmap₁_inj
    have hsum₁_zero : ∑ b ∈ s₁.attach, g b.1 • colVec F ((map₁ b).1, j₁ (map₁ b)) = 0 := by
      have hsplit : ∑ b ∈ s, g b • colVec F (b.1, j_comb b) =
          (∑ b ∈ s₁, g b • colVec F (b.1, j_comb b)) +
          (∑ b ∈ s₂, g b • colVec F (b.1, j_comb b)) := by
        simpa [s₁, s₂] using (Finset.sum_filter_add_sum_filter_not s (fun b => b.1 ∈ A₁)
          (fun b => g b • colVec F (b.1, j_comb b))).symm
      rw [hsplit] at hrel
      have hs₂z : ∑ b ∈ s₂, g b • colVec F (b.1, j_comb b) = 0 :=
        Finset.sum_eq_zero fun b hb => by rw [hs₂_zero b hb, zero_smul]
      rw [hs₂z, add_zero] at hrel
      rw [← hrel, ← Finset.sum_attach s₁ (fun b => g b • colVec F (b.1, j_comb b))]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb₁ : b.1.1 ∈ A₁ := (Finset.mem_filter.1 b.2).2
      have hjb : j_comb b.1 = j₁ (map₁ b) := dite_eq_left hb₁
      rw [hjb]
    by_cases ha₁ : a.1 ∈ A₁
    · exact (linearIndependent_iff'.1 hind_s₁) Finset.univ (fun b' => g b'.1)
        (by simpa using hsum₁_zero) ⟨a, Finset.mem_filter.2 ⟨ha, ha₁⟩⟩ (Finset.mem_univ _)
    · exact hs₂_zero a (Finset.mem_filter.2 ⟨ha, ha₁⟩)
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      have haU : a.1 ∈ I₁ ∪ I₂ := by
        rcases Finset.mem_union.1 a.2 with ha₁ | ha₂
        · exact Finset.mem_union_left _ (hA₁I ha₁)
        · exact Finset.mem_union_right _ (hA₂I (hA₂'_sub ha₂))
      exact Finset.le_sup (f := blockSpan F) haU (colVec_mem_blockSpan F _ _)
    · intro v hv
      have hqv : q v ∈ Q_sub := Submodule.mem_map_of_mem hv
      rw [← hB_span', Finsupp.mem_span_iff_linearCombination] at hqv
      obtain ⟨c, hc⟩ := hqv
      have hlift : ∀ x : B_sub, ∃ a : ↑(A₁ ∪ A₂'),
          q (colVec F (a.1, j_comb a)) = x.1 := fun x => by
        have hxA : (a_of x).1 ∈ A₂' := Finset.mem_image_of_mem _ (Finset.mem_univ x)
        have hnot1 : (a_of x).1 ∉ A₁ :=
          fun hmem => Finset.disjoint_left.1 hA₁₂_disj hmem hxA
        refine ⟨⟨(a_of x).1, Finset.mem_union_right _ hxA⟩, ?_⟩
        have hjb : j_comb ⟨(a_of x).1, Finset.mem_union_right _ hxA⟩ = j₂ (a_of x) :=
          dite_eq_right hnot1
        rw [hjb, ha_of x]
      choose lift_a hlift_a using hlift
      let u : E := c.sum fun x r => r • colVec F ((lift_a x).1, j_comb (lift_a x))
      have hu_mem : u ∈ Submodule.span (ZMod 2) (Set.range fun a : ↑(A₁ ∪ A₂') =>
          colVec F (a.1, j_comb a)) := by
        refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨lift_a x, rfl⟩
      have hqu : q u = q v := by
        rw [← hc]
        dsimp only [u, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, hlift_a x]
      have hvu_W₁ : v - u ∈ W₁ := by
        rw [← Submodule.Quotient.mk_eq_zero W₁, ← Submodule.mkQ_apply]
        change q (v - u) = 0
        rw [map_sub, hqu, sub_self]
      have hvu_W₁' : v - u ∈ I₁.sup (blockSpan F) := hvu_W₁
      rw [← hspan₁] at hvu_W₁'
      have hvu_mem : v - u ∈ Submodule.span (ZMod 2) (Set.range fun a : ↑(A₁ ∪ A₂') =>
          colVec F (a.1, j_comb a)) := by
        refine Submodule.span_mono ?_ hvu_W₁'
        rintro _ ⟨a, rfl⟩
        refine ⟨⟨a.1, Finset.mem_union_left _ a.2⟩, ?_⟩
        simp [j_comb, a.2]
      have heq : v = (v - u) + u := by abel
      rw [heq]
      exact Submodule.add_mem _ hvu_mem hu_mem

/-- The **closure** `Cl(F)` of linear forms `F`: the intersection of all `S` whose complement is
safe for `F`. -/
@[expose] noncomputable def closure [Fintype V] [DecidableEq V]
    (F : Set (LinearForm (V × Fin ℓ))) : Finset V :=
  @Finset.filter V (fun v => ∀ S : Finset V, IsSafe F (Finset.univ \ S) → v ∈ S)
    (Classical.decPred _) Finset.univ

theorem mem_closure_iff [Fintype V] [DecidableEq V]
    {F : Set (LinearForm (V × Fin ℓ))} {v : V} :
    v ∈ closure F ↔ ∀ S : Finset V, IsSafe F (Finset.univ \ S) → v ∈ S := by
  classical
  simp [closure]

theorem isSafe_compl_closure [Fintype V] [DecidableEq V]
    (F : Set (LinearForm (V × Fin ℓ))) :
    IsSafe F (Finset.univ \ closure F) := by
  classical
  have hex : ∀ v : ↑(Finset.univ \ closure F),
      ∃ S : Finset V, IsSafe F (Finset.univ \ S) ∧ v.1 ∉ S := fun v => by
    have hnot : v.1 ∉ closure F := (Finset.mem_sdiff.1 v.2).2
    rw [mem_closure_iff] at hnot
    push Not at hnot
    exact hnot
  choose S_of hS_safe hS_nmem using hex
  let I_of : ↑(Finset.univ \ closure F) → Finset V := fun v => Finset.univ \ S_of v
  have hbi : Finset.univ \ closure F = (Finset.univ \ closure F).attach.biUnion I_of := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_sdiff,
      Finset.mem_univ, I_of]
    constructor
    · intro hx
      exact ⟨⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩⟩, hS_nmem _⟩
    · rintro ⟨⟨v, _⟩, hxnS⟩ hxCl
      exact hxnS ((mem_closure_iff.1 hxCl) (S_of _) (hS_safe _))
  rw [hbi]
  induction (Finset.univ \ closure F).attach using Finset.induction with
  | empty => simpa using isSafe_empty F
  | @insert v s _ ih =>
    rw [Finset.biUnion_insert]
    exact lemma7_isSafe_union (hS_safe v) ih

/-- **Lemma 7 (uniqueness of minimal closure)**: `closure F` is the unique inclusion-minimal set
`S` such that `Finset.univ \ S` is safe for `F`. -/
theorem lemma7_closure_unique [Fintype V] [DecidableEq V]
    {F : Set (LinearForm (V × Fin ℓ))} {S : Finset V}
    (hsafe : IsSafe F (Finset.univ \ S))
    (hmin : ∀ S' ⊂ S, ¬ IsSafe F (Finset.univ \ S')) :
    S = closure F := by
  have hsub : closure F ⊆ S := fun _ hv => mem_closure_iff.1 hv S hsafe
  rcases eq_or_ssubset_of_subset hsub with h | hss
  · exact h.symm
  · exact absurd (isSafe_compl_closure F) (hmin (closure F) hss)

private theorem isSafe_of_span_le {F₁ F₂ : Set (LinearForm (V × Fin ℓ))}
    (hsub : Submodule.span (ZMod 2) F₁ ≤ Submodule.span (ZMod 2) F₂)
    {I : Finset V} (h : IsSafe F₂ I) : IsSafe F₁ I := by
  classical
  obtain ⟨A, hAI, j, _, hspan⟩ := h
  let π := dualRestrict hsub
  let cols₁ : Set (Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F₁)) :=
    Set.range fun a : A => colVec F₁ (a.1, j a)
  have hspan₁ : Submodule.span (ZMod 2) cols₁ = I.sup (blockSpan F₁) := by
    have hmap_img : cols₁ = π '' Set.range fun a : A => colVec F₂ (a.1, j a) := by
      ext y
      simp only [cols₁, Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨colVec F₂ (a.1, j a), ⟨a, rfl⟩, dualRestrict_colVec hsub _⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, (dualRestrict_colVec hsub _).symm⟩
    rw [hmap_img, ← Submodule.map_span, hspan, map_dualRestrict_sup_blockSpan]
  obtain ⟨B, hB_sub, hB_span, hB_ind⟩ := exists_linearIndependent (ZMod 2) cols₁
  have hB_fin : Finite B := Set.Finite.to_subtype ((Set.finite_range _).subset hB_sub)
  let _ : Fintype B := Fintype.ofFinite B
  have hpick : ∀ x : B, ∃ a : A, colVec F₁ (a.1, j a) = x.1 := fun x => hB_sub x.2
  choose a_of ha_of using hpick
  let A' : Finset V := (Finset.univ : Finset B).image (fun x => (a_of x).1)
  have hA'A : A' ⊆ A := Finset.image_subset_iff.2 fun x _ => (a_of x).2
  have hex : ∀ a : A', ∃ x : B, (a_of x).1 = a.1 := fun a => by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.1 a.2
    exact ⟨x, hx⟩
  choose x_of hx_of using hex
  have hx_inj : Function.Injective x_of := fun a₁ a₂ heq =>
    Subtype.ext (by rw [← hx_of a₁, ← hx_of a₂, heq])
  have hcol : ∀ a : A', colVec F₁ (a.1, j ⟨a.1, hA'A a.2⟩) = (x_of a).1 := fun a => by
    have hax : a_of (x_of a) = ⟨a.1, hA'A a.2⟩ := Subtype.ext (hx_of a)
    rw [← ha_of (x_of a)]
    congr 2
    · exact (hx_of a).symm
    · exact congrArg j hax.symm
  refine ⟨A', hA'A.trans hAI, fun a => j ⟨a.1, hA'A a.2⟩, ?_, ?_⟩
  · have hcomp : (fun a : A' => colVec F₁ (a.1, j ⟨a.1, hA'A a.2⟩)) =
        (fun x : B => (x : Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F₁))) ∘ x_of :=
      funext hcol
    rw [hcomp]
    exact hB_ind.comp x_of hx_inj
  · have hrng : (Set.range fun a : A' => colVec F₁ (a.1, j ⟨a.1, hA'A a.2⟩)) = B := by
      ext y
      simp only [Set.mem_range]
      constructor
      · rintro ⟨a, rfl⟩
        rw [hcol a]
        exact (x_of a).2
      · intro hy
        have ha_mem : (a_of ⟨y, hy⟩).1 ∈ A' :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        let a : A' := ⟨(a_of ⟨y, hy⟩).1, ha_mem⟩
        have hax : a_of ⟨y, hy⟩ = ⟨a.1, hA'A a.2⟩ := rfl
        refine ⟨a, ?_⟩
        have hy' : colVec F₁ ((a_of ⟨y, hy⟩).1, j (a_of ⟨y, hy⟩)) = y := ha_of ⟨y, hy⟩
        rw [← hy']
    rw [hrng, hB_span, hspan₁]

/-- **Lemma 8 (1)**: Closure is monotone with respect to `F ⊆ G`. -/
theorem lemma8_closure_mono [Fintype V] [DecidableEq V]
    {F G : Set (LinearForm (V × Fin ℓ))} (hFG : F ⊆ G) :
    closure F ⊆ closure G := by
  intro _ hv
  rw [mem_closure_iff] at hv ⊢
  intro S hsafe
  exact hv S (isSafe_of_span_le (Submodule.span_mono hFG) hsafe)

theorem closure_span_le [Fintype V] [DecidableEq V]
    {F₁ F₂ : Set (LinearForm (V × Fin ℓ))}
    (hsub : Submodule.span (ZMod 2) F₁ ≤ Submodule.span (ZMod 2) F₂) :
    closure F₁ ⊆ closure F₂ := by
  intro _ hv
  rw [mem_closure_iff] at hv ⊢
  intro S hsafe
  exact hv S (isSafe_of_span_le hsub hsafe)

/-- **Lemma 8 (2)**: Closure depends only on the linear span: `Cl(F) = Cl(⟨F⟩)`. -/
theorem lemma8_closure_span [Fintype V] [DecidableEq V]
    (F : Set (LinearForm (V × Fin ℓ))) :
    closure F = closure (Submodule.span (ZMod 2) F : Set (LinearForm (V × Fin ℓ))) :=
  Finset.Subset.antisymm (closure_span_le (by rw [Submodule.span_span]))
    (closure_span_le (by rw [Submodule.span_span]))

end ClosureSection

end Papers.lipics_itcs_2026_81
