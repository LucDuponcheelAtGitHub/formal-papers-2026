module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zidong Gao, Miaomiao Ren, Mengya Yue, "The
   Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of
   the Continuum", arXiv:2601.07116, https://arxiv.org/abs/2601.07116. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07116.Defs
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.ModelTheory.Semantics

/-!
# Isoterm Preservation, Test Words `w_n`, and Zimin Words in `B_2^1`

Formalizes the isoterm invariance and word-projection machinery from `arXiv:2601.07116`
(`GRY.tex`) under standard Lean axioms:

- invariance of minimal words and isoterms under contiguous subwords, injective variable
  renamings, and injective ai-semiring homomorphisms (`IsMinimalWord.of_isSubword`,
  `IsIsoterm.of_isSubword`, `IsMinimalWord.map_of_injOn`, `IsIsoterm.map_of_injOn`,
  `IsIsoterm.of_injective_hom`, `bundled_M2_mem_variety_of_emb`);
- variable-deletion realization and absorption lemmas for unital ai-semirings
  (`realize_deleteVars_ite_one`, `deleteVars_absorb_of_absorb`);
- the six-letter isoterm criterion (`isIsoterm_wWord_of_xyxztz`) showing that every test word
  `w_n` (`n : ℕ+`) is an isoterm for any unital ai-semiring `S` with `M_2 ∈ V(S)` for which
  `xyxztz` is an isoterm;
- minimality of Zimin words `z_n` in the six-element Brandt ai-semiring `B_2^1`
  (`ziminWord_isMinimalWord_B21`), establishing that `xyxztz` and every `w_n` are isoterms for
  `B_2^1` (`xyxztz_isIsoterm_B21`, `wWord_isIsoterm_B21`).

## Main declarations

- `IsMinimalWord.of_isSubword`, `IsIsoterm.of_isSubword`, `IsMinimalWord.map_of_injOn`,
  `IsIsoterm.map_of_injOn`, `IsMinimalWord.of_injective_hom`, `IsIsoterm.of_injective_hom`,
  `bundled_M2_mem_variety_of_emb`, `vars_subset_of_bundled_M2_mem_variety`.
- `realize_deleteVars_ite_one`, `deleteVars_absorb_of_absorb`.
- `xyxztzWord`, `isIsoterm_wWord_of_xyxztz`.
- `B21.mulOneClass`, `ziminWord_isMinimalWord_B21`, `xyxztz_isIsoterm_B21`,
  `wWord_isIsoterm_B21`.

## Source correspondence

- `GRY.tex` (`arXiv:2601.07116`): Section 2 (subword and
  renaming closure of isoterms) and Section 3 (Proposition 3.5, and the
  cited minimality of Zimin words in `B_2^1`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2601_07116

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

private lemma xVar_eq (i : ℕ) : xVar i = 2 * i := rfl
private lemma yVar_eq (i : ℕ) : yVar i = 2 * i + 1 := rfl
private lemma ziminWordAux_zero_eq : ziminWordAux 0 = FreeSemigroup.of (xVar 1) := rfl
private lemma ziminWordAux_succ_eq (k : ℕ) :
    ziminWordAux (k + 1) = ziminWordAux k * FreeSemigroup.of (xVar (k + 2)) * ziminWordAux k :=
  rfl

/-! ### Subword, Renaming, and Embedding Invariance of Isoterms -/

section IsotermInvariance

private def wrapVal {S α : Type*} [Mul S] (v : α → S) (l : List α) (x : S) (r : List α) : S :=
  l.foldr (fun a acc ↦ v a * acc) (r.foldl (fun acc a ↦ acc * v a) x)

private lemma wrapVal_add {S α : Type*} [AddIdempSemiring S] (v : α → S) (l : List α)
    (x y : S) (r : List α) :
    wrapVal v l (x + y) r = wrapVal v l x r + wrapVal v l y r := by
  have hr : ∀ (a b : S) (r' : List α),
      r'.foldl (fun acc c ↦ acc * v c) (a + b) =
        r'.foldl (fun acc c ↦ acc * v c) a + r'.foldl (fun acc c ↦ acc * v c) b := by
    intro a b r'
    induction r' generalizing a b with
    | nil => rfl
    | cons c t ih => simp only [List.foldl_cons, right_distrib, ih]
  have hl : ∀ (l' : List α) (a b : S),
      l'.foldr (fun c acc ↦ v c * acc) (a + b) =
        l'.foldr (fun c acc ↦ v c * acc) a + l'.foldr (fun c acc ↦ v c * acc) b := by
    intro l' a b
    induction l' with
    | nil => rfl
    | cons c s ih => simp only [List.foldr_cons, ih, left_distrib]
  exact (congrArg (l.foldr (fun c acc ↦ v c * acc)) (hr x y r)).trans (hl l _ _)

private lemma lift_wrapList_eq_wrapVal {S α : Type*} [Semigroup S] (v : α → S)
    (l : List α) (q : FreeSemigroup α) (r : List α) :
    FreeSemigroup.lift v (FreeSemigroup.wrapList l q r) =
      wrapVal v l (FreeSemigroup.lift v q) r := by
  have h1 : FreeSemigroup.wrapList l q r =
      FreeSemigroup.prependList l (FreeSemigroup.appendList q r) :=
    FreeSemigroup.toList_injective (by simp [List.append_assoc])
  have hr : ∀ (u : FreeSemigroup α) (r' : List α),
      FreeSemigroup.lift v (FreeSemigroup.appendList u r') =
        r'.foldl (fun acc a ↦ acc * v a) (FreeSemigroup.lift v u) := by
    intro u r'
    induction r' generalizing u with
    | nil => exact congrArg (FreeSemigroup.lift v) (FreeSemigroup.toList_injective (by simp))
    | cons b t ih =>
      have happ : FreeSemigroup.appendList u (b :: t) =
          FreeSemigroup.appendList (u * FreeSemigroup.of b) t :=
        FreeSemigroup.toList_injective (by simp [List.append_assoc])
      rw [happ, ih, map_mul, FreeSemigroup.lift_of, List.foldl_cons]
  have hl : ∀ (l' : List α) (u : FreeSemigroup α),
      FreeSemigroup.lift v (FreeSemigroup.prependList l' u) =
        l'.foldr (fun a acc ↦ v a * acc) (FreeSemigroup.lift v u) := by
    intro l' u
    induction l' with
    | nil => rfl
    | cons a s ih =>
      have hpre : FreeSemigroup.prependList (a :: s) u =
          FreeSemigroup.of a * FreeSemigroup.prependList s u :=
        FreeSemigroup.toList_injective (by simp)
      rw [hpre, map_mul, FreeSemigroup.lift_of, ih, List.foldr_cons]
  rw [h1, hl, hr]; rfl

/-- Every contiguous subword of a minimal word is minimal. -/
theorem IsMinimalWord.of_isSubword {S : Type*} [AddIdempSemiring S] {α : Type*}
    {u w : FreeSemigroup α} (hw : IsMinimalWord S w) (hsub : u.IsSubword w) :
    IsMinimalWord S u := by
  rcases (FreeSemigroup.isSubword_iff u w).mp hsub with ⟨l, r, hlr⟩
  have hwrap : FreeSemigroup.wrapList l u r = w :=
    FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hlr)
  intro p hp
  have habs : SatisfiesEquation S
      (AddIdempSemiring.addTerm (FreeSemigroup.wrapList l p r).toTerm w.toTerm) w.toTerm := by
    rw [← hwrap]
    intro v
    have hpv : FreeSemigroup.lift v p + FreeSemigroup.lift v u = FreeSemigroup.lift v u := by
      simpa [AddIdempSemiring.realize_addTerm, FreeSemigroup.realize_toTerm] using hp v
    simp only [AddIdempSemiring.realize_addTerm, FreeSemigroup.realize_toTerm,
      lift_wrapList_eq_wrapVal, ← wrapVal_add, hpv]
  have hlist : l ++ (p.toList ++ r) = l ++ (u.toList ++ r) := by
    simpa [← hwrap, List.append_assoc] using congrArg FreeSemigroup.toList (hw _ habs)
  exact FreeSemigroup.toList_injective (List.append_cancel_right (List.append_cancel_left hlist))

/-- Every contiguous subword of an isoterm is an isoterm. -/
theorem IsIsoterm.of_isSubword {S : Type*} [AddIdempSemiring S] {α : Type*} [DecidableEq α]
    {u w : FreeSemigroup α} (hw : IsIsoterm S w) (hsub : u.IsSubword w) :
    IsIsoterm S u :=
  (isMinimalWord_iff_isIsoterm S u).mp
    (((isMinimalWord_iff_isIsoterm S w).mpr hw).of_isSubword hsub)

private lemma realize_lift_toTerm {S α β : Type*} [AddIdempSemiring S]
    (σ : α → FreeSemigroup β) (w : FreeSemigroup α) (v : β → S) :
    (FreeSemigroup.lift σ w).toTerm.realize v =
      w.toTerm.realize (fun a ↦ (σ a).toTerm.realize v) := by
  simp only [FreeSemigroup.realize_toTerm]
  exact DFunLike.congr_fun
    (FreeSemigroup.hom_ext
      (f := (FreeSemigroup.lift v).comp (FreeSemigroup.lift σ))
      (g := FreeSemigroup.lift (fun a ↦ FreeSemigroup.lift v (σ a)))
      (funext fun a ↦ by simp [Function.comp_apply])) w

theorem toList_map_eq {α β : Type*} (f : α → β) (u : FreeSemigroup α) :
    (u.map f).toList = u.toList.map f := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.map]
  | ih2 a u _ ihu =>
    simp only [FreeSemigroup.map, map_mul, FreeSemigroup.lift_of, FreeSemigroup.toList_mul,
      FreeSemigroup.toList_of, List.singleton_append, List.map_cons, Function.comp_apply] at ihu ⊢
    exact congrArg (f a :: ·) ihu

theorem toList_toFreeMonoid_eq {α : Type*} (u : FreeSemigroup α) :
    u.toFreeMonoid.toList = u.toList := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.toFreeMonoid]
  | ih2 a u _ ihu =>
    simp only [FreeSemigroup.toFreeMonoid, map_mul, FreeSemigroup.lift_of,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeSemigroup.toList_mul,
      FreeSemigroup.toList_of] at ihu ⊢
    rw [ihu]

private lemma map_map_eq {α β γ : Type*} (g : β → γ) (f : α → β) (u : FreeSemigroup α) :
    (u.map f).map g = u.map (g ∘ f) :=
  FreeSemigroup.toList_injective (by simp [toList_map_eq])

private lemma realize_map_id {S α : Type*} [AddIdempSemiring S] (f : α → S) (u : FreeSemigroup α) :
    (u.map f).toTerm.realize id = u.toTerm.realize f := by
  simpa [FreeSemigroup.map] using realize_lift_toTerm (FreeSemigroup.of ∘ f) u id

private lemma satisfiesEquation_absorb_lift {S α β : Type*} [AddIdempSemiring S]
    (σ : α → FreeSemigroup β) {p q : FreeSemigroup α}
    (hpq : SatisfiesEquation S (AddIdempSemiring.addTerm p.toTerm q.toTerm) q.toTerm) :
    SatisfiesEquation S
      (AddIdempSemiring.addTerm (FreeSemigroup.lift σ p).toTerm
        (FreeSemigroup.lift σ q).toTerm)
      (FreeSemigroup.lift σ q).toTerm := fun v ↦ by
  have h := hpq (fun a ↦ (σ a).toTerm.realize v)
  simpa only [AddIdempSemiring.realize_addTerm, realize_lift_toTerm] using h

private lemma lift_eq_of_eq_on_vars {α β : Type*} [DecidableEq α] {f g : α → FreeSemigroup β}
    {w : FreeSemigroup α} (h : ∀ a ∈ w.vars, f a = g a) :
    FreeSemigroup.lift f w = FreeSemigroup.lift g w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => rw [FreeSemigroup.lift_of, FreeSemigroup.lift_of]; exact h a (by simp)
  | ih2 a u _ ihu =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
      h a (by simp), ihu (fun b hb ↦ h b (by simp [hb]))]

private lemma length_le_length_lift {α β : Type*} (σ : α → FreeSemigroup β)
    {u : FreeSemigroup α} {b : α} (hb : b ∈ u.toList) :
    (σ b).length ≤ (FreeSemigroup.lift σ u).length := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 a =>
    have hba : b = a := by simpa using hb
    subst hba; simp
  | ih2 a u _ ihu =>
    simp only [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append,
      List.mem_cons] at hb
    rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.lift_of]
    rcases hb with rfl | hbu
    · exact Nat.le_add_right _ _
    · exact (ihu hbu).trans (Nat.le_add_left _ _)

/-- Any injective variable renaming of a minimal word is minimal. -/
theorem IsMinimalWord.map_of_injOn {S : Type*} [AddIdempSemiring S] {α β : Type*}
    [DecidableEq α] {w : FreeSemigroup α} {f : α → β}
    (hw : IsMinimalWord S w) (hinj : Set.InjOn f (w.vars : Set α)) :
    IsMinimalWord S (w.map f) := by
  classical
  let g : β → α := fun c ↦
    if h : ∃ a ∈ w.vars, f a = c then Classical.choose h else w.head
  have hgf : ∀ a ∈ w.vars, g (f a) = a := fun a ha ↦ by
    have hex : ∃ a' ∈ w.vars, f a' = f a := ⟨a, ha, rfl⟩
    simp only [g, hex, dite_true]
    exact hinj (Classical.choose_spec hex).1 ha (Classical.choose_spec hex).2
  have hmap_g : ∀ p : FreeSemigroup β,
      SatisfiesEquation S (AddIdempSemiring.addTerm p.toTerm (w.map f).toTerm) (w.map f).toTerm →
      p.map g = w := by
    intro p hp
    have habs := satisfiesEquation_absorb_lift (FreeSemigroup.of ∘ g) hp
    have hw_gf : FreeSemigroup.lift (FreeSemigroup.of ∘ g) (w.map f) = w := by
      change (w.map f).map g = w
      rw [map_map_eq, FreeSemigroup.map]
      exact (lift_eq_of_eq_on_vars (w := w) (f := FreeSemigroup.of ∘ (g ∘ f))
        (g := FreeSemigroup.of) (fun a ha ↦ by simp [hgf a ha])).trans
        (DFunLike.congr_fun
          (FreeSemigroup.hom_ext (f := FreeSemigroup.lift FreeSemigroup.of)
            (g := MulHom.id _) (funext fun a ↦ FreeSemigroup.lift_of _ a)) w)
    rw [hw_gf] at habs
    exact hw _ habs
  intro u hu
  have hvars_u : ∀ b ∈ u.toList, ∃ a ∈ w.vars, f a = b := by
    intro b hb
    by_contra hnb
    let σ : β → FreeSemigroup β :=
      fun c ↦ if c = b then w.map f * w.map f else FreeSemigroup.of c
    have hw_σ : FreeSemigroup.lift σ (w.map f) = w.map f := by
      have hcomp : FreeSemigroup.lift σ (w.map f) = FreeSemigroup.lift (σ ∘ f) w :=
        DFunLike.congr_fun
          (FreeSemigroup.hom_ext
            (f := (FreeSemigroup.lift σ).comp (FreeSemigroup.map f))
            (g := FreeSemigroup.lift (σ ∘ f))
            (funext fun a ↦ by simp [Function.comp_apply, FreeSemigroup.map])) w
      rw [hcomp]
      exact lift_eq_of_eq_on_vars fun a ha ↦ by
        have hfab : f a ≠ b := fun heq ↦ hnb ⟨a, ha, heq⟩
        simp [σ, hfab]
    have habs' := satisfiesEquation_absorb_lift σ hu
    rw [hw_σ] at habs'
    have hlen_eq : (FreeSemigroup.lift σ u).length = w.length := by
      simpa [toList_map_eq] using
        congrArg FreeSemigroup.length (hmap_g (FreeSemigroup.lift σ u) habs')
    have hlen_ge : (w.map f * w.map f).length ≤ (FreeSemigroup.lift σ u).length := by
      simpa [σ] using length_le_length_lift σ hb
    rw [FreeSemigroup.length_mul, FreeSemigroup.length_map, hlen_eq] at hlen_ge
    have hw_pos : 0 < w.length := List.length_pos_of_ne_nil w.toList_ne_nil
    omega
  have hufg : (u.map g).map f = u := by
    rw [map_map_eq]
    refine FreeSemigroup.toList_injective (by
      rw [toList_map_eq]
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.getElem_map, Function.comp_apply]
      rcases hvars_u u.toList[i] (List.getElem_mem _) with ⟨a, ha, hfa⟩
      rw [← hfa, hgf a ha])
  rw [← hufg, hmap_g u hu]

/-- Any injective variable renaming of an isoterm is an isoterm. -/
theorem IsIsoterm.map_of_injOn {S : Type*} [AddIdempSemiring S] {α β : Type*}
    [DecidableEq α] [DecidableEq β] {w : FreeSemigroup α} {f : α → β}
    (hw : IsIsoterm S w) (hinj : Set.InjOn f (w.vars : Set α)) :
    IsIsoterm S (w.map f) :=
  (isMinimalWord_iff_isIsoterm S (w.map f)).mp
    (((isMinimalWord_iff_isIsoterm S w).mpr hw).map_of_injOn hinj)

/-- Minimal words are preserved backward along injective ai-semiring homomorphisms. -/
theorem IsMinimalWord.of_injective_hom {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    (φ : S →[addIdempSemiring] T) (hφ : Function.Injective φ)
    {α : Type*} {w : FreeSemigroup α} (hw : IsMinimalWord S w) :
    IsMinimalWord T w := fun u hu ↦
  hw u fun v ↦ hφ
    ((HomClass.realize_term φ (t := AddIdempSemiring.addTerm u.toTerm w.toTerm) (v := v)).symm.trans
      ((hu (φ ∘ v)).trans (HomClass.realize_term φ (t := w.toTerm) (v := v))))

/-- Isoterms are preserved backward along injective ai-semiring homomorphisms. -/
theorem IsIsoterm.of_injective_hom {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    (φ : S →[addIdempSemiring] T) (hφ : Function.Injective φ)
    {α : Type*} [DecidableEq α] {w : FreeSemigroup α} (hw : IsIsoterm S w) :
    IsIsoterm T w :=
  (isMinimalWord_iff_isIsoterm T w).mp
    (((isMinimalWord_iff_isIsoterm S w).mpr hw).of_injective_hom φ hφ)

/-- An embedding `M_2 ↪ S` places `M_2` in the ai-semiring variety `V(S)`. -/
theorem bundled_M2_mem_variety_of_emb {S : Type} [AddIdempSemiring S]
    (e : AddIdempSemiring.M2 ↪[addIdempSemiring] S) :
    AddIdempSemiring.bundled AddIdempSemiring.M2 ∈ AddIdempSemiring.variety S := by
  rw [AddIdempSemiring.mem_variety_iff]
  intro eq hsat v
  exact e.injective ((HomClass.realize_term e.toHom (t := eq.2.1) (v := v)).symm.trans
    ((hsat (e ∘ v)).trans (HomClass.realize_term e.toHom (t := eq.2.2) (v := v))))

/-- If `M_2 ∈ V(S)` and `u ≼_S w`, then every variable of `u` occurs in `w`. -/
theorem vars_subset_of_bundled_M2_mem_variety {S : Type} [AddIdempSemiring S]
    (hM2 : AddIdempSemiring.bundled AddIdempSemiring.M2 ∈ AddIdempSemiring.variety S)
    {α : Type*} [DecidableEq α] {u w : FreeSemigroup α}
    (huw : SatisfiesEquation S (AddIdempSemiring.addTerm u.toTerm w.toTerm) w.toTerm) :
    u.vars ⊆ w.vars := by
  let V : Finset α := u.vars ∪ w.vars
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hw_head_V : w.head ∈ V :=
    Finset.mem_union_right _ (FreeSemigroup.mem_vars.mpr (List.head_mem w.toList_ne_nil))
  let toFin : α → Fin (Fintype.card V) := fun a ↦
    if ha : a ∈ V then e ⟨a, ha⟩ else ⟨0, Fintype.card_pos_iff.mpr ⟨⟨w.head, hw_head_V⟩⟩⟩
  have htoFin_inj : Set.InjOn toFin (V : Set α) := by
    intro a ha b hb hab
    have haV : a ∈ V := ha
    have hbV : b ∈ V := hb
    have h1 : (if h : a ∈ V then e ⟨a, h⟩ else
        ⟨0, Fintype.card_pos_iff.mpr ⟨⟨w.head, hw_head_V⟩⟩⟩) =
      if h : b ∈ V then e ⟨b, h⟩ else
        ⟨0, Fintype.card_pos_iff.mpr ⟨⟨w.head, hw_head_V⟩⟩⟩ := hab
    split_ifs at h1
    exact Subtype.ext_iff.mp (e.injective h1)
  have hsatS : SatisfiesEquation S
      (AddIdempSemiring.addTerm (u.map toFin).toTerm (w.map toFin).toTerm)
      (w.map toFin).toTerm := fun v ↦ by
    have hmap : ∀ q : FreeSemigroup α,
        (q.map toFin).toTerm.realize v = q.toTerm.realize (v ∘ toFin) :=
      fun q ↦ realize_lift_toTerm (FreeSemigroup.of ∘ toFin) q v
    simpa [AddIdempSemiring.realize_addTerm, hmap] using huw (v ∘ toFin)
  have hsatM2 := (AddIdempSemiring.mem_variety_iff.mp hM2)
    ⟨Fintype.card V, AddIdempSemiring.addTerm (u.map toFin).toTerm (w.map toFin).toTerm,
      (w.map toFin).toTerm⟩ hsatS
  have hvarsFin : (u.map toFin).vars ∪ (w.map toFin).vars = (w.map toFin).vars := by
    simpa [AddIdempSemiring.varFinset_addTerm, FreeSemigroup.varFinset_toTerm] using
      (AddIdempSemiring.satisfiesEquation_M2_iff _ _).mp hsatM2
  intro a ha
  have hmem : toFin a ∈ (w.map toFin).vars := by
    rw [← hvarsFin]
    refine Finset.mem_union_left _ (FreeSemigroup.mem_vars.mpr ?_)
    rw [toList_map_eq]; exact List.mem_map_of_mem (FreeSemigroup.mem_vars.mp ha)
  have hmem_l : toFin a ∈ w.toList.map toFin := by
    rw [← toList_map_eq]; exact FreeSemigroup.mem_vars.mp hmem
  rcases List.mem_map.mp hmem_l with ⟨b, hb, hba⟩
  have hab : b = a := htoFin_inj (Finset.mem_union_right _ (FreeSemigroup.mem_vars.mpr hb))
    (Finset.mem_union_left _ ha) hba
  subst hab
  exact FreeSemigroup.mem_vars.mpr hb

end IsotermInvariance

/-! ### Variable-Deletion Lemmas in Unital AI-Semirings -/

section DeletionLemmas

private lemma foldl_mul_eq_mul_foldl_one {S : Type*} [AddIdempSemiring S] [One S]
    [Std.LawfulIdentity (· * ·) (1 : S)] (l : List S) (x : S) :
    l.foldl (· * ·) x = x * l.foldl (· * ·) 1 := by
  have h1l : ∀ y : S, 1 * y = y := Std.LawfulLeftIdentity.left_id (op := (· * ·))
  have h1r : ∀ y : S, y * 1 = y := Std.LawfulRightIdentity.right_id (op := (· * ·))
  induction l generalizing x with
  | nil => simp [h1r]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (x * a), ih (1 * a), h1l, mul_assoc]

/-- Evaluating `w` at `v` on `L` and `1` outside `L` equals folding `v` over
`(deleteVars L w).toList`. -/
theorem realize_deleteVars_ite_one {S α : Type*} [AddIdempSemiring S] [One S]
    [Std.LawfulIdentity (· * ·) (1 : S)] (L : Set α) (w : FreeSemigroup α) (v : α → S) :
    w.toTerm.realize (fun a ↦ @ite _ (a ∈ L) (Classical.propDecidable _) (v a) 1) =
      ((deleteVars L w).toList.map v).foldl (· * ·) 1 := by
  have h1l : ∀ y : S, 1 * y = y := Std.LawfulLeftIdentity.left_id (op := (· * ·))
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [FreeSemigroup.toTerm_of, Term.realize_var, deleteVars_of]
    split_ifs with ha <;> simp [h1l]
  | ih2 a u _ ihu =>
    rw [FreeSemigroup.realize_toTerm, map_mul, FreeSemigroup.lift_of,
      ← FreeSemigroup.realize_toTerm, ihu, deleteVars_mul, FreeMonoid.toList_mul,
      List.map_append, List.foldl_append, deleteVars_of]
    split_ifs with ha
    · simp only [FreeMonoid.toList_of, List.map_singleton, List.foldl_cons, h1l, List.foldl_nil]
      exact (foldl_mul_eq_mul_foldl_one _ _).symm
    · simp [h1l]

/-- Underlying list of `deleteVars L w` as a list filter of `w.toList`. -/
theorem toList_deleteVars {α : Type*} (L : Set α) (w : FreeSemigroup α) :
    (deleteVars L w).toList =
      w.toList.filter (fun a ↦ @decide (a ∈ L) (Classical.propDecidable _)) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [deleteVars_of, FreeSemigroup.toList_of]
    split_ifs with ha <;> simp [ha]
  | ih2 a u _ ihu =>
    rw [deleteVars_mul, FreeMonoid.toList_mul, FreeSemigroup.toList_mul, List.filter_append,
      deleteVars_of, FreeSemigroup.toList_of, ihu]
    split_ifs with ha <;> simp [ha]

/-- Projecting an absorption inequality `u ≼_S w` onto `L` yields either `u(L) ≼_S w(L)` when
`u(L) ≠ 1` or `1 + φ(w(L)) = φ(w(L))` for all `φ : α → S` when `u(L) = 1`. -/
theorem deleteVars_absorb_of_absorb {S α : Type*} [AddIdempSemiring S] [One S]
    [Std.LawfulIdentity (· * ·) (1 : S)] (L : Set α) {u w w' : FreeSemigroup α}
    (huw : SatisfiesEquation S (AddIdempSemiring.addTerm u.toTerm w.toTerm) w.toTerm)
    (hw' : deleteVars L w = w'.toFreeMonoid) :
    (∃ u' : FreeSemigroup α, deleteVars L u = u'.toFreeMonoid ∧
      SatisfiesEquation S (AddIdempSemiring.addTerm u'.toTerm w'.toTerm) w'.toTerm) ∨
    (deleteVars L u = 1 ∧ ∀ v : α → S, 1 + w'.toTerm.realize v = w'.toTerm.realize v) := by
  have h1l : ∀ y : S, 1 * y = y := Std.LawfulLeftIdentity.left_id (op := (· * ·))
  have hlift : ∀ (q : FreeSemigroup α) (v : α → S),
      (q.toFreeMonoid.toList.map v).foldl (· * ·) 1 = q.toTerm.realize v := by
    intro q v
    rw [toList_toFreeMonoid_eq, FreeSemigroup.realize_toTerm]
    induction q using FreeSemigroup.recOnMul with
    | ih1 a => simp [h1l]
    | ih2 a u _ ihu =>
      rw [map_mul, FreeSemigroup.lift_of, ← ihu, FreeSemigroup.toList_mul,
        FreeSemigroup.toList_of, List.singleton_append, List.map_cons, List.foldl_cons, h1l]
      exact foldl_mul_eq_mul_foldl_one (u.toList.map v) (v a)
  rcases FreeSemigroup.eq_one_or_toFreeMonoid (deleteVars L u) with hu1 | ⟨u', hu'⟩
  · right
    refine ⟨hu1, fun v ↦ ?_⟩
    have h0 := huw (fun a ↦ @ite _ (a ∈ L) (Classical.propDecidable _) (v a) 1)
    rw [AddIdempSemiring.realize_addTerm, realize_deleteVars_ite_one,
      realize_deleteVars_ite_one, hu1, hw', FreeMonoid.toList_one, List.map_nil,
      List.foldl_nil, hlift] at h0
    exact h0
  · left
    refine ⟨u', hu'.symm, fun v ↦ ?_⟩
    have h0 := huw (fun a ↦ @ite _ (a ∈ L) (Classical.propDecidable _) (v a) 1)
    rw [AddIdempSemiring.realize_addTerm, realize_deleteVars_ite_one,
      realize_deleteVars_ite_one, ← hu', hw', hlift, hlift] at h0
    exact h0

theorem filter_eq_of_deleteVars_isMinimalWord {S α : Type*}
    [AddIdempSemiring S] [One S] [Std.LawfulIdentity (· * ·) (1 : S)]
    (L : Set α) {u w w' : FreeSemigroup α}
    (huw : SatisfiesEquation S (AddIdempSemiring.addTerm u.toTerm w.toTerm) w.toTerm)
    (hwL : deleteVars L w = w'.toFreeMonoid) (hiso : IsMinimalWord S w')
    (hne1 : deleteVars L u ≠ 1 ∨
      ¬ ∀ v : α → S, 1 + w'.toTerm.realize v = w'.toTerm.realize v) :
    u.toList.filter (fun a ↦ @decide (a ∈ L) (Classical.propDecidable _)) = w'.toList := by
  rcases deleteVars_absorb_of_absorb L huw hwL with ⟨u', hu', habs'⟩ | ⟨hu1, hemp⟩
  · have hu'_eq := hiso u' habs'
    subst hu'_eq
    have hlist := congrArg FreeMonoid.toList hu'
    rw [toList_deleteVars, toList_toFreeMonoid_eq] at hlist
    exact hlist
  · rcases hne1 with hne | hno
    · exact absurd hu1 hne
    · exact absurd hemp hno

end DeletionLemmas

end Papers.arxiv_2601_07116
