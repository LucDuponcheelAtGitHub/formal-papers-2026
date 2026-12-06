module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abilio Rodrigues, Marcelo E. Coniglio,
   "Positive, Negative, and Reliable Information in a First-Order Logic of Evidence and Truth",
   arXiv:2604.18526 (v1), https://arxiv.org/abs/2604.18526. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18526.HenkinSets
public import Papers.arxiv_2604_18526.WitnessTower
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn

/-!
# Lindenbaum Extension Lemma for $ND_{QF}$

This module proves the arbitrary-cardinality Lindenbaum lemma (**Lemma 4.16**): any pair `Γ ⊬ A`
of sentences over a language `L` with infinitely many constants extends to a regular Henkin set
`Δ ⊆ Sent(L[[HenkinWitness L]])` preserving non-derivability of `A`.

## Main declarations

- `exists_regularHenkinSet_extension`: every non-derivable pair `Γ ⊬_{QF} A` of sentences extends
  to a regular Henkin set `Δ` over `L[[HenkinWitness L]]` containing `Γ` with `Δ ⊬_{QF} A`.

## Source correspondence

`QLETF+.tex`:
- **Section 4.4**, **Lemma 4.16** (lines 2814–3029): `exists_regularHenkinSet_extension`.
-/

universe u v w u' v'

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

section Lindenbaum
variable {L : Language.{u, v}}

private local instance instInfiniteWithConstsLindenbaum (L₀ : Language.{u', v'})
    [Infinite L₀.Constants] (W : Type w) : Infinite (L₀[[W]]).Constants :=
  Infinite.of_injective Sum.inl Sum.inl_injective

private def AvoidsDisj {L₀ : Language.{u', v'}} (Δ Φ : Set (QFormula L₀)) : Prop :=
  (∀ B ∈ Δ, B.IsSent) ∧ (∀ B ∈ Φ, B.IsSent) ∧
  ∀ X ∈ Φ, ∀ xs : List (QFormula L₀), (∀ Y ∈ xs, Y ∈ Φ) → ¬NDQF Δ (foldOr X xs)

private lemma finite_subset_mem_chain {α : Type*} {C : Set (Set α)}
    (hchain : IsChain (· ⊆ ·) C) (hCne : C.Nonempty) {F : Set α} (hFfin : F.Finite)
    (hFsub : F ⊆ ⋃₀ C) : ∃ P ∈ C, F ⊆ P := by
  refine Set.Finite.induction_on (motive := fun s _ ↦ s ⊆ ⋃₀ C → ∃ P ∈ C, s ⊆ P) F hFfin
    (fun _ ↦ let ⟨P₀, hP₀⟩ := hCne; ⟨P₀, hP₀, Set.empty_subset P₀⟩) (fun {x s} _ _ ih hsub ↦ ?_)
    hFsub
  rcases Set.mem_sUnion.mp (hsub (Set.mem_insert x s)) with ⟨P₁, hP₁, hx₁⟩
  rcases ih ((Set.subset_insert x s).trans hsub) with ⟨P₂, hP₂, hs₂⟩
  exact (hchain.total hP₁ hP₂).elim (fun h12 ↦ ⟨P₂, hP₂, Set.insert_subset (h12 hx₁) hs₂⟩)
    (fun h21 ↦ ⟨P₁, hP₁, Set.insert_subset hx₁ (hs₂.trans h21)⟩)

private lemma zorn_avoidsDisj {L₀ : Language.{u', v'}} [Infinite L₀.Constants]
    {Δ₀ Φ₀ : Set (QFormula L₀)} (h0 : AvoidsDisj Δ₀ Φ₀) :
    ∃ Δ' Φ' : Set (QFormula L₀), Δ₀ ⊆ Δ' ∧ Φ₀ ⊆ Φ' ∧ AvoidsDisj Δ' Φ' ∧
      ∀ {B : QFormula L₀}, B.IsSent → B ∈ Δ' ∨ B ∈ Φ' := by
  classical
  let P₀ : Set (QFormula L₀ ⊕ QFormula L₀) := Sum.inl '' Δ₀ ∪ Sum.inr '' Φ₀
  let S : Set (Set (QFormula L₀ ⊕ QFormula L₀)) :=
    {P | P₀ ⊆ P ∧ AvoidsDisj (Sum.inl ⁻¹' P) (Sum.inr ⁻¹' P)}
  have hP₀_inl : Sum.inl ⁻¹' P₀ = Δ₀ := by ext B; simp [P₀]
  have hP₀_inr : Sum.inr ⁻¹' P₀ = Φ₀ := by ext B; simp [P₀]
  have hchain : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ S, ∀ P ∈ C, P ⊆ ub := by
    intro C hCS hC ⟨Q₀, hQ₀⟩
    refine ⟨⋃₀ C, ⟨(hCS hQ₀).1.trans (Set.subset_sUnion_of_mem hQ₀),
      (by rintro B ⟨P, hPC, hBP⟩; exact (hCS hPC).2.1 B hBP),
      (by rintro B ⟨P, hPC, hBP⟩; exact (hCS hPC).2.2.1 B hBP),
      fun X hX xs hxs hder ↦ ?_⟩, fun _ hP ↦ Set.subset_sUnion_of_mem hP⟩
    rcases NDQF.iff_exists_finite_subset.mp hder with ⟨F, hFsub, hFfin, hFder⟩
    let T : Set (QFormula L₀ ⊕ QFormula L₀) := Sum.inl '' F ∪ Sum.inr '' insert X xs.toFinset
    have hTsub : T ⊆ ⋃₀ C := by
      rintro _ (⟨B, hBF, rfl⟩ | ⟨Y, hY, rfl⟩)
      · exact hFsub hBF
      · exact (Set.mem_insert_iff.mp hY).elim (fun e ↦ e ▸ hX) fun hm ↦ hxs Y (by simpa using hm)
    rcases finite_subset_mem_chain hC ⟨Q₀, hQ₀⟩
      ((hFfin.image _).union ((xs.toFinset.finite_toSet.insert X).image _)) hTsub with ⟨P, hPC, hTP⟩
    exact (hCS hPC).2.2.2 X (hTP (.inr ⟨X, Set.mem_insert X _, rfl⟩)) xs
      (fun Y hY ↦ hTP (.inr ⟨Y, Set.mem_insert_of_mem X (by simpa using hY), rfl⟩))
      (hFder.mono fun B hB ↦ hTP (.inl ⟨B, hB, rfl⟩))
  obtain ⟨P, hP₀sub, hmax⟩ :=
    zorn_subset_nonempty S hchain P₀ ⟨Set.Subset.rfl, by simpa [hP₀_inl, hP₀_inr] using h0⟩
  let Δ' : Set (QFormula L₀) := Sum.inl ⁻¹' P; let Φ' : Set (QFormula L₀) := Sum.inr ⁻¹' P
  have hAv : AvoidsDisj Δ' Φ' := hmax.prop.2
  refine ⟨Δ', Φ', hP₀_inl ▸ Set.preimage_mono hP₀sub, hP₀_inr ▸ Set.preimage_mono hP₀sub, hAv,
    fun {B} hBs ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hfailL : ¬∀ X ∈ Φ', ∀ xs : List (QFormula L₀), (∀ Y ∈ xs, Y ∈ Φ') →
      ¬NDQF (insert B Δ') (foldOr X xs) := fun h ↦ by
    have hinl : Sum.inl ⁻¹' insert (Sum.inl B) P = insert B Δ' := by ext Z; simp [Δ']
    have hinr : Sum.inr ⁻¹' insert (Sum.inl B) P = Φ' := by ext Z; simp [Φ']
    have heq := hmax.eq_of_subset ⟨hP₀sub.trans (Set.subset_insert _ _), by
      rw [hinl, hinr]; exact ⟨Set.forall_mem_insert.mpr ⟨hBs, hAv.1⟩, hAv.2.1, h⟩⟩
      (Set.subset_insert _ _)
    exact hnot.1 (show Sum.inl B ∈ P from heq ▸ Set.mem_insert _ _)
  have hfailR : ¬∀ X ∈ insert B Φ', ∀ xs : List (QFormula L₀), (∀ Y ∈ xs, Y ∈ insert B Φ') →
      ¬NDQF Δ' (foldOr X xs) := fun h ↦ by
    have hinl : Sum.inl ⁻¹' insert (Sum.inr B) P = Δ' := by ext Z; simp [Δ']
    have hinr : Sum.inr ⁻¹' insert (Sum.inr B) P = insert B Φ' := by ext Z; simp [Φ']
    have heq := hmax.eq_of_subset ⟨hP₀sub.trans (Set.subset_insert _ _), by
      rw [hinl, hinr]; exact ⟨hAv.1, Set.forall_mem_insert.mpr ⟨hBs, hAv.2.1⟩, h⟩⟩
      (Set.subset_insert _ _)
    exact hnot.2 (show Sum.inr B ∈ P from heq ▸ Set.mem_insert _ _)
  push Not at hfailL hfailR
  rcases hfailL with ⟨X₁, hX₁, xs₁, hxs₁, hder₁⟩
  rcases hfailR with ⟨X₂, hX₂, xs₂, hxs₂, hder₂⟩
  let rest : List (QFormula L₀) := (X₂ :: xs₂).filter (fun Z ↦ decide (Z ≠ B))
  have hrest_mem : ∀ Z ∈ rest, Z ∈ Φ' := fun Z hZ ↦ by
    have hZ' := List.mem_filter.mp hZ
    rcases List.mem_cons.mp hZ'.1 with rfl | hZ2
    · exact hX₂.elim (fun e ↦ absurd e (by simpa using hZ'.2)) id
    · exact (hxs₂ Z hZ2).elim (fun e ↦ absurd e (by simpa using hZ'.2)) id
  cases hrest : rest with
  | nil =>
    have hallB : ∀ Z ∈ X₂ :: xs₂, Z ∈ [B] := fun Z hZ ↦ by
      by_contra hZB; have hm : Z ∈ rest := List.mem_filter.mpr ⟨hZ, by simpa using hZB⟩
      rw [hrest] at hm; simp at hm
    exact hAv.2.2 X₁ hX₁ xs₁ hxs₁ (NDQF.cut_insert (ndqf_foldOr_subset hallB
      (fun Z hZ ↦ (List.mem_singleton.mp hZ) ▸ hBs) hder₂) hder₁)
  | cons Y ys =>
    have hYys : ∀ Z ∈ Y :: ys, Z ∈ Φ' := fun Z hZ ↦ hrest_mem Z (hrest ▸ hZ)
    have hsub2 : ∀ Z ∈ X₂ :: xs₂, Z ∈ B :: Y :: ys := fun Z hZ ↦ by
      by_cases hZB : Z = B
      · exact hZB ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hrest ▸ List.mem_filter.mpr ⟨hZ, by simpa using hZB⟩)
    have hBdisj : NDQF Δ' (B.or (foldOr Y ys)) := by
      simpa only [foldOr_cons] using ndqf_foldOr_subset hsub2
        (fun Z hZ ↦ (List.mem_cons.mp hZ).elim (fun e ↦ e ▸ hBs) fun hm ↦ hAv.2.1 Z (hYys Z hm))
        hder₂
    have hWsent : ∀ Z ∈ X₁ :: (xs₁ ++ Y :: ys), Z.IsSent := fun Z hZ ↦
      (List.mem_cons.mp hZ).elim (fun e ↦ e ▸ hAv.2.1 X₁ hX₁) fun hZ' ↦
        (List.mem_append.mp hZ').elim (fun h ↦ hAv.2.1 _ (hxs₁ Z h)) (fun h ↦ hAv.2.1 _ (hYys Z h))
    exact hAv.2.2 X₁ hX₁ (xs₁ ++ Y :: ys)
      (fun Z hZ ↦ (List.mem_append.mp hZ).elim (hxs₁ Z) (hYys Z))
      (.orElim hBdisj (ndqf_foldOr_subset (fun Z hZ ↦ (List.mem_cons.mp hZ).elim
          (fun e ↦ e ▸ List.mem_cons_self)
          fun h1 ↦ List.mem_cons_of_mem _ (List.mem_append_left _ h1))
          hWsent hder₁)
        (ndqf_foldOr_subset (fun Z hZ ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hZ)) hWsent
          (.ax (Set.mem_insert _ _) (isSent_foldOr (hAv.2.1 Y (hYys Y List.mem_cons_self))
            fun Z hZ ↦ hAv.2.1 Z (hYys Z (List.mem_cons_of_mem _ hZ))))))

private lemma exists_maxAvoidsPair {L₀ : Language.{u', v'}} [Infinite L₀.Constants]
    {Δ₀ Φ₀ : Set (QFormula L₀)} (h0 : AvoidsDisj Δ₀ Φ₀) :
    ∃ p : Set (QFormula L₀) × Set (QFormula L₀),
      Δ₀ ⊆ p.1 ∧ Φ₀ ⊆ p.2 ∧ AvoidsDisj p.1 p.2 ∧
        ∀ {B : QFormula L₀}, B.IsSent → B ∈ p.1 ∨ B ∈ p.2 :=
  let ⟨Δ', Φ', h⟩ := zorn_avoidsDisj h0; ⟨(Δ', Φ'), h⟩

private noncomputable def maxAvoidsPair {L₀ : Language.{u', v'}} [Infinite L₀.Constants]
    {Δ₀ Φ₀ : Set (QFormula L₀)} (h0 : AvoidsDisj Δ₀ Φ₀) :
    Set (QFormula L₀) × Set (QFormula L₀) :=
  Classical.choose (exists_maxAvoidsPair h0)

private lemma maxAvoidsPair_spec {L₀ : Language.{u', v'}} [Infinite L₀.Constants]
    {Δ₀ Φ₀ : Set (QFormula L₀)} (h0 : AvoidsDisj Δ₀ Φ₀) :
    Δ₀ ⊆ (maxAvoidsPair h0).1 ∧ Φ₀ ⊆ (maxAvoidsPair h0).2 ∧
      AvoidsDisj (maxAvoidsPair h0).1 (maxAvoidsPair h0).2 ∧
      ∀ {B : QFormula L₀}, B.IsSent → B ∈ (maxAvoidsPair h0).1 ∨ B ∈ (maxAvoidsPair h0).2 :=
  Classical.choose_spec (exists_maxAvoidsPair h0)

private def stepExWit (n x : ℕ) (B : QFormula (L[[PrefixW L n]])) :
    QFormula (L[[PrefixW L (n + 1)]]) :=
  (B.mapLang (embStep n)).substConst x (L.con (.inr (some (true, x, B))))

private def stepAllWit (n x : ℕ) (B : QFormula (L[[PrefixW L n]])) :
    QFormula (L[[PrefixW L (n + 1)]]) :=
  (B.mapLang (embStep n)).substConst x (L.con (.inr (some (false, x, B))))

private lemma notMem_consts_mapLang_embStep {n : ℕ} (w : StepW L n)
    (B : QFormula (L[[PrefixW L n]])) :
    L.con (.inr w : PrefixW L (n + 1)) ∉ (B.mapLang (embStep n)).consts := by
  rw [QFormula.consts_mapLang]; rintro ⟨c, _, hc⟩; rcases c with c₀ | p <;> cases hc

private lemma notMem_consts_stepExWit {n x₁ x₂ : ℕ} {B₁ B₂ : QFormula (L[[PrefixW L n]])}
    (b : Bool) (hne : (b, x₁, B₁) ≠ (true, x₂, B₂)) :
    L.con (.inr (some (b, x₁, B₁)) : PrefixW L (n + 1)) ∉ (stepExWit n x₂ B₂).consts := fun hm ↦
  (QFormula.consts_substConst_subset _ x₂ _ hm).elim
    (fun h ↦ hne (Option.some.inj (Sum.inr.inj (Sum.inr.inj h))))
    (notMem_consts_mapLang_embStep _ B₂)

private lemma notMem_consts_stepAllWit {n x₁ x₂ : ℕ} {B₁ B₂ : QFormula (L[[PrefixW L n]])}
    (b : Bool) (hne : (b, x₁, B₁) ≠ (false, x₂, B₂)) :
    L.con (.inr (some (b, x₁, B₁)) : PrefixW L (n + 1)) ∉ (stepAllWit n x₂ B₂).consts := fun hm ↦
  (QFormula.consts_substConst_subset _ x₂ _ hm).elim
    (fun h ↦ hne (Option.some.inj (Sum.inr.inj (Sum.inr.inj h))))
    (notMem_consts_mapLang_embStep _ B₂)

private lemma peel_exWit {n : ℕ} {G : Set (QFormula (L[[PrefixW L n]]))}
    (hG : ∀ B ∈ G, B.IsSent) {es : List (ℕ × QFormula (L[[PrefixW L n]]))} (hnodup : es.Nodup)
    (hesG : ∀ p ∈ es, p.2.ex p.1 ∈ G) {D : QFormula (L[[PrefixW L (n + 1)]])}
    (hD : ∀ p ∈ es, L.con (.inr (some (true, p.1, p.2)) : PrefixW L (n + 1)) ∉ D.consts)
    (hder : NDQF (QFormula.mapLang (embStep n) '' G ∪
      { Z | ∃ p ∈ es, Z = stepExWit n p.1 p.2 }) D) :
    NDQF (QFormula.mapLang (embStep n) '' G) D := by
  induction es with
  | nil =>
    refine hder.weak ?_
    rintro Z (hZG | ⟨_, hp, _⟩)
    · exact hZG
    · exact absurd hp List.not_mem_nil
  | cons p es' ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hp_notMem, hnodup'⟩
    have hex : NDQF (QFormula.mapLang (embStep n) '' G ∪
        { Z | ∃ q ∈ es', Z = stepExWit n q.1 q.2 }) ((p.2.ex p.1).mapLang (embStep n)) :=
      .ax (.inl ⟨_, hesG p List.mem_cons_self, rfl⟩)
        ((QFormula.isSent_mapLang _ _).mpr (hG _ (hesG p List.mem_cons_self)))
    have hsub : QFormula.mapLang (embStep n) '' G ∪
          { Z | ∃ q ∈ p :: es', Z = stepExWit n q.1 q.2 } ⊆
        insert (stepExWit n p.1 p.2) (QFormula.mapLang (embStep n) '' G ∪
          { Z | ∃ q ∈ es', Z = stepExWit n q.1 q.2 }) := by
      rintro Z (hZG | ⟨q, hq, rfl⟩); · exact .inr (.inl hZG)
      · exact (List.mem_cons.mp hq).elim (fun e ↦ e ▸ .inl rfl) fun hq' ↦ .inr (.inr ⟨q, hq', rfl⟩)
    have hG_not : ∀ B ∈ QFormula.mapLang (embStep n) '' G ∪
        { Z | ∃ q ∈ es', Z = stepExWit n q.1 q.2 },
        L.con (.inr (some (true, p.1, p.2)) : PrefixW L (n + 1)) ∉ B.consts := by
      rintro B (⟨B₀, _, rfl⟩ | ⟨q, hq', rfl⟩)
      · exact notMem_consts_mapLang_embStep _ B₀
      · exact notMem_consts_stepExWit true fun h ↦
          hp_notMem ((Prod.ext (congrArg (·.2.1) h) (congrArg (·.2.2) h) : p = q) ▸ hq')
    exact ih hnodup' (fun q hq ↦ hesG q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hD q (List.mem_cons_of_mem _ hq))
      (NDQF.exElim (notMem_consts_mapLang_embStep _ p.2) (hD p List.mem_cons_self) hG_not hex
        (hder.weak hsub))

private lemma peel_allWit {n : ℕ} {G : Set (QFormula (L[[PrefixW L n]]))}
    {Φ' : Set (QFormula (L[[PrefixW L n]]))} (hΦ' : ∀ B ∈ Φ', B.IsSent)
    {us : List (ℕ × QFormula (L[[PrefixW L n]]))} (hnodup : us.Nodup)
    (hus : ∀ p ∈ us, p.2.all p.1 ∈ Φ')
    {fs : List (QFormula (L[[PrefixW L n]]))} (hfs : ∀ F ∈ fs, F ∈ Φ') :
    ∀ {H : QFormula (L[[PrefixW L (n + 1)]])} {hs : List (QFormula (L[[PrefixW L (n + 1)]]))},
      H :: hs = us.map (fun p ↦ stepAllWit n p.1 p.2) ++
        fs.map (QFormula.mapLang (embStep n)) →
      NDQF (QFormula.mapLang (embStep n) '' G) (foldOr H hs) →
      ∃ (F : QFormula (L[[PrefixW L n]])) (fs' : List (QFormula (L[[PrefixW L n]]))),
        F ∈ Φ' ∧ (∀ Y ∈ fs', Y ∈ Φ') ∧
        NDQF (QFormula.mapLang (embStep n) '' G) ((foldOr F fs').mapLang (embStep n)) := by
  induction us generalizing fs with
  | nil =>
    intro H hs heq hder
    cases fs with
    | nil => cases heq
    | cons F fs' =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; rw [← mapLang_foldOr] at hder
      exact ⟨F, fs', hfs F List.mem_cons_self, fun Y hY ↦ hfs Y (List.mem_cons_of_mem _ hY), hder⟩
  | cons p us' ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hp_notMem, hnodup'⟩
    intro H hs heq hder
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hc_not_p := notMem_consts_mapLang_embStep (some (false, p.1, p.2)) p.2
    have hc_not_G : ∀ B ∈ QFormula.mapLang (embStep n) '' G,
        L.con (.inr (some (false, p.1, p.2)) : PrefixW L (n + 1)) ∉ B.consts := by
      rintro _ ⟨B₀, _, rfl⟩; exact notMem_consts_mapLang_embStep _ B₀
    have hmap_all : ((p.2.mapLang (embStep n)).all p.1).IsSent :=
      (QFormula.isSent_mapLang _ _).mpr (hΦ' _ (hus p List.mem_cons_self))
    cases htail : us'.map (fun q ↦ stepAllWit n q.1 q.2) ++
        fs.map (QFormula.mapLang (embStep n)) with
    | nil =>
      rw [htail, foldOr_nil] at hder
      exact ⟨p.2.all p.1, [], hus p List.mem_cons_self, fun _ h ↦ absurd h List.not_mem_nil,
        .allIntro hmap_all hc_not_p hc_not_G hder⟩
    | cons W ws =>
      have hmem_sent : ∀ Z ∈ W :: ws, Z.IsSent := fun Z hZ ↦ by
        rw [← htail, List.mem_append] at hZ; rcases hZ with hZ | hZ
        · rcases List.mem_map.mp hZ with ⟨q, hq, rfl⟩
          exact ((QFormula.isSent_mapLang _ _).mpr
            (hΦ' _ (hus q (List.mem_cons_of_mem _ hq)))).substConst_of_all _
        · rcases List.mem_map.mp hZ with ⟨F, hF, rfl⟩
          exact (QFormula.isSent_mapLang _ _).mpr (hΦ' F (hfs F hF))
      have hW_sent : (foldOr W ws).IsSent :=
        isSent_foldOr (hmem_sent W List.mem_cons_self)
          fun Z hZ ↦ hmem_sent Z (List.mem_cons_of_mem _ hZ)
      have hc_not_W : L.con (.inr (some (false, p.1, p.2)) : PrefixW L (n + 1)) ∉
          (foldOr W ws).consts := by
        have hc_list : ∀ Z ∈ W :: ws,
            L.con (.inr (some (false, p.1, p.2)) : PrefixW L (n + 1)) ∉ Z.consts := fun Z hZ ↦ by
          rw [← htail, List.mem_append] at hZ; rcases hZ with hZ | hZ
          · rcases List.mem_map.mp hZ with ⟨q, hq, rfl⟩
            exact notMem_consts_stepAllWit false fun h ↦
              hp_notMem ((Prod.ext (congrArg (·.2.1) h) (congrArg (·.2.2) h) : p = q) ▸ hq)
          · rcases List.mem_map.mp hZ with ⟨F, _, rfl⟩; exact notMem_consts_mapLang_embStep _ F
        exact consts_foldOr_subset (hc_list W List.mem_cons_self)
          fun Z hZ ↦ hc_list Z (List.mem_cons_of_mem _ hZ)
      rw [htail, foldOr_cons] at hder
      have hsub_eq : (foldOr W ws).or (stepAllWit n p.1 p.2) =
          ((foldOr W ws).or (p.2.mapLang (embStep n))).substConst p.1
            (L.con (.inr (some (false, p.1, p.2)))) := by
        rw [QFormula.substConst_or, QFormula.substConst_eq_self_of_isSent hW_sent]; rfl
      have hs_all : (((foldOr W ws).or (p.2.mapLang (embStep n))).all p.1).IsSent := by
        rw [QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all,
          QFormula.freeVars_or, QFormula.noVoidQuantifiers_or, hW_sent.1, Finset.empty_union]
        exact ⟨hmap_all.1, hmap_all.2.1, hW_sent.2, hmap_all.2.2⟩
      have hc_or : L.con (.inr (some (false, p.1, p.2)) : PrefixW L (n + 1)) ∉
          ((foldOr W ws).or (p.2.mapLang (embStep n))).consts := by
        rw [QFormula.consts_or]
        exact fun h ↦ h.elim hc_not_W hc_not_p
      have hcd : NDQF (QFormula.mapLang (embStep n) '' G)
          ((foldOr W ws).or ((p.2.all p.1).mapLang (embStep n))) :=
        .cd hW_sent (.allIntro hs_all hc_or hc_not_G (hsub_eq ▸ ndqf_or_comm hder))
      have hfs' : ∀ F ∈ (p.2.all p.1 :: fs), F ∈ Φ' := fun F hF ↦
        (List.mem_cons.mp hF).elim (fun e ↦ e ▸ hus p List.mem_cons_self) (hfs F)
      cases hnext : us'.map (fun q ↦ stepAllWit n q.1 q.2) ++
          (p.2.all p.1 :: fs).map (QFormula.mapLang (embStep n)) with
      | nil => exact absurd (List.append_eq_nil_iff.mp hnext).2 (by simp)
      | cons H' hs' =>
        have hsub_or : ∀ Z ∈ ((p.2.all p.1).mapLang (embStep n)) :: W :: ws, Z ∈ H' :: hs' := by
          intro Z hZ; rw [← hnext, List.mem_append, List.map_cons, List.mem_cons]
          rcases List.mem_cons.mp hZ with rfl | hZW; · exact .inr (.inl rfl)
          · rw [← htail, List.mem_append] at hZW; exact hZW.elim .inl fun hm ↦ .inr (.inr hm)
        have hH'_sent : ∀ Z ∈ H' :: hs', Z.IsSent := fun Z hZ ↦ by
          rw [← hnext, List.mem_append, List.map_cons, List.mem_cons] at hZ
          rcases hZ with hZ | rfl | hZ
          · rcases List.mem_map.mp hZ with ⟨q, hq, rfl⟩
            exact ((QFormula.isSent_mapLang _ _).mpr
              (hΦ' _ (hus q (List.mem_cons_of_mem _ hq)))).substConst_of_all _
          · exact hmap_all
          · rcases List.mem_map.mp hZ with ⟨F, hF, rfl⟩
            exact (QFormula.isSent_mapLang _ _).mpr (hΦ' F (hfs F hF))
        exact ih hnodup' (fun q hq ↦ hus q (List.mem_cons_of_mem _ hq)) hfs' hnext.symm
          (ndqf_foldOr_subset hsub_or hH'_sent (ndqf_or_comm hcd))

private def nextDelta {n : ℕ} (Δ' : Set (QFormula (L[[PrefixW L n]]))) :
    Set (QFormula (L[[PrefixW L (n + 1)]])) :=
  QFormula.mapLang (embStep n) '' Δ' ∪
    { Z | ∃ (x : ℕ) (B : QFormula (L[[PrefixW L n]])), B.ex x ∈ Δ' ∧ Z = stepExWit n x B }

private def nextPhi {n : ℕ} (Φ' : Set (QFormula (L[[PrefixW L n]]))) :
    Set (QFormula (L[[PrefixW L (n + 1)]])) :=
  QFormula.mapLang (embStep n) '' Φ' ∪
    { Z | ∃ (x : ℕ) (B : QFormula (L[[PrefixW L n]])), B.all x ∈ Φ' ∧ Z = stepAllWit n x B }

private lemma decomp_nextDelta {n : ℕ} {Δ' : Set (QFormula (L[[PrefixW L n]]))}
    {T : Set (QFormula (L[[PrefixW L (n + 1)]]))} (hTfin : T.Finite) (hTsub : T ⊆ nextDelta Δ') :
    ∃ (G : Set (QFormula (L[[PrefixW L n]]))) (es : List (ℕ × QFormula (L[[PrefixW L n]]))),
      G ⊆ Δ' ∧ es.Nodup ∧ (∀ p ∈ es, p.2.ex p.1 ∈ G) ∧
      T ⊆ QFormula.mapLang (embStep n) '' G ∪ { Z | ∃ p ∈ es, Z = stepExWit n p.1 p.2 } := by
  classical
  refine Set.Finite.induction_on (motive := fun U _ ↦ U ⊆ nextDelta Δ' →
    ∃ (G : Set (QFormula (L[[PrefixW L n]]))) (es : List (ℕ × QFormula (L[[PrefixW L n]]))),
      G ⊆ Δ' ∧ es.Nodup ∧ (∀ p ∈ es, p.2.ex p.1 ∈ G) ∧
      U ⊆ QFormula.mapLang (embStep n) '' G ∪ { Z | ∃ p ∈ es, Z = stepExWit n p.1 p.2 })
    T hTfin (fun _ ↦ ⟨∅, [], Set.empty_subset _, List.nodup_nil, by simp, Set.empty_subset _⟩)
    (fun {Z U} _ _ ih hZU ↦ ?_) hTsub
  rcases ih ((Set.subset_insert Z U).trans hZU) with ⟨G, es, hGΔ, hnd, hesG, hUsub⟩
  rcases hZU (Set.mem_insert Z U) with ⟨B, hB, rfl⟩ | ⟨x, B, hB, rfl⟩
  · exact ⟨insert B G, es, Set.insert_subset hB hGΔ, hnd, fun p hp ↦ .inr (hesG p hp),
      Set.insert_subset (.inl ⟨B, .inl rfl, rfl⟩)
        (hUsub.trans (Set.union_subset_union_left _ (Set.image_mono (Set.subset_insert _ _))))⟩
  · by_cases hmem : (x, B) ∈ es
    · exact ⟨G, es, hGΔ, hnd, hesG, Set.insert_subset (.inr ⟨(x, B), hmem, rfl⟩) hUsub⟩
    · refine ⟨insert (B.ex x) G, (x, B) :: es, Set.insert_subset hB hGΔ,
        List.nodup_cons.mpr ⟨hmem, hnd⟩,
        fun p hp ↦ (List.mem_cons.mp hp).elim (fun e ↦ e ▸ .inl rfl) fun hq ↦ .inr (hesG p hq), ?_⟩
      exact Set.insert_subset (.inr ⟨(x, B), List.mem_cons_self, rfl⟩)
        (hUsub.trans (Set.union_subset_union (Set.image_mono (Set.subset_insert _ _))
          fun _ ⟨p, hp, e⟩ ↦ ⟨p, List.mem_cons_of_mem _ hp, e⟩))

private lemma decomp_nextPhi {n : ℕ} {Φ' : Set (QFormula (L[[PrefixW L n]]))}
    (l : List (QFormula (L[[PrefixW L (n + 1)]]))) (hl : ∀ Z ∈ l, Z ∈ nextPhi Φ') :
    ∃ (fs : List (QFormula (L[[PrefixW L n]]))) (us : List (ℕ × QFormula (L[[PrefixW L n]]))),
      (∀ F ∈ fs, F ∈ Φ') ∧ us.Nodup ∧ (∀ p ∈ us, p.2.all p.1 ∈ Φ') ∧
      ∀ Z ∈ l, Z ∈ us.map (fun p ↦ stepAllWit n p.1 p.2) ++
        fs.map (QFormula.mapLang (embStep n)) := by
  classical
  induction l with
  | nil => exact ⟨[], [], by simp, List.nodup_nil, by simp, by simp⟩
  | cons Z zs ih =>
    rcases ih (fun W hW ↦ hl W (List.mem_cons_of_mem _ hW)) with ⟨fs, us, hfs, hnd, hus, hzs⟩
    rcases hl Z List.mem_cons_self with ⟨F, hF, rfl⟩ | ⟨x, B, hB, rfl⟩
    · refine ⟨F :: fs, us, fun W hW ↦ (List.mem_cons.mp hW).elim (fun e ↦ e ▸ hF) (hfs W),
        hnd, hus, fun W hW ↦ (List.mem_cons.mp hW).elim
          (fun e ↦ e ▸ List.mem_append_right _ List.mem_cons_self) fun hW' ↦
          (List.mem_append.mp (hzs W hW')).elim (List.mem_append_left _)
            fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)⟩
    · by_cases hmem : (x, B) ∈ us
      · exact ⟨fs, us, hfs, hnd, hus, fun W hW ↦ (List.mem_cons.mp hW).elim
          (fun e ↦ e ▸ List.mem_append_left _ (List.mem_map.mpr ⟨(x, B), hmem, rfl⟩)) (hzs W)⟩
      · exact ⟨fs, (x, B) :: us, hfs, List.nodup_cons.mpr ⟨hmem, hnd⟩,
          fun p hp ↦ (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hB) (hus p), fun W hW ↦
          (List.mem_cons.mp hW).elim (fun e ↦ e ▸ List.mem_append_left _ List.mem_cons_self)
            fun hW' ↦ (List.mem_append.mp (hzs W hW')).elim
              (fun h ↦ List.mem_append_left _ (List.mem_cons_of_mem _ h)) (List.mem_append_right _)⟩

private lemma avoidsDisj_next [Infinite L.Constants] {n : ℕ}
    {Δ' Φ' : Set (QFormula (L[[PrefixW L n]]))} (hAv : AvoidsDisj Δ' Φ') :
    AvoidsDisj (nextDelta Δ') (nextPhi Φ') := by
  refine ⟨?_, ?_, fun X hX xs hxs hder ↦ ?_⟩
  · rintro Z (⟨B, hB, rfl⟩ | ⟨x, B, hB, rfl⟩)
    · exact (QFormula.isSent_mapLang _ _).mpr (hAv.1 B hB)
    · exact ((QFormula.isSent_mapLang _ _).mpr (hAv.1 _ hB)).substConst_of_ex _
  · rintro Z (⟨B, hB, rfl⟩ | ⟨x, B, hB, rfl⟩)
    · exact (QFormula.isSent_mapLang _ _).mpr (hAv.2.1 B hB)
    · exact ((QFormula.isSent_mapLang _ _).mpr (hAv.2.1 _ hB)).substConst_of_all _
  · rcases NDQF.iff_exists_finite_subset.mp hder with ⟨S, hSsub, hSfin, hSder⟩
    rcases decomp_nextDelta hSfin hSsub with ⟨G, es, hGΔ, hnd_es, hesG, hSsub'⟩
    rcases decomp_nextPhi (X :: xs)
      (fun Z hZ ↦ (List.mem_cons.mp hZ).elim (fun e ↦ e ▸ hX) (hxs Z))
      with ⟨fs, us, hfs, hnd_us, hus, hXsub⟩
    cases hcomb : us.map (fun p ↦ stepAllWit n p.1 p.2) ++
        fs.map (QFormula.mapLang (embStep n)) with
    | nil => have hm := hXsub X List.mem_cons_self; rw [hcomb] at hm; simp at hm
    | cons H hs =>
      have hHsent : ∀ Z ∈ H :: hs, Z.IsSent := fun Z hZ ↦ by
        rw [← hcomb, List.mem_append] at hZ; rcases hZ with hZ | hZ
        · rcases List.mem_map.mp hZ with ⟨p, hp, rfl⟩
          exact ((QFormula.isSent_mapLang _ _).mpr (hAv.2.1 _ (hus p hp))).substConst_of_all _
        · rcases List.mem_map.mp hZ with ⟨F, hF, rfl⟩
          exact (QFormula.isSent_mapLang _ _).mpr (hAv.2.1 F (hfs F hF))
      have hD_der := ndqf_foldOr_subset (fun Z hZ ↦ hcomb ▸ hXsub Z hZ) hHsent (hSder.weak hSsub')
      have hD_not : ∀ p ∈ es,
          L.con (.inr (some (true, p.1, p.2)) : PrefixW L (n + 1)) ∉ (foldOr H hs).consts := by
        intro p _
        have hlist : ∀ Z ∈ H :: hs,
            L.con (.inr (some (true, p.1, p.2)) : PrefixW L (n + 1)) ∉ Z.consts := fun Z hZ ↦ by
          rw [← hcomb, List.mem_append] at hZ; rcases hZ with hZ | hZ
          · rcases List.mem_map.mp hZ with ⟨q, _, rfl⟩
            exact notMem_consts_stepAllWit true (by simp)
          · rcases List.mem_map.mp hZ with ⟨F, _, rfl⟩; exact notMem_consts_mapLang_embStep _ F
        exact consts_foldOr_subset (hlist H List.mem_cons_self)
          fun Z hZ ↦ hlist Z (List.mem_cons_of_mem _ hZ)
      have hpeel_e := peel_exWit (fun B hB ↦ hAv.1 B (hGΔ hB)) hnd_es hesG hD_not hD_der
      rcases peel_allWit hAv.2.1 hnd_us hus hfs hcomb.symm hpeel_e with ⟨F, fs', hF, hfs', hstep⟩
      exact hAv.2.2 F hF fs' hfs' ((ndqf_of_mapLang_embStep hstep).weak hGΔ)

private structure StageState (L : Language.{u, v}) (n : ℕ) where
  Δ : Set (QFormula (L[[PrefixW L n]]))
  Φ : Set (QFormula (L[[PrefixW L n]]))
  avoids : AvoidsDisj Δ Φ
  nonempty_phi : Φ.Nonempty
  total : ∀ {B : QFormula (L[[PrefixW L n]])}, B.IsSent → B ∈ Δ ∨ B ∈ Φ

private lemma avoidsDisj_stage0 [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) (hnd : ¬NDQF Γ A) :
    AvoidsDisj (QFormula.mapLang (L.lhomWithConstants (PrefixW L 0)) '' Γ)
      {A.mapLang (L.lhomWithConstants (PrefixW L 0))} := by
  refine ⟨?_, ?_, fun X hX xs hxs hder ↦ ?_⟩
  · rintro _ ⟨B, hB, rfl⟩; exact (QFormula.isSent_mapLang _ _).mpr (hΓ B hB)
  · rintro _ rfl; exact (QFormula.isSent_mapLang _ _).mpr hA
  · have hsub : ∀ Z ∈ X :: xs, Z ∈ [A.mapLang (L.lhomWithConstants (PrefixW L 0))] := fun Z hZ ↦
      List.mem_singleton.mpr ((List.mem_cons.mp hZ).elim
        (fun e ↦ e ▸ Set.mem_singleton_iff.mp hX) fun hm ↦ Set.mem_singleton_iff.mp (hxs Z hm))
    exact hnd (ndqf_of_mapLang_lhomWithConstants (ndqf_foldOr_subset hsub
      (fun Z hZ ↦ (List.mem_singleton.mp hZ) ▸ (QFormula.isSent_mapLang _ _).mpr hA) hder))

private noncomputable def buildStage [Infinite L.Constants] {Γ : Set (QFormula L)}
    {A : QFormula L} (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) (hnd : ¬NDQF Γ A) :
    ∀ n : ℕ, StageState L n
  | 0 =>
    let p := maxAvoidsPair (avoidsDisj_stage0 hΓ hA hnd)
    have hp := maxAvoidsPair_spec (avoidsDisj_stage0 hΓ hA hnd)
    ⟨p.1, p.2, hp.2.2.1, ⟨_, hp.2.1 (Set.mem_singleton _)⟩, fun hBs ↦ hp.2.2.2 hBs⟩
  | n + 1 =>
    let prev := buildStage hΓ hA hnd n
    let p := maxAvoidsPair (avoidsDisj_next prev.avoids)
    have hp := maxAvoidsPair_spec (avoidsDisj_next prev.avoids)
    have hne : p.2.Nonempty := by
      rcases prev.nonempty_phi with ⟨X, hX⟩; exact ⟨_, hp.2.1 (.inl ⟨X, hX, rfl⟩)⟩
    ⟨p.1, p.2, hp.2.2.1, hne, fun hBs ↦ hp.2.2.2 hBs⟩

private lemma stage0_sub [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) (hnd : ¬NDQF Γ A) :
    QFormula.mapLang (L.lhomWithConstants (PrefixW L 0)) '' Γ ⊆ (buildStage hΓ hA hnd 0).Δ ∧
      A.mapLang (L.lhomWithConstants (PrefixW L 0)) ∈ (buildStage hΓ hA hnd 0).Φ := by
  dsimp only [buildStage]
  have hp := maxAvoidsPair_spec (avoidsDisj_stage0 hΓ hA hnd)
  exact ⟨hp.1, hp.2.1 (Set.mem_singleton _)⟩

private lemma nextDelta_subset_stage_succ [Infinite L.Constants] {Γ : Set (QFormula L)}
    {A : QFormula L} (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) (hnd : ¬NDQF Γ A) (n : ℕ) :
    nextDelta (buildStage hΓ hA hnd n).Δ ⊆ (buildStage hΓ hA hnd (n + 1)).Δ := by
  dsimp only [buildStage]
  exact (maxAvoidsPair_spec (avoidsDisj_next (buildStage hΓ hA hnd n).avoids)).1

private lemma nextPhi_subset_stage_succ [Infinite L.Constants] {Γ : Set (QFormula L)}
    {A : QFormula L} (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) (hnd : ¬NDQF Γ A) (n : ℕ) :
    nextPhi (buildStage hΓ hA hnd n).Φ ⊆ (buildStage hΓ hA hnd (n + 1)).Φ := by
  dsimp only [buildStage]
  exact (maxAvoidsPair_spec (avoidsDisj_next (buildStage hΓ hA hnd n).avoids)).2.1

private lemma stage_embLe_delta [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) (hnd : ¬NDQF Γ A) {n m : ℕ} (h : n ≤ m)
    {B : QFormula (L[[PrefixW L n]])} (hB : B ∈ (buildStage hΓ hA hnd n).Δ) :
    B.mapLang (embLe h) ∈ (buildStage hΓ hA hnd m).Δ := by
  suffices hmem : B.mapLang (toInfHom n) ∈
      QFormula.mapLang (toInfHom m) '' (buildStage hΓ hA hnd m).Δ by
    rcases hmem with ⟨C, hC, hCe⟩
    rw [← toInfHom_comp_embLe h, ← QFormula.mapLang_comp] at hCe
    exact (mapLang_toInfHom_injective m hCe) ▸ hC
  induction h with
  | refl => exact ⟨B, hB, rfl⟩
  | @step m _ ih =>
    rcases ih with ⟨C, hCm, hCe⟩
    exact ⟨C.mapLang (embStep m), nextDelta_subset_stage_succ hΓ hA hnd m (.inl ⟨C, hCm, rfl⟩),
      by rw [QFormula.mapLang_comp, toInfHom_comp_embStep, hCe]⟩

private lemma stage_embLe_phi [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) (hnd : ¬NDQF Γ A) {n m : ℕ} (h : n ≤ m)
    {B : QFormula (L[[PrefixW L n]])} (hB : B ∈ (buildStage hΓ hA hnd n).Φ) :
    B.mapLang (embLe h) ∈ (buildStage hΓ hA hnd m).Φ := by
  suffices hmem : B.mapLang (toInfHom n) ∈
      QFormula.mapLang (toInfHom m) '' (buildStage hΓ hA hnd m).Φ by
    rcases hmem with ⟨C, hC, hCe⟩
    rw [← toInfHom_comp_embLe h, ← QFormula.mapLang_comp] at hCe
    exact (mapLang_toInfHom_injective m hCe) ▸ hC
  induction h with
  | refl => exact ⟨B, hB, rfl⟩
  | @step m _ ih =>
    rcases ih with ⟨C, hCm, hCe⟩
    exact ⟨C.mapLang (embStep m), nextPhi_subset_stage_succ hΓ hA hnd m (.inl ⟨C, hCm, rfl⟩),
      by rw [QFormula.mapLang_comp, toInfHom_comp_embStep, hCe]⟩

private lemma stage_pullback [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) (hnd : ¬NDQF Γ A) {k m : ℕ}
    {Z₀ : QFormula (L[[PrefixW L k]])} {Z₁ : QFormula (L[[PrefixW L m]])}
    (heq : Z₀.mapLang (toInfHom k) = Z₁.mapLang (toInfHom m)) :
    (Z₁ ∈ (buildStage hΓ hA hnd m).Δ → Z₀ ∈ (buildStage hΓ hA hnd k).Δ) ∧
    (Z₁ ∈ (buildStage hΓ hA hnd m).Φ → Z₀ ∈ (buildStage hΓ hA hnd k).Φ) := by
  have heq' : Z₀.mapLang (embLe (le_max_left k m)) = Z₁.mapLang (embLe (le_max_right k m)) := by
    apply mapLang_toInfHom_injective (max k m)
    simpa only [QFormula.mapLang_comp, toInfHom_comp_embLe] using heq
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have hM := heq' ▸ stage_embLe_delta hΓ hA hnd (le_max_right k m) h1
    have hs : Z₀.IsSent := (QFormula.isSent_mapLang (embLe (le_max_left k m)) Z₀).mp
      ((buildStage hΓ hA hnd (max k m)).avoids.1 _ hM)
    exact ((buildStage hΓ hA hnd k).total hs).elim id fun h2 ↦
      absurd (.ax hM ((buildStage hΓ hA hnd (max k m)).avoids.1 _ hM))
        ((buildStage hΓ hA hnd (max k m)).avoids.2.2 _
          (stage_embLe_phi hΓ hA hnd (le_max_left k m) h2) [] (by simp))
  · have hM := heq' ▸ stage_embLe_phi hΓ hA hnd (le_max_right k m) h1
    have hs : Z₀.IsSent := (QFormula.isSent_mapLang (embLe (le_max_left k m)) Z₀).mp
      ((buildStage hΓ hA hnd (max k m)).avoids.2.1 _ hM)
    exact ((buildStage hΓ hA hnd k).total hs).elim (fun h2 ↦
      absurd (.ax (stage_embLe_delta hΓ hA hnd (le_max_left k m) h2)
        ((buildStage hΓ hA hnd (max k m)).avoids.1 _
          (stage_embLe_delta hΓ hA hnd (le_max_left k m) h2)))
        ((buildStage hΓ hA hnd (max k m)).avoids.2.2 _ hM [] (by simp))) id

/-- **Lemma 4.16 (Lindenbaum)**: any non-derivable pair `Γ ⊬ A` of sentences extends to a regular
Henkin set `Δ ⊆ Sent(L[[HenkinWitness L]])` with `Γ ⊆ Δ` and `Δ ⊬ A`. -/
theorem exists_regularHenkinSet_extension [Infinite L.Constants] {Γ : Set (QFormula L)}
    {A : QFormula L} (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) (hnd : ¬NDQF Γ A) :
    ∃ Δ : Set (QFormula (L[[HenkinWitness L]])), IsRegularHenkinSet Δ ∧
      (QFormula.mapLang (L.lhomWithConstants (HenkinWitness L)) '' Γ) ⊆ Δ ∧
      ¬NDQF Δ (A.mapLang (L.lhomWithConstants (HenkinWitness L))) := by
  classical
  let S := buildStage hΓ hA hnd
  let Δ : Set (QFormula (L[[HenkinWitness L]])) := ⋃ n : ℕ, QFormula.mapLang (toInfHom n) '' (S n).Δ
  let Φ : Set (QFormula (L[[HenkinWitness L]])) := ⋃ n : ℕ, QFormula.mapLang (toInfHom n) '' (S n).Φ
  have htoInf0 : (toInfHom (L := L) 0).comp (L.lhomWithConstants (PrefixW L 0)) =
      L.lhomWithConstants (HenkinWitness L) := by
    ext m s
    · cases m <;> rfl
    · rfl
  have hΓΔ : QFormula.mapLang (L.lhomWithConstants (HenkinWitness L)) '' Γ ⊆ Δ := by
    rintro _ ⟨B, hB, rfl⟩
    exact Set.mem_iUnion.mpr ⟨0, B.mapLang (L.lhomWithConstants (PrefixW L 0)),
      (stage0_sub hΓ hA hnd).1 ⟨B, hB, rfl⟩, by rw [QFormula.mapLang_comp, htoInf0]⟩
  have hAΦ : A.mapLang (L.lhomWithConstants (HenkinWitness L)) ∈ Φ :=
    Set.mem_iUnion.mpr ⟨0, A.mapLang (L.lhomWithConstants (PrefixW L 0)),
      (stage0_sub hΓ hA hnd).2, by rw [QFormula.mapLang_comp, htoInf0]⟩
  have hAv_inf : AvoidsDisj Δ Φ := by
    refine ⟨?_, ?_, fun X hX xs hxs hder ↦ ?_⟩
    · rintro Z ⟨_, ⟨n, rfl⟩, B, hB, rfl⟩
      exact (QFormula.isSent_mapLang _ _).mpr ((S n).avoids.1 B hB)
    · rintro Z ⟨_, ⟨n, rfl⟩, B, hB, rfl⟩
      exact (QFormula.isSent_mapLang _ _).mpr ((S n).avoids.2.1 B hB)
    · rcases NDQF.iff_exists_finite_subset.mp hder with ⟨F, hFsub, hFfin, hFder⟩
      rcases exists_stage_finite (hFfin.union (xs.finite_toSet.insert X)) with ⟨k, hk⟩
      let pull (Z : QFormula (L[[HenkinWitness L]])) : QFormula (L[[PrefixW L k]]) :=
        if h : ∃ Z₀, Z₀.mapLang (toInfHom k) = Z then h.choose else
          (A.mapLang (L.lhomWithConstants (PrefixW L 0))).mapLang (embLe (Nat.zero_le k))
      have hpull_eq : ∀ Z ∈ F ∪ insert X xs.toFinset, (pull Z).mapLang (toInfHom k) = Z :=
        fun Z hZ ↦ by
          have hex := hk Z (by simpa [Set.mem_insert_iff] using hZ)
          simp only [pull, hex, ↓reduceDIte]; exact hex.choose_spec
      have hpull_delta : ∀ Z ∈ F, pull Z ∈ (S k).Δ := fun Z hZ ↦ by
        rcases Set.mem_iUnion.mp (hFsub hZ) with ⟨m, Z₁, hZ₁, hZeq⟩
        exact (stage_pullback hΓ hA hnd ((hpull_eq Z (.inl hZ)).trans hZeq.symm)).1 hZ₁
      have hpull_phi : ∀ Z ∈ Φ, Z ∈ F ∪ insert X xs.toFinset → pull Z ∈ (S k).Φ :=
        fun Z hZΦ hZT ↦ by
          rcases Set.mem_iUnion.mp hZΦ with ⟨m, Z₁, hZ₁, hZeq⟩
          exact (stage_pullback hΓ hA hnd ((hpull_eq Z hZT).trans hZeq.symm)).2 hZ₁
      let F₀ : Set (QFormula (L[[PrefixW L k]])) := pull '' F
      have hF₀_sub : F₀ ⊆ (S k).Δ := by rintro _ ⟨Z, hZ, rfl⟩; exact hpull_delta Z hZ
      have hF_img : F ⊆ QFormula.mapLang (toInfHom k) '' F₀ := fun Z hZ ↦
        ⟨pull Z, ⟨Z, hZ, rfl⟩, hpull_eq Z (.inl hZ)⟩
      let X₀ := pull X; let xs₀ := xs.map pull
      have hX₀ : X₀ ∈ (S k).Φ := hpull_phi X hX (.inr (Set.mem_insert X _))
      have hxs₀ : ∀ Y₀ ∈ xs₀, Y₀ ∈ (S k).Φ := by
        intro Y₀ hY₀; rcases List.mem_map.mp hY₀ with ⟨Y, hY, rfl⟩
        exact hpull_phi Y (hxs Y hY) (.inr (Set.mem_insert_of_mem X (by simpa using hY)))
      have hfold_eq : (foldOr X₀ xs₀).mapLang (toInfHom k) = foldOr X xs := by
        rw [mapLang_foldOr, hpull_eq X (.inr (Set.mem_insert X _)), List.map_map]
        congr 1; refine (List.map_congr_left fun Y hY ↦ ?_).trans (List.map_id xs)
        exact hpull_eq Y (.inr (Set.mem_insert_of_mem X (by simpa using hY)))
      exact (S k).avoids.2.2 X₀ hX₀ xs₀ hxs₀
        ((ndqf_of_mapLang_toInfHom (hfold_eq.symm ▸ hFder.weak hF_img)).weak hF₀_sub)
  have htot : ∀ {B : QFormula (L[[HenkinWitness L]])}, B.IsSent → B ∈ Δ ∨ B ∈ Φ := fun {B} hBs ↦ by
    rcases exists_stage_qformula B with ⟨k, B₀, rfl⟩
    exact ((S k).total ((QFormula.isSent_mapLang _ _).mp hBs)).imp
      (fun h ↦ Set.mem_iUnion.mpr ⟨k, B₀, h, rfl⟩) (fun h ↦ Set.mem_iUnion.mpr ⟨k, B₀, h, rfl⟩)
  have hnotA : ¬NDQF Δ (A.mapLang (L.lhomWithConstants (HenkinWitness L))) :=
    hAv_inf.2.2 _ hAΦ [] (by simp)
  have hclosed : ∀ {B : QFormula (L[[HenkinWitness L]])}, NDQF Δ B → B ∈ Δ := fun h ↦
    (htot h.isSent).resolve_right fun hBΦ ↦ hAv_inf.2.2 _ hBΦ [] (by simp) h
  refine ⟨Δ, ⟨⟨hAv_inf.1, ⟨_, (QFormula.isSent_mapLang _ _).mpr hA, hnotA⟩, @hclosed, ?_⟩,
    ⟨hAv_inf.1, ?_, ?_⟩⟩, hΓΔ, hnotA⟩
  · intro B C hBC
    have hs := (QFormula.isSent_or B C).mp hBC.isSent
    by_contra hnot; push Not at hnot
    exact hAv_inf.2.2 B ((htot hs.1).resolve_left fun hm ↦ hnot.1 (.ax hm hs.1))
      [C] (fun Z hZ ↦ (List.mem_singleton.mp hZ) ▸
        ((htot hs.2).resolve_left fun hm ↦ hnot.2 (.ax hm hs.2))) hBC
  · intro x B hs; refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ .exIntro c hs hc⟩
    rcases Set.mem_iUnion.mp (hclosed h) with ⟨n, B₀, hB₀, hBeq⟩
    cases B₀ with
    | ex y C₀ =>
      obtain ⟨hyx, hCeq⟩ := QFormula.ex.inj (by simpa [QFormula.mapLang_ex] using hBeq)
      subst y
      have hstep := nextDelta_subset_stage_succ hΓ hA hnd n (.inr ⟨x, C₀, hB₀, rfl⟩)
      refine ⟨(toInfHom (n + 1)).onFunction (L.con (.inr (some (true, x, C₀)))),
        .ax (Set.mem_iUnion.mpr ⟨n + 1, stepExWit n x C₀, hstep, ?_⟩) (hs.substConst_of_ex _)⟩
      dsimp only [stepExWit]; rw [QFormula.substConst_mapLang, QFormula.mapLang_comp,
        toInfHom_comp_embStep, hCeq]
    | _ => cases hBeq
  · intro x B hs; refine ⟨fun h c ↦ .allElim c h, fun h ↦ ?_⟩
    by_contra hnot
    have hPhi : B.all x ∈ Φ := (htot hs).resolve_left fun hm ↦ hnot (.ax hm hs)
    rcases Set.mem_iUnion.mp hPhi with ⟨n, B₀, hB₀, hBeq⟩
    cases B₀ with
    | all y C₀ =>
      obtain ⟨hyx, hCeq⟩ := QFormula.all.inj (by simpa [QFormula.mapLang_all] using hBeq)
      subst y
      have hstep := nextPhi_subset_stage_succ hΓ hA hnd n (.inr ⟨x, C₀, hB₀, rfl⟩)
      have hcΦ : B.substConst x ((toInfHom (n + 1)).onFunction
          (L.con (.inr (some (false, x, C₀))))) ∈ Φ :=
        Set.mem_iUnion.mpr ⟨n + 1, stepAllWit n x C₀, hstep, by
          dsimp only [stepAllWit]; rw [QFormula.substConst_mapLang, QFormula.mapLang_comp,
            toInfHom_comp_embStep, hCeq]⟩
      exact hAv_inf.2.2 _ hcΦ [] (by simp) (h _)
    | _ => cases hBeq

end Lindenbaum
end
end Papers.arxiv_2604_18526
