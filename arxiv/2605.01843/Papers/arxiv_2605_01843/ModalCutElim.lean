module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Baptiste Joinet, Carlos Olarte,
   "Collusion Relations and their Applications to Balance Theory", arXiv:2605.01843 (v2),
   https://arxiv.org/abs/2605.01843, DOI: https://doi.org/10.4204/EPTCS.449.10. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01843.ModalInversion

/-!
# Contraction and Cut Admissibility for `G3CP`

Formalization of height-preserving contraction, relational cut admissibility, and syntactic
formula cut admissibility for `G3CP_S` from Section 5 (`arxiv.tex:1707–1709, 1838–1841`) of
Joinet and Olarte, *Collusion Relations and their Applications to Balance Theory*
(`arXiv:2605.01843`).

## Main declarations

- `G3CP.Derives.contractRelL`, `contractRelR`, `contractFormL`, `contractFormR`:
  height-preserving relational and formula contraction admissibility.
- `G3CP.Derives.cutRel`: relational atom cut admissibility (additive height `h₁ + h₂`).
- `G3CP.Derives.cut`: syntactic cut admissibility for all `BiModalFormula` cuts.

## Source correspondence

- `arxiv.tex`, Section 5 (`\label{sec:modal}`, lines 1707–1709,
  1838–1841): contraction and cut admissibility for `G3CP_S`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2605_01843

namespace G3CP

private lemma perm_cons_perm_cons {α : Type*} {l l₁ l₂ : List α} {a b : α}
    (h₁ : l.Perm (a :: l₁)) (h₂ : l.Perm (b :: l₂)) :
    (a = b ∧ l₁.Perm l₂) ∨ ∃ l', l₁.Perm (b :: l') ∧ l₂.Perm (a :: l') := by
  classical
  have hb : b ∈ a :: l₁ := h₁.symm.mem_iff.mpr (h₂.mem_iff.mpr List.mem_cons_self)
  rcases List.mem_cons.mp hb with rfl | hbl₁
  · exact Or.inl ⟨rfl, (h₁.symm.trans h₂).cons_inv⟩
  · refine Or.inr ⟨l₁.erase b, List.perm_cons_erase hbl₁, ?_⟩
    have hperm : List.Perm (b :: a :: l₁.erase b) (b :: l₂) :=
      ((List.Perm.swap a b _).trans ((List.perm_cons_erase hbl₁).symm.cons a)).trans
        (h₁.symm.trans h₂)
    exact hperm.cons_inv.symm

private lemma perm_swap_two_cons {α : Type*} {a b : α} {l l' : List α} (h : l'.Perm (a :: l)) :
    (b :: l').Perm (a :: b :: l) :=
  (h.cons b).trans (List.Perm.swap a b l)

private lemma perm_swap_three_cons {α : Type*} {a b c : α} {l l' : List α} (h : l'.Perm (a :: l)) :
    (b :: c :: l').Perm (a :: b :: c :: l) :=
  ((h.cons c).trans (List.Perm.swap a c l)).cons b |>.trans (List.Perm.swap a b _)

section Contraction

private lemma mem_drop_dup {α : Type*} {a b : α} {l : List α} (h : b ∈ a :: a :: l) :
    b ∈ a :: l := by
  rcases List.mem_cons.mp h with rfl | h'
  · exact List.mem_cons_self
  · exact h'

private lemma not_mem_seqLabels_dupRelL {ι K : Type*} {a : RelAtom ι} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {y : ℕ} (hy : y ∉ seqLabels (a :: a :: Γr) Γf Δr Δf) :
    y ∉ seqLabels (a :: Γr) Γf Δr Δf := by
  intro hm; apply hy
  simp only [mem_seqLabels_iff, mem_relLabels_iff] at hm ⊢
  rcases hm with ⟨r, mr, hr⟩ | h | h | h
  · exact Or.inl ⟨r, List.mem_cons_of_mem _ mr, hr⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Height-preserving left relational contraction admissibility. -/
theorem Derives.contractRelL {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ} {a : RelAtom ι}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h (a :: a :: Γr) Γf Δr Δf) : Derives S h (a :: Γr) Γf Δr Δf := by
  induction h generalizing Γr Γf Δr Δf with
  | zero =>
    match hd with
    | .idForm hl hr => exact .idForm hl hr
    | .idRel hl hr => exact .idRel (mem_drop_dup hl) hr
    | .botL hl => exact .botL hl
    | .nover hs ha hb => exact .nover hs (mem_drop_dup ha) (mem_drop_dup hb)
  | succ m ih =>
    match hd with
    | .idForm hl hr => exact .idForm hl hr
    | .idRel hl hr => exact .idRel (mem_drop_dup hl) hr
    | .botL hl => exact .botL hl
    | .nover hs ha hb => exact .nover hs (mem_drop_dup ha) (mem_drop_dup hb)
    | .andL hp d => exact .andL hp (ih d)
    | .andR hp d1 d2 => exact .andR hp (ih d1) (ih d2)
    | .orL hp d1 d2 => exact .orL hp (ih d1) (ih d2)
    | .orR hp d => exact .orR hp (ih d)
    | .impL hp d1 d2 => exact .impL hp (ih d1) (ih d2)
    | .impR hp d => exact .impR hp (ih d)
    | .negL hp d => exact .negL hp (ih d)
    | .negR hp d => exact .negR hp (ih d)
    | .rboxL hr hf d => exact .rboxL (mem_drop_dup hr) hf (ih d)
    | .rboxR hp hy d =>
      exact .rboxR hp (not_mem_seqLabels_dupRelL hy)
        (ih (d.perm ((List.Perm.swap a _ _).trans ((List.Perm.swap a _ _).cons _)) .rfl .rfl .rfl)
          |>.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl)
    | .rdiaL hp hy d =>
      exact .rdiaL hp (not_mem_seqLabels_dupRelL hy)
        (ih (d.perm ((List.Perm.swap a _ _).trans ((List.Perm.swap a _ _).cons _)) .rfl .rfl .rfl)
          |>.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl)
    | .rdiaR hr hf d => exact .rdiaR (mem_drop_dup hr) hf (ih d)
    | .lboxL hr hf d => exact .lboxL (mem_drop_dup hr) hf (ih d)
    | .lboxR hp hy d =>
      exact .lboxR hp (not_mem_seqLabels_dupRelL hy)
        (ih (d.perm ((List.Perm.swap a _ _).trans ((List.Perm.swap a _ _).cons _)) .rfl .rfl .rfl)
          |>.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl)
    | .ldiaL hp hy d =>
      exact .ldiaL hp (not_mem_seqLabels_dupRelL hy)
        (ih (d.perm ((List.Perm.swap a _ _).trans ((List.Perm.swap a _ _).cons _)) .rfl .rfl .rfl)
          |>.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl)
    | .ldiaR hr hf d => exact .ldiaR (mem_drop_dup hr) hf (ih d)
    | .total hs hne hy d =>
      exact .total hs hne (not_mem_seqLabels_dupRelL hy)
        (ih (d.perm ((List.Perm.swap a _ _).trans ((List.Perm.swap a _ _).cons _)) .rfl .rfl .rfl)
          |>.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl)
    | .surj hs hne hy d =>
      exact .surj hs hne (not_mem_seqLabels_dupRelL hy)
        (ih (d.perm ((List.Perm.swap a _ _).trans ((List.Perm.swap a _ _).cons _)) .rfl .rfl .rfl)
          |>.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl)
    | .collusive hs ha hb hc d =>
      exact .collusive hs (mem_drop_dup ha) (mem_drop_dup hb) (mem_drop_dup hc)
        (ih (d.perm ((List.Perm.swap a _ _).trans ((List.Perm.swap a _ _).cons _)) .rfl .rfl .rfl)
          |>.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl)
    | .refl hs d =>
      exact .refl hs
        (ih (d.perm ((List.Perm.swap a _ _).trans ((List.Perm.swap a _ _).cons _)) .rfl .rfl .rfl)
          |>.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl)
    | .symm hs hr d =>
      exact .symm hs (mem_drop_dup hr)
        (ih (d.perm ((List.Perm.swap a _ _).trans ((List.Perm.swap a _ _).cons _)) .rfl .rfl .rfl)
          |>.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl)
    | .cc hs d1 d2 =>
      exact .cc hs
        (ih (d1.perm ((List.Perm.swap a _ _).trans ((List.Perm.swap a _ _).cons _)) .rfl .rfl .rfl)
          |>.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl)
        (ih (d2.perm ((List.Perm.swap a _ _).trans ((List.Perm.swap a _ _).cons _)) .rfl .rfl .rfl)
          |>.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl)

/-- Height-preserving right relational contraction admissibility. -/
theorem Derives.contractRelR {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ} {a : RelAtom ι}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf (a :: a :: Δr) Δf) : Derives S h Γr Γf (a :: Δr) Δf := by
  have not_mem_dupR : ∀ {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)} {y : ℕ},
      y ∉ seqLabels Γr Γf (a :: a :: Δr) Δf → y ∉ seqLabels Γr Γf (a :: Δr) Δf := by
    intro Γr Δr Γf Δf y hy hm; apply hy
    simp only [mem_seqLabels_iff, mem_relLabels_iff] at hm ⊢
    rcases hm with h | h | ⟨r, mr, hr⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨r, List.mem_cons_of_mem _ mr, hr⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  induction h generalizing Γr Γf Δr Δf with
  | zero =>
    match hd with
    | .idForm hl hr => exact .idForm hl hr
    | .idRel hl hr => exact .idRel hl (mem_drop_dup hr)
    | .botL hl => exact .botL hl
    | .nover hs ha hb => exact .nover hs ha hb
  | succ m ih =>
    match hd with
    | .idForm hl hr => exact .idForm hl hr
    | .idRel hl hr => exact .idRel hl (mem_drop_dup hr)
    | .botL hl => exact .botL hl
    | .nover hs ha hb => exact .nover hs ha hb
    | .andL hp d => exact .andL hp (ih d)
    | .andR hp d1 d2 => exact .andR hp (ih d1) (ih d2)
    | .orL hp d1 d2 => exact .orL hp (ih d1) (ih d2)
    | .orR hp d => exact .orR hp (ih d)
    | .impL hp d1 d2 => exact .impL hp (ih d1) (ih d2)
    | .impR hp d => exact .impR hp (ih d)
    | .negL hp d => exact .negL hp (ih d)
    | .negR hp d => exact .negR hp (ih d)
    | .rboxL hr hf d => exact .rboxL hr hf (ih d)
    | .rboxR hp hy d => exact .rboxR hp (not_mem_dupR hy) (ih d)
    | .rdiaL hp hy d => exact .rdiaL hp (not_mem_dupR hy) (ih d)
    | .rdiaR hr hf d => exact .rdiaR hr hf (ih d)
    | .lboxL hr hf d => exact .lboxL hr hf (ih d)
    | .lboxR hp hy d => exact .lboxR hp (not_mem_dupR hy) (ih d)
    | .ldiaL hp hy d => exact .ldiaL hp (not_mem_dupR hy) (ih d)
    | .ldiaR hr hf d => exact .ldiaR hr hf (ih d)
    | .total hs hne hy d => exact .total hs hne (not_mem_dupR hy) (ih d)
    | .surj hs hne hy d => exact .surj hs hne (not_mem_dupR hy) (ih d)
    | .collusive hs ha hb hc d => exact .collusive hs ha hb hc (ih d)
    | .refl hs d => exact .refl hs (ih d)
    | .symm hs hr d => exact .symm hs hr (ih d)
    | .cc hs d1 d2 => exact .cc hs (ih d1) (ih d2)

private lemma perm_dup_cons {α : Type*} {a b : α} {l l' : List α}
    (h : (a :: a :: l).Perm (b :: l')) :
    (a = b ∧ l'.Perm (a :: l)) ∨ ∃ l'', l.Perm (b :: l'') ∧ l'.Perm (a :: a :: l'') := by
  rcases perm_cons_perm_cons .rfl h with ⟨rfl, h1⟩ | ⟨l₁, h1, h2⟩
  · exact Or.inl ⟨rfl, h1.symm⟩
  · rcases perm_cons_perm_cons .rfl h1 with ⟨rfl, h3⟩ | ⟨l₂, h3, h4⟩
    · exact Or.inl ⟨rfl, h2.trans (h3.symm.cons a)⟩
    · exact Or.inr ⟨l₂, h3, h2.trans (h4.cons a)⟩

private lemma not_mem_dupFormL {ι K : Type*} {p : LabForm ι K} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {y : ℕ} (hy : y ∉ seqLabels Γr (p :: p :: Γf) Δr Δf) :
    y ∉ seqLabels Γr (p :: Γf) Δr Δf := by
  intro hm; apply hy
  simp only [mem_seqLabels_iff, mem_formLabels_iff] at hm ⊢
  rcases hm with h | ⟨q, mq, hq⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨q, List.mem_cons_of_mem _ mq, hq⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma not_mem_dupFormR {ι K : Type*} {p : LabForm ι K} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {y : ℕ} (hy : y ∉ seqLabels Γr Γf Δr (p :: p :: Δf)) :
    y ∉ seqLabels Γr Γf Δr (p :: Δf) := by
  intro hm; apply hy
  simp only [mem_seqLabels_iff, mem_formLabels_iff] at hm ⊢
  rcases hm with h | h | h | ⟨q, mq, hq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨q, List.mem_cons_of_mem _ mq, hq⟩))

private lemma perm_swap_three_mid {α : Type*} {a b c d : α} {l l' : List α}
    (h : l'.Perm (a :: d :: l)) : (b :: c :: l').Perm (a :: d :: b :: c :: l) :=
  (perm_swap_three_cons h).trans (List.Perm.cons a (perm_swap_three_cons .rfl))

private lemma perm_swap_two_mid {α : Type*} {a b c : α} {l l' : List α}
    (h : l'.Perm (a :: c :: l)) : (b :: l').Perm (a :: c :: b :: l) :=
  (perm_swap_two_cons h).trans (List.Perm.cons a (List.Perm.swap c b l))

private lemma perm_rot3 {α : Type*} (a b c : α) (l : List α) :
    (a :: b :: c :: l).Perm (b :: c :: a :: l) :=
  (List.Perm.swap b a (c :: l)).trans (List.Perm.cons b (List.Perm.swap c a l))

private lemma perm_rot3_inv {α : Type*} (a b c : α) (l : List α) :
    (b :: c :: a :: l).Perm (a :: b :: c :: l) :=
  (perm_rot3 a b c l).symm

private lemma perm_contract_pair {α : Type*} (a b : α) (l : List α) :
    (a :: b :: a :: b :: l).Perm (a :: a :: b :: b :: l) :=
  (List.Perm.swap a b (b :: l)).cons a

private lemma not_mem_seqLabels_drop_midL {ι K : Type*} {a : RelAtom ι} {p q : LabForm ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)} {y : ℕ}
    (hy : y ∉ seqLabels (a :: Γr) (p :: q :: Γf) Δr Δf) :
    y ∉ relLabels Γr ∧ y ∉ formLabels (p :: Γf) ∧ y ∉ relLabels Δr ∧ y ∉ formLabels Δf := by
  have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
  refine ⟨fun m ↦ h1 ?_, fun m ↦ h2 ?_, h3, h4⟩
  · simp only [mem_relLabels_iff] at m ⊢
    rcases m with ⟨r, mr, hr⟩; exact ⟨r, List.mem_cons_of_mem _ mr, hr⟩
  · simp only [mem_formLabels_iff] at m ⊢
    rcases m with ⟨r, mr, hr⟩
    rcases List.mem_cons.mp mr with rfl | mr'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mr'), hr⟩

private lemma not_mem_seqLabels_drop_midR {ι K : Type*} {a : RelAtom ι} {p q : LabForm ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)} {y : ℕ}
    (hy : y ∉ seqLabels (a :: Γr) Γf Δr (p :: q :: Δf)) :
    y ∉ relLabels Γr ∧ y ∉ formLabels Γf ∧ y ∉ relLabels Δr ∧ y ∉ formLabels (p :: Δf) := by
  have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
  refine ⟨fun m ↦ h1 ?_, h2, h3, fun m ↦ h4 ?_⟩
  · simp only [mem_relLabels_iff] at m ⊢
    rcases m with ⟨r, mr, hr⟩; exact ⟨r, List.mem_cons_of_mem _ mr, hr⟩
  · simp only [mem_formLabels_iff] at m ⊢
    rcases m with ⟨r, mr, hr⟩
    rcases List.mem_cons.mp mr with rfl | mr'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mr'), hr⟩

private lemma contractForm_both {ι K : Type*} {S : Set (RuleKind ι)} (h : ℕ) :
    (∀ (p : LabForm ι K) (Γr Δr : List (RelAtom ι)) (Γf Δf : List (LabForm ι K)),
      Derives S h Γr (p :: p :: Γf) Δr Δf → Derives S h Γr (p :: Γf) Δr Δf) ∧
    (∀ (p : LabForm ι K) (Γr Δr : List (RelAtom ι)) (Γf Δf : List (LabForm ι K)),
      Derives S h Γr Γf Δr (p :: p :: Δf) → Derives S h Γr Γf Δr (p :: Δf)) := by
  induction h with
  | zero =>
    refine ⟨fun p Γr Δr Γf Δf hd ↦ ?_, fun p Γr Δr Γf Δf hd ↦ ?_⟩
    · match hd with
      | .idForm hl hr => exact .idForm (mem_drop_dup hl) hr
      | .idRel hl hr => exact .idRel hl hr
      | .botL hl => exact .botL (mem_drop_dup hl)
      | .nover hs ha hb => exact .nover hs ha hb
    · match hd with
      | .idForm hl hr => exact .idForm hl (mem_drop_dup hr)
      | .idRel hl hr => exact .idRel hl hr
      | .botL hl => exact .botL hl
      | .nover hs ha hb => exact .nover hs ha hb
  | succ m ih =>
    obtain ⟨ihL, ihR⟩ := ih
    refine ⟨fun ⟨x, P⟩ Γr Δr Γf Δf hd ↦ ?_, fun ⟨x, P⟩ Γr Δr Γf Δf hd ↦ ?_⟩
    · match hd with
      | .idForm hl hr => exact .idForm (mem_drop_dup hl) hr
      | .idRel hl hr => exact .idRel hl hr
      | .botL hl => exact .botL (mem_drop_dup hl)
      | .nover hs ha hb => exact .nover hs ha hb
      | .andL (A := A) (B := B) hp d =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          have d1 := (d.perm .rfl (perm_swap_three_cons hperm) .rfl .rfl).inv_andL
          have d2 := ihL (x, A) Γr Δr ((x, B) :: (x, B) :: Γf) Δf
            (d1.perm .rfl (perm_contract_pair (x, A) (x, B) Γf) .rfl .rfl)
          have d3 := ihL (x, B) Γr Δr ((x, A) :: Γf) Δf
            (d2.perm .rfl (perm_rot3 (x, A) (x, B) (x, B) Γf) .rfl .rfl)
          exact .andL .rfl (d3.perm .rfl (List.Perm.swap (x, A) (x, B) Γf) .rfl .rfl)
        · have d' := ihL (x, P) _ _ _ _ (d.perm .rfl (perm_swap_three_mid h2) .rfl .rfl)
          exact .andL (perm_swap_two_cons h1)
            (d'.perm .rfl (perm_rot3 _ _ _ _) .rfl .rfl)
      | .andR hp d1 d2 => exact .andR hp (ihL _ _ _ _ _ d1) (ihL _ _ _ _ _ d2)
      | .orL hp d1 d2 =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact .orL .rfl
            (ihL _ _ _ _ _ (d1.perm .rfl (perm_swap_two_cons hperm) .rfl .rfl).inv_orL₁)
            (ihL _ _ _ _ _ (d2.perm .rfl (perm_swap_two_cons hperm) .rfl .rfl).inv_orL₂)
        · exact .orL (perm_swap_two_cons h1)
            ((ihL _ _ _ _ _ (d1.perm .rfl (perm_swap_two_mid h2) .rfl .rfl)).perm
              .rfl (List.Perm.swap _ _ _) .rfl .rfl)
            ((ihL _ _ _ _ _ (d2.perm .rfl (perm_swap_two_mid h2) .rfl .rfl)).perm
              .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      | .orR hp d => exact .orR hp (ihL _ _ _ _ _ d)
      | .impL hp d1 d2 =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact .impL .rfl (ihR _ _ _ _ _ (d1.perm .rfl hperm .rfl .rfl).inv_impL₁)
            (ihL _ _ _ _ _ (d2.perm .rfl (perm_swap_two_cons hperm) .rfl .rfl).inv_impL₂)
        · exact .impL (perm_swap_two_cons h1)
            (ihL _ _ _ _ _ (d1.perm .rfl h2 .rfl .rfl))
            ((ihL _ _ _ _ _ (d2.perm .rfl (perm_swap_two_mid h2) .rfl .rfl)).perm
              .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      | .impR hp d =>
        exact .impR hp ((ihL _ _ _ _ _ (d.perm .rfl (perm_rot3 _ _ _ _) .rfl .rfl)).perm
          .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      | .negL hp d =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact .negL .rfl (ihR _ _ _ _ _ (d.perm .rfl hperm .rfl .rfl).inv_negL)
        · exact .negL (perm_swap_two_cons h1)
            (ihL _ _ _ _ _ (d.perm .rfl h2 .rfl .rfl))
      | .negR hp d =>
        exact .negR hp ((ihL _ _ _ _ _ (d.perm .rfl (perm_rot3 _ _ _ _) .rfl .rfl)).perm
          .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      | .rboxL hr hf d =>
        exact .rboxL hr (mem_drop_dup hf)
          ((ihL _ _ _ _ _ (d.perm .rfl (perm_rot3 _ _ _ _) .rfl .rfl)).perm
            .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      | .rboxR hp hy d =>
        exact .rboxR hp (not_mem_dupFormL hy) (ihL _ _ _ _ _ d)
      | .rdiaL (x := x') (i := i) (y := y) (A := A) hp hy d =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          have hy_sub : y ∉ seqLabels Γr ((x, .rdia i A) :: Γf) Δr Δf := not_mem_dupFormL hy
          let L := y :: seqLabels ((x, i, y) :: Γr) ((y, A) :: (x, .rdia i A) :: Γf) Δr Δf
          let y' := freshLabel L
          have hy'_seq : y' ∉ seqLabels ((x, i, y) :: Γr) ((y, A) :: (x, .rdia i A) :: Γf) Δr Δf :=
            fun m ↦ freshLabel_not_mem L (List.mem_cons_of_mem _ m)
          have d1 := (d.perm .rfl (perm_swap_two_cons hperm) .rfl .rfl).inv_rdiaL (y := y')
          have ⟨ha, hb, hc, hd'⟩ := not_mem_seqLabels_drop_midL hy'_seq
          have hne_xy' : y' ≠ x := fun q ↦ freshLabel_not_mem L (List.mem_cons_of_mem _
            (q ▸ mem_seqLabels_of_mem_Γf (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hne_yy' : y' ≠ y := fun q ↦ freshLabel_not_mem L (List.mem_cons.mpr (Or.inl q))
          have ds := d1.subst (Function.update id y' y)
          rw [substRel_cons, substRel_cons, substForm_cons, substForm_cons, Function.update_self,
            Function.update_of_ne hne_xy'.symm, Function.update_of_ne hne_yy'.symm,
            substRel_update_eq id y' y ha,
            substForm_update_eq id y' y (not_mem_formLabels_tail .rfl hb),
            substRel_update_eq id y' y hc, substForm_update_eq id y' y hd',
            substRel_id, substForm_id, substRel_id, substForm_id] at ds
          exact .rdiaL .rfl hy_sub (ihL _ _ _ _ _ ds.contractRelL)
        · exact .rdiaL (perm_swap_two_cons h1) (not_mem_dupFormL hy)
            ((ihL _ _ _ _ _ (d.perm .rfl (perm_swap_two_mid h2) .rfl .rfl)).perm
              .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      | .rdiaR hr hf d => exact .rdiaR hr hf (ihL _ _ _ _ _ d)
      | .lboxL hr hf d =>
        exact .lboxL hr (mem_drop_dup hf)
          ((ihL _ _ _ _ _ (d.perm .rfl (perm_rot3 _ _ _ _) .rfl .rfl)).perm
            .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      | .lboxR hp hy d =>
        exact .lboxR hp (not_mem_dupFormL hy) (ihL _ _ _ _ _ d)
      | .ldiaL (x := x') (i := i) (y := y) (A := A) hp hy d =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          have hy_sub : y ∉ seqLabels Γr ((x, .ldia i A) :: Γf) Δr Δf := not_mem_dupFormL hy
          let L := y :: seqLabels ((y, i, x) :: Γr) ((y, A) :: (x, .ldia i A) :: Γf) Δr Δf
          let y' := freshLabel L
          have hy'_seq : y' ∉ seqLabels ((y, i, x) :: Γr) ((y, A) :: (x, .ldia i A) :: Γf) Δr Δf :=
            fun m ↦ freshLabel_not_mem L (List.mem_cons_of_mem _ m)
          have d1 := (d.perm .rfl (perm_swap_two_cons hperm) .rfl .rfl).inv_ldiaL (y := y')
          have ⟨ha, hb, hc, hd'⟩ := not_mem_seqLabels_drop_midL hy'_seq
          have hne_xy' : y' ≠ x := fun q ↦ freshLabel_not_mem L (List.mem_cons_of_mem _
            (q ▸ mem_seqLabels_of_mem_Γf (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hne_yy' : y' ≠ y := fun q ↦ freshLabel_not_mem L (List.mem_cons.mpr (Or.inl q))
          have ds := d1.subst (Function.update id y' y)
          rw [substRel_cons, substRel_cons, substForm_cons, substForm_cons, Function.update_self,
            Function.update_of_ne hne_xy'.symm, Function.update_of_ne hne_yy'.symm,
            substRel_update_eq id y' y ha,
            substForm_update_eq id y' y (not_mem_formLabels_tail .rfl hb),
            substRel_update_eq id y' y hc, substForm_update_eq id y' y hd',
            substRel_id, substForm_id, substRel_id, substForm_id] at ds
          exact .ldiaL .rfl hy_sub (ihL _ _ _ _ _ ds.contractRelL)
        · exact .ldiaL (perm_swap_two_cons h1) (not_mem_dupFormL hy)
            ((ihL _ _ _ _ _ (d.perm .rfl (perm_swap_two_mid h2) .rfl .rfl)).perm
              .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      | .ldiaR hr hf d => exact .ldiaR hr hf (ihL _ _ _ _ _ d)
      | .total hs hne hy d => exact .total hs hne (not_mem_dupFormL hy) (ihL _ _ _ _ _ d)
      | .surj hs hne hy d => exact .surj hs hne (not_mem_dupFormL hy) (ihL _ _ _ _ _ d)
      | .collusive hs ha hb hc d => exact .collusive hs ha hb hc (ihL _ _ _ _ _ d)
      | .refl hs d => exact .refl hs (ihL _ _ _ _ _ d)
      | .symm hs hr d => exact .symm hs hr (ihL _ _ _ _ _ d)
      | .cc hs d1 d2 => exact .cc hs (ihL _ _ _ _ _ d1) (ihL _ _ _ _ _ d2)
    · match hd with
      | .idForm hl hr => exact .idForm hl (mem_drop_dup hr)
      | .idRel hl hr => exact .idRel hl hr
      | .botL hl => exact .botL hl
      | .nover hs ha hb => exact .nover hs ha hb
      | .andL hp d => exact .andL hp (ihR _ _ _ _ _ d)
      | .andR hp d1 d2 =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact .andR .rfl
            (ihR _ _ _ _ _ (d1.perm .rfl .rfl .rfl (perm_swap_two_cons hperm)).inv_andR₁)
            (ihR _ _ _ _ _ (d2.perm .rfl .rfl .rfl (perm_swap_two_cons hperm)).inv_andR₂)
        · exact .andR (perm_swap_two_cons h1)
            ((ihR _ _ _ _ _ (d1.perm .rfl .rfl .rfl (perm_swap_two_mid h2))).perm
              .rfl .rfl .rfl (List.Perm.swap _ _ _))
            ((ihR _ _ _ _ _ (d2.perm .rfl .rfl .rfl (perm_swap_two_mid h2))).perm
              .rfl .rfl .rfl (List.Perm.swap _ _ _))
      | .orL hp d1 d2 => exact .orL hp (ihR _ _ _ _ _ d1) (ihR _ _ _ _ _ d2)
      | .orR (A := A) (B := B) hp d =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          have d1 := (d.perm .rfl .rfl .rfl (perm_swap_three_cons hperm)).inv_orR
          have d2 := ihR (x, A) Γr Δr Γf ((x, B) :: (x, B) :: Δf)
            (d1.perm .rfl .rfl .rfl (perm_contract_pair (x, A) (x, B) Δf))
          have d3 := ihR (x, B) Γr Δr Γf ((x, A) :: Δf)
            (d2.perm .rfl .rfl .rfl (perm_rot3 (x, A) (x, B) (x, B) Δf))
          exact .orR .rfl (d3.perm .rfl .rfl .rfl (List.Perm.swap (x, A) (x, B) Δf))
        · have d' := ihR (x, P) _ _ _ _ (d.perm .rfl .rfl .rfl (perm_swap_three_mid h2))
          exact .orR (perm_swap_two_cons h1)
            (d'.perm .rfl .rfl .rfl (perm_rot3 _ _ _ _))
      | .impL hp d1 d2 =>
        exact .impL hp ((ihR _ _ _ _ _ (d1.perm .rfl .rfl .rfl (perm_rot3 _ _ _ _))).perm
          .rfl .rfl .rfl (List.Perm.swap _ _ _)) (ihR _ _ _ _ _ d2)
      | .impR hp d =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact .impR .rfl
            (ihL _ _ _ _ _ (ihR _ _ _ _ _ (d.perm .rfl .rfl .rfl
              (perm_swap_two_cons hperm)).inv_impR))
        · exact .impR (perm_swap_two_cons h1)
            ((ihR _ _ _ _ _ (d.perm .rfl .rfl .rfl (perm_swap_two_mid h2))).perm
              .rfl .rfl .rfl (List.Perm.swap _ _ _))
      | .negL hp d =>
        exact .negL hp ((ihR _ _ _ _ _ (d.perm .rfl .rfl .rfl (perm_rot3 _ _ _ _))).perm
          .rfl .rfl .rfl (List.Perm.swap _ _ _))
      | .negR hp d =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact .negR .rfl (ihL _ _ _ _ _ (d.perm .rfl .rfl .rfl hperm).inv_negR)
        · exact .negR (perm_swap_two_cons h1)
            (ihR _ _ _ _ _ (d.perm .rfl .rfl .rfl h2))
      | .rboxL hr hf d => exact .rboxL hr hf (ihR _ _ _ _ _ d)
      | .rboxR (x := x') (i := i) (y := y) (A := A) hp hy d =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          have hy_sub : y ∉ seqLabels Γr Γf Δr ((x, .rbox i A) :: Δf) := not_mem_dupFormR hy
          let L := y :: seqLabels ((x, i, y) :: Γr) Γf Δr ((y, A) :: (x, .rbox i A) :: Δf)
          let y' := freshLabel L
          have hy'_seq : y' ∉ seqLabels ((x, i, y) :: Γr) Γf Δr ((y, A) :: (x, .rbox i A) :: Δf) :=
            fun m ↦ freshLabel_not_mem L (List.mem_cons_of_mem _ m)
          have d1 := (d.perm .rfl .rfl .rfl (perm_swap_two_cons hperm)).inv_rboxR (y := y')
          have ⟨ha, hb, hc, hd'⟩ := not_mem_seqLabels_drop_midR hy'_seq
          have hne_xy' : y' ≠ x := fun q ↦ freshLabel_not_mem L (List.mem_cons_of_mem _
            (q ▸ mem_seqLabels_of_mem_Δf (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hne_yy' : y' ≠ y := fun q ↦ freshLabel_not_mem L (List.mem_cons.mpr (Or.inl q))
          have ds := d1.subst (Function.update id y' y)
          rw [substRel_cons, substRel_cons, substForm_cons, substForm_cons, Function.update_self,
            Function.update_of_ne hne_xy'.symm, Function.update_of_ne hne_yy'.symm,
            substRel_update_eq id y' y ha, substForm_update_eq id y' y hb,
            substRel_update_eq id y' y hc,
            substForm_update_eq id y' y (not_mem_formLabels_tail .rfl hd'),
            substRel_id, substForm_id, substRel_id, substForm_id] at ds
          exact .rboxR .rfl hy_sub (ihR _ _ _ _ _ ds.contractRelL)
        · exact .rboxR (perm_swap_two_cons h1) (not_mem_dupFormR hy)
            ((ihR _ _ _ _ _ (d.perm .rfl .rfl .rfl (perm_swap_two_mid h2))).perm
              .rfl .rfl .rfl (List.Perm.swap _ _ _))
      | .rdiaL hp hy d => exact .rdiaL hp (not_mem_dupFormR hy) (ihR _ _ _ _ _ d)
      | .rdiaR hr hf d =>
        exact .rdiaR hr (mem_drop_dup hf)
          ((ihR _ _ _ _ _ (d.perm .rfl .rfl .rfl (perm_rot3 _ _ _ _))).perm
            .rfl .rfl .rfl (List.Perm.swap _ _ _))
      | .lboxL hr hf d => exact .lboxL hr hf (ihR _ _ _ _ _ d)
      | .lboxR (x := x') (i := i) (y := y) (A := A) hp hy d =>
        rcases perm_dup_cons hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          have hy_sub : y ∉ seqLabels Γr Γf Δr ((x, .lbox i A) :: Δf) := not_mem_dupFormR hy
          let L := y :: seqLabels ((y, i, x) :: Γr) Γf Δr ((y, A) :: (x, .lbox i A) :: Δf)
          let y' := freshLabel L
          have hy'_seq : y' ∉ seqLabels ((y, i, x) :: Γr) Γf Δr ((y, A) :: (x, .lbox i A) :: Δf) :=
            fun m ↦ freshLabel_not_mem L (List.mem_cons_of_mem _ m)
          have d1 := (d.perm .rfl .rfl .rfl (perm_swap_two_cons hperm)).inv_lboxR (y := y')
          have ⟨ha, hb, hc, hd'⟩ := not_mem_seqLabels_drop_midR hy'_seq
          have hne_xy' : y' ≠ x := fun q ↦ freshLabel_not_mem L (List.mem_cons_of_mem _
            (q ▸ mem_seqLabels_of_mem_Δf (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hne_yy' : y' ≠ y := fun q ↦ freshLabel_not_mem L (List.mem_cons.mpr (Or.inl q))
          have ds := d1.subst (Function.update id y' y)
          rw [substRel_cons, substRel_cons, substForm_cons, substForm_cons, Function.update_self,
            Function.update_of_ne hne_xy'.symm, Function.update_of_ne hne_yy'.symm,
            substRel_update_eq id y' y ha, substForm_update_eq id y' y hb,
            substRel_update_eq id y' y hc,
            substForm_update_eq id y' y (not_mem_formLabels_tail .rfl hd'),
            substRel_id, substForm_id, substRel_id, substForm_id] at ds
          exact .lboxR .rfl hy_sub (ihR _ _ _ _ _ ds.contractRelL)
        · exact .lboxR (perm_swap_two_cons h1) (not_mem_dupFormR hy)
            ((ihR _ _ _ _ _ (d.perm .rfl .rfl .rfl (perm_swap_two_mid h2))).perm
              .rfl .rfl .rfl (List.Perm.swap _ _ _))
      | .ldiaL hp hy d => exact .ldiaL hp (not_mem_dupFormR hy) (ihR _ _ _ _ _ d)
      | .ldiaR hr hf d =>
        exact .ldiaR hr (mem_drop_dup hf)
          ((ihR _ _ _ _ _ (d.perm .rfl .rfl .rfl (perm_rot3 _ _ _ _))).perm
            .rfl .rfl .rfl (List.Perm.swap _ _ _))
      | .total hs hne hy d => exact .total hs hne (not_mem_dupFormR hy) (ihR _ _ _ _ _ d)
      | .surj hs hne hy d => exact .surj hs hne (not_mem_dupFormR hy) (ihR _ _ _ _ _ d)
      | .collusive hs ha hb hc d => exact .collusive hs ha hb hc (ihR _ _ _ _ _ d)
      | .refl hs d => exact .refl hs (ihR _ _ _ _ _ d)
      | .symm hs hr d => exact .symm hs hr (ihR _ _ _ _ _ d)
      | .cc hs d1 d2 => exact .cc hs (ihR _ _ _ _ _ d1) (ihR _ _ _ _ _ d2)

/-- Height-preserving left formula contraction admissibility. -/
theorem Derives.contractFormL {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ} {p : LabForm ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr (p :: p :: Γf) Δr Δf) : Derives S h Γr (p :: Γf) Δr Δf :=
  (contractForm_both h).1 p Γr Δr Γf Δf hd

/-- Height-preserving right formula contraction admissibility. -/
theorem Derives.contractFormR {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ} {p : LabForm ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr (p :: p :: Δf)) : Derives S h Γr Γf Δr (p :: Δf) :=
  (contractForm_both h).2 p Γr Δr Γf Δf hd

end Contraction

section CutElimination

private lemma not_mem_cutRel_drop {ι K : Type*} {a : RelAtom ι} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {y : ℕ} (hy : y ∉ seqLabels Γr Γf (a :: Δr) Δf) :
    y ∉ seqLabels Γr Γf Δr Δf := by
  intro hm; apply hy
  simp only [mem_seqLabels_iff, mem_relLabels_iff] at hm ⊢
  rcases hm with h | h | ⟨r, mr, hr⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨r, List.mem_cons_of_mem _ mr, hr⟩))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma perm_cons_mem_split {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ l', l.Perm (a :: l') := by
  classical
  exact ⟨l.erase a, List.perm_cons_erase h⟩

/-- Admissibility of relational atom cuts in `G3CP_S` (additive height `h₁ + h₂`). -/
theorem Derives.cutRel {ι K : Type*} {S : Set (RuleKind ι)} {h₁ h₂ : ℕ} {a : RelAtom ι}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd1 : Derives S h₁ Γr Γf (a :: Δr) Δf) (hd2 : Derives S h₂ (a :: Γr) Γf Δr Δf) :
    Derives S (h₁ + h₂) Γr Γf Δr Δf := by
  induction h₁ generalizing h₂ Γr Γf Δr Δf with
  | zero =>
    match hd1 with
    | .idForm hl hr => exact .idForm hl hr
    | .idRel hl hr =>
      rcases List.mem_cons.mp hr with rfl | hr'
      · obtain ⟨l', hl'⟩ := perm_cons_mem_split hl
        exact ((hd2.perm (hl'.cons _) .rfl .rfl .rfl).contractRelL
          |>.perm hl'.symm .rfl .rfl .rfl).mono (by omega)
      · exact .idRel hl hr'
    | .botL hl => exact .botL hl
    | .nover hs ha hb => exact .nover hs ha hb
  | succ m ih =>
    rw [Nat.succ_add]
    match hd1 with
    | .idForm hl hr => exact .idForm hl hr
    | .idRel hl hr =>
      rcases List.mem_cons.mp hr with rfl | hr'
      · obtain ⟨l', hl'⟩ := perm_cons_mem_split hl
        exact ((hd2.perm (hl'.cons _) .rfl .rfl .rfl).contractRelL
          |>.perm hl'.symm .rfl .rfl .rfl).mono (by omega)
      · exact .idRel hl hr'
    | .botL hl => exact .botL hl
    | .nover hs ha hb => exact .nover hs ha hb
    | .andL hp d => exact .andL hp (ih d (hd2.perm .rfl hp .rfl .rfl).inv_andL)
    | .andR hp d1 d2 =>
      exact .andR hp (ih d1 (hd2.perm .rfl .rfl .rfl hp).inv_andR₁)
        (ih d2 (hd2.perm .rfl .rfl .rfl hp).inv_andR₂)
    | .orL hp d1 d2 =>
      exact .orL hp (ih d1 (hd2.perm .rfl hp .rfl .rfl).inv_orL₁)
        (ih d2 (hd2.perm .rfl hp .rfl .rfl).inv_orL₂)
    | .orR hp d => exact .orR hp (ih d (hd2.perm .rfl .rfl .rfl hp).inv_orR)
    | .impL hp d1 d2 =>
      exact .impL hp (ih d1 (hd2.perm .rfl hp .rfl .rfl).inv_impL₁)
        (ih d2 (hd2.perm .rfl hp .rfl .rfl).inv_impL₂)
    | .impR hp d => exact .impR hp (ih d (hd2.perm .rfl .rfl .rfl hp).inv_impR)
    | .negL hp d => exact .negL hp (ih d (hd2.perm .rfl hp .rfl .rfl).inv_negL)
    | .negR hp d => exact .negR hp (ih d (hd2.perm .rfl .rfl .rfl hp).inv_negR)
    | .rboxL hr hf d => exact .rboxL hr hf (ih d hd2.weakenFormL)
    | .rboxR hp hy d =>
      exact .rboxR hp (not_mem_cutRel_drop hy)
        (ih d ((hd2.perm .rfl .rfl .rfl hp).inv_rboxR.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl))
    | .rdiaL hp hy d =>
      exact .rdiaL hp (not_mem_cutRel_drop hy)
        (ih d ((hd2.perm .rfl hp .rfl .rfl).inv_rdiaL.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl))
    | .rdiaR hr hf d => exact .rdiaR hr hf (ih d hd2.weakenFormR)
    | .lboxL hr hf d => exact .lboxL hr hf (ih d hd2.weakenFormL)
    | .lboxR hp hy d =>
      exact .lboxR hp (not_mem_cutRel_drop hy)
        (ih d ((hd2.perm .rfl .rfl .rfl hp).inv_lboxR.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl))
    | .ldiaL hp hy d =>
      exact .ldiaL hp (not_mem_cutRel_drop hy)
        (ih d ((hd2.perm .rfl hp .rfl .rfl).inv_ldiaL.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl))
    | .ldiaR hr hf d => exact .ldiaR hr hf (ih d hd2.weakenFormR)
    | .total hs hne hy d =>
      exact .total hs hne (not_mem_cutRel_drop hy)
        (ih d (hd2.weakenRelL.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl))
    | .surj hs hne hy d =>
      exact .surj hs hne (not_mem_cutRel_drop hy)
        (ih d (hd2.weakenRelL.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl))
    | .collusive hs ha hb hc d =>
      exact .collusive hs ha hb hc
        (ih d (hd2.weakenRelL.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl))
    | .refl hs d =>
      exact .refl hs (ih d (hd2.weakenRelL.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl))
    | .symm hs hr d =>
      exact .symm hs hr (ih d (hd2.weakenRelL.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl))
    | .cc hs d1 d2 =>
      exact .cc hs (ih d1 (hd2.weakenRelL.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl))
        (ih d2 (hd2.weakenRelL.perm (List.Perm.swap _ _ _) .rfl .rfl .rfl))

private lemma not_mem_cutL_drop {ι K : Type*} {p : LabForm ι K} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {y : ℕ} (hy : y ∉ seqLabels Γr Γf Δr (p :: Δf)) :
    y ∉ seqLabels Γr Γf Δr Δf := by
  intro hm; apply hy
  simp only [mem_seqLabels_iff, mem_formLabels_iff] at hm ⊢
  rcases hm with h | h | h | ⟨q, mq, hq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨q, List.mem_cons_of_mem _ mq, hq⟩))

private lemma not_mem_cutR_drop {ι K : Type*} {p : LabForm ι K} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {y : ℕ} (hy : y ∉ seqLabels Γr (p :: Γf) Δr Δf) :
    y ∉ seqLabels Γr Γf Δr Δf := by
  intro hm; apply hy
  simp only [mem_seqLabels_iff, mem_formLabels_iff] at hm ⊢
  rcases hm with h | ⟨q, mq, hq⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨q, List.mem_cons_of_mem _ mq, hq⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma cutRight_gen {ι K : Type*} {S : Set (RuleKind ι)} {h₁ h₂ : ℕ}
    {x : ℕ} {A : BiModalFormula ι K} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (h_not_var : ∀ k, A ≠ .var k) (h_not_bot : A ≠ .bot)
    (hd1 : Derives S h₁ Γr Γf Δr ((x, A) :: Δf))
    (hd2 : Derives S h₂ Γr ((x, A) :: Γf) Δr Δf)
    (cutInner : ∀ {a₁ a₂ : ℕ} {Γr' Δr' : List (RelAtom ι)} {Γf' Δf' : List (LabForm ι K)},
      a₁ + a₂ < h₁ + h₂ →
      Derives S a₁ Γr' Γf' Δr' ((x, A) :: Δf') →
      Derives S a₂ Γr' ((x, A) :: Γf') Δr' Δf' →
      ∃ h, Derives S h Γr' Γf' Δr' Δf')
    (h_andL : ∀ {m Γf' B C}, A = .and B C → Γf.Perm Γf' →
      Derives S m Γr ((x, B) :: (x, C) :: Γf') Δr Δf → ∃ h, Derives S h Γr Γf Δr Δf)
    (h_orL : ∀ {m Γf' B C}, A = .or B C → Γf.Perm Γf' →
      Derives S m Γr ((x, B) :: Γf') Δr Δf → Derives S m Γr ((x, C) :: Γf') Δr Δf →
      ∃ h, Derives S h Γr Γf Δr Δf)
    (h_impL : ∀ {m Γf' B C}, A = .imp B C → Γf.Perm Γf' →
      Derives S m Γr Γf' Δr ((x, B) :: Δf) → Derives S m Γr ((x, C) :: Γf') Δr Δf →
      ∃ h, Derives S h Γr Γf Δr Δf)
    (h_negL : ∀ {m Γf' B}, A = .neg B → Γf.Perm Γf' →
      Derives S m Γr Γf' Δr ((x, B) :: Δf) → ∃ h, Derives S h Γr Γf Δr Δf)
    (h_rboxL : ∀ {m i y B}, A = .rbox i B → (x, i, y) ∈ Γr →
      Derives S m Γr ((y, B) :: (x, A) :: Γf) Δr Δf → m + 1 = h₂ → ∃ h, Derives S h Γr Γf Δr Δf)
    (h_lboxL : ∀ {m i y B}, A = .lbox i B → (y, i, x) ∈ Γr →
      Derives S m Γr ((y, B) :: (x, A) :: Γf) Δr Δf → m + 1 = h₂ → ∃ h, Derives S h Γr Γf Δr Δf)
    (h_rdiaL : ∀ {m Γf' i y B}, A = .rdia i B → Γf.Perm Γf' →
      y ∉ seqLabels Γr ((x, A) :: Γf) Δr Δf →
      Derives S m ((x, i, y) :: Γr) ((y, B) :: Γf') Δr Δf → ∃ h, Derives S h Γr Γf Δr Δf)
    (h_ldiaL : ∀ {m Γf' i y B}, A = .ldia i B → Γf.Perm Γf' →
      y ∉ seqLabels Γr ((x, A) :: Γf) Δr Δf →
      Derives S m ((y, i, x) :: Γr) ((y, B) :: Γf') Δr Δf → ∃ h, Derives S h Γr Γf Δr Δf) :
    ∃ h, Derives S h Γr Γf Δr Δf := by
  match hd2 with
  | .idForm hl hr =>
    rcases List.mem_cons.mp hl with h1 | h1
    · exact False.elim (h_not_var _ (Prod.mk.inj h1).2.symm)
    · exact ⟨0, .idForm h1 hr⟩
  | .idRel hl hr => exact ⟨0, .idRel hl hr⟩
  | .botL hl =>
    rcases List.mem_cons.mp hl with h1 | h1
    · exact False.elim (h_not_bot (Prod.mk.inj h1).2.symm)
    · exact ⟨0, .botL h1⟩
  | .nover hs ha hb => exact ⟨0, .nover hs ha hb⟩
  | .andL hp d =>
    rcases perm_cons_perm_cons (.rfl : ((x, A) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨_, h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_andL rfl hperm d
    · obtain ⟨h', d'⟩ := cutInner (by omega)
        ((hd1.perm .rfl h1 .rfl .rfl).inv_andL) (d.perm .rfl (perm_swap_three_cons h2) .rfl .rfl)
      exact ⟨h' + 1, .andL h1 d'⟩
  | .andR hp d1 d2 =>
    obtain ⟨h1', d1'⟩ := cutInner (by omega)
      ((hd1.perm .rfl .rfl .rfl (perm_swap_two_cons hp)).inv_andR₁.perm
        .rfl .rfl .rfl (List.Perm.swap _ _ _)) d1
    obtain ⟨h2', d2'⟩ := cutInner (by omega)
      ((hd1.perm .rfl .rfl .rfl (perm_swap_two_cons hp)).inv_andR₂.perm
        .rfl .rfl .rfl (List.Perm.swap _ _ _)) d2
    exact ⟨max h1' h2' + 1, .andR hp (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩
  | .orL hp d1 d2 =>
    rcases perm_cons_perm_cons (.rfl : ((x, A) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨_, h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_orL rfl hperm d1 d2
    · obtain ⟨h1', d1'⟩ := cutInner (by omega)
        ((hd1.perm .rfl h1 .rfl .rfl).inv_orL₁) (d1.perm .rfl (perm_swap_two_cons h2) .rfl .rfl)
      obtain ⟨h2', d2'⟩ := cutInner (by omega)
        ((hd1.perm .rfl h1 .rfl .rfl).inv_orL₂) (d2.perm .rfl (perm_swap_two_cons h2) .rfl .rfl)
      exact ⟨max h1' h2' + 1, .orL h1 (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩
  | .orR hp d =>
    obtain ⟨h', d'⟩ := cutInner (by omega)
      ((hd1.perm .rfl .rfl .rfl (perm_swap_two_cons hp)).inv_orR.perm
        .rfl .rfl .rfl (perm_rot3_inv _ _ _ _)) d
    exact ⟨h' + 1, .orR hp d'⟩
  | .impL hp d1 d2 =>
    rcases perm_cons_perm_cons (.rfl : ((x, A) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨_, h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_impL rfl hperm d1 d2
    · obtain ⟨h1', d1'⟩ := cutInner (by omega)
        ((hd1.perm .rfl h1 .rfl .rfl).inv_impL₁.perm .rfl .rfl .rfl (List.Perm.swap _ _ _))
        (d1.perm .rfl h2 .rfl .rfl)
      obtain ⟨h2', d2'⟩ := cutInner (by omega)
        ((hd1.perm .rfl h1 .rfl .rfl).inv_impL₂) (d2.perm .rfl (perm_swap_two_cons h2) .rfl .rfl)
      exact ⟨max h1' h2' + 1, .impL h1 (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩
  | .impR hp d =>
    obtain ⟨h', d'⟩ := cutInner (by omega)
      ((hd1.perm .rfl .rfl .rfl (perm_swap_two_cons hp)).inv_impR.perm
        .rfl .rfl .rfl (List.Perm.swap _ _ _))
      (d.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
    exact ⟨h' + 1, .impR hp d'⟩
  | .negL hp d =>
    rcases perm_cons_perm_cons (.rfl : ((x, A) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨_, h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_negL rfl hperm d
    · obtain ⟨h', d'⟩ := cutInner (by omega)
        ((hd1.perm .rfl h1 .rfl .rfl).inv_negL.perm .rfl .rfl .rfl (List.Perm.swap _ _ _))
        (d.perm .rfl h2 .rfl .rfl)
      exact ⟨h' + 1, .negL h1 d'⟩
  | .negR hp d =>
    obtain ⟨h', d'⟩ := cutInner (by omega)
      ((hd1.perm .rfl .rfl .rfl (perm_swap_two_cons hp)).inv_negR)
      (d.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
    exact ⟨h' + 1, .negR hp d'⟩
  | .rboxL hr hf d =>
    rcases List.mem_cons.mp hf with h1 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact h_rboxL rfl hr d rfl
    · obtain ⟨h', d'⟩ := cutInner (by omega)
        hd1.weakenFormL (d.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      exact ⟨h' + 1, .rboxL hr h1 d'⟩
  | .rboxR hp hy d =>
    obtain ⟨h', d'⟩ := cutInner (by omega)
      (((hd1.perm .rfl .rfl .rfl (perm_swap_two_cons hp)).inv_rboxR).perm
        .rfl .rfl .rfl (List.Perm.swap _ _ _)) d
    exact ⟨h' + 1, .rboxR hp (not_mem_cutR_drop hy) d'⟩
  | .rdiaL (x := x') (i := i) (y := y) (A := A') hp hy d =>
    rcases perm_cons_perm_cons (.rfl : ((x, A) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_rdiaL rfl hperm hy d
    · have d1' : Derives S h₁ ((x', i, y) :: Γr) ((y, A') :: w) Δr ((x, A) :: Δf) :=
        (hd1.perm .rfl h1 .rfl .rfl).inv_rdiaL (y := y)
      obtain ⟨h', d'⟩ := cutInner (by omega) d1'
        (d.perm .rfl (perm_swap_two_cons h2) .rfl .rfl)
      exact ⟨h' + 1, .rdiaL h1 (not_mem_cutR_drop hy) d'⟩
  | .rdiaR hr hf d =>
    obtain ⟨h', d'⟩ := cutInner (by omega)
      (hd1.weakenFormR.perm .rfl .rfl .rfl (List.Perm.swap _ _ _)) d
    exact ⟨h' + 1, .rdiaR hr hf d'⟩
  | .lboxL hr hf d =>
    rcases List.mem_cons.mp hf with h1 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact h_lboxL rfl hr d rfl
    · obtain ⟨h', d'⟩ := cutInner (by omega)
        hd1.weakenFormL (d.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      exact ⟨h' + 1, .lboxL hr h1 d'⟩
  | .lboxR hp hy d =>
    obtain ⟨h', d'⟩ := cutInner (by omega)
      (((hd1.perm .rfl .rfl .rfl (perm_swap_two_cons hp)).inv_lboxR).perm
        .rfl .rfl .rfl (List.Perm.swap _ _ _)) d
    exact ⟨h' + 1, .lboxR hp (not_mem_cutR_drop hy) d'⟩
  | .ldiaL (x := x') (i := i) (y := y) (A := A') hp hy d =>
    rcases perm_cons_perm_cons (.rfl : ((x, A) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨w, h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_ldiaL rfl hperm hy d
    · have d1' : Derives S h₁ ((y, i, x') :: Γr) ((y, A') :: w) Δr ((x, A) :: Δf) :=
        (hd1.perm .rfl h1 .rfl .rfl).inv_ldiaL (y := y)
      obtain ⟨h', d'⟩ := cutInner (by omega) d1'
        (d.perm .rfl (perm_swap_two_cons h2) .rfl .rfl)
      exact ⟨h' + 1, .ldiaL h1 (not_mem_cutR_drop hy) d'⟩
  | .ldiaR hr hf d =>
    obtain ⟨h', d'⟩ := cutInner (by omega)
      (hd1.weakenFormR.perm .rfl .rfl .rfl (List.Perm.swap _ _ _)) d
    exact ⟨h' + 1, .ldiaR hr hf d'⟩
  | .total hs hne hy d =>
    obtain ⟨h', d'⟩ := cutInner (by omega) hd1.weakenRelL d
    exact ⟨h' + 1, .total hs hne (not_mem_cutR_drop hy) d'⟩
  | .surj hs hne hy d =>
    obtain ⟨h', d'⟩ := cutInner (by omega) hd1.weakenRelL d
    exact ⟨h' + 1, .surj hs hne (not_mem_cutR_drop hy) d'⟩
  | .collusive hs ha hb hc d =>
    obtain ⟨h', d'⟩ := cutInner (by omega) hd1.weakenRelL d
    exact ⟨h' + 1, .collusive hs ha hb hc d'⟩
  | .refl hs d =>
    obtain ⟨h', d'⟩ := cutInner (by omega) hd1.weakenRelL d
    exact ⟨h' + 1, .refl hs d'⟩
  | .symm hs hr d =>
    obtain ⟨h', d'⟩ := cutInner (by omega) hd1.weakenRelL d
    exact ⟨h' + 1, .symm hs hr d'⟩
  | .cc hs d1 d2 =>
    obtain ⟨h1', d1'⟩ := cutInner (by omega) hd1.weakenRelL d1
    obtain ⟨h2', d2'⟩ := cutInner (by omega) hd1.weakenRelL d2
    exact ⟨max h1' h2' + 1, .cc hs (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩

/-- Syntactic formula cut admissibility for `G3CP_S`.
Proved by lexicographic induction on `(A.size, h₁ + h₂)`. -/
theorem Derives.cut {ι K : Type*} {S : Set (RuleKind ι)} :
    ∀ {n k h₁ h₂ : ℕ} {x : ℕ} {A : BiModalFormula ι K}
      {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)},
      A.size ≤ n → h₁ + h₂ ≤ k →
      Derives S h₁ Γr Γf Δr ((x, A) :: Δf) →
      Derives S h₂ Γr ((x, A) :: Γf) Δr Δf →
      ∃ h, Derives S h Γr Γf Δr Δf := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    intro k
    induction k using Nat.strongRecOn with
    | ind k ihk =>
      intro h₁ h₂ x A Γr Δr Γf Δf hA hk hd1 hd2
      have cutSmall : ∀ {B : BiModalFormula ι K} {x' a₁ a₂ : ℕ}
          {Γr' Δr' : List (RelAtom ι)} {Γf' Δf' : List (LabForm ι K)},
          B.size < A.size →
          Derives S a₁ Γr' Γf' Δr' ((x', B) :: Δf') →
          Derives S a₂ Γr' ((x', B) :: Γf') Δr' Δf' →
          ∃ h, Derives S h Γr' Γf' Δr' Δf' :=
        fun {B _ _ _ _ _ _ _} hlt d1 d2 ↦ ihn B.size (lt_of_lt_of_le hlt hA) le_rfl le_rfl d1 d2
      have cutInner : ∀ {a₁ a₂ : ℕ} {Γr' Δr' : List (RelAtom ι)} {Γf' Δf' : List (LabForm ι K)},
          a₁ + a₂ < h₁ + h₂ →
          Derives S a₁ Γr' Γf' Δr' ((x, A) :: Δf') →
          Derives S a₂ Γr' ((x, A) :: Γf') Δr' Δf' →
          ∃ h, Derives S h Γr' Γf' Δr' Δf' :=
        fun {a₁ a₂ _ _ _ _} hlt d1 d2 ↦ ihk (a₁ + a₂) (lt_of_lt_of_le hlt hk) hA le_rfl d1 d2
      match hd1 with
      | .idForm hl hr =>
        rcases List.mem_cons.mp hr with h1 | h1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          obtain ⟨l', hl'⟩ := perm_cons_mem_split hl
          exact ⟨h₂, (hd2.perm .rfl (hl'.cons _) .rfl .rfl)
            |>.contractFormL |>.perm .rfl hl'.symm .rfl .rfl⟩
        · exact ⟨0, .idForm hl h1⟩
      | .idRel hl hr => exact ⟨0, .idRel hl hr⟩
      | .botL hl => exact ⟨0, .botL hl⟩
      | .nover hs ha hb => exact ⟨0, .nover hs ha hb⟩
      | .andL hp d =>
        obtain ⟨h', d'⟩ := cutInner (by omega) d
          ((hd2.perm .rfl (perm_swap_two_cons hp) .rfl .rfl).inv_andL.perm
            .rfl (perm_rot3_inv _ _ _ _) .rfl .rfl)
        exact ⟨h' + 1, .andL hp d'⟩
      | .andR hp d1 d2 =>
        rcases perm_cons_perm_cons (.rfl : ((x, A) :: Δf).Perm _) hp with
          ⟨e, hperm⟩ | ⟨_, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact cutRight_gen (by simp) (by simp) (.andR hp d1 d2) hd2 cutInner
            (fun {_ _ _ _} e hpf d2' ↦ by
              cases e
              obtain ⟨hC, dC⟩ := cutSmall (by simp)
                ((d1.perm .rfl .rfl .rfl (hperm.symm.cons _)).weakenFormL)
                (d2'.perm .rfl ((hpf.symm.cons _).cons _) .rfl .rfl)
              exact cutSmall (by simp) (d2.perm .rfl .rfl .rfl (hperm.symm.cons _)) dC)
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
        · obtain ⟨h1', d1'⟩ := cutInner (by omega)
            (d1.perm .rfl .rfl .rfl (perm_swap_two_cons h2))
            ((hd2.perm .rfl .rfl .rfl h1).inv_andR₁)
          obtain ⟨h2', d2'⟩ := cutInner (by omega)
            (d2.perm .rfl .rfl .rfl (perm_swap_two_cons h2))
            ((hd2.perm .rfl .rfl .rfl h1).inv_andR₂)
          exact ⟨max h1' h2' + 1,
            .andR h1 (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩
      | .orL hp d1 d2 =>
        obtain ⟨h1', d1'⟩ := cutInner (by omega) d1
          ((hd2.perm .rfl (perm_swap_two_cons hp) .rfl .rfl).inv_orL₁.perm
            .rfl (List.Perm.swap _ _ _) .rfl .rfl)
        obtain ⟨h2', d2'⟩ := cutInner (by omega) d2
          ((hd2.perm .rfl (perm_swap_two_cons hp) .rfl .rfl).inv_orL₂.perm
            .rfl (List.Perm.swap _ _ _) .rfl .rfl)
        exact ⟨max h1' h2' + 1, .orL hp (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩
      | .orR hp d =>
        rcases perm_cons_perm_cons (.rfl : ((x, A) :: Δf).Perm _) hp with
          ⟨e, hperm⟩ | ⟨_, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact cutRight_gen (by simp) (by simp) (.orR hp d) hd2 cutInner
            (fun e ↦ by cases e)
            (fun {_ _ _ _} e hpf d2a d2b ↦ by
              cases e
              obtain ⟨hC, dC⟩ := cutSmall (by simp)
                (d.perm .rfl .rfl .rfl ((hperm.symm.cons _).cons _))
                ((d2a.perm .rfl (hpf.symm.cons _) .rfl .rfl).weakenFormR)
              exact cutSmall (by simp) dC (d2b.perm .rfl (hpf.symm.cons _) .rfl .rfl))
            (fun e ↦ by cases e) (fun e ↦ by cases e)
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
        · obtain ⟨h', d'⟩ := cutInner (by omega)
            (d.perm .rfl .rfl .rfl (perm_swap_three_cons h2))
            ((hd2.perm .rfl .rfl .rfl h1).inv_orR)
          exact ⟨h' + 1, .orR h1 d'⟩
      | .impL hp d1 d2 =>
        obtain ⟨h1', d1'⟩ := cutInner (by omega)
          (d1.perm .rfl .rfl .rfl (List.Perm.swap _ _ _))
          ((hd2.perm .rfl (perm_swap_two_cons hp) .rfl .rfl).inv_impL₁)
        obtain ⟨h2', d2'⟩ := cutInner (by omega) d2
          ((hd2.perm .rfl (perm_swap_two_cons hp) .rfl .rfl).inv_impL₂.perm
            .rfl (List.Perm.swap _ _ _) .rfl .rfl)
        exact ⟨max h1' h2' + 1, .impL hp (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩
      | .impR hp d =>
        rcases perm_cons_perm_cons (.rfl : ((x, A) :: Δf).Perm _) hp with
          ⟨e, hperm⟩ | ⟨_, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact cutRight_gen (by simp) (by simp) (.impR hp d) hd2 cutInner
            (fun e ↦ by cases e) (fun e ↦ by cases e)
            (fun {_ _ _ _} e hpf d2a d2b ↦ by
              cases e
              obtain ⟨hC, dC⟩ := cutSmall (by simp)
                (((d2a.perm .rfl hpf.symm .rfl .rfl).weakenFormR).perm
                  .rfl .rfl .rfl (List.Perm.swap _ _ _))
                (d.perm .rfl .rfl .rfl (hperm.symm.cons _))
              exact cutSmall (by simp) dC (d2b.perm .rfl (hpf.symm.cons _) .rfl .rfl))
            (fun e ↦ by cases e)
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
        · obtain ⟨h', d'⟩ := cutInner (by omega)
            (d.perm .rfl .rfl .rfl (perm_swap_two_cons h2))
            ((hd2.perm .rfl .rfl .rfl h1).inv_impR.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
          exact ⟨h' + 1, .impR h1 d'⟩
      | .negL hp d =>
        obtain ⟨h', d'⟩ := cutInner (by omega)
          (d.perm .rfl .rfl .rfl (List.Perm.swap _ _ _))
          ((hd2.perm .rfl (perm_swap_two_cons hp) .rfl .rfl).inv_negL)
        exact ⟨h' + 1, .negL hp d'⟩
      | .negR hp d =>
        rcases perm_cons_perm_cons (.rfl : ((x, A) :: Δf).Perm _) hp with
          ⟨e, hperm⟩ | ⟨_, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact cutRight_gen (by simp) (by simp) (.negR hp d) hd2 cutInner
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
            (fun {_ _ _} e hpf d2' ↦ by
              cases e
              exact cutSmall (by simp)
                (d2'.perm .rfl hpf.symm .rfl .rfl) (d.perm .rfl .rfl .rfl hperm.symm))
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
        · obtain ⟨h', d'⟩ := cutInner (by omega)
            (d.perm .rfl .rfl .rfl h2)
            ((hd2.perm .rfl .rfl .rfl h1).inv_negR.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
          exact ⟨h' + 1, .negR h1 d'⟩
      | .rboxL hr hf d =>
        obtain ⟨h', d'⟩ := cutInner (by omega) d
          (hd2.weakenFormL.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
        exact ⟨h' + 1, .rboxL hr hf d'⟩
      | .rboxR (x := x') (i := i) (y := y) (A := A') hp hy d =>
        rcases perm_cons_perm_cons (.rfl : ((x, A) :: Δf).Perm _) hp with
          ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact cutRight_gen (by simp) (by simp) (.rboxR hp hy d) hd2 cutInner
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
            (fun {m _ y' _} e hr d2' hm ↦ by
              cases e
              obtain ⟨k', dk⟩ := cutInner (by omega) (Derives.rboxR hp hy d).weakenFormL
                (d2'.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
              have ⟨h1s, h2s, h3s, h4s⟩ := seq_not_mem_parts hy
              have h4s' := not_mem_formLabels_tail .rfl h4s
              have hne : y ≠ x :=
                fun q ↦ hy (q ▸ mem_seqLabels_of_mem_Δf List.mem_cons_self)
              have ds := (d.perm .rfl .rfl .rfl (hperm.symm.cons _)).subst
                (Function.update id y y')
              rw [substRel_cons, substForm_cons, Function.update_self,
                Function.update_of_ne hne.symm, substRel_update_eq id y y' h1s,
                substForm_update_eq id y y' h2s, substRel_update_eq id y y' h3s,
                substForm_update_eq id y y' h4s', substRel_id, substForm_id,
                substRel_id, substForm_id] at ds
              obtain ⟨l', hl'⟩ := perm_cons_mem_split hr
              have d1c := (ds.perm (hl'.cons _) .rfl .rfl .rfl).contractRelL.perm
                hl'.symm .rfl .rfl .rfl
              exact cutSmall (by simp) d1c dk)
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
        · have d2' : Derives S h₂ ((x', i, y) :: Γr) ((x, A) :: Γf) Δr ((y, A') :: w) :=
            (hd2.perm .rfl .rfl .rfl h1).inv_rboxR (y := y)
          obtain ⟨h', d'⟩ := cutInner (by omega)
            (d.perm .rfl .rfl .rfl (perm_swap_two_cons h2)) d2'
          exact ⟨h' + 1, .rboxR h1 (not_mem_cutL_drop hy) d'⟩
      | .rdiaL (x := x') (i := i) (y := y) (A := A') hp hy d =>
        have d2' : Derives S h₂ ((x', i, y) :: Γr) ((y, A') :: (x, A) :: _) Δr Δf :=
          (hd2.perm .rfl (perm_swap_two_cons hp) .rfl .rfl).inv_rdiaL (y := y)
        obtain ⟨h', d'⟩ := cutInner (by omega) d
          (d2'.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
        exact ⟨h' + 1, .rdiaL hp (not_mem_cutL_drop hy) d'⟩
      | .rdiaR (y := y) hr hf d =>
        rcases List.mem_cons.mp hf with h1 | h1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          exact cutRight_gen (by simp) (by simp) (.rdiaR hr hf d) hd2 cutInner
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
            (fun e ↦ by cases e) (fun e ↦ by cases e)
            (fun {m Γf' _ y₀ _} e hpf hy₀ d2' ↦ by
              cases e
              obtain ⟨k', dk⟩ := cutInner (by omega)
                (d.perm .rfl .rfl .rfl (List.Perm.swap _ _ _)) hd2.weakenFormR
              have ⟨h1s, h2s, h3s, h4s⟩ := seq_not_mem_parts hy₀
              have h2s' := not_mem_formLabels_tail .rfl h2s
              have hne : y₀ ≠ _ :=
                fun q ↦ hy₀ (q ▸ mem_seqLabels_of_mem_Γf List.mem_cons_self)
              have ds := (d2'.perm .rfl (hpf.symm.cons _) .rfl .rfl).subst
                (Function.update id y₀ y)
              rw [substRel_cons, substForm_cons, Function.update_self,
                Function.update_of_ne hne.symm, substRel_update_eq id y₀ y h1s,
                substForm_update_eq id y₀ y h2s', substRel_update_eq id y₀ y h3s,
                substForm_update_eq id y₀ y h4s, substRel_id, substForm_id,
                substRel_id, substForm_id] at ds
              obtain ⟨l', hl'⟩ := perm_cons_mem_split hr
              have d2c := (ds.perm (hl'.cons _) .rfl .rfl .rfl).contractRelL.perm
                hl'.symm .rfl .rfl .rfl
              exact cutSmall (by simp) dk d2c)
            (fun e ↦ by cases e)
        · obtain ⟨h', d'⟩ := cutInner (by omega)
            (d.perm .rfl .rfl .rfl (List.Perm.swap _ _ _)) hd2.weakenFormR
          exact ⟨h' + 1, .rdiaR hr h1 d'⟩
      | .lboxL hr hf d =>
        obtain ⟨h', d'⟩ := cutInner (by omega) d
          (hd2.weakenFormL.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
        exact ⟨h' + 1, .lboxL hr hf d'⟩
      | .lboxR (x := x') (i := i) (y := y) (A := A') hp hy d =>
        rcases perm_cons_perm_cons (.rfl : ((x, A) :: Δf).Perm _) hp with
          ⟨e, hperm⟩ | ⟨w, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact cutRight_gen (by simp) (by simp) (.lboxR hp hy d) hd2 cutInner
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
            (fun e ↦ by cases e)
            (fun {m _ y' _} e hr d2' hm ↦ by
              cases e
              obtain ⟨k', dk⟩ := cutInner (by omega) (Derives.lboxR hp hy d).weakenFormL
                (d2'.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
              have ⟨h1s, h2s, h3s, h4s⟩ := seq_not_mem_parts hy
              have h4s' := not_mem_formLabels_tail .rfl h4s
              have hne : y ≠ x :=
                fun q ↦ hy (q ▸ mem_seqLabels_of_mem_Δf List.mem_cons_self)
              have ds := (d.perm .rfl .rfl .rfl (hperm.symm.cons _)).subst
                (Function.update id y y')
              rw [substRel_cons, substForm_cons, Function.update_self,
                Function.update_of_ne hne.symm, substRel_update_eq id y y' h1s,
                substForm_update_eq id y y' h2s, substRel_update_eq id y y' h3s,
                substForm_update_eq id y y' h4s', substRel_id, substForm_id,
                substRel_id, substForm_id] at ds
              obtain ⟨l', hl'⟩ := perm_cons_mem_split hr
              have d1c := (ds.perm (hl'.cons _) .rfl .rfl .rfl).contractRelL.perm
                hl'.symm .rfl .rfl .rfl
              exact cutSmall (by simp) d1c dk)
            (fun e ↦ by cases e) (fun e ↦ by cases e)
        · have d2' : Derives S h₂ ((y, i, x') :: Γr) ((x, A) :: Γf) Δr ((y, A') :: w) :=
            (hd2.perm .rfl .rfl .rfl h1).inv_lboxR (y := y)
          obtain ⟨h', d'⟩ := cutInner (by omega)
            (d.perm .rfl .rfl .rfl (perm_swap_two_cons h2)) d2'
          exact ⟨h' + 1, .lboxR h1 (not_mem_cutL_drop hy) d'⟩
      | .ldiaL (x := x') (i := i) (y := y) (A := A') hp hy d =>
        have d2' : Derives S h₂ ((y, i, x') :: Γr) ((y, A') :: (x, A) :: _) Δr Δf :=
          (hd2.perm .rfl (perm_swap_two_cons hp) .rfl .rfl).inv_ldiaL (y := y)
        obtain ⟨h', d'⟩ := cutInner (by omega) d
          (d2'.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
        exact ⟨h' + 1, .ldiaL hp (not_mem_cutL_drop hy) d'⟩
      | .ldiaR (y := y) hr hf d =>
        rcases List.mem_cons.mp hf with h1 | h1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          exact cutRight_gen (by simp) (by simp) (.ldiaR hr hf d) hd2 cutInner
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
            (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
            (fun {m Γf' _ y₀ _} e hpf hy₀ d2' ↦ by
              cases e
              obtain ⟨k', dk⟩ := cutInner (by omega)
                (d.perm .rfl .rfl .rfl (List.Perm.swap _ _ _)) hd2.weakenFormR
              have ⟨h1s, h2s, h3s, h4s⟩ := seq_not_mem_parts hy₀
              have h2s' := not_mem_formLabels_tail .rfl h2s
              have hne : y₀ ≠ _ :=
                fun q ↦ hy₀ (q ▸ mem_seqLabels_of_mem_Γf List.mem_cons_self)
              have ds := (d2'.perm .rfl (hpf.symm.cons _) .rfl .rfl).subst
                (Function.update id y₀ y)
              rw [substRel_cons, substForm_cons, Function.update_self,
                Function.update_of_ne hne.symm, substRel_update_eq id y₀ y h1s,
                substForm_update_eq id y₀ y h2s', substRel_update_eq id y₀ y h3s,
                substForm_update_eq id y₀ y h4s, substRel_id, substForm_id,
                substRel_id, substForm_id] at ds
              obtain ⟨l', hl'⟩ := perm_cons_mem_split hr
              have d2c := (ds.perm (hl'.cons _) .rfl .rfl .rfl).contractRelL.perm
                hl'.symm .rfl .rfl .rfl
              exact cutSmall (by simp) dk d2c)
        · obtain ⟨h', d'⟩ := cutInner (by omega)
            (d.perm .rfl .rfl .rfl (List.Perm.swap _ _ _)) hd2.weakenFormR
          exact ⟨h' + 1, .ldiaR hr h1 d'⟩
      | .total hs hne hy d =>
        obtain ⟨h', d'⟩ := cutInner (by omega) d hd2.weakenRelL
        exact ⟨h' + 1, .total hs hne (not_mem_cutL_drop hy) d'⟩
      | .surj hs hne hy d =>
        obtain ⟨h', d'⟩ := cutInner (by omega) d hd2.weakenRelL
        exact ⟨h' + 1, .surj hs hne (not_mem_cutL_drop hy) d'⟩
      | .collusive hs ha hb hc d =>
        obtain ⟨h', d'⟩ := cutInner (by omega) d hd2.weakenRelL
        exact ⟨h' + 1, .collusive hs ha hb hc d'⟩
      | .refl hs d =>
        obtain ⟨h', d'⟩ := cutInner (by omega) d hd2.weakenRelL
        exact ⟨h' + 1, .refl hs d'⟩
      | .symm hs hr d =>
        obtain ⟨h', d'⟩ := cutInner (by omega) d hd2.weakenRelL
        exact ⟨h' + 1, .symm hs hr d'⟩
      | .cc hs d1 d2 =>
        obtain ⟨h1', d1'⟩ := cutInner (by omega) d1 hd2.weakenRelL
        obtain ⟨h2', d2'⟩ := cutInner (by omega) d2 hd2.weakenRelL
        exact ⟨max h1' h2' + 1,
          .cc hs (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩

end CutElimination

end G3CP

end Papers.arxiv_2605_01843
