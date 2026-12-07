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

public import Papers.arxiv_2605_01843.ModalCalculusCore

/-!
# Height-Preserving Invertibility for `G3CP`

Formalization of height-preserving invertibility for all invertible logical rules of `G3CP_S`
(referencing structural/invertibility admissibility in Section 5, `arxiv.tex:1707–1709, 1838–1841`)
of Joinet and Olarte, *Collusion Relations and their Applications to Balance Theory*
(`arXiv:2605.01843`).

## Main declarations

- `G3CP.Derives.inv_andL`, `inv_orL₁`, `inv_orL₂`, `inv_impL₁`, `inv_impL₂`, `inv_negL`,
  `inv_rdiaL`, `inv_ldiaL`, `inv_andR₁`, `inv_andR₂`, `inv_orR`, `inv_impR`, `inv_negR`,
  `inv_rboxR`, `inv_lboxR`: height-preserving invertibility of all invertible `G3CP` rules.

## Source correspondence

- `arxiv.tex`, Section 5 (`\label{sec:modal}`, lines 1707–1709,
  1838–1841): height-preserving invertibility for `G3CP_S`.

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

private lemma perm_middle_two {α : Type*} {l₁ l₂ : List α} {a b : α} :
    (l₁ ++ a :: b :: l₂).Perm (a :: b :: (l₁ ++ l₂)) :=
  List.perm_middle.trans (List.perm_middle.cons a)

private lemma perm_swap_two_cons {α : Type*} {a b : α} {l l' : List α} (h : l'.Perm (a :: l)) :
    (b :: l').Perm (a :: b :: l) :=
  (h.cons b).trans (List.Perm.swap a b l)

private lemma perm_swap_three_cons {α : Type*} {a b c : α} {l l' : List α} (h : l'.Perm (a :: l)) :
    (b :: c :: l').Perm (a :: b :: c :: l) :=
  ((h.cons c).trans (List.Perm.swap a c l)).cons b |>.trans (List.Perm.swap a b _)

private lemma not_mem_formLabels_perm {ι K : Type*} {l l' : List (LabForm ι K)} {y : ℕ}
    (hp : l.Perm l') (hy : y ∉ formLabels l) : y ∉ formLabels l' := fun hm ↦ by
  obtain ⟨q, mq, rfl⟩ := mem_formLabels_iff.mp hm
  exact hy (mem_formLabels_iff.mpr ⟨q, hp.mem_iff.mpr mq, rfl⟩)

private lemma not_mem_seqLabels_of_fresh {ι K : Type*} {Γr₀ : List (RelAtom ι)}
    {Γf₀ Δf₀ : List (LabForm ι K)} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    {y'' : ℕ} (hy'' : y'' ∉ seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr Γf Δr Δf) :
    y'' ∉ seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf) := by
  intro hm; apply hy''
  simp only [mem_seqLabels_iff, mem_relLabels_iff, mem_formLabels_iff, List.mem_append] at hm ⊢
  rcases hm with ⟨a, ma | ma, ha⟩ | ⟨p, mp | mp, hp⟩ | h | ⟨p, mp | mp, hp⟩
  · exact Or.inl (Or.inl ⟨a, ma, ha⟩)
  · exact Or.inr (Or.inl ⟨a, ma, ha⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨p, mp, hp⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨p, mp, hp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨p, mp, hp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, mp, hp⟩)))

private lemma not_mem_drop_consL {ι K : Type*} {Γr₀ : List (RelAtom ι)}
    {Γf₀ Δf₀ : List (LabForm ι K)} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    {q : LabForm ι K} {y'' : ℕ}
    (h : y'' ∉ seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr (q :: Γf) Δr Δf) :
    y'' ∉ seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf) := by
  refine not_mem_seqLabels_of_fresh fun m ↦ h ?_
  simp only [List.mem_append, mem_seqLabels_iff, mem_formLabels_iff] at m ⊢
  rcases m with m | m
  · exact Or.inl m
  · rcases m with m | ⟨p, mp, hp⟩ | m | m
    · exact Or.inr (Or.inl m)
    · exact Or.inr (Or.inr (Or.inl ⟨p, List.mem_cons_of_mem _ mp, hp⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl m)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr m)))

private lemma not_mem_drop_consR {ι K : Type*} {Γr₀ : List (RelAtom ι)}
    {Γf₀ Δf₀ : List (LabForm ι K)} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    {q : LabForm ι K} {y'' : ℕ}
    (h : y'' ∉ seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr Γf Δr (q :: Δf)) :
    y'' ∉ seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf) := by
  refine not_mem_seqLabels_of_fresh fun m ↦ h ?_
  simp only [List.mem_append, mem_seqLabels_iff, mem_formLabels_iff] at m ⊢
  rcases m with m | m
  · exact Or.inl m
  · rcases m with m | m | m | ⟨p, mp, hp⟩
    · exact Or.inr (Or.inl m)
    · exact Or.inr (Or.inr (Or.inl m))
    · exact Or.inr (Or.inr (Or.inr (Or.inl m)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, List.mem_cons_of_mem _ mp, hp⟩)))

private theorem invLeft_gen {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ}
    {x : ℕ} {P : BiModalFormula ι K}
    (h_not_var : ∀ k, P ≠ .var k) (h_not_bot : P ≠ .bot)
    (h_not_rbox : ∀ i A, P ≠ .rbox i A) (h_not_lbox : ∀ i A, P ≠ .lbox i A)
    {Γr₀ : List (RelAtom ι)} {Γf₀ Δf₀ : List (LabForm ι K)}
    (h_andL : ∀ {m Γr Γf Γf' Δr Δf A B}, P = .and A B → Γf.Perm Γf' →
      Derives S m Γr ((x, A) :: (x, B) :: Γf') Δr Δf →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf))
    (h_orL : ∀ {m Γr Γf Γf' Δr Δf A B}, P = .or A B → Γf.Perm Γf' →
      Derives S m Γr ((x, A) :: Γf') Δr Δf → Derives S m Γr ((x, B) :: Γf') Δr Δf →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf))
    (h_impL : ∀ {m Γr Γf Γf' Δr Δf A B}, P = .imp A B → Γf.Perm Γf' →
      Derives S m Γr Γf' Δr ((x, A) :: Δf) → Derives S m Γr ((x, B) :: Γf') Δr Δf →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf))
    (h_negL : ∀ {m Γr Γf Γf' Δr Δf A}, P = .neg A → Γf.Perm Γf' →
      Derives S m Γr Γf' Δr ((x, A) :: Δf) →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf))
    (h_rdiaL : ∀ {m Γr Γf Γf' Δr Δf i y A}, P = .rdia i A → Γf.Perm Γf' →
      y ∉ seqLabels Γr ((x, P) :: Γf) Δr Δf →
      Derives S m ((x, i, y) :: Γr) ((y, A) :: Γf') Δr Δf →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf))
    (h_ldiaL : ∀ {m Γr Γf Γf' Δr Δf i y A}, P = .ldia i A → Γf.Perm Γf' →
      y ∉ seqLabels Γr ((x, P) :: Γf) Δr Δf →
      Derives S m ((y, i, x) :: Γr) ((y, A) :: Γf') Δr Δf →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf)) :
    ∀ {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)},
      Derives S h Γr ((x, P) :: Γf) Δr Δf →
      Derives S h (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf) := by
  induction h with
  | zero =>
    intro Γr Δr Γf Δf hd
    match hd with
    | .idForm hl hr =>
      rcases List.mem_cons.mp hl with h1 | h1
      · exact False.elim (h_not_var _ (Prod.mk.inj h1).2.symm)
      · exact .idForm (List.mem_append_right _ h1) (List.mem_append_right _ hr)
    | .idRel hl hr => exact .idRel (List.mem_append_right _ hl) hr
    | .botL hl =>
      rcases List.mem_cons.mp hl with h1 | h1
      · exact False.elim (h_not_bot (Prod.mk.inj h1).2.symm)
      · exact .botL (List.mem_append_right _ h1)
    | .nover hs ha hb =>
      exact .nover hs (List.mem_append_right _ ha) (List.mem_append_right _ hb)
  | succ m ih =>
    intro Γr Δr Γf Δf hd
    match hd with
    | .idForm hl hr =>
      rcases List.mem_cons.mp hl with h1 | h1
      · exact False.elim (h_not_var _ (Prod.mk.inj h1).2.symm)
      · exact .idForm (List.mem_append_right _ h1) (List.mem_append_right _ hr)
    | .idRel hl hr => exact .idRel (List.mem_append_right _ hl) hr
    | .botL hl =>
      rcases List.mem_cons.mp hl with h1 | h1
      · exact False.elim (h_not_bot (Prod.mk.inj h1).2.symm)
      · exact .botL (List.mem_append_right _ h1)
    | .nover hs ha hb =>
      exact .nover hs (List.mem_append_right _ ha) (List.mem_append_right _ hb)
    | .andL hp d =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_andL rfl hperm d
      · have d' := ih (d.perm .rfl (perm_swap_three_cons h2) .rfl .rfl)
        exact .andL ((h1.append_left Γf₀).trans List.perm_middle)
          (d'.perm .rfl perm_middle_two .rfl .rfl)
    | .andR hp d1 d2 =>
      exact .andR ((hp.append_left Δf₀).trans List.perm_middle)
        ((ih d1).perm .rfl .rfl .rfl List.perm_middle)
        ((ih d2).perm .rfl .rfl .rfl List.perm_middle)
    | .orL hp d1 d2 =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_orL rfl hperm d1 d2
      · have d1' := ih (d1.perm .rfl (perm_swap_two_cons h2) .rfl .rfl)
        have d2' := ih (d2.perm .rfl (perm_swap_two_cons h2) .rfl .rfl)
        exact .orL ((h1.append_left Γf₀).trans List.perm_middle)
          (d1'.perm .rfl List.perm_middle .rfl .rfl) (d2'.perm .rfl List.perm_middle .rfl .rfl)
    | .orR hp d =>
      exact .orR ((hp.append_left Δf₀).trans List.perm_middle)
        ((ih d).perm .rfl .rfl .rfl perm_middle_two)
    | .impL hp d1 d2 =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_impL rfl hperm d1 d2
      · have d1' := ih (d1.perm .rfl h2 .rfl .rfl)
        have d2' := ih (d2.perm .rfl (perm_swap_two_cons h2) .rfl .rfl)
        exact .impL ((h1.append_left Γf₀).trans List.perm_middle)
          (d1'.perm .rfl .rfl .rfl List.perm_middle) (d2'.perm .rfl List.perm_middle .rfl .rfl)
    | .impR hp d =>
      have d' := ih (d.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      exact .impR ((hp.append_left Δf₀).trans List.perm_middle)
        (d'.perm .rfl List.perm_middle .rfl List.perm_middle)
    | .negL hp d =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_negL rfl hperm d
      · have d' := ih (d.perm .rfl h2 .rfl .rfl)
        exact .negL ((h1.append_left Γf₀).trans List.perm_middle)
          (d'.perm .rfl .rfl .rfl List.perm_middle)
    | .negR hp d =>
      have d' := ih (d.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
      exact .negR ((hp.append_left Δf₀).trans List.perm_middle)
        (d'.perm .rfl List.perm_middle .rfl .rfl)
    | .rboxL hr hf d =>
      rcases List.mem_cons.mp hf with h1 | h1
      · exact False.elim (h_not_rbox _ _ (Prod.mk.inj h1).2.symm)
      · have d' := ih (d.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
        exact .rboxL (List.mem_append_right _ hr) (List.mem_append_right _ h1)
          (d'.perm .rfl List.perm_middle .rfl .rfl)
    | .rboxR (x := x') (y := y') (Δf' := Δf') hp hy' d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy'
      have h4' := not_mem_formLabels_tail hp h4
      have hne : y' ≠ x' :=
        fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      let L := seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr ((x, P) :: Γf) Δr Δf
      let y'' := freshLabel L
      have d' := d.subst (Function.update id y' y'')
      rw [substRel_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y' y'' h1, substForm_update_eq id y' y'' h2,
        substRel_update_eq id y' y'' h3, substForm_id, substForm_cons, Function.update_self,
        substForm_update_eq id y' y'' h4', substRel_id, substRel_id, substForm_id] at d'
      exact .rboxR ((hp.append_left Δf₀).trans List.perm_middle)
        (not_mem_drop_consL (freshLabel_not_mem L))
        ((ih d').perm List.perm_middle .rfl .rfl List.perm_middle)
    | .rdiaL (x := x') (y := y') (Γf' := Γf') hp hy' d =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_rdiaL rfl hperm hy' d
      · have ⟨ha, hb, hc, hd'⟩ := seq_not_mem_parts hy'
        have hb' := not_mem_formLabels_tail h1 (not_mem_formLabels_tail .rfl hb)
        have hne : y' ≠ x' :=
          fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
        have hne_x : y' ≠ x := fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Γf List.mem_cons_self)
        let L := seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr ((x, P) :: Γf) Δr Δf
        let y'' := freshLabel L
        have ds := (d.perm .rfl (perm_swap_two_cons h2) .rfl .rfl).subst
          (Function.update id y' y'')
        rw [substRel_cons, substForm_cons, substForm_cons, Function.update_self,
          Function.update_of_ne hne.symm, Function.update_of_ne hne_x.symm,
          substRel_update_eq id y' y'' ha, substForm_update_eq id y' y'' hb',
          substRel_update_eq id y' y'' hc, substForm_update_eq id y' y'' hd',
          substRel_id, substForm_id, substRel_id, substForm_id] at ds
        exact .rdiaL ((h1.append_left Γf₀).trans List.perm_middle)
          (not_mem_drop_consL (freshLabel_not_mem L))
          ((ih ds).perm List.perm_middle List.perm_middle .rfl .rfl)
    | .rdiaR hr hf d =>
      exact .rdiaR (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl .rfl .rfl List.perm_middle)
    | .lboxL hr hf d =>
      rcases List.mem_cons.mp hf with h1 | h1
      · exact False.elim (h_not_lbox _ _ (Prod.mk.inj h1).2.symm)
      · have d' := ih (d.perm .rfl (List.Perm.swap _ _ _) .rfl .rfl)
        exact .lboxL (List.mem_append_right _ hr) (List.mem_append_right _ h1)
          (d'.perm .rfl List.perm_middle .rfl .rfl)
    | .lboxR (x := x') (y := y') (Δf' := Δf') hp hy' d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy'
      have h4' := not_mem_formLabels_tail hp h4
      have hne : y' ≠ x' :=
        fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      let L := seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr ((x, P) :: Γf) Δr Δf
      let y'' := freshLabel L
      have d' := d.subst (Function.update id y' y'')
      rw [substRel_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y' y'' h1, substForm_update_eq id y' y'' h2,
        substRel_update_eq id y' y'' h3, substForm_id, substForm_cons, Function.update_self,
        substForm_update_eq id y' y'' h4', substRel_id, substRel_id, substForm_id] at d'
      exact .lboxR ((hp.append_left Δf₀).trans List.perm_middle)
        (not_mem_drop_consL (freshLabel_not_mem L))
        ((ih d').perm List.perm_middle .rfl .rfl List.perm_middle)
    | .ldiaL (x := x') (y := y') (Γf' := Γf') hp hy' d =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Γf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_ldiaL rfl hperm hy' d
      · have ⟨ha, hb, hc, hd'⟩ := seq_not_mem_parts hy'
        have hb' := not_mem_formLabels_tail h1 (not_mem_formLabels_tail .rfl hb)
        have hne : y' ≠ x' :=
          fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
        have hne_x : y' ≠ x := fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Γf List.mem_cons_self)
        let L := seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr ((x, P) :: Γf) Δr Δf
        let y'' := freshLabel L
        have ds := (d.perm .rfl (perm_swap_two_cons h2) .rfl .rfl).subst
          (Function.update id y' y'')
        rw [substRel_cons, substForm_cons, substForm_cons, Function.update_self,
          Function.update_of_ne hne.symm, Function.update_of_ne hne_x.symm,
          substRel_update_eq id y' y'' ha, substForm_update_eq id y' y'' hb',
          substRel_update_eq id y' y'' hc, substForm_update_eq id y' y'' hd',
          substRel_id, substForm_id, substRel_id, substForm_id] at ds
        exact .ldiaL ((h1.append_left Γf₀).trans List.perm_middle)
          (not_mem_drop_consL (freshLabel_not_mem L))
          ((ih ds).perm List.perm_middle List.perm_middle .rfl .rfl)
    | .ldiaR hr hf d =>
      exact .ldiaR (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl .rfl .rfl List.perm_middle)
    | .total (x := x') (y := y') hs hne hy' d =>
      have ⟨ha, hb, hc, hd'⟩ := seq_not_mem_parts hy'
      let L := x' :: (seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr ((x, P) :: Γf) Δr Δf)
      let y'' := freshLabel L
      have hy'' := freshLabel_not_mem L
      have ds := d.subst (Function.update id y' y'')
      rw [substRel_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y' y'' ha, substForm_update_eq id y' y'' hb,
        substRel_update_eq id y' y'' hc, substForm_update_eq id y' y'' hd',
        substRel_id, substForm_id, substRel_id, substForm_id] at ds
      exact .total hs (fun e ↦ hy'' (List.mem_cons.mpr (Or.inl e)))
        (not_mem_drop_consL fun m ↦ hy'' (List.mem_cons.mpr (Or.inr m)))
        ((ih ds).perm List.perm_middle .rfl .rfl .rfl)
    | .surj (x := x') (y := y') hs hne hy' d =>
      have ⟨ha, hb, hc, hd'⟩ := seq_not_mem_parts hy'
      let L := x' :: (seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr ((x, P) :: Γf) Δr Δf)
      let y'' := freshLabel L
      have hy'' := freshLabel_not_mem L
      have ds := d.subst (Function.update id y' y'')
      rw [substRel_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y' y'' ha, substForm_update_eq id y' y'' hb,
        substRel_update_eq id y' y'' hc, substForm_update_eq id y' y'' hd',
        substRel_id, substForm_id, substRel_id, substForm_id] at ds
      exact .surj hs (fun e ↦ hy'' (List.mem_cons.mpr (Or.inl e)))
        (not_mem_drop_consL fun m ↦ hy'' (List.mem_cons.mpr (Or.inr m)))
        ((ih ds).perm List.perm_middle .rfl .rfl .rfl)
    | .collusive hs ha hb hc d =>
      exact .collusive hs (List.mem_append_right _ ha) (List.mem_append_right _ hb)
        (List.mem_append_right _ hc) ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .refl hs d => exact .refl hs ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .symm hs hr d =>
      exact .symm hs (List.mem_append_right _ hr) ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .cc hs d1 d2 =>
      exact .cc hs ((ih d1).perm List.perm_middle .rfl .rfl .rfl)
        ((ih d2).perm List.perm_middle .rfl .rfl .rfl)

private theorem invRight_gen {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ}
    {x : ℕ} {P : BiModalFormula ι K}
    (h_not_var : ∀ k, P ≠ .var k)
    (h_not_rdia : ∀ i A, P ≠ .rdia i A) (h_not_ldia : ∀ i A, P ≠ .ldia i A)
    {Γr₀ : List (RelAtom ι)} {Γf₀ Δf₀ : List (LabForm ι K)}
    (h_andR : ∀ {m Γr Γf Δr Δf Δf' A B}, P = .and A B → Δf.Perm Δf' →
      Derives S m Γr Γf Δr ((x, A) :: Δf') → Derives S m Γr Γf Δr ((x, B) :: Δf') →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf))
    (h_orR : ∀ {m Γr Γf Δr Δf Δf' A B}, P = .or A B → Δf.Perm Δf' →
      Derives S m Γr Γf Δr ((x, A) :: (x, B) :: Δf') →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf))
    (h_impR : ∀ {m Γr Γf Δr Δf Δf' A B}, P = .imp A B → Δf.Perm Δf' →
      Derives S m Γr ((x, A) :: Γf) Δr ((x, B) :: Δf') →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf))
    (h_negR : ∀ {m Γr Γf Δr Δf Δf' A}, P = .neg A → Δf.Perm Δf' →
      Derives S m Γr ((x, A) :: Γf) Δr Δf' →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf))
    (h_rboxR : ∀ {m Γr Γf Δr Δf Δf' i y A}, P = .rbox i A → Δf.Perm Δf' →
      y ∉ seqLabels Γr Γf Δr ((x, P) :: Δf) →
      Derives S m ((x, i, y) :: Γr) Γf Δr ((y, A) :: Δf') →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf))
    (h_lboxR : ∀ {m Γr Γf Δr Δf Δf' i y A}, P = .lbox i A → Δf.Perm Δf' →
      y ∉ seqLabels Γr Γf Δr ((x, P) :: Δf) →
      Derives S m ((y, i, x) :: Γr) Γf Δr ((y, A) :: Δf') →
      Derives S (m + 1) (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf)) :
    ∀ {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)},
      Derives S h Γr Γf Δr ((x, P) :: Δf) →
      Derives S h (Γr₀ ++ Γr) (Γf₀ ++ Γf) Δr (Δf₀ ++ Δf) := by
  induction h with
  | zero =>
    intro Γr Δr Γf Δf hd
    match hd with
    | .idForm hl hr =>
      rcases List.mem_cons.mp hr with h1 | h1
      · exact False.elim (h_not_var _ (Prod.mk.inj h1).2.symm)
      · exact .idForm (List.mem_append_right _ hl) (List.mem_append_right _ h1)
    | .idRel hl hr => exact .idRel (List.mem_append_right _ hl) hr
    | .botL hl => exact .botL (List.mem_append_right _ hl)
    | .nover hs ha hb =>
      exact .nover hs (List.mem_append_right _ ha) (List.mem_append_right _ hb)
  | succ m ih =>
    intro Γr Δr Γf Δf hd
    match hd with
    | .idForm hl hr =>
      rcases List.mem_cons.mp hr with h1 | h1
      · exact False.elim (h_not_var _ (Prod.mk.inj h1).2.symm)
      · exact .idForm (List.mem_append_right _ hl) (List.mem_append_right _ h1)
    | .idRel hl hr => exact .idRel (List.mem_append_right _ hl) hr
    | .botL hl => exact .botL (List.mem_append_right _ hl)
    | .nover hs ha hb =>
      exact .nover hs (List.mem_append_right _ ha) (List.mem_append_right _ hb)
    | .andL hp d =>
      exact .andL ((hp.append_left Γf₀).trans List.perm_middle)
        ((ih d).perm .rfl perm_middle_two .rfl .rfl)
    | .andR hp d1 d2 =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Δf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_andR rfl hperm d1 d2
      · have d1' := ih (d1.perm .rfl .rfl .rfl (perm_swap_two_cons h2))
        have d2' := ih (d2.perm .rfl .rfl .rfl (perm_swap_two_cons h2))
        exact .andR ((h1.append_left Δf₀).trans List.perm_middle)
          (d1'.perm .rfl .rfl .rfl List.perm_middle) (d2'.perm .rfl .rfl .rfl List.perm_middle)
    | .orL hp d1 d2 =>
      exact .orL ((hp.append_left Γf₀).trans List.perm_middle)
        ((ih d1).perm .rfl List.perm_middle .rfl .rfl)
        ((ih d2).perm .rfl List.perm_middle .rfl .rfl)
    | .orR hp d =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Δf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_orR rfl hperm d
      · have d' := ih (d.perm .rfl .rfl .rfl (perm_swap_three_cons h2))
        exact .orR ((h1.append_left Δf₀).trans List.perm_middle)
          (d'.perm .rfl .rfl .rfl perm_middle_two)
    | .impL hp d1 d2 =>
      have d1' := ih (d1.perm .rfl .rfl .rfl (List.Perm.swap _ _ _))
      exact .impL ((hp.append_left Γf₀).trans List.perm_middle)
        (d1'.perm .rfl .rfl .rfl List.perm_middle) ((ih d2).perm .rfl List.perm_middle .rfl .rfl)
    | .impR hp d =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Δf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_impR rfl hperm d
      · have d' := ih (d.perm .rfl .rfl .rfl (perm_swap_two_cons h2))
        exact .impR ((h1.append_left Δf₀).trans List.perm_middle)
          (d'.perm .rfl List.perm_middle .rfl List.perm_middle)
    | .negL hp d =>
      have d' := ih (d.perm .rfl .rfl .rfl (List.Perm.swap _ _ _))
      exact .negL ((hp.append_left Γf₀).trans List.perm_middle)
        (d'.perm .rfl .rfl .rfl List.perm_middle)
    | .negR hp d =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Δf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_negR rfl hperm d
      · have d' := ih (d.perm .rfl .rfl .rfl h2)
        exact .negR ((h1.append_left Δf₀).trans List.perm_middle)
          (d'.perm .rfl List.perm_middle .rfl .rfl)
    | .rboxL hr hf d =>
      exact .rboxL (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl List.perm_middle .rfl .rfl)
    | .rboxR (x := x') (y := y') (Δf' := Δf') hp hy' d =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Δf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_rboxR rfl hperm hy' d
      · have ⟨ha, hb, hc, hd'⟩ := seq_not_mem_parts hy'
        have hd'' := not_mem_formLabels_tail h1 (not_mem_formLabels_tail .rfl hd')
        have hne : y' ≠ x' :=
          fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
        have hne_x : y' ≠ x := fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Δf List.mem_cons_self)
        let L := seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr Γf Δr ((x, P) :: Δf)
        let y'' := freshLabel L
        have ds := (d.perm .rfl .rfl .rfl (perm_swap_two_cons h2)).subst
          (Function.update id y' y'')
        rw [substRel_cons, substForm_cons, substForm_cons, Function.update_self,
          Function.update_of_ne hne.symm, Function.update_of_ne hne_x.symm,
          substRel_update_eq id y' y'' ha, substForm_update_eq id y' y'' hb,
          substRel_update_eq id y' y'' hc, substForm_update_eq id y' y'' hd'',
          substRel_id, substForm_id, substRel_id, substForm_id] at ds
        exact .rboxR ((h1.append_left Δf₀).trans List.perm_middle)
          (not_mem_drop_consR (freshLabel_not_mem L))
          ((ih ds).perm List.perm_middle .rfl .rfl List.perm_middle)
    | .rdiaL (x := x') (y := y') (Γf' := Γf') hp hy' d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy'
      have h2' := not_mem_formLabels_tail hp h2
      have hne : y' ≠ x' :=
        fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
      let L := seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr Γf Δr ((x, P) :: Δf)
      let y'' := freshLabel L
      have d' := d.subst (Function.update id y' y'')
      rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y' y'' h1, substForm_update_eq id y' y'' h2',
        substRel_update_eq id y' y'' h3, substForm_update_eq id y' y'' h4,
        substRel_id, substForm_id, substRel_id, substForm_id] at d'
      exact .rdiaL ((hp.append_left Γf₀).trans List.perm_middle)
        (not_mem_drop_consR (freshLabel_not_mem L))
        ((ih d').perm List.perm_middle List.perm_middle .rfl .rfl)
    | .rdiaR hr hf d =>
      rcases List.mem_cons.mp hf with h1 | h1
      · exact False.elim (h_not_rdia _ _ (Prod.mk.inj h1).2.symm)
      · have d' := ih (d.perm .rfl .rfl .rfl (List.Perm.swap _ _ _))
        exact .rdiaR (List.mem_append_right _ hr) (List.mem_append_right _ h1)
          (d'.perm .rfl .rfl .rfl List.perm_middle)
    | .lboxL hr hf d =>
      exact .lboxL (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl List.perm_middle .rfl .rfl)
    | .lboxR (x := x') (y := y') (Δf' := Δf') hp hy' d =>
      rcases perm_cons_perm_cons (.rfl : ((x, P) :: Δf).Perm _) hp with ⟨e, hperm⟩ | ⟨l', h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h_lboxR rfl hperm hy' d
      · have ⟨ha, hb, hc, hd'⟩ := seq_not_mem_parts hy'
        have hd'' := not_mem_formLabels_tail h1 (not_mem_formLabels_tail .rfl hd')
        have hne : y' ≠ x' :=
          fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
        have hne_x : y' ≠ x := fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Δf List.mem_cons_self)
        let L := seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr Γf Δr ((x, P) :: Δf)
        let y'' := freshLabel L
        have ds := (d.perm .rfl .rfl .rfl (perm_swap_two_cons h2)).subst
          (Function.update id y' y'')
        rw [substRel_cons, substForm_cons, substForm_cons, Function.update_self,
          Function.update_of_ne hne.symm, Function.update_of_ne hne_x.symm,
          substRel_update_eq id y' y'' ha, substForm_update_eq id y' y'' hb,
          substRel_update_eq id y' y'' hc, substForm_update_eq id y' y'' hd'',
          substRel_id, substForm_id, substRel_id, substForm_id] at ds
        exact .lboxR ((h1.append_left Δf₀).trans List.perm_middle)
          (not_mem_drop_consR (freshLabel_not_mem L))
          ((ih ds).perm List.perm_middle .rfl .rfl List.perm_middle)
    | .ldiaL (x := x') (y := y') (Γf' := Γf') hp hy' d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy'
      have h2' := not_mem_formLabels_tail hp h2
      have hne : y' ≠ x' :=
        fun e ↦ hy' (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
      let L := seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr Γf Δr ((x, P) :: Δf)
      let y'' := freshLabel L
      have d' := d.subst (Function.update id y' y'')
      rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y' y'' h1, substForm_update_eq id y' y'' h2',
        substRel_update_eq id y' y'' h3, substForm_update_eq id y' y'' h4,
        substRel_id, substForm_id, substRel_id, substForm_id] at d'
      exact .ldiaL ((hp.append_left Γf₀).trans List.perm_middle)
        (not_mem_drop_consR (freshLabel_not_mem L))
        ((ih d').perm List.perm_middle List.perm_middle .rfl .rfl)
    | .ldiaR hr hf d =>
      rcases List.mem_cons.mp hf with h1 | h1
      · exact False.elim (h_not_ldia _ _ (Prod.mk.inj h1).2.symm)
      · have d' := ih (d.perm .rfl .rfl .rfl (List.Perm.swap _ _ _))
        exact .ldiaR (List.mem_append_right _ hr) (List.mem_append_right _ h1)
          (d'.perm .rfl .rfl .rfl List.perm_middle)
    | .total (x := x') (y := y') hs hne hy' d =>
      have ⟨ha, hb, hc, hd'⟩ := seq_not_mem_parts hy'
      let L := x' :: (seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr Γf Δr ((x, P) :: Δf))
      let y'' := freshLabel L
      have hy'' := freshLabel_not_mem L
      have ds := d.subst (Function.update id y' y'')
      rw [substRel_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y' y'' ha, substForm_update_eq id y' y'' hb,
        substRel_update_eq id y' y'' hc, substForm_update_eq id y' y'' hd',
        substRel_id, substForm_id, substRel_id, substForm_id] at ds
      exact .total hs (fun e ↦ hy'' (List.mem_cons.mpr (Or.inl e)))
        (not_mem_drop_consR fun m ↦ hy'' (List.mem_cons.mpr (Or.inr m)))
        ((ih ds).perm List.perm_middle .rfl .rfl .rfl)
    | .surj (x := x') (y := y') hs hne hy' d =>
      have ⟨ha, hb, hc, hd'⟩ := seq_not_mem_parts hy'
      let L := x' :: (seqLabels Γr₀ Γf₀ [] Δf₀ ++ seqLabels Γr Γf Δr ((x, P) :: Δf))
      let y'' := freshLabel L
      have hy'' := freshLabel_not_mem L
      have ds := d.subst (Function.update id y' y'')
      rw [substRel_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y' y'' ha, substForm_update_eq id y' y'' hb,
        substRel_update_eq id y' y'' hc, substForm_update_eq id y' y'' hd',
        substRel_id, substForm_id, substRel_id, substForm_id] at ds
      exact .surj hs (fun e ↦ hy'' (List.mem_cons.mpr (Or.inl e)))
        (not_mem_drop_consR fun m ↦ hy'' (List.mem_cons.mpr (Or.inr m)))
        ((ih ds).perm List.perm_middle .rfl .rfl .rfl)
    | .collusive hs ha hb hc d =>
      exact .collusive hs (List.mem_append_right _ ha) (List.mem_append_right _ hb)
        (List.mem_append_right _ hc) ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .refl hs d => exact .refl hs ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .symm hs hr d =>
      exact .symm hs (List.mem_append_right _ hr) ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .cc hs d1 d2 =>
      exact .cc hs ((ih d1).perm List.perm_middle .rfl .rfl .rfl)
        ((ih d2).perm List.perm_middle .rfl .rfl .rfl)

/-- Height-preserving invertibility of `∧_L` in `G3CP`. -/
theorem Derives.inv_andL {ι K : Type*} {S : Set (RuleKind ι)} {h x} {A B : BiModalFormula ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr ((x, .and A B) :: Γf) Δr Δf) :
    Derives S h Γr ((x, A) :: (x, B) :: Γf) Δr Δf :=
  invLeft_gen (Γr₀ := []) (Γf₀ := [(x, A), (x, B)]) (Δf₀ := [])
    (by simp) (by simp) (by simp) (by simp)
    (fun {_ _ _ _ _ _ _ _} e hp d ↦ by
      cases e; exact (d.perm .rfl ((hp.symm.cons _).cons _) .rfl .rfl).mono (Nat.le_succ _))
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun e ↦ by cases e) (fun e ↦ by cases e) hd

/-- First premise height-preserving invertibility of `∨_L` in `G3CP`. -/
theorem Derives.inv_orL₁ {ι K : Type*} {S : Set (RuleKind ι)} {h x} {A B : BiModalFormula ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr ((x, .or A B) :: Γf) Δr Δf) :
    Derives S h Γr ((x, A) :: Γf) Δr Δf :=
  invLeft_gen (Γr₀ := []) (Γf₀ := [(x, A)]) (Δf₀ := [])
    (by simp) (by simp) (by simp) (by simp)
    (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _ _} e hp d1 _ ↦ by
      cases e; exact (d1.perm .rfl (hp.symm.cons _) .rfl .rfl).mono (Nat.le_succ _))
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) hd

/-- Second premise height-preserving invertibility of `∨_L` in `G3CP`. -/
theorem Derives.inv_orL₂ {ι K : Type*} {S : Set (RuleKind ι)} {h x} {A B : BiModalFormula ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr ((x, .or A B) :: Γf) Δr Δf) :
    Derives S h Γr ((x, B) :: Γf) Δr Δf :=
  invLeft_gen (Γr₀ := []) (Γf₀ := [(x, B)]) (Δf₀ := [])
    (by simp) (by simp) (by simp) (by simp)
    (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _ _} e hp _ d2 ↦ by
      cases e; exact (d2.perm .rfl (hp.symm.cons _) .rfl .rfl).mono (Nat.le_succ _))
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) hd

/-- First premise height-preserving invertibility of `⇒_L` in `G3CP`. -/
theorem Derives.inv_impL₁ {ι K : Type*} {S : Set (RuleKind ι)} {h x} {A B : BiModalFormula ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr ((x, .imp A B) :: Γf) Δr Δf) :
    Derives S h Γr Γf Δr ((x, A) :: Δf) :=
  invLeft_gen (Γr₀ := []) (Γf₀ := []) (Δf₀ := [(x, A)])
    (by simp) (by simp) (by simp) (by simp)
    (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _ _} e hp d1 _ ↦ by
      cases e; exact (d1.perm .rfl hp.symm .rfl .rfl).mono (Nat.le_succ _))
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) hd

/-- Second premise height-preserving invertibility of `⇒_L` in `G3CP`. -/
theorem Derives.inv_impL₂ {ι K : Type*} {S : Set (RuleKind ι)} {h x} {A B : BiModalFormula ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr ((x, .imp A B) :: Γf) Δr Δf) :
    Derives S h Γr ((x, B) :: Γf) Δr Δf :=
  invLeft_gen (Γr₀ := []) (Γf₀ := [(x, B)]) (Δf₀ := [])
    (by simp) (by simp) (by simp) (by simp)
    (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _ _} e hp _ d2 ↦ by
      cases e; exact (d2.perm .rfl (hp.symm.cons _) .rfl .rfl).mono (Nat.le_succ _))
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) hd

/-- Height-preserving invertibility of `¬_L` in `G3CP`. -/
theorem Derives.inv_negL {ι K : Type*} {S : Set (RuleKind ι)} {h x} {A : BiModalFormula ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr ((x, .neg A) :: Γf) Δr Δf) :
    Derives S h Γr Γf Δr ((x, A) :: Δf) :=
  invLeft_gen (Γr₀ := []) (Γf₀ := []) (Δf₀ := [(x, A)])
    (by simp) (by simp) (by simp) (by simp)
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _} e hp d ↦ by
      cases e; exact (d.perm .rfl hp.symm .rfl .rfl).mono (Nat.le_succ _))
    (fun e ↦ by cases e) (fun e ↦ by cases e) hd

/-- Height-preserving invertibility of `\RDIAM_L` in `G3CP` for any target label `y`. -/
theorem Derives.inv_rdiaL {ι K : Type*} {S : Set (RuleKind ι)} {h x y} {i : ι}
    {A : BiModalFormula ι K} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr ((x, .rdia i A) :: Γf) Δr Δf) :
    Derives S h ((x, i, y) :: Γr) ((y, A) :: Γf) Δr Δf :=
  invLeft_gen (Γr₀ := [(x, i, y)]) (Γf₀ := [(y, A)]) (Δf₀ := [])
    (by simp) (by simp) (by simp) (by simp)
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _ y₀ _} e hp hy₀ d ↦ by
      cases e
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy₀
      have h2' := not_mem_formLabels_perm hp (not_mem_formLabels_tail .rfl h2)
      have hne : y₀ ≠ x := fun q ↦ hy₀ (q ▸ mem_seqLabels_of_mem_Γf List.mem_cons_self)
      have ds := d.subst (Function.update id y₀ y)
      rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y₀ y h1, substForm_update_eq id y₀ y h2',
        substRel_update_eq id y₀ y h3, substForm_update_eq id y₀ y h4,
        substRel_id, substForm_id, substRel_id, substForm_id] at ds
      exact (ds.perm .rfl (hp.symm.cons _) .rfl .rfl).mono (Nat.le_succ _))
    (fun e ↦ by cases e) hd

/-- Height-preserving invertibility of `\LDIAM_L` in `G3CP` for any source label `y`. -/
theorem Derives.inv_ldiaL {ι K : Type*} {S : Set (RuleKind ι)} {h x y} {i : ι}
    {A : BiModalFormula ι K} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr ((x, .ldia i A) :: Γf) Δr Δf) :
    Derives S h ((y, i, x) :: Γr) ((y, A) :: Γf) Δr Δf :=
  invLeft_gen (Γr₀ := [(y, i, x)]) (Γf₀ := [(y, A)]) (Δf₀ := [])
    (by simp) (by simp) (by simp) (by simp)
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _ y₀ _} e hp hy₀ d ↦ by
      cases e
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy₀
      have h2' := not_mem_formLabels_perm hp (not_mem_formLabels_tail .rfl h2)
      have hne : y₀ ≠ x := fun q ↦ hy₀ (q ▸ mem_seqLabels_of_mem_Γf List.mem_cons_self)
      have ds := d.subst (Function.update id y₀ y)
      rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y₀ y h1, substForm_update_eq id y₀ y h2',
        substRel_update_eq id y₀ y h3, substForm_update_eq id y₀ y h4,
        substRel_id, substForm_id, substRel_id, substForm_id] at ds
      exact (ds.perm .rfl (hp.symm.cons _) .rfl .rfl).mono (Nat.le_succ _)) hd

/-- First premise height-preserving invertibility of `∧_R` in `G3CP`. -/
theorem Derives.inv_andR₁ {ι K : Type*} {S : Set (RuleKind ι)} {h x} {A B : BiModalFormula ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr ((x, .and A B) :: Δf)) :
    Derives S h Γr Γf Δr ((x, A) :: Δf) :=
  invRight_gen (Γr₀ := []) (Γf₀ := []) (Δf₀ := [(x, A)])
    (by simp) (by simp) (by simp)
    (fun {_ _ _ _ _ _ _ _} e hp d1 _ ↦ by
      cases e; exact (d1.perm .rfl .rfl .rfl (hp.symm.cons _)).mono (Nat.le_succ _))
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun e ↦ by cases e) (fun e ↦ by cases e) hd

/-- Second premise height-preserving invertibility of `∧_R` in `G3CP`. -/
theorem Derives.inv_andR₂ {ι K : Type*} {S : Set (RuleKind ι)} {h x} {A B : BiModalFormula ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr ((x, .and A B) :: Δf)) :
    Derives S h Γr Γf Δr ((x, B) :: Δf) :=
  invRight_gen (Γr₀ := []) (Γf₀ := []) (Δf₀ := [(x, B)])
    (by simp) (by simp) (by simp)
    (fun {_ _ _ _ _ _ _ _} e hp _ d2 ↦ by
      cases e; exact (d2.perm .rfl .rfl .rfl (hp.symm.cons _)).mono (Nat.le_succ _))
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun e ↦ by cases e) (fun e ↦ by cases e) hd

/-- Height-preserving invertibility of `∨_R` in `G3CP`. -/
theorem Derives.inv_orR {ι K : Type*} {S : Set (RuleKind ι)} {h x} {A B : BiModalFormula ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr ((x, .or A B) :: Δf)) :
    Derives S h Γr Γf Δr ((x, A) :: (x, B) :: Δf) :=
  invRight_gen (Γr₀ := []) (Γf₀ := []) (Δf₀ := [(x, A), (x, B)])
    (by simp) (by simp) (by simp)
    (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _ _} e hp d ↦ by
      cases e; exact (d.perm .rfl .rfl .rfl ((hp.symm.cons _).cons _)).mono (Nat.le_succ _))
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) hd

/-- Height-preserving invertibility of `⇒_R` in `G3CP`. -/
theorem Derives.inv_impR {ι K : Type*} {S : Set (RuleKind ι)} {h x} {A B : BiModalFormula ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr ((x, .imp A B) :: Δf)) :
    Derives S h Γr ((x, A) :: Γf) Δr ((x, B) :: Δf) :=
  invRight_gen (Γr₀ := []) (Γf₀ := [(x, A)]) (Δf₀ := [(x, B)])
    (by simp) (by simp) (by simp)
    (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _ _} e hp d ↦ by
      cases e; exact (d.perm .rfl .rfl .rfl (hp.symm.cons _)).mono (Nat.le_succ _))
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) hd

/-- Height-preserving invertibility of `¬_R` in `G3CP`. -/
theorem Derives.inv_negR {ι K : Type*} {S : Set (RuleKind ι)} {h x} {A : BiModalFormula ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr ((x, .neg A) :: Δf)) :
    Derives S h Γr ((x, A) :: Γf) Δr Δf :=
  invRight_gen (Γr₀ := []) (Γf₀ := [(x, A)]) (Δf₀ := [])
    (by simp) (by simp) (by simp)
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _} e hp d ↦ by
      cases e; exact (d.perm .rfl .rfl .rfl hp.symm).mono (Nat.le_succ _))
    (fun e ↦ by cases e) (fun e ↦ by cases e) hd

/-- Height-preserving invertibility of `\RBOX_R` in `G3CP` for any target label `y`. -/
theorem Derives.inv_rboxR {ι K : Type*} {S : Set (RuleKind ι)} {h x y} {i : ι}
    {A : BiModalFormula ι K} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr ((x, .rbox i A) :: Δf)) :
    Derives S h ((x, i, y) :: Γr) Γf Δr ((y, A) :: Δf) :=
  invRight_gen (Γr₀ := [(x, i, y)]) (Γf₀ := []) (Δf₀ := [(y, A)])
    (by simp) (by simp) (by simp)
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _ y₀ _} e hp hy₀ d ↦ by
      cases e
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy₀
      have h4' := not_mem_formLabels_perm hp (not_mem_formLabels_tail .rfl h4)
      have hne : y₀ ≠ x := fun q ↦ hy₀ (q ▸ mem_seqLabels_of_mem_Δf List.mem_cons_self)
      have ds := d.subst (Function.update id y₀ y)
      rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y₀ y h1, substForm_update_eq id y₀ y h2,
        substRel_update_eq id y₀ y h3, substForm_update_eq id y₀ y h4',
        substRel_id, substForm_id, substRel_id, substForm_id] at ds
      exact (ds.perm .rfl .rfl .rfl (hp.symm.cons _)).mono (Nat.le_succ _))
    (fun e ↦ by cases e) hd

/-- Height-preserving invertibility of `\LBOX_R` in `G3CP` for any source label `y`. -/
theorem Derives.inv_lboxR {ι K : Type*} {S : Set (RuleKind ι)} {h x y} {i : ι}
    {A : BiModalFormula ι K} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr ((x, .lbox i A) :: Δf)) :
    Derives S h ((y, i, x) :: Γr) Γf Δr ((y, A) :: Δf) :=
  invRight_gen (Γr₀ := [(y, i, x)]) (Γf₀ := []) (Δf₀ := [(y, A)])
    (by simp) (by simp) (by simp)
    (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)
    (fun e ↦ by cases e)
    (fun {_ _ _ _ _ _ _ y₀ _} e hp hy₀ d ↦ by
      cases e
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy₀
      have h4' := not_mem_formLabels_perm hp (not_mem_formLabels_tail .rfl h4)
      have hne : y₀ ≠ x := fun q ↦ hy₀ (q ▸ mem_seqLabels_of_mem_Δf List.mem_cons_self)
      have ds := d.subst (Function.update id y₀ y)
      rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y₀ y h1, substForm_update_eq id y₀ y h2,
        substRel_update_eq id y₀ y h3, substForm_update_eq id y₀ y h4',
        substRel_id, substForm_id, substRel_id, substForm_id] at ds
      exact (ds.perm .rfl .rfl .rfl (hp.symm.cons _)).mono (Nat.le_succ _)) hd

end G3CP

end Papers.arxiv_2605_01843
