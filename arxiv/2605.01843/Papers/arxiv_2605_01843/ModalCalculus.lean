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

public import Papers.arxiv_2605_01843.ModalCutElim
public import Papers.arxiv_2605_01843.ModalBalanceCalculus
public import Papers.arxiv_2605_01843.ModalLiteralErrata

/-!
# Modal Derivations for Collusions and Balance Axioms

Formalization of the proof-theoretic derivations and balance-axiom equivalences from Section 5
(`\label{sec:modal}`, `arxiv.tex` lines 1846–2013) of Joinet and
Olarte, *Collusion Relations and their Applications to Balance Theory* (`arXiv:2605.01843`).
This module also re-exports cut admissibility (`ModalCutElim`), the geometric balance calculus
(`ModalBalanceCalculus`), and the literal Figure `\label{fig:K}` counterexamples
(`ModalLiteralErrata`).

## Main declarations

- `Papers.arxiv_2605_01843.G3CP.Derives.id`: identity expansion for arbitrary formulas in
  `G3CP_S`.
- `Papers.arxiv_2605_01843.axiomFour`, `Papers.arxiv_2605_01843.axiomB`,
  `Papers.arxiv_2605_01843.derives_axiomC`, `Papers.arxiv_2605_01843.derives_axiomFour`,
  `Papers.arxiv_2605_01843.derives_axiomB`, and non-derivability in `G3CP ∅`:
  `not_derives_empty_axiomC`, `not_derives_empty_axiomFour`, `not_derives_empty_axiomB`.
- `Papers.arxiv_2605_01843.axiomW`, `Papers.arxiv_2605_01843.axiomBal`,
  `Papers.arxiv_2605_01843.SignedFrame.frameSatisfiesRules_weakBalRules`,
  `Papers.arxiv_2605_01843.SignedFrame.frameSatisfiesRules_strongBalRules`,
  `Papers.arxiv_2605_01843.derives_axiomW`, `Papers.arxiv_2605_01843.derives_axiomBal`.

## Source correspondence

- `arxiv.tex`, Section 5 (`\label{sec:modal}`, lines 1846–2013):
  - Modal derivations of $\axC$, $4$, $B$ (`arxiv.tex:1846–1919`): `derives_axiomC`,
    `derives_axiomFour`, `derives_axiomB`, `not_derives_empty_axiomC`,
    `not_derives_empty_axiomFour`, `not_derives_empty_axiomB`.
  - Modal derivations of $\axW$ and strong balance (`arxiv.tex:1921–2013`): `axiomW`,
    `axiomBal`, `derives_axiomW`, `derives_axiomBal`.

## Formalization Notes

- `arxiv.tex:1926` prints `\dplus A\dplus A \imp \dplus A` for `\dplus\dplus A \imp \dplus A` in
  the first conjunct of $\axW$; `axiomW` uses the intended `\dplus\dplus A \imp \dplus A`.
- Literal Figure `\label{fig:K}` discrepancies (`arxiv.tex:1775–1796`) are formalized in
  `Papers.arxiv_2605_01843.ModalLiteralErrata`.
-/

@[expose] public section

namespace Papers.arxiv_2605_01843

open scoped SetRel

section IdentityExpansion

private lemma perm_cons_erase_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ l', l.Perm (a :: l') := by
  classical
  exact ⟨l.erase a, List.perm_cons_erase h⟩

private lemma perm_swap_two_cons_calc {α : Type*} {a b : α} {l l' : List α}
    (h : l.Perm (b :: l')) : (a :: l).Perm (b :: a :: l') :=
  (h.cons a).trans (List.Perm.swap b a l')

/-- Identity expansion: for an arbitrary formula `A`, any sequent containing `(x, A)` on both
sides is derivable in `G3CP_S`. -/
theorem G3CP.Derives.id {ι K : Type*} {S : Set (RuleKind ι)} :
    ∀ (A : BiModalFormula ι K) {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
      {x : ℕ}, (x, A) ∈ Γf → (x, A) ∈ Δf → ∃ h, G3CP.Derives S h Γr Γf Δr Δf
  | .var _, _, _, _, _, _, hL, hR => ⟨0, .idForm hL hR⟩
  | .bot, _, _, _, _, _, hL, _ => ⟨0, .botL hL⟩
  | .neg B, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem hL
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem hR
    obtain ⟨h, d⟩ := G3CP.Derives.id B (Γr := Γr) (Δr := Δr)
      (Γf := (x, B) :: lL) (Δf := (x, B) :: lR) List.mem_cons_self List.mem_cons_self
    exact ⟨h + 2, .negR hpR (.negL (perm_swap_two_cons_calc hpL) d)⟩
  | .and B C, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem hL
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem hR
    obtain ⟨hB, dB⟩ := G3CP.Derives.id B (Γr := Γr) (Δr := Δr)
      (Γf := (x, B) :: (x, C) :: lL) (Δf := (x, B) :: lR)
      List.mem_cons_self List.mem_cons_self
    obtain ⟨hC, dC⟩ := G3CP.Derives.id C (Γr := Γr) (Δr := Δr)
      (Γf := (x, B) :: (x, C) :: lL) (Δf := (x, C) :: lR)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    exact ⟨max hB hC + 2, .andR hpR
      (.andL hpL (dB.mono (le_max_left _ _)))
      (.andL hpL (dC.mono (le_max_right _ _)))⟩
  | .or B C, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem hL
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem hR
    obtain ⟨hB, dB⟩ := G3CP.Derives.id B (Γr := Γr) (Δr := Δr)
      (Γf := (x, B) :: lL) (Δf := (x, B) :: (x, C) :: lR)
      List.mem_cons_self List.mem_cons_self
    obtain ⟨hC, dC⟩ := G3CP.Derives.id C (Γr := Γr) (Δr := Δr)
      (Γf := (x, C) :: lL) (Δf := (x, B) :: (x, C) :: lR)
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨max hB hC + 2, .orL hpL
      (.orR hpR (dB.mono (le_max_left _ _)))
      (.orR hpR (dC.mono (le_max_right _ _)))⟩
  | .imp B C, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem hL
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem hR
    obtain ⟨hB, dB⟩ := G3CP.Derives.id B (Γr := Γr) (Δr := Δr)
      (Γf := (x, B) :: lL) (Δf := (x, B) :: (x, C) :: lR)
      List.mem_cons_self List.mem_cons_self
    obtain ⟨hC, dC⟩ := G3CP.Derives.id C (Γr := Γr) (Δr := Δr)
      (Γf := (x, C) :: (x, B) :: lL) (Δf := (x, C) :: lR)
      List.mem_cons_self List.mem_cons_self
    exact ⟨max hB hC + 2, .impR hpR (.impL (perm_swap_two_cons_calc hpL)
      (dB.mono (le_max_left _ _)) (dC.mono (le_max_right _ _)))⟩
  | .rbox i B, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem hR
    let y := freshLabel (seqLabels Γr Γf Δr Δf)
    obtain ⟨h, d⟩ := G3CP.Derives.id B (Γr := (x, i, y) :: Γr) (Δr := Δr)
      (Γf := (y, B) :: Γf) (Δf := (y, B) :: lR)
      List.mem_cons_self List.mem_cons_self
    exact ⟨h + 2, .rboxR hpR (freshLabel_not_mem _) (.rboxL List.mem_cons_self hL d)⟩
  | .rdia i B, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem hL
    let y := freshLabel (seqLabels Γr Γf Δr Δf)
    obtain ⟨h, d⟩ := G3CP.Derives.id B (Γr := (x, i, y) :: Γr) (Δr := Δr)
      (Γf := (y, B) :: lL) (Δf := (y, B) :: Δf)
      List.mem_cons_self List.mem_cons_self
    exact ⟨h + 2, .rdiaL hpL (freshLabel_not_mem _) (.rdiaR List.mem_cons_self hR d)⟩
  | .lbox i B, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem hR
    let y := freshLabel (seqLabels Γr Γf Δr Δf)
    obtain ⟨h, d⟩ := G3CP.Derives.id B (Γr := (y, i, x) :: Γr) (Δr := Δr)
      (Γf := (y, B) :: Γf) (Δf := (y, B) :: lR)
      List.mem_cons_self List.mem_cons_self
    exact ⟨h + 2, .lboxR hpR (freshLabel_not_mem _) (.lboxL List.mem_cons_self hL d)⟩
  | .ldia i B, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem hL
    let y := freshLabel (seqLabels Γr Γf Δr Δf)
    obtain ⟨h, d⟩ := G3CP.Derives.id B (Γr := (y, i, x) :: Γr) (Δr := Δr)
      (Γf := (y, B) :: lL) (Δf := (y, B) :: Δf)
      List.mem_cons_self List.mem_cons_self
    exact ⟨h + 2, .ldiaL hpL (freshLabel_not_mem _) (.ldiaR List.mem_cons_self hR d)⟩

end IdentityExpansion

section ExampleTwoDerivations

/-- Modal axiom $4$ for the forward box modality: $\RBOX A \Rightarrow \RBOX \RBOX A$. -/
def axiomFour {K : Type*} (A : BiModalFormula PUnit K) : BiModalFormula PUnit K :=
  A.rbox1.imp A.rbox1.rbox1

/-- Modal axiom $B$ for the forward modalities: $A \Rightarrow \RBOX \RDIAM A$. -/
def axiomB {K : Type*} (A : BiModalFormula PUnit K) : BiModalFormula PUnit K :=
  A.imp A.rdia1.rbox1

lemma axiomFour_def {K : Type*} (A : BiModalFormula PUnit K) :
    axiomFour A = A.rbox1.imp A.rbox1.rbox1 := rfl

lemma axiomB_def {K : Type*} (A : BiModalFormula PUnit K) :
    axiomB A = A.imp A.rdia1.rbox1 := rfl

/-- Syntactic derivation of `axiomC` in `G3CP_S` whenever `.collusive () ∈ S`. -/
theorem derives_axiomC {K : Type*} {S : Set (RuleKind PUnit)} (hc : RuleKind.collusive () ∈ S)
    (x : ℕ) (A : BiModalFormula PUnit K) :
    ∃ h, G3CP.Derives S h [] [] [] [(x, axiomC A)] := by
  rw [axiomC_def, BiModalFormula.rbox1_def, BiModalFormula.ldia1_def, BiModalFormula.rdia1_def]
  let y := freshLabel (seqLabels ([] : List (RelAtom PUnit))
    [(x, (A.rbox ()).ldia () |>.rdia ())] [] [(x, A.rbox ())])
  let z := freshLabel (seqLabels [(x, (), y)]
    [(x, (A.rbox ()).ldia () |>.rdia ())] [] [(y, A)])
  let x' := freshLabel (seqLabels [(x, (), z), (x, (), y)]
    [(z, (A.rbox ()).ldia ())] [] [(y, A)])
  obtain ⟨h0, d0⟩ := G3CP.Derives.id A (S := S)
    (Γr := [(x', (), y), (x', (), z), (x, (), z), (x, (), y)])
    (Γf := [(y, A), (x', A.rbox ())]) (Δr := []) (Δf := [(y, A)])
    List.mem_cons_self List.mem_cons_self
  refine ⟨h0 + 6, .impR .rfl (.rboxR .rfl (freshLabel_not_mem _)
    (.rdiaL .rfl (freshLabel_not_mem _) (.ldiaL .rfl (freshLabel_not_mem _)
      (.collusive hc
        (List.mem_cons_of_mem _ List.mem_cons_self)
        List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (.rboxL List.mem_cons_self List.mem_cons_self d0)))))⟩

/-- Syntactic derivation of `axiomFour` in `G3CP_S` whenever `.refl () ∈ S` and
`.collusive () ∈ S`. -/
theorem derives_axiomFour {K : Type*} {S : Set (RuleKind PUnit)}
    (hr : RuleKind.refl () ∈ S) (hc : RuleKind.collusive () ∈ S)
    (x : ℕ) (A : BiModalFormula PUnit K) :
    ∃ h, G3CP.Derives S h [] [] [] [(x, axiomFour A)] := by
  rw [axiomFour_def, BiModalFormula.rbox1_def]
  let y := freshLabel (seqLabels ([] : List (RelAtom PUnit))
    [(x, A.rbox ())] [] [(x, (A.rbox ()).rbox ())])
  let z := freshLabel (seqLabels [(x, (), y)] [(x, A.rbox ())] [] [(y, A.rbox ())])
  obtain ⟨h0, d0⟩ := G3CP.Derives.id A (S := S)
    (Γr := [(x, (), z), (y, (), y), (y, (), z), (x, (), y)])
    (Γf := [(z, A), (x, A.rbox ())]) (Δr := []) (Δf := [(z, A)])
    List.mem_cons_self List.mem_cons_self
  refine ⟨h0 + 6, .impR .rfl (.rboxR .rfl (freshLabel_not_mem _)
    (.rboxR .rfl (freshLabel_not_mem _) (.refl hr
      (.collusive hc
        List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (.rboxL List.mem_cons_self List.mem_cons_self d0)))))⟩

/-- Syntactic derivation of `axiomB` in `G3CP_S` whenever `.refl () ∈ S` and
`.collusive () ∈ S`. -/
theorem derives_axiomB {K : Type*} {S : Set (RuleKind PUnit)}
    (hr : RuleKind.refl () ∈ S) (hc : RuleKind.collusive () ∈ S)
    (x : ℕ) (A : BiModalFormula PUnit K) :
    ∃ h, G3CP.Derives S h [] [] [] [(x, axiomB A)] := by
  rw [axiomB_def, BiModalFormula.rdia1_def, BiModalFormula.rbox1_def]
  let y := freshLabel (seqLabels ([] : List (RelAtom PUnit))
    [(x, A)] [] [(x, (A.rdia ()).rbox ())])
  obtain ⟨h0, d0⟩ := G3CP.Derives.id A (S := S)
    (Γr := [(y, (), x), (y, (), y), (x, (), x), (x, (), y)])
    (Γf := [(x, A)]) (Δr := []) (Δf := [(x, A), (y, A.rdia ())])
    List.mem_cons_self List.mem_cons_self
  refine ⟨h0 + 6, .impR .rfl (.rboxR .rfl (freshLabel_not_mem _)
    (.refl hr (.refl hr (.collusive hc
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (.rdiaR List.mem_cons_self List.mem_cons_self d0)))))⟩

private lemma empty_frameSatisfiesRules {X : Type*} (R : PUnit → SetRel X X) :
    G3CP.FrameSatisfiesRules (∅ : Set (RuleKind PUnit)) R := by
  refine ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h,
    fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun _ _ h ↦ False.elim h,
    fun _ _ h ↦ False.elim h⟩

/-- `axiomC (.var k)` is not derivable in pure `G3CP ∅` without relational rules. -/
theorem not_derives_empty_axiomC {K : Type*} (k : K) (x h : ℕ) :
    ¬ G3CP.Derives (∅ : Set (RuleKind PUnit)) h [] [] [] [(x, axiomC (.var k))] := by
  intro hd
  let R : PUnit → SetRel (Fin 3) (Fin 3) := fun _ ↦ {(0, 1), (0, 2), (2, 1)}
  let V : K → Set (Fin 3) := fun _ ↦ {1}
  rcases G3CP.sound (empty_frameSatisfiesRules R) hd (fun _ ↦ (0 : Fin 3)) V
    (by simp) (by simp) with ⟨a, ma, _⟩ | ⟨p, mp, hs⟩
  · cases ma
  · simp only [List.mem_singleton] at mp; subst mp
    simp only [axiomC_def, BiModalFormula.satisfies_imp, BiModalFormula.satisfies_rdia1,
      BiModalFormula.satisfies_ldia1, BiModalFormula.satisfies_rbox1,
      BiModalFormula.satisfies_var] at hs
    have hpre : ∃ y : Fin 3, ((0 : Fin 3), y) ∈ R () ∧
        ∃ z : Fin 3, (z, y) ∈ R () ∧ ∀ w : Fin 3, (z, w) ∈ R () → w ∈ V k :=
      ⟨1, by simp [R], 2, by simp [R], fun w hw ↦ by
        simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hw
        rcases hw with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, rfl⟩
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · simp [V]⟩
    have hcontra := hs hpre 2 (by simp [R])
    simp [V] at hcontra

/-- `axiomFour (.var k)` is not derivable in pure `G3CP ∅` without relational rules. -/
theorem not_derives_empty_axiomFour {K : Type*} (k : K) (x h : ℕ) :
    ¬ G3CP.Derives (∅ : Set (RuleKind PUnit)) h [] [] [] [(x, axiomFour (.var k))] := by
  intro hd
  let R : PUnit → SetRel (Fin 3) (Fin 3) := fun _ ↦ {(0, 1), (1, 2)}
  let V : K → Set (Fin 3) := fun _ ↦ {1}
  rcases G3CP.sound (empty_frameSatisfiesRules R) hd (fun _ ↦ (0 : Fin 3)) V
    (by simp) (by simp) with ⟨a, ma, _⟩ | ⟨p, mp, hs⟩
  · cases ma
  · simp only [List.mem_singleton] at mp; subst mp
    simp only [axiomFour, BiModalFormula.satisfies_imp, BiModalFormula.satisfies_rbox1,
      BiModalFormula.satisfies_var] at hs
    have hpre : ∀ y : Fin 3, ((0 : Fin 3), y) ∈ R () → y ∈ V k := fun y hy ↦ by
      simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy
      rcases hy with ⟨_, rfl⟩ | ⟨h0, _⟩
      · simp [V]
      · cases h0
    have hcontra := hs hpre 1 (by simp [R]) 2 (by simp [R])
    simp [V] at hcontra

/-- `axiomB (.var k)` is not derivable in pure `G3CP ∅` without relational rules. -/
theorem not_derives_empty_axiomB {K : Type*} (k : K) (x h : ℕ) :
    ¬ G3CP.Derives (∅ : Set (RuleKind PUnit)) h [] [] [] [(x, axiomB (.var k))] := by
  intro hd
  let R : PUnit → SetRel (Fin 2) (Fin 2) := fun _ ↦ {(0, 1)}
  let V : K → Set (Fin 2) := fun _ ↦ {0}
  rcases G3CP.sound (empty_frameSatisfiesRules R) hd (fun _ ↦ (0 : Fin 2)) V
    (by simp) (by simp) with ⟨a, ma, _⟩ | ⟨p, mp, hs⟩
  · cases ma
  · simp only [List.mem_singleton] at mp; subst mp
    simp only [axiomB, BiModalFormula.satisfies_imp, BiModalFormula.satisfies_rbox1,
      BiModalFormula.satisfies_rdia1, BiModalFormula.satisfies_var] at hs
    obtain ⟨w, hw, hw0⟩ := hs (by simp [V]) 1 (by simp [R])
    simp only [R, Set.mem_singleton_iff, Prod.mk.injEq] at hw
    have hw1 : w = 0 := by simpa [V] using hw0
    subst hw1
    cases hw.1

end ExampleTwoDerivations

section BalanceAxiomDerivations

/-- Pedersen–Smets–Ågotnes weak balance modal axiom scheme:
`(\dplus\dplus A → \dplus A) ∧ ((\dplus\dminus A ∨ \dminus\dplus A) → \dminus A)`. -/
def axiomW {K : Type*} (A : BiModalFormula Graph.Sign K) : BiModalFormula Graph.Sign K :=
  (A.dplus.dplus.imp A.dplus).and ((A.dminus.dplus.or A.dplus.dminus).imp A.dminus)

/-- Pedersen–Smets–Ågotnes strong balance modal axiom scheme:
$((\dplus\dplus A \vee \dminus\dminus A) \Rightarrow \dplus A) \wedge
((\dplus\dminus A \vee \dminus\dplus A) \Rightarrow \dminus A)$. -/
def axiomBal {K : Type*} (A : BiModalFormula Graph.Sign K) : BiModalFormula Graph.Sign K :=
  ((A.dplus.dplus.or A.dminus.dminus).imp A.dplus).and
    ((A.dminus.dplus.or A.dplus.dminus).imp A.dminus)

lemma axiomW_def {K : Type*} (A : BiModalFormula Graph.Sign K) :
    axiomW A =
      (A.dplus.dplus.imp A.dplus).and ((A.dminus.dplus.or A.dplus.dminus).imp A.dminus) := rfl

lemma axiomBal_def {K : Type*} (A : BiModalFormula Graph.Sign K) :
    axiomBal A =
      ((A.dplus.dplus.or A.dminus.dminus).imp A.dplus).and
        ((A.dminus.dplus.or A.dplus.dminus).imp A.dminus) := rfl

/-- Any collectively connected symmetric signed frame with collusive `pos` satisfies
`G3Bal.weakBalRules`. -/
theorem SignedFrame.frameSatisfiesRules_weakBalRules {X : Type*} {F : SignedFrame X}
    (hsym : F.IsSymm) (hcc : F.IsCollConnected) (hcol : IsCollusive F.pos) :
    G3CP.FrameSatisfiesRules G3Bal.weakBalRules F.toSignRel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp [G3Bal.weakBalRules_def] at hi
  · intro i hi; simp [G3Bal.weakBalRules_def] at hi
  · intro i hi
    simp only [G3Bal.weakBalRules_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h | h | h | h | h <;> cases h
    exact hcol
  · intro i hi
    simp only [G3Bal.weakBalRules_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h | h | h | h | h <;> cases h
    exact F.pos_isRefl
  · intro i hi
    simp only [G3Bal.weakBalRules_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h | h | h | h | h <;> cases h
    · exact F.pos_isSymm
    · exact hsym
  · intro i j hij
    simp only [G3Bal.weakBalRules_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hij
    rcases hij with h | h | h | h | h | h <;> cases h
    exact F.disjoint_pos_neg
  · intro i j hij x y
    simp only [G3Bal.weakBalRules_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hij
    rcases hij with h | h | h | h | h | h <;> cases h
    exact hcc x y

/-- Any collectively connected symmetric signed frame with collusive `pos` and `neg` satisfies
`G3Bal.strongBalRules`. -/
theorem SignedFrame.frameSatisfiesRules_strongBalRules {X : Type*} {F : SignedFrame X}
    (hsym : F.IsSymm) (hcc : F.IsCollConnected)
    (hcolP : IsCollusive F.pos) (hcolN : IsCollusive F.neg) :
    G3CP.FrameSatisfiesRules G3Bal.strongBalRules F.toSignRel := by
  have base := F.frameSatisfiesRules_weakBalRules hsym hcc hcolP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Set.mem_insert_iff.mp hi with h | h
    · cases h
    · exact base.1 i h
  · intro i hi
    rcases Set.mem_insert_iff.mp hi with h | h
    · cases h
    · exact base.2.1 i h
  · intro i hi
    rcases Set.mem_insert_iff.mp hi with h | h
    · cases h; exact hcolN
    · exact base.2.2.1 i h
  · intro i hi
    rcases Set.mem_insert_iff.mp hi with h | h
    · cases h
    · exact base.2.2.2.1 i h
  · intro i hi
    rcases Set.mem_insert_iff.mp hi with h | h
    · cases h
    · exact base.2.2.2.2.1 i h
  · intro i j hij
    rcases Set.mem_insert_iff.mp hij with h | h
    · cases h
    · exact base.2.2.2.2.2.1 i j h
  · intro i j hij
    rcases Set.mem_insert_iff.mp hij with h | h
    · cases h
    · exact base.2.2.2.2.2.2 i j h

private lemma derives_dplus_dplus_imp {K : Type*} {S : Set (RuleKind Graph.Sign)}
    (hr : RuleKind.refl .pos ∈ S) (hs : RuleKind.symm .pos ∈ S)
    (hc : RuleKind.collusive .pos ∈ S)
    (x : ℕ) (A : BiModalFormula Graph.Sign K) :
    ∃ h, G3CP.Derives S h [] [(x, A.dplus.dplus)] [] [(x, A.dplus)] := by
  simp only [BiModalFormula.dplus_def]
  let y := freshLabel (seqLabels ([] : List (RelAtom Graph.Sign))
    [(x, (A.rdia .pos).rdia .pos)] [] [(x, A.rdia .pos)])
  let z := freshLabel (seqLabels [(x, .pos, y)] [(y, A.rdia .pos)] [] [(x, A.rdia .pos)])
  obtain ⟨h0, d0⟩ := G3CP.Derives.id A (S := S)
    (Γr := [(x, .pos, z), (y, .pos, y), (y, .pos, x), (y, .pos, z), (x, .pos, y)])
    (Γf := [(z, A)]) (Δr := []) (Δf := [(z, A), (x, A.rdia .pos)])
    List.mem_cons_self List.mem_cons_self
  refine ⟨h0 + 6, .rdiaL .rfl (freshLabel_not_mem _) (.rdiaL .rfl (freshLabel_not_mem _)
    (.symm hs (List.mem_cons_of_mem _ List.mem_cons_self) (.refl hr (.collusive hc
      List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (.rdiaR List.mem_cons_self List.mem_cons_self d0)))))⟩

private lemma derives_dplus_dminus_imp {K : Type*} {S : Set (RuleKind Graph.Sign)}
    (hr : RuleKind.refl .pos ∈ S) (hsP : RuleKind.symm .pos ∈ S)
    (hc : RuleKind.collusive .pos ∈ S)
    (hn : RuleKind.nover .pos .neg ∈ S) (hcc : RuleKind.cc .pos .neg ∈ S)
    (x : ℕ) (A : BiModalFormula Graph.Sign K) :
    ∃ h, G3CP.Derives S h [] [(x, A.dminus.dplus)] [] [(x, A.dminus)] := by
  simp only [BiModalFormula.dplus_def, BiModalFormula.dminus_def]
  let y := freshLabel (seqLabels ([] : List (RelAtom Graph.Sign))
    [(x, (A.rdia .neg).rdia .pos)] [] [(x, A.rdia .neg)])
  let z := freshLabel (seqLabels [(x, .pos, y)] [(y, A.rdia .neg)] [] [(x, A.rdia .neg)])
  obtain ⟨h0, d0⟩ := G3CP.Derives.id A (S := S)
    (Γr := [(x, .neg, z), (y, .neg, z), (x, .pos, y)])
    (Γf := [(z, A)]) (Δr := []) (Δf := [(z, A), (x, A.rdia .neg)])
    List.mem_cons_self List.mem_cons_self
  have dNeg : G3CP.Derives S (h0 + 1) [(x, .neg, z), (y, .neg, z), (x, .pos, y)]
      [(z, A)] [] [(x, A.rdia .neg)] :=
    .rdiaR List.mem_cons_self List.mem_cons_self d0
  have dPos : G3CP.Derives S 4 [(x, .pos, z), (y, .neg, z), (x, .pos, y)]
      [(z, A)] [] [(x, A.rdia .neg)] :=
    .symm hsP List.mem_cons_self
      (.symm hsP (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
        (.refl hr (.collusive hc
          List.mem_cons_self
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
          (.nover hn List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
  refine ⟨max (h0 + 1) 4 + 3, .rdiaL .rfl (freshLabel_not_mem _)
    (.rdiaL .rfl (freshLabel_not_mem _) (.cc hcc
      (dPos.mono (le_max_right _ _)) (dNeg.mono (le_max_left _ _))))⟩

private lemma derives_dminus_dplus_imp {K : Type*} {S : Set (RuleKind Graph.Sign)}
    (hr : RuleKind.refl .pos ∈ S) (hsP : RuleKind.symm .pos ∈ S)
    (hc : RuleKind.collusive .pos ∈ S)
    (hn : RuleKind.nover .pos .neg ∈ S) (hcc : RuleKind.cc .pos .neg ∈ S)
    (x : ℕ) (A : BiModalFormula Graph.Sign K) :
    ∃ h, G3CP.Derives S h [] [(x, A.dplus.dminus)] [] [(x, A.dminus)] := by
  simp only [BiModalFormula.dplus_def, BiModalFormula.dminus_def]
  let y := freshLabel (seqLabels ([] : List (RelAtom Graph.Sign))
    [(x, (A.rdia .pos).rdia .neg)] [] [(x, A.rdia .neg)])
  let z := freshLabel (seqLabels [(x, .neg, y)] [(y, A.rdia .pos)] [] [(x, A.rdia .neg)])
  obtain ⟨h0, d0⟩ := G3CP.Derives.id A (S := S)
    (Γr := [(x, .neg, z), (y, .pos, z), (x, .neg, y)])
    (Γf := [(z, A)]) (Δr := []) (Δf := [(z, A), (x, A.rdia .neg)])
    List.mem_cons_self List.mem_cons_self
  have dNeg : G3CP.Derives S (h0 + 1) [(x, .neg, z), (y, .pos, z), (x, .neg, y)]
      [(z, A)] [] [(x, A.rdia .neg)] :=
    .rdiaR List.mem_cons_self List.mem_cons_self d0
  have dPos : G3CP.Derives S 3 [(x, .pos, z), (y, .pos, z), (x, .neg, y)]
      [(z, A)] [] [(x, A.rdia .neg)] :=
    .symm hsP (List.mem_cons_of_mem _ List.mem_cons_self)
      (.refl hr (.collusive hc
        List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (.nover hn List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  refine ⟨max (h0 + 1) 3 + 3, .rdiaL .rfl (freshLabel_not_mem _)
    (.rdiaL .rfl (freshLabel_not_mem _) (.cc hcc
      (dPos.mono (le_max_right _ _)) (dNeg.mono (le_max_left _ _))))⟩

/-- Syntactic derivation of `axiomW` in `G3CP G3Bal.weakBalRules`. -/
theorem derives_axiomW {K : Type*} (x : ℕ) (A : BiModalFormula Graph.Sign K) :
    ∃ h, G3CP.Derives G3Bal.weakBalRules h [] [] [] [(x, axiomW A)] := by
  have hr : RuleKind.refl .pos ∈ G3Bal.weakBalRules := by simp [G3Bal.weakBalRules_def]
  have hsP : RuleKind.symm .pos ∈ G3Bal.weakBalRules := by simp [G3Bal.weakBalRules_def]
  have hc : RuleKind.collusive .pos ∈ G3Bal.weakBalRules := by simp [G3Bal.weakBalRules_def]
  have hn : RuleKind.nover .pos .neg ∈ G3Bal.weakBalRules := by simp [G3Bal.weakBalRules_def]
  have hcc : RuleKind.cc .pos .neg ∈ G3Bal.weakBalRules := by simp [G3Bal.weakBalRules_def]
  obtain ⟨h1, d1⟩ := derives_dplus_dplus_imp hr hsP hc x A
  obtain ⟨h2, d2⟩ := derives_dplus_dminus_imp hr hsP hc hn hcc x A
  obtain ⟨h3, d3⟩ := derives_dminus_dplus_imp hr hsP hc hn hcc x A
  let hm := max h1 (max h2 h3 + 1)
  refine ⟨hm + 2, .andR .rfl
    (.impR .rfl (d1.mono (le_max_left _ _)))
    (.impR .rfl ((G3CP.Derives.orL .rfl (d2.mono (le_max_left _ _))
      (d3.mono (le_max_right _ _))).mono (le_max_right _ _)))⟩

private lemma derives_dminus_dminus_imp {K : Type*} {S : Set (RuleKind Graph.Sign)}
    (hr : RuleKind.refl .pos ∈ S) (hsN : RuleKind.symm .neg ∈ S)
    (hcN : RuleKind.collusive .neg ∈ S) (hn : RuleKind.nover .pos .neg ∈ S)
    (hcc : RuleKind.cc .pos .neg ∈ S) (x : ℕ) (A : BiModalFormula Graph.Sign K) :
    ∃ h, G3CP.Derives S h [] [(x, A.dminus.dminus)] [] [(x, A.dplus)] := by
  simp only [BiModalFormula.dplus_def, BiModalFormula.dminus_def]
  let y := freshLabel (seqLabels ([] : List (RelAtom Graph.Sign))
    [(x, (A.rdia .neg).rdia .neg)] [] [(x, A.rdia .pos)])
  let z := freshLabel (seqLabels [(x, .neg, y)] [(y, A.rdia .neg)] [] [(x, A.rdia .pos)])
  obtain ⟨h0, d0⟩ := G3CP.Derives.id A (S := S)
    (Γr := [(x, .pos, z), (y, .neg, z), (x, .neg, y)])
    (Γf := [(z, A)]) (Δr := []) (Δf := [(z, A), (x, A.rdia .pos)])
    List.mem_cons_self List.mem_cons_self
  have dPos : G3CP.Derives S (h0 + 1) [(x, .pos, z), (y, .neg, z), (x, .neg, y)]
      [(z, A)] [] [(x, A.rdia .pos)] :=
    .rdiaR List.mem_cons_self List.mem_cons_self d0
  have dNeg : G3CP.Derives S 3 [(x, .neg, z), (y, .neg, z), (x, .neg, y)]
      [(z, A)] [] [(x, A.rdia .pos)] :=
    .symm hsN (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (.collusive hcN
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (List.mem_cons_of_mem _ List.mem_cons_self)
        List.mem_cons_self
        (.refl hr
          (.nover hn List.mem_cons_self
            (List.mem_cons_of_mem _ List.mem_cons_self))))
  refine ⟨max (h0 + 1) 3 + 3, .rdiaL .rfl (freshLabel_not_mem _)
    (.rdiaL .rfl (freshLabel_not_mem _) (.cc hcc
      (dPos.mono (le_max_left _ _)) (dNeg.mono (le_max_right _ _))))⟩

/-- Syntactic derivation of `axiomBal` in `G3CP G3Bal.strongBalRules`. -/
theorem derives_axiomBal {K : Type*} (x : ℕ) (A : BiModalFormula Graph.Sign K) :
    ∃ h, G3CP.Derives G3Bal.strongBalRules h [] [] [] [(x, axiomBal A)] := by
  have hr : RuleKind.refl .pos ∈ G3Bal.strongBalRules :=
    by simp [G3Bal.strongBalRules_def, G3Bal.weakBalRules_def]
  have hsP : RuleKind.symm .pos ∈ G3Bal.strongBalRules :=
    by simp [G3Bal.strongBalRules_def, G3Bal.weakBalRules_def]
  have hcP : RuleKind.collusive .pos ∈ G3Bal.strongBalRules :=
    by simp [G3Bal.strongBalRules_def, G3Bal.weakBalRules_def]
  have hsN : RuleKind.symm .neg ∈ G3Bal.strongBalRules :=
    by simp [G3Bal.strongBalRules_def, G3Bal.weakBalRules_def]
  have hcN : RuleKind.collusive .neg ∈ G3Bal.strongBalRules := by simp [G3Bal.strongBalRules_def]
  have hn : RuleKind.nover .pos .neg ∈ G3Bal.strongBalRules :=
    by simp [G3Bal.strongBalRules_def, G3Bal.weakBalRules_def]
  have hcc : RuleKind.cc .pos .neg ∈ G3Bal.strongBalRules :=
    by simp [G3Bal.strongBalRules_def, G3Bal.weakBalRules_def]
  obtain ⟨h1a, d1a⟩ := derives_dplus_dplus_imp hr hsP hcP x A
  obtain ⟨h1b, d1b⟩ := derives_dminus_dminus_imp hr hsN hcN hn hcc x A
  obtain ⟨h2, d2⟩ := derives_dplus_dminus_imp hr hsP hcP hn hcc x A
  obtain ⟨h3, d3⟩ := derives_dminus_dplus_imp hr hsP hcP hn hcc x A
  let hm := max (max h1a h1b + 1) (max h2 h3 + 1)
  refine ⟨hm + 2, .andR .rfl
    (.impR .rfl ((G3CP.Derives.orL .rfl (d1a.mono (le_max_left _ _))
      (d1b.mono (le_max_right _ _))).mono (le_max_left _ _)))
    (.impR .rfl ((G3CP.Derives.orL .rfl (d2.mono (le_max_left _ _))
      (d3.mono (le_max_right _ _))).mono (le_max_right _ _)))⟩

end BalanceAxiomDerivations

end Papers.arxiv_2605_01843
