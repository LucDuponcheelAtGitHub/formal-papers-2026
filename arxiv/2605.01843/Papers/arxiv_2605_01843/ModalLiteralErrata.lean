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

/-!
# Literal Figure G3K Counterexamples and Errata Witnesses

Formal verification of the three discrepancies in Figure `\label{fig:K}`
(`arxiv.tex`, lines 1775–1796) of Joinet and Olarte,
*Collusion Relations and their Applications to Balance Theory* (`arXiv:2605.01843`):

1. **Literal `\LBOX_L`** (`arxiv.tex:1780`) shifts `x : \LBOX A` to `y : \LBOX A` in the premise,
   making `[0R1, 1R2], [2 : \LBOX p_0] ⊢ [], [0 : p_0]` derivable despite failing on `Fin 3`.
2. **Non-fresh `\RDIAM_L` and `\LDIAM_L`** (`arxiv.tex:1796`) omit freshness of `y`, making
   `[], [0 : \RDIAM p_0] ⊢ [], [0 : p_0]` and `[], [0 : \LDIAM p_0] ⊢ [], [0 : p_0]` derivable
   despite failing on `Fin 2`.
3. **Non-retaining `\RDIAM_R` and `\LDIAM_R`** (`arxiv.tex:1775–1777, 1791–1793`) drop the
   principal formula from the premise, breaking cut-free completeness (and hence cut admissibility)
   on frame-valid sequents derivable both in canonical `G3CP` and in `LiteralG3K` with cut.

## Main declarations

- `Papers.arxiv_2605_01843.LiteralFlags`, `Papers.arxiv_2605_01843.figKFlags`,
  `Papers.arxiv_2605_01843.nonRetainingFlags`, `Papers.arxiv_2605_01843.LiteralG3K.Derives`,
  `Papers.arxiv_2605_01843.LiteralG3K.sound`.
- `Papers.arxiv_2605_01843.LiteralG3K.figK_lboxL_derivable`,
  `Papers.arxiv_2605_01843.LiteralG3K.figK_lboxL_invalid`.
- `Papers.arxiv_2605_01843.LiteralG3K.figK_rdiaL_derivable`,
  `Papers.arxiv_2605_01843.LiteralG3K.figK_ldiaL_derivable`,
  `Papers.arxiv_2605_01843.LiteralG3K.figK_diaL_invalid`.
- `Papers.arxiv_2605_01843.LiteralG3K.seqRdiaCounter_valid`,
  `Papers.arxiv_2605_01843.LiteralG3K.seqRdiaCounter_derives_G3CP`,
  `Papers.arxiv_2605_01843.LiteralG3K.seqRdiaCounter_derives_nonRetaining_withCut`,
  `Papers.arxiv_2605_01843.LiteralG3K.seqRdiaCounter_not_derives_nonRetaining_cutFree`.
- `Papers.arxiv_2605_01843.LiteralG3K.seqLdiaCounter_valid`,
  `Papers.arxiv_2605_01843.LiteralG3K.seqLdiaCounter_derives_G3CP`,
  `Papers.arxiv_2605_01843.LiteralG3K.seqLdiaCounter_derives_nonRetaining_withCut`,
  `Papers.arxiv_2605_01843.LiteralG3K.seqLdiaCounter_not_derives_nonRetaining_cutFree`.

## Source correspondence

- `arxiv.tex`, Figure `\label{fig:K}` (`lines 1775–1796`).

## Formalization Notes

All three items documented above correspond to literal rules printed in Figure `\label{fig:K}`
(`arxiv.tex:1775–1796`); canonical `G3CP` in `ModalCalculusCore` repairs all three.
-/

@[expose] public section

namespace Papers.arxiv_2605_01843

open scoped SetRel

/-- Feature flags distinguishing the literal printed modal rule variants (`figKFlags`),
isolated non-retaining diamond variants (`nonRetainingFlags`), and canonical `G3CP`. -/
structure LiteralFlags where
  /-- If `true`, `\LBOX_L` shifts `x : \LBOX A` to `y : \LBOX A` in the premise. -/
  shiftLbox : Bool
  /-- If `true`, `\RDIAM_L` and `\LDIAM_L` enforce freshness of `y`. -/
  freshDia : Bool
  /-- If `true`, `\RDIAM_R` and `\LDIAM_R` retain their principal formula in the premise. -/
  retainDiaR : Bool
  /-- If `true`, the explicit cut rule is included. -/
  withCut : Bool
  deriving DecidableEq

/-- Literal flags matching the printed shifted `\LBOX_L`, non-fresh `\RDIAM_L`/`\LDIAM_L`, and
non-retaining `\RDIAM_R`/`\LDIAM_R` rules without cut. -/
def figKFlags : LiteralFlags := ⟨true, false, false, false⟩

/-- Flags restoring canonical `\LBOX_L` and freshness on `\RDIAM_L`/`\LDIAM_L` while keeping
non-retaining `\RDIAM_R`/`\LDIAM_R`. -/
def nonRetainingFlags (withCut : Bool) : LiteralFlags := ⟨false, true, false, withCut⟩

private lemma seq_not_mem_parts_lit {ι K : Type*} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {y : ℕ} (hy : y ∉ seqLabels Γr Γf Δr Δf) :
    y ∉ relLabels Γr ∧ y ∉ formLabels Γf ∧ y ∉ relLabels Δr ∧ y ∉ formLabels Δf := by
  simp only [mem_seqLabels_iff, not_or] at hy
  exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2⟩

private lemma update_rel_mem_lit {ι X : Type*} (R : ι → SetRel X X) (ρ : ℕ → X)
    {y : ℕ} (w : X) {Γr : List (RelAtom ι)} (hy : y ∉ relLabels Γr) {a : RelAtom ι}
    (ha : a ∈ Γr) :
    (Function.update ρ y w a.1, Function.update ρ y w a.2.2) ∈ R a.2.1 ↔
      (ρ a.1, ρ a.2.2) ∈ R a.2.1 := by
  have h1 : a.1 ≠ y := fun h ↦ hy (mem_relLabels_iff.mpr ⟨a, ha, Or.inl h.symm⟩)
  have h2 : a.2.2 ≠ y := fun h ↦ hy (mem_relLabels_iff.mpr ⟨a, ha, Or.inr h.symm⟩)
  simp [Function.update_of_ne h1, Function.update_of_ne h2]

private lemma update_form_mem_lit {ι K X : Type*} (R : ι → SetRel X X) (V : K → Set X) (ρ : ℕ → X)
    {y : ℕ} (w : X) {Γf : List (LabForm ι K)} (hy : y ∉ formLabels Γf) {p : LabForm ι K}
    (hp : p ∈ Γf) :
    p.2.Satisfies R V (Function.update ρ y w p.1) ↔ p.2.Satisfies R V (ρ p.1) := by
  have h1 : p.1 ≠ y := fun h ↦ hy (mem_formLabels_iff.mpr ⟨p, hp, h.symm⟩)
  simp [Function.update_of_ne h1]

private lemma sound_shift_out_lit {ι K X : Type*} {R : ι → SetRel X X} {V : K → Set X}
    {ρ : ℕ → X} {y : ℕ} {w : X} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hy : y ∉ seqLabels Γr Γf Δr Δf)
    (res : (∃ a ∈ Δr, (Function.update ρ y w a.1, Function.update ρ y w a.2.2) ∈ R a.2.1) ∨
      (∃ p ∈ Δf, p.2.Satisfies R V (Function.update ρ y w p.1))) :
    (∃ a ∈ Δr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) ∨ (∃ p ∈ Δf, p.2.Satisfies R V (ρ p.1)) := by
  have ⟨_, _, h3, h4⟩ := seq_not_mem_parts_lit hy
  rcases res with ⟨a, ma, ha⟩ | ⟨p, mp, hp⟩
  · exact Or.inl ⟨a, ma, (update_rel_mem_lit R ρ w h3 ma).mp ha⟩
  · exact Or.inr ⟨p, mp, (update_form_mem_lit R V ρ w h4 mp).mp hp⟩

private lemma sound_boxR_aux_lit {ι K X : Type*} {R : ι → SetRel X X} {V : K → Set X}
    {ρ : ℕ → X} {y x : ℕ} {w : X} {Γr Δr : List (RelAtom ι)}
    {Γf Δf Δf' : List (LabForm ι K)} (a₀ : RelAtom ι) {B A : BiModalFormula ι K}
    (hp : Δf.Perm ((x, B) :: Δf')) (hy : y ∉ seqLabels Γr Γf Δr Δf)
    (ha₀sat : (Function.update ρ y w a₀.1, Function.update ρ y w a₀.2.2) ∈ R a₀.2.1)
    (ih : ∀ (ρ' : ℕ → X) (V : K → Set X),
      (∀ a ∈ a₀ :: Γr, (ρ' a.1, ρ' a.2.2) ∈ R a.2.1) →
      (∀ p ∈ Γf, p.2.Satisfies R V (ρ' p.1)) →
      (∃ a ∈ Δr, (ρ' a.1, ρ' a.2.2) ∈ R a.2.1) ∨
      (∃ p ∈ (y, A) :: Δf', p.2.Satisfies R V (ρ' p.1)))
    (hΓr : ∀ a ∈ Γr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) (hΓf : ∀ p ∈ Γf, p.2.Satisfies R V (ρ p.1))
    (hA : ¬ A.Satisfies R V w) :
    (∃ a ∈ Δr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) ∨ (∃ p ∈ Δf, p.2.Satisfies R V (ρ p.1)) := by
  have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts_lit hy
  let ρ' := Function.update ρ y w
  rcases ih ρ' V
    (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ ha₀sat)
      (fun h ↦ (update_rel_mem_lit R ρ w h1 h).mpr (hΓr a h)))
    (fun p mp ↦ (update_form_mem_lit R V ρ w h2 mp).mpr (hΓf p mp)) with ⟨a, ma, ha⟩ | ⟨p, mp, hs⟩
  · exact Or.inl ⟨a, ma, (update_rel_mem_lit R ρ w h3 ma).mp ha⟩
  · rcases List.mem_cons.mp mp with rfl | mp'
    · exact False.elim (hA (by simpa [ρ'] using hs))
    · have mpΔ := hp.mem_iff.mpr (.tail _ mp')
      exact Or.inr ⟨p, mpΔ, (update_form_mem_lit R V ρ w h4 mpΔ).mp hs⟩

private lemma singleton_perm_eq {α : Type*} {a b : α} {l : List α}
    (hp : [a].Perm (b :: l)) : a = b ∧ l = [] := by
  have hlen := hp.length_eq
  simp only [List.length_cons, List.length_nil, Nat.add_right_cancel_iff] at hlen
  have hl : l = [] := List.length_eq_zero_iff.mp hlen.symm
  subst hl
  have hm := hp.symm.mem_iff.mpr List.mem_cons_self
  simp only [List.mem_singleton] at hm
  exact ⟨hm, rfl⟩

namespace LiteralG3K

/-- Parameterized labeled sequent calculus modeling the literal rules of Figure `G3K` and isolated
rule variants. -/
inductive Derives (flags : LiteralFlags) {ι K : Type*} (S : Set (RuleKind ι)) :
    ℕ → List (RelAtom ι) → List (LabForm ι K) → List (RelAtom ι) → List (LabForm ι K) → Prop
  | idForm {h Γr Γf Δr Δf x k} :
      (x, .var k) ∈ Γf → (x, .var k) ∈ Δf → Derives flags S h Γr Γf Δr Δf
  | idRel {h Γr Γf Δr Δf x i y} :
      (x, i, y) ∈ Γr → (x, i, y) ∈ Δr → Derives flags S h Γr Γf Δr Δf
  | botL {h Γr Γf Δr Δf x} :
      (x, .bot) ∈ Γf → Derives flags S h Γr Γf Δr Δf
  | andL {h Γr Γf Γf' Δr Δf x A B} :
      Γf.Perm ((x, .and A B) :: Γf') →
      Derives flags S h Γr ((x, A) :: (x, B) :: Γf') Δr Δf →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | andR {h Γr Γf Δr Δf Δf' x A B} :
      Δf.Perm ((x, .and A B) :: Δf') →
      Derives flags S h Γr Γf Δr ((x, A) :: Δf') →
      Derives flags S h Γr Γf Δr ((x, B) :: Δf') →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | orL {h Γr Γf Γf' Δr Δf x A B} :
      Γf.Perm ((x, .or A B) :: Γf') →
      Derives flags S h Γr ((x, A) :: Γf') Δr Δf →
      Derives flags S h Γr ((x, B) :: Γf') Δr Δf →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | orR {h Γr Γf Δr Δf Δf' x A B} :
      Δf.Perm ((x, .or A B) :: Δf') →
      Derives flags S h Γr Γf Δr ((x, A) :: (x, B) :: Δf') →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | impL {h Γr Γf Γf' Δr Δf x A B} :
      Γf.Perm ((x, .imp A B) :: Γf') →
      Derives flags S h Γr Γf' Δr ((x, A) :: Δf) →
      Derives flags S h Γr ((x, B) :: Γf') Δr Δf →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | impR {h Γr Γf Δr Δf Δf' x A B} :
      Δf.Perm ((x, .imp A B) :: Δf') →
      Derives flags S h Γr ((x, A) :: Γf) Δr ((x, B) :: Δf') →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | negL {h Γr Γf Γf' Δr Δf x A} :
      Γf.Perm ((x, .neg A) :: Γf') →
      Derives flags S h Γr Γf' Δr ((x, A) :: Δf) →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | negR {h Γr Γf Δr Δf Δf' x A} :
      Δf.Perm ((x, .neg A) :: Δf') →
      Derives flags S h Γr ((x, A) :: Γf) Δr Δf' →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | rboxL {h Γr Γf Δr Δf x i y A} :
      (x, i, y) ∈ Γr → (x, .rbox i A) ∈ Γf →
      Derives flags S h Γr ((y, A) :: Γf) Δr Δf →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | rboxR {h Γr Γf Δr Δf Δf' x i y A} :
      Δf.Perm ((x, .rbox i A) :: Δf') → y ∉ seqLabels Γr Γf Δr Δf →
      Derives flags S h ((x, i, y) :: Γr) Γf Δr ((y, A) :: Δf') →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | rdiaL {h Γr Γf Γf' Δr Δf x i y A} :
      Γf.Perm ((x, .rdia i A) :: Γf') →
      (flags.freshDia = true → y ∉ seqLabels Γr Γf Δr Δf) →
      Derives flags S h ((x, i, y) :: Γr) ((y, A) :: Γf') Δr Δf →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | rdiaR {h Γr Γf Δr Δf Δf' x i y A} :
      (x, i, y) ∈ Γr → Δf.Perm ((x, .rdia i A) :: Δf') →
      Derives flags S h Γr Γf Δr
        (if flags.retainDiaR then (y, A) :: Δf else (y, A) :: Δf') →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | lboxL {h Γr Γf Γf' Δr Δf x i y A} :
      (y, i, x) ∈ Γr → Γf.Perm ((x, .lbox i A) :: Γf') →
      Derives flags S h Γr
        (if flags.shiftLbox then (y, A) :: (y, .lbox i A) :: Γf' else (y, A) :: Γf) Δr Δf →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | lboxR {h Γr Γf Δr Δf Δf' x i y A} :
      Δf.Perm ((x, .lbox i A) :: Δf') → y ∉ seqLabels Γr Γf Δr Δf →
      Derives flags S h ((y, i, x) :: Γr) Γf Δr ((y, A) :: Δf') →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | ldiaL {h Γr Γf Γf' Δr Δf x i y A} :
      Γf.Perm ((x, .ldia i A) :: Γf') →
      (flags.freshDia = true → y ∉ seqLabels Γr Γf Δr Δf) →
      Derives flags S h ((y, i, x) :: Γr) ((y, A) :: Γf') Δr Δf →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | ldiaR {h Γr Γf Δr Δf Δf' x i y A} :
      (y, i, x) ∈ Γr → Δf.Perm ((x, .ldia i A) :: Δf') →
      Derives flags S h Γr Γf Δr
        (if flags.retainDiaR then (y, A) :: Δf else (y, A) :: Δf') →
      Derives flags S (h + 1) Γr Γf Δr Δf
  | cut {h₁ h₂ Γr Γf Δr Δf x A} :
      flags.withCut = true →
      Derives flags S h₁ Γr Γf Δr ((x, A) :: Δf) →
      Derives flags S h₂ Γr ((x, A) :: Γf) Δr Δf →
      Derives flags S (max h₁ h₂ + 1) Γr Γf Δr Δf

/-- Soundness of `LiteralG3K.Derives flags ∅` whenever `shiftLbox = false` and `freshDia = true`,
for any choice of `retainDiaR` and `withCut`. -/
theorem sound {flags : LiteralFlags} (hs : flags.shiftLbox = false)
    (hf : flags.freshDia = true) {ι K X : Type*} {R : ι → SetRel X X}
    {h : ℕ} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives flags (∅ : Set (RuleKind ι)) h Γr Γf Δr Δf) :
    ∀ (ρ : ℕ → X) (V : K → Set X),
      (∀ a ∈ Γr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) →
      (∀ p ∈ Γf, p.2.Satisfies R V (ρ p.1)) →
      (∃ a ∈ Δr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) ∨ (∃ p ∈ Δf, p.2.Satisfies R V (ρ p.1)) := by
  classical
  match hd with
  | .idForm hL hR => intro ρ V _ hΓf; exact Or.inr ⟨_, hR, hΓf _ hL⟩
  | .idRel hL hR => intro ρ _ hΓr _; exact Or.inl ⟨_, hR, hΓr _ hL⟩
  | .botL hL => intro ρ V _ hΓf; exact False.elim (hΓf _ hL)
  | .andL hp d =>
    intro ρ V hΓr hΓf
    have hAB := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    refine sound hs hf d ρ V hΓr fun p mp ↦ ?_
    rcases List.mem_cons.mp mp with rfl | mp'
    · exact hAB.1
    · rcases List.mem_cons.mp mp' with rfl | mp''
      · exact hAB.2
      · exact hΓf _ (hp.mem_iff.mpr (.tail _ mp''))
  | .andR hp d1 d2 =>
    intro ρ V hΓr hΓf
    rcases sound hs hf d1 ρ V hΓr hΓf with hΔr | ⟨p, mp, h1⟩
    · exact Or.inl hΔr
    · rcases List.mem_cons.mp mp with rfl | mp'
      · rcases sound hs hf d2 ρ V hΓr hΓf with hΔr | ⟨q, mq, h2⟩
        · exact Or.inl hΔr
        · exact (List.mem_cons.mp mq).elim
            (fun h ↦ by subst h; exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, ⟨h1, h2⟩⟩)
            (fun h ↦ Or.inr ⟨_, hp.mem_iff.mpr (.tail _ h), h2⟩)
      · exact Or.inr ⟨_, hp.mem_iff.mpr (.tail _ mp'), h1⟩
  | .orL hp d1 d2 =>
    intro ρ V hΓr hΓf
    rcases hΓf _ (hp.mem_iff.mpr List.mem_cons_self) with hA | hB
    · exact sound hs hf d1 ρ V hΓr fun p mp ↦
        (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hA) (fun h ↦ hΓf _ (hp.mem_iff.mpr (.tail _ h)))
    · exact sound hs hf d2 ρ V hΓr fun p mp ↦
        (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hB) (fun h ↦ hΓf _ (hp.mem_iff.mpr (.tail _ h)))
  | .orR hp d =>
    intro ρ V hΓr hΓf
    rcases sound hs hf d ρ V hΓr hΓf with hΔr | ⟨p, mp, hs'⟩
    · exact Or.inl hΔr
    · rcases List.mem_cons.mp mp with rfl | mp'
      · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, Or.inl hs'⟩
      · rcases List.mem_cons.mp mp' with rfl | mp''
        · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, Or.inr hs'⟩
        · exact Or.inr ⟨_, hp.mem_iff.mpr (.tail _ mp''), hs'⟩
  | .impL (x := x) (A := A) hp d1 d2 =>
    intro ρ V hΓr hΓf
    have hAB := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    by_cases hA : A.Satisfies R V (ρ x)
    · exact sound hs hf d2 ρ V hΓr fun p mp ↦ (List.mem_cons.mp mp).elim
        (fun h ↦ h ▸ hAB hA) (fun h ↦ hΓf _ (hp.mem_iff.mpr (.tail _ h)))
    · rcases sound hs hf d1 ρ V hΓr (fun p mp ↦ hΓf _ (hp.mem_iff.mpr (.tail _ mp))) with
        hΔr | ⟨p, mp, hs'⟩
      · exact Or.inl hΔr
      · exact (List.mem_cons.mp mp).elim (fun h ↦ by subst h; exact False.elim (hA hs'))
          (fun h ↦ Or.inr ⟨_, h, hs'⟩)
  | .impR (x := x) (A := A) hp d =>
    intro ρ V hΓr hΓf
    by_cases hA : A.Satisfies R V (ρ x)
    · rcases sound hs hf d ρ V hΓr (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hA) (hΓf p))
        with hΔr | ⟨p, mp, hs'⟩
      · exact Or.inl hΔr
      · exact (List.mem_cons.mp mp).elim
          (fun h ↦ by subst h; exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, fun _ ↦ hs'⟩)
          (fun h ↦ Or.inr ⟨_, hp.mem_iff.mpr (.tail _ h), hs'⟩)
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, fun h ↦ False.elim (hA h)⟩
  | .negL hp d =>
    intro ρ V hΓr hΓf
    have hnA := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    rcases sound hs hf d ρ V hΓr (fun p mp ↦ hΓf _ (hp.mem_iff.mpr (.tail _ mp))) with
      hΔr | ⟨p, mp, hs'⟩
    · exact Or.inl hΔr
    · exact (List.mem_cons.mp mp).elim (fun h ↦ by subst h; exact False.elim (hnA hs'))
        (fun h ↦ Or.inr ⟨_, h, hs'⟩)
  | .negR (x := x) (A := A) hp d =>
    intro ρ V hΓr hΓf
    by_cases hA : A.Satisfies R V (ρ x)
    · rcases sound hs hf d ρ V hΓr (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hA) (hΓf p))
        with hΔr | ⟨p, mp, hs'⟩
      · exact Or.inl hΔr
      · exact Or.inr ⟨_, hp.mem_iff.mpr (.tail _ mp), hs'⟩
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, hA⟩
  | .rboxL hr hp d =>
    intro ρ V hΓr hΓf
    exact sound hs hf d ρ V hΓr fun p mp ↦
      (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hΓf _ hp _ (hΓr _ hr)) (hΓf p)
  | .rboxR (x := x) (i := i) (y := y) (A := A) hp hy d =>
    intro ρ V hΓr hΓf
    by_cases hbox : ∀ w : X, (ρ x, w) ∈ R i → A.Satisfies R V w
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, hbox⟩
    · push Not at hbox; obtain ⟨w, hxw, hnA⟩ := hbox
      have hne : y ≠ x :=
        fun h ↦ hy (h ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      exact sound_boxR_aux_lit (x, i, y) hp hy (by simp [Function.update_of_ne hne.symm, hxw])
        (fun ρ' V' ↦ sound hs hf d ρ' V') hΓr hΓf hnA
  | .rdiaL (x := x) (y := y) hp hy d =>
    intro ρ V hΓr hΓf
    have hy' := hy hf
    obtain ⟨w, hxw, hA⟩ := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    have hne : y ≠ x :=
      fun h ↦ hy' (h ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
    have ⟨h1, h2, _, _⟩ := seq_not_mem_parts_lit hy'
    let ρ' := Function.update ρ y w
    refine sound_shift_out_lit hy' (sound hs hf d ρ' V
      (fun a ha ↦ (List.mem_cons.mp ha).elim
        (fun h ↦ by subst h; simp [ρ', Function.update_of_ne hne.symm, hxw])
        (fun h ↦ (update_rel_mem_lit R ρ w h1 h).mpr (hΓr a h)))
      (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ by subst h; simpa [ρ'] using hA)
        (fun h ↦ (update_form_mem_lit R V ρ w h2 (hp.mem_iff.mpr (.tail _ h))).mpr
          (hΓf p (hp.mem_iff.mpr (.tail _ h))))))
  | .rdiaR hr hp d =>
    intro ρ V hΓr hΓf
    rcases sound hs hf d ρ V hΓr hΓf with hΔr | ⟨p, mp, hs'⟩
    · exact Or.inl hΔr
    · cases hret : flags.retainDiaR with
      | true =>
        simp only [hret, ↓reduceIte] at mp
        exact (List.mem_cons.mp mp).elim
          (fun h ↦ by
            subst h; exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, ⟨_, hΓr _ hr, hs'⟩⟩)
          (fun h ↦ Or.inr ⟨_, h, hs'⟩)
      | false =>
        simp only [hret, Bool.false_eq_true, ↓reduceIte] at mp
        exact (List.mem_cons.mp mp).elim
          (fun h ↦ by
            subst h; exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, ⟨_, hΓr _ hr, hs'⟩⟩)
          (fun h ↦ Or.inr ⟨_, hp.mem_iff.mpr (.tail _ h), hs'⟩)
  | .lboxL hr hp d =>
    intro ρ V hΓr hΓf
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at d
    exact sound hs hf d ρ V hΓr fun p mp ↦
      (List.mem_cons.mp mp).elim
        (fun h ↦ h ▸ hΓf _ (hp.mem_iff.mpr List.mem_cons_self) _ (hΓr _ hr)) (hΓf p)
  | .lboxR (x := x) (i := i) (y := y) (A := A) hp hy d =>
    intro ρ V hΓr hΓf
    by_cases hbox : ∀ w : X, (w, ρ x) ∈ R i → A.Satisfies R V w
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, hbox⟩
    · push Not at hbox; obtain ⟨w, hwx, hnA⟩ := hbox
      have hne : y ≠ x :=
        fun h ↦ hy (h ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      exact sound_boxR_aux_lit (y, i, x) hp hy (by simp [Function.update_of_ne hne.symm, hwx])
        (fun ρ' V' ↦ sound hs hf d ρ' V') hΓr hΓf hnA
  | .ldiaL (x := x) (y := y) hp hy d =>
    intro ρ V hΓr hΓf
    have hy' := hy hf
    obtain ⟨w, hwx, hA⟩ := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    have hne : y ≠ x :=
      fun h ↦ hy' (h ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
    have ⟨h1, h2, _, _⟩ := seq_not_mem_parts_lit hy'
    let ρ' := Function.update ρ y w
    refine sound_shift_out_lit hy' (sound hs hf d ρ' V
      (fun a ha ↦ (List.mem_cons.mp ha).elim
        (fun h ↦ by subst h; simp [ρ', Function.update_of_ne hne.symm, hwx])
        (fun h ↦ (update_rel_mem_lit R ρ w h1 h).mpr (hΓr a h)))
      (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ by subst h; simpa [ρ'] using hA)
        (fun h ↦ (update_form_mem_lit R V ρ w h2 (hp.mem_iff.mpr (.tail _ h))).mpr
          (hΓf p (hp.mem_iff.mpr (.tail _ h))))))
  | .ldiaR hr hp d =>
    intro ρ V hΓr hΓf
    rcases sound hs hf d ρ V hΓr hΓf with hΔr | ⟨p, mp, hs'⟩
    · exact Or.inl hΔr
    · cases hret : flags.retainDiaR with
      | true =>
        simp only [hret, ↓reduceIte] at mp
        exact (List.mem_cons.mp mp).elim
          (fun h ↦ by
            subst h; exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, ⟨_, hΓr _ hr, hs'⟩⟩)
          (fun h ↦ Or.inr ⟨_, h, hs'⟩)
      | false =>
        simp only [hret, Bool.false_eq_true, ↓reduceIte] at mp
        exact (List.mem_cons.mp mp).elim
          (fun h ↦ by
            subst h; exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, ⟨_, hΓr _ hr, hs'⟩⟩)
          (fun h ↦ Or.inr ⟨_, hp.mem_iff.mpr (.tail _ h), hs'⟩)
  | .cut (x := x) (A := A) _ d1 d2 =>
    intro ρ V hΓr hΓf
    by_cases hA : A.Satisfies R V (ρ x)
    · exact sound hs hf d2 ρ V hΓr fun p mp ↦
        (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hA) (hΓf p)
    · rcases sound hs hf d1 ρ V hΓr hΓf with hΔr | ⟨p, mp, hs'⟩
      · exact Or.inl hΔr
      · exact (List.mem_cons.mp mp).elim
          (fun h ↦ by subst h; exact False.elim (hA hs'))
          (fun h ↦ Or.inr ⟨_, h, hs'⟩)

/-- Under shifted `\LBOX_L` (`figKFlags`), `[0R1, 1R2], [2 : \LBOX p_0] ⊢ [], [0 : p_0]` is
derivable. -/
theorem figK_lboxL_derivable :
    Derives figKFlags (∅ : Set (RuleKind PUnit)) 2
      [(0, (), 1), (1, (), 2)] [(2, BiModalFormula.lbox1 (.var ()))] [] [(0, .var ())] :=
  .lboxL (List.mem_cons_of_mem _ List.mem_cons_self) .rfl
    (.lboxL List.mem_cons_self (List.Perm.swap _ _ _)
      (.idForm List.mem_cons_self List.mem_cons_self))

/-- Countermodel on `Fin 3`: `[0R1, 1R2], [2 : \LBOX p_0] ⊢ [], [0 : p_0]` is semantically
invalid. -/
theorem figK_lboxL_invalid :
    ¬ ∀ (R : PUnit → SetRel (Fin 3) (Fin 3)) (V : Unit → Set (Fin 3)) (ρ : ℕ → Fin 3),
      (∀ a ∈ ([(0, (), 1), (1, (), 2)] : List (RelAtom PUnit)),
        (ρ a.1, ρ a.2.2) ∈ R a.2.1) →
      (∀ p ∈ ([(2, BiModalFormula.lbox1 (.var ()))] : List (LabForm PUnit Unit)),
        p.2.Satisfies R V (ρ p.1)) →
      (∃ p ∈ ([(0, BiModalFormula.var ())] : List (LabForm PUnit Unit)),
        p.2.Satisfies R V (ρ p.1)) := by
  intro h
  let R : PUnit → SetRel (Fin 3) (Fin 3) := fun _ ↦ {(0, 1), (1, 2)}
  let V : Unit → Set (Fin 3) := fun _ ↦ {1}
  let ρ : ℕ → Fin 3 := fun n ↦ ⟨n % 3, Nat.mod_lt n (by decide)⟩
  have h1 : ∀ a ∈ ([(0, (), 1), (1, (), 2)] : List (RelAtom PUnit)),
      (ρ a.1, ρ a.2.2) ∈ R a.2.1 := by
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · simp [R, ρ]
    · simp only [List.mem_singleton] at ha'; subst ha'; simp [R, ρ]
  have h2 : ∀ p ∈ ([(2, BiModalFormula.lbox1 (.var ()))] : List (LabForm PUnit Unit)),
      p.2.Satisfies R V (ρ p.1) := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp
    intro w hw
    simp only [R, ρ, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hw
    rcases hw with ⟨_, hw1⟩ | ⟨hw0, _⟩
    · exact absurd hw1 (by decide)
    · simpa [V] using hw0
  obtain ⟨p, mp, hs⟩ := h R V ρ h1 h2
  simp only [List.mem_singleton] at mp; subst mp
  simp [V, ρ] at hs

/-- Omitting freshness on `\RDIAM_L` (`figKFlags`) makes `[], [0 : \RDIAM p_0] ⊢ [], [0 : p_0]`
derivable. -/
theorem figK_rdiaL_derivable :
    Derives figKFlags (∅ : Set (RuleKind PUnit)) 1
      [] [(0, BiModalFormula.rdia1 (.var ()))] [] [(0, .var ())] :=
  .rdiaL .rfl (by simp [figKFlags]) (.idForm List.mem_cons_self List.mem_cons_self)

/-- Omitting freshness on `\LDIAM_L` (`figKFlags`) makes `[], [0 : \LDIAM p_0] ⊢ [], [0 : p_0]`
derivable. -/
theorem figK_ldiaL_derivable :
    Derives figKFlags (∅ : Set (RuleKind PUnit)) 1
      [] [(0, BiModalFormula.ldia1 (.var ()))] [] [(0, .var ())] :=
  .ldiaL .rfl (by simp [figKFlags]) (.idForm List.mem_cons_self List.mem_cons_self)

/-- Countermodel on `Fin 2`: both `[0 : \RDIAM p_0] ⊢ [0 : p_0]` and
`[0 : \LDIAM p_0] ⊢ [0 : p_0]` are semantically invalid. -/
theorem figK_diaL_invalid :
    (¬ ∀ (R : PUnit → SetRel (Fin 2) (Fin 2)) (V : Unit → Set (Fin 2)) (ρ : ℕ → Fin 2),
      (∀ p ∈ ([(0, BiModalFormula.rdia1 (.var ()))] : List (LabForm PUnit Unit)),
        p.2.Satisfies R V (ρ p.1)) →
      (∃ p ∈ ([(0, BiModalFormula.var ())] : List (LabForm PUnit Unit)),
        p.2.Satisfies R V (ρ p.1))) ∧
    (¬ ∀ (R : PUnit → SetRel (Fin 2) (Fin 2)) (V : Unit → Set (Fin 2)) (ρ : ℕ → Fin 2),
      (∀ p ∈ ([(0, BiModalFormula.ldia1 (.var ()))] : List (LabForm PUnit Unit)),
        p.2.Satisfies R V (ρ p.1)) →
      (∃ p ∈ ([(0, BiModalFormula.var ())] : List (LabForm PUnit Unit)),
        p.2.Satisfies R V (ρ p.1))) := by
  let R : PUnit → SetRel (Fin 2) (Fin 2) := fun _ ↦ {(0, 1), (1, 0)}
  let V : Unit → Set (Fin 2) := fun _ ↦ {1}
  let ρ : ℕ → Fin 2 := fun n ↦ ⟨n % 2, Nat.mod_lt n (by decide)⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨p, mp, hs⟩ := h R V ρ fun p mp ↦ by
      simp only [List.mem_singleton] at mp; subst mp
      exact ⟨1, by simp [R, ρ], by simp [V]⟩
    simp only [List.mem_singleton] at mp; subst mp; simp [V, ρ] at hs
  · obtain ⟨p, mp, hs⟩ := h R V ρ fun p mp ↦ by
      simp only [List.mem_singleton] at mp; subst mp
      exact ⟨1, by simp [R, ρ], by simp [V]⟩
    simp only [List.mem_singleton] at mp; subst mp; simp [V, ρ] at hs

/-- Witness formula for non-retaining `\RDIAM_R`: `\RDIAM (\RDIAM p_0 ∨ ¬ p_0)`. -/
def rdiaWitnessFormula : BiModalFormula PUnit Unit :=
  BiModalFormula.rdia1 ((BiModalFormula.rdia1 (.var ())).or (.neg (.var ())))

/-- Witness formula for non-retaining `\LDIAM_R`: `\LDIAM (\LDIAM p_0 ∨ ¬ p_0)`. -/
def ldiaWitnessFormula : BiModalFormula PUnit Unit :=
  BiModalFormula.ldia1 ((BiModalFormula.ldia1 (.var ())).or (.neg (.var ())))

/-- Frame validity of `[0R1, 0R2, 1R2] ⊢ [0 : \RDIAM (\RDIAM p_0 ∨ ¬ p_0)]` in every frame. -/
theorem seqRdiaCounter_valid {X : Type*} (R : PUnit → SetRel X X) (V : Unit → Set X) (ρ : ℕ → X)
    (hΓr : ∀ a ∈ ([(0, (), 1), (0, (), 2), (1, (), 2)] : List (RelAtom PUnit)),
      (ρ a.1, ρ a.2.2) ∈ R a.2.1) :
    rdiaWitnessFormula.Satisfies R V (ρ 0) := by
  have h01 : (ρ 0, ρ 1) ∈ R () := hΓr (0, (), 1) (by simp)
  have h02 : (ρ 0, ρ 2) ∈ R () := hΓr (0, (), 2) (by simp)
  have h12 : (ρ 1, ρ 2) ∈ R () := hΓr (1, (), 2) (by simp)
  by_cases hp : ρ 2 ∈ V ()
  · exact ⟨ρ 1, h01, Or.inl ⟨ρ 2, h12, hp⟩⟩
  · exact ⟨ρ 2, h02, Or.inr hp⟩

/-- Derivability of `[0R1, 0R2, 1R2] ⊢ [0 : rdiaWitnessFormula]` in canonical `G3CP ∅` using
retaining `\RDIAM_R`. -/
theorem seqRdiaCounter_derives_G3CP :
    ∃ h, G3CP.Derives (∅ : Set (RuleKind PUnit)) h
      [(0, (), 1), (0, (), 2), (1, (), 2)] [] [] [(0, rdiaWitnessFormula)] := by
  refine ⟨7, .rdiaR (y := 1) List.mem_cons_self List.mem_cons_self
    (.rdiaR (y := 2) (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (.orR .rfl (.negR (List.Perm.swap _ _ _)
        (.orR (List.Perm.swap _ _ _)
          (.rdiaR (y := 2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            List.mem_cons_self
            (.idForm List.mem_cons_self List.mem_cons_self))))))⟩

/-- Derivability of `[0R1, 0R2, 1R2] ⊢ [0 : rdiaWitnessFormula]` in `nonRetainingFlags true` via
cut on `(2, .var ())`. -/
theorem seqRdiaCounter_derives_nonRetaining_withCut :
    ∃ h, Derives (nonRetainingFlags true) (∅ : Set (RuleKind PUnit)) h
      [(0, (), 1), (0, (), 2), (1, (), 2)] [] [] [(0, rdiaWitnessFormula)] := by
  have dL : Derives (nonRetainingFlags true) (∅ : Set (RuleKind PUnit)) 3
      [(0, (), 1), (0, (), 2), (1, (), 2)] [] [] [(2, .var ()), (0, rdiaWitnessFormula)] :=
    .rdiaR (y := 2) (List.mem_cons_of_mem _ List.mem_cons_self) (List.Perm.swap _ _ _)
      (.orR .rfl (.negR (List.Perm.swap _ _ _)
        (.idForm List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))))
  have dR : Derives (nonRetainingFlags true) (∅ : Set (RuleKind PUnit)) 3
      [(0, (), 1), (0, (), 2), (1, (), 2)] [(2, .var ())] [] [(0, rdiaWitnessFormula)] :=
    .rdiaR (y := 1) List.mem_cons_self .rfl
      (.orR .rfl (.rdiaR (y := 2)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) .rfl
        (.idForm List.mem_cons_self List.mem_cons_self)))
  exact ⟨_, .cut rfl dL dR⟩

/-- Failure of cut-free completeness under non-retaining `\RDIAM_R`:
`[0R1, 0R2, 1R2] ⊢ [0 : rdiaWitnessFormula]` is not derivable in cut-free
`nonRetainingFlags false`. -/
theorem seqRdiaCounter_not_derives_nonRetaining_cutFree :
    ∀ h, ¬ Derives (nonRetainingFlags false) (∅ : Set (RuleKind PUnit)) h
      [(0, (), 1), (0, (), 2), (1, (), 2)] [] [] [(0, rdiaWitnessFormula)] := by
  intro h hd
  match hd with
  | .idForm hl _ => cases hl
  | .idRel _ hr => cases hr
  | .botL hl => cases hl
  | .andL hp _ | .orL hp _ _ | .impL hp _ _ | .negL hp _ | .rdiaL hp _ _ | .ldiaL hp _ _
  | .lboxL _ hp _ =>
    exact absurd (hp.mem_iff.mpr List.mem_cons_self) (by simp)
  | .rboxL _ hf _ => cases hf
  | .andR hp _ _ | .orR hp _ | .impR hp _ | .negR hp _ | .rboxR hp _ _ | .lboxR hp _ _
  | .ldiaR _ hp _ =>
    have ⟨heq, _⟩ := singleton_perm_eq hp
    simp only [rdiaWitnessFormula, BiModalFormula.rdia1_def] at heq
    cases heq
  | .cut hc _ _ => simp [nonRetainingFlags] at hc
  | .rdiaR (x := x) (i := i) (y := y) (A := A) (Δf' := Δf') hr hp d =>
    obtain ⟨heq, rfl⟩ := singleton_perm_eq hp
    obtain ⟨rfl, eA⟩ := Prod.mk.inj heq
    cases i
    simp only [rdiaWitnessFormula, BiModalFormula.rdia1_def, BiModalFormula.rdia.injEq,
      true_and] at eA
    subst eA
    simp only [nonRetainingFlags, Bool.false_eq_true, ↓reduceIte] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
    let R : PUnit → SetRel (Fin 3) (Fin 3) := fun _ ↦ {(0, 1), (0, 2), (1, 2)}
    let ρ : ℕ → Fin 3 := fun n ↦ ⟨n % 3, Nat.mod_lt n (by decide)⟩
    have hΓr : ∀ a ∈ ([(0, (), 1), (0, (), 2), (1, (), 2)] : List (RelAtom PUnit)),
        (ρ a.1, ρ a.2.2) ∈ R a.2.1 := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp [R, ρ]
      · rcases List.mem_cons.mp ha' with rfl | ha''
        · simp [R, ρ]
        · simp only [List.mem_singleton] at ha''; subst ha''; simp [R, ρ]
    rcases hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨h0, _, _⟩
    · rcases sound rfl rfl d ρ (fun _ ↦ {1}) hΓr (fun _ mp ↦ by cases mp) with
        ⟨_, ma, _⟩ | ⟨p, mp, hs'⟩
      · cases ma
      · simp only [List.mem_singleton] at mp; subst mp
        rcases hs' with ⟨w, hw, hw1⟩ | h1
        · simp only [R, ρ, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hw
          rcases hw with ⟨h10, _⟩ | ⟨h10, _⟩ | ⟨_, rfl⟩
          · exact absurd h10 (by decide)
          · exact absurd h10 (by decide)
          · simp only [BiModalFormula.satisfies_var, Set.mem_singleton_iff] at hw1
            exact absurd hw1 (by decide)
        · exact absurd (by simp [ρ] : ρ 1 ∈ ({1} : Set (Fin 3))) h1
    · rcases sound rfl rfl d ρ (fun _ ↦ {2}) hΓr (fun _ mp ↦ by cases mp) with
        ⟨_, ma, _⟩ | ⟨p, mp, hs'⟩
      · cases ma
      · simp only [List.mem_singleton] at mp; subst mp
        rcases hs' with ⟨w, hw, _⟩ | h2
        · simp only [R, ρ, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hw
          rcases hw with ⟨h20, _⟩ | ⟨h20, _⟩ | ⟨h21, _⟩ <;>
            exact absurd (by first | exact h20 | exact h21) (by decide)
        · exact absurd (by simp [ρ] : ρ 2 ∈ ({2} : Set (Fin 3))) h2
    · exact absurd h0 (by decide)

/-- Frame validity of `[1R0, 2R0, 2R1] ⊢ [0 : \LDIAM (\LDIAM p_0 ∨ ¬ p_0)]` in every frame. -/
theorem seqLdiaCounter_valid {X : Type*} (R : PUnit → SetRel X X) (V : Unit → Set X) (ρ : ℕ → X)
    (hΓr : ∀ a ∈ ([(1, (), 0), (2, (), 0), (2, (), 1)] : List (RelAtom PUnit)),
      (ρ a.1, ρ a.2.2) ∈ R a.2.1) :
    ldiaWitnessFormula.Satisfies R V (ρ 0) := by
  have h10 : (ρ 1, ρ 0) ∈ R () := hΓr (1, (), 0) (by simp)
  have h20 : (ρ 2, ρ 0) ∈ R () := hΓr (2, (), 0) (by simp)
  have h21 : (ρ 2, ρ 1) ∈ R () := hΓr (2, (), 1) (by simp)
  by_cases hp : ρ 2 ∈ V ()
  · exact ⟨ρ 1, h10, Or.inl ⟨ρ 2, h21, hp⟩⟩
  · exact ⟨ρ 2, h20, Or.inr hp⟩

/-- Derivability of `[1R0, 2R0, 2R1] ⊢ [0 : ldiaWitnessFormula]` in canonical `G3CP ∅` using
retaining `\LDIAM_R`. -/
theorem seqLdiaCounter_derives_G3CP :
    ∃ h, G3CP.Derives (∅ : Set (RuleKind PUnit)) h
      [(1, (), 0), (2, (), 0), (2, (), 1)] [] [] [(0, ldiaWitnessFormula)] := by
  refine ⟨7, .ldiaR (y := 1) List.mem_cons_self List.mem_cons_self
    (.ldiaR (y := 2) (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (.orR .rfl (.negR (List.Perm.swap _ _ _)
        (.orR (List.Perm.swap _ _ _)
          (.ldiaR (y := 2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            List.mem_cons_self
            (.idForm List.mem_cons_self List.mem_cons_self))))))⟩

/-- Derivability of `[1R0, 2R0, 2R1] ⊢ [0 : ldiaWitnessFormula]` in `nonRetainingFlags true` via
cut on `(2, .var ())`. -/
theorem seqLdiaCounter_derives_nonRetaining_withCut :
    ∃ h, Derives (nonRetainingFlags true) (∅ : Set (RuleKind PUnit)) h
      [(1, (), 0), (2, (), 0), (2, (), 1)] [] [] [(0, ldiaWitnessFormula)] := by
  have dL : Derives (nonRetainingFlags true) (∅ : Set (RuleKind PUnit)) 3
      [(1, (), 0), (2, (), 0), (2, (), 1)] [] [] [(2, .var ()), (0, ldiaWitnessFormula)] :=
    .ldiaR (y := 2) (List.mem_cons_of_mem _ List.mem_cons_self) (List.Perm.swap _ _ _)
      (.orR .rfl (.negR (List.Perm.swap _ _ _)
        (.idForm List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))))
  have dR : Derives (nonRetainingFlags true) (∅ : Set (RuleKind PUnit)) 3
      [(1, (), 0), (2, (), 0), (2, (), 1)] [(2, .var ())] [] [(0, ldiaWitnessFormula)] :=
    .ldiaR (y := 1) List.mem_cons_self .rfl
      (.orR .rfl (.ldiaR (y := 2)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) .rfl
        (.idForm List.mem_cons_self List.mem_cons_self)))
  exact ⟨_, .cut rfl dL dR⟩

/-- Failure of cut-free completeness under non-retaining `\LDIAM_R`:
`[1R0, 2R0, 2R1] ⊢ [0 : ldiaWitnessFormula]` is not derivable in cut-free
`nonRetainingFlags false`. -/
theorem seqLdiaCounter_not_derives_nonRetaining_cutFree :
    ∀ h, ¬ Derives (nonRetainingFlags false) (∅ : Set (RuleKind PUnit)) h
      [(1, (), 0), (2, (), 0), (2, (), 1)] [] [] [(0, ldiaWitnessFormula)] := by
  intro h hd
  match hd with
  | .idForm hl _ => cases hl
  | .idRel _ hr => cases hr
  | .botL hl => cases hl
  | .andL hp _ | .orL hp _ _ | .impL hp _ _ | .negL hp _ | .rdiaL hp _ _ | .ldiaL hp _ _
  | .lboxL _ hp _ =>
    exact absurd (hp.mem_iff.mpr List.mem_cons_self) (by simp)
  | .rboxL _ hf _ => cases hf
  | .andR hp _ _ | .orR hp _ | .impR hp _ | .negR hp _ | .rboxR hp _ _ | .lboxR hp _ _
  | .rdiaR _ hp _ =>
    have ⟨heq, _⟩ := singleton_perm_eq hp
    simp only [ldiaWitnessFormula, BiModalFormula.ldia1_def] at heq
    cases heq
  | .cut hc _ _ => simp [nonRetainingFlags] at hc
  | .ldiaR (x := x) (i := i) (y := y) (A := A) (Δf' := Δf') hr hp d =>
    obtain ⟨heq, rfl⟩ := singleton_perm_eq hp
    obtain ⟨rfl, eA⟩ := Prod.mk.inj heq
    cases i
    simp only [ldiaWitnessFormula, BiModalFormula.ldia1_def, BiModalFormula.ldia.injEq,
      true_and] at eA
    subst eA
    simp only [nonRetainingFlags, Bool.false_eq_true, ↓reduceIte] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
    let R : PUnit → SetRel (Fin 3) (Fin 3) := fun _ ↦ {(1, 0), (2, 0), (2, 1)}
    let ρ : ℕ → Fin 3 := fun n ↦ ⟨n % 3, Nat.mod_lt n (by decide)⟩
    have hΓr : ∀ a ∈ ([(1, (), 0), (2, (), 0), (2, (), 1)] : List (RelAtom PUnit)),
        (ρ a.1, ρ a.2.2) ∈ R a.2.1 := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp [R, ρ]
      · rcases List.mem_cons.mp ha' with rfl | ha''
        · simp [R, ρ]
        · simp only [List.mem_singleton] at ha''; subst ha''; simp [R, ρ]
    rcases hr with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, h0⟩
    · rcases sound rfl rfl d ρ (fun _ ↦ {1}) hΓr (fun _ mp ↦ by cases mp) with
        ⟨_, ma, _⟩ | ⟨p, mp, hs'⟩
      · cases ma
      · simp only [List.mem_singleton] at mp; subst mp
        rcases hs' with ⟨w, hw, hw1⟩ | h1
        · simp only [R, ρ, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hw
          rcases hw with ⟨_, h10⟩ | ⟨_, h10⟩ | ⟨rfl, _⟩
          · exact absurd h10 (by decide)
          · exact absurd h10 (by decide)
          · simp only [BiModalFormula.satisfies_var, Set.mem_singleton_iff] at hw1
            exact absurd hw1 (by decide)
        · exact absurd (by simp [ρ] : ρ 1 ∈ ({1} : Set (Fin 3))) h1
    · rcases sound rfl rfl d ρ (fun _ ↦ {2}) hΓr (fun _ mp ↦ by cases mp) with
        ⟨_, ma, _⟩ | ⟨p, mp, hs'⟩
      · cases ma
      · simp only [List.mem_singleton] at mp; subst mp
        rcases hs' with ⟨w, hw, _⟩ | h2
        · simp only [R, ρ, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hw
          rcases hw with ⟨_, h20⟩ | ⟨_, h20⟩ | ⟨_, h21⟩ <;>
            exact absurd (by first | exact h20 | exact h21) (by decide)
        · exact absurd (by simp [ρ] : ρ 2 ∈ ({2} : Set (Fin 3))) h2
    · exact absurd h0 (by decide)

end LiteralG3K

end Papers.arxiv_2605_01843
