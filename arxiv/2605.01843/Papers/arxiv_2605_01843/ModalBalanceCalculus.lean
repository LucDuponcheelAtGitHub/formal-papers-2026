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
public import Papers.arxiv_2605_01843.Balance

/-!
# Geometric Balance Sequent Calculus and Reverse Admissibility

Formalization of the reverse direction described in Section 5 (`\label{sec:modal}`,
`arxiv.tex` lines 2006–2013) of Joinet and Olarte,
*Collusion Relations and their Applications to Balance Theory* (`arXiv:2605.01843`): turning the
Pedersen–Smets–Ågotnes geometric balance axioms into labeled sequent rules `G3Bal_S` and proving
that the collusive rules (`collusive .pos` for weak balance, and both `collusive .pos` and
`collusive .neg` for strong balance) and their modal axiom $\axC$ are syntactically derivable and
globally admissible in `G3Bal`.

## Main declarations

- `Papers.arxiv_2605_01843.BalRuleKind`, `Papers.arxiv_2605_01843.psaWeakRules`,
  `Papers.arxiv_2605_01843.psaStrongRules`: geometric signed-frame and balance rules.
- `Papers.arxiv_2605_01843.G3Bal.Derives`, `Papers.arxiv_2605_01843.G3Bal.FrameSatisfiesRules`,
  `Papers.arxiv_2605_01843.G3Bal.sound`: labeled sequent calculus with geometric balance rules
  and its frame soundness.
- `Papers.arxiv_2605_01843.SignedFrame.balFrameSatisfiesRules_psaWeakRules`,
  `Papers.arxiv_2605_01843.SignedFrame.balFrameSatisfiesRules_psaStrongRules`: soundness bridges
  from `SignedFrame` local (weak) balance.
- `Papers.arxiv_2605_01843.G3Bal.Derives.collusivePos`,
  `Papers.arxiv_2605_01843.G3Bal.Derives.collusiveNeg`,
  `Papers.arxiv_2605_01843.G3Bal.derives_collusive_pos`,
  `Papers.arxiv_2605_01843.G3Bal.derives_collusive_neg`,
  `Papers.arxiv_2605_01843.G3Bal.derives_axiomC_pos`,
  `Papers.arxiv_2605_01843.G3Bal.derives_axiomC_neg`,
  `Papers.arxiv_2605_01843.G3Bal.ofG3CP_weak`,
  `Papers.arxiv_2605_01843.G3Bal.ofG3CP_strong`: derivability and admissibility of collusiveness
  from the geometric balance rules.

## Source correspondence

- `arxiv.tex`, Section 5 (`\label{sec:modal}`, lines 2006–2013):
  reverse geometric balance calculus, derivability of collusive rules and $\axC$ for `R^+` and
  `R^-`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_01843

open scoped SetRel

/-- Frame interpretation of a `SignedFrame` as a `Graph.Sign`-indexed Kripke relation. -/
def SignedFrame.toSignRel {X : Type*} (F : SignedFrame X) : Graph.Sign → SetRel X X
  | .pos => F.pos
  | .neg => F.neg

@[simp, grind =] lemma SignedFrame.toSignRel_pos {X : Type*} (F : SignedFrame X) :
    F.toSignRel .pos = F.pos := rfl

@[simp, grind =] lemma SignedFrame.toSignRel_neg {X : Type*} (F : SignedFrame X) :
    F.toSignRel .neg = F.neg := rfl

/-- Geometric rule kinds for the Pedersen–Smets–Ågotnes signed-frame balance calculi. -/
inductive BalRuleKind : Type
  | reflPos
  | symmPos
  | symmNeg
  | noverPN
  | ccPN
  | transPos
  | mixPN
  | mixNP
  | negNegPos
  deriving DecidableEq

/-- Weak-balance geometric rule set for `G3Bal`. -/
def psaWeakRules : Set BalRuleKind :=
  {.reflPos, .symmPos, .symmNeg, .noverPN, .ccPN, .transPos, .mixPN, .mixNP}

/-- Strong-balance geometric rule set for `G3Bal`. -/
def psaStrongRules : Set BalRuleKind :=
  insert .negNegPos psaWeakRules

private lemma perm_cons_erase_mem_bal {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ l', l.Perm (a :: l') := by
  classical
  exact ⟨l.erase a, List.perm_cons_erase h⟩

private lemma perm_swap_two_cons_bal {α : Type*} {a b : α} {l l' : List α}
    (h : l.Perm (b :: l')) : (a :: l).Perm (b :: a :: l') :=
  (h.cons a).trans (List.Perm.swap b a l')

private lemma perm_middle_two_bal {α : Type*} {l₁ l₂ : List α} {a b : α} :
    (l₁ ++ a :: b :: l₂).Perm (a :: b :: (l₁ ++ l₂)) :=
  List.perm_middle.trans (List.perm_middle.cons a)

private lemma substForm_perm_bal {ι K : Type*} {σ : ℕ → ℕ} {l₁ l₂ : List (LabForm ι K)}
    (h : l₁.Perm l₂) : (substForm σ l₁).Perm (substForm σ l₂) := h.map _

private lemma substRel_cons_bal {ι : Type*} (σ : ℕ → ℕ) (x : ℕ) (i : ι) (y : ℕ)
    (l : List (RelAtom ι)) :
    substRel σ ((x, i, y) :: l) = (σ x, i, σ y) :: substRel σ l := rfl

private lemma substForm_cons_bal {ι K : Type*} (σ : ℕ → ℕ) (x : ℕ) (A : BiModalFormula ι K)
    (l : List (LabForm ι K)) :
    substForm σ ((x, A) :: l) = (σ x, A) :: substForm σ l := rfl

private lemma substRel_id_bal {ι : Type*} (Γr : List (RelAtom ι)) : substRel id Γr = Γr := by
  induction Γr with
  | nil => rfl
  | cons a tl ih => rw [substRel_cons_bal, ih]; rfl

private lemma substForm_id_bal {ι K : Type*} (Γf : List (LabForm ι K)) :
    substForm id Γf = Γf := by
  induction Γf with
  | nil => rfl
  | cons p tl ih => rw [substForm_cons_bal, ih]; rfl

private lemma mem_substRel_bal {ι : Type*} {σ : ℕ → ℕ} {a : RelAtom ι} {Γr : List (RelAtom ι)}
    (h : a ∈ Γr) : (σ a.1, a.2.1, σ a.2.2) ∈ substRel σ Γr :=
  List.mem_map.mpr ⟨a, h, rfl⟩

private lemma mem_substForm_bal {ι K : Type*} {σ : ℕ → ℕ} {p : LabForm ι K}
    {Γf : List (LabForm ι K)} (h : p ∈ Γf) : (σ p.1, p.2) ∈ substForm σ Γf :=
  List.mem_map.mpr ⟨p, h, rfl⟩

private lemma not_mem_formLabels_tail_bal {ι K : Type*} {x : ℕ} {A : BiModalFormula ι K}
    {Γf Γf' : List (LabForm ι K)} (hp : Γf.Perm ((x, A) :: Γf')) {y : ℕ}
    (hy : y ∉ formLabels Γf) : y ∉ formLabels Γf' := by
  intro hm; apply hy
  rw [mem_formLabels_iff] at hm ⊢
  obtain ⟨q, mq, rfl⟩ := hm
  exact ⟨q, hp.symm.mem_iff.mp (.tail _ mq), rfl⟩

private lemma seq_not_mem_parts_bal {ι K : Type*} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {y : ℕ} (hy : y ∉ seqLabels Γr Γf Δr Δf) :
    y ∉ relLabels Γr ∧ y ∉ formLabels Γf ∧ y ∉ relLabels Δr ∧ y ∉ formLabels Δf := by
  simp only [mem_seqLabels_iff, not_or] at hy
  exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2⟩

private lemma update_rel_mem_bal {ι X : Type*} (R : ι → SetRel X X) (ρ : ℕ → X)
    {y : ℕ} (w : X) {Γr : List (RelAtom ι)} (hy : y ∉ relLabels Γr) {a : RelAtom ι}
    (ha : a ∈ Γr) :
    (Function.update ρ y w a.1, Function.update ρ y w a.2.2) ∈ R a.2.1 ↔
      (ρ a.1, ρ a.2.2) ∈ R a.2.1 := by
  have h1 : a.1 ≠ y := fun h ↦ hy (mem_relLabels_iff.mpr ⟨a, ha, Or.inl h.symm⟩)
  have h2 : a.2.2 ≠ y := fun h ↦ hy (mem_relLabels_iff.mpr ⟨a, ha, Or.inr h.symm⟩)
  simp [Function.update_of_ne h1, Function.update_of_ne h2]

private lemma update_form_mem_bal {ι K X : Type*} (R : ι → SetRel X X) (V : K → Set X) (ρ : ℕ → X)
    {y : ℕ} (w : X) {Γf : List (LabForm ι K)} (hy : y ∉ formLabels Γf) {p : LabForm ι K}
    (hp : p ∈ Γf) :
    p.2.Satisfies R V (Function.update ρ y w p.1) ↔ p.2.Satisfies R V (ρ p.1) := by
  have h1 : p.1 ≠ y := fun h ↦ hy (mem_formLabels_iff.mpr ⟨p, hp, h.symm⟩)
  simp [Function.update_of_ne h1]

private lemma sound_shift_out_bal {ι K X : Type*} {R : ι → SetRel X X} {V : K → Set X}
    {ρ : ℕ → X} {y : ℕ} {w : X} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hy : y ∉ seqLabels Γr Γf Δr Δf)
    (res : (∃ a ∈ Δr, (Function.update ρ y w a.1, Function.update ρ y w a.2.2) ∈ R a.2.1) ∨
      (∃ p ∈ Δf, p.2.Satisfies R V (Function.update ρ y w p.1))) :
    (∃ a ∈ Δr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) ∨ (∃ p ∈ Δf, p.2.Satisfies R V (ρ p.1)) := by
  have ⟨_, _, h3, h4⟩ := seq_not_mem_parts_bal hy
  rcases res with ⟨a, ma, ha⟩ | ⟨p, mp, hp⟩
  · exact Or.inl ⟨a, ma, (update_rel_mem_bal R ρ w h3 ma).mp ha⟩
  · exact Or.inr ⟨p, mp, (update_form_mem_bal R V ρ w h4 mp).mp hp⟩

private lemma sound_boxR_aux_bal {ι K X : Type*} {R : ι → SetRel X X} {V : K → Set X}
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
  have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts_bal hy
  let ρ' := Function.update ρ y w
  rcases ih ρ' V
    (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ ha₀sat)
      (fun h ↦ (update_rel_mem_bal R ρ w h1 h).mpr (hΓr a h)))
    (fun p mp ↦ (update_form_mem_bal R V ρ w h2 mp).mpr (hΓf p mp)) with ⟨a, ma, ha⟩ | ⟨p, mp, hs⟩
  · exact Or.inl ⟨a, ma, (update_rel_mem_bal R ρ w h3 ma).mp ha⟩
  · rcases List.mem_cons.mp mp with rfl | mp'
    · exact False.elim (hA (by simpa [ρ'] using hs))
    · have mpΔ := hp.mem_iff.mpr (.tail _ mp')
      exact Or.inr ⟨p, mpΔ, (update_form_mem_bal R V ρ w h4 mpΔ).mp hs⟩

namespace G3Bal

/-- Height-indexed labeled sequent calculus for `Graph.Sign` extended with geometric balance rules
`S : Set BalRuleKind`. -/
inductive Derives {K : Type*} (S : Set BalRuleKind) :
    ℕ → List (RelAtom Graph.Sign) → List (LabForm Graph.Sign K) →
      List (RelAtom Graph.Sign) → List (LabForm Graph.Sign K) → Prop
  | idForm {h Γr Γf Δr Δf x k} :
      (x, .var k) ∈ Γf → (x, .var k) ∈ Δf → Derives S h Γr Γf Δr Δf
  | idRel {h Γr Γf Δr Δf x i y} :
      (x, i, y) ∈ Γr → (x, i, y) ∈ Δr → Derives S h Γr Γf Δr Δf
  | botL {h Γr Γf Δr Δf x} :
      (x, .bot) ∈ Γf → Derives S h Γr Γf Δr Δf
  | andL {h Γr Γf Γf' Δr Δf x A B} :
      Γf.Perm ((x, .and A B) :: Γf') →
      Derives S h Γr ((x, A) :: (x, B) :: Γf') Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | andR {h Γr Γf Δr Δf Δf' x A B} :
      Δf.Perm ((x, .and A B) :: Δf') →
      Derives S h Γr Γf Δr ((x, A) :: Δf') →
      Derives S h Γr Γf Δr ((x, B) :: Δf') →
      Derives S (h + 1) Γr Γf Δr Δf
  | orL {h Γr Γf Γf' Δr Δf x A B} :
      Γf.Perm ((x, .or A B) :: Γf') →
      Derives S h Γr ((x, A) :: Γf') Δr Δf →
      Derives S h Γr ((x, B) :: Γf') Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | orR {h Γr Γf Δr Δf Δf' x A B} :
      Δf.Perm ((x, .or A B) :: Δf') →
      Derives S h Γr Γf Δr ((x, A) :: (x, B) :: Δf') →
      Derives S (h + 1) Γr Γf Δr Δf
  | impL {h Γr Γf Γf' Δr Δf x A B} :
      Γf.Perm ((x, .imp A B) :: Γf') →
      Derives S h Γr Γf' Δr ((x, A) :: Δf) →
      Derives S h Γr ((x, B) :: Γf') Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | impR {h Γr Γf Δr Δf Δf' x A B} :
      Δf.Perm ((x, .imp A B) :: Δf') →
      Derives S h Γr ((x, A) :: Γf) Δr ((x, B) :: Δf') →
      Derives S (h + 1) Γr Γf Δr Δf
  | negL {h Γr Γf Γf' Δr Δf x A} :
      Γf.Perm ((x, .neg A) :: Γf') →
      Derives S h Γr Γf' Δr ((x, A) :: Δf) →
      Derives S (h + 1) Γr Γf Δr Δf
  | negR {h Γr Γf Δr Δf Δf' x A} :
      Δf.Perm ((x, .neg A) :: Δf') →
      Derives S h Γr ((x, A) :: Γf) Δr Δf' →
      Derives S (h + 1) Γr Γf Δr Δf
  | rboxL {h Γr Γf Δr Δf x i y A} :
      (x, i, y) ∈ Γr → (x, .rbox i A) ∈ Γf →
      Derives S h Γr ((y, A) :: Γf) Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | rboxR {h Γr Γf Δr Δf Δf' x i y A} :
      Δf.Perm ((x, .rbox i A) :: Δf') → y ∉ seqLabels Γr Γf Δr Δf →
      Derives S h ((x, i, y) :: Γr) Γf Δr ((y, A) :: Δf') →
      Derives S (h + 1) Γr Γf Δr Δf
  | rdiaL {h Γr Γf Γf' Δr Δf x i y A} :
      Γf.Perm ((x, .rdia i A) :: Γf') → y ∉ seqLabels Γr Γf Δr Δf →
      Derives S h ((x, i, y) :: Γr) ((y, A) :: Γf') Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | rdiaR {h Γr Γf Δr Δf x i y A} :
      (x, i, y) ∈ Γr → (x, .rdia i A) ∈ Δf →
      Derives S h Γr Γf Δr ((y, A) :: Δf) →
      Derives S (h + 1) Γr Γf Δr Δf
  | lboxL {h Γr Γf Δr Δf x i y A} :
      (y, i, x) ∈ Γr → (x, .lbox i A) ∈ Γf →
      Derives S h Γr ((y, A) :: Γf) Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | lboxR {h Γr Γf Δr Δf Δf' x i y A} :
      Δf.Perm ((x, .lbox i A) :: Δf') → y ∉ seqLabels Γr Γf Δr Δf →
      Derives S h ((y, i, x) :: Γr) Γf Δr ((y, A) :: Δf') →
      Derives S (h + 1) Γr Γf Δr Δf
  | ldiaL {h Γr Γf Γf' Δr Δf x i y A} :
      Γf.Perm ((x, .ldia i A) :: Γf') → y ∉ seqLabels Γr Γf Δr Δf →
      Derives S h ((y, i, x) :: Γr) ((y, A) :: Γf') Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | ldiaR {h Γr Γf Δr Δf x i y A} :
      (y, i, x) ∈ Γr → (x, .ldia i A) ∈ Δf →
      Derives S h Γr Γf Δr ((y, A) :: Δf) →
      Derives S (h + 1) Γr Γf Δr Δf
  | reflPos {h Γr Γf Δr Δf x} :
      BalRuleKind.reflPos ∈ S →
      Derives S h ((x, .pos, x) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | symmPos {h Γr Γf Δr Δf x y} :
      BalRuleKind.symmPos ∈ S → (x, .pos, y) ∈ Γr →
      Derives S h ((y, .pos, x) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | symmNeg {h Γr Γf Δr Δf x y} :
      BalRuleKind.symmNeg ∈ S → (x, .neg, y) ∈ Γr →
      Derives S h ((y, .neg, x) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | noverPN {h Γr Γf Δr Δf x y} :
      BalRuleKind.noverPN ∈ S → (x, .pos, y) ∈ Γr → (x, .neg, y) ∈ Γr →
      Derives S h Γr Γf Δr Δf
  | ccPN {h Γr Γf Δr Δf x y} :
      BalRuleKind.ccPN ∈ S →
      Derives S h ((x, .pos, y) :: Γr) Γf Δr Δf →
      Derives S h ((x, .neg, y) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | transPos {h Γr Γf Δr Δf x y z} :
      BalRuleKind.transPos ∈ S → (x, .pos, y) ∈ Γr → (y, .pos, z) ∈ Γr →
      Derives S h ((x, .pos, z) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | mixPN {h Γr Γf Δr Δf x y z} :
      BalRuleKind.mixPN ∈ S → (x, .pos, y) ∈ Γr → (y, .neg, z) ∈ Γr →
      Derives S h ((x, .neg, z) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | mixNP {h Γr Γf Δr Δf x y z} :
      BalRuleKind.mixNP ∈ S → (x, .neg, y) ∈ Γr → (y, .pos, z) ∈ Γr →
      Derives S h ((x, .neg, z) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | negNegPos {h Γr Γf Δr Δf x y z} :
      BalRuleKind.negNegPos ∈ S → (x, .neg, y) ∈ Γr → (y, .neg, z) ∈ Γr →
      Derives S h ((x, .pos, z) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf

/-- Semantic frame validity for `G3Bal.Derives S` on signed frames `(X, R)`. -/
def FrameSatisfiesRules {X : Type*} (S : Set BalRuleKind)
    (R : Graph.Sign → SetRel X X) : Prop :=
  (BalRuleKind.reflPos ∈ S → (R .pos).IsRefl) ∧
  (BalRuleKind.symmPos ∈ S → (R .pos).IsSymm) ∧
  (BalRuleKind.symmNeg ∈ S → (R .neg).IsSymm) ∧
  (BalRuleKind.noverPN ∈ S → Disjoint (R .pos) (R .neg)) ∧
  (BalRuleKind.ccPN ∈ S → ∀ x y : X, (x, y) ∈ R .pos ∨ (x, y) ∈ R .neg) ∧
  (BalRuleKind.transPos ∈ S → (R .pos).IsTrans) ∧
  (BalRuleKind.mixPN ∈ S → ∀ x y z : X, (x, y) ∈ R .pos → (y, z) ∈ R .neg → (x, z) ∈ R .neg) ∧
  (BalRuleKind.mixNP ∈ S → ∀ x y z : X, (x, y) ∈ R .neg → (y, z) ∈ R .pos → (x, z) ∈ R .neg) ∧
  (BalRuleKind.negNegPos ∈ S → ∀ x y z : X, (x, y) ∈ R .neg → (y, z) ∈ R .neg → (x, z) ∈ R .pos)

/-- Soundness of `G3Bal.Derives S` for frames satisfying `FrameSatisfiesRules S R`. -/
theorem sound {K X : Type*} {S : Set BalRuleKind} {R : Graph.Sign → SetRel X X}
    (hS : FrameSatisfiesRules S R) {h : ℕ} {Γr Δr : List (RelAtom Graph.Sign)}
    {Γf Δf : List (LabForm Graph.Sign K)} (hd : Derives S h Γr Γf Δr Δf) :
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
    refine sound hS d ρ V hΓr fun p mp ↦ ?_
    rcases List.mem_cons.mp mp with rfl | mp'
    · exact hAB.1
    · rcases List.mem_cons.mp mp' with rfl | mp''
      · exact hAB.2
      · exact hΓf _ (hp.mem_iff.mpr (.tail _ mp''))
  | .andR hp d1 d2 =>
    intro ρ V hΓr hΓf
    rcases sound hS d1 ρ V hΓr hΓf with hΔr | ⟨p, mp, h1⟩
    · exact Or.inl hΔr
    · rcases List.mem_cons.mp mp with rfl | mp'
      · rcases sound hS d2 ρ V hΓr hΓf with hΔr | ⟨q, mq, h2⟩
        · exact Or.inl hΔr
        · exact (List.mem_cons.mp mq).elim
            (fun h ↦ by subst h; exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, ⟨h1, h2⟩⟩)
            (fun h ↦ Or.inr ⟨_, hp.mem_iff.mpr (.tail _ h), h2⟩)
      · exact Or.inr ⟨_, hp.mem_iff.mpr (.tail _ mp'), h1⟩
  | .orL hp d1 d2 =>
    intro ρ V hΓr hΓf
    rcases hΓf _ (hp.mem_iff.mpr List.mem_cons_self) with hA | hB
    · exact sound hS d1 ρ V hΓr fun p mp ↦
        (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hA) (fun h ↦ hΓf _ (hp.mem_iff.mpr (.tail _ h)))
    · exact sound hS d2 ρ V hΓr fun p mp ↦
        (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hB) (fun h ↦ hΓf _ (hp.mem_iff.mpr (.tail _ h)))
  | .orR hp d =>
    intro ρ V hΓr hΓf
    rcases sound hS d ρ V hΓr hΓf with hΔr | ⟨p, mp, hs⟩
    · exact Or.inl hΔr
    · rcases List.mem_cons.mp mp with rfl | mp'
      · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, Or.inl hs⟩
      · rcases List.mem_cons.mp mp' with rfl | mp''
        · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, Or.inr hs⟩
        · exact Or.inr ⟨_, hp.mem_iff.mpr (.tail _ mp''), hs⟩
  | .impL (x := x) (A := A) hp d1 d2 =>
    intro ρ V hΓr hΓf
    have hAB := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    by_cases hA : A.Satisfies R V (ρ x)
    · exact sound hS d2 ρ V hΓr fun p mp ↦ (List.mem_cons.mp mp).elim
        (fun h ↦ h ▸ hAB hA) (fun h ↦ hΓf _ (hp.mem_iff.mpr (.tail _ h)))
    · rcases sound hS d1 ρ V hΓr (fun p mp ↦ hΓf _ (hp.mem_iff.mpr (.tail _ mp))) with
        hΔr | ⟨p, mp, hs⟩
      · exact Or.inl hΔr
      · exact (List.mem_cons.mp mp).elim (fun h ↦ by subst h; exact False.elim (hA hs))
          (fun h ↦ Or.inr ⟨_, h, hs⟩)
  | .impR (x := x) (A := A) hp d =>
    intro ρ V hΓr hΓf
    by_cases hA : A.Satisfies R V (ρ x)
    · rcases sound hS d ρ V hΓr (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hA) (hΓf p))
        with hΔr | ⟨p, mp, hs⟩
      · exact Or.inl hΔr
      · exact (List.mem_cons.mp mp).elim
          (fun h ↦ by subst h; exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, fun _ ↦ hs⟩)
          (fun h ↦ Or.inr ⟨_, hp.mem_iff.mpr (.tail _ h), hs⟩)
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, fun h ↦ False.elim (hA h)⟩
  | .negL hp d =>
    intro ρ V hΓr hΓf
    have hnA := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    rcases sound hS d ρ V hΓr (fun p mp ↦ hΓf _ (hp.mem_iff.mpr (.tail _ mp))) with
      hΔr | ⟨p, mp, hs⟩
    · exact Or.inl hΔr
    · exact (List.mem_cons.mp mp).elim (fun h ↦ by subst h; exact False.elim (hnA hs))
        (fun h ↦ Or.inr ⟨_, h, hs⟩)
  | .negR (x := x) (A := A) hp d =>
    intro ρ V hΓr hΓf
    by_cases hA : A.Satisfies R V (ρ x)
    · rcases sound hS d ρ V hΓr (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hA) (hΓf p))
        with hΔr | ⟨p, mp, hs⟩
      · exact Or.inl hΔr
      · exact Or.inr ⟨_, hp.mem_iff.mpr (.tail _ mp), hs⟩
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, hA⟩
  | .rboxL hr hf d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V hΓr fun p mp ↦
      (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hΓf _ hf _ (hΓr _ hr)) (hΓf p)
  | .rboxR (x := x) (i := i) (y := y) (A := A) hp hy d =>
    intro ρ V hΓr hΓf
    by_cases hbox : ∀ w : X, (ρ x, w) ∈ R i → A.Satisfies R V w
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, hbox⟩
    · push Not at hbox; obtain ⟨w, hxw, hnA⟩ := hbox
      have hne : y ≠ x :=
        fun h ↦ hy (h ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      exact sound_boxR_aux_bal (x, i, y) hp hy (by simp [Function.update_of_ne hne.symm, hxw])
        (fun ρ' V' ↦ sound hS d ρ' V') hΓr hΓf hnA
  | .rdiaL (x := x) (y := y) hp hy d =>
    intro ρ V hΓr hΓf
    obtain ⟨w, hxw, hA⟩ := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    have hne : y ≠ x :=
      fun h ↦ hy (h ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
    have ⟨h1, h2, _, _⟩ := seq_not_mem_parts_bal hy
    let ρ' := Function.update ρ y w
    refine sound_shift_out_bal hy (sound hS d ρ' V
      (fun a ha ↦ (List.mem_cons.mp ha).elim
        (fun h ↦ by subst h; simp [ρ', Function.update_of_ne hne.symm, hxw])
        (fun h ↦ (update_rel_mem_bal R ρ w h1 h).mpr (hΓr a h)))
      (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ by subst h; simpa [ρ'] using hA)
        (fun h ↦ (update_form_mem_bal R V ρ w h2 (hp.mem_iff.mpr (.tail _ h))).mpr
          (hΓf p (hp.mem_iff.mpr (.tail _ h))))))
  | .rdiaR hr hf d =>
    intro ρ V hΓr hΓf
    rcases sound hS d ρ V hΓr hΓf with hΔr | ⟨p, mp, hs⟩
    · exact Or.inl hΔr
    · exact (List.mem_cons.mp mp).elim
        (fun h ↦ by subst h; exact Or.inr ⟨_, hf, ⟨_, hΓr _ hr, hs⟩⟩) (fun h ↦ Or.inr ⟨_, h, hs⟩)
  | .lboxL hr hf d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V hΓr fun p mp ↦
      (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hΓf _ hf _ (hΓr _ hr)) (hΓf p)
  | .lboxR (x := x) (i := i) (y := y) (A := A) hp hy d =>
    intro ρ V hΓr hΓf
    by_cases hbox : ∀ w : X, (w, ρ x) ∈ R i → A.Satisfies R V w
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, hbox⟩
    · push Not at hbox; obtain ⟨w, hwx, hnA⟩ := hbox
      have hne : y ≠ x :=
        fun h ↦ hy (h ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      exact sound_boxR_aux_bal (y, i, x) hp hy (by simp [Function.update_of_ne hne.symm, hwx])
        (fun ρ' V' ↦ sound hS d ρ' V') hΓr hΓf hnA
  | .ldiaL (x := x) (y := y) hp hy d =>
    intro ρ V hΓr hΓf
    obtain ⟨w, hwx, hA⟩ := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    have hne : y ≠ x :=
      fun h ↦ hy (h ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
    have ⟨h1, h2, _, _⟩ := seq_not_mem_parts_bal hy
    let ρ' := Function.update ρ y w
    refine sound_shift_out_bal hy (sound hS d ρ' V
      (fun a ha ↦ (List.mem_cons.mp ha).elim
        (fun h ↦ by subst h; simp [ρ', Function.update_of_ne hne.symm, hwx])
        (fun h ↦ (update_rel_mem_bal R ρ w h1 h).mpr (hΓr a h)))
      (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ by subst h; simpa [ρ'] using hA)
        (fun h ↦ (update_form_mem_bal R V ρ w h2 (hp.mem_iff.mpr (.tail _ h))).mpr
          (hΓf p (hp.mem_iff.mpr (.tail _ h))))))
  | .ldiaR hr hf d =>
    intro ρ V hΓr hΓf
    rcases sound hS d ρ V hΓr hΓf with hΔr | ⟨p, mp, hs⟩
    · exact Or.inl hΔr
    · exact (List.mem_cons.mp mp).elim
        (fun h ↦ by subst h; exact Or.inr ⟨_, hf, ⟨_, hΓr _ hr, hs⟩⟩) (fun h ↦ Or.inr ⟨_, h, hs⟩)
  | .reflPos hm d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim
      (fun h ↦ h ▸ (hS.1 hm).refl _) (hΓr a)) hΓf
  | .symmPos hm hr d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim
      (fun h ↦ h ▸ (hS.2.1 hm).symm _ _ (hΓr _ hr)) (hΓr a)) hΓf
  | .symmNeg hm hr d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim
      (fun h ↦ h ▸ (hS.2.2.1 hm).symm _ _ (hΓr _ hr)) (hΓr a)) hΓf
  | .noverPN hm h1 h2 =>
    intro ρ _ hΓr _
    exact False.elim (Set.disjoint_left.mp (hS.2.2.2.1 hm) (hΓr _ h1) (hΓr _ h2))
  | .ccPN hm d1 d2 =>
    intro ρ V hΓr hΓf
    rcases hS.2.2.2.2.1 hm (ρ _) (ρ _) with hi | hj
    · exact sound hS d1 ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hi) (hΓr a)) hΓf
    · exact sound hS d2 ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hj) (hΓr a)) hΓf
  | .transPos hm h1 h2 d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim
      (fun h ↦ h ▸ (hS.2.2.2.2.2.1 hm).trans _ _ _ (hΓr _ h1) (hΓr _ h2)) (hΓr a)) hΓf
  | .mixPN hm h1 h2 d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim
      (fun h ↦ h ▸ hS.2.2.2.2.2.2.1 hm _ _ _ (hΓr _ h1) (hΓr _ h2)) (hΓr a)) hΓf
  | .mixNP hm h1 h2 d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim
      (fun h ↦ h ▸ hS.2.2.2.2.2.2.2.1 hm _ _ _ (hΓr _ h1) (hΓr _ h2)) (hΓr a)) hΓf
  | .negNegPos hm h1 h2 d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim
      (fun h ↦ h ▸ hS.2.2.2.2.2.2.2.2 hm _ _ _ (hΓr _ h1) (hΓr _ h2)) (hΓr a)) hΓf

/-- Permutation admissibility for `G3Bal.Derives`. -/
theorem Derives.perm {K : Type*} {S : Set BalRuleKind} {h : ℕ}
    {Γr Γr' Δr Δr' : List (RelAtom Graph.Sign)} {Γf Γf' Δf Δf' : List (LabForm Graph.Sign K)}
    (hd : Derives S h Γr Γf Δr Δf)
    (h1 : Γr.Perm Γr') (h2 : Γf.Perm Γf') (h3 : Δr.Perm Δr') (h4 : Δf.Perm Δf') :
    Derives S h Γr' Γf' Δr' Δf' := by
  match hd with
  | .idForm hl hr => exact .idForm (h2.mem_iff.mp hl) (h4.mem_iff.mp hr)
  | .idRel hl hr => exact .idRel (h1.mem_iff.mp hl) (h3.mem_iff.mp hr)
  | .botL hl => exact .botL (h2.mem_iff.mp hl)
  | .andL hp d => exact .andL (h2.symm.trans hp) (d.perm h1 .rfl h3 h4)
  | .andR hp d1 d2 => exact .andR (h4.symm.trans hp) (d1.perm h1 h2 h3 .rfl) (d2.perm h1 h2 h3 .rfl)
  | .orL hp d1 d2 => exact .orL (h2.symm.trans hp) (d1.perm h1 .rfl h3 h4) (d2.perm h1 .rfl h3 h4)
  | .orR hp d => exact .orR (h4.symm.trans hp) (d.perm h1 h2 h3 .rfl)
  | .impL hp d1 d2 =>
    exact .impL (h2.symm.trans hp) (d1.perm h1 .rfl h3 (h4.cons _)) (d2.perm h1 .rfl h3 h4)
  | .impR hp d => exact .impR (h4.symm.trans hp) (d.perm h1 (h2.cons _) h3 .rfl)
  | .negL hp d => exact .negL (h2.symm.trans hp) (d.perm h1 .rfl h3 (h4.cons _))
  | .negR hp d => exact .negR (h4.symm.trans hp) (d.perm h1 (h2.cons _) h3 .rfl)
  | .rboxL hr hf d =>
    exact .rboxL (h1.mem_iff.mp hr) (h2.mem_iff.mp hf) (d.perm h1 (h2.cons _) h3 h4)
  | .rboxR hp hy d =>
    exact .rboxR (h4.symm.trans hp) (fun hm ↦ hy ((seqLabels_perm_mem h1 h2 h3 h4).mpr hm))
      (d.perm (h1.cons _) h2 h3 .rfl)
  | .rdiaL hp hy d =>
    exact .rdiaL (h2.symm.trans hp) (fun hm ↦ hy ((seqLabels_perm_mem h1 h2 h3 h4).mpr hm))
      (d.perm (h1.cons _) .rfl h3 h4)
  | .rdiaR hr hf d =>
    exact .rdiaR (h1.mem_iff.mp hr) (h4.mem_iff.mp hf) (d.perm h1 h2 h3 (h4.cons _))
  | .lboxL hr hf d =>
    exact .lboxL (h1.mem_iff.mp hr) (h2.mem_iff.mp hf) (d.perm h1 (h2.cons _) h3 h4)
  | .lboxR hp hy d =>
    exact .lboxR (h4.symm.trans hp) (fun hm ↦ hy ((seqLabels_perm_mem h1 h2 h3 h4).mpr hm))
      (d.perm (h1.cons _) h2 h3 .rfl)
  | .ldiaL hp hy d =>
    exact .ldiaL (h2.symm.trans hp) (fun hm ↦ hy ((seqLabels_perm_mem h1 h2 h3 h4).mpr hm))
      (d.perm (h1.cons _) .rfl h3 h4)
  | .ldiaR hr hf d =>
    exact .ldiaR (h1.mem_iff.mp hr) (h4.mem_iff.mp hf) (d.perm h1 h2 h3 (h4.cons _))
  | .reflPos hm d => exact .reflPos hm (d.perm (h1.cons _) h2 h3 h4)
  | .symmPos hm hr d => exact .symmPos hm (h1.mem_iff.mp hr) (d.perm (h1.cons _) h2 h3 h4)
  | .symmNeg hm hr d => exact .symmNeg hm (h1.mem_iff.mp hr) (d.perm (h1.cons _) h2 h3 h4)
  | .noverPN hm ha hb => exact .noverPN hm (h1.mem_iff.mp ha) (h1.mem_iff.mp hb)
  | .ccPN hm d1 d2 =>
    exact .ccPN hm (d1.perm (h1.cons _) h2 h3 h4) (d2.perm (h1.cons _) h2 h3 h4)
  | .transPos hm ha hb d =>
    exact .transPos hm (h1.mem_iff.mp ha) (h1.mem_iff.mp hb) (d.perm (h1.cons _) h2 h3 h4)
  | .mixPN hm ha hb d =>
    exact .mixPN hm (h1.mem_iff.mp ha) (h1.mem_iff.mp hb) (d.perm (h1.cons _) h2 h3 h4)
  | .mixNP hm ha hb d =>
    exact .mixNP hm (h1.mem_iff.mp ha) (h1.mem_iff.mp hb) (d.perm (h1.cons _) h2 h3 h4)
  | .negNegPos hm ha hb d =>
    exact .negNegPos hm (h1.mem_iff.mp ha) (h1.mem_iff.mp hb) (d.perm (h1.cons _) h2 h3 h4)

/-- Label-substitution admissibility for `G3Bal.Derives`. -/
theorem Derives.subst {K : Type*} {S : Set BalRuleKind} {h : ℕ}
    {Γr Δr : List (RelAtom Graph.Sign)} {Γf Δf : List (LabForm Graph.Sign K)}
    (hd : Derives S h Γr Γf Δr Δf) (σ : ℕ → ℕ) :
    Derives S h (substRel σ Γr) (substForm σ Γf) (substRel σ Δr) (substForm σ Δf) := by
  match hd with
  | .idForm hl hr => exact .idForm (mem_substForm_bal hl) (mem_substForm_bal hr)
  | .idRel hl hr => exact .idRel (mem_substRel_bal hl) (mem_substRel_bal hr)
  | .botL hl => exact .botL (mem_substForm_bal hl)
  | .andL hp d => exact .andL (substForm_perm_bal hp) (d.subst σ)
  | .andR hp d1 d2 => exact .andR (substForm_perm_bal hp) (d1.subst σ) (d2.subst σ)
  | .orL hp d1 d2 => exact .orL (substForm_perm_bal hp) (d1.subst σ) (d2.subst σ)
  | .orR hp d => exact .orR (substForm_perm_bal hp) (d.subst σ)
  | .impL hp d1 d2 => exact .impL (substForm_perm_bal hp) (d1.subst σ) (d2.subst σ)
  | .impR hp d => exact .impR (substForm_perm_bal hp) (d.subst σ)
  | .negL hp d => exact .negL (substForm_perm_bal hp) (d.subst σ)
  | .negR hp d => exact .negR (substForm_perm_bal hp) (d.subst σ)
  | .rboxL hr hf d => exact .rboxL (mem_substRel_bal hr) (mem_substForm_bal hf) (d.subst σ)
  | .rboxR (x := x) (i := i) (y := y) hp hy d =>
    have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts_bal hy
    have h4' := not_mem_formLabels_tail_bal hp h4
    have hne : y ≠ x := fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
    let y' := freshLabel (seqLabels (substRel σ Γr) (substForm σ Γf) (substRel σ Δr)
      (substForm σ Δf))
    have ih := d.subst (Function.update σ y y')
    rw [substRel_cons_bal, substForm_cons_bal, Function.update_self, Function.update_of_ne hne.symm,
      substRel_update_eq σ y y' h1, substForm_update_eq σ y y' h2,
      substRel_update_eq σ y y' h3, substForm_update_eq σ y y' h4'] at ih
    exact .rboxR (substForm_perm_bal hp) (freshLabel_not_mem _) ih
  | .rdiaL (x := x) (i := i) (y := y) hp hy d =>
    have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts_bal hy
    have h2' := not_mem_formLabels_tail_bal hp h2
    have hne : y ≠ x := fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
    let y' := freshLabel (seqLabels (substRel σ Γr) (substForm σ Γf) (substRel σ Δr)
      (substForm σ Δf))
    have ih := d.subst (Function.update σ y y')
    rw [substRel_cons_bal, substForm_cons_bal, Function.update_self, Function.update_of_ne hne.symm,
      substRel_update_eq σ y y' h1, substForm_update_eq σ y y' h2',
      substRel_update_eq σ y y' h3, substForm_update_eq σ y y' h4] at ih
    exact .rdiaL (substForm_perm_bal hp) (freshLabel_not_mem _) ih
  | .rdiaR hr hf d => exact .rdiaR (mem_substRel_bal hr) (mem_substForm_bal hf) (d.subst σ)
  | .lboxL hr hf d => exact .lboxL (mem_substRel_bal hr) (mem_substForm_bal hf) (d.subst σ)
  | .lboxR (x := x) (i := i) (y := y) hp hy d =>
    have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts_bal hy
    have h4' := not_mem_formLabels_tail_bal hp h4
    have hne : y ≠ x := fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
    let y' := freshLabel (seqLabels (substRel σ Γr) (substForm σ Γf) (substRel σ Δr)
      (substForm σ Δf))
    have ih := d.subst (Function.update σ y y')
    rw [substRel_cons_bal, substForm_cons_bal, Function.update_self, Function.update_of_ne hne.symm,
      substRel_update_eq σ y y' h1, substForm_update_eq σ y y' h2,
      substRel_update_eq σ y y' h3, substForm_update_eq σ y y' h4'] at ih
    exact .lboxR (substForm_perm_bal hp) (freshLabel_not_mem _) ih
  | .ldiaL (x := x) (i := i) (y := y) hp hy d =>
    have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts_bal hy
    have h2' := not_mem_formLabels_tail_bal hp h2
    have hne : y ≠ x := fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
    let y' := freshLabel (seqLabels (substRel σ Γr) (substForm σ Γf) (substRel σ Δr)
      (substForm σ Δf))
    have ih := d.subst (Function.update σ y y')
    rw [substRel_cons_bal, substForm_cons_bal, Function.update_self, Function.update_of_ne hne.symm,
      substRel_update_eq σ y y' h1, substForm_update_eq σ y y' h2',
      substRel_update_eq σ y y' h3, substForm_update_eq σ y y' h4] at ih
    exact .ldiaL (substForm_perm_bal hp) (freshLabel_not_mem _) ih
  | .ldiaR hr hf d => exact .ldiaR (mem_substRel_bal hr) (mem_substForm_bal hf) (d.subst σ)
  | .reflPos hm d => exact .reflPos hm (d.subst σ)
  | .symmPos hm hr d => exact .symmPos hm (mem_substRel_bal hr) (d.subst σ)
  | .symmNeg hm hr d => exact .symmNeg hm (mem_substRel_bal hr) (d.subst σ)
  | .noverPN hm ha hb => exact .noverPN hm (mem_substRel_bal ha) (mem_substRel_bal hb)
  | .ccPN hm d1 d2 => exact .ccPN hm (d1.subst σ) (d2.subst σ)
  | .transPos hm ha hb d =>
    exact .transPos hm (mem_substRel_bal ha) (mem_substRel_bal hb) (d.subst σ)
  | .mixPN hm ha hb d => exact .mixPN hm (mem_substRel_bal ha) (mem_substRel_bal hb) (d.subst σ)
  | .mixNP hm ha hb d => exact .mixNP hm (mem_substRel_bal ha) (mem_substRel_bal hb) (d.subst σ)
  | .negNegPos hm ha hb d =>
    exact .negNegPos hm (mem_substRel_bal ha) (mem_substRel_bal hb) (d.subst σ)

/-- Height-preserving weakening admissibility for `G3Bal.Derives`. -/
theorem Derives.weaken {K : Type*} {S : Set BalRuleKind} {h : ℕ}
    {Γr Γr₀ Δr Δr₀ : List (RelAtom Graph.Sign)} {Γf Γf₀ Δf Δf₀ : List (LabForm Graph.Sign K)}
    (hd : Derives S h Γr Γf Δr Δf) :
    Derives S h (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf) := by
  induction h generalizing Γr Γr₀ Γf Γf₀ Δr Δr₀ Δf Δf₀ with
  | zero =>
    match hd with
    | .idForm hl hr => exact .idForm (List.mem_append_right _ hl) (List.mem_append_right _ hr)
    | .idRel hl hr => exact .idRel (List.mem_append_right _ hl) (List.mem_append_right _ hr)
    | .botL hl => exact .botL (List.mem_append_right _ hl)
    | .noverPN hm ha hb =>
      exact .noverPN hm (List.mem_append_right _ ha) (List.mem_append_right _ hb)
  | succ m ih =>
    match hd with
    | .idForm hl hr => exact .idForm (List.mem_append_right _ hl) (List.mem_append_right _ hr)
    | .idRel hl hr => exact .idRel (List.mem_append_right _ hl) (List.mem_append_right _ hr)
    | .botL hl => exact .botL (List.mem_append_right _ hl)
    | .noverPN hm ha hb =>
      exact .noverPN hm (List.mem_append_right _ ha) (List.mem_append_right _ hb)
    | .andL hp d =>
      exact .andL ((hp.append_left Γf₀).trans List.perm_middle)
        ((ih d).perm .rfl perm_middle_two_bal .rfl .rfl)
    | .andR hp d1 d2 =>
      exact .andR ((hp.append_left Δf₀).trans List.perm_middle)
        ((ih d1).perm .rfl .rfl .rfl List.perm_middle)
        ((ih d2).perm .rfl .rfl .rfl List.perm_middle)
    | .orL hp d1 d2 =>
      exact .orL ((hp.append_left Γf₀).trans List.perm_middle)
        ((ih d1).perm .rfl List.perm_middle .rfl .rfl)
        ((ih d2).perm .rfl List.perm_middle .rfl .rfl)
    | .orR hp d =>
      exact .orR ((hp.append_left Δf₀).trans List.perm_middle)
        ((ih d).perm .rfl .rfl .rfl perm_middle_two_bal)
    | .impL hp d1 d2 =>
      exact .impL ((hp.append_left Γf₀).trans List.perm_middle)
        ((ih d1).perm .rfl .rfl .rfl List.perm_middle)
        ((ih d2).perm .rfl List.perm_middle .rfl .rfl)
    | .impR hp d =>
      exact .impR ((hp.append_left Δf₀).trans List.perm_middle)
        ((ih d).perm .rfl List.perm_middle .rfl List.perm_middle)
    | .negL hp d =>
      exact .negL ((hp.append_left Γf₀).trans List.perm_middle)
        ((ih d).perm .rfl .rfl .rfl List.perm_middle)
    | .negR hp d =>
      exact .negR ((hp.append_left Δf₀).trans List.perm_middle)
        ((ih d).perm .rfl List.perm_middle .rfl .rfl)
    | .rboxL hr hf d =>
      exact .rboxL (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl List.perm_middle .rfl .rfl)
    | .rboxR (x := x) (y := y) hp hy d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts_bal hy
      have h4' := not_mem_formLabels_tail_bal hp h4
      have hne : y ≠ x :=
        fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      let y' := freshLabel (seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf))
      have d' := d.subst (Function.update id y y')
      rw [substRel_cons_bal, substForm_cons_bal, Function.update_self,
        Function.update_of_ne hne.symm,
        substRel_update_eq id y y' h1, substForm_update_eq id y y' h2,
        substRel_update_eq id y y' h3, substForm_update_eq id y y' h4',
        substRel_id_bal, substForm_id_bal, substRel_id_bal, substForm_id_bal] at d'
      exact .rboxR ((hp.append_left Δf₀).trans List.perm_middle) (freshLabel_not_mem _)
        ((ih d').perm List.perm_middle .rfl .rfl List.perm_middle)
    | .rdiaL (x := x) (y := y) hp hy d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts_bal hy
      have h2' := not_mem_formLabels_tail_bal hp h2
      have hne : y ≠ x :=
        fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
      let y' := freshLabel (seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf))
      have d' := d.subst (Function.update id y y')
      rw [substRel_cons_bal, substForm_cons_bal, Function.update_self,
        Function.update_of_ne hne.symm,
        substRel_update_eq id y y' h1, substForm_update_eq id y y' h2',
        substRel_update_eq id y y' h3, substForm_update_eq id y y' h4,
        substRel_id_bal, substForm_id_bal, substRel_id_bal, substForm_id_bal] at d'
      exact .rdiaL ((hp.append_left Γf₀).trans List.perm_middle) (freshLabel_not_mem _)
        ((ih d').perm List.perm_middle List.perm_middle .rfl .rfl)
    | .rdiaR hr hf d =>
      exact .rdiaR (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl .rfl .rfl List.perm_middle)
    | .lboxL hr hf d =>
      exact .lboxL (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl List.perm_middle .rfl .rfl)
    | .lboxR (x := x) (y := y) hp hy d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts_bal hy
      have h4' := not_mem_formLabels_tail_bal hp h4
      have hne : y ≠ x :=
        fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      let y' := freshLabel (seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf))
      have d' := d.subst (Function.update id y y')
      rw [substRel_cons_bal, substForm_cons_bal, Function.update_self,
        Function.update_of_ne hne.symm,
        substRel_update_eq id y y' h1, substForm_update_eq id y y' h2,
        substRel_update_eq id y y' h3, substForm_update_eq id y y' h4',
        substRel_id_bal, substForm_id_bal, substRel_id_bal, substForm_id_bal] at d'
      exact .lboxR ((hp.append_left Δf₀).trans List.perm_middle) (freshLabel_not_mem _)
        ((ih d').perm List.perm_middle .rfl .rfl List.perm_middle)
    | .ldiaL (x := x) (y := y) hp hy d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts_bal hy
      have h2' := not_mem_formLabels_tail_bal hp h2
      have hne : y ≠ x :=
        fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
      let y' := freshLabel (seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf))
      have d' := d.subst (Function.update id y y')
      rw [substRel_cons_bal, substForm_cons_bal, Function.update_self,
        Function.update_of_ne hne.symm,
        substRel_update_eq id y y' h1, substForm_update_eq id y y' h2',
        substRel_update_eq id y y' h3, substForm_update_eq id y y' h4,
        substRel_id_bal, substForm_id_bal, substRel_id_bal, substForm_id_bal] at d'
      exact .ldiaL ((hp.append_left Γf₀).trans List.perm_middle) (freshLabel_not_mem _)
        ((ih d').perm List.perm_middle List.perm_middle .rfl .rfl)
    | .ldiaR hr hf d =>
      exact .ldiaR (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl .rfl .rfl List.perm_middle)
    | .reflPos hm d => exact .reflPos hm ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .symmPos hm hr d =>
      exact .symmPos hm (List.mem_append_right _ hr) ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .symmNeg hm hr d =>
      exact .symmNeg hm (List.mem_append_right _ hr) ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .ccPN hm d1 d2 =>
      exact .ccPN hm ((ih d1).perm List.perm_middle .rfl .rfl .rfl)
        ((ih d2).perm List.perm_middle .rfl .rfl .rfl)
    | .transPos hm ha hb d =>
      exact .transPos hm (List.mem_append_right _ ha) (List.mem_append_right _ hb)
        ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .mixPN hm ha hb d =>
      exact .mixPN hm (List.mem_append_right _ ha) (List.mem_append_right _ hb)
        ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .mixNP hm ha hb d =>
      exact .mixNP hm (List.mem_append_right _ ha) (List.mem_append_right _ hb)
        ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .negNegPos hm ha hb d =>
      exact .negNegPos hm (List.mem_append_right _ ha) (List.mem_append_right _ hb)
        ((ih d).perm List.perm_middle .rfl .rfl .rfl)

/-- Height-preserving left relational weakening admissibility in `G3Bal`. -/
lemma Derives.weakenRelL {K : Type*} {S : Set BalRuleKind} {h : ℕ}
    {a : RelAtom Graph.Sign} {Γr Δr : List (RelAtom Graph.Sign)}
    {Γf Δf : List (LabForm Graph.Sign K)} (hd : Derives S h Γr Γf Δr Δf) :
    Derives S h (a :: Γr) Γf Δr Δf :=
  hd.weaken (Γr₀ := [a]) (Γf₀ := []) (Δr₀ := []) (Δf₀ := [])

/-- Height monotonicity for `G3Bal.Derives`. -/
theorem Derives.mono {K : Type*} {S : Set BalRuleKind} {h h' : ℕ}
    {Γr Δr : List (RelAtom Graph.Sign)} {Γf Δf : List (LabForm Graph.Sign K)}
    (hle : h ≤ h') (hd : Derives S h Γr Γf Δr Δf) : Derives S h' Γr Γf Δr Δf := by
  match hd with
  | .idForm hl hr => exact .idForm hl hr
  | .idRel hl hr => exact .idRel hl hr
  | .botL hl => exact .botL hl
  | .noverPN hm ha hb => exact .noverPN hm ha hb
  | .andL hp d => cases h' with | zero => cases hle | succ _ => exact .andL hp (d.mono (by omega))
  | .andR hp d1 d2 =>
    cases h' with | zero => cases hle | succ _ =>
      exact .andR hp (d1.mono (by omega)) (d2.mono (by omega))
  | .orL hp d1 d2 =>
    cases h' with | zero => cases hle | succ _ =>
      exact .orL hp (d1.mono (by omega)) (d2.mono (by omega))
  | .orR hp d => cases h' with | zero => cases hle | succ _ => exact .orR hp (d.mono (by omega))
  | .impL hp d1 d2 =>
    cases h' with | zero => cases hle | succ _ =>
      exact .impL hp (d1.mono (by omega)) (d2.mono (by omega))
  | .impR hp d => cases h' with | zero => cases hle | succ _ => exact .impR hp (d.mono (by omega))
  | .negL hp d => cases h' with | zero => cases hle | succ _ => exact .negL hp (d.mono (by omega))
  | .negR hp d => cases h' with | zero => cases hle | succ _ => exact .negR hp (d.mono (by omega))
  | .rboxL hr hf d =>
    cases h' with | zero => cases hle | succ _ => exact .rboxL hr hf (d.mono (by omega))
  | .rboxR hp hy d =>
    cases h' with | zero => cases hle | succ _ => exact .rboxR hp hy (d.mono (by omega))
  | .rdiaL hp hy d =>
    cases h' with | zero => cases hle | succ _ => exact .rdiaL hp hy (d.mono (by omega))
  | .rdiaR hr hf d =>
    cases h' with | zero => cases hle | succ _ => exact .rdiaR hr hf (d.mono (by omega))
  | .lboxL hr hf d =>
    cases h' with | zero => cases hle | succ _ => exact .lboxL hr hf (d.mono (by omega))
  | .lboxR hp hy d =>
    cases h' with | zero => cases hle | succ _ => exact .lboxR hp hy (d.mono (by omega))
  | .ldiaL hp hy d =>
    cases h' with | zero => cases hle | succ _ => exact .ldiaL hp hy (d.mono (by omega))
  | .ldiaR hr hf d =>
    cases h' with | zero => cases hle | succ _ => exact .ldiaR hr hf (d.mono (by omega))
  | .reflPos hm d =>
    cases h' with | zero => cases hle | succ _ => exact .reflPos hm (d.mono (by omega))
  | .symmPos hm hr d =>
    cases h' with | zero => cases hle | succ _ => exact .symmPos hm hr (d.mono (by omega))
  | .symmNeg hm hr d =>
    cases h' with | zero => cases hle | succ _ => exact .symmNeg hm hr (d.mono (by omega))
  | .ccPN hm d1 d2 =>
    cases h' with | zero => cases hle | succ _ =>
      exact .ccPN hm (d1.mono (by omega)) (d2.mono (by omega))
  | .transPos hm ha hb d =>
    cases h' with | zero => cases hle | succ _ => exact .transPos hm ha hb (d.mono (by omega))
  | .mixPN hm ha hb d =>
    cases h' with | zero => cases hle | succ _ => exact .mixPN hm ha hb (d.mono (by omega))
  | .mixNP hm ha hb d =>
    cases h' with | zero => cases hle | succ _ => exact .mixNP hm ha hb (d.mono (by omega))
  | .negNegPos hm ha hb d =>
    cases h' with | zero => cases hle | succ _ => exact .negNegPos hm ha hb (d.mono (by omega))

/-- Identity expansion in `G3Bal.Derives` for arbitrary formulas. -/
theorem Derives.id {K : Type*} {S : Set BalRuleKind} :
    ∀ (A : BiModalFormula Graph.Sign K) {Γr Δr : List (RelAtom Graph.Sign)}
      {Γf Δf : List (LabForm Graph.Sign K)} {x : ℕ},
      (x, A) ∈ Γf → (x, A) ∈ Δf → ∃ h, Derives S h Γr Γf Δr Δf
  | .var _, _, _, _, _, _, hL, hR => ⟨0, .idForm hL hR⟩
  | .bot, _, _, _, _, _, hL, _ => ⟨0, .botL hL⟩
  | .neg B, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem_bal hL
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem_bal hR
    obtain ⟨h, d⟩ := Derives.id B (Γr := Γr) (Δr := Δr)
      (Γf := (x, B) :: lL) (Δf := (x, B) :: lR) List.mem_cons_self List.mem_cons_self
    exact ⟨h + 2, .negR hpR (.negL (perm_swap_two_cons_bal hpL) d)⟩
  | .and B C, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem_bal hL
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem_bal hR
    obtain ⟨hB, dB⟩ := Derives.id B (Γr := Γr) (Δr := Δr)
      (Γf := (x, B) :: (x, C) :: lL) (Δf := (x, B) :: lR)
      List.mem_cons_self List.mem_cons_self
    obtain ⟨hC, dC⟩ := Derives.id C (Γr := Γr) (Δr := Δr)
      (Γf := (x, B) :: (x, C) :: lL) (Δf := (x, C) :: lR)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    exact ⟨max hB hC + 2, .andR hpR
      (.andL hpL (dB.mono (le_max_left _ _)))
      (.andL hpL (dC.mono (le_max_right _ _)))⟩
  | .or B C, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem_bal hL
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem_bal hR
    obtain ⟨hB, dB⟩ := Derives.id B (Γr := Γr) (Δr := Δr)
      (Γf := (x, B) :: lL) (Δf := (x, B) :: (x, C) :: lR)
      List.mem_cons_self List.mem_cons_self
    obtain ⟨hC, dC⟩ := Derives.id C (Γr := Γr) (Δr := Δr)
      (Γf := (x, C) :: lL) (Δf := (x, B) :: (x, C) :: lR)
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨max hB hC + 2, .orL hpL
      (.orR hpR (dB.mono (le_max_left _ _)))
      (.orR hpR (dC.mono (le_max_right _ _)))⟩
  | .imp B C, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem_bal hL
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem_bal hR
    obtain ⟨hB, dB⟩ := Derives.id B (Γr := Γr) (Δr := Δr)
      (Γf := (x, B) :: lL) (Δf := (x, B) :: (x, C) :: lR)
      List.mem_cons_self List.mem_cons_self
    obtain ⟨hC, dC⟩ := Derives.id C (Γr := Γr) (Δr := Δr)
      (Γf := (x, C) :: (x, B) :: lL) (Δf := (x, C) :: lR)
      List.mem_cons_self List.mem_cons_self
    exact ⟨max hB hC + 2, .impR hpR (.impL (perm_swap_two_cons_bal hpL)
      (dB.mono (le_max_left _ _)) (dC.mono (le_max_right _ _)))⟩
  | .rbox i B, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem_bal hR
    let y := freshLabel (seqLabels Γr Γf Δr Δf)
    obtain ⟨h, d⟩ := Derives.id B (Γr := (x, i, y) :: Γr) (Δr := Δr)
      (Γf := (y, B) :: Γf) (Δf := (y, B) :: lR)
      List.mem_cons_self List.mem_cons_self
    exact ⟨h + 2, .rboxR hpR (freshLabel_not_mem _) (.rboxL List.mem_cons_self hL d)⟩
  | .rdia i B, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem_bal hL
    let y := freshLabel (seqLabels Γr Γf Δr Δf)
    obtain ⟨h, d⟩ := Derives.id B (Γr := (x, i, y) :: Γr) (Δr := Δr)
      (Γf := (y, B) :: lL) (Δf := (y, B) :: Δf)
      List.mem_cons_self List.mem_cons_self
    exact ⟨h + 2, .rdiaL hpL (freshLabel_not_mem _) (.rdiaR List.mem_cons_self hR d)⟩
  | .lbox i B, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lR, hpR⟩ := perm_cons_erase_mem_bal hR
    let y := freshLabel (seqLabels Γr Γf Δr Δf)
    obtain ⟨h, d⟩ := Derives.id B (Γr := (y, i, x) :: Γr) (Δr := Δr)
      (Γf := (y, B) :: Γf) (Δf := (y, B) :: lR)
      List.mem_cons_self List.mem_cons_self
    exact ⟨h + 2, .lboxR hpR (freshLabel_not_mem _) (.lboxL List.mem_cons_self hL d)⟩
  | .ldia i B, Γr, Δr, Γf, Δf, x, hL, hR => by
    obtain ⟨lL, hpL⟩ := perm_cons_erase_mem_bal hL
    let y := freshLabel (seqLabels Γr Γf Δr Δf)
    obtain ⟨h, d⟩ := Derives.id B (Γr := (y, i, x) :: Γr) (Δr := Δr)
      (Γf := (y, B) :: lL) (Δf := (y, B) :: Δf)
      List.mem_cons_self List.mem_cons_self
    exact ⟨h + 2, .ldiaL hpL (freshLabel_not_mem _) (.ldiaR List.mem_cons_self hR d)⟩

/-- Admissibility of the collusive rule for `.pos` in `G3Bal` under `.symmPos` and `.transPos`.
-/
theorem Derives.collusivePos {K : Type*} {S : Set BalRuleKind}
    (hs : BalRuleKind.symmPos ∈ S) (ht : BalRuleKind.transPos ∈ S)
    {h : ℕ} {x x' y z : ℕ} {Γr Δr : List (RelAtom Graph.Sign)}
    {Γf Δf : List (LabForm Graph.Sign K)}
    (ha : (x, Graph.Sign.pos, y) ∈ Γr) (hb : (x', Graph.Sign.pos, y) ∈ Γr)
    (hc : (x, Graph.Sign.pos, z) ∈ Γr)
    (d : Derives S h ((x', Graph.Sign.pos, z) :: Γr) Γf Δr Δf) :
    Derives S (h + 3) Γr Γf Δr Δf := by
  have d1 : Derives S h ((x', Graph.Sign.pos, z) :: (x', Graph.Sign.pos, x) ::
      (y, Graph.Sign.pos, x) :: Γr) Γf Δr Δf :=
    (d.weaken (Γr₀ := [(x', Graph.Sign.pos, x), (y, Graph.Sign.pos, x)])
      (Γf₀ := []) (Δr₀ := []) (Δf₀ := [])).perm List.perm_middle .rfl .rfl .rfl
  exact .symmPos hs ha (.transPos ht (List.mem_cons_of_mem _ hb) List.mem_cons_self
    (.transPos ht List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)) d1))

/-- Admissibility of the collusive rule for `.neg` in `G3Bal` under `.symmNeg`, `.negNegPos`, and
`.mixPN`. -/
theorem Derives.collusiveNeg {K : Type*} {S : Set BalRuleKind}
    (hs : BalRuleKind.symmNeg ∈ S) (hnn : BalRuleKind.negNegPos ∈ S) (hmp : BalRuleKind.mixPN ∈ S)
    {h : ℕ} {x x' y z : ℕ} {Γr Δr : List (RelAtom Graph.Sign)}
    {Γf Δf : List (LabForm Graph.Sign K)}
    (ha : (x, Graph.Sign.neg, y) ∈ Γr) (hb : (x', Graph.Sign.neg, y) ∈ Γr)
    (hc : (x, Graph.Sign.neg, z) ∈ Γr)
    (d : Derives S h ((x', Graph.Sign.neg, z) :: Γr) Γf Δr Δf) :
    Derives S (h + 3) Γr Γf Δr Δf := by
  have d1 : Derives S h ((x', Graph.Sign.neg, z) :: (x', Graph.Sign.pos, x) ::
      (y, Graph.Sign.neg, x) :: Γr) Γf Δr Δf :=
    (d.weaken (Γr₀ := [(x', Graph.Sign.pos, x), (y, Graph.Sign.neg, x)])
      (Γf₀ := []) (Δr₀ := []) (Δf₀ := [])).perm List.perm_middle .rfl .rfl .rfl
  exact .symmNeg hs ha (.negNegPos hnn (List.mem_cons_of_mem _ hb) List.mem_cons_self
    (.mixPN hmp List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)) d1))

/-- Direct derivation of the collusive sequent for `.pos` in `G3Bal psaWeakRules`. -/
theorem derives_collusive_pos {K : Type*} (x x' y z : ℕ) :
    ∃ h, Derives (K := K) psaWeakRules h
      [(x, .pos, y), (x', .pos, y), (x, .pos, z)] [] [(x', .pos, z)] [] :=
  ⟨3, Derives.collusivePos (by simp [psaWeakRules]) (by simp [psaWeakRules])
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (.idRel List.mem_cons_self List.mem_cons_self)⟩

/-- Direct derivation of the collusive sequent for `.neg` in `G3Bal psaStrongRules`. -/
theorem derives_collusive_neg {K : Type*} (x x' y z : ℕ) :
    ∃ h, Derives (K := K) psaStrongRules h
      [(x, .neg, y), (x', .neg, y), (x, .neg, z)] [] [(x', .neg, z)] [] :=
  ⟨3, Derives.collusiveNeg (by simp [psaStrongRules, psaWeakRules]) (by simp [psaStrongRules])
    (by simp [psaStrongRules, psaWeakRules])
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (.idRel List.mem_cons_self List.mem_cons_self)⟩

/-- Modal axiom $\axC$ for `.pos` is derivable in `G3Bal psaWeakRules`. -/
theorem derives_axiomC_pos {K : Type*} (x : ℕ) (A : BiModalFormula Graph.Sign K) :
    ∃ h, Derives psaWeakRules h [] [] []
      [(x, (((A.rbox .pos).ldia .pos).rdia .pos).imp (A.rbox .pos))] := by
  let y := freshLabel (seqLabels ([] : List (RelAtom Graph.Sign))
    [(x, ((A.rbox .pos).ldia .pos).rdia .pos)] [] [(x, A.rbox .pos)])
  let z := freshLabel (seqLabels [(x, .pos, y)]
    [(x, ((A.rbox .pos).ldia .pos).rdia .pos)] [] [(y, A)])
  let x' := freshLabel (seqLabels [(x, .pos, z), (x, .pos, y)]
    [(z, (A.rbox .pos).ldia .pos)] [] [(y, A)])
  obtain ⟨h0, d0⟩ := Derives.id A (S := psaWeakRules)
    (Γr := [(x', .pos, y), (x', .pos, z), (x, .pos, z), (x, .pos, y)])
    (Γf := [(y, A), (x', A.rbox .pos)]) (Δr := []) (Δf := [(y, A)])
    List.mem_cons_self List.mem_cons_self
  exact ⟨h0 + 8, .impR .rfl (.rboxR .rfl (freshLabel_not_mem _)
    (.rdiaL .rfl (freshLabel_not_mem _) (.ldiaL .rfl (freshLabel_not_mem _)
      (Derives.collusivePos (by simp [psaWeakRules]) (by simp [psaWeakRules])
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (.rboxL List.mem_cons_self List.mem_cons_self d0)))))⟩

/-- Modal axiom $\axC$ for `.neg` is derivable in `G3Bal psaStrongRules`. -/
theorem derives_axiomC_neg {K : Type*} (x : ℕ) (A : BiModalFormula Graph.Sign K) :
    ∃ h, Derives psaStrongRules h [] [] []
      [(x, (((A.rbox .neg).ldia .neg).rdia .neg).imp (A.rbox .neg))] := by
  let y := freshLabel (seqLabels ([] : List (RelAtom Graph.Sign))
    [(x, ((A.rbox .neg).ldia .neg).rdia .neg)] [] [(x, A.rbox .neg)])
  let z := freshLabel (seqLabels [(x, .neg, y)]
    [(x, ((A.rbox .neg).ldia .neg).rdia .neg)] [] [(y, A)])
  let x' := freshLabel (seqLabels [(x, .neg, z), (x, .neg, y)]
    [(z, (A.rbox .neg).ldia .neg)] [] [(y, A)])
  obtain ⟨h0, d0⟩ := Derives.id A (S := psaStrongRules)
    (Γr := [(x', .neg, y), (x', .neg, z), (x, .neg, z), (x, .neg, y)])
    (Γf := [(y, A), (x', A.rbox .neg)]) (Δr := []) (Δf := [(y, A)])
    List.mem_cons_self List.mem_cons_self
  exact ⟨h0 + 8, .impR .rfl (.rboxR .rfl (freshLabel_not_mem _)
    (.rdiaL .rfl (freshLabel_not_mem _) (.ldiaL .rfl (freshLabel_not_mem _)
      (Derives.collusiveNeg (by simp [psaStrongRules, psaWeakRules]) (by simp [psaStrongRules])
        (by simp [psaStrongRules, psaWeakRules])
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (.rboxL List.mem_cons_self List.mem_cons_self d0)))))⟩

private lemma ofG3CP_gen {K : Type*} {S₁ : Set (RuleKind Graph.Sign)} {S₂ : Set BalRuleKind}
    (h_refl : ∀ i, RuleKind.refl i ∈ S₁ → i = Graph.Sign.pos ∧ BalRuleKind.reflPos ∈ S₂)
    (h_symm : ∀ i, RuleKind.symm i ∈ S₁ →
      (i = Graph.Sign.pos ∧ BalRuleKind.symmPos ∈ S₂) ∨
      (i = Graph.Sign.neg ∧ BalRuleKind.symmNeg ∈ S₂))
    (h_nover : ∀ i j, RuleKind.nover i j ∈ S₁ →
      i = Graph.Sign.pos ∧ j = Graph.Sign.neg ∧ BalRuleKind.noverPN ∈ S₂)
    (h_cc : ∀ i j, RuleKind.cc i j ∈ S₁ →
      i = Graph.Sign.pos ∧ j = Graph.Sign.neg ∧ BalRuleKind.ccPN ∈ S₂)
    (h_col : ∀ {i h' x x' y z Γr Δr} {Γf Δf : List (LabForm Graph.Sign K)},
      RuleKind.collusive i ∈ S₁ →
      (x, i, y) ∈ Γr → (x', i, y) ∈ Γr → (x, i, z) ∈ Γr →
      Derives S₂ h' ((x', i, z) :: Γr) Γf Δr Δf →
      ∃ h'', Derives S₂ h'' Γr Γf Δr Δf)
    (h_tot : ∀ i, RuleKind.total i ∉ S₁) (h_surj : ∀ i, RuleKind.surj i ∉ S₁)
    {h : ℕ} {Γr Δr : List (RelAtom Graph.Sign)} {Γf Δf : List (LabForm Graph.Sign K)}
    (hd : G3CP.Derives S₁ h Γr Γf Δr Δf) :
    ∃ h', Derives S₂ h' Γr Γf Δr Δf := by
  induction hd with
  | idForm hl hr => exact ⟨0, .idForm hl hr⟩
  | idRel hl hr => exact ⟨0, .idRel hl hr⟩
  | botL hl => exact ⟨0, .botL hl⟩
  | andL hp _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .andL hp d'⟩
  | andR hp _ _ ih1 ih2 =>
    obtain ⟨h1', d1'⟩ := ih1; obtain ⟨h2', d2'⟩ := ih2
    exact ⟨max h1' h2' + 1, .andR hp (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩
  | orL hp _ _ ih1 ih2 =>
    obtain ⟨h1', d1'⟩ := ih1; obtain ⟨h2', d2'⟩ := ih2
    exact ⟨max h1' h2' + 1, .orL hp (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩
  | orR hp _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .orR hp d'⟩
  | impL hp _ _ ih1 ih2 =>
    obtain ⟨h1', d1'⟩ := ih1; obtain ⟨h2', d2'⟩ := ih2
    exact ⟨max h1' h2' + 1, .impL hp (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩
  | impR hp _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .impR hp d'⟩
  | negL hp _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .negL hp d'⟩
  | negR hp _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .negR hp d'⟩
  | rboxL hr hf _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .rboxL hr hf d'⟩
  | rboxR hp hy _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .rboxR hp hy d'⟩
  | rdiaL hp hy _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .rdiaL hp hy d'⟩
  | rdiaR hr hf _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .rdiaR hr hf d'⟩
  | lboxL hr hf _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .lboxL hr hf d'⟩
  | lboxR hp hy _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .lboxR hp hy d'⟩
  | ldiaL hp hy _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .ldiaL hp hy d'⟩
  | ldiaR hr hf _ ih => obtain ⟨h', d'⟩ := ih; exact ⟨h' + 1, .ldiaR hr hf d'⟩
  | total hs _ _ _ _ => exact False.elim (h_tot _ hs)
  | surj hs _ _ _ _ => exact False.elim (h_surj _ hs)
  | collusive hs ha hb hc _ ih =>
    obtain ⟨h', d'⟩ := ih
    exact h_col hs ha hb hc d'
  | refl hs _ ih =>
    obtain ⟨rfl, hr'⟩ := h_refl _ hs
    obtain ⟨h', d'⟩ := ih
    exact ⟨h' + 1, .reflPos hr' d'⟩
  | symm hs hr _ ih =>
    obtain ⟨h', d'⟩ := ih
    rcases h_symm _ hs with ⟨rfl, hs'⟩ | ⟨rfl, hs'⟩
    · exact ⟨h' + 1, .symmPos hs' hr d'⟩
    · exact ⟨h' + 1, .symmNeg hs' hr d'⟩
  | nover hs ha hb =>
    obtain ⟨rfl, rfl, hn'⟩ := h_nover _ _ hs
    exact ⟨0, .noverPN hn' ha hb⟩
  | cc hs _ _ ih1 ih2 =>
    obtain ⟨rfl, rfl, hc'⟩ := h_cc _ _ hs
    obtain ⟨h1', d1'⟩ := ih1; obtain ⟨h2', d2'⟩ := ih2
    exact ⟨max h1' h2' + 1, .ccPN hc' (d1'.mono (le_max_left _ _)) (d2'.mono (le_max_right _ _))⟩

/-- Weak-balance rule set in `G3CP` for symmetric signed frames with collusive `.pos`. -/
def weakBalRules : Set (RuleKind Graph.Sign) :=
  {.refl .pos, .symm .pos, .symm .neg, .collusive .pos, .nover .pos .neg, .cc .pos .neg}

/-- Strong-balance rule set in `G3CP` for symmetric signed frames with collusive `.pos` and
`.neg`. -/
def strongBalRules : Set (RuleKind Graph.Sign) :=
  insert (.collusive .neg) weakBalRules

lemma weakBalRules_def :
    weakBalRules =
      {.refl .pos, .symm .pos, .symm .neg, .collusive .pos, .nover .pos .neg, .cc .pos .neg} :=
  rfl

lemma strongBalRules_def : strongBalRules = insert (.collusive .neg) weakBalRules := rfl

/-- Every derivation in `G3CP weakBalRules` is derivable in `G3Bal psaWeakRules`. -/
theorem ofG3CP_weak {K : Type*} {h : ℕ} {Γr Δr : List (RelAtom Graph.Sign)}
    {Γf Δf : List (LabForm Graph.Sign K)} (hd : G3CP.Derives weakBalRules h Γr Γf Δr Δf) :
    ∃ h', Derives psaWeakRules h' Γr Γf Δr Δf :=
  ofG3CP_gen
    (fun i hi ↦ by
      simp only [weakBalRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with h | h | h | h | h | h <;> cases h
      exact ⟨rfl, by simp [psaWeakRules]⟩)
    (fun i hi ↦ by
      simp only [weakBalRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with h | h | h | h | h | h <;> cases h
      · exact Or.inl ⟨rfl, by simp [psaWeakRules]⟩
      · exact Or.inr ⟨rfl, by simp [psaWeakRules]⟩)
    (fun i j hij ↦ by
      simp only [weakBalRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hij
      rcases hij with h | h | h | h | h | h <;> cases h
      exact ⟨rfl, rfl, by simp [psaWeakRules]⟩)
    (fun i j hij ↦ by
      simp only [weakBalRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hij
      rcases hij with h | h | h | h | h | h <;> cases h
      exact ⟨rfl, rfl, by simp [psaWeakRules]⟩)
    (fun {i _ _ _ _ _ _ _ _ _} hi ha hb hc d ↦ by
      simp only [weakBalRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with h | h | h | h | h | h <;> cases h
      exact ⟨_, Derives.collusivePos (by simp [psaWeakRules]) (by simp [psaWeakRules]) ha hb hc d⟩)
    (fun i hi ↦ by simp [weakBalRules] at hi)
    (fun i hi ↦ by simp [weakBalRules] at hi)
    hd

/-- Every derivation in `G3CP strongBalRules` is derivable in `G3Bal psaStrongRules`. -/
theorem ofG3CP_strong {K : Type*} {h : ℕ} {Γr Δr : List (RelAtom Graph.Sign)}
    {Γf Δf : List (LabForm Graph.Sign K)} (hd : G3CP.Derives strongBalRules h Γr Γf Δr Δf) :
    ∃ h', Derives psaStrongRules h' Γr Γf Δr Δf :=
  ofG3CP_gen
    (fun i hi ↦ by
      simp only [strongBalRules, weakBalRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with h | h | h | h | h | h | h <;> cases h
      exact ⟨rfl, by simp [psaStrongRules, psaWeakRules]⟩)
    (fun i hi ↦ by
      simp only [strongBalRules, weakBalRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with h | h | h | h | h | h | h <;> cases h
      · exact Or.inl ⟨rfl, by simp [psaStrongRules, psaWeakRules]⟩
      · exact Or.inr ⟨rfl, by simp [psaStrongRules, psaWeakRules]⟩)
    (fun i j hij ↦ by
      simp only [strongBalRules, weakBalRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hij
      rcases hij with h | h | h | h | h | h | h <;> cases h
      exact ⟨rfl, rfl, by simp [psaStrongRules, psaWeakRules]⟩)
    (fun i j hij ↦ by
      simp only [strongBalRules, weakBalRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hij
      rcases hij with h | h | h | h | h | h | h <;> cases h
      exact ⟨rfl, rfl, by simp [psaStrongRules, psaWeakRules]⟩)
    (fun {i _ _ _ _ _ _ _ _ _} hi ha hb hc d ↦ by
      simp only [strongBalRules, weakBalRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with h | h | h | h | h | h | h <;> cases h
      · exact ⟨_, Derives.collusiveNeg (by simp [psaStrongRules, psaWeakRules])
          (by simp [psaStrongRules]) (by simp [psaStrongRules, psaWeakRules]) ha hb hc d⟩
      · exact ⟨_, Derives.collusivePos (by simp [psaStrongRules, psaWeakRules])
          (by simp [psaStrongRules, psaWeakRules]) ha hb hc d⟩)
    (fun i hi ↦ by simp [strongBalRules, weakBalRules] at hi)
    (fun i hi ↦ by simp [strongBalRules, weakBalRules] at hi)
    hd

end G3Bal

/-- Any collectively connected, symmetric, locally weakly balanced `SignedFrame` satisfies
`G3Bal.FrameSatisfiesRules psaWeakRules`. -/
theorem SignedFrame.balFrameSatisfiesRules_psaWeakRules {X : Type*} {F : SignedFrame X}
    (hsym : F.IsSymm) (hcc : F.IsCollConnected) (hw : F.IsLocalWeakBalanced) :
    G3Bal.FrameSatisfiesRules psaWeakRules F.toSignRel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact F.pos_isRefl
  · intro _; exact F.pos_isSymm
  · intro _; exact hsym
  · intro _; exact F.disjoint_pos_neg
  · intro _ x y; exact hcc x y
  · intro _; exact ⟨fun x y z hxy hyz ↦ (hw x y z).1 ⟨hxy, hyz⟩⟩
  · intro _ x y z hxy hyz; exact (hw x y z).2 (Or.inl ⟨hxy, hyz⟩)
  · intro _ x y z hxy hyz; exact (hw x y z).2 (Or.inr ⟨hxy, hyz⟩)
  · intro h; simp [psaWeakRules] at h

/-- Any collectively connected, symmetric, locally balanced `SignedFrame` satisfies
`G3Bal.FrameSatisfiesRules psaStrongRules`. -/
theorem SignedFrame.balFrameSatisfiesRules_psaStrongRules {X : Type*} {F : SignedFrame X}
    (hsym : F.IsSymm) (hcc : F.IsCollConnected) (hb : F.IsLocalBalanced) :
    G3Bal.FrameSatisfiesRules psaStrongRules F.toSignRel := by
  have bw := F.balFrameSatisfiesRules_psaWeakRules hsym hcc hb.isLocalWeakBalanced
  refine ⟨fun _ ↦ bw.1 (by simp [psaWeakRules]), fun _ ↦ bw.2.1 (by simp [psaWeakRules]),
    fun _ ↦ bw.2.2.1 (by simp [psaWeakRules]), fun _ ↦ bw.2.2.2.1 (by simp [psaWeakRules]),
    fun _ ↦ bw.2.2.2.2.1 (by simp [psaWeakRules]),
    fun _ ↦ bw.2.2.2.2.2.1 (by simp [psaWeakRules]),
    fun _ ↦ bw.2.2.2.2.2.2.1 (by simp [psaWeakRules]),
    fun _ ↦ bw.2.2.2.2.2.2.2.1 (by simp [psaWeakRules]), ?_⟩
  intro _ x y z hxy hyz; exact (hb x y z).1 (Or.inr ⟨hxy, hyz⟩)

end Papers.arxiv_2605_01843
