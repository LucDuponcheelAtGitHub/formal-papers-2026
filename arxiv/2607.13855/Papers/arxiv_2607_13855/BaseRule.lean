module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim T. Waddington, Alexander V.
   Gheorghiu, David J. Pym, "Inferentialist Game Semantics (Extended Abstract)",
   arXiv:2607.13855, https://arxiv.org/abs/2607.13855. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Union

import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

/-!
# Natural Deduction `NJ`, Base Rules, and Bases

Formalization of Gentzen–Prawitz natural deduction `NJ` (eliding `⊤`), atomic base rules
`BaseRule`, and bases `Base` over an arbitrary universe-polymorphic atom carrier `At : Type u`,
following Section 2 and Appendix C of Waddington, Gheorghiu, and Pym (*Inferentialist Game
Semantics*, `arXiv:2607.13855v2`).

## Main declarations

- **Natural deduction `NJ`**: `NJDeriv`, `NJDeriv.mono`, `NJDeriv.weakening`, `NJFinDeriv`,
  `njFinDeriv_def`, `njFinDeriv_iff`, `NJFinDeriv.hyp`, `NJFinDeriv.mono`,
  `NJFinDeriv.weakening`, `njDeriv_iff_intProvable`, `njFinDeriv_iff_intProvable`.
- **Base rules**: `BaseRule`, `BaseRule.mk`, `BaseRule.premisses`, `BaseRule.conclusion`,
  `BaseRule.atom`, `BaseRule.level`, `BaseRule.atoms`, `BaseRule.ext`, `BaseRule.mk_inj`,
  `BaseRule.atom_injective`, `BaseRule.atom_inj`, `BaseRule.inductionOn`,
  `BaseRule.level_lt_of_mem_premisses`, `BaseRule.level_mk_le_succ_iff`,
  `BaseRule.level_mk_empty`, `BaseRule.level_atom`, `BaseRule.mem_atoms_iff`,
  `BaseRule.atoms_mk`, `BaseRule.atoms_atom`, `BaseRule.conclusion_mem_atoms`,
  `BaseRule.atoms_subset_of_mem_premisses`, `BaseRule.instCountable`.
- **Bases**: `Base`, `Base.Extends`, `Base.IsAtMostLevel`, `Base.atoms` and their API lemmas.

## Source correspondence

- `arxiv__2_.tex` (`arXiv:2607.13855v2`):
  - Figure 3 (`\label{fig:nj}`, lines 1395–1417): `NJDeriv`, `NJFinDeriv`,
    `njDeriv_iff_intProvable`, `njFinDeriv_iff_intProvable`.
  - Definition 1 (`\label{def:base-rule}`, lines 247–265): `BaseRule`, `BaseRule.mk`,
    `BaseRule.premisses`, `BaseRule.conclusion`, `BaseRule.atom`, `BaseRule.level`,
    `BaseRule.atoms`, `BaseRule.ext`, `BaseRule.inductionOn`.
  - Definition 2 (`\label{def:base}`, lines 266–269): `Base`, `Base.Extends`,
    `Base.IsAtMostLevel`, `Base.atoms`.
-/

universe u

public section

namespace Papers.arxiv_2607_13855

/-! ### Natural Deduction System `NJ` -/

/-- Natural deduction derivations in Prawitz's system `NJ` for intuitionistic propositional logic
over `IntFormula At` (eliding `⊤`). -/
inductive NJDeriv {At : Type u} : Set (IntFormula At) → IntFormula At → Prop where
  /-- Assumption rule: any formula `φ ∈ Γ` is derivable from `Γ`. -/
  | hyp {Γ φ} : φ ∈ Γ → NJDeriv Γ φ
  /-- Falsum elimination (`⊥E`): from `Γ ⊢ ⊥`, infer `Γ ⊢ φ`. -/
  | botElim {Γ φ} : NJDeriv Γ .bot → NJDeriv Γ φ
  /-- Conjunction introduction (`∧I`): from `Γ ⊢ φ` and `Γ ⊢ ψ`, infer `Γ ⊢ φ ∧ ψ`. -/
  | andIntro {Γ φ ψ} : NJDeriv Γ φ → NJDeriv Γ ψ → NJDeriv Γ (.and φ ψ)
  /-- Conjunction left elimination (`∧E_L`): from `Γ ⊢ φ ∧ ψ`, infer `Γ ⊢ φ`. -/
  | andElimLeft {Γ φ ψ} : NJDeriv Γ (.and φ ψ) → NJDeriv Γ φ
  /-- Conjunction right elimination (`∧E_R`): from `Γ ⊢ φ ∧ ψ`, infer `Γ ⊢ ψ`. -/
  | andElimRight {Γ φ ψ} : NJDeriv Γ (.and φ ψ) → NJDeriv Γ ψ
  /-- Disjunction left introduction (`∨I_L`): from `Γ ⊢ φ`, infer `Γ ⊢ φ ∨ ψ`. -/
  | orIntroLeft {Γ φ ψ} : NJDeriv Γ φ → NJDeriv Γ (.or φ ψ)
  /-- Disjunction right introduction (`∨I_R`): from `Γ ⊢ ψ`, infer `Γ ⊢ φ ∨ ψ`. -/
  | orIntroRight {Γ φ ψ} : NJDeriv Γ ψ → NJDeriv Γ (.or φ ψ)
  /-- Disjunction elimination (`∨E`): from `Γ ⊢ φ ∨ ψ`, `Γ, φ ⊢ χ`, and `Γ, ψ ⊢ χ`, infer
  `Γ ⊢ χ`. -/
  | orElim {Γ φ ψ χ} :
      NJDeriv Γ (.or φ ψ) → NJDeriv (insert φ Γ) χ → NJDeriv (insert ψ Γ) χ → NJDeriv Γ χ
  /-- Implication introduction (`⊃I`): from `Γ, φ ⊢ ψ`, infer `Γ ⊢ φ → ψ`. -/
  | impIntro {Γ φ ψ} : NJDeriv (insert φ Γ) ψ → NJDeriv Γ (.imp φ ψ)
  /-- Implication elimination (`⊃E`): from `Γ ⊢ φ` and `Γ ⊢ φ → ψ`, infer `Γ ⊢ ψ`. -/
  | impElim {Γ φ ψ} : NJDeriv Γ φ → NJDeriv Γ (.imp φ ψ) → NJDeriv Γ ψ

namespace NJDeriv

/-- Monotonicity (structural weakening) of `NJDeriv` under context inclusion `Γ ⊆ Δ`. -/
theorem mono {At : Type u} {Γ Δ : Set (IntFormula At)} {φ : IntFormula At}
    (hsub : Γ ⊆ Δ) (h : NJDeriv Γ φ) : NJDeriv Δ φ := by
  induction h generalizing Δ with
  | hyp hmem => exact .hyp (hsub hmem)
  | botElim _ ih => exact .botElim (ih hsub)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ hsub) (ih₂ hsub)
  | andElimLeft _ ih => exact .andElimLeft (ih hsub)
  | andElimRight _ ih => exact .andElimRight (ih hsub)
  | orIntroLeft _ ih => exact .orIntroLeft (ih hsub)
  | orIntroRight _ ih => exact .orIntroRight (ih hsub)
  | orElim _ _ _ ih₀ ih₁ ih₂ =>
      exact .orElim (ih₀ hsub) (ih₁ (Set.insert_subset_insert hsub))
        (ih₂ (Set.insert_subset_insert hsub))
  | impIntro _ ih => exact .impIntro (ih (Set.insert_subset_insert hsub))
  | impElim _ _ ih₁ ih₂ => exact .impElim (ih₁ hsub) (ih₂ hsub)

/-- Single-assumption weakening for `NJDeriv`. -/
theorem weakening {At : Type u} {Γ : Set (IntFormula At)} {φ ψ : IntFormula At}
    (h : NJDeriv Γ ψ) : NJDeriv (insert φ Γ) ψ :=
  h.mono (Set.subset_insert φ Γ)

end NJDeriv

/-- Finite-context natural deduction provability `NJFinDeriv Γ φ` (`Γ ⊢_NJ φ` for `Γ : Finset`). -/
def NJFinDeriv {At : Type u} (Γ : Finset (IntFormula At)) (φ : IntFormula At) : Prop :=
  NJDeriv (↑Γ) φ

/-- Definitional unfolding of `NJFinDeriv`. -/
lemma njFinDeriv_def {At : Type u} (Γ : Finset (IntFormula At)) (φ : IntFormula At) :
    NJFinDeriv Γ φ = NJDeriv (↑Γ) φ := by rfl

/-- Characterization of `NJFinDeriv Γ φ` in terms of `NJDeriv (↑Γ) φ`. -/
@[simp] lemma njFinDeriv_iff {At : Type u} {Γ : Finset (IntFormula At)} {φ : IntFormula At} :
    NJFinDeriv Γ φ ↔ NJDeriv (↑Γ) φ := Iff.rfl

namespace NJFinDeriv

/-- Assumption rule for `NJFinDeriv`. -/
theorem hyp {At : Type u} {Γ : Finset (IntFormula At)} {φ : IntFormula At}
    (h : φ ∈ Γ) : NJFinDeriv Γ φ :=
  NJDeriv.hyp (Finset.mem_coe.mpr h)

/-- Monotonicity of `NJFinDeriv` under `Finset` inclusion `Γ ⊆ Δ`. -/
theorem mono {At : Type u} {Γ Δ : Finset (IntFormula At)} {φ : IntFormula At}
    (hsub : Γ ⊆ Δ) (h : NJFinDeriv Γ φ) : NJFinDeriv Δ φ :=
  NJDeriv.mono (Finset.coe_subset.mpr hsub) h

/-- Single-assumption weakening for `NJFinDeriv`. -/
theorem weakening {At : Type u} [DecidableEq At] {Γ : Finset (IntFormula At)}
    {φ ψ : IntFormula At} (h : NJFinDeriv Γ ψ) : NJFinDeriv (insert φ Γ) ψ :=
  h.mono (Finset.subset_insert φ Γ)

end NJFinDeriv

/-- Natural deduction `NJDeriv Γ φ` is equivalent to Hilbert provability `IntProvable Γ φ`. -/
theorem njDeriv_iff_intProvable {At : Type u} {Γ : Set (IntFormula At)} {φ : IntFormula At} :
    NJDeriv Γ φ ↔ IntProvable Γ φ := by
  constructor
  · intro h
    induction h with
    | hyp hmem => exact .hyp hmem
    | botElim _ ih => exact .mp (.axEFQ _) ih
    | andIntro _ _ ih₁ ih₂ => exact IntProvable.and_intro ih₁ ih₂
    | andElimLeft _ ih => exact IntProvable.and_elim_left ih
    | andElimRight _ ih => exact IntProvable.and_elim_right ih
    | orIntroLeft _ ih => exact .mp (.axD1 _ _) ih
    | orIntroRight _ ih => exact .mp (.axD2 _ _) ih
    | orElim _ _ _ ih₀ ih₁ ih₂ =>
        exact IntProvable.or_elim (IntProvable.insert_iff.mp ih₁)
          (IntProvable.insert_iff.mp ih₂) ih₀
    | impIntro _ ih => exact IntProvable.insert_iff.mp ih
    | impElim _ _ ih₁ ih₂ => exact .mp ih₂ ih₁
  · intro h
    induction h with
    | hyp hmem => exact .hyp hmem
    | mp _ _ ih₁ ih₂ => exact .impElim ih₂ ih₁
    | axI1 a b =>
        exact .impIntro (.impIntro (.hyp (Set.mem_insert_of_mem b (Set.mem_insert a Γ))))
    | axI2 a b c =>
        refine .impIntro (.impIntro (.impIntro ?_))
        have ha : a ∈ insert a (insert (a.imp b) (insert (a.imp (b.imp c)) Γ)) :=
          Set.mem_insert a _
        have hab : a.imp b ∈ insert a (insert (a.imp b) (insert (a.imp (b.imp c)) Γ)) :=
          Set.mem_insert_of_mem a (Set.mem_insert _ _)
        have habc :
            a.imp (b.imp c) ∈ insert a (insert (a.imp b) (insert (a.imp (b.imp c)) Γ)) :=
          Set.mem_insert_of_mem a (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        exact .impElim (.impElim (.hyp ha) (.hyp hab)) (.impElim (.hyp ha) (.hyp habc))
    | axC1 a b => exact .impIntro (.andElimLeft (.hyp (Set.mem_insert _ _)))
    | axC2 a b => exact .impIntro (.andElimRight (.hyp (Set.mem_insert _ _)))
    | axC3 a b =>
        exact .impIntro (.impIntro
          (.andIntro (.hyp (Set.mem_insert_of_mem b (Set.mem_insert a Γ)))
            (.hyp (Set.mem_insert b _))))
    | axD1 a b => exact .impIntro (.orIntroLeft (.hyp (Set.mem_insert _ _)))
    | axD2 a b => exact .impIntro (.orIntroRight (.hyp (Set.mem_insert _ _)))
    | axD3 a b c =>
        refine .impIntro (.impIntro (.impIntro ?_))
        have hor : a.or b ∈ insert (a.or b) (insert (b.imp c) (insert (a.imp c) Γ)) :=
          Set.mem_insert _ _
        have hbc : b.imp c ∈ insert (a.or b) (insert (b.imp c) (insert (a.imp c) Γ)) :=
          Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        have hac : a.imp c ∈ insert (a.or b) (insert (b.imp c) (insert (a.imp c) Γ)) :=
          Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        exact .orElim (.hyp hor)
          (.impElim (.hyp (Set.mem_insert a _)) (.hyp (Set.mem_insert_of_mem a hac)))
          (.impElim (.hyp (Set.mem_insert b _)) (.hyp (Set.mem_insert_of_mem b hbc)))
    | axEFQ a => exact .impIntro (.botElim (.hyp (Set.mem_insert _ _)))

/-- Finite-context equivalence between `NJFinDeriv Γ φ` and `IntProvable (↑Γ) φ`. -/
theorem njFinDeriv_iff_intProvable {At : Type u} {Γ : Finset (IntFormula At)}
    {φ : IntFormula At} : NJFinDeriv Γ φ ↔ IntProvable (↑Γ) φ :=
  njDeriv_iff_intProvable

/-! ### Base Rules -/

private inductive RawRule (At : Type u) : Type u where
  | mk (premisses : List (RawRule At)) (conclusion : At) : RawRule At

private def RawRule.conclusion {At : Type u} : RawRule At → At
  | .mk _ c => c

private def RawRule.depth {At : Type u} : RawRule At → ℕ
  | .mk l _ => l.foldr (fun x m ↦ max (x.depth + 1) m) 0

private lemma RawRule.depth_mk_nil {At : Type u} (c : At) : (RawRule.mk [] c).depth = 0 := by
  rw [RawRule.depth]; rfl

private lemma RawRule.depth_mk_cons {At : Type u} (x : RawRule At) (l : List (RawRule At))
    (c : At) :
    (RawRule.mk (x :: l) c).depth = max (x.depth + 1) (RawRule.mk l c).depth := by
  rw [RawRule.depth, RawRule.depth]; rfl

private lemma RawRule.depth_lt_of_mem {At : Type u} {x : RawRule At}
    {l : List (RawRule At)} {c : At} (hx : x ∈ l) : x.depth < (RawRule.mk l c).depth := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
      rw [RawRule.depth_mk_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (ih ht) (Nat.le_max_right _ _)

private lemma RawRule.depth_mk_le_iff {At : Type u} {l : List (RawRule At)} {c : At}
    {n : ℕ} : (RawRule.mk l c).depth ≤ n + 1 ↔ ∀ x ∈ l, x.depth ≤ n := by
  induction l with
  | nil => simp [RawRule.depth_mk_nil]
  | cons a t ih =>
      rw [RawRule.depth_mk_cons, max_le_iff, Nat.succ_le_succ_iff, ih]
      simp [List.mem_cons]

private lemma RawRule.eq_nil_of_depth_zero {At : Type u} {l : List (RawRule At)} {c : At}
    (h : (RawRule.mk l c).depth = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons x t =>
      have hlt := RawRule.depth_lt_of_mem (x := x) (l := x :: t) (c := c) List.mem_cons_self
      omega

private lemma RawRule.induction {At : Type u} {motive : RawRule At → Prop}
    (h : ∀ (l : List (RawRule At)) (c : At), (∀ x ∈ l, motive x) → motive (.mk l c))
    (r : RawRule At) : motive r := by
  have aux : ∀ n (r : RawRule At), r.depth = n → motive r := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rintro ⟨l, c⟩ hr
        exact h l c fun x hx ↦ ih x.depth (hr ▸ RawRule.depth_lt_of_mem hx) x rfl
  exact aux r.depth r rfl

private def RawRule.Equiv {At : Type u} : RawRule At → RawRule At → Prop
  | .mk l₁ c₁, .mk l₂ c₂ =>
      c₁ = c₂ ∧ (∀ x ∈ l₁, ∃ y ∈ l₂, RawRule.Equiv x y) ∧
        (∀ y ∈ l₂, ∃ x : { x : RawRule At // x ∈ l₁ }, RawRule.Equiv x.1 y)
termination_by r₁ _ => r₁.depth
decreasing_by
  · exact RawRule.depth_lt_of_mem ‹_›
  · exact RawRule.depth_lt_of_mem x.2

private lemma RawRule.equiv_mk_iff {At : Type u} {l₁ l₂ : List (RawRule At)} {c₁ c₂ : At} :
    RawRule.Equiv (.mk l₁ c₁) (.mk l₂ c₂) ↔
      c₁ = c₂ ∧ (∀ x ∈ l₁, ∃ y ∈ l₂, RawRule.Equiv x y) ∧
        (∀ y ∈ l₂, ∃ x ∈ l₁, RawRule.Equiv x y) := by
  rw [RawRule.Equiv]
  simp only [Subtype.exists, exists_prop]

private lemma RawRule.Equiv.refl {At : Type u} (r : RawRule At) : RawRule.Equiv r r := by
  induction r using RawRule.induction with
  | h l c ih =>
      rw [RawRule.equiv_mk_iff]
      exact ⟨rfl, fun x hx ↦ ⟨x, hx, ih x hx⟩, fun x hx ↦ ⟨x, hx, ih x hx⟩⟩

private lemma RawRule.Equiv.symm {At : Type u} {r₁ r₂ : RawRule At}
    (h : RawRule.Equiv r₁ r₂) : RawRule.Equiv r₂ r₁ := by
  induction r₁ using RawRule.induction generalizing r₂ with
  | h l₁ c₁ ih =>
      rcases r₂ with ⟨l₂, c₂⟩
      rw [RawRule.equiv_mk_iff] at h ⊢
      rcases h with ⟨hc, h₁₂, h₂₁⟩
      exact ⟨hc.symm,
        fun y hy ↦ let ⟨x, hx, hxy⟩ := h₂₁ y hy; ⟨x, hx, ih x hx hxy⟩,
        fun x hx ↦ let ⟨y, hy, hxy⟩ := h₁₂ x hx; ⟨y, hy, ih x hx hxy⟩⟩

private lemma RawRule.Equiv.trans {At : Type u} {r₁ r₂ r₃ : RawRule At}
    (h₁₂ : RawRule.Equiv r₁ r₂) (h₂₃ : RawRule.Equiv r₂ r₃) : RawRule.Equiv r₁ r₃ := by
  induction r₁ using RawRule.induction generalizing r₂ r₃ with
  | h l₁ c₁ ih =>
      rcases r₂ with ⟨l₂, c₂⟩
      rcases r₃ with ⟨l₃, c₃⟩
      rw [RawRule.equiv_mk_iff] at h₁₂ h₂₃ ⊢
      rcases h₁₂ with ⟨hc₁₂, hf₁₂, hb₁₂⟩
      rcases h₂₃ with ⟨hc₂₃, hf₂₃, hb₂₃⟩
      refine ⟨hc₁₂.trans hc₂₃, ?_, ?_⟩
      · intro x hx
        rcases hf₁₂ x hx with ⟨y, hy, hxy⟩
        rcases hf₂₃ y hy with ⟨z, hz, hyz⟩
        exact ⟨z, hz, ih x hx hxy hyz⟩
      · intro z hz
        rcases hb₂₃ z hz with ⟨y, hy, hyz⟩
        rcases hb₁₂ y hy with ⟨x, hx, hxy⟩
        exact ⟨x, hx, ih x hx hxy hyz⟩

private lemma RawRule.Equiv.depth_eq {At : Type u} {r₁ r₂ : RawRule At}
    (h : RawRule.Equiv r₁ r₂) : r₁.depth = r₂.depth := by
  have hle : ∀ {a b : RawRule At}, RawRule.Equiv a b → a.depth ≤ b.depth := by
    intro a
    induction a using RawRule.induction with
    | h l₁ c₁ ih =>
        rintro ⟨l₂, c₂⟩ hab
        rw [RawRule.equiv_mk_iff] at hab
        have hstep : ∀ l : List (RawRule At),
            (∀ x ∈ l, x.depth < (RawRule.mk l₂ c₂).depth) →
            (RawRule.mk l c₁).depth ≤ (RawRule.mk l₂ c₂).depth := by
          intro l hl
          induction l with
          | nil => rw [RawRule.depth_mk_nil]; exact Nat.zero_le _
          | cons a t iht =>
              rw [RawRule.depth_mk_cons]
              exact max_le (hl a List.mem_cons_self)
                (iht fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
        refine hstep l₁ fun x hx ↦ ?_
        rcases hab.2.1 x hx with ⟨y, hy, hxy⟩
        exact lt_of_le_of_lt (ih x hx hxy) (RawRule.depth_lt_of_mem hy)
  exact le_antisymm (hle h) (hle (RawRule.Equiv.symm h))

private def rawRuleSetoid (At : Type u) : Setoid (RawRule At) where
  r := RawRule.Equiv
  iseqv := ⟨RawRule.Equiv.refl, RawRule.Equiv.symm, RawRule.Equiv.trans⟩

/-- Finite-set-branching atomic base rule `⟨Q, r⟩` over atom carrier `At`, identifying
`⟨∅, r⟩` with the `0`th-level rule `⟨r⟩`. -/
def BaseRule (At : Type u) : Type u := Quotient (rawRuleSetoid At)

private noncomputable def finsetOfList {α : Type u} (l : List α) : Finset α :=
  @List.toFinset α (Classical.decEq α) l

private lemma mem_finsetOfList_iff {α : Type u} {l : List α} {a : α} :
    a ∈ finsetOfList l ↔ a ∈ l :=
  @List.mem_toFinset α (Classical.decEq α) l a

private noncomputable def multisetOut {α : Type u} (m : Multiset α) : List α :=
  @Quotient.out (List α) (List.isSetoid α) m

private lemma mem_multisetOut_iff {α : Type u} {s : Finset α} {a : α} :
    a ∈ multisetOut s.1 ↔ a ∈ s := by
  have hq : (multisetOut s.1 : Multiset α) = s.1 := by
    rw [← Multiset.quot_mk_to_coe]
    exact @Quotient.out_eq (List α) (List.isSetoid α) s.1
  rw [← Multiset.mem_coe, hq]
  rfl

private def mkRaw {At : Type u} (r : RawRule At) : BaseRule At :=
  Quotient.mk (rawRuleSetoid At) r

private noncomputable def rawPremisses {At : Type u} : RawRule At → Finset (BaseRule At)
  | .mk l _ => finsetOfList (l.map mkRaw)

private lemma mem_rawPremisses_iff {At : Type u} {l : List (RawRule At)} {c : At}
    {σ : BaseRule At} :
    σ ∈ rawPremisses (.mk l c) ↔ ∃ x ∈ l, Quotient.mk (rawRuleSetoid At) x = σ := by
  rw [rawPremisses, mem_finsetOfList_iff, List.mem_map]
  rfl

private lemma rawPremisses_congr {At : Type u} {r₁ r₂ : RawRule At}
    (h : RawRule.Equiv r₁ r₂) : rawPremisses r₁ = rawPremisses r₂ := by
  rcases r₁ with ⟨l₁, c₁⟩
  rcases r₂ with ⟨l₂, c₂⟩
  rw [RawRule.equiv_mk_iff] at h
  ext σ
  simp only [mem_rawPremisses_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases h.2.1 x hx with ⟨y, hy, hxy⟩
    exact ⟨y, hy, (Quotient.sound hxy).symm⟩
  · rintro ⟨y, hy, rfl⟩
    rcases h.2.2 y hy with ⟨x, hx, hxy⟩
    exact ⟨x, hx, Quotient.sound hxy⟩

namespace BaseRule

/-- Constructs the base rule `⟨premisses, conclusion⟩`. -/
noncomputable def mk {At : Type u} (premisses : Finset (BaseRule At)) (conclusion : At) :
    BaseRule At :=
  Quotient.mk (rawRuleSetoid At) (.mk ((multisetOut premisses.1).map Quotient.out) conclusion)

/-- The finite set of premiss base rules of `ρ`. -/
noncomputable def premisses {At : Type u} : BaseRule At → Finset (BaseRule At) :=
  Quotient.lift rawPremisses fun _ _ h ↦ rawPremisses_congr h

/-- The conclusion atom of a base rule `ρ`. -/
def conclusion {At : Type u} : BaseRule At → At :=
  Quotient.lift RawRule.conclusion fun a b h ↦ by
    cases a
    cases b
    exact (RawRule.equiv_mk_iff.mp h).1

/-- The `0`th-level base rule `⟨r⟩ = ⟨∅, r⟩` concluding the atom `r`. -/
noncomputable def atom {At : Type u} (r : At) : BaseRule At := mk ∅ r

/-- Definitional unfolding of `BaseRule.atom`. -/
lemma atom_def {At : Type u} (r : At) : atom r = mk ∅ r := by rfl

/-- Hereditary rule level (`0` for `⟨r⟩`, `≤ n + 1` when all premisses have level `≤ n`). -/
def level {At : Type u} : BaseRule At → ℕ :=
  Quotient.lift RawRule.depth fun _ _ h ↦ RawRule.Equiv.depth_eq h

/-- The premisses of `BaseRule.mk s c` are `s`. -/
@[simp] theorem premisses_mk {At : Type u} (s : Finset (BaseRule At)) (c : At) :
    (mk s c).premisses = s := by
  change rawPremisses (.mk ((multisetOut s.1).map Quotient.out) c) = s
  ext σ
  rw [mem_rawPremisses_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hx with ⟨τ, hτ, rfl⟩
    rw [Quotient.out_eq]
    exact mem_multisetOut_iff.mp hτ
  · intro hσ
    exact ⟨Quotient.out σ, List.mem_map_of_mem (mem_multisetOut_iff.mpr hσ), Quotient.out_eq σ⟩

/-- The conclusion of `BaseRule.mk s c` is `c`. -/
@[simp] theorem conclusion_mk {At : Type u} (s : Finset (BaseRule At)) (c : At) :
    (mk s c).conclusion = c := by
  rw [conclusion, mk, Quotient.lift_mk]
  rfl

/-- Eta reconstruction: every base rule equals `BaseRule.mk ρ.premisses ρ.conclusion`. -/
@[simp] theorem mk_premisses_conclusion {At : Type u} (ρ : BaseRule At) :
    mk ρ.premisses ρ.conclusion = ρ := by
  change Quotient.mk (rawRuleSetoid At)
      (.mk ((multisetOut ρ.premisses.1).map Quotient.out) ρ.conclusion) = ρ
  induction ρ using Quotient.inductionOn with
  | _ r =>
      rcases r with ⟨l, c⟩
      apply Quotient.sound
      change RawRule.Equiv
        (.mk ((multisetOut (rawPremisses (.mk l c)).1).map Quotient.out)
          (RawRule.conclusion (.mk l c)))
        (.mk l c)
      rw [RawRule.equiv_mk_iff]
      refine ⟨rfl, ?_, ?_⟩
      · intro x hx
        rcases List.mem_map.mp hx with ⟨τ, hτ, rfl⟩
        rcases mem_rawPremisses_iff.mp (mem_multisetOut_iff.mp hτ) with ⟨y, hy, hyτ⟩
        have hq : Quotient.mk (rawRuleSetoid At) (Quotient.out τ) =
            Quotient.mk (rawRuleSetoid At) y := by
          rw [Quotient.out_eq, hyτ]
        exact ⟨y, hy, Quotient.exact hq⟩
      · intro y hy
        let τ : BaseRule At := Quotient.mk (rawRuleSetoid At) y
        have hτ2 : τ ∈ multisetOut (rawPremisses (.mk l c)).1 :=
          mem_multisetOut_iff.mpr (mem_rawPremisses_iff.mpr ⟨y, hy, rfl⟩)
        exact ⟨Quotient.out τ, List.mem_map_of_mem hτ2, Quotient.exact (Quotient.out_eq τ)⟩

/-- Extensionality for base rules: equality is determined by `premisses` and `conclusion`. -/
@[ext] theorem ext {At : Type u} {ρ₁ ρ₂ : BaseRule At}
    (h₁ : ρ₁.premisses = ρ₂.premisses) (h₂ : ρ₁.conclusion = ρ₂.conclusion) : ρ₁ = ρ₂ := by
  rw [← mk_premisses_conclusion ρ₁, ← mk_premisses_conclusion ρ₂, h₁, h₂]

/-- Injectivity characterization for `BaseRule.mk`. -/
@[simp] theorem mk_inj {At : Type u} {s₁ s₂ : Finset (BaseRule At)} {c₁ c₂ : At} :
    mk s₁ c₁ = mk s₂ c₂ ↔ s₁ = s₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg premisses h, by simpa using congrArg conclusion h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The premisses of `BaseRule.atom r` are empty. -/
@[simp] theorem premisses_atom {At : Type u} (r : At) : (atom r).premisses = ∅ := by
  rw [atom_def, premisses_mk]

/-- The conclusion of `BaseRule.atom r` is `r`. -/
@[simp] theorem conclusion_atom {At : Type u} (r : At) : (atom r).conclusion = r := by
  rw [atom_def, conclusion_mk]

/-- `BaseRule.atom` is injective. -/
theorem atom_injective {At : Type u} : Function.Injective (atom : At → BaseRule At) :=
  fun _ _ h ↦ by simpa using congrArg conclusion h

/-- Injectivity biconditional for `BaseRule.atom`. -/
@[simp] theorem atom_inj {At : Type u} {r₁ r₂ : At} : atom r₁ = atom r₂ ↔ r₁ = r₂ :=
  atom_injective.eq_iff

/-- Every premiss `σ ∈ ρ.premisses` has strictly smaller level than `ρ`. -/
theorem level_lt_of_mem_premisses {At : Type u} {σ ρ : BaseRule At}
    (h : σ ∈ ρ.premisses) : σ.level < ρ.level := by
  change σ ∈ Quotient.lift rawPremisses _ ρ at h
  change Quotient.lift RawRule.depth _ σ < Quotient.lift RawRule.depth _ ρ
  induction ρ using Quotient.inductionOn with
  | _ r =>
      rcases r with ⟨l, c⟩
      rw [Quotient.lift_mk] at h ⊢
      rcases mem_rawPremisses_iff.mp h with ⟨x, hx, rfl⟩
      rw [Quotient.lift_mk]
      exact RawRule.depth_lt_of_mem hx

/-- A base rule `BaseRule.mk s c` has level `≤ n + 1` iff every premiss in `s` has level `≤ n`. -/
theorem level_mk_le_succ_iff {At : Type u} {s : Finset (BaseRule At)} {c : At} {n : ℕ} :
    (mk s c).level ≤ n + 1 ↔ ∀ σ ∈ s, σ.level ≤ n := by
  change (RawRule.mk ((multisetOut s.1).map Quotient.out) c).depth ≤ n + 1 ↔ ∀ σ ∈ s, σ.level ≤ n
  rw [RawRule.depth_mk_le_iff]
  have hout : ∀ σ : BaseRule At, (Quotient.out σ).depth = σ.level := fun σ ↦ by
    have hs : Quotient.mk (rawRuleSetoid At) (Quotient.out σ) = σ := Quotient.out_eq σ
    conv_rhs => rw [← hs]
    rw [level, Quotient.lift_mk]
  constructor
  · intro h σ hσ
    rw [← hout σ]
    exact h (Quotient.out σ) (List.mem_map_of_mem (mem_multisetOut_iff.mpr hσ))
  · intro h x hx
    rcases List.mem_map.mp hx with ⟨σ, hσ, rfl⟩
    rw [hout σ]
    exact h σ (mem_multisetOut_iff.mp hσ)

/-- An empty-premiss rule `BaseRule.mk ∅ r` has level `0`. -/
@[simp] theorem level_mk_empty {At : Type u} (r : At) : (mk ∅ r).level = 0 := by
  change (RawRule.mk ((multisetOut (∅ : Finset (BaseRule At)).1).map Quotient.out) r).depth = 0
  have hnil : multisetOut (∅ : Finset (BaseRule At)).1 = [] := by
    apply (Multiset.coe_eq_zero _).mp
    rw [← Multiset.quot_mk_to_coe]
    exact @Quotient.out_eq (List (BaseRule At)) (List.isSetoid (BaseRule At))
      (∅ : Finset (BaseRule At)).1
  rw [hnil]
  exact RawRule.depth_mk_nil r

/-- Every `0`th-level atomic rule `BaseRule.atom r` has level `0`. -/
@[simp] theorem level_atom {At : Type u} (r : At) : (atom r).level = 0 := by
  rw [atom_def, level_mk_empty]

/-- Well-founded structural induction principle on `BaseRule At`. -/
theorem inductionOn {At : Type u} {motive : BaseRule At → Prop} (ρ : BaseRule At)
    (mk : ∀ (s : Finset (BaseRule At)) (c : At), (∀ σ ∈ s, motive σ) → motive (BaseRule.mk s c)) :
    motive ρ := by
  have aux : ∀ n (ρ : BaseRule At), ρ.level = n → motive ρ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro ρ hρ
        rw [← mk_premisses_conclusion ρ]
        exact mk ρ.premisses ρ.conclusion fun σ hσ ↦
          ih σ.level (hρ ▸ level_lt_of_mem_premisses hσ) σ rfl
  exact aux ρ.level ρ rfl

/-- Finite set of all propositional atoms occurring anywhere inside the base rule `ρ`. -/
noncomputable def atoms {At : Type u} (ρ : BaseRule At) : Finset At :=
  let _ := Classical.decEq At
  insert ρ.conclusion
    (ρ.premisses.attach.biUnion fun σ ↦
      have _hlt : σ.1.level < ρ.level := level_lt_of_mem_premisses σ.2
      atoms σ.1)
termination_by ρ.level

/-- Membership characterization for `BaseRule.atoms`. -/
theorem mem_atoms_iff {At : Type u} {p : At} {ρ : BaseRule At} :
    p ∈ ρ.atoms ↔ p = ρ.conclusion ∨ ∃ σ ∈ ρ.premisses, p ∈ σ.atoms := by
  let _ := Classical.decEq At
  rw [atoms]
  simp

/-- Expansion of `BaseRule.atoms` on `BaseRule.mk s c`. -/
@[simp] theorem atoms_mk {At : Type u} [DecidableEq At] (s : Finset (BaseRule At)) (c : At) :
    (mk s c).atoms = insert c (s.biUnion atoms) := by
  ext p
  rw [mem_atoms_iff, conclusion_mk, premisses_mk, Finset.mem_insert, Finset.mem_biUnion]

/-- The atoms occurring in `BaseRule.atom r` are `{r}`. -/
@[simp] theorem atoms_atom {At : Type u} (r : At) : (atom r).atoms = {r} := by
  ext p
  rw [mem_atoms_iff, conclusion_atom, premisses_atom]
  simp

/-- The conclusion of `ρ` belongs to `ρ.atoms`. -/
@[simp] theorem conclusion_mem_atoms {At : Type u} (ρ : BaseRule At) : ρ.conclusion ∈ ρ.atoms :=
  mem_atoms_iff.mpr (Or.inl rfl)

/-- If `σ ∈ ρ.premisses`, then `σ.atoms ⊆ ρ.atoms`. -/
@[simp] theorem atoms_subset_of_mem_premisses {At : Type u} {σ ρ : BaseRule At}
    (h : σ ∈ ρ.premisses) : σ.atoms ⊆ ρ.atoms :=
  fun _ hp ↦ mem_atoms_iff.mpr (Or.inr ⟨σ, h, hp⟩)

end BaseRule

private abbrev RawRuleUpTo (At : Type u) (n : ℕ) : Type u :=
  { r : RawRule At // r.depth ≤ n }

private lemma rawRuleUpTo_countable {At : Type u} [Countable At] :
    ∀ n : ℕ, Countable (RawRuleUpTo At n)
  | 0 => by
      have hinj : Function.Injective (fun r : RawRuleUpTo At 0 ↦ r.1.conclusion) := by
        rintro ⟨⟨l₁, c₁⟩, h₁⟩ ⟨⟨l₂, c₂⟩, h₂⟩ hc
        have hl₁ := RawRule.eq_nil_of_depth_zero (Nat.eq_zero_of_le_zero h₁)
        have hl₂ := RawRule.eq_nil_of_depth_zero (Nat.eq_zero_of_le_zero h₂)
        subst hl₁ hl₂
        cases hc
        rfl
      exact hinj.countable
  | n + 1 => by
      have _ := rawRuleUpTo_countable (At := At) n
      let f : RawRuleUpTo At (n + 1) → List (RawRuleUpTo At n) × At := fun ⟨r, hr⟩ ↦
        match r with
        | .mk l c =>
            (l.attach.map fun x ↦
              ⟨x.1, Nat.le_of_lt_succ (lt_of_lt_of_le (RawRule.depth_lt_of_mem x.2) hr)⟩, c)
      have hinj : Function.Injective f := by
        rintro ⟨⟨l₁, c₁⟩, h₁⟩ ⟨⟨l₂, c₂⟩, h₂⟩ hfeq
        have hc : c₁ = c₂ := congrArg Prod.snd hfeq
        have hl := congrArg (fun p ↦ p.1.map Subtype.val) hfeq
        have hmap : ∀ (l : List (RawRule At)) (c : At) (hl' : (RawRule.mk l c).depth ≤ n + 1),
            ((l.attach.map fun x ↦
              (⟨x.1, Nat.le_of_lt_succ
                (lt_of_lt_of_le (RawRule.depth_lt_of_mem x.2) hl')⟩ :
                RawRuleUpTo At n)).map Subtype.val) = l := fun l _ _ ↦ by
          rw [List.map_map]; simp
        dsimp only [f] at hl
        rw [hmap l₁ c₁ h₁, hmap l₂ c₂ h₂] at hl
        subst hc hl; rfl
      exact hinj.countable

private instance instCountableRawRule {At : Type u} [Countable At] : Countable (RawRule At) := by
  have _ : ∀ n, Countable (RawRuleUpTo At n) := rawRuleUpTo_countable
  have hinj :
      Function.Injective (fun r : RawRule At ↦ (⟨r.depth, ⟨r, le_rfl⟩⟩ : Σ n, RawRuleUpTo At n)) :=
    fun _ _ h ↦ congrArg (fun p : Σ n, RawRuleUpTo At n ↦ p.2.1) h
  exact hinj.countable

/-- When the atom carrier `At` is countable, the type of base rules `BaseRule At` is countable. -/
instance BaseRule.instCountable {At : Type u} [Countable At] : Countable (BaseRule At) :=
  Quotient.mk_surjective.countable

/-! ### Bases -/

/-- A base is a (possibly infinite, possibly empty) set of base rules. -/
abbrev Base (At : Type u) : Type u := Set (BaseRule At)

namespace Base

/-- Base extension relation: `C` extends `B` (`C ⊇ B`) iff every rule of `B` is a rule of `C`. -/
def Extends {At : Type u} (C B : Base At) : Prop := B ⊆ C

/-- Definitional unfolding of `Base.Extends`. -/
lemma extends_def {At : Type u} (C B : Base At) : Extends C B = (B ⊆ C) := by rfl

/-- Characterization of `Base.Extends C B` as `B ⊆ C`. -/
@[simp] lemma extends_iff {At : Type u} {C B : Base At} : Extends C B ↔ B ⊆ C := Iff.rfl

/-- Reflexivity of base extension. -/
lemma extends_refl {At : Type u} (B : Base At) : Extends B B := Set.Subset.rfl

/-- Transitivity of base extension. -/
lemma extends_trans {At : Type u} {D C B : Base At} (h₁ : Extends D C) (h₂ : Extends C B) :
    Extends D B := h₂.trans h₁

/-- Predicate stating that every rule in the base `B` has level at most `n`. -/
def IsAtMostLevel {At : Type u} (n : ℕ) (B : Base At) : Prop := ∀ ρ ∈ B, ρ.level ≤ n

/-- Definitional unfolding of `Base.IsAtMostLevel`. -/
lemma isAtMostLevel_def {At : Type u} (n : ℕ) (B : Base At) :
    IsAtMostLevel n B = ∀ ρ ∈ B, ρ.level ≤ n := by rfl

/-- Characterization of `Base.IsAtMostLevel`. -/
@[simp] lemma isAtMostLevel_iff {At : Type u} {n : ℕ} {B : Base At} :
    IsAtMostLevel n B ↔ ∀ ρ ∈ B, ρ.level ≤ n := Iff.rfl

/-- Upward monotonicity of `Base.IsAtMostLevel` in the level bound. -/
theorem IsAtMostLevel.mono {At : Type u} {m n : ℕ} {B : Base At}
    (hmn : m ≤ n) (h : IsAtMostLevel m B) : IsAtMostLevel n B :=
  fun ρ hρ ↦ (h ρ hρ).trans hmn

/-- Restriction of `Base.IsAtMostLevel` to subbases. -/
theorem IsAtMostLevel.subset {At : Type u} {n : ℕ} {B₁ B₂ : Base At}
    (hsub : B₁ ⊆ B₂) (h : IsAtMostLevel n B₂) : IsAtMostLevel n B₁ :=
  fun ρ hρ ↦ h ρ (hsub hρ)

/-- The set of all atoms occurring in at least one rule of the base `B`. -/
def atoms {At : Type u} (B : Base At) : Set At := {p | ∃ ρ ∈ B, p ∈ ρ.atoms}

/-- Definitional unfolding of `Base.atoms`. -/
lemma atoms_def {At : Type u} (B : Base At) :
    atoms B = {p | ∃ ρ ∈ B, p ∈ ρ.atoms} := by rfl

/-- Membership characterization for `Base.atoms B`. -/
@[simp] lemma mem_atoms_iff {At : Type u} {B : Base At} {p : At} :
    p ∈ atoms B ↔ ∃ ρ ∈ B, p ∈ ρ.atoms := Iff.rfl

/-- Monotonicity of `Base.atoms` under base inclusion. -/
theorem atoms_mono {At : Type u} {B₁ B₂ : Base At} (h : B₁ ⊆ B₂) :
    atoms B₁ ⊆ atoms B₂ :=
  fun _ ⟨ρ, hρ, hp⟩ ↦ ⟨ρ, h hρ, hp⟩

end Base

end Papers.arxiv_2607_13855

end
