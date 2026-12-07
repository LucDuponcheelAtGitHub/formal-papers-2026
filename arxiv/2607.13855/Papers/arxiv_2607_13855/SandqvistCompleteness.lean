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

public import Papers.arxiv_2607_13855.BaseExtension
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# Sandqvist's Simulation Base and Completeness of Base-Extension Semantics

Subformula closure, flattening `(-)^\flat` and sharpening `(-)^\natural`, Sandqvist's simulation
base `N` (Figure 4), bridge properties `(†)` and `(‡)`, and Sandqvist's soundness and completeness
theorem (Theorem 6) for `NJ` over `At : Type u`, following Section 2 and Appendix C of Waddington,
Gheorghiu, and Pym (*Inferentialist Game Semantics*, `arXiv:2607.13855v2`), under standard Lean
axioms.

## Source correspondence (`arxiv__2_.tex`, `arXiv:2607.13855v2`)

- Theorem 6 (`\label{thm:sandqvist-soundness-completeness}`, lines 342–345):
  `njFinDeriv_of_baseEntails`, `njFinDeriv_iff_baseEntails`.
- Appendix C (`\label{thm:completeness}`, lines 1504–1505): `subformulas`, `subformulaClosure`,
  `Flattening`, `Flattening.sharp`, `exists_flattening`.
- Figure 4 (`\label{fig:sbase}`, lines 1508–1531): `Flattening.InSimBase`, `Flattening.simBase`,
  `Flattening.mem_simBase_*`.
- Properties `(†)` and `(‡)` (lines 1532–1536): `baseSupportsFormula_flat_iff`,
  `njDeriv_sharp_of_baseDerivable_simBase`, `njFinDeriv_sharp_of_baseDerivable_simBase`.
-/

universe u

public section

namespace Papers.arxiv_2607_13855

section Subformulas

variable {At : Type u}

/-! ### Subformula Closure and Flattening / Sharpening -/

/-- The finite set of all subformulas of an intuitionistic formula `φ`. -/
noncomputable def subformulas : IntFormula At → Finset (IntFormula At)
  | .var p => {.var p}
  | .bot => {.bot}
  | .and φ ψ =>
      let _ := Classical.decEq (IntFormula At)
      insert (.and φ ψ) (subformulas φ ∪ subformulas ψ)
  | .or φ ψ =>
      let _ := Classical.decEq (IntFormula At)
      insert (.or φ ψ) (subformulas φ ∪ subformulas ψ)
  | .imp φ ψ =>
      let _ := Classical.decEq (IntFormula At)
      insert (.imp φ ψ) (subformulas φ ∪ subformulas ψ)

/-- Subformulas of an atomic formula `.var p`. -/
@[simp] theorem subformulas_var (p : At) : subformulas (.var p) = {.var p} := by rfl

/-- Subformulas of falsum `.bot`. -/
@[simp] theorem subformulas_bot : subformulas (.bot : IntFormula At) = {.bot} := by rfl

/-- Membership characterization for `subformulas (.and φ ψ)`. -/
@[simp] theorem mem_subformulas_and {χ φ ψ : IntFormula At} :
    χ ∈ subformulas (.and φ ψ) ↔ χ = .and φ ψ ∨ χ ∈ subformulas φ ∨ χ ∈ subformulas ψ := by
  let _ := Classical.decEq (IntFormula At); simp [subformulas]

/-- Membership characterization for `subformulas (.or φ ψ)`. -/
@[simp] theorem mem_subformulas_or {χ φ ψ : IntFormula At} :
    χ ∈ subformulas (.or φ ψ) ↔ χ = .or φ ψ ∨ χ ∈ subformulas φ ∨ χ ∈ subformulas ψ := by
  let _ := Classical.decEq (IntFormula At); simp [subformulas]

/-- Membership characterization for `subformulas (.imp φ ψ)`. -/
@[simp] theorem mem_subformulas_imp {χ φ ψ : IntFormula At} :
    χ ∈ subformulas (.imp φ ψ) ↔ χ = .imp φ ψ ∨ χ ∈ subformulas φ ∨ χ ∈ subformulas ψ := by
  let _ := Classical.decEq (IntFormula At); simp [subformulas]

/-- Every formula belongs to its own set of subformulas. -/
@[simp] theorem self_mem_subformulas (φ : IntFormula At) : φ ∈ subformulas φ := by
  cases φ with
  | var _ => simp
  | bot => simp
  | and _ _ => simp
  | or _ _ => simp
  | imp _ _ => simp

/-- Transitivity of subformula membership. -/
theorem subformulas_trans {χ θ φ : IntFormula At}
    (hχ : χ ∈ subformulas θ) (hθ : θ ∈ subformulas φ) : χ ∈ subformulas φ := by
  induction φ with
  | var _ | bot => exact (Finset.mem_singleton.mp hθ) ▸ hχ
  | and _ _ ih₁ ih₂ =>
      rcases mem_subformulas_and.mp hθ with rfl | h | h
      exacts [hχ, by simp [ih₁ h], by simp [ih₂ h]]
  | or _ _ ih₁ ih₂ =>
      rcases mem_subformulas_or.mp hθ with rfl | h | h
      exacts [hχ, by simp [ih₁ h], by simp [ih₂ h]]
  | imp _ _ ih₁ ih₂ =>
      rcases mem_subformulas_imp.mp hθ with rfl | h | h
      exacts [hχ, by simp [ih₁ h], by simp [ih₂ h]]

/-- `subformulas θ` is closed under immediate subformulas of conjunctions. -/
theorem subformulas_closed_and {φ ψ θ : IntFormula At} (h : .and φ ψ ∈ subformulas θ) :
    φ ∈ subformulas θ ∧ ψ ∈ subformulas θ :=
  ⟨subformulas_trans (by simp) h, subformulas_trans (by simp) h⟩

/-- `subformulas θ` is closed under immediate subformulas of disjunctions. -/
theorem subformulas_closed_or {φ ψ θ : IntFormula At} (h : .or φ ψ ∈ subformulas θ) :
    φ ∈ subformulas θ ∧ ψ ∈ subformulas θ :=
  ⟨subformulas_trans (by simp) h, subformulas_trans (by simp) h⟩

/-- `subformulas θ` is closed under immediate subformulas of implications. -/
theorem subformulas_closed_imp {φ ψ θ : IntFormula At} (h : .imp φ ψ ∈ subformulas θ) :
    φ ∈ subformulas θ ∧ ψ ∈ subformulas θ :=
  ⟨subformulas_trans (by simp) h, subformulas_trans (by simp) h⟩

/-- Predicate asserting that `Θ` is closed under immediate subformulas. -/
def IsSubformulaClosed (Θ : Finset (IntFormula At)) : Prop :=
  (∀ φ ψ, IntFormula.and φ ψ ∈ Θ → φ ∈ Θ ∧ ψ ∈ Θ) ∧
  (∀ φ ψ, IntFormula.or φ ψ ∈ Θ → φ ∈ Θ ∧ ψ ∈ Θ) ∧
  (∀ φ ψ, IntFormula.imp φ ψ ∈ Θ → φ ∈ Θ ∧ ψ ∈ Θ)

/-- Definitional unfolding of `IsSubformulaClosed`. -/
lemma isSubformulaClosed_def (Θ : Finset (IntFormula At)) :
    IsSubformulaClosed Θ =
      ((∀ φ ψ, IntFormula.and φ ψ ∈ Θ → φ ∈ Θ ∧ ψ ∈ Θ) ∧
       (∀ φ ψ, IntFormula.or φ ψ ∈ Θ → φ ∈ Θ ∧ ψ ∈ Θ) ∧
       (∀ φ ψ, IntFormula.imp φ ψ ∈ Θ → φ ∈ Θ ∧ ψ ∈ Θ)) := by rfl

namespace IsSubformulaClosed

variable {Θ : Finset (IntFormula At)} {φ ψ : IntFormula At}

/-- Left conjunct of a formula in a subformula-closed set belongs to the set. -/
theorem and_left (hΘ : IsSubformulaClosed Θ) (h : .and φ ψ ∈ Θ) : φ ∈ Θ := (hΘ.1 φ ψ h).1

/-- Right conjunct of a formula in a subformula-closed set belongs to the set. -/
theorem and_right (hΘ : IsSubformulaClosed Θ) (h : .and φ ψ ∈ Θ) : ψ ∈ Θ := (hΘ.1 φ ψ h).2

/-- Left disjunct of a formula in a subformula-closed set belongs to the set. -/
theorem or_left (hΘ : IsSubformulaClosed Θ) (h : .or φ ψ ∈ Θ) : φ ∈ Θ := (hΘ.2.1 φ ψ h).1

/-- Right disjunct of a formula in a subformula-closed set belongs to the set. -/
theorem or_right (hΘ : IsSubformulaClosed Θ) (h : .or φ ψ ∈ Θ) : ψ ∈ Θ := (hΘ.2.1 φ ψ h).2

/-- Antecedent of an implication in a subformula-closed set belongs to the set. -/
theorem imp_left (hΘ : IsSubformulaClosed Θ) (h : .imp φ ψ ∈ Θ) : φ ∈ Θ := (hΘ.2.2 φ ψ h).1

/-- Consequent of an implication in a subformula-closed set belongs to the set. -/
theorem imp_right (hΘ : IsSubformulaClosed Θ) (h : .imp φ ψ ∈ Θ) : ψ ∈ Θ := (hΘ.2.2 φ ψ h).2

/-- Every atom occurring in a formula `ψ ∈ Θ` belongs to `Θ` as `.var p`. -/
theorem var_mem_of_mem_varSet (hΘ : IsSubformulaClosed Θ) (hψ : ψ ∈ Θ) {p : At}
    (hp : p ∈ ψ.varSet) : .var p ∈ Θ := by
  induction ψ with
  | var _ => simp only [IntFormula.varSet_var, Set.mem_singleton_iff] at hp; exact hp ▸ hψ
  | bot => simp [IntFormula.varSet_bot] at hp
  | and _ _ ih₁ ih₂ =>
      rcases (IntFormula.varSet_and _ _ ▸ hp) with h | h
      exacts [ih₁ (hΘ.and_left hψ) h, ih₂ (hΘ.and_right hψ) h]
  | or _ _ ih₁ ih₂ =>
      rcases (IntFormula.varSet_or _ _ ▸ hp) with h | h
      exacts [ih₁ (hΘ.or_left hψ) h, ih₂ (hΘ.or_right hψ) h]
  | imp _ _ ih₁ ih₂ =>
      rcases (IntFormula.varSet_imp _ _ ▸ hp) with h | h
      exacts [ih₁ (hΘ.imp_left hψ) h, ih₂ (hΘ.imp_right hψ) h]

end IsSubformulaClosed

/-- The finite subformula closure of a finite context `Ξ` and a formula `ζ`. -/
noncomputable def subformulaClosure (Ξ : Finset (IntFormula At)) (ζ : IntFormula At) :
    Finset (IntFormula At) :=
  let _ := Classical.decEq (IntFormula At); (insert ζ Ξ).biUnion subformulas

/-- Membership characterization for `subformulaClosure Ξ ζ`. -/
theorem mem_subformulaClosure {Ξ : Finset (IntFormula At)} {ζ χ : IntFormula At} :
    χ ∈ subformulaClosure Ξ ζ ↔ χ ∈ subformulas ζ ∨ ∃ ξ ∈ Ξ, χ ∈ subformulas ξ := by
  let _ := Classical.decEq (IntFormula At); simp [subformulaClosure]

/-- Every formula in `Ξ` belongs to `subformulaClosure Ξ ζ`. -/
theorem subset_subformulaClosure (Ξ : Finset (IntFormula At)) (ζ : IntFormula At) :
    ∀ ξ ∈ Ξ, ξ ∈ subformulaClosure Ξ ζ := fun ξ hξ ↦
  mem_subformulaClosure.mpr (.inr ⟨ξ, hξ, self_mem_subformulas ξ⟩)

/-- The goal formula `ζ` belongs to `subformulaClosure Ξ ζ`. -/
theorem self_mem_subformulaClosure (Ξ : Finset (IntFormula At)) (ζ : IntFormula At) :
    ζ ∈ subformulaClosure Ξ ζ := mem_subformulaClosure.mpr (.inl (self_mem_subformulas ζ))

/-- `subformulaClosure Ξ ζ` is closed under immediate subformulas. -/
theorem isSubformulaClosed_subformulaClosure (Ξ : Finset (IntFormula At)) (ζ : IntFormula At) :
    IsSubformulaClosed (subformulaClosure Ξ ζ) := by
  have step {f : IntFormula At → IntFormula At → IntFormula At}
      (hcl : ∀ {φ ψ θ}, f φ ψ ∈ subformulas θ → φ ∈ subformulas θ ∧ ψ ∈ subformulas θ)
      (φ ψ : IntFormula At) (h : f φ ψ ∈ subformulaClosure Ξ ζ) :
      φ ∈ subformulaClosure Ξ ζ ∧ ψ ∈ subformulaClosure Ξ ζ := by
    rcases mem_subformulaClosure.mp h with hζ | ⟨ξ, hξ, hξ'⟩
    · exact ⟨mem_subformulaClosure.mpr (.inl (hcl hζ).1),
        mem_subformulaClosure.mpr (.inl (hcl hζ).2)⟩
    · exact ⟨mem_subformulaClosure.mpr (.inr ⟨ξ, hξ, (hcl hξ').1⟩),
        mem_subformulaClosure.mpr (.inr ⟨ξ, hξ, (hcl hξ').2⟩)⟩
  exact ⟨step subformulas_closed_and, step subformulas_closed_or, step subformulas_closed_imp⟩

end Subformulas

/-- Flattening data `(-)^\flat` for a finite subformula-closed set `Θ` of intuitionistic formulas,
assigning each formula in `Θ` an atom injectively and fixing atomic formulas in `Θ`. -/
structure Flattening (At : Type u) (Θ : Finset (IntFormula At)) where
  /-- `Θ` is closed under immediate subformulas. -/
  closed : IsSubformulaClosed Θ
  /-- Flattening map `γ ↦ γ^\flat`. -/
  flat : IntFormula At → At
  /-- Atoms occurring in `Θ` are mapped to themselves: `p^\flat = p`. -/
  flat_var : ∀ p : At, IntFormula.var p ∈ Θ → flat (.var p) = p
  /-- Distinct formulas in `Θ` receive distinct flattened atoms. -/
  flat_injOn : Set.InjOn flat (↑Θ : Set (IntFormula At))

namespace Flattening

variable {At : Type u} {Θ : Finset (IntFormula At)} (F : Flattening At Θ)

/-- Flattening of a non-atomic formula in `Θ` is fresh with respect to all atoms in `Θ`. -/
theorem flat_notMem_varSet {φ : IntFormula At} (hφ : φ ∈ Θ) (hnonvar : ∀ p : At, φ ≠ .var p)
    {ψ : IntFormula At} (hψ : ψ ∈ Θ) : F.flat φ ∉ ψ.varSet := fun hp ↦ by
  have hvar : .var (F.flat φ) ∈ Θ := F.closed.var_mem_of_mem_varSet hψ hp
  exact hnonvar (F.flat φ) (F.flat_injOn hφ hvar (F.flat_var (F.flat φ) hvar).symm)

/-- Sharpening map `p ↦ p^\natural`, inverting `(-)^\flat` on `Θ` and acting as `.var` outside
the image of `Θ`. -/
noncomputable def sharp (p : At) : IntFormula At :=
  let _ := Classical.propDecidable (∃ φ ∈ Θ, F.flat φ = p)
  if h : ∃ φ ∈ Θ, F.flat φ = p then Classical.choose h else .var p

/-- Definitional unfolding of `Flattening.sharp`. -/
lemma sharp_def (p : At) :
    F.sharp p = (let _ := Classical.propDecidable (∃ φ ∈ Θ, F.flat φ = p)
      if h : ∃ φ ∈ Θ, F.flat φ = p then Classical.choose h else .var p) := by rfl

/-- Sharpening inverts flattening on every formula in `Θ`: `(φ^\flat)^\natural = φ`. -/
@[simp] theorem sharp_flat {φ : IntFormula At} (hφ : φ ∈ Θ) : F.sharp (F.flat φ) = φ := by
  rw [sharp_def]; split_ifs with h
  · exact F.flat_injOn (Classical.choose_spec h).1 hφ (Classical.choose_spec h).2
  · exact (h ⟨φ, hφ, rfl⟩).elim

/-- On atoms outside `F.flat '' Θ`, sharpening returns the corresponding atomic formula. -/
theorem sharp_eq_var_of_not_mem_image {p : At}
    (hp : p ∉ F.flat '' (↑Θ : Set (IntFormula At))) : F.sharp p = .var p := by
  rw [sharp_def]; split_ifs with h
  · rcases h with ⟨φ, hφ, rfl⟩; exact (hp ⟨φ, hφ, rfl⟩).elim
  · rfl

/-- On atoms already occurring as atomic formulas in `Θ`, sharpening returns `.var p`. -/
theorem sharp_var_of_mem {p : At} (hp : .var p ∈ Θ) : F.sharp p = .var p :=
  (congrArg F.sharp (F.flat_var p hp).symm).trans (F.sharp_flat hp)

/-! ### Sandqvist's Simulation Base `N` (Figure 4) -/

/-- Inductive membership predicate characterizing the rules of Sandqvist's simulation base
`F.simBase`, independent of any `DecidableEq` instance on `BaseRule At`. -/
inductive InSimBase : BaseRule At → Prop where
  /-- Conjunction introduction `(∧I)` for `φ ∧ ψ ∈ Θ`. -/
  | andI {φ ψ} : .and φ ψ ∈ Θ → ∀ {s : Finset (BaseRule At)},
      (∀ π, π ∈ s ↔ π = BaseRule.atom (F.flat φ) ∨ π = BaseRule.atom (F.flat ψ)) →
      InSimBase (BaseRule.mk s (F.flat (.and φ ψ)))
  /-- Conjunction left elimination `(∧E_L)` for `φ ∧ ψ ∈ Θ`. -/
  | andEL {φ ψ} : .and φ ψ ∈ Θ →
      InSimBase (BaseRule.mk {BaseRule.atom (F.flat (.and φ ψ))} (F.flat φ))
  /-- Conjunction right elimination `(∧E_R)` for `φ ∧ ψ ∈ Θ`. -/
  | andER {φ ψ} : .and φ ψ ∈ Θ →
      InSimBase (BaseRule.mk {BaseRule.atom (F.flat (.and φ ψ))} (F.flat ψ))
  /-- Implication introduction `(⊃I)` for `φ → ψ ∈ Θ`. -/
  | impI {φ ψ} : .imp φ ψ ∈ Θ →
      InSimBase (BaseRule.mk {BaseRule.mk {BaseRule.atom (F.flat φ)} (F.flat ψ)}
        (F.flat (.imp φ ψ)))
  /-- Implication elimination `(⊃E)` for `φ → ψ ∈ Θ`. -/
  | impE {φ ψ} : .imp φ ψ ∈ Θ → ∀ {s : Finset (BaseRule At)},
      (∀ π, π ∈ s ↔ π = BaseRule.atom (F.flat φ) ∨ π = BaseRule.atom (F.flat (.imp φ ψ))) →
      InSimBase (BaseRule.mk s (F.flat ψ))
  /-- Disjunction left introduction `(∨I_L)` for `φ ∨ ψ ∈ Θ`. -/
  | orIL {φ ψ} : .or φ ψ ∈ Θ →
      InSimBase (BaseRule.mk {BaseRule.atom (F.flat φ)} (F.flat (.or φ ψ)))
  /-- Disjunction right introduction `(∨I_R)` for `φ ∨ ψ ∈ Θ`. -/
  | orIR {φ ψ} : .or φ ψ ∈ Θ →
      InSimBase (BaseRule.mk {BaseRule.atom (F.flat ψ)} (F.flat (.or φ ψ)))
  /-- Disjunction elimination `(∨E)` for `φ ∨ ψ ∈ Θ` and arbitrary atom `p : At`. -/
  | orE {φ ψ} : .or φ ψ ∈ Θ → ∀ (p : At) {s : Finset (BaseRule At)},
      (∀ π, π ∈ s ↔ π = BaseRule.atom (F.flat (.or φ ψ)) ∨
        π = BaseRule.mk {BaseRule.atom (F.flat φ)} p ∨
        π = BaseRule.mk {BaseRule.atom (F.flat ψ)} p) →
      InSimBase (BaseRule.mk s p)
  /-- Falsum elimination `(⊥E)` for `⊥ ∈ Θ` and arbitrary atom `p : At`. -/
  | botE : .bot ∈ Θ → ∀ p : At, InSimBase (BaseRule.mk {BaseRule.atom (F.flat .bot)} p)

/-- Sandqvist's simulation base `N` associated to the flattening `F`. -/
def simBase : Base At := { ρ | F.InSimBase ρ }

/-- Definitional unfolding of `Flattening.simBase`. -/
lemma simBase_def : F.simBase = { ρ | F.InSimBase ρ } := by rfl

/-- Membership characterization for `F.simBase`. -/
@[simp] theorem mem_simBase_iff {F : Flattening At Θ} {ρ : BaseRule At} :
    ρ ∈ F.simBase ↔ F.InSimBase ρ := Iff.rfl

/-- Conjunction introduction rule `(∧I)` belongs to `F.simBase` whenever `φ ∧ ψ ∈ Θ`. -/
theorem mem_simBase_andI [DecidableEq (BaseRule At)] {φ ψ : IntFormula At} (h : .and φ ψ ∈ Θ) :
    BaseRule.mk {BaseRule.atom (F.flat φ), BaseRule.atom (F.flat ψ)}
      (F.flat (.and φ ψ)) ∈ F.simBase := .andI h (by simp)

/-- Conjunction left-elimination rule `(∧E_L)` belongs to `F.simBase` whenever `φ ∧ ψ ∈ Θ`. -/
theorem mem_simBase_andEL {φ ψ : IntFormula At} (h : .and φ ψ ∈ Θ) :
    BaseRule.mk {BaseRule.atom (F.flat (.and φ ψ))} (F.flat φ) ∈ F.simBase := .andEL h

/-- Conjunction right-elimination rule `(∧E_R)` belongs to `F.simBase` whenever `φ ∧ ψ ∈ Θ`. -/
theorem mem_simBase_andER {φ ψ : IntFormula At} (h : .and φ ψ ∈ Θ) :
    BaseRule.mk {BaseRule.atom (F.flat (.and φ ψ))} (F.flat ψ) ∈ F.simBase := .andER h

/-- Implication introduction rule `(⊃I)` belongs to `F.simBase` whenever `φ → ψ ∈ Θ`. -/
theorem mem_simBase_impI {φ ψ : IntFormula At} (h : .imp φ ψ ∈ Θ) :
    BaseRule.mk {BaseRule.mk {BaseRule.atom (F.flat φ)} (F.flat ψ)}
      (F.flat (.imp φ ψ)) ∈ F.simBase := .impI h

/-- Implication elimination rule `(⊃E)` belongs to `F.simBase` whenever `φ → ψ ∈ Θ`. -/
theorem mem_simBase_impE [DecidableEq (BaseRule At)] {φ ψ : IntFormula At} (h : .imp φ ψ ∈ Θ) :
    BaseRule.mk {BaseRule.atom (F.flat φ), BaseRule.atom (F.flat (.imp φ ψ))}
      (F.flat ψ) ∈ F.simBase := .impE h (by simp)

/-- Disjunction left-introduction rule `(∨I_L)` belongs to `F.simBase` whenever `φ ∨ ψ ∈ Θ`. -/
theorem mem_simBase_orIL {φ ψ : IntFormula At} (h : .or φ ψ ∈ Θ) :
    BaseRule.mk {BaseRule.atom (F.flat φ)} (F.flat (.or φ ψ)) ∈ F.simBase := .orIL h

/-- Disjunction right-introduction rule `(∨I_R)` belongs to `F.simBase` whenever `φ ∨ ψ ∈ Θ`. -/
theorem mem_simBase_orIR {φ ψ : IntFormula At} (h : .or φ ψ ∈ Θ) :
    BaseRule.mk {BaseRule.atom (F.flat ψ)} (F.flat (.or φ ψ)) ∈ F.simBase := .orIR h

/-- Disjunction elimination rule `(∨E)` at atom `p` belongs to `F.simBase` when `φ ∨ ψ ∈ Θ`. -/
theorem mem_simBase_orE [DecidableEq (BaseRule At)] {φ ψ : IntFormula At} (h : .or φ ψ ∈ Θ)
    (p : At) :
    BaseRule.mk {BaseRule.atom (F.flat (.or φ ψ)),
      BaseRule.mk {BaseRule.atom (F.flat φ)} p,
      BaseRule.mk {BaseRule.atom (F.flat ψ)} p} p ∈ F.simBase := .orE h p (by simp)

/-- Falsum elimination rule `(⊥E)` at atom `p` belongs to `F.simBase` whenever `⊥ ∈ Θ`. -/
theorem mem_simBase_botE (h : .bot ∈ Θ) (p : At) :
    BaseRule.mk {BaseRule.atom (F.flat .bot)} p ∈ F.simBase := .botE h p

/-- Every rule in Sandqvist's simulation base `F.simBase` has level at most `2`. -/
theorem simBase_isAtMostLevel_two : Base.IsAtMostLevel 2 F.simBase := by
  refine Base.isAtMostLevel_iff.mpr fun ρ hρ ↦ ?_
  have h1 : ∀ a b : At, (BaseRule.mk {BaseRule.atom a} b).level ≤ 1 := fun _ _ ↦
    BaseRule.level_mk_le_succ_iff.mpr fun _ hσ ↦ by rw [Finset.mem_singleton.mp hσ]; simp
  cases hρ with
  | andI _ hs | impE _ hs =>
      refine (BaseRule.level_mk_le_succ_iff (n := 0).mpr fun σ hσ ↦ ?_).trans (by decide)
      rcases (hs σ).mp hσ with rfl | rfl
      · simp
      · simp
  | andEL | andER | orIL | orIR | botE => exact (h1 _ _).trans (by decide)
  | impI => exact BaseRule.level_mk_le_succ_iff.mpr fun _ hσ ↦ (Finset.mem_singleton.mp hσ) ▸ h1 _ _
  | orE _ _ hs =>
      refine BaseRule.level_mk_le_succ_iff.mpr fun σ hσ ↦ ?_
      rcases (hs σ).mp hσ with rfl | rfl | rfl
      · simp
      · exact h1 _ _
      · exact h1 _ _

end Flattening

/-- Existence of a finite subformula-closed set `Θ` containing `Ξ ∪ {ζ}` together with a
flattening `Flattening At Θ`, whenever the atom type `At` is infinite. -/
theorem exists_flattening {At : Type u} [Infinite At] (Ξ : Finset (IntFormula At))
    (ζ : IntFormula At) :
    ∃ Θ : Finset (IntFormula At),
      (∀ ξ ∈ Ξ, ξ ∈ Θ) ∧ ζ ∈ Θ ∧ Nonempty (Flattening At Θ) := by
  classical
  let Θ := subformulaClosure Ξ ζ
  let used : Finset At := Θ.biUnion fun φ ↦ φ.varList.toFinset
  have hInf : Set.Infinite (↑used : Set At)ᶜ := by
    rw [Set.compl_eq_univ_sdiff]; exact Set.infinite_univ.sdiff used.finite_toSet
  have _ : Infinite ↑((↑used : Set At)ᶜ) := hInf.to_subtype
  let embNat := Infinite.natEmbedding ↑((↑used : Set At)ᶜ)
  let eqFin := Fintype.equivFin ↑Θ
  let fresh : ↑Θ → At := fun x ↦ (embNat (eqFin x).val).1
  have hfresh_inj : Function.Injective fresh := fun _ _ h ↦
    eqFin.injective (Fin.ext (embNat.injective (Subtype.ext h)))
  have hfresh_ne : ∀ {p : At} {x : ↑Θ}, IntFormula.var p ∈ Θ → p ≠ fresh x := fun {p x} hp h ↦
    (embNat (eqFin x).val).2 (by
      change fresh x ∈ (↑used : Set At); rw [← h]
      exact Finset.mem_biUnion.mpr
        ⟨.var p, hp, List.mem_toFinset.mpr (IntFormula.mem_varList_iff.mpr rfl)⟩)
  obtain ⟨p₀⟩ := (inferInstance : Nonempty At)
  let flat : IntFormula At → At := fun φ ↦
    match φ with | .var p => p | _ => if h : φ ∈ Θ then fresh ⟨φ, h⟩ else p₀
  have hflat_injOn : Set.InjOn flat (↑Θ : Set (IntFormula At)) := fun φ₁ h₁ φ₂ h₂ heq ↦ by
    have hvar : ∀ φ, (∃ p, φ = .var p) ∨
        flat φ = if h : φ ∈ Θ then fresh ⟨φ, h⟩ else p₀ := by
      intro φ
      cases φ with
      | var p => exact Or.inl ⟨p, rfl⟩
      | bot => exact Or.inr rfl
      | and _ _ => exact Or.inr rfl
      | or _ _ => exact Or.inr rfl
      | imp _ _ => exact Or.inr rfl
    rcases hvar φ₁ with ⟨p₁, rfl⟩ | hφ₁
    · rcases hvar φ₂ with ⟨p₂, rfl⟩ | hφ₂
      · exact congrArg IntFormula.var heq
      · simp only [hφ₂, Finset.mem_coe.mp h₂, ↓reduceDIte] at heq
        exact (hfresh_ne h₁ heq).elim
    · rcases hvar φ₂ with ⟨p₂, rfl⟩ | hφ₂
      · simp only [hφ₁, Finset.mem_coe.mp h₁, ↓reduceDIte] at heq
        exact (hfresh_ne h₂ heq.symm).elim
      · simp only [hφ₁, hφ₂, Finset.mem_coe.mp h₁, Finset.mem_coe.mp h₂, ↓reduceDIte] at heq
        exact congrArg Subtype.val (hfresh_inj heq)
  exact ⟨Θ, subset_subformulaClosure Ξ ζ, self_mem_subformulaClosure Ξ ζ,
    ⟨⟨isSubformulaClosed_subformulaClosure Ξ ζ, flat, fun _ _ ↦ rfl, hflat_injOn⟩⟩⟩

/-! ### Key Properties `(†)` and `(‡)` and Sandqvist's Theorem -/

private lemma baseDerivable_of_atomRule {At : Type u} {B : Base At} {a b : At}
    (hrule : BaseRule.mk {BaseRule.atom a} b ∈ B) (ha : BaseDerivable B ∅ a) :
    BaseDerivable B ∅ b := by
  rw [← BaseRule.conclusion_mk {BaseRule.atom a} b]
  refine BaseDerivable.app _ hrule fun π hπ ↦ ?_
  rw [BaseRule.premisses_mk, Finset.mem_singleton] at hπ
  subst hπ
  simpa using ha

private lemma baseDerivable_of_pairAtomRule {At : Type u} [DecidableEq (BaseRule At)]
    {B : Base At} {a b c : At} (hrule : BaseRule.mk {BaseRule.atom a, BaseRule.atom b} c ∈ B)
    (ha : BaseDerivable B ∅ a) (hb : BaseDerivable B ∅ b) : BaseDerivable B ∅ c := by
  rw [← BaseRule.conclusion_mk {BaseRule.atom a, BaseRule.atom b} c]
  refine BaseDerivable.app _ hrule fun π hπ ↦ ?_
  simp only [BaseRule.premisses_mk, Finset.mem_insert, Finset.mem_singleton] at hπ
  rcases hπ with rfl | rfl
  · simpa
  · simpa

private lemma baseSupports_union_atom {At : Type u} {Θ : Finset (IntFormula At)}
    {F : Flattening At Θ} {C : Base At} {φ ψ : IntFormula At} (h : BaseSupports C {φ} ψ)
    (hih : BaseSupportsFormula (C ∪ {BaseRule.atom (F.flat φ)}) (.var (F.flat φ)) ↔
      BaseSupportsFormula (C ∪ {BaseRule.atom (F.flat φ)}) φ) :
    BaseSupportsFormula (C ∪ {BaseRule.atom (F.flat φ)}) ψ :=
  baseSupports_iff_forall_extends.mp h Set.subset_union_left fun _ hθ ↦ Finset.mem_singleton.mp hθ ▸
    hih.mp (baseSupportsFormula_var.mpr (BaseDerivable.of_atom_mem (Or.inr (Set.mem_singleton _))))

/-- Property `(†)`: for every `γ ∈ Θ` and every extension `B ⊇ F.simBase`,
`⊩_B γ^\flat` iff `⊩_B γ`. -/
theorem baseSupportsFormula_flat_iff {At : Type u} {Θ : Finset (IntFormula At)}
    (F : Flattening At Θ) {γ : IntFormula At} (hγ : γ ∈ Θ) {B : Base At}
    (hB : F.simBase ⊆ B) :
    BaseSupportsFormula B (.var (F.flat γ)) ↔ BaseSupportsFormula B γ := by
  classical
  induction γ generalizing B with
  | var p => rw [F.flat_var p hγ]
  | bot =>
      rw [baseSupportsFormula_var, baseSupportsFormula_bot]
      exact ⟨fun hbot p ↦ baseDerivable_of_atomRule (hB (F.mem_simBase_botE hγ p)) hbot,
        fun h ↦ h (F.flat .bot)⟩
  | and φ ψ ihφ ihψ =>
      have hφ := F.closed.and_left hγ; have hψ := F.closed.and_right hγ
      rw [baseSupportsFormula_var, baseSupportsFormula_and,
        ← ihφ hφ hB, ← ihψ hψ hB, baseSupportsFormula_var, baseSupportsFormula_var]
      exact ⟨fun hand ↦
          ⟨baseDerivable_of_atomRule (hB (F.mem_simBase_andEL hγ)) hand,
           baseDerivable_of_atomRule (hB (F.mem_simBase_andER hγ)) hand⟩,
        fun ⟨hdφ, hdψ⟩ ↦ baseDerivable_of_pairAtomRule (hB (F.mem_simBase_andI hγ)) hdφ hdψ⟩
  | imp φ ψ ihφ ihψ =>
      have hφ := F.closed.imp_left hγ; have hψ := F.closed.imp_right hγ
      rw [baseSupportsFormula_var, baseSupportsFormula_imp]
      refine ⟨fun himp ↦ baseSupports_iff_forall_extends.mpr fun C hBC hC ↦ ?_, fun h ↦ ?_⟩
      · have hNC := hB.trans hBC
        have hdφ := baseSupportsFormula_var.mp ((ihφ hφ hNC).mpr (hC φ (by simp)))
        exact (ihψ hψ hNC).mp (baseSupportsFormula_var.mpr
          (baseDerivable_of_pairAtomRule (hNC (F.mem_simBase_impE hγ)) hdφ
            (himp.mono hBC Set.Subset.rfl)))
      · rw [← BaseRule.conclusion_mk {BaseRule.mk {BaseRule.atom (F.flat φ)} (F.flat ψ)}
          (F.flat (.imp φ ψ))]
        refine BaseDerivable.app _ (hB (F.mem_simBase_impI hγ)) fun π hπ ↦ ?_
        rw [BaseRule.premisses_mk, Finset.mem_singleton] at hπ; subst hπ
        simp only [BaseRule.premisses_mk, Finset.coe_singleton, BaseRule.conclusion_mk]
        exact baseSupportsFormula_var.mp ((ihψ hψ (hB.trans Set.subset_union_left)).mpr
          (baseSupports_union_atom h (ihφ hφ (hB.trans Set.subset_union_left))))
  | or φ ψ ihφ ihψ =>
      have hφ := F.closed.or_left hγ; have hψ := F.closed.or_right hγ
      rw [baseSupportsFormula_var, baseSupportsFormula_or]
      refine ⟨fun hor C hBC p hφp hψp ↦ ?_, fun h ↦ ?_⟩
      · have hNC := hB.trans hBC
        rw [baseSupportsFormula_var, ← BaseRule.conclusion_mk
          {BaseRule.atom (F.flat (.or φ ψ)), BaseRule.mk {BaseRule.atom (F.flat φ)} p,
           BaseRule.mk {BaseRule.atom (F.flat ψ)} p} p]
        refine BaseDerivable.app _ (hNC (F.mem_simBase_orE hγ p)) fun π hπ ↦ ?_
        simp only [BaseRule.premisses_mk, Finset.mem_insert, Finset.mem_singleton] at hπ
        rcases hπ with rfl | rfl | rfl
        · simpa using hor.mono hBC Set.Subset.rfl
        · simp only [BaseRule.premisses_mk, Finset.coe_singleton, BaseRule.conclusion_mk]
          exact baseSupportsFormula_var.mp
            (baseSupports_union_atom hφp (ihφ hφ (hNC.trans Set.subset_union_left)))
        · simp only [BaseRule.premisses_mk, Finset.coe_singleton, BaseRule.conclusion_mk]
          exact baseSupportsFormula_var.mp
            (baseSupports_union_atom hψp (ihψ hψ (hNC.trans Set.subset_union_left)))
      · refine baseSupportsFormula_var.mp (h Set.Subset.rfl (F.flat (.or φ ψ))
          (baseSupports_iff_forall_extends.mpr fun D hBD hD ↦ baseSupportsFormula_var.mpr
            (baseDerivable_of_atomRule ((hB.trans hBD) (F.mem_simBase_orIL hγ))
              (baseSupportsFormula_var.mp ((ihφ hφ (hB.trans hBD)).mpr (hD φ (by simp))))))
          (baseSupports_iff_forall_extends.mpr fun D hBD hD ↦ baseSupportsFormula_var.mpr
            (baseDerivable_of_atomRule ((hB.trans hBD) (F.mem_simBase_orIR hγ))
              (baseSupportsFormula_var.mp ((ihψ hψ (hB.trans hBD)).mpr (hD ψ (by simp)))))))

private lemma njDeriv_sharp_of_baseDerivable_simBase_union_atoms
    {At : Type u} {Θ : Finset (IntFormula At)} (F : Flattening At Θ) :
    ∀ ⦃B : Base At⦄ ⦃P : Set At⦄ ⦃q : At⦄,
      BaseDerivable B P q →
      ∀ ⦃D : Set At⦄, B = F.simBase ∪ BaseRule.atom '' D →
      NJDeriv (F.sharp '' (P ∪ D)) (F.sharp q) := by
  intro B P q h
  induction h with
  | ref hp => exact fun _ _ ↦ NJDeriv.hyp ⟨_, Or.inl hp, rfl⟩
  | @app B₀ P₀ ρ hρ _ ih =>
      intro D hB; subst hB
      have hatom : ∀ {s c} {θ : IntFormula At}, ρ = BaseRule.mk s c → θ ∈ Θ →
          BaseRule.atom (F.flat θ) ∈ s → NJDeriv (F.sharp '' (P₀ ∪ D)) θ :=
        fun {s c θ} hEq hθ hmem ↦ by
          subst hEq
          simpa [F.sharp_flat hθ] using ih (BaseRule.atom (F.flat θ))
            ((BaseRule.premisses_mk s c).symm ▸ hmem) (D := D) (by simp)
      have hdisch : ∀ {s c} {θ : IntFormula At} {b : At}, ρ = BaseRule.mk s c → θ ∈ Θ →
          BaseRule.mk {BaseRule.atom (F.flat θ)} b ∈ s →
          NJDeriv (insert θ (F.sharp '' (P₀ ∪ D))) (F.sharp b) :=
        fun {s c θ b} hEq hθ hmem ↦ by
          subst hEq
          have h₁ := ih (BaseRule.mk {BaseRule.atom (F.flat θ)} b)
            ((BaseRule.premisses_mk s c).symm ▸ hmem) (D := insert (F.flat θ) D)
            (by ext r; simp [BaseRule.premisses_mk])
          rwa [BaseRule.conclusion_mk, Set.union_insert, Set.image_insert_eq, F.sharp_flat hθ] at h₁
      rcases hρ with hρN | ⟨d, hd, rfl⟩
      · cases hρN with
        | @andI φ ψ hmem s hs =>
            rw [BaseRule.conclusion_mk, F.sharp_flat hmem]
            exact NJDeriv.andIntro (hatom rfl (F.closed.and_left hmem) ((hs _).mpr (.inl rfl)))
              (hatom rfl (F.closed.and_right hmem) ((hs _).mpr (.inr rfl)))
        | @andEL φ ψ hmem =>
            rw [BaseRule.conclusion_mk, F.sharp_flat (F.closed.and_left hmem)]
            exact NJDeriv.andElimLeft (ψ := ψ) (hatom rfl hmem (by simp))
        | @andER φ ψ hmem =>
            rw [BaseRule.conclusion_mk, F.sharp_flat (F.closed.and_right hmem)]
            exact NJDeriv.andElimRight (φ := φ) (hatom rfl hmem (by simp))
        | @impI φ ψ hmem =>
            rw [BaseRule.conclusion_mk, F.sharp_flat hmem]
            exact NJDeriv.impIntro (F.sharp_flat (F.closed.imp_right hmem) ▸
              hdisch rfl (F.closed.imp_left hmem) (by simp))
        | @impE φ ψ hmem s hs =>
            rw [BaseRule.conclusion_mk, F.sharp_flat (F.closed.imp_right hmem)]
            exact NJDeriv.impElim (φ := φ)
              (hatom rfl (F.closed.imp_left hmem) ((hs _).mpr (.inl rfl)))
              (hatom rfl hmem ((hs _).mpr (.inr rfl)))
        | @orIL φ ψ hmem =>
            rw [BaseRule.conclusion_mk, F.sharp_flat hmem]
            exact NJDeriv.orIntroLeft (hatom rfl (F.closed.or_left hmem) (by simp))
        | @orIR φ ψ hmem =>
            rw [BaseRule.conclusion_mk, F.sharp_flat hmem]
            exact NJDeriv.orIntroRight (hatom rfl (F.closed.or_right hmem) (by simp))
        | @orE φ ψ hmem p s hs =>
            rw [BaseRule.conclusion_mk]
            exact NJDeriv.orElim (φ := φ) (ψ := ψ) (hatom rfl hmem ((hs _).mpr (.inl rfl)))
              (hdisch rfl (F.closed.or_left hmem) ((hs _).mpr (.inr (.inl rfl))))
              (hdisch rfl (F.closed.or_right hmem) ((hs _).mpr (.inr (.inr rfl))))
        | botE hmem p =>
            rw [BaseRule.conclusion_mk]; exact NJDeriv.botElim (hatom rfl hmem (by simp))
      · rw [BaseRule.conclusion_atom]; exact NJDeriv.hyp ⟨d, Or.inr hd, rfl⟩

/-- Property `(‡)`: every atomic derivability `P ⊢_N q` in Sandqvist's simulation base `N`
sharpens to an `NJ` derivation `P^\natural ⊢_NJ q^\natural`. -/
theorem njDeriv_sharp_of_baseDerivable_simBase {At : Type u} {Θ : Finset (IntFormula At)}
    (F : Flattening At Θ) {P : Set At} {q : At} (h : BaseDerivable F.simBase P q) :
    NJDeriv (F.sharp '' P) (F.sharp q) := by
  simpa using njDeriv_sharp_of_baseDerivable_simBase_union_atoms F h (D := ∅) (by simp)

/-- Finite-context form of Property `(‡)`: `P ⊢_N q` sharpens to `NJFinDeriv (P.image F.sharp)`. -/
theorem njFinDeriv_sharp_of_baseDerivable_simBase {At : Type u} [DecidableEq At]
    {Θ : Finset (IntFormula At)} (F : Flattening At Θ) {P : Finset At} {q : At}
    (h : BaseDerivable F.simBase (↑P) q) : NJFinDeriv (P.image F.sharp) (F.sharp q) := by
  rw [njFinDeriv_iff, Finset.coe_image]; exact njDeriv_sharp_of_baseDerivable_simBase F h

/-- Completeness direction of Sandqvist's theorem: if `Γ ⊩ φ` over an infinite atom carrier `At`,
then `Γ ⊢_NJ φ`. -/
theorem njFinDeriv_of_baseEntails {At : Type u} [Infinite At]
    {Γ : Finset (IntFormula At)} {φ : IntFormula At} (h : BaseEntails Γ φ) : NJFinDeriv Γ φ := by
  classical
  obtain ⟨Θ, hΓΘ, hφΘ, ⟨F⟩⟩ := exists_flattening Γ φ
  have hSupp :
      BaseSupports F.simBase ((Γ.image F.flat).image IntFormula.var) (.var (F.flat φ)) :=
    baseSupports_iff_forall_extends.mpr fun B hNB hB ↦ (baseSupportsFormula_flat_iff F hφΘ hNB).mpr
      (baseSupports_iff_forall_extends.mp (baseEntails_iff.mp h B) Set.Subset.rfl fun γ hγ ↦
        (baseSupportsFormula_flat_iff F (hΓΘ γ hγ) hNB).mp
          (hB _ (Finset.mem_image.mpr ⟨F.flat γ, Finset.mem_image_of_mem _ hγ, rfl⟩)))
  have hNJ := njDeriv_sharp_of_baseDerivable_simBase F
    (baseDerivable_iff_baseSupports_image_var.mpr hSupp)
  rw [F.sharp_flat hφΘ] at hNJ
  have hEq : F.sharp '' (↑(Γ.image F.flat) : Set At) = (↑Γ : Set (IntFormula At)) := by
    ext ψ; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨by rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩; rwa [F.sharp_flat (hΓΘ γ hγ)],
      fun hψ ↦ ⟨F.flat ψ, ⟨ψ, hψ, rfl⟩, F.sharp_flat (hΓΘ ψ hψ)⟩⟩
  exact njFinDeriv_iff.mpr (hEq ▸ hNJ)

/-- Sandqvist's soundness and completeness theorem: for any finite context `Γ` over an infinite
atom carrier `At`, `Γ ⊢_NJ φ` iff `Γ ⊩ φ`. -/
theorem njFinDeriv_iff_baseEntails {At : Type u} [Infinite At]
    {Γ : Finset (IntFormula At)} {φ : IntFormula At} : NJFinDeriv Γ φ ↔ BaseEntails Γ φ :=
  ⟨baseEntails_of_njFinDeriv, njFinDeriv_of_baseEntails⟩

end Papers.arxiv_2607_13855
end
