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
public import Papers.arxiv_2601_07116.NMonoidCong
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Counterexample to the Existential Lattice-Embedding Claim in Proposition 1.3

Constructs the variety `vN` of pointed left `NMonoid`-acts in the countable algebraic first-order
language `actLang`, establishes the order anti-isomorphism between `Subvariety vN` and
`NCong` (`NMonoidCong.lean`), and combines `nCong_trichotomy` with `no_bool4_proper_latticeHom`
in `idealFL` (`FreeLatticeIdeal.lean`) to prove:

1. `exists_separated_family_V_N`: there exists a countably infinite separated family
   `(aN, sigmaN)` in `vN` satisfying `aN i ⊨ sigmaN j ↔ i ≠ j`;
2. `no_latticeEmbedding_V_N`: no injective lattice homomorphism embeds `(Set ℕ, ∪, ∩)` into
   `(Subvariety vN, ⊔, ⊓)` (`Subvariety.completeLattice isEquationalVariety_V_N`).

This unconditionally refutes the `(b) => (a)` direction of Proposition 1.3(a) (`GRY.tex:316-325`)
as a lattice-embedding statement (even for countable algebraic languages).

## Main declarations

- `ActFunc`, `actLang`, `actAxioms`, `vN`, `isEquationalVariety_V_N`, `subvarietyCong`
- `aN`, `sigmaN`, `exists_separated_family_V_N`, `no_latticeEmbedding_V_N`
-/

public section

namespace Papers.arxiv_2601_07116

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Pointed Left `NMonoid`-Acts and the Congruence Anti-Isomorphism -/

section PointedActVariety

/-- Function symbols for the language of pointed left `NMonoid`-acts: a constant `0` (`zero`)
and one unary operation `f_m` (`act m`) for each `m : NMonoid`. -/
inductive ActFunc : ℕ → Type
  /-- Constant symbol `0`. -/
  | zero : ActFunc 0
  /-- Unary scalar-action symbol `f_m` (`m : NMonoid`). -/
  | act (m : NMonoid) : ActFunc 1
  deriving DecidableEq

/-- First-order algebraic language of pointed left `NMonoid`-acts. -/
abbrev actLang : Language.{0, 0} :=
  { Functions := ActFunc, Relations := fun _ ↦ Empty }

instance instIsAlgebraicActLang : actLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

private def encActFunc : (Σ l : ℕ, actLang.Functions l) → Option NMonoid
  | ⟨0, .zero⟩ => none
  | ⟨1, .act m⟩ => some m

instance instCountableActLangFunctions : Countable (Σ l : ℕ, actLang.Functions l) := by
  refine Function.Injective.countable (f := encActFunc) ?_
  rintro ⟨l₁, f₁⟩ ⟨l₂, f₂⟩ h
  cases f₁ <;> cases f₂ <;> cases h <;> rfl

/-- Constant term `0` in `actLang`. -/
@[expose] def zeroTerm {α : Type*} : actLang.Term α :=
  Term.func ActFunc.zero Fin.elim0

/-- Unary action term `f_m(x)` in `actLang`. -/
@[expose] def actTerm (m : NMonoid) {α : Type*} (x : α) : actLang.Term α :=
  Term.func (ActFunc.act m) (fun _ ↦ Term.var x)

/-- Nested unary action term `f_{m₁}(f_{m₂}(x))`. -/
@[expose] def actTerm2 (m₁ m₂ : NMonoid) {α : Type*} (x : α) : actLang.Term α :=
  Term.func (ActFunc.act m₁) (fun _ ↦ actTerm m₂ x)

/-- Axiomatization of pointed left `NMonoid`-acts `vN`:
1. `f_1(x₀) ≈ x₀`
2. `f_{m₁}(f_{m₂}(x₀)) ≈ f_{m₁ * m₂}(x₀)`
3. `f_0(x₀) ≈ 0`
4. `f_m(0) ≈ 0` -/
@[expose] def actAxioms : Set actLang.FinEquation :=
  {⟨1, actTerm 1 0, Term.var 0⟩, ⟨1, actTerm 0 0, zeroTerm⟩} ∪
    (Set.range fun p : NMonoid × NMonoid ↦
      (⟨1, actTerm2 p.1 p.2 0, actTerm (p.1 * p.2) 0⟩ : actLang.FinEquation)) ∪
    (Set.range fun m : NMonoid ↦
      (⟨0, Term.func (ActFunc.act m) (fun _ ↦ zeroTerm), zeroTerm⟩ : actLang.FinEquation))

/-- Variety `vN` of pointed left `NMonoid`-acts. -/
@[expose] def vN : Set (Bundled.{0} actLang.Structure) :=
  modelsFinEquations actAxioms

theorem isEquationalVariety_V_N : IsEquationalVariety vN :=
  ⟨actAxioms, rfl⟩

private lemma vN_act_one {M : Bundled.{0} actLang.Structure} (hM : M ∈ vN) (x : M) :
    Structure.funMap (L := actLang) (ActFunc.act (1 : NMonoid)) (fun _ ↦ x) = x := by
  have heq : (⟨1, actTerm 1 0, Term.var 0⟩ : actLang.FinEquation) ∈ actAxioms :=
    Or.inl (Or.inl (Set.mem_insert _ _))
  have h := hM _ heq (fun _ ↦ x)
  simpa [actTerm, Term.realize_func, Term.realize_var] using h

private lemma vN_act_mul {M : Bundled.{0} actLang.Structure} (hM : M ∈ vN)
    (m₁ m₂ : NMonoid) (x : M) :
    Structure.funMap (L := actLang) (ActFunc.act m₁)
      (fun _ ↦ Structure.funMap (L := actLang) (ActFunc.act m₂) (fun _ ↦ x)) =
      Structure.funMap (L := actLang) (ActFunc.act (m₁ * m₂)) (fun _ ↦ x) := by
  have heq : (⟨1, actTerm2 m₁ m₂ 0, actTerm (m₁ * m₂) 0⟩ : actLang.FinEquation) ∈ actAxioms :=
    Or.inl (Or.inr ⟨(m₁, m₂), rfl⟩)
  have h := hM _ heq (fun _ ↦ x)
  simpa [actTerm2, actTerm, Term.realize_func, Term.realize_var] using h

private lemma vN_act_zero_var {M : Bundled.{0} actLang.Structure} (hM : M ∈ vN) (x : M) :
    Structure.funMap (L := actLang) (ActFunc.act (0 : NMonoid)) (fun _ ↦ x) =
      Structure.funMap (L := actLang) ActFunc.zero Fin.elim0 := by
  have heq : (⟨1, actTerm 0 0, zeroTerm⟩ : actLang.FinEquation) ∈ actAxioms :=
    Or.inl (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have h := hM _ heq (fun _ ↦ x)
  dsimp only [actTerm, zeroTerm] at h
  rw [Term.realize_func, Term.realize_func] at h
  simp only [Term.realize_var] at h
  have hfun : (fun i : Fin 0 ↦ (Fin.elim0 i : actLang.Term (Fin 1)).realize (fun _ ↦ x)) =
      Fin.elim0 := Subsingleton.elim _ _
  rwa [hfun] at h

private lemma vN_act_of_zero {M : Bundled.{0} actLang.Structure} (hM : M ∈ vN)
    (m : NMonoid) :
    Structure.funMap (L := actLang) (ActFunc.act m)
      (fun _ ↦ Structure.funMap (L := actLang) ActFunc.zero (Fin.elim0 : Fin 0 → M)) =
      Structure.funMap (L := actLang) ActFunc.zero (Fin.elim0 : Fin 0 → M) := by
  have heq : (⟨0, Term.func (ActFunc.act m) (fun _ ↦ zeroTerm), zeroTerm⟩ :
      actLang.FinEquation) ∈ actAxioms := Or.inr ⟨m, rfl⟩
  have h := hM _ heq (Fin.elim0 : Fin 0 → M)
  simp only [zeroTerm, Term.realize_func] at h
  have h1 : (fun j : Fin 0 ↦ @Term.realize actLang M M.str (Fin 0)
      (Fin.elim0 : Fin 0 → M) (Fin.elim0 j)) = Fin.elim0 := Subsingleton.elim _ _
  rwa [h1] at h

/-- Normal form of a term in `actLang`: either `none` (denoting `0`) or `some (m, i)` (denoting
`f_m(x_i)`). -/
@[expose] def termNorm {α : Type*} : actLang.Term α → Option (NMonoid × α)
  | .var i => some (1, i)
  | .func .zero _ => none
  | .func (.act m) ts =>
    match termNorm (ts 0) with
    | none => none
    | some (m', i) => some (m * m', i)

private lemma realize_termNorm {M : Bundled.{0} actLang.Structure} (hM : M ∈ vN)
    {α : Type*} (t : actLang.Term α) (ρ : α → M) :
    t.realize ρ =
      match termNorm t with
      | none => Structure.funMap (L := actLang) ActFunc.zero Fin.elim0
      | some (m, i) => Structure.funMap (L := actLang) (ActFunc.act m) (fun _ ↦ ρ i) := by
  induction t with
  | var i =>
    simp only [termNorm, Term.realize_var]
    exact (vN_act_one hM (ρ i)).symm
  | @func n f ts ih =>
    cases f with
    | zero =>
      dsimp only [termNorm]
      rw [Term.realize_func]
      exact congrArg (Structure.funMap (L := actLang) ActFunc.zero) (Subsingleton.elim _ Fin.elim0)
    | act m =>
      have hts : (fun i : Fin 1 ↦ (ts i).realize ρ) = (fun _ ↦ (ts 0).realize ρ) := by
        ext i; fin_cases i; rfl
      dsimp only [termNorm]
      rw [Term.realize_func, hts, ih 0]
      cases hnorm : termNorm (ts 0) with
      | none => exact vN_act_of_zero hM m
      | some p => exact vN_act_mul hM m p.1 (ρ p.2)

/-- Congruence on `NMonoid` induced by a subvariety `U : FirstOrder.Language.Subvariety vN`. -/
@[expose] def subvarietyCong (U : FirstOrder.Language.Subvariety vN) : NCong where
  rel := { p | ⟨1, actTerm p.1 0, actTerm p.2 0⟩ ∈ finEquationalTheory U.1 }
  equiv := by
    refine ⟨?_, ?_, ?_⟩
    · intro u; rw [Set.mem_ofPred_eq, mem_finEquationalTheory_iff]; intro M _ ρ; rfl
    · intro u v h; rw [Set.mem_ofPred_eq, mem_finEquationalTheory_iff] at h ⊢
      intro M hM ρ; exact (h M hM ρ).symm
    · intro u v w h1 h2; rw [Set.mem_ofPred_eq, mem_finEquationalTheory_iff] at h1 h2 ⊢
      intro M hM ρ; exact (h1 M hM ρ).trans (h2 M hM ρ)
  mul_left w {u v} h := by
    rw [Set.mem_ofPred_eq, mem_finEquationalTheory_iff] at h ⊢
    intro M hM ρ
    have hMV := U.2.2 hM
    have hev := h M hM ρ
    have hl : (actTerm (w * u) (0 : Fin 1)).realize ρ =
        Structure.funMap (L := actLang) (ActFunc.act w) (fun _ ↦ (actTerm u 0).realize ρ) := by
      simp only [actTerm, Term.realize_func, Term.realize_var]
      exact (vN_act_mul hMV w u (ρ 0)).symm
    have hr : (actTerm (w * v) (0 : Fin 1)).realize ρ =
        Structure.funMap (L := actLang) (ActFunc.act w) (fun _ ↦ (actTerm v 0).realize ρ) := by
      simp only [actTerm, Term.realize_func, Term.realize_var]
      exact (vN_act_mul hMV w v (ρ 0)).symm
    rw [hl, hr, hev]
  mul_right {u v} w h := by
    rw [Set.mem_ofPred_eq, mem_finEquationalTheory_iff] at h ⊢
    intro M hM ρ
    have hMV := U.2.2 hM
    have hev := h M hM (fun _ ↦ Structure.funMap (L := actLang) (ActFunc.act w) (fun _ ↦ ρ 0))
    have hl : (actTerm (u * w) (0 : Fin 1)).realize ρ =
        (actTerm u (0 : Fin 1)).realize
          (fun _ ↦ Structure.funMap (L := actLang) (ActFunc.act w) (fun _ ↦ ρ 0)) := by
      simp only [actTerm, Term.realize_func, Term.realize_var]
      exact (vN_act_mul hMV u w (ρ 0)).symm
    have hr : (actTerm (v * w) (0 : Fin 1)).realize ρ =
        (actTerm v (0 : Fin 1)).realize
          (fun _ ↦ Structure.funMap (L := actLang) (ActFunc.act w) (fun _ ↦ ρ 0)) := by
      simp only [actTerm, Term.realize_func, Term.realize_var]
      exact (vN_act_mul hMV v w (ρ 0)).symm
    rw [hl, hr, hev]

/-- Quotient `NMonoid / Φ` equipped with the canonical `actLang.Structure`. -/
def NQuot (Φ : NCong) : Type := Quot (fun x y ↦ (x, y) ∈ Φ.rel)

@[instance_reducible]
private def instActStructureNQuot (Φ : NCong) : actLang.Structure (NQuot Φ) where
  funMap
    | .zero, _ => Quot.mk _ 0
    | .act m, x => Quot.lift (fun a ↦ Quot.mk _ (m * a))
        (fun _ _ h ↦ Quot.sound (Φ.mul_left m h)) (x 0)
  RelMap r _ := r.elim

private lemma bundledNQuot_mem_V_N (Φ : NCong) :
    @Bundled.of actLang.Structure (NQuot Φ) (instActStructureNQuot Φ) ∈ vN := by
  intro e he ρ
  rcases he with (he | ⟨⟨m₁, m₂⟩, rfl⟩) | ⟨m, rfl⟩
  · rcases he with rfl | he
    · dsimp only [actTerm, Term.realize_func, Term.realize_var]
      change Quot.lift (fun a ↦ Quot.mk (fun x y ↦ (x, y) ∈ Φ.rel) ((1 : NMonoid) * a)) _ (ρ 0) =
        ρ 0
      induction ρ 0 using Quot.ind with
      | _ a => exact congrArg (Quot.mk _) (mulN_one_left a)
    · rw [Set.mem_singleton_iff] at he; subst he
      dsimp only [actTerm, zeroTerm, Term.realize_func, Term.realize_var]
      change Quot.lift (fun a ↦ Quot.mk (fun x y ↦ (x, y) ∈ Φ.rel) ((0 : NMonoid) * a)) _ (ρ 0) =
        Quot.mk _ 0
      induction ρ 0 using Quot.ind with
      | _ a => exact congrArg (Quot.mk _) (mulN_zero_left a)
  · dsimp only [actTerm2, actTerm, Term.realize_func, Term.realize_var]
    change Quot.lift (fun a ↦ Quot.mk (fun x y ↦ (x, y) ∈ Φ.rel) (m₁ * a)) _
        (Quot.lift (fun a ↦ Quot.mk _ (m₂ * a)) _ (ρ 0)) =
      Quot.lift (fun a ↦ Quot.mk _ ((m₁ * m₂) * a)) _ (ρ 0)
    induction ρ 0 using Quot.ind with
    | _ a => exact congrArg (Quot.mk _) (mulN_assoc m₁ m₂ a).symm
  · dsimp only [zeroTerm, Term.realize_func]
    exact congrArg (Quot.mk _) (mulN_zero_right m)

/-- Equational variety defined by a two-sided congruence `Φ : NCong`. -/
private def varietyOfCong (Φ : NCong) : FirstOrder.Language.Subvariety vN :=
  ⟨modelsFinEquations
    (actAxioms ∪ { e : actLang.FinEquation | ∃ u v : NMonoid, (u, v) ∈ Φ.rel ∧
      e = ⟨1, actTerm u 0, actTerm v 0⟩ }),
    ⟨_, rfl⟩,
    fun _M hM _ he ρ ↦ hM _ (Or.inl he) ρ⟩

private lemma bundledNQuot_mem_varietyOfCong (Φ : NCong) :
    @Bundled.of actLang.Structure (NQuot Φ) (instActStructureNQuot Φ) ∈
      (varietyOfCong Φ).1 := by
  intro e he ρ
  rcases he with he | ⟨u, v, huv, rfl⟩
  · exact bundledNQuot_mem_V_N Φ e he ρ
  · dsimp only [actTerm, Term.realize_func, Term.realize_var]
    change Quot.lift (fun a ↦ Quot.mk (fun x y ↦ (x, y) ∈ Φ.rel) (u * a)) _ (ρ 0) =
      Quot.lift (fun a ↦ Quot.mk _ (v * a)) _ (ρ 0)
    induction ρ 0 using Quot.ind with
    | _ a => exact Quot.sound (Φ.mul_right a huv)

private lemma subvarietyCong_varietyOfCong (Φ : NCong) :
    subvarietyCong (varietyOfCong Φ) = Φ := by
  ext ⟨u, v⟩
  constructor
  · intro huv
    dsimp only [subvarietyCong] at huv
    rw [Set.mem_ofPred_eq, mem_finEquationalTheory_iff] at huv
    let B := @Bundled.of actLang.Structure (NQuot Φ) (instActStructureNQuot Φ)
    have hB := huv B (bundledNQuot_mem_varietyOfCong Φ)
      (fun _ ↦ Quot.mk (fun x y ↦ (x, y) ∈ Φ.rel) 1)
    dsimp only [actTerm, Term.realize_func, Term.realize_var] at hB
    change Quot.mk (fun x y ↦ (x, y) ∈ Φ.rel) (u * 1) = Quot.mk _ (v * 1) at hB
    rw [mul_one, mul_one] at hB
    exact Φ.equiv.eqvGen_iff.mp (Quot.eq.mp hB)
  · intro huv
    dsimp only [subvarietyCong]
    rw [Set.mem_ofPred_eq, mem_finEquationalTheory_iff]
    intro M hM ρ
    exact hM _ (Or.inr ⟨u, v, huv, rfl⟩) ρ

private lemma subvarietyCong_le_iff (U₁ U₂ : FirstOrder.Language.Subvariety vN) :
    subvarietyCong U₂ ≤ subvarietyCong U₁ ↔ U₁ ≤ U₂ := by
  constructor
  · intro hcong
    have hth : finEquationalTheory U₂.1 ⊆ finEquationalTheory U₁.1 := by
      rintro ⟨n, t₁, t₂⟩ he
      rw [mem_finEquationalTheory_iff] at he ⊢
      intro M hM ρ
      have hMV := U₁.2.2 hM
      rw [realize_termNorm hMV t₁ ρ, realize_termNorm hMV t₂ ρ]
      have hcong_eq : ∀ u v : NMonoid, (u, v) ∈ (subvarietyCong U₂).rel →
          ∀ x : M, Structure.funMap (L := actLang) (ActFunc.act u) (fun _ ↦ x) =
            Structure.funMap (L := actLang) (ActFunc.act v) (fun _ ↦ x) := by
        intro u v huv x
        have heq := (mem_finEquationalTheory_iff.mp (hcong huv)) M hM (fun _ ↦ x)
        simpa [actTerm, Term.realize_func, Term.realize_var] using heq
      have hzero_M : ∀ u : NMonoid, (u, (0 : NMonoid)) ∈ (subvarietyCong U₂).rel →
          ∀ x : M, Structure.funMap (L := actLang) (ActFunc.act u) (fun _ ↦ x) =
            Structure.funMap (L := actLang) ActFunc.zero Fin.elim0 := by
        intro u hu x
        have heq := hcong_eq u 0 hu x
        rwa [vN_act_zero_var hMV x] at heq
      have hU2_cong : ∀ u v : NMonoid,
          (∀ (N : Bundled.{0} actLang.Structure), N ∈ U₂.1 →
            ∀ x : N, Structure.funMap (L := actLang) (ActFunc.act u) (fun _ ↦ x) =
              Structure.funMap (L := actLang) (ActFunc.act v) (fun _ ↦ x)) →
          (u, v) ∈ (subvarietyCong U₂).rel := by
        intro u v hN
        dsimp only [subvarietyCong]
        rw [Set.mem_ofPred_eq, mem_finEquationalTheory_iff]
        intro N hNU2 σ
        simpa [actTerm, Term.realize_func, Term.realize_var] using hN N hNU2 (σ 0)
      cases hn1 : termNorm t₁ with
      | none =>
        cases hn2 : termNorm t₂ with
        | none => rfl
        | some p₂ =>
          have hp2 : (p₂.1, (0 : NMonoid)) ∈ (subvarietyCong U₂).rel := by
            apply hU2_cong
            intro N hNU2 x
            have hNV := U₂.2.2 hNU2
            have heN := he N hNU2 (fun _ ↦ x)
            rw [realize_termNorm hNV t₁, realize_termNorm hNV t₂, hn1, hn2] at heN
            dsimp only at heN
            rw [← heN, vN_act_zero_var hNV x]
          exact (hzero_M p₂.1 hp2 (ρ p₂.2)).symm
      | some p₁ =>
        cases hn2 : termNorm t₂ with
        | none =>
          have hp1 : (p₁.1, (0 : NMonoid)) ∈ (subvarietyCong U₂).rel := by
            apply hU2_cong
            intro N hNU2 x
            have hNV := U₂.2.2 hNU2
            have heN := he N hNU2 (fun _ ↦ x)
            rw [realize_termNorm hNV t₁, realize_termNorm hNV t₂, hn1, hn2] at heN
            dsimp only at heN
            rw [heN, vN_act_zero_var hNV x]
          exact hzero_M p₁.1 hp1 (ρ p₁.2)
        | some p₂ =>
          by_cases hij : p₁.2 = p₂.2
          · dsimp only; rw [hij]
            have hp12 : (p₁.1, p₂.1) ∈ (subvarietyCong U₂).rel := by
              apply hU2_cong
              intro N hNU2 x
              have hNV := U₂.2.2 hNU2
              have heN := he N hNU2 (fun _ ↦ x)
              rw [realize_termNorm hNV t₁, realize_termNorm hNV t₂, hn1, hn2] at heN
              dsimp only at heN
              exact heN
            exact hcong_eq p₁.1 p₂.1 hp12 (ρ p₂.2)
          · have hp1 : (p₁.1, (0 : NMonoid)) ∈ (subvarietyCong U₂).rel := by
              apply hU2_cong
              intro N hNU2 x
              have hNV := U₂.2.2 hNU2
              let σ : Fin n → N := fun k ↦
                if k = p₁.2 then x else Structure.funMap (L := actLang) ActFunc.zero Fin.elim0
              have heN := he N hNU2 σ
              rw [realize_termNorm hNV t₁, realize_termNorm hNV t₂, hn1, hn2] at heN
              dsimp only at heN
              have hσ1 : σ p₁.2 = x := by simp [σ]
              have hσ2 : σ p₂.2 = Structure.funMap (L := actLang) ActFunc.zero Fin.elim0 := by
                simp [σ, Ne.symm hij]
              rw [hσ1, hσ2, vN_act_of_zero hNV p₂.1] at heN
              rw [heN, vN_act_zero_var hNV x]
            have hp2 : (p₂.1, (0 : NMonoid)) ∈ (subvarietyCong U₂).rel := by
              apply hU2_cong
              intro N hNU2 x
              have hNV := U₂.2.2 hNU2
              let σ : Fin n → N := fun k ↦
                if k = p₂.2 then x else Structure.funMap (L := actLang) ActFunc.zero Fin.elim0
              have heN := he N hNU2 σ
              rw [realize_termNorm hNV t₁, realize_termNorm hNV t₂, hn1, hn2] at heN
              dsimp only at heN
              have hσ1 : σ p₁.2 = Structure.funMap (L := actLang) ActFunc.zero Fin.elim0 := by
                simp [σ, hij]
              have hσ2 : σ p₂.2 = x := by simp [σ]
              rw [hσ1, hσ2, vN_act_of_zero hNV p₁.1] at heN
              rw [← heN, vN_act_zero_var hNV x]
            exact (hzero_M p₁.1 hp1 (ρ p₁.2)).trans (hzero_M p₂.1 hp2 (ρ p₂.2)).symm
    have hmod1 := isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp U₁.2.1
    have hmod2 := isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp U₂.2.1
    rw [FirstOrder.Language.Subvariety.le_iff_subset, hmod1, hmod2]
    exact modelsFinEquations_anti hth
  · intro hU u v huv
    dsimp only [subvarietyCong] at huv ⊢
    rw [Set.mem_ofPred_eq, mem_finEquationalTheory_iff] at huv ⊢
    intro M hM ρ
    exact huv M (hU hM) ρ

private lemma subvarietyCong_inj : Function.Injective subvarietyCong := by
  intro U₁ U₂ h
  apply le_antisymm
  · exact (subvarietyCong_le_iff U₁ U₂).mp (le_of_eq h.symm)
  · exact (subvarietyCong_le_iff U₂ U₁).mp (le_of_eq h)

private lemma subvariety_completeLattice_le_iff_VN {U₁ U₂ : FirstOrder.Language.Subvariety vN} :
    @LE.le _ (FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N).toLE U₁ U₂ ↔
      U₁ ≤ U₂ :=
  (@inf_eq_left (FirstOrder.Language.Subvariety vN)
      (FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N).toSemilatticeInf
      U₁ U₂).symm.trans
    ⟨fun h ↦ Set.inter_eq_left.mp
      ((FirstOrder.Language.Subvariety.completeLattice_inf_coe
        isEquationalVariety_V_N U₁ U₂).symm.trans
        (congrArg (fun S : FirstOrder.Language.Subvariety vN ↦ S.1) h)),
     fun h ↦ FirstOrder.Language.Subvariety.ext
      ((FirstOrder.Language.Subvariety.completeLattice_inf_coe
        isEquationalVariety_V_N U₁ U₂).trans
        (Set.inter_eq_left.mpr h))⟩

private lemma subvarietyCong_join (U₁ U₂ : FirstOrder.Language.Subvariety vN) :
    let _ := FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N
    subvarietyCong (U₁ ⊔ U₂) = (subvarietyCong U₁).meet (subvarietyCong U₂) := by
  let _ := FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N
  apply le_antisymm
  · refine NCong.le_meet ?_ ?_
    · exact (subvarietyCong_le_iff U₁ _).mpr (subvariety_completeLattice_le_iff_VN.mp
        (@le_sup_left _
          (FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N).toSemilatticeSup
          U₁ U₂))
    · exact (subvarietyCong_le_iff U₂ _).mpr (subvariety_completeLattice_le_iff_VN.mp
        (@le_sup_right _
          (FirstOrder.Language.Subvariety.completeLattice
            isEquationalVariety_V_N).toSemilatticeSup
          U₁ U₂))
  · let W := varietyOfCong ((subvarietyCong U₁).meet (subvarietyCong U₂))
    have hW1 : U₁ ≤ W := (subvarietyCong_le_iff U₁ W).mp
      (by rw [subvarietyCong_varietyOfCong]; exact NCong.meet_le_left _ _)
    have hW2 : U₂ ≤ W := (subvarietyCong_le_iff U₂ W).mp
      (by rw [subvarietyCong_varietyOfCong]; exact NCong.meet_le_right _ _)
    have hJW : U₁ ⊔ U₂ ≤ W := subvariety_completeLattice_le_iff_VN.mp
      (@sup_le _
        (FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N).toSemilatticeSup
        U₁ U₂ W (subvariety_completeLattice_le_iff_VN.mpr hW1)
        (subvariety_completeLattice_le_iff_VN.mpr hW2))
    have hle := (subvarietyCong_le_iff _ W).mpr hJW
    rwa [subvarietyCong_varietyOfCong] at hle

private lemma subvarietyCong_meet (U₁ U₂ : FirstOrder.Language.Subvariety vN) :
    let _ := FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N
    subvarietyCong (U₁ ⊓ U₂) = (subvarietyCong U₁).join (subvarietyCong U₂) := by
  let _ := FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N
  apply le_antisymm
  · let W := varietyOfCong ((subvarietyCong U₁).join (subvarietyCong U₂))
    have hW1 : W ≤ U₁ := (subvarietyCong_le_iff W U₁).mp
      (by rw [subvarietyCong_varietyOfCong]; exact NCong.le_join_left _ _)
    have hW2 : W ≤ U₂ := (subvarietyCong_le_iff W U₂).mp
      (by rw [subvarietyCong_varietyOfCong]; exact NCong.le_join_right _ _)
    have hWJ : W ≤ U₁ ⊓ U₂ := subvariety_completeLattice_le_iff_VN.mp
      (@le_inf _
        (FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N).toSemilatticeInf
        W U₁ U₂ (subvariety_completeLattice_le_iff_VN.mpr hW1)
        (subvariety_completeLattice_le_iff_VN.mpr hW2))
    have hle := (subvarietyCong_le_iff W _).mpr hWJ
    rwa [subvarietyCong_varietyOfCong] at hle
  · refine NCong.join_le ?_ ?_
    · exact (subvarietyCong_le_iff (U₁ ⊓ U₂) U₁).mpr (subvariety_completeLattice_le_iff_VN.mp
        (@inf_le_left _
          (FirstOrder.Language.Subvariety.completeLattice
            isEquationalVariety_V_N).toSemilatticeInf
          U₁ U₂))
    · exact (subvarietyCong_le_iff (U₁ ⊓ U₂) U₂).mpr (subvariety_completeLattice_le_iff_VN.mp
        (@inf_le_right _
          (FirstOrder.Language.Subvariety.completeLattice
            isEquationalVariety_V_N).toSemilatticeInf
          U₁ U₂))

end PointedActVariety

/-! ### Separated Family in `vN` and Refutation of Lattice Embedding -/

section CounterexampleTheorems

/-- Co-principal ideal `{ w : LTerm | ¬ (b_i ≤ w) }`, closed downward and under `LTerm.sup` by
primality of generators in `LTerm`. -/
@[expose] def coPrincipalIdeal (i : ℕ) : IdealFL where
  carrier := { w : LTerm | leLTerm (.gen (.b i)) w = false }
  downward := by
    intro x y hyx hx
    by_contra h
    have ht : leLTerm (.gen (.b i)) y = true := Bool.eq_true_of_not_eq_false h
    exact absurd (leLTerm_trans ht hyx) (by simp only [Set.mem_ofPred_eq] at hx; rw [hx]; decide)
  sup_closed := by
    intro x y hx hy
    by_contra h
    have ht : leLTerm (.gen (.b i)) (.sup x y) = true := Bool.eq_true_of_not_eq_false h
    rcases (leLTerm_gen_sup_iff (.b i) x y).mp ht with h1 | h2
    · simp only [Set.mem_ofPred_eq] at hx; rw [hx] at h1; exact Bool.noConfusion h1
    · simp only [Set.mem_ofPred_eq] at hy; rw [hy] at h2; exact Bool.noConfusion h2

private lemma mem_coPrincipalIdeal_b_iff (i j : ℕ) :
    LTerm.gen (.b j) ∈ (coPrincipalIdeal i).carrier ↔ i ≠ j := by
  dsimp only [coPrincipalIdeal]
  rw [Set.mem_ofPred_eq, leLTerm_gen_gen]
  change decide (i = j) = false ↔ i ≠ j
  exact decide_eq_false_iff_not

/-- The `i`-th separating algebra `aN i ∈ vN` (`NMonoid / θ_{coPrincipalIdeal i}`). -/
def aN (i : ℕ) : Bundled.{0} actLang.Structure :=
  @Bundled.of actLang.Structure (NQuot (thetaCong (coPrincipalIdeal i)))
    (instActStructureNQuot (thetaCong (coPrincipalIdeal i)))

/-- The `j`-th separating identity `sigmaN j` (`f_{c_{b_j}}(x₀) ≈ f_{d_{b_j}}(x₀)`). -/
@[expose] def sigmaN (j : ℕ) : actLang.FinEquation :=
  ⟨1, actTerm (.paq [] (cA (.gen (.b j))) []) 0, actTerm (.paq [] (dA (.gen (.b j))) []) 0⟩

/-- **Condition (b) holds in `vN`**: `(aN, sigmaN)` is a countably infinite separated family in
`vN`. -/
theorem exists_separated_family_V_N :
    (∀ i : ℕ, aN i ∈ vN) ∧
      (∀ i j : ℕ, SatisfiesEquation (aN i) (sigmaN j).2.1 (sigmaN j).2.2 ↔ i ≠ j) := by
  refine ⟨fun i ↦ bundledNQuot_mem_V_N _, fun i j ↦ ?_⟩
  let Φ := thetaCong (coPrincipalIdeal i)
  constructor
  · intro hsat
    have h0 := hsat (fun _ ↦ Quot.mk (fun x y ↦ (x, y) ∈ Φ.rel) 1)
    dsimp only [sigmaN, actTerm, Term.realize_func, Term.realize_var] at h0
    change Quot.mk (fun x y ↦ (x, y) ∈ Φ.rel) (.paq [] (cA (.gen (.b j))) [] * 1) =
      Quot.mk _ (.paq [] (dA (.gen (.b j))) [] * 1) at h0
    rw [mul_one, mul_one] at h0
    have hrel := Φ.equiv.eqvGen_iff.mp (Quot.eq.mp h0)
    have hcd : RelX (coPrincipalIdeal i) (cA (.gen (.b j))) (dA (.gen (.b j))) := hrel.2.2
    exact (mem_coPrincipalIdeal_b_iff i j).mp ((relX_c_d_iff (coPrincipalIdeal i) _).mp hcd)
  · intro hij ρ
    have hmem : LTerm.gen (.b j) ∈ (coPrincipalIdeal i).carrier :=
      (mem_coPrincipalIdeal_b_iff i j).mpr hij
    have hcd : RelX (coPrincipalIdeal i) (cA (.gen (.b j))) (dA (.gen (.b j))) :=
      (relX_c_d_iff (coPrincipalIdeal i) _).mpr hmem
    have hrel : (NMonoid.paq [] (cA (.gen (.b j))) [], NMonoid.paq [] (dA (.gen (.b j))) []) ∈
        Φ.rel := ⟨rfl, rfl, hcd⟩
    dsimp only [sigmaN] at ρ ⊢
    dsimp only [actTerm, Term.realize_func, Term.realize_var]
    change Quot.lift (fun a ↦ Quot.mk (fun x y ↦ (x, y) ∈ Φ.rel)
        (.paq [] (cA (.gen (.b j))) [] * a)) _ (ρ 0) =
      Quot.lift (fun a ↦ Quot.mk _ (.paq [] (dA (.gen (.b j))) [] * a)) _ (ρ 0)
    induction ρ 0 using Quot.ind with
    | _ a => exact Quot.sound (Φ.mul_right a hrel)

/-- Helper: no injective lattice homomorphism embeds `Set (Fin 4)` into
`FirstOrder.Language.Subvariety vN`. -/
theorem no_latticeEmbedding_fin4_V_N
    (ψ : Set (Fin 4) → FirstOrder.Language.Subvariety vN) (hinj : Function.Injective ψ)
    (hjoin : ∀ S T : Set (Fin 4),
      let _ := FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N
      ψ (S ∪ T) = ψ S ⊔ ψ T)
    (hmeet : ∀ S T : Set (Fin 4),
      let _ := FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N
      ψ (S ∩ T) = ψ S ⊓ ψ T) : False := by
  let Φ : Set (Fin 4) → NCong := fun S ↦ subvarietyCong (ψ Sᶜ)
  have hΦ_inj : Function.Injective Φ := fun S T h ↦
    compl_inj_iff.mp (hinj (subvarietyCong_inj h))
  have hΦ_join : ∀ S T : Set (Fin 4), Φ (S ∪ T) = (Φ S).join (Φ T) := fun S T ↦ by
    dsimp [Φ]
    let _ := FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N
    rw [Set.compl_union, hmeet, subvarietyCong_meet]
  have hΦ_meet : ∀ S T : Set (Fin 4), Φ (S ∩ T) = (Φ S).meet (Φ T) := fun S T ↦ by
    dsimp [Φ]
    let _ := FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N
    rw [Set.compl_inter, hjoin, subvarietyCong_join]
  have hΦ_mono : ∀ {S T : Set (Fin 4)}, S ⊆ T → Φ S ≤ Φ T := fun {S T} hST ↦ by
    have heq : S = S ∩ T := Set.left_eq_inter.mpr hST
    rw [heq, hΦ_meet]
    exact NCong.meet_le_right _ _
  have hΦ_ne_top : ∀ {S : Set (Fin 4)}, S ≠ Set.univ → Φ S ≠ ⊤ := fun {S} hne htop ↦ by
    have hle : Φ Set.univ ≤ Φ S := by rw [htop]; exact le_top_nCong _
    have hge : Φ S ≤ Φ Set.univ := hΦ_mono (Set.subset_univ S)
    exact hne (hΦ_inj (le_antisymm hge hle))
  have hΦ_le_nabla : ∀ {S : Set (Fin 4)}, S ≠ Set.univ → Φ S ≤ nablaA := fun {S} hne ↦ by
    rcases nCong_trichotomy (Φ S) with htop | hnab | ⟨I, hI⟩
    · exact absurd htop (hΦ_ne_top hne)
    · rw [hnab]
    · rw [hI]; exact thetaCong_le_nablaA I
  have hΦ_ideal : ∀ S : Set (Fin 4), S ≠ Set.univ → ∃ I : IdealFL, Φ S = thetaCong I := by
    intro S hne
    rcases nCong_trichotomy (Φ S) with htop | hnab | ⟨I, hI⟩
    · exact absurd htop (hΦ_ne_top hne)
    · exfalso
      have hex : ∃ k : Fin 4, k ∉ S := by
        by_contra hall
        push Not at hall
        exact hne (Set.eq_univ_iff_forall.mpr hall)
      rcases hex with ⟨k, hk⟩
      have hsing_ne : ({k} : Set (Fin 4)) ≠ Set.univ := fun hs ↦ by
        let j : Fin 4 := if k = 0 then 1 else 0
        have hm : j ∈ ({k} : Set (Fin 4)) := hs ▸ Set.mem_univ j
        rw [Set.mem_singleton_iff] at hm
        by_cases hk0 : k = 0 <;> simp [j, hk0] at hm
        exact hk0 hm.symm
      have hjoin_le : Φ (S ∪ {k}) ≤ nablaA := by
        rw [hΦ_join]
        exact NCong.join_le (le_of_eq hnab) (hΦ_le_nabla hsing_ne)
      have hS_eq : Φ S = Φ (S ∪ {k}) := le_antisymm
        (hΦ_mono Set.subset_union_left) (by rw [hnab]; exact hjoin_le)
      exact hk (by have := hΦ_inj hS_eq; rw [this]; exact Set.mem_union_right _ rfl)
    · exact ⟨I, hI⟩
  classical
  let h : Set (Fin 4) → IdealFL := fun S ↦
    if hs : S = Set.univ then IdealFL.principal (.gen (.a 0))
    else Classical.choose (hΦ_ideal S hs)
  have hh_spec : ∀ {S : Set (Fin 4)}, S ≠ Set.univ → thetaCong (h S) = Φ S := by
    intro S hne
    simp only [h, hne, ↓reduceDIte]
    exact (Classical.choose_spec (hΦ_ideal S hne)).symm
  refine no_bool4_proper_latticeHom_idealFL h ?_ ?_ ?_
  · intro S T hS hT heq
    have hΦ : Φ S = Φ T := by rw [← hh_spec hS, ← hh_spec hT, heq]
    exact hΦ_inj hΦ
  · intro S T hS hT hST
    apply le_antisymm
    · refine (thetaCong_le_iff _ _).mp ?_
      rw [hh_spec hST, hΦ_join]
      refine NCong.join_le ?_ ?_
      · rw [← hh_spec hS]; exact (thetaCong_le_iff _ _).mpr (IdealFL.le_join_left _ _)
      · rw [← hh_spec hT]; exact (thetaCong_le_iff _ _).mpr (IdealFL.le_join_right _ _)
    · refine IdealFL.join_le ?_ ?_
      · exact (thetaCong_le_iff _ _).mp
          (by rw [hh_spec hS, hh_spec hST]; exact hΦ_mono Set.subset_union_left)
      · exact (thetaCong_le_iff _ _).mp
          (by rw [hh_spec hT, hh_spec hST]; exact hΦ_mono Set.subset_union_right)
  · intro S T hS hT
    have hST : S ∩ T ≠ Set.univ := fun heq ↦
      hS (Set.eq_univ_iff_forall.mpr fun k ↦ (heq ▸ Set.mem_univ k).1)
    apply le_antisymm
    · exact fun _ hx ↦
        ⟨(thetaCong_le_iff _ _).mp
           (by rw [hh_spec hST, hh_spec hS]; exact hΦ_mono Set.inter_subset_left) hx,
         (thetaCong_le_iff _ _).mp
           (by rw [hh_spec hST, hh_spec hT]; exact hΦ_mono Set.inter_subset_right) hx⟩
    · refine (thetaCong_le_iff _ _).mp ?_
      rw [hh_spec hST, hΦ_meet]
      refine NCong.le_meet ?_ ?_
      · rw [← hh_spec hS]; exact (thetaCong_le_iff _ _).mpr Set.inter_subset_left
      · rw [← hh_spec hT]; exact (thetaCong_le_iff _ _).mpr Set.inter_subset_right

/-- **Refutation of `(b) => (a)` as a lattice embedding in Proposition 1.3**:
no injective map from `Set ℕ` to `FirstOrder.Language.Subvariety vN` preserves joins (`∪ ↦ ⊔`)
and meets (`∩ ↦ ⊓`) in
`FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N`. -/
theorem no_latticeEmbedding_V_N
    (ψ : Set ℕ → FirstOrder.Language.Subvariety vN) (hinj : Function.Injective ψ)
    (hjoin : ∀ S T : Set ℕ,
      let _ := FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N
      ψ (S ∪ T) = ψ S ⊔ ψ T)
    (hmeet : ∀ S T : Set ℕ,
      let _ := FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N
      ψ (S ∩ T) = ψ S ⊓ ψ T) : False := by
  let emb : Set (Fin 4) → Set ℕ := fun S ↦ { n : ℕ | ∃ k : Fin 4, k ∈ S ∧ n = k.1 }
  have hemb_inj : Function.Injective emb := by
    intro S T h
    ext k
    have hk := congrArg (fun X : Set ℕ ↦ k.1 ∈ X) h
    simp only [emb, Set.mem_ofPred_eq, Fin.val_inj, exists_eq_right'] at hk
    exact iff_of_eq hk
  have hemb_union : ∀ S T : Set (Fin 4), emb (S ∪ T) = emb S ∪ emb T := by
    intro S T
    ext n
    simp only [emb, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk | hk, rfl⟩
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr ⟨k, hk, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨k, Or.inl hk, rfl⟩
      · exact ⟨k, Or.inr hk, rfl⟩
  have hemb_inter : ∀ S T : Set (Fin 4), emb (S ∩ T) = emb S ∩ emb T := by
    intro S T; ext n; simp only [emb, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, ⟨hkS, hkT⟩, rfl⟩; exact ⟨⟨k, hkS, rfl⟩, ⟨k, hkT, rfl⟩⟩
    · rintro ⟨⟨k₁, hk₁, rfl⟩, ⟨k₂, hk₂, heq⟩⟩
      have hk : k₁ = k₂ := Fin.ext heq
      subst hk; exact ⟨k₁, ⟨hk₁, hk₂⟩, rfl⟩
  refine no_latticeEmbedding_fin4_V_N (fun S ↦ ψ (emb S)) (hinj.comp hemb_inj) ?_ ?_
  · intro S T; rw [hemb_union, hjoin]
  · intro S T; rw [hemb_inter, hmeet]

end CounterexampleTheorems

end Papers.arxiv_2601_07116
