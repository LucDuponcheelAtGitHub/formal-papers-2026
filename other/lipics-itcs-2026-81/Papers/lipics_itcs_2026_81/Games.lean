module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Alexander Knop,
   "Supercritical Tradeoff Between Size and Depth for Resolution over Parities",
   lipics-itcs-2026-81, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_81.ResXor
public import Papers.lipics_itcs_2026_81.LiftedCNF
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.ProverDelayer
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Prover–Adversary, Prover–Delayer, and Bounded-Depth Width Games

This module formalizes Sections 3 and 4 of `lipics-itcs-2026-81`:
* Proper sets of partial assignments (`ProperSet`, `canonicalProperSet`).
* Prover–Adversary game and `Remark 16` (`DuplicatorStrategy` equivalence via `CslibFrontier`).
* Prover–Delayer game, `Remark 17` (`CNF.Derivation.potential_none_le_size`), and linearly
  described Delayer strategies (`LinearDesc`).
* Parity lifting (`parityGadget`, `parityInduced`, `parityLiftProper`, `Proposition 18`,
  `Lemma 19`).
* Bounded-depth width games (`IsWinningStrategy`, `Theorem 20`, `Proposition 21`,
  `gameDistance` `Δ`, and `Proposition 23`).
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

/-! ### Partial Assignments and Proper Sets -/

section PartialAssign

variable {V : Type*}

/-- Empty partial assignment `ε`. -/
@[expose] def emptyAssign : V → Option Bool := fun _ => none

theorem emptyAssign_apply (v : V) : (emptyAssign : V → Option Bool) v = none := rfl

/-- Domain of a partial assignment `ρ : V → Option Bool`. -/
@[expose] def assignDom [Fintype V] (ρ : V → Option Bool) : Finset V :=
  Finset.univ.filter fun v => (ρ v).isSome

theorem mem_assignDom_iff [Fintype V] {ρ : V → Option Bool} {v : V} :
    v ∈ assignDom ρ ↔ (ρ v).isSome = true := by
  simp [assignDom]

/-- Number of variables assigned by `ρ`. -/
@[expose] def assignCard [Fintype V] (ρ : V → Option Bool) : ℕ :=
  (assignDom ρ).card

theorem assignCard_eq_card [Fintype V] (ρ : V → Option Bool) :
    assignCard ρ = (assignDom ρ).card := rfl

/-- Restriction relation `ρ₁ ⊆ ρ₂` between partial assignments. -/
@[expose] def SubAssign (ρ₁ ρ₂ : V → Option Bool) : Prop :=
  ∀ v b, ρ₁ v = some b → ρ₂ v = some b

/-- Restriction of a total assignment `σ : V → Bool` onto `S : Finset V`. -/
@[expose] def fullToPartial [DecidableEq V] (σ : V → Bool) (S : Finset V) : V → Option Bool :=
  fun v => if v ∈ S then some (σ v) else none

theorem fullToPartial_apply [DecidableEq V] (σ : V → Bool) (S : Finset V) (v : V) :
    fullToPartial σ S v = if v ∈ S then some (σ v) else none := rfl

theorem emptyAssign_subAssign (ρ : V → Option Bool) : SubAssign emptyAssign ρ :=
  fun _ _ h => by cases h

theorem SubAssign.refl (ρ : V → Option Bool) : SubAssign ρ ρ := fun _ _ h => h

theorem SubAssign.trans {ρ₁ ρ₂ ρ₃ : V → Option Bool}
    (h₁ : SubAssign ρ₁ ρ₂) (h₂ : SubAssign ρ₂ ρ₃) : SubAssign ρ₁ ρ₃ :=
  fun v b h => h₂ v b (h₁ v b h)

theorem SubAssign.antisymm {ρ₁ ρ₂ : V → Option Bool}
    (h₁ : SubAssign ρ₁ ρ₂) (h₂ : SubAssign ρ₂ ρ₁) : ρ₁ = ρ₂ := by
  funext v
  cases h : ρ₁ v with
  | none =>
    cases h' : ρ₂ v with
    | none => rfl
    | some b => rw [h₂ v b h'] at h; cases h
  | some b => exact (h₁ v b h).symm

theorem SubAssign.update_of_none (ρ : V → Option Bool) [DecidableEq V] (v : V) (b : Bool)
    (hv : ρ v = none) : SubAssign ρ (Function.update ρ v (some b)) := by
  intro w bw hwb
  by_cases hwv : w = v
  · subst hwv; rw [hv] at hwb; cases hwb
  · rwa [Function.update_of_ne hwv]

@[simp] theorem assignDom_empty [Fintype V] : assignDom (emptyAssign : V → Option Bool) = ∅ := by
  ext v; simp [assignDom, emptyAssign]

@[simp] theorem assignCard_empty [Fintype V] : assignCard (emptyAssign : V → Option Bool) = 0 := by
  simp [assignCard, assignDom_empty]

theorem subAssign_dom_subset [Fintype V] {ρ₁ ρ₂ : V → Option Bool} (h : SubAssign ρ₁ ρ₂) :
    assignDom ρ₁ ⊆ assignDom ρ₂ := by
  intro v hv
  simp only [assignDom, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  cases hrv : ρ₁ v with
  | none => rw [hrv] at hv; cases hv
  | some b => rw [h v b hrv]; rfl

theorem subAssign_card_le [Fintype V] {ρ₁ ρ₂ : V → Option Bool} (h : SubAssign ρ₁ ρ₂) :
    assignCard ρ₁ ≤ assignCard ρ₂ :=
  Finset.card_le_card (subAssign_dom_subset h)

theorem assignCard_update_none [Fintype V] [DecidableEq V] {ρ : V → Option Bool} {v : V}
    (hv : ρ v = none) (b : Bool) :
    assignCard (Function.update ρ v (some b)) = assignCard ρ + 1 := by
  have hdom : assignDom (Function.update ρ v (some b)) = insert v (assignDom ρ) := by
    ext w
    simp only [assignDom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [hwv]
  have hnv : v ∉ assignDom ρ := by
    simp [assignDom, hv]
  rw [assignCard, hdom, Finset.card_insert_of_notMem hnv, assignCard]

theorem fullToPartial_dom [Fintype V] [DecidableEq V] (σ : V → Bool) (S : Finset V) :
    assignDom (fullToPartial σ S) = S := by
  ext v
  simp [assignDom, fullToPartial]

theorem fullToPartial_card [Fintype V] [DecidableEq V] (σ : V → Bool) (S : Finset V) :
    assignCard (fullToPartial σ S) = S.card := by
  rw [assignCard, fullToPartial_dom]

theorem fullToPartial_mono [DecidableEq V] (σ : V → Bool) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    SubAssign (fullToPartial σ S₁) (fullToPartial σ S₂) := by
  intro v b hv
  dsimp only [fullToPartial] at hv ⊢
  by_cases hv1 : v ∈ S₁
  · simp only [hv1, ↓reduceIte] at hv
    simp [h hv1, hv]
  · simp [hv1] at hv

theorem falsifiedBy_mono {ρ₁ ρ₂ : V → Option Bool} {c : Clause V} (hsub : SubAssign ρ₁ ρ₂)
    (hf : Clause.FalsifiedBy ρ₁ c) : Clause.FalsifiedBy ρ₂ c :=
  fun l hl => hsub l.1 (!l.2) (hf l hl)

/-- A family `A` of partial assignments is **proper** for `φ` if it is closed under
restrictions (`ρ' ⊆ ρ ∈ A → ρ' ∈ A`) and no `ρ ∈ A` falsifies any clause of `φ`. -/
structure ProperSet (φ : CNF V) (A : Set (V → Option Bool)) : Prop where
  closed : ∀ ⦃ρ ρ'⦄, ρ ∈ A → SubAssign ρ' ρ → ρ' ∈ A
  no_falsify : ∀ ⦃ρ⦄, ρ ∈ A → ∀ c ∈ φ, ¬ Clause.FalsifiedBy ρ c

/-- Canonical proper set `𝒞(φ)` of all partial assignments falsifying no clause of `φ`. -/
@[expose] def canonicalProperSet (φ : CNF V) : Set (V → Option Bool) :=
  { ρ | ∀ c ∈ φ, ¬ Clause.FalsifiedBy ρ c }

theorem properSet_canonical (φ : CNF V) : ProperSet φ (canonicalProperSet φ) where
  closed _ _ hρ hsub c hc hf := hρ c hc (falsifiedBy_mono hsub hf)
  no_falsify _ hρ := hρ

end PartialAssign

/-! ### Prover–Adversary Game and Remark 16 -/

section ProverAdversary

variable {V : Type*}

/-- Deterministic Adversary strategy: given current partial assignment `ρ` and queried variable
`x`, returns a Boolean value `S ρ x`. -/
@[expose] def AdversaryStrategy (V : Type*) : Type _ :=
  (V → Option Bool) → V → Bool

/-- Adversary guarantees earning at least `t` coins in the `(φ, A)`-game starting from `ρ`:
for any sequence of `t` distinct unset variable queries, `S` maintains membership in `A`. -/
@[expose] def AdversaryEarnsAtLeast [DecidableEq V]
    (A : Set (V → Option Bool)) (S : AdversaryStrategy V) :
    ℕ → (V → Option Bool) → Prop
  | 0, ρ => ρ ∈ A
  | t + 1, ρ =>
    ρ ∈ A ∧ ∀ x : V, ρ x = none →
      AdversaryEarnsAtLeast A S t (Function.update ρ x (some (S ρ x)))

theorem adversaryEarnsAtLeast_mem [DecidableEq V]
    {A : Set (V → Option Bool)} {S : AdversaryStrategy V}
    {t : ℕ} {ρ : V → Option Bool} (h : AdversaryEarnsAtLeast A S t ρ) : ρ ∈ A := by
  cases t with
  | zero => exact h
  | succ _ => exact h.1

theorem adversaryEarnsAtLeast_mono [DecidableEq V]
    {A : Set (V → Option Bool)} {S : AdversaryStrategy V}
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {ρ : V → Option Bool}
    (h : AdversaryEarnsAtLeast A S t₂ ρ) : AdversaryEarnsAtLeast A S t₁ ρ := by
  induction ht generalizing ρ with
  | refl => exact h
  | @step m _ ih =>
    have hm : AdversaryEarnsAtLeast A S m ρ := by
      cases m with
      | zero => exact h.1
      | succ k => exact ⟨h.1, fun x hx => adversaryEarnsAtLeast_mono_aux (h.2 x hx)⟩
    exact ih hm
where
  adversaryEarnsAtLeast_mono_aux {k : ℕ} {ρ' : V → Option Bool}
      (hk : AdversaryEarnsAtLeast A S (k + 1) ρ') : AdversaryEarnsAtLeast A S k ρ' := by
    induction k generalizing ρ' with
    | zero => exact hk.1
    | succ k ih => exact ⟨hk.1, fun x hx => ih (hk.2 x hx)⟩

private theorem falsifiedBy_iff_cnfFalsifies [Fintype V]
    {ρ : V → Option Bool} {σ : V → Bool}
    (hσ : ∀ v b, ρ v = some b → σ v = b) {c : Clause V} :
    Clause.FalsifiedBy ρ c ↔ CNF.Falsifies σ (assignDom ρ) c := by
  constructor
  · intro hf l hl
    have hrl := hf l hl
    refine ⟨?_, ?_⟩
    · simp [assignDom, hrl]
    · rw [hσ l.1 (!l.2) hrl]; simp
  · intro hf ⟨v, s⟩ hl
    obtain ⟨hdom, hne⟩ := hf (v, s) hl
    simp only [assignDom, Finset.mem_filter, Finset.mem_univ, true_and] at hdom
    cases hlv : ρ v with
    | none => rw [hlv] at hdom; cases hdom
    | some b =>
      have hsb := hσ v b hlv
      dsimp only at hne ⊢
      have hbs : b = !s := by
        rw [hsb] at hne
        cases b <;> cases s <;> simp_all
      rw [hbs]

/-- **Remark 16 (Forward direction)**: if `φ` has no Resolution refutation of width `≤ w - 1`
(and no clause of width `w`), there exists a proper set `A` for `φ` in which Adversary earns at
least `w - |ρ₀|` coins from every `ρ₀ ∈ A` with `|ρ₀| < w`. -/
theorem remark16_adversary_of_not_refutableInWidth [Fintype V] [DecidableEq V]
    {φ : CNF V} {w : ℕ} (hw : 1 ≤ w)
    (hclause : ∀ c ∈ φ, c.width ≠ w) (hnot : ¬ φ.RefutableInWidth (w - 1)) :
    ∃ A : Set (V → Option Bool), ProperSet φ A ∧ A.Nonempty ∧
      ∀ ρ₀ ∈ A, assignCard ρ₀ < w → ∃ S : AdversaryStrategy V,
        AdversaryEarnsAtLeast A S (w - assignCard ρ₀) ρ₀ := by
  classical
  have hcw : ∀ c ∈ φ, c.width ≠ (w - 1) + 1 := by
    intro c hc
    have hweq : (w - 1) + 1 = w := Nat.sub_add_cancel hw
    rw [hweq]; exact hclause c hc
  let D : CNF.DuplicatorStrategy φ w := by
    simpa [Nat.sub_add_cancel hw] using CNF.DuplicatorStrategy.ofNotRefutableInWidth hcw hnot
  let A : Set (V → Option Bool) :=
    { ρ | ∃ σ : V → Bool, (∀ v b, ρ v = some b → σ v = b) ∧ D.Mem σ (assignDom ρ) }
  have hA_prop : ProperSet φ A := by
    refine ⟨?_, ?_⟩
    · rintro ρ ρ' ⟨σ, hσ, hD⟩ hsub
      exact ⟨σ, fun v b hv => hσ v b (hsub v b hv),
        D.restrict hD (subAssign_dom_subset hsub)⟩
    · rintro ρ ⟨σ, hσ, hD⟩ c hc hf
      exact D.not_falsifies hD c hc ((falsifiedBy_iff_cnfFalsifies hσ).1 hf)
  have hA_ne : A.Nonempty := by
    obtain ⟨σ₀, d₀, hD₀⟩ := D.nonempty
    refine ⟨emptyAssign, σ₀, (fun _ _ h => by cases h), ?_⟩
    rw [assignDom_empty]
    exact D.restrict hD₀ (Finset.empty_subset d₀)
  refine ⟨A, hA_prop, hA_ne, ?_⟩
  have hex : ∀ (ρ : V → Option Bool) (x : V), ρ ∈ A → assignCard ρ < w → ρ x = none →
      ∃ b : Bool, Function.update ρ x (some b) ∈ A := by
    rintro ρ x ⟨σ, hσ, hD⟩ hlt _
    obtain ⟨τ, hτ_agr, hτ_mem⟩ := D.extend hD hlt x
    refine ⟨τ x, τ, ?_, ?_⟩
    · intro v b hv
      by_cases hvx : v = x
      · subst hvx
        simp only [Function.update_self, Option.some.injEq] at hv
        exact hv
      · rw [Function.update_of_ne hvx] at hv
        have hvdom : v ∈ assignDom ρ := by simp [assignDom, hv]
        rw [hτ_agr v hvdom]
        exact hσ v b hv
    · have hdom : assignDom (Function.update ρ x (some (τ x))) = insert x (assignDom ρ) := by
        ext u
        simp only [assignDom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hux : u = x <;> simp [hux]
      rwa [hdom]
  let S : AdversaryStrategy V := fun ρ x =>
    if h : ρ ∈ A ∧ assignCard ρ < w ∧ ρ x = none then
      Classical.choose (hex ρ x h.1 h.2.1 h.2.2)
    else false
  intro ρ₀ hρ₀ hcard
  have hgen : ∀ (t : ℕ) (ρ : V → Option Bool), ρ ∈ A → assignCard ρ + t ≤ w →
      AdversaryEarnsAtLeast A S t ρ := by
    intro t
    induction t with
    | zero => intro ρ hρ _; exact hρ
    | succ t ih =>
      intro ρ hρ hle
      refine ⟨hρ, fun x hx => ?_⟩
      have hcond : ρ ∈ A ∧ assignCard ρ < w ∧ ρ x = none := ⟨hρ, by omega, hx⟩
      have hSx : Function.update ρ x (some (S ρ x)) ∈ A := by
        dsimp only [S]
        simp only [hcond]
        exact Classical.choose_spec (hex ρ x hcond.1 hcond.2.1 hcond.2.2)
      refine ih _ hSx ?_
      rw [assignCard_update_none hx]
      omega
  exact ⟨S, hgen (w - assignCard ρ₀) ρ₀ hρ₀ (by omega)⟩

/-- **Remark 16 (Converse direction)**: if a nonempty proper set `A` allows Adversary to earn
at least `w - |ρ₀|` coins whenever `|ρ₀| < w`, then `φ` has no Resolution refutation of width
`≤ w - 1`. -/
theorem remark16_not_refutableInWidth_of_adversary [Fintype V] [DecidableEq V]
    {φ : CNF V} {w : ℕ} (hw : 1 ≤ w)
    (A : Set (V → Option Bool)) (hA : ProperSet φ A) (hAne : A.Nonempty)
    (hwin : ∀ ρ₀ ∈ A, assignCard ρ₀ < w → ∃ S : AdversaryStrategy V,
      AdversaryEarnsAtLeast A S (w - assignCard ρ₀) ρ₀) :
    ¬ φ.RefutableInWidth (w - 1) := by
  classical
  have hD : CNF.DuplicatorStrategy φ w :=
    { Mem := fun σ d => (fullToPartial σ d) ∈ A ∧ d.card ≤ w
      nonempty := by
        obtain ⟨ρ₀, hρ₀⟩ := hAne
        exact ⟨fun _ => false, ∅, hA.closed hρ₀ (emptyAssign_subAssign ρ₀), Nat.zero_le _⟩
      card_le := fun h => h.2
      restrict := fun h hed => ⟨hA.closed h.1 (fullToPartial_mono _ hed),
        (Finset.card_le_card hed).trans h.2⟩
      extend := fun {σ d} h hd v => by
        by_cases hv : v ∈ d
        · exact ⟨σ, fun _ _ => rfl, by rwa [Finset.insert_eq_of_mem hv]⟩
        · have hcard : assignCard (fullToPartial σ d) < w := by
            rw [fullToPartial_card]; exact hd
          obtain ⟨S, hS⟩ := hwin (fullToPartial σ d) h.1 hcard
          have hpos : 1 ≤ w - assignCard (fullToPartial σ d) := by omega
          have h1 : AdversaryEarnsAtLeast A S 1 (fullToPartial σ d) :=
            adversaryEarnsAtLeast_mono hpos hS
          have hnone : fullToPartial σ d v = none := by simp [fullToPartial, hv]
          let b := S (fullToPartial σ d) v
          have hmem' : Function.update (fullToPartial σ d) v (some b) ∈ A := h1.2 v hnone
          let τ := Function.update σ v b
          have hfp : fullToPartial τ (insert v d) =
              Function.update (fullToPartial σ d) v (some b) := by
            ext u
            dsimp only [fullToPartial, τ]
            by_cases huv : u = v
            · subst huv; simp
            · by_cases hud : u ∈ d <;> simp [fullToPartial, huv, hud]
          refine ⟨τ, fun x hx => ?_, ?_, ?_⟩
          · have hxv : x ≠ v := fun heq => hv (heq ▸ hx)
            simp [τ, Function.update_of_ne hxv]
          · rwa [hfp]
          · rw [Finset.card_insert_of_notMem hv]; omega
      not_falsifies := fun {σ d} h c hc hf => by
        refine hA.no_falsify h.1 c hc ?_
        have hagr : ∀ x b, fullToPartial σ d x = some b → σ x = b := by
          intro x b hx
          simp only [fullToPartial] at hx
          split_ifs at hx
          exact Option.some.inj hx
        rw [falsifiedBy_iff_cnfFalsifies hagr, fullToPartial_dom]
        exact hf }
  have hD' : CNF.DuplicatorStrategy φ ((w - 1) + 1) := by
    simpa [Nat.sub_add_cancel hw] using hD
  exact hD'.not_refutableInWidth

end ProverAdversary

/-! ### Prover–Delayer Game, Remark 17, and Linearly Described Strategies -/

/-- Delayer achieves net coin advantage `k` (white coins minus spent black coins `≥ k`) in the
`(φ, A)`-game starting from partial assignment `ρ`: on each move, Prover first queries an unset
variable `x`, and Delayer then chooses `choice x : Option Bool` (either `none` for `*`, gaining `+1`
net coin against both Boolean replies, or `some b` to pay a black coin and set `x := b`). -/
inductive DelayerNetAdvantage {V : Type*} [DecidableEq V] (A : Set (V → Option Bool)) :
    ℕ → (V → Option Bool) → Prop
  | base {ρ} : ρ ∈ A → DelayerNetAdvantage A 0 ρ
  | step {k ρ} (choice : V → Option Bool) : ρ ∈ A → (∃ x : V, ρ x = none) →
      (∀ x : V, ρ x = none → choice x = none → k ≠ 0 → ∀ b : Bool,
        DelayerNetAdvantage A k (Function.update ρ x (some b))) →
      (∀ x : V, ρ x = none → ∀ b : Bool, choice x = some b →
        DelayerNetAdvantage A (k + 1) (Function.update ρ x (some b))) →
      DelayerNetAdvantage A (k + 1) ρ

section ProverDelayer

variable {V : Type*}

theorem delayerNetAdvantage_mem [DecidableEq V] {A : Set (V → Option Bool)} {k : ℕ}
    {ρ : V → Option Bool} (h : DelayerNetAdvantage A k ρ) : ρ ∈ A := by
  cases h with
  | base hm => exact hm
  | step _ hm _ _ _ => exact hm

theorem delayerNetAdvantage_le_card [Fintype V] [DecidableEq V]
    {φ : CNF V} (_hunsat : ¬ φ.Satisfiable) {A : Set (V → Option Bool)} (_hA : ProperSet φ A)
    {k : ℕ} {ρ : V → Option Bool} (h : DelayerNetAdvantage A k ρ) :
    k ≤ Fintype.card V := by
  have hsub : ∀ {m : ℕ} {ρ' : V → Option Bool},
      DelayerNetAdvantage A m ρ' → m ≤ Fintype.card V - assignCard ρ' := by
    intro m ρ' hm'
    induction hm' with
    | base => exact Nat.zero_le _
    | @step m₁ ρ₁ choice _ hex _ _ ih_star ih_pay =>
      obtain ⟨y, hy⟩ := hex
      have hle1 : assignCard ρ₁ < Fintype.card V := by
        change (assignDom ρ₁).card < (Finset.univ : Finset V).card
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,
          fun heq => by
          have hy_mem : y ∈ assignDom ρ₁ := heq.symm ▸ Finset.mem_univ y
          simp [assignDom, hy] at hy_mem⟩)
      cases hch : choice y with
      | none =>
        by_cases hm0 : m₁ = 0
        · subst hm0; omega
        · have h0 := ih_star y hy hch hm0 false
          rw [assignCard_update_none hy] at h0
          omega
      | some b =>
        have h0 := ih_pay y hy b hch
        rw [assignCard_update_none hy] at h0
        omega
  exact (hsub h).trans (Nat.sub_le _ _)

private theorem derivation_eval_eq_true [DecidableEq V] {φ : CNF V} {σ : V → Bool}
    (hφ : φ.eval σ = true) {c : Clause V} (d : φ.Derivation c) : c.eval σ = true := by
  induction d with
  | mem hc => exact (CNF.eval_eq_true_iff σ φ).1 hφ _ hc
  | resolvent v _ _ _ _ ih₁ ih₂ => exact Clause.eval_resolvent v ih₁ ih₂

private theorem delayerNetAdvantage_split [DecidableEq V] {A : Set (V → Option Bool)}
    {k : ℕ} {ρ : V → Option Bool} (hk : 1 ≤ k) (h : DelayerNetAdvantage A k ρ)
    (v : V) (hv : ρ v = none) :
    ((k = 1 ∨ DelayerNetAdvantage A (k - 1) (Function.update ρ v (some false))) ∧
      (k = 1 ∨ DelayerNetAdvantage A (k - 1) (Function.update ρ v (some true)))) ∨
    (∃ b : Bool, DelayerNetAdvantage A k (Function.update ρ v (some b))) := by
  cases h with
  | base => omega
  | @step k₁ _ choice _ _ hstar hpay =>
    cases hch : choice v with
    | none =>
      left
      by_cases hk0 : k₁ = 0
      · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
      · have hsub : k₁ + 1 - 1 = k₁ := Nat.add_sub_cancel k₁ 1
        exact ⟨Or.inr (by simpa [hsub] using hstar v hv hch hk0 false),
               Or.inr (by simpa [hsub] using hstar v hv hch hk0 true)⟩
    | some b =>
      right
      exact ⟨b, hpay v hv b hch⟩

/-- **Remark 17**: if in the `(φ, 𝒞(φ))`-game starting from the empty assignment, Delayer has a
strategy achieving net coin advantage `t` (`white - black ≥ t`), then every tree-like Resolution
refutation of `φ` has size at least `2 ^ t`. -/
theorem remark17_tree_size_ge_of_delayer_advantage [Finite V] [DecidableEq V]
    {φ : CNF V} {t : ℕ} (hadv : DelayerNetAdvantage (canonicalProperSet φ) t emptyAssign)
    (d : φ.Derivation []) : 2 ^ t ≤ d.size := by
  classical
  let := Fintype.ofFinite V
  have hunsat : ¬ φ.Satisfiable := fun ⟨σ, hσ⟩ => by
    have hbot := derivation_eval_eq_true hσ d
    simp at hbot
  let S_adv (ρ : V → Option Bool) : Finset ℕ :=
    (Finset.range (Fintype.card V + 1)).filter fun k =>
      DelayerNetAdvantage (canonicalProperSet φ) k ρ
  let maxAdv (ρ : V → Option Bool) : ℕ := (S_adv ρ).sup id
  have hmax_mem : ∀ ρ ∈ canonicalProperSet φ,
    DelayerNetAdvantage (canonicalProperSet φ) (maxAdv ρ) ρ := by
    intro ρ hρ
    have h0 : 0 ∈ S_adv ρ := Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.succ_pos _), DelayerNetAdvantage.base hρ⟩
    obtain ⟨k, hk, hkmax⟩ := Finset.exists_mem_eq_sup (S_adv ρ) ⟨0, h0⟩ id
    have hkeq : maxAdv ρ = k := hkmax
    rw [hkeq]
    exact (Finset.mem_filter.1 hk).2
  have hle_max : ∀ {ρ k}, DelayerNetAdvantage (canonicalProperSet φ) k ρ → k ≤ maxAdv ρ := by
    intro ρ k hk
    have hkc := delayerNetAdvantage_le_card hunsat (properSet_canonical φ) hk
    have hmem : k ∈ S_adv ρ := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hkc), hk⟩
    exact Finset.le_sup (f := id) hmem
  let μ : (V → Option Bool) → ℕ := fun ρ =>
    if ρ ∈ canonicalProperSet φ then 2 ^ maxAdv ρ else 1
  have hge1 : ∀ ρ, 1 ≤ μ ρ := fun ρ => by
    dsimp only [μ]
    split_ifs
    · exact Nat.one_le_pow _ _ (by decide)
    · exact le_rfl
  have hsplit : ∀ ρ v, ρ v = none →
      μ ρ ≤ μ (Function.update ρ v (some false)) + μ (Function.update ρ v (some true)) := by
    intro ρ v hv
    by_cases hρ : ρ ∈ canonicalProperSet φ
    · by_cases hk : maxAdv ρ = 0
      · have hμ0 : μ ρ = 1 := by simp [μ, hρ, hk]
        rw [hμ0]
        have h1 := hge1 (Function.update ρ v (some false))
        have h2 := hge1 (Function.update ρ v (some true))
        omega
      · have hpos : 1 ≤ maxAdv ρ := Nat.pos_of_ne_zero hk
        have hm := hmax_mem ρ hρ
        have hμ_eq : μ ρ = 2 ^ maxAdv ρ := by simp only [μ, hρ, ↓reduceIte]
        rcases delayerNetAdvantage_split hpos hm v hv with ⟨hf, ht⟩ | ⟨b, hb⟩
        · have hpow1 : 2 ^ (maxAdv ρ - 1) ≤ μ (Function.update ρ v (some false)) := by
            rcases hf with h1 | hf
            · rw [h1]; simpa using hge1 (Function.update ρ v (some false))
            · have hf_mem : Function.update ρ v (some false) ∈ canonicalProperSet φ :=
                delayerNetAdvantage_mem hf
              simp only [μ, hf_mem, ↓reduceIte]
              exact Nat.pow_le_pow_right (by decide) (hle_max hf)
          have hpow2 : 2 ^ (maxAdv ρ - 1) ≤ μ (Function.update ρ v (some true)) := by
            rcases ht with h1 | ht
            · rw [h1]; simpa using hge1 (Function.update ρ v (some true))
            · have ht_mem : Function.update ρ v (some true) ∈ canonicalProperSet φ :=
                delayerNetAdvantage_mem ht
              simp only [μ, ht_mem, ↓reduceIte]
              exact Nat.pow_le_pow_right (by decide) (hle_max ht)
          have hpoweq : 2 ^ maxAdv ρ = 2 ^ (maxAdv ρ - 1) + 2 ^ (maxAdv ρ - 1) := by
            rw [← Nat.mul_two, ← pow_succ, Nat.sub_add_cancel hpos]
          calc μ ρ = 2 ^ maxAdv ρ := hμ_eq
            _ = 2 ^ (maxAdv ρ - 1) + 2 ^ (maxAdv ρ - 1) := hpoweq
            _ ≤ μ (Function.update ρ v (some false)) + μ (Function.update ρ v (some true)) :=
              Nat.add_le_add hpow1 hpow2
        · have hb_mem : Function.update ρ v (some b) ∈ canonicalProperSet φ :=
            delayerNetAdvantage_mem hb
          have hpowb : 2 ^ maxAdv ρ ≤ μ (Function.update ρ v (some b)) := by
            simp only [μ, hb_mem, ↓reduceIte]
            exact Nat.pow_le_pow_right (by decide) (hle_max hb)
          cases b
          · exact (hμ_eq ▸ hpowb).trans (Nat.le_add_right _ _)
          · exact (hμ_eq ▸ hpowb).trans (Nat.le_add_left _ _)
    · have hμ1 : μ ρ = 1 := by simp [μ, hρ]
      rw [hμ1]
      have h1 := hge1 (Function.update ρ v (some false))
      have h2 := hge1 (Function.update ρ v (some true))
      omega
  have hax : ∀ ρ, ∀ c ∈ φ, Clause.FalsifiedBy ρ c → μ ρ ≤ 1 := by
    intro ρ c hc hfal
    have hnot : ρ ∉ canonicalProperSet φ := fun hm => hm c hc hfal
    simp [μ, hnot]
  have hpot := CNF.Derivation.potential_none_le_size μ hsplit hax d
  have hmt : t ≤ maxAdv emptyAssign := hle_max hadv
  have hempty : emptyAssign ∈ canonicalProperSet φ := delayerNetAdvantage_mem hadv
  have hμe : (2 ^ t : ℕ) ≤ μ emptyAssign := by
    simp only [μ, hempty, ↓reduceIte]
    exact Nat.pow_le_pow_right (by decide) hmt
  exact hμe.trans hpot

/-- A **linearly described strategy** for Delayer: maps `(L, x)` to either `*` (`none`) or an
`𝔽₂`-affine function `(h, c)` supported on `L`, representing `x ↦ h(L) + c`. -/
structure LinearDesc (V : Type*) where
  /-- Affine response `(h, c)` (or `none`) given seen variables `L` and query variable `x`. -/
  evalStep : List V → V → Option (LinearForm V × ZMod 2)
  support_subset : ∀ L x h c, evalStep L x = some (h, c) → ∀ v ∈ h.support, v ∈ L

/-- Single step of executing linearly described strategy `H` under assignment `σ`. -/
@[expose] def linearPlayStep [DecidableEq V] (H : LinearDesc V) (σ : V → Bool)
    (st : (V → Option Bool) × List V × ℕ × ℕ × Bool) (x : V) :
    (V → Option Bool) × List V × ℕ × ℕ × Bool :=
  let (ρ, seen, w, b, ok) := st
  if (ρ x).isSome then (ρ, seen, w, b, ok)
  else match H.evalStep seen x with
    | none => (Function.update ρ x (some (σ x)), seen ++ [x], w + 1, b, ok)
    | some (h, c) =>
      let bit := zmod2ToBool (h.eval (fun v => boolToZMod2 (σ v)) + c)
      (Function.update ρ x (some bit), seen ++ [x], w + 1, b + 1, ok && decide (σ x = bit))

theorem linearPlayStep_eq [DecidableEq V] (H : LinearDesc V) (σ : V → Bool)
    (ρ : V → Option Bool) (seen : List V) (w b : ℕ) (ok : Bool) (x : V) :
    linearPlayStep H σ (ρ, seen, w, b, ok) x =
      if (ρ x).isSome then (ρ, seen, w, b, ok)
      else match H.evalStep seen x with
        | none => (Function.update ρ x (some (σ x)), seen ++ [x], w + 1, b, ok)
        | some (h, c) =>
          let bit := zmod2ToBool (h.eval (fun v => boolToZMod2 (σ v)) + c)
          (Function.update ρ x (some bit), seen ++ [x], w + 1, b + 1,
            ok && decide (σ x = bit)) := by cases H; rfl

/-- Execute a linearly described strategy `H` from starting position `ρ₀` along query list `L`
under full assignment `σ : V → Bool`, tracking `(ρ_cur, seen, white, black, ok)`. -/
@[expose] def linearPlayState [DecidableEq V] (H : LinearDesc V) (ρ₀ : V → Option Bool)
    (σ : V → Bool) (L : List V) : (V → Option Bool) × List V × ℕ × ℕ × Bool :=
  L.foldl (linearPlayStep H σ) (ρ₀, [], 0, 0, true)

theorem linearPlayState_eq_foldl [DecidableEq V] (H : LinearDesc V) (ρ₀ : V → Option Bool)
    (σ : V → Bool) (L : List V) :
    linearPlayState H ρ₀ σ L = L.foldl (linearPlayStep H σ) (ρ₀, [], 0, 0, true) := rfl

private theorem linearPlayStep_subAssign [DecidableEq V] (H : LinearDesc V) (σ : V → Bool)
    (st : (V → Option Bool) × List V × ℕ × ℕ × Bool) (x : V) :
    SubAssign st.1 (linearPlayStep H σ st x).1 := by
  rcases st with ⟨ρ, seen, w, b, ok⟩
  dsimp only [linearPlayStep]
  split_ifs with hsome
  · exact SubAssign.refl ρ
  · have hx_none : ρ x = none := Option.not_isSome_iff_eq_none.1 hsome
    cases H.evalStep seen x with
    | none => exact SubAssign.update_of_none ρ x (σ x) hx_none
    | some hc => exact SubAssign.update_of_none ρ x _ hx_none

theorem linearPlayState_subAssign [DecidableEq V] (H : LinearDesc V) (ρ₀ : V → Option Bool)
    (σ : V → Bool) (L : List V) :
    SubAssign ρ₀ (linearPlayState H ρ₀ σ L).1 := by
  have hgen : ∀ (L : List V) (st : (V → Option Bool) × List V × ℕ × ℕ × Bool),
      SubAssign st.1 (L.foldl (linearPlayStep H σ) st).1 := by
    intro L
    induction L with
    | nil => intro st; exact SubAssign.refl st.1
    | cons x xs ih =>
      intro st
      simp only [List.foldl_cons]
      exact (linearPlayStep_subAssign H σ st x).trans (ih _)
  exact hgen L (ρ₀, [], 0, 0, true)

private theorem linearPlayStep_false_pres [DecidableEq V] (H : LinearDesc V) (σ : V → Bool)
    {st : (V → Option Bool) × List V × ℕ × ℕ × Bool} (hs : st.2.2.2.2 = false) (x : V) :
    (linearPlayStep H σ st x).2.2.2.2 = false := by
  rcases st with ⟨ρ, seen, w, b, ok⟩
  dsimp only at hs
  subst hs
  dsimp only [linearPlayStep]
  split_ifs
  · rfl
  · cases H.evalStep seen x with
    | none => rfl
    | some hc => simp

private theorem foldl_linearPlayStep_false_pres [DecidableEq V] (H : LinearDesc V) (σ : V → Bool)
    (L : List V) {st : (V → Option Bool) × List V × ℕ × ℕ × Bool} (hs : st.2.2.2.2 = false) :
    (L.foldl (linearPlayStep H σ) st).2.2.2.2 = false := by
  induction L generalizing st with
  | nil => exact hs
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih (linearPlayStep_false_pres H σ hs y)

theorem linearPlayState_matches_full [DecidableEq V] (H : LinearDesc V)
    {ρ₀ : V → Option Bool} {σ : V → Bool} (hagr : ∀ v b, ρ₀ v = some b → σ v = b)
    (L : List V) (hok : (linearPlayState H ρ₀ σ L).2.2.2.2 = true) :
    ∀ v b, (linearPlayState H ρ₀ σ L).1 v = some b → σ v = b := by
  have hgen : ∀ (L : List V) (st : (V → Option Bool) × List V × ℕ × ℕ × Bool),
      (∀ v b, st.1 v = some b → σ v = b) →
      (L.foldl (linearPlayStep H σ) st).2.2.2.2 = true →
      ∀ v b, (L.foldl (linearPlayStep H σ) st).1 v = some b → σ v = b := by
    intro L
    induction L with
    | nil => intro st h _ v b hv; exact h v b hv
    | cons x xs ih =>
      intro st hst hok'
      rcases st with ⟨ρ, seen, w, b, ok⟩
      simp only [List.foldl_cons] at hok' ⊢
      by_cases hsome : (ρ x).isSome
      · have hstep : linearPlayStep H σ (ρ, seen, w, b, ok) x = (ρ, seen, w, b, ok) := by
          dsimp only [linearPlayStep]
          simp only [hsome, ↓reduceIte]
        rw [hstep] at hok' ⊢
        exact ih _ hst hok'
      · have hsome_f : (ρ x).isSome = false := Bool.eq_false_iff.2 hsome
        cases hs : H.evalStep seen x with
        | none =>
          have hstep : linearPlayStep H σ (ρ, seen, w, b, ok) x =
              (Function.update ρ x (some (σ x)), seen ++ [x], w + 1, b, ok) := by
            dsimp only [linearPlayStep]
            simp only [hsome_f, Bool.false_eq_true, ↓reduceIte, hs]
          rw [hstep] at hok' ⊢
          refine ih _ (fun v bv hvb => ?_) hok'
          dsimp only at hvb
          by_cases hvx : v = x
          · subst hvx
            simp only [Function.update_self, Option.some.injEq] at hvb
            exact hvb
          · rw [Function.update_of_ne hvx] at hvb; exact hst v bv hvb
        | some hc =>
          let bit := zmod2ToBool (hc.1.eval (fun v => boolToZMod2 (σ v)) + hc.2)
          have hstep : linearPlayStep H σ (ρ, seen, w, b, ok) x =
              (Function.update ρ x (some bit), seen ++ [x], w + 1, b + 1,
                ok && decide (σ x = bit)) := by
            dsimp only [linearPlayStep]
            simp only [hsome_f, Bool.false_eq_true, ↓reduceIte, hs]
            rfl
          rw [hstep] at hok' ⊢
          have hbit : σ x = bit := by
            by_contra hne
            have hdec : (ok && decide (σ x = bit)) = false := by
              cases ok <;> simp [hne]
            have hfin := foldl_linearPlayStep_false_pres H σ xs (st :=
              (Function.update ρ x (some bit), seen ++ [x], w + 1, b + 1,
                ok && decide (σ x = bit))) hdec
            rw [hfin] at hok'
            cases hok'
          refine ih _ (fun v bv hvb => ?_) hok'
          dsimp only at hvb
          by_cases hvx : v = x
          · subst hvx
            simp only [Function.update_self, Option.some.injEq] at hvb
            rw [← hvb, hbit]
          · rw [Function.update_of_ne hvx] at hvb; exact hst v bv hvb
  exact hgen L (ρ₀, [], 0, 0, true) hagr hok

/-- Linearly described strategy `H` is `(w, c)`-winning in `(φ, A)` starting from `ρ₀ ∈ A`:
for every query sequence `L` of at most `w` new queries and every consistent full assignment `σ`
extending `ρ₀`, the resulting partial assignment stays in `A` and at most `c` black coins are
paid. -/
@[expose] def LinearDesc.IsWinningFrom [DecidableEq V] (H : LinearDesc V)
    (A : Set (V → Option Bool)) (ρ₀ : V → Option Bool) (w c : ℕ) : Prop :=
  ρ₀ ∈ A ∧ ∀ (L : List V) (σ : V → Bool),
    (∀ v b, ρ₀ v = some b → σ v = b) →
    (linearPlayState H ρ₀ σ L).2.2.1 ≤ w →
    (linearPlayState H ρ₀ σ L).2.2.2.2 = true →
    (linearPlayState H ρ₀ σ L).1 ∈ A ∧ (linearPlayState H ρ₀ σ L).2.2.2.1 ≤ c

/-- Step relation induced by a linearly described strategy `H` starting from `ρ₀`. -/
@[expose] def LinearDesc.StepFrom [DecidableEq V] (H : LinearDesc V)
    (ρ₀ : V → Option Bool) (ρ₁ ρ₂ : V → Option Bool) : Prop :=
  ∃ (L : List V) (σ : V → Bool) (x : V) (b : Bool),
    (∀ v b', ρ₀ v = some b' → σ v = b') ∧
    (linearPlayState H ρ₀ σ L).2.2.2.2 = true ∧
    (linearPlayState H ρ₀ σ L).1 = ρ₁ ∧
    ρ₁ x = none ∧
    ρ₂ = Function.update ρ₁ x (some b) ∧
    (linearPlayState H ρ₀ σ (L ++ [x])).1 = ρ₂ ∧
    (linearPlayState H ρ₀ σ (L ++ [x])).2.2.2.2 = true

end ProverDelayer

/-! ### Lifting by Parity (Section 3.1: `Proposition 18`, `Lemma 19`) -/

section ParityLift

variable {V : Type*}

/-- Parity gadget `⊕_k : {0, 1}^k → {0, 1}`. -/
@[expose] def parityGadget (k : ℕ) : (Fin k → Bool) → Bool :=
  fun x => zmod2ToBool (∑ i : Fin k, boolToZMod2 (x i))

/-- Induced unlifted partial assignment `tilde ρ` on `V` from a partial assignment `ρ` on
`V × Fin k`: `tilde ρ y` is defined iff `ρ` is defined on all `(y, i)` (`i : Fin k`). -/
@[expose] def parityInduced (k : ℕ) (ρ : (V × Fin k) → Option Bool) : V → Option Bool :=
  fun y => if h : ∀ i : Fin k, (ρ (y, i)).isSome
    then some (parityGadget k fun i => (ρ (y, i)).get (h i))
    else none

/-- Lifted family `A^{⊕_k} = { ρ | tilde ρ ∈ A }`. -/
@[expose] def parityLiftProper (A : Set (V → Option Bool)) (k : ℕ) :
    Set ((V × Fin k) → Option Bool) :=
  { ρ | parityInduced k ρ ∈ A }

theorem parityInduced_eq_some {k : ℕ} {ρ : (V × Fin k) → Option Bool} {y : V} {b : Bool} :
    parityInduced k ρ y = some b ↔
      ∃ h : ∀ i : Fin k, (ρ (y, i)).isSome,
        parityGadget k (fun i => (ρ (y, i)).get (h i)) = b := by
  dsimp only [parityInduced]
  by_cases h : ∀ i : Fin k, (ρ (y, i)).isSome
  · simp [h]
  · simp [h]

theorem parityInduced_eq_none {k : ℕ} {ρ : (V × Fin k) → Option Bool} {y : V}
    (h : ¬ ∀ i : Fin k, (ρ (y, i)).isSome) : parityInduced k ρ y = none := by
  rw [parityInduced]; split_ifs; rfl

theorem parityInduced_empty {k : ℕ} (hk : 1 ≤ k) :
    parityInduced k (emptyAssign : (V × Fin k) → Option Bool) = emptyAssign :=
  funext fun y => by
    rw [parityInduced_eq_none, emptyAssign_apply]
    intro hall; exact absurd (hall ⟨0, hk⟩) (by simp [emptyAssign])

theorem parityInduced_mono {k : ℕ} {ρ₁ ρ₂ : (V × Fin k) → Option Bool}
    (h : SubAssign ρ₁ ρ₂) : SubAssign (parityInduced k ρ₁) (parityInduced k ρ₂) := by
  intro y b hy
  obtain ⟨h1, rfl⟩ := parityInduced_eq_some.1 hy
  have h2 : ∀ i : Fin k, (ρ₂ (y, i)).isSome := fun i => by
    cases hri : ρ₁ (y, i) with
    | none => exact absurd hri (Option.isSome_iff_ne_none.1 (h1 i))
    | some bi => rw [h (y, i) bi hri]; rfl
  refine parityInduced_eq_some.2 ⟨h2, congrArg (parityGadget k) (funext fun i => ?_)⟩
  have h1i : ρ₁ (y, i) = some ((ρ₁ (y, i)).get (h1 i)) := (Option.some_get (h1 i)).symm
  have h2i : ρ₂ (y, i) = some ((ρ₁ (y, i)).get (h1 i)) := h (y, i) _ h1i
  rw [← Option.some_inj, Option.some_get, Option.some_get]
  exact h2i.trans h1i.symm

theorem parityInduced_card_mul_le [Fintype V] {k : ℕ}
    (ρ : (V × Fin k) → Option Bool) :
    k * assignCard (parityInduced k ρ) ≤ assignCard ρ := by
  classical
  let domT := assignDom (parityInduced k ρ)
  have hsub : domT ×ˢ (Finset.univ : Finset (Fin k)) ⊆ assignDom ρ := by
    intro ⟨y, i⟩ hyi
    rcases Finset.mem_product.1 hyi with ⟨hy, _⟩
    simp only [domT, assignDom, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    cases hpi : parityInduced k ρ y with
    | none => rw [hpi] at hy; cases hy
    | some b =>
      obtain ⟨hdef, _⟩ := parityInduced_eq_some.1 hpi
      exact hdef i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hcard
  exact hcard

/-- **Proposition 18**: if `A` is proper for `φ`, then `A^{⊕_k}` is proper for `φ ∘ ⊕_k`. -/
theorem proposition18_parityLiftProper {φ : CNF V} {A : Set (V → Option Bool)}
    (hA : ProperSet φ A) (k : ℕ) :
    ProperSet (cnfLift φ (parityGadget k)) (parityLiftProper A k) where
  closed _ _ hρ hsub := hA.closed hρ (parityInduced_mono hsub)
  no_falsify {ρ} hρ d hd hf := by
    rw [mem_cnfLift_iff] at hd
    rcases hd with ⟨c, hcφ, hdc⟩
    have hnf : ¬ Clause.FalsifiedBy (parityInduced k ρ) c := hA.no_falsify hρ c hcφ
    simp only [Clause.FalsifiedBy, not_forall] at hnf
    obtain ⟨⟨y, b⟩, hyb_mem, hyb_not⟩ := hnf
    let g := parityGadget k
    have extract : ∀ c₀ : Clause V, (y, b) ∈ c₀ → ∀ d₀ ∈ clauseLift c₀ g,
        ∃ c' ∈ literalLift (y, b) g, ∀ l ∈ c', l ∈ d₀ := by
      intro c₀ hc₀ d₀ hd₀
      induction c₀ generalizing d₀ with
      | nil => simp at hc₀
      | cons l ls ih =>
        rw [clauseLift_cons] at hd₀
        simp only [List.mem_flatMap, List.mem_map] at hd₀
        rcases hd₀ with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        rcases List.mem_cons.1 hc₀ with rfl | hls
        · exact ⟨d₁, hd₁, fun z hz => List.mem_append_left _ hz⟩
        · obtain ⟨c', hc', hsub⟩ := ih hls d₂ hd₂
          exact ⟨c', hc', fun z hz => List.mem_append_right _ (hsub z hz)⟩
    obtain ⟨c', hc', hsub⟩ := extract c hyb_mem d hdc
    by_cases hdef : ∀ i : Fin k, (ρ (y, i)).isSome
    · have hy_val : parityInduced k ρ y = some (g fun i => (ρ (y, i)).get (hdef i)) := by
        simp [parityInduced, hdef, g]
      have hne : g (fun i => (ρ (y, i)).get (hdef i)) ≠ !b := fun heq =>
        hyb_not (by rw [hy_val, heq])
      let u : Fin k → Bool := fun i => (ρ (y, i)).get (hdef i)
      have hgu : g u = b := by
        cases hb : b <;> cases hgv : g u <;> simp_all [u]
      rw [mem_literalLift_iff] at hc'
      rcases hc' with ⟨w, hwb, rfl⟩
      have hwu : w ≠ u := fun heq => hwb (by rw [heq, hgu])
      have hex_i : ∃ i : Fin k, w i ≠ u i := by
        by_contra hall
        push Not at hall
        exact hwu (funext hall)
      obtain ⟨i, hi⟩ := hex_i
      have hget : ρ (y, i) = some (u i) := (Option.some_get (hdef i)).symm
      have hfal := hf ((y, i), !w i) (hsub _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      rw [hget] at hfal
      apply hi
      have heqv := Option.some.inj hfal
      cases u i <;> cases w i <;> simp_all
    · push Not at hdef
      obtain ⟨i, hi⟩ := hdef
      have hi_none : ρ (y, i) = none := Option.not_isSome_iff_eq_none.1 hi
      rw [mem_literalLift_iff] at hc'
      obtain ⟨w, _, rfl⟩ := hc'
      have hfal := hf ((y, i), !w i) (hsub _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      rw [hi_none] at hfal
      cases hfal

/-- Domain predicate replay along `seen` from `σ₀` without needing `Fintype V`. -/
@[expose] def replayDomTilde [DecidableEq V] (S : AdversaryStrategy V) {k : ℕ}
    (σ₀ : (V × Fin k) → Option Bool) (seen : List (V × Fin k)) :
    ((V × Fin k) → Bool) × (V → Option Bool) :=
  seen.foldl (fun (dom, tilde) x =>
    if dom x then (dom, tilde)
    else
      let dom' := Function.update dom x true
      let tilde' :=
        if (∀ j : Fin k, dom' (x.1, j) = true) then
          Function.update tilde x.1 (some (S tilde x.1))
        else tilde
      (dom', tilde'))
    (fun z => (σ₀ z).isSome, parityInduced k σ₀)

private theorem replayDomTilde_append [DecidableEq V] (S : AdversaryStrategy V) {k : ℕ}
    (σ₀ : (V × Fin k) → Option Bool) (seen : List (V × Fin k)) (x : V × Fin k) :
    replayDomTilde S σ₀ (seen ++ [x]) =
      let (dom, tilde) := replayDomTilde S σ₀ seen
      if dom x then (dom, tilde)
      else
        let dom' := Function.update dom x true
        let tilde' :=
          if (∀ j : Fin k, dom' (x.1, j) = true) then
            Function.update tilde x.1 (some (S tilde x.1))
          else tilde
        (dom', tilde') := by
  dsimp only [replayDomTilde]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem replayDomTilde_append_false_full [DecidableEq V] (S : AdversaryStrategy V)
    {k : ℕ} (σ₀ : (V × Fin k) → Option Bool) {seen : List (V × Fin k)} {x : V × Fin k}
    (hxdom : (replayDomTilde S σ₀ seen).1 x = false)
    (hfull : ∀ j : Fin k, j ≠ x.2 → (replayDomTilde S σ₀ seen).1 (x.1, j) = true) :
    replayDomTilde S σ₀ (seen ++ [x]) =
      (Function.update (replayDomTilde S σ₀ seen).1 x true,
        Function.update (replayDomTilde S σ₀ seen).2 x.1
          (some (S (replayDomTilde S σ₀ seen).2 x.1))) := by
  have hall : ∀ j : Fin k,
      (Function.update (replayDomTilde S σ₀ seen).1 x true) (x.1, j) = true := by
    intro j
    by_cases hj : j = x.2
    · have : (x.1, j) = x := Prod.ext rfl hj
      rw [this, Function.update_self]
    · have : (x.1, j) ≠ x := fun heq => hj (congrArg Prod.snd heq)
      rw [Function.update_of_ne this]
      exact hfull j hj
  rw [replayDomTilde_append]
  dsimp only
  simp only [hxdom, Bool.false_eq_true, ↓reduceIte, eq_true hall]

private theorem replayDomTilde_append_false_not_full [DecidableEq V] (S : AdversaryStrategy V)
    {k : ℕ} (σ₀ : (V × Fin k) → Option Bool) {seen : List (V × Fin k)} {x : V × Fin k}
    (hxdom : (replayDomTilde S σ₀ seen).1 x = false)
    (hfull : ¬ ∀ j : Fin k, j ≠ x.2 → (replayDomTilde S σ₀ seen).1 (x.1, j) = true) :
    replayDomTilde S σ₀ (seen ++ [x]) =
      (Function.update (replayDomTilde S σ₀ seen).1 x true,
        (replayDomTilde S σ₀ seen).2) := by
  have hnot_all : ¬ ∀ j : Fin k,
      (Function.update (replayDomTilde S σ₀ seen).1 x true) (x.1, j) = true := by
    intro hall
    apply hfull
    intro j hj
    have hxj : (x.1, j) ≠ x := fun heq => hj (congrArg Prod.snd heq)
    have h1 := hall j
    rwa [Function.update_of_ne hxj] at h1
  rw [replayDomTilde_append]
  dsimp only
  simp only [hxdom, Bool.false_eq_true, ↓reduceIte, eq_false hnot_all]

/-- Linearly described strategy in `(φ ∘ ⊕_k, A^{⊕_k})` obtained by lifting an Adversary
strategy `S` from starting assignment `σ₀`. -/
@[expose] noncomputable def lemma19LinearDesc [DecidableEq V] (S : AdversaryStrategy V) {k : ℕ}
    (σ₀ : (V × Fin k) → Option Bool) : LinearDesc (V × Fin k) where
  evalStep seen x :=
    let (dom, tilde) := replayDomTilde S σ₀ seen
    if dom x then none
    else
      if ∀ j : Fin k, j ≠ x.2 → dom (x.1, j) = true then
        let a := S tilde x.1
        let constSum : ZMod 2 :=
          ∑ j : Fin k, match σ₀ (x.1, j) with | none => 0 | some b => boolToZMod2 b
        let h : LinearForm (V × Fin k) :=
          ∑ j : Fin k, if j ≠ x.2 ∧ σ₀ (x.1, j) = none
            then Finsupp.single (x.1, j) (1 : ZMod 2) else 0
        some (h, boolToZMod2 a + constSum)
      else none
  support_subset seen x h c hev u hu := by
    dsimp only at hev
    split_ifs at hev with hdom hfull
    cases hev
    have hne0 : (∑ j : Fin k, if j ≠ x.2 ∧ σ₀ (x.1, j) = none
        then Finsupp.single (x.1, j) (1 : ZMod 2) else 0) u ≠ 0 :=
      Finsupp.mem_support_iff.1 hu
    have hsum_apply : ∀ (S : Finset (Fin k)) (g : Fin k → LinearForm (V × Fin k))
        (z : V × Fin k), (∑ j ∈ S, g j) z = ∑ j ∈ S, g j z := by
      intro S_fin g z
      classical
      induction S_fin using Finset.induction_on with
      | empty => simp
      | @insert j s hj ihs =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, Finsupp.coe_add, Pi.add_apply, ihs]
    rw [hsum_apply] at hne0
    have hex : ∃ j : Fin k, (if j ≠ x.2 ∧ σ₀ (x.1, j) = none
        then Finsupp.single (x.1, j) (1 : ZMod 2) else 0) u ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne0 (Finset.sum_eq_zero fun j _ => hall j)
    rcases hex with ⟨j, hj⟩
    split_ifs at hj with hne
    · have hu_eq : u = (x.1, j) := by
        by_contra hneu
        exact hj (Finsupp.single_eq_of_ne hneu)
      subst hu_eq
      have hjdom : (replayDomTilde S σ₀ seen).1 (x.1, j) = true := hfull j hne.1
      have hj0 : (σ₀ (x.1, j)).isSome = false := by simp [hne.2]
      have hfold : ∀ (L : List (V × Fin k)) (st : ((V × Fin k) → Bool) × (V → Option Bool)),
          (L.foldl (fun (dom, tilde) z =>
            if dom z then (dom, tilde)
            else
              let dom' := Function.update dom z true
              let tilde' :=
                if (∀ j : Fin k, dom' (z.1, j) = true) then
                  Function.update tilde z.1 (some (S tilde z.1))
                else tilde
              (dom', tilde')) st).1 (x.1, j) = true →
          st.1 (x.1, j) = true ∨ (x.1, j) ∈ L := by
        intro L
        induction L with
        | nil => intro st hs; exact Or.inl hs
        | cons z zs ih =>
          intro st hs
          rcases st with ⟨d, td⟩
          simp only [List.foldl_cons] at hs
          by_cases hdz : d z = true
          · simp only [hdz, ↓reduceIte] at hs
            rcases ih _ hs with hs' | hm
            · exact Or.inl hs'
            · exact Or.inr (List.mem_cons_of_mem _ hm)
          · have hdz_f : d z = false := Bool.eq_false_iff.2 hdz
            simp only [hdz_f, Bool.false_eq_true, ↓reduceIte] at hs
            rcases ih _ hs with hs' | hm
            · dsimp only at hs'
              by_cases heqz : (x.1, j) = z
              · exact Or.inr (heqz ▸ List.mem_cons_self)
              · rw [Function.update_of_ne heqz] at hs'
                exact Or.inl hs'
            · exact Or.inr (List.mem_cons_of_mem _ hm)
      rcases hfold seen (fun z => (σ₀ z).isSome, parityInduced k σ₀) hjdom with hjbad | hjmem
      · dsimp only at hjbad; rw [hj0] at hjbad; cases hjbad
      · exact hjmem
    · simp at hj

private theorem parityInduced_none_of_coord_none {k : ℕ} {ρ : (V × Fin k) → Option Bool}
    {y : V} {j : Fin k} (hj : ρ (y, j) = none) : parityInduced k ρ y = none := by
  dsimp only [parityInduced]
  rw [dite_eq_right_iff]
  intro hall
  have hsome := hall j
  rw [hj] at hsome
  cases hsome

theorem lemma19_replay_invariant [DecidableEq V] (S : AdversaryStrategy V) {k : ℕ}
    (σ₀ : (V × Fin k) → Option Bool) (σ : (V × Fin k) → Bool)
    (hagr : ∀ v b, σ₀ v = some b → σ v = b) (L : List (V × Fin k))
    (hok : (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ L).2.2.2.2 = true) :
    let st := linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ L
    ((fun z => (st.1 z).isSome), parityInduced k st.1) = replayDomTilde S σ₀ st.2.1 ∧
    (∀ z b, st.1 z = some b → σ z = b) := by
  have hgen : ∀ (L : List (V × Fin k))
      (ρ : (V × Fin k) → Option Bool) (seen : List (V × Fin k)) (w b : ℕ) (ok : Bool),
      ok = true →
      ((fun z => (ρ z).isSome), parityInduced k ρ) = replayDomTilde S σ₀ seen →
      SubAssign σ₀ ρ →
      (∀ z bv, ρ z = some bv → σ z = bv) →
      (L.foldl (linearPlayStep (lemma19LinearDesc S σ₀) σ)
        (ρ, seen, w, b, ok)).2.2.2.2 = true →
      let st := L.foldl (linearPlayStep (lemma19LinearDesc S σ₀) σ) (ρ, seen, w, b, ok)
      ((fun z => (st.1 z).isSome), parityInduced k st.1) = replayDomTilde S σ₀ st.2.1 ∧
      (∀ z bv, st.1 z = some bv → σ z = bv) := by
    intro L
    induction L with
    | nil =>
      intro ρ seen w b ok _ hinv _ hσ _
      exact ⟨hinv, hσ⟩
    | cons x xs ih =>
      intro ρ seen w b ok hok0 hinv hsub₀ hσ hok_fin
      simp only [List.foldl_cons] at hok_fin ⊢
      by_cases hsome : (ρ x).isSome
      · have hstep : linearPlayStep (lemma19LinearDesc S σ₀) σ (ρ, seen, w, b, ok) x =
            (ρ, seen, w, b, ok) := by
          dsimp only [linearPlayStep]
          simp only [hsome, ↓reduceIte]
        rw [hstep] at hok_fin ⊢
        exact ih ρ seen w b ok hok0 hinv hsub₀ hσ hok_fin
      · have hsome_f : (ρ x).isSome = false := Bool.eq_false_iff.2 hsome
        have hdom_eq : (fun z => (ρ z).isSome) = (replayDomTilde S σ₀ seen).1 :=
          congrArg Prod.fst hinv
        have htilde_eq : parityInduced k ρ = (replayDomTilde S σ₀ seen).2 :=
          congrArg Prod.snd hinv
        have hx_none : ρ x = none := Option.not_isSome_iff_eq_none.1 hsome
        have hx_dom_false : (replayDomTilde S σ₀ seen).1 x = false := by
          rw [← hdom_eq]; simp [hx_none]
        by_cases hfull : ∀ j : Fin k, j ≠ x.2 → (replayDomTilde S σ₀ seen).1 (x.1, j) = true
        · let a := S (replayDomTilde S σ₀ seen).2 x.1
          let constSum : ZMod 2 :=
            ∑ j : Fin k, match σ₀ (x.1, j) with | none => 0 | some b => boolToZMod2 b
          let hform : LinearForm (V × Fin k) :=
            ∑ j : Fin k, if j ≠ x.2 ∧ σ₀ (x.1, j) = none
              then Finsupp.single (x.1, j) (1 : ZMod 2) else 0
          let bit := zmod2ToBool
            (hform.eval (fun v => boolToZMod2 (σ v)) + (boolToZMod2 a + constSum))
          have heval : (lemma19LinearDesc S σ₀).evalStep seen x =
              some (hform, boolToZMod2 a + constSum) := by
            dsimp only [lemma19LinearDesc]
            simp only [hx_dom_false, Bool.false_eq_true, ↓reduceIte, eq_true hfull]
            rfl
          have hstep : linearPlayStep (lemma19LinearDesc S σ₀) σ (ρ, seen, w, b, ok) x =
              (Function.update ρ x (some bit), seen ++ [x], w + 1, b + 1,
                ok && decide (σ x = bit)) := by
            dsimp only [linearPlayStep]
            simp only [hsome_f, Bool.false_eq_true, ↓reduceIte, heval]
            rfl
          rw [hstep] at hok_fin ⊢
          have hbit_ok : σ x = bit := by
            by_contra hnb
            have hf : (ok && decide (σ x = bit)) = false := by
              cases ok <;> simp [hnb]
            have hbad := foldl_linearPlayStep_false_pres (lemma19LinearDesc S σ₀) σ xs (st :=
              (Function.update ρ x (some bit), seen ++ [x], w + 1, b + 1,
                ok && decide (σ x = bit))) hf
            rw [hbad] at hok_fin
            cases hok_fin
          have hσ_next : ∀ z bv', Function.update ρ x (some bit) z = some bv' → σ z = bv' := by
            intro z bv' hz
            by_cases hzx : z = x
            · subst hzx
              simp only [Function.update_self, Option.some.injEq] at hz
              rw [← hz, hbit_ok]
            · rw [Function.update_of_ne hzx] at hz; exact hσ z bv' hz
          have hsub_next : SubAssign σ₀ (Function.update ρ x (some bit)) :=
            hsub₀.trans (SubAssign.update_of_none ρ x bit hx_none)
          have hdom_upd : (fun z => ((Function.update ρ x (some bit)) z).isSome) =
              Function.update (replayDomTilde S σ₀ seen).1 x true := by
            ext z; rw [← hdom_eq]
            by_cases hzx : z = x <;> simp [hzx]
          have hx0_none : σ₀ x = none := by
            cases hs0 : σ₀ x with
            | none => rfl
            | some bv =>
              have hr := hsub₀ x bv hs0
              rw [hx_none] at hr
              cases hr
          have hparity_eq : parityGadget k (fun j => σ (x.1, j)) = a := by
            have hσx_z : boolToZMod2 (σ x) =
                hform.eval (fun v => boolToZMod2 (σ v)) + (boolToZMod2 a + constSum) := by
              rw [hbit_ok]
              exact boolToZMod2_zmod2ToBool _
            have hsum_eval : ∀ (S : Finset (Fin k)) (g : Fin k → LinearForm (V × Fin k))
                (τ : (V × Fin k) → ZMod 2),
                LinearForm.eval (∑ j ∈ S, g j) τ = ∑ j ∈ S, (g j).eval τ := by
              intro S_fin g τ
              classical
              induction S_fin using Finset.induction_on with
              | empty => simp
              | @insert j s hj ihs =>
                rw [Finset.sum_insert hj, Finset.sum_insert hj, LinearForm.eval_add, ihs]
            have hsum_hform : hform.eval (fun v => boolToZMod2 (σ v)) =
                ∑ j : Fin k, if j ≠ x.2 ∧ σ₀ (x.1, j) = none
                  then boolToZMod2 (σ (x.1, j)) else 0 := by
              dsimp only [hform]
              rw [hsum_eval]
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs
              · simp
              · simp
            have hsum_const : constSum =
                ∑ j : Fin k, if (σ₀ (x.1, j)).isSome then boolToZMod2 (σ (x.1, j)) else 0 := by
              dsimp only [constSum]
              refine Finset.sum_congr rfl fun j _ => ?_
              cases hxj : σ₀ (x.1, j) with
              | none => simp
              | some bv => simp [hagr (x.1, j) bv hxj]
            have hsum_x : boolToZMod2 (σ x) =
                ∑ j : Fin k, if j = x.2 then boolToZMod2 (σ (x.1, j)) else 0 := by
              rw [Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
            have hsplit : (∑ j : Fin k, boolToZMod2 (σ (x.1, j))) =
                boolToZMod2 (σ x) + hform.eval (fun v => boolToZMod2 (σ v)) + constSum := by
              rw [hsum_x, hsum_hform, hsum_const, ← Finset.sum_add_distrib,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : j = x.2
              · subst hj
                have hxj0 : σ₀ (x.1, x.2) = none := hx0_none
                simp [hxj0]
              · cases hxj : σ₀ (x.1, j) with
                | none => simp [hj]
                | some bv => simp [hj]
            have hz2 : ∀ z : ZMod 2, z + z = 0 := by decide
            have htot : (∑ j : Fin k, boolToZMod2 (σ (x.1, j))) = boolToZMod2 a := by
              calc ∑ j : Fin k, boolToZMod2 (σ (x.1, j))
                  = boolToZMod2 (σ x) + hform.eval (fun v => boolToZMod2 (σ v)) + constSum :=
                    hsplit
                _ = (hform.eval (fun v => boolToZMod2 (σ v)) + (boolToZMod2 a + constSum)) +
                      hform.eval (fun v => boolToZMod2 (σ v)) + constSum := by rw [hσx_z]
                _ = (hform.eval (fun v => boolToZMod2 (σ v)) +
                      hform.eval (fun v => boolToZMod2 (σ v))) + (constSum + constSum) +
                      boolToZMod2 a := by ring
                _ = boolToZMod2 a := by
                  rw [hz2 (hform.eval _), hz2 constSum]; ring
            simp only [parityGadget, htot, zmod2ToBool_boolToZMod2]
          have htilde_next : parityInduced k (Function.update ρ x (some bit)) =
              Function.update (replayDomTilde S σ₀ seen).2 x.1
                (some (S (replayDomTilde S σ₀ seen).2 x.1)) := by
            funext y
            by_cases hy : y = x.1
            · subst hy
              rw [Function.update_self]
              have hdef : ∀ j : Fin k, (Function.update ρ x (some bit) (x.1, j)).isSome := by
                intro j
                by_cases hj : j = x.2
                · have hxj : (x.1, j) = x := Prod.ext rfl hj
                  rw [hxj, Function.update_self]; rfl
                · have hxj : (x.1, j) ≠ x := fun heq => hj (congrArg Prod.snd heq)
                  rw [Function.update_of_ne hxj]
                  have hd := hfull j hj
                  rw [← hdom_eq] at hd
                  exact hd
              refine parityInduced_eq_some.2 ⟨hdef, ?_⟩
              refine Eq.trans (congrArg (parityGadget k) (funext fun j => ?_)) hparity_eq
              have hsomej : Function.update ρ x (some bit) (x.1, j) = some (σ (x.1, j)) := by
                by_cases hj : j = x.2
                · have hxj : (x.1, j) = x := Prod.ext rfl hj
                  rw [hxj, Function.update_self, hbit_ok]
                · have hxj : (x.1, j) ≠ x := fun heq => hj (congrArg Prod.snd heq)
                  rw [Function.update_of_ne hxj]
                  cases hrj : ρ (x.1, j) with
                  | none =>
                    have hd := hfull j hj
                    rw [← hdom_eq] at hd
                    dsimp only at hd
                    rw [hrj] at hd
                    cases hd
                  | some bv => rw [hσ (x.1, j) bv hrj]
              simp only [hsomej, Option.get_some]
            · rw [Function.update_of_ne hy, ← htilde_eq]
              dsimp only [parityInduced]
              have hcongr : ∀ j : Fin k, Function.update ρ x (some bit) (y, j) = ρ (y, j) := by
                intro j
                exact Function.update_of_ne (fun heq => hy (congrArg Prod.fst heq)) _ _
              simp_rw [hcongr]
          have hinv' : ((fun z => (Function.update ρ x (some bit) z).isSome),
              parityInduced k (Function.update ρ x (some bit))) =
              replayDomTilde S σ₀ (seen ++ [x]) := by
            rw [replayDomTilde_append_false_full S σ₀ hx_dom_false hfull]
            exact Prod.ext hdom_upd htilde_next
          exact ih _ _ (w + 1) (b + 1) (ok && decide (σ x = bit))
            (by simp [hok0, hbit_ok]) hinv' hsub_next hσ_next hok_fin
        · have heval : (lemma19LinearDesc S σ₀).evalStep seen x = none := by
            dsimp only [lemma19LinearDesc]
            simp only [hx_dom_false, Bool.false_eq_true, ↓reduceIte, eq_false hfull]
          have hstep : linearPlayStep (lemma19LinearDesc S σ₀) σ (ρ, seen, w, b, ok) x =
              (Function.update ρ x (some (σ x)), seen ++ [x], w + 1, b, ok) := by
            dsimp only [linearPlayStep]
            simp only [hsome_f, Bool.false_eq_true, ↓reduceIte, heval]
          rw [hstep] at hok_fin ⊢
          have hσ_next : ∀ z bv', Function.update ρ x (some (σ x)) z = some bv' → σ z = bv' := by
            intro z bv' hz
            by_cases hzx : z = x
            · subst hzx
              simp only [Function.update_self, Option.some.injEq] at hz
              exact hz
            · rw [Function.update_of_ne hzx] at hz; exact hσ z bv' hz
          have hsub_next : SubAssign σ₀ (Function.update ρ x (some (σ x))) :=
            hsub₀.trans (SubAssign.update_of_none ρ x (σ x) hx_none)
          have hdom_upd : (fun z => ((Function.update ρ x (some (σ x))) z).isSome) =
              Function.update (replayDomTilde S σ₀ seen).1 x true := by
            ext z; rw [← hdom_eq]
            by_cases hzx : z = x <;> simp [hzx]
          have htilde_next : parityInduced k (Function.update ρ x (some (σ x))) =
              (replayDomTilde S σ₀ seen).2 := by
            rw [← htilde_eq]
            ext y
            by_cases hy : y = x.1
            · subst hy
              push Not at hfull
              obtain ⟨j₀, hj₀_ne, hj₀_f⟩ := hfull
              have hj₀_ρ : ρ (x.1, j₀) = none := by
                rw [← hdom_eq] at hj₀_f
                cases hrv : ρ (x.1, j₀) with
                | none => rfl
                | some b => simp [hrv] at hj₀_f
              have hj₀_ρ' : Function.update ρ x (some (σ x)) (x.1, j₀) = none := by
                rw [Function.update_of_ne (fun heq => hj₀_ne (congrArg Prod.snd heq))]
                exact hj₀_ρ
              rw [parityInduced_none_of_coord_none hj₀_ρ', parityInduced_none_of_coord_none hj₀_ρ]
            · dsimp only [parityInduced]
              have hcongr : ∀ j : Fin k, Function.update ρ x (some (σ x)) (y, j) = ρ (y, j) := by
                intro j
                exact Function.update_of_ne (fun heq => hy (congrArg Prod.fst heq)) _ _
              simp_rw [hcongr]
          have hinv' : ((fun z => (Function.update ρ x (some (σ x)) z).isSome),
              parityInduced k (Function.update ρ x (some (σ x)))) =
              replayDomTilde S σ₀ (seen ++ [x]) := by
            rw [replayDomTilde_append_false_not_full S σ₀ hx_dom_false hfull]
            exact Prod.ext hdom_upd htilde_next
          exact ih _ _ (w + 1) b ok hok0 hinv' hsub_next hσ_next hok_fin
  exact hgen L σ₀ [] 0 0 true rfl rfl (SubAssign.refl σ₀) hagr hok

/-- Single-step relation on lifted partial assignments `(V × Fin k) → Option Bool` induced by an
Adversary strategy `S` on `V` (independent of the starting assignment). -/
@[expose] def parityLiftStep [DecidableEq V] (S : AdversaryStrategy V) (k : ℕ)
    (ρ₁ ρ₂ : (V × Fin k) → Option Bool) : Prop :=
  ∃ (x : V × Fin k) (b : Bool),
    ρ₁ x = none ∧
    ρ₂ = Function.update ρ₁ x (some b) ∧
    ((∃ j : Fin k, j ≠ x.2 ∧ ρ₁ (x.1, j) = none) ∨
      ((∀ j : Fin k, j ≠ x.2 → (ρ₁ (x.1, j)).isSome) ∧
        parityInduced k ρ₂ x.1 = some (S (parityInduced k ρ₁) x.1)))

theorem stepFrom_lemma19LinearDesc_le_parityLiftStep [DecidableEq V]
    (S : AdversaryStrategy V) {k : ℕ} {σ₀ ρ₁ ρ₂ : (V × Fin k) → Option Bool}
    (hstep : (lemma19LinearDesc S σ₀).StepFrom σ₀ ρ₁ ρ₂) :
    parityLiftStep S k ρ₁ ρ₂ := by
  rcases hstep with ⟨L, σ, x, b, hagr, hok1, hρ₁, hxnone, hρ₂, hL2, hok2⟩
  obtain ⟨hinv1, hσ1⟩ := lemma19_replay_invariant S σ₀ σ hagr L hok1
  rw [hρ₁] at hinv1 hσ1
  have hdom1 : (fun z => (ρ₁ z).isSome) = (replayDomTilde S σ₀
      (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ L).2.1).1 := congrArg Prod.fst hinv1
  have htilde1 : parityInduced k ρ₁ = (replayDomTilde S σ₀
      (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ L).2.1).2 := congrArg Prod.snd hinv1
  let st := linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ L
  have hxdom : (replayDomTilde S σ₀ st.2.1).1 x = false := by
    rw [← hdom1]; simp [hxnone]
  refine ⟨x, b, hxnone, hρ₂, ?_⟩
  by_cases hfull : ∀ j : Fin k, j ≠ x.2 → (replayDomTilde S σ₀ st.2.1).1 (x.1, j) = true
  · right
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj1 := hfull j hj
      rw [← hdom1] at hj1
      exact hj1
    · obtain ⟨hinv2, _⟩ := lemma19_replay_invariant S σ₀ σ hagr (L ++ [x]) hok2
      have htilde2 : parityInduced k ρ₂ = (replayDomTilde S σ₀
          (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (L ++ [x])).2.1).2 := by
        have := congrArg Prod.snd hinv2
        dsimp only at this
        rwa [hL2] at this
      have hst2_seen :
          (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (L ++ [x])).2.1 = st.2.1 ++ [x] := by
        rw [linearPlayState, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change (linearPlayStep (lemma19LinearDesc S σ₀) σ st x).2.1 = st.2.1 ++ [x]
        have hxs : (st.1 x).isSome = false := by rw [hρ₁, hxnone]; rfl
        dsimp only [linearPlayStep]
        simp only [hxs, Bool.false_eq_true, ↓reduceIte]
        dsimp only [lemma19LinearDesc]
        simp only [hxdom, Bool.false_eq_true, ↓reduceIte, eq_true hfull]
      rw [htilde2, hst2_seen]
      have hrep_app := replayDomTilde_append_false_full S σ₀ hxdom hfull
      have hrep_snd := congrArg Prod.snd hrep_app
      dsimp only at hrep_snd
      rw [hrep_snd, Function.update_self, ← htilde1]
  · left
    push Not at hfull
    obtain ⟨j, hjne, hjf⟩ := hfull
    rw [← hdom1] at hjf
    exact ⟨j, hjne, Option.not_isSome_iff_eq_none.1 hjf⟩

/-- **Lemma 19**: lifting an Adversary strategy `S` winning `t` coins in `(φ, A)` from
`ρ₀ = tilde σ₀` gives a linearly described Delayer strategy winning `k (t + |ρ₀|) - |σ₀|`
white coins while paying at most `t` black coins in `(φ ∘ ⊕_k, A^{⊕_k})` from `σ₀`. -/
theorem lemma19_parity_lift_delayer [Fintype V] [DecidableEq V]
    {A : Set (V → Option Bool)} {S : AdversaryStrategy V} {k t : ℕ}
    (hk : 1 ≤ k) {σ₀ : (V × Fin k) → Option Bool}
    (hadv : AdversaryEarnsAtLeast A S t (parityInduced k σ₀)) :
    (lemma19LinearDesc S σ₀).IsWinningFrom (parityLiftProper A k) σ₀
      (k * (t + assignCard (parityInduced k σ₀)) - assignCard σ₀) t := by
  refine ⟨show parityInduced k σ₀ ∈ A from adversaryEarnsAtLeast_mem hadv, ?_⟩
  intro L σ hagr hw hok
  have hinv_all : ∀ L' : List (V × Fin k),
      (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ L').2.2.2.2 = true →
      let st := linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ L'
      assignCard st.1 = assignCard σ₀ + st.2.2.1 ∧
      assignCard (parityInduced k st.1) = assignCard (parityInduced k σ₀) + st.2.2.2.1 ∧
      st.2.2.2.1 ≤ st.2.2.1 ∧
      (st.2.2.2.1 ≤ t → AdversaryEarnsAtLeast A S (t - st.2.2.2.1) (parityInduced k st.1)) := by
    intro L'
    induction L' using List.reverseRecOn with
    | nil =>
      intro _
      dsimp only [linearPlayState]
      rw [List.foldl_nil]
      exact ⟨by simp, by simp, Nat.zero_le _, by simpa using hadv⟩
    | append_singleton xs x ih =>
      intro hok_app
      have hst_app_eq : linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (xs ++ [x]) =
          linearPlayStep (lemma19LinearDesc S σ₀) σ
            (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ xs) x := by
        simp only [linearPlayState, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hok_xs : (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ xs).2.2.2.2 = true := by
        by_contra hnf
        have hfalse : (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ xs).2.2.2.2 = false :=
          Bool.eq_false_iff.2 hnf
        rw [hst_app_eq, linearPlayStep_false_pres _ _ hfalse x] at hok_app
        cases hok_app
      obtain ⟨hcard_xs, htilde_card_xs, hbw_xs, hadv_xs⟩ := ih hok_xs
      obtain ⟨hinv_xs, _⟩ := lemma19_replay_invariant S σ₀ σ hagr xs hok_xs
      obtain ⟨hinv_app, _⟩ := lemma19_replay_invariant S σ₀ σ hagr (xs ++ [x]) hok_app
      set st := linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ xs
      by_cases hsome : (st.1 x).isSome
      · have heq : linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (xs ++ [x]) = st := by
          rw [hst_app_eq]
          dsimp only [linearPlayStep]
          simp only [hsome, ↓reduceIte]
        rw [heq]
        exact ⟨hcard_xs, htilde_card_xs, hbw_xs, hadv_xs⟩
      · have hx_none : st.1 x = none := Option.not_isSome_iff_eq_none.1 hsome
        have hdom_xs := congrArg Prod.fst hinv_xs
        have htilde_xs := congrArg Prod.snd hinv_xs
        dsimp only at hdom_xs htilde_xs
        have hxdom : (replayDomTilde S σ₀ st.2.1).1 x = false := by
          rw [← hdom_xs]; dsimp only; rw [hx_none]; rfl
        by_cases hfull : ∀ j : Fin k, j ≠ x.2 → (replayDomTilde S σ₀ st.2.1).1 (x.1, j) = true
        · let hform : LinearForm (V × Fin k) :=
            ∑ j : Fin k, if j ≠ x.2 ∧ σ₀ (x.1, j) = none
              then Finsupp.single (x.1, j) (1 : ZMod 2) else 0
          let cval : ZMod 2 := boolToZMod2 (S (replayDomTilde S σ₀ st.2.1).2 x.1) +
            ∑ j : Fin k, match σ₀ (x.1, j) with | none => 0 | some b => boolToZMod2 b
          let bit : Bool := zmod2ToBool (hform.eval (fun v => boolToZMod2 (σ v)) + cval)
          let ok' : Bool := st.2.2.2.2 && decide (σ x = bit)
          have heval : (lemma19LinearDesc S σ₀).evalStep st.2.1 x = some (hform, cval) := by
            dsimp only [lemma19LinearDesc]
            simp only [hxdom, Bool.false_eq_true, ↓reduceIte, eq_true hfull]
            rfl
          have hstep_full : linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (xs ++ [x]) =
              (Function.update st.1 x (some bit), st.2.1 ++ [x],
                st.2.2.1 + 1, st.2.2.2.1 + 1, ok') := by
            rw [hst_app_eq]
            dsimp only [linearPlayStep]
            simp only [hsome, Bool.false_eq_true, ↓reduceIte, heval]
            rfl
          have hrep_snd := congrArg Prod.snd (replayDomTilde_append_false_full S σ₀ hxdom hfull)
          dsimp only at hrep_snd
          have htilde_upd :
              parityInduced k (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (xs ++ [x])).1 =
              Function.update (parityInduced k st.1) x.1
                (some (S (parityInduced k st.1) x.1)) := by
            have hs2 := congrArg Prod.snd hinv_app
            dsimp only at hs2
            have hseen : (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (xs ++ [x])).2.1 =
                st.2.1 ++ [x] := by
              rw [hstep_full]
            rw [hs2, hseen, hrep_snd, htilde_xs]
          have hx1_none : parityInduced k st.1 x.1 = none :=
            parityInduced_none_of_coord_none hx_none
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hstep_full]; dsimp only
            rw [assignCard_update_none hx_none, hcard_xs]; omega
          · rw [htilde_upd, assignCard_update_none hx1_none, htilde_card_xs]
            rw [hstep_full]; dsimp only; rfl
          · rw [hstep_full]; dsimp only; omega
          · intro hble
            have hble' : st.2.2.2.1 + 1 ≤ t := by rw [hstep_full] at hble; exact hble
            have hprev : AdversaryEarnsAtLeast A S (t - st.2.2.2.1) (parityInduced k st.1) :=
              hadv_xs (by omega)
            have hsucc : t - st.2.2.2.1 = (t - (st.2.2.2.1 + 1)) + 1 := by omega
            rw [hsucc] at hprev
            have hnext := hprev.2 x.1 hx1_none
            rw [htilde_upd]
            have hbeq : (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (xs ++ [x])).2.2.2.1 =
                st.2.2.2.1 + 1 := by rw [hstep_full]
            rwa [hbeq]
        · have heval : (lemma19LinearDesc S σ₀).evalStep st.2.1 x = none := by
            dsimp only [lemma19LinearDesc]
            simp only [hxdom, Bool.false_eq_true, ↓reduceIte, eq_false hfull]
          have hstep_star : linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (xs ++ [x]) =
              (Function.update st.1 x (some (σ x)), st.2.1 ++ [x],
                st.2.2.1 + 1, st.2.2.2.1, st.2.2.2.2) := by
            rw [hst_app_eq]
            dsimp only [linearPlayStep]
            simp only [hsome, Bool.false_eq_true, ↓reduceIte, heval]
          have hrep_snd :=
            congrArg Prod.snd (replayDomTilde_append_false_not_full S σ₀ hxdom hfull)
          dsimp only at hrep_snd
          have htilde_eq :
              parityInduced k (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (xs ++ [x])).1 =
              parityInduced k st.1 := by
            have hs2 := congrArg Prod.snd hinv_app
            dsimp only at hs2
            have hseen : (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (xs ++ [x])).2.1 =
                st.2.1 ++ [x] := by
              rw [hstep_star]
            rw [hs2, hseen, hrep_snd, htilde_xs]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hstep_star]; dsimp only
            rw [assignCard_update_none hx_none, hcard_xs]; omega
          · rw [htilde_eq, htilde_card_xs, hstep_star]
          · rw [hstep_star]; dsimp only; omega
          · intro hble
            have hbeq : (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ (xs ++ [x])).2.2.2.1 =
                st.2.2.2.1 := by rw [hstep_star]
            rw [hbeq, htilde_eq]
            exact hadv_xs (hbeq ▸ hble)
  obtain ⟨hcard, htilde_card, _, hadv_rem⟩ := hinv_all L hok
  have hmul := parityInduced_card_mul_le (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ L).1
  rw [hcard, htilde_card] at hmul
  have hb_le_t : (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ L).2.2.2.1 ≤ t := by
    by_cases hle : assignCard σ₀ ≤ k * (t + assignCard (parityInduced k σ₀))
    · have hkmul : k * (assignCard (parityInduced k σ₀) +
          (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ L).2.2.2.1) ≤
          k * (t + assignCard (parityInduced k σ₀)) := by omega
      have hle2 := Nat.le_of_mul_le_mul_left hkmul hk
      omega
    · have hw0 : (linearPlayState (lemma19LinearDesc S σ₀) σ₀ σ L).2.2.1 = 0 := by omega
      omega
  exact ⟨show parityInduced k _ ∈ A from adversaryEarnsAtLeast_mem (hadv_rem hb_le_t), hb_le_t⟩

end ParityLift

end Papers.lipics_itcs_2026_81



