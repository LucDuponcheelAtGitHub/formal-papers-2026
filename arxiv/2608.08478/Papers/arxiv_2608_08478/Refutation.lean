module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitendra Prajapati, "A counterexample to
   the Etzion-Silberstein conjecture", arXiv:2608.08478 (v2), https://arxiv.org/abs/2608.08478v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08478.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2608_08478.RefutationChecker
import Papers.arxiv_2608_08478.RefutationData0
import Papers.arxiv_2608_08478.RefutationData1

/-!
# Refutation of the Four Surviving Field-Class Kernel Orbits (Proposition 5)

This module defines the codimension-`2` kernels `fieldKernel a b ≤ mrdField`, specifies the four
surviving field-class orbit representatives `fieldOrbitRep : Fin 4 → UInt16 × UInt16` (of orbit
sizes `30, 5, 30, 5` summing to the `70` surviving field-class kernels), proves the soundness of
the pure-kernel LRAT and `GL(2, 2)` stabilizer certificate checker `checkOrbitCert`, and deduces
Proposition 5 (`no_lift_fieldOrbitRep`): none of the four surviving field-class kernel orbits
admits a row-space-avoiding linear map `R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2)`.

All proofs use standard Lean axioms only (zero `sorry`, zero `native_decide`, zero megatheorems).

## Main declarations

* `Papers.arxiv_2608_08478.fieldKernel`: codimension-`2` kernel
  `{M ∈ mrdField | traceInner M (matOfUInt16 a) = 0 ∧ traceInner M (matOfUInt16 b) = 0}`.
* `Papers.arxiv_2608_08478.fieldOrbitRep`: the four field-class kernel orbit representatives
  `(0x013f, 0x026d)`, `(0x013f, 0x06a4)`, `(0x014c, 0x028b)`, and `(0x014c, 0x06be)`.
* `Papers.arxiv_2608_08478.no_lift_fieldOrbitRep`: Proposition 5, proving unsatisfiability of
  the kernel-lift avoidance system on all four surviving field-class kernel orbits.

## Source correspondence

* `main.tex` (`arXiv:2608.08478v2`), Section 5 (lines 294--335),
  Proposition 5 (`prop:exhaust`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2608_08478

/-! ### 1. Field-Class Kernels and Orbit Representatives -/

/-- The codimension-`2` field-class kernel
`{M ∈ mrdField | traceInner M (matOfUInt16 a) = 0 ∧ traceInner M (matOfUInt16 b) = 0}`. -/
def fieldKernel (a b : UInt16) : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) where
  carrier := {M | M ∈ mrdField ∧
    RankMetric.traceInner M (matOfUInt16 a) = 0 ∧
    RankMetric.traceInner M (matOfUInt16 b) = 0}
  add_mem' := by
    intro M₁ M₂ ⟨h₁, ha₁, hb₁⟩ ⟨h₂, ha₂, hb₂⟩
    refine ⟨mrdField.add_mem h₁ h₂, ?_, ?_⟩
    · simp only [RankMetric.traceInner_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      rw [← RankMetric.traceInner_eq_sum, ← RankMetric.traceInner_eq_sum, ha₁, ha₂, add_zero]
    · simp only [RankMetric.traceInner_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      rw [← RankMetric.traceInner_eq_sum, ← RankMetric.traceInner_eq_sum, hb₁, hb₂, add_zero]
  zero_mem' := by
    refine ⟨mrdField.zero_mem, ?_, ?_⟩ <;> simp [RankMetric.traceInner_eq_sum]
  smul_mem' := by
    intro c M ⟨hM, ha, hb⟩
    refine ⟨mrdField.smul_mem c hM, ?_, ?_⟩
    · simp only [RankMetric.traceInner_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      rw [← RankMetric.traceInner_eq_sum, ha, mul_zero]
    · simp only [RankMetric.traceInner_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      rw [← RankMetric.traceInner_eq_sum, hb, mul_zero]

/-- Membership characterization for `fieldKernel`. -/
@[simp] lemma mem_fieldKernel_iff (a b : UInt16) (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    M ∈ fieldKernel a b ↔
      M ∈ mrdField ∧
      RankMetric.traceInner M (matOfUInt16 a) = 0 ∧
      RankMetric.traceInner M (matOfUInt16 b) = 0 := by rfl

/-- The four surviving field-class kernel orbit representatives `(a_i, b_i)` (with orbit sizes
`30`, `5`, `30`, `5` summing to the `70` surviving field-class kernels). -/
def fieldOrbitRep : Fin 4 → UInt16 × UInt16 :=
  ![(0x013f, 0x026d), (0x013f, 0x06a4), (0x014c, 0x028b), (0x014c, 0x06be)]

/-- Unfolding characterization of `fieldOrbitRep`. -/
lemma fieldOrbitRep_def :
    fieldOrbitRep =
      ![(0x013f, 0x026d), (0x013f, 0x06a4), (0x014c, 0x028b), (0x014c, 0x06be)] := by rfl

/-- Evaluation of `fieldOrbitRep`. -/
@[simp] lemma fieldOrbitRep_apply (i : Fin 4) :
    fieldOrbitRep i =
      (![(0x013f, 0x026d), (0x013f, 0x06a4), (0x014c, 0x028b), (0x014c, 0x06be)] :
        Fin 4 → UInt16 × UInt16) i := by rfl

/-! ### 2. `BitTrie` and Pure-RUP LRAT Soundness -/

private lemma bitTrie_get_set_eq_some {α : Type} :
    ∀ {d : Nat} {t : BitTrie α} {k k' : Nat} {a a' : α},
      (t.set d k a).get k' = some a' → (k' = k ∧ a' = a) ∨ t.get k' = some a'
  | 0, .empty, k, k', a, a', h => by
    rw [BitTrie.set_zero_empty] at h
    split at h
    · rename_i hk
      rw [BitTrie.get_node] at h
      split at h
      · rename_i hk'
        exact Or.inl ⟨(beq_iff_eq.mp hk').trans (beq_iff_eq.mp hk).symm, Option.some.inj h.symm⟩
      · split at h <;> simp [BitTrie.get_empty] at h
    · simp [BitTrie.get_empty] at h
  | 0, .node v l r, k, k', a, a', h => by
    rw [BitTrie.set_zero_node] at h
    split at h
    · rename_i hk
      rw [BitTrie.get_node] at h
      split at h
      · rename_i hk'
        exact Or.inl ⟨(beq_iff_eq.mp hk').trans (beq_iff_eq.mp hk).symm, Option.some.inj h.symm⟩
      · right; simpa [BitTrie.get_node, *] using h
    · exact Or.inr h
  | d + 1, .empty, k, k', a, a', h => by
    rw [BitTrie.set_succ_empty] at h
    split at h
    · rename_i hk
      rw [BitTrie.get_node] at h
      split at h
      · rename_i hk'
        exact Or.inl ⟨(beq_iff_eq.mp hk').trans (beq_iff_eq.mp hk).symm, Option.some.inj h.symm⟩
      · split at h <;> simp [BitTrie.get_empty] at h
    · split at h <;> rename_i hke
      · rw [BitTrie.get_node] at h
        split at h
        · simp at h
        · split at h <;> rename_i hk'e
          · rcases bitTrie_get_set_eq_some h with ⟨hdiv, ha⟩ | hemp
            · have := beq_iff_eq.mp hke; have := beq_iff_eq.mp hk'e; exact Or.inl ⟨by omega, ha⟩
            · simp [BitTrie.get_empty] at hemp
          · simp [BitTrie.get_empty] at h
      · rw [BitTrie.get_node] at h
        split at h
        · simp at h
        · split at h <;> rename_i hk'e
          · simp [BitTrie.get_empty] at h
          · rcases bitTrie_get_set_eq_some h with ⟨hdiv, ha⟩ | hemp
            · have : k % 2 ≠ 0 := fun e ↦ hke (beq_iff_eq.mpr e)
              have : k' % 2 ≠ 0 := fun e ↦ hk'e (beq_iff_eq.mpr e)
              exact Or.inl ⟨by omega, ha⟩
            · simp [BitTrie.get_empty] at hemp
  | d + 1, .node v l r, k, k', a, a', h => by
    rw [BitTrie.set_succ_node] at h
    split at h
    · rename_i hk
      rw [BitTrie.get_node] at h
      split at h
      · rename_i hk'
        exact Or.inl ⟨(beq_iff_eq.mp hk').trans (beq_iff_eq.mp hk).symm, Option.some.inj h.symm⟩
      · right; simpa [BitTrie.get_node, *] using h
    · split at h <;> rename_i hke
      · rw [BitTrie.get_node] at h
        split at h
        · right; simp [BitTrie.get_node, *]
        · rename_i hk'; split at h <;> rename_i hk'e
          · rcases bitTrie_get_set_eq_some h with ⟨hdiv, ha⟩ | hold
            · have := beq_iff_eq.mp hke; have := beq_iff_eq.mp hk'e; exact Or.inl ⟨by omega, ha⟩
            · right; simp [BitTrie.get_node, hk', hk'e, hold]
          · right; simp [BitTrie.get_node, hk', hk'e, h]
      · rw [BitTrie.get_node] at h
        split at h
        · right; simp [BitTrie.get_node, *]
        · rename_i hk'; split at h <;> rename_i hk'e
          · right; simp [BitTrie.get_node, hk', hk'e, h]
          · rcases bitTrie_get_set_eq_some h with ⟨hdiv, ha⟩ | hold
            · have : k % 2 ≠ 0 := fun e ↦ hke (beq_iff_eq.mpr e)
              have : k' % 2 ≠ 0 := fun e ↦ hk'e (beq_iff_eq.mpr e)
              exact Or.inl ⟨by omega, ha⟩
            · right; simp [BitTrie.get_node, hk', hk'e, hold]

private lemma bitTrie_all_get {α : Type} {p : α → Bool} :
    ∀ {t : BitTrie α} {k : Nat} {a : α},
      t.all p = true → t.get k = some a → p a = true
  | .empty, _, _, _, h => by simp [BitTrie.get_empty] at h
  | .node v l r, k, a, hall, hget => by
    simp only [BitTrie.all_node, Bool.and_eq_true] at hall
    rcases hall with ⟨⟨hv, hl⟩, hr⟩
    rw [BitTrie.get_node] at hget
    split at hget
    · subst hget; simpa using hv
    · split at hget
      · exact bitTrie_all_get hl hget
      · exact bitTrie_all_get hr hget

private def evalLit (σ : Nat → Bool) (l : Nat) : Bool :=
  (σ (l / 2) == (l % 2 == 0))

private def evalClause (σ : Nat → Bool) (cl : List Nat) : Bool :=
  cl.any (evalLit σ)

private def Agrees (ρ : BitTrie Bool) (σ : Nat → Bool) : Prop :=
  ∀ v b, ρ.get v = some b → σ v = b

private lemma agrees_empty (σ : Nat → Bool) : Agrees .empty σ := by
  intro v b h; simp [BitTrie.get_empty] at h

private lemma agrees_set {ρ : BitTrie Bool} {σ : Nat → Bool} {d v : Nat} {b : Bool}
    (hρ : Agrees ρ σ) (hb : σ v = b) : Agrees (ρ.set d v b) σ := by
  intro v' b' h
  rcases bitTrie_get_set_eq_some h with ⟨rfl, rfl⟩ | h'
  · exact hb
  · exact hρ v' b' h'

private def DbSat (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (curChunk : BitTrie (List Nat))
    (σ : Nat → Bool) : Prop :=
  (∀ hid spec, initTrie.get hid = some spec → evalClause σ (initSpecClause spec) = true) ∧
  (∀ q ch, derivedDb.get q = some ch → ∀ r cl, ch.get r = some cl → evalClause σ cl = true) ∧
  (∀ r cl, curChunk.get r = some cl → evalClause σ cl = true)

private lemma lookupClause_sat {initTrie : BitTrie InitClauseSpec}
    {derivedDb : BitTrie (BitTrie (List Nat))} {curChunk : BitTrie (List Nat)}
    {σ : Nat → Bool} {q hid : Nat} {cl : List Nat}
    (hdb : DbSat initTrie derivedDb curChunk σ)
    (hl : lookupClause initTrie derivedDb curChunk q hid = some cl) :
    evalClause σ cl = true := by
  rcases hdb with ⟨hi, hd, hc⟩
  rw [lookupClause_def] at hl
  cases h1 : initTrie.get hid with
  | some spec => rw [h1] at hl; cases hl; exact hi hid spec h1
  | none =>
    rw [h1] at hl; dsimp only at hl
    split at hl
    · exact hc _ _ hl
    · cases h2 : derivedDb.get (hid / 32) with
      | none => simp [h2] at hl
      | some ch => rw [h2] at hl; exact hd _ ch h2 _ _ hl

private lemma assumeNegClause_sound {σ : Nat → Bool} :
    ∀ (cl : List Nat) (ρ : BitTrie Bool),
      Agrees ρ σ → evalClause σ cl = false →
      ∃ ρ', assumeNegClause ρ cl = some ρ' ∧ Agrees ρ' σ
  | [], ρ, hρ, _ => ⟨ρ, rfl, hρ⟩
  | l :: ls, ρ, hρ, hcl => by
    simp only [evalClause, List.any_cons, Bool.or_eq_false_iff] at hcl
    rcases hcl with ⟨hl, hls⟩
    have hσ : σ (l / 2) = !(l % 2 == 0) := by
      simp only [evalLit, beq_eq_false_iff_ne] at hl
      cases hs : (l % 2 == 0) <;> cases hv : σ (l / 2) <;> simp_all
    rw [assumeNegClause_cons]
    cases hget : ρ.get (l / 2) with
    | some b =>
      have hne : (b == (l % 2 == 0)) = false := by
        rw [← hρ (l / 2) b hget, hσ]; cases (l % 2 == 0) <;> rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact assumeNegClause_sound ls ρ hρ hls
    | none =>
      exact assumeNegClause_sound ls (ρ.set 9 (l / 2) (!(l % 2 == 0)))
        (agrees_set hρ hσ) hls

private def unsetSat (σ : Nat → Bool) : Option Nat → Prop
  | none => False
  | some u => evalLit σ u = true

private lemma evalClauseStatus_sound {ρ : BitTrie Bool} {σ : Nat → Bool} (hρ : Agrees ρ σ) :
    ∀ (cl : List Nat) (unset : Option Nat),
      (unsetSat σ unset ∨ evalClause σ cl = true) →
      (evalClauseStatus ρ cl unset = .falsified → False) ∧
      (∀ u, evalClauseStatus ρ cl unset = .unit u → evalLit σ u = true)
  | [], none, h => h.elim False.elim (fun h ↦ by simp [evalClause] at h)
  | [], some u, h => by
    have hu : evalLit σ u = true := h.elim id (fun h ↦ by simp [evalClause] at h)
    refine ⟨fun hf ↦ by simp [evalClauseStatus_nil_some] at hf, fun u' heq ↦ ?_⟩
    simp only [evalClauseStatus_nil_some, ClauseStatus.unit.injEq] at heq
    subst heq; exact hu
  | l :: ls, unset, h => by
    simp only [evalClause, List.any_cons, Bool.or_eq_true] at h
    rw [evalClauseStatus_cons]
    cases hget : ρ.get (l / 2) with
    | some b =>
      by_cases hbs : (b == (l % 2 == 0)) = true
      · simp [hbs]
      · simp only [hbs]
        have hlfalse : evalLit σ l = false := by
          simp only [evalLit, hρ (l / 2) b hget]
          cases h1 : (b == (l % 2 == 0)) <;> simp_all
        have h' : unsetSat σ unset ∨ evalClause σ ls = true := by
          rcases h with h | (hl | hls)
          · exact Or.inl h
          · simp [hlfalse] at hl
          · exact Or.inr hls
        exact evalClauseStatus_sound hρ ls unset h'
    | none =>
      cases unset with
      | none =>
        have h' : unsetSat σ (some l) ∨ evalClause σ ls = true := by
          rcases h with h | (hl | hls)
          · exact False.elim h
          · exact Or.inl hl
          · exact Or.inr hls
        exact evalClauseStatus_sound hρ ls (some l) h'
      | some u => simp

private lemma checkHints_sound {initTrie : BitTrie InitClauseSpec}
    {derivedDb : BitTrie (BitTrie (List Nat))} {curChunk : BitTrie (List Nat)}
    {σ : Nat → Bool} {q : Nat} (hdb : DbSat initTrie derivedDb curChunk σ) :
    ∀ (hints : List Nat) (ρ : BitTrie Bool),
      Agrees ρ σ → checkHints initTrie derivedDb curChunk q ρ hints = true → False
  | [], _, _, h => by simp [checkHints_nil] at h
  | hid :: rest, ρ, hρ, h => by
    rw [checkHints_cons] at h
    cases hl : lookupClause initTrie derivedDb curChunk q hid with
    | none => simp [hl] at h
    | some cl =>
      rw [hl] at h; dsimp only at h
      have hcl : evalClause σ cl = true := lookupClause_sat hdb hl
      have hst := evalClauseStatus_sound hρ cl none (Or.inr hcl)
      cases hs : evalClauseStatus ρ cl none with
      | falsified => exact hst.1 hs
      | unit u =>
        rw [hs] at h; dsimp only at h
        have hu : evalLit σ u = true := hst.2 u hs
        have hσu : σ (u / 2) = (u % 2 == 0) := beq_iff_eq.mp hu
        exact checkHints_sound hdb rest _ (agrees_set hρ hσu) h
      | other => simp [hs] at h

private lemma checkRup_sound {initTrie : BitTrie InitClauseSpec}
    {derivedDb : BitTrie (BitTrie (List Nat))} {curChunk : BitTrie (List Nat)}
    {σ : Nat → Bool} {q : Nat} {lits hints : List Nat}
    (hdb : DbSat initTrie derivedDb curChunk σ)
    (hrup : checkRup initTrie derivedDb curChunk q lits hints = true) :
    evalClause σ lits = true := by
  by_contra hne
  have hf : evalClause σ lits = false := by
    cases h : evalClause σ lits <;> simp_all
  obtain ⟨ρ, hρeq, hρag⟩ := assumeNegClause_sound lits .empty (agrees_empty σ) hf
  rw [checkRup_def, hρeq] at hrup
  exact checkHints_sound hdb hints ρ hρag hrup

private lemma checkStepsChunk_sound {initTrie : BitTrie InitClauseSpec}
    {derivedDb : BitTrie (BitTrie (List Nat))} {σ : Nat → Bool} {q : Nat} :
    ∀ (chunk : List (List Nat × List Nat)) (curChunk : BitTrie (List Nat)) (r : Nat),
      DbSat initTrie derivedDb curChunk σ →
      (checkStepsChunk initTrie derivedDb curChunk q r chunk = .refuted → False) ∧
      (∀ chDb, checkStepsChunk initTrie derivedDb curChunk q r chunk = .cont chDb →
        ∀ r' cl, chDb.get r' = some cl → evalClause σ cl = true)
  | [], curChunk, _, hdb =>
    ⟨fun h ↦ by simp [checkStepsChunk_nil] at h,
     fun chDb h r' cl hget ↦ by
       simp only [checkStepsChunk_nil, StepResult.cont.injEq] at h
       subst h; exact hdb.2.2 r' cl hget⟩
  | (lits, hints) :: rest, curChunk, r, hdb => by
    rw [checkStepsChunk_cons]
    by_cases hrup : checkRup initTrie derivedDb curChunk q lits hints = true
    · simp only [hrup, ↓reduceIte]
      have hsat : evalClause σ lits = true := checkRup_sound hdb hrup
      by_cases hemp : lits.isEmpty = true
      · cases lits with
        | nil => simp [evalClause] at hsat
        | cons _ _ => simp at hemp
      · simp only [hemp]
        have hdb' : DbSat initTrie derivedDb (curChunk.set 5 r lits) σ := by
          refine ⟨hdb.1, hdb.2.1, fun r' cl hget ↦ ?_⟩
          rcases bitTrie_get_set_eq_some hget with ⟨_, rfl⟩ | h'
          · exact hsat
          · exact hdb.2.2 r' cl h'
        exact checkStepsChunk_sound rest (curChunk.set 5 r lits) (r + 1) hdb'
    · simp [hrup]

private lemma checkStepsChunks_sound {initTrie : BitTrie InitClauseSpec} {σ : Nat → Bool} :
    ∀ (chunks : List (List (List Nat × List Nat)))
      (derivedDb : BitTrie (BitTrie (List Nat))) (q : Nat),
      DbSat initTrie derivedDb .empty σ →
      checkStepsChunks initTrie derivedDb q chunks = true → False
  | [], _, _, _, h => by simp [checkStepsChunks_nil] at h
  | chunk :: chunks, derivedDb, q, hdb, h => by
    rw [checkStepsChunks_cons] at h
    have hch := checkStepsChunk_sound (q := q) chunk .empty 0 hdb
    cases hr : checkStepsChunk initTrie derivedDb .empty q 0 chunk with
    | refuted => exact hch.1 hr
    | fail => simp [hr] at h
    | cont chDb =>
      rw [hr] at h; dsimp only at h
      have hdb' : DbSat initTrie (derivedDb.set 6 q chDb) .empty σ := by
        refine ⟨hdb.1, fun q' ch hget r' cl hcl ↦ ?_, hdb.2.2⟩
        rcases bitTrie_get_set_eq_some hget with ⟨_, rfl⟩ | h'
        · exact hch.2 ch hr r' cl hcl
        · exact hdb.2.1 q' ch h' r' cl hcl
      exact checkStepsChunks_sound chunks (derivedDb.set 6 q chDb) (q + 1) hdb' h

/-! ### 3. Bit-Packed `Nat` to `Matrix (Fin 4) (Fin 4) (ZMod 2)` Bridge -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private def bitZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma bitZ2_xor (a b : Bool) : bitZ2 (xor a b) = bitZ2 a + bitZ2 b := by
  cases a <;> cases b <;> decide

private lemma bitZ2_and (a b : Bool) : bitZ2 (a && b) = bitZ2 a * bitZ2 b := by
  cases a <;> cases b <;> decide

private lemma testBit_eq_bitAt (n k : Nat) :
    n.testBit k = (bitAt n k == 1) := by
  rw [bitAt_def, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  have hm : (n >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases ((n >>> k) % 2) <;> decide

private def matOfNat (w : Nat) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ bitZ2 (w.testBit (4 * i.val + j.val))

private def vecOfNat (v : Nat) : Fin 4 → ZMod 2 :=
  fun j ↦ bitZ2 (v.testBit j.val)

private lemma matOfNat_eq_matOfUInt16 (w : UInt16) :
    matOfNat w.toNat = matOfUInt16 w := by
  ext i j
  simp only [matOfNat, Matrix.of_apply, matOfUInt16_apply, bitZ2, testBit_eq_bitAt, bitAt_def]
  by_cases h : (w.toNat >>> (4 * i.val + j.val)) &&& 1 = 1 <;> simp [h]

private lemma matOfNat_xor (a b : Nat) :
    matOfNat (a ^^^ b) = matOfNat a + matOfNat b := by
  ext i j; simp [matOfNat, Nat.testBit_xor, bitZ2_xor]

private lemma vecOfNat_xor (a b : Nat) :
    vecOfNat (a ^^^ b) = vecOfNat a + vecOfNat b := by
  ext j; simp [vecOfNat, Nat.testBit_xor, bitZ2_xor]

private lemma vecOfNat_eq_zero_iff {v : Nat} (hv : v < 16) :
    vecOfNat v = 0 ↔ v = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < 4
    · have hj := congr_fun h ⟨k, hk⟩
      simp only [vecOfNat, Pi.zero_apply, bitZ2] at hj
      cases hb : v.testBit k
      · rfl
      · simp [hb] at hj
    · have hpow : 16 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (n := 2) (by omega) (show 4 ≤ k by omega)
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hpow)
  · rintro rfl; ext j; simp [vecOfNat, bitZ2]

private lemma vecOfNat_injective {u v : Nat} (hu : u < 16) (hv : v < 16)
    (h : vecOfNat u = vecOfNat v) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 4
  · have hj := congr_fun h ⟨k, hk⟩
    simp only [vecOfNat, bitZ2] at hj
    cases h1 : u.testBit k <;> cases h2 : v.testBit k <;> simp_all
  · have hpow : 16 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (n := 2) (by omega) (show 4 ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hpow)]

private lemma testBit_eq_div_mod (n k : Nat) :
    n.testBit k = ((n / 2 ^ k) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hm : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases ((n / 2 ^ k) % 2) <;> decide

private lemma testBit_row_mod (w : Nat) (r j : Fin 4) :
    ((w / 16 ^ r.val) % 16).testBit j.val = w.testBit (4 * r.val + j.val) := by
  have h16 : (16 : Nat) = 2 ^ 4 := by norm_num
  have hpow : 16 ^ r.val = 2 ^ (4 * r.val) := by rw [h16, ← pow_mul]
  rw [hpow, h16, Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and,
    Nat.testBit_div_two_pow, Nat.add_comm]

private lemma bitZ2_parity4 (x : Nat) :
    bitZ2 (parity4 x) = ∑ j : Fin 4, bitZ2 (x.testBit j.val) := by
  rw [Fin.sum_univ_four]
  simp only [parity4_def, bitZ2_xor, Fin.val_zero, Fin.val_one, Fin.val_two, testBit_eq_div_mod]
  norm_num; abel

private lemma traceInner_matOfNat (a b : Nat) :
    RankMetric.traceInner (matOfNat a) (matOfNat b) = bitZ2 (parity16 (a &&& b)) := by
  rw [RankMetric.traceInner_eq_sum]
  have hrow : ∀ r : Fin 4,
      (∑ j : Fin 4, matOfNat a r j * matOfNat b r j) =
        bitZ2 (parity4 ((a &&& b) / 16 ^ r.val)) := by
    intro r
    rw [bitZ2_parity4]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [matOfNat, Matrix.of_apply, ← bitZ2_and, ← Nat.testBit_and]
    congr 1
    have hpow : 16 ^ r.val = 2 ^ (4 * r.val) := by
      rw [show (16 : Nat) = 2 ^ 4 by norm_num, ← pow_mul]
    rw [hpow, Nat.testBit_div_two_pow, Nat.add_comm]
  simp_rw [hrow]
  rw [Fin.sum_univ_four]
  simp only [parity16_def, bitZ2_xor, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, Nat.div_one]
  norm_num; abel

private lemma mulVec_matOfNat (w v : Nat) :
    matOfNat w *ᵥ vecOfNat v = vecOfNat (mulVecNat w v) := by
  ext i
  have hrow : ∀ r : Fin 4, (matOfNat w *ᵥ vecOfNat v) r =
      bitZ2 (parity4 (((w / 16 ^ r.val) % 16) &&& v)) := by
    intro r
    rw [Matrix.mulVec, dotProduct, bitZ2_parity4]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [matOfNat, Matrix.of_apply, vecOfNat, ← bitZ2_and, Nat.testBit_and,
      testBit_row_mod]
  rw [hrow i]
  fin_cases i <;>
    simp only [vecOfNat, mulVecNat_def, testBit_eq_div_mod] <;>
    norm_num <;>
    cases parity4 ((w % 16) &&& v) <;>
    cases parity4 (((w / 16) % 16) &&& v) <;>
    cases parity4 (((w / 256) % 16) &&& v) <;>
    cases parity4 (((w / 4096) % 16) &&& v) <;> decide

private lemma vecOfNat_mulRowNat (r b : Nat) (j : Fin 4) :
    vecOfNat (mulRowNat r b) j = ∑ k : Fin 4, vecOfNat r k * matOfNat b k j := by
  have hrow : ∀ t : Fin 4,
      vecOfNat ((b / 16 ^ t.val) % 16) j = matOfNat b t j := fun t ↦ by
    simp only [vecOfNat, matOfNat, Matrix.of_apply, testBit_row_mod]
  have ht : ∀ (c : Bool) (u : Nat),
      vecOfNat (if c = true then u else 0) j = bitZ2 c * vecOfNat u j := by
    intro c u; cases c <;> simp [bitZ2, vecOfNat]
  rw [mulRowNat_def]
  simp only [vecOfNat_xor, Pi.add_apply, ht]
  rw [Fin.sum_univ_four]
  have h0 : vecOfNat (b % 16) j = matOfNat b 0 j := by simpa using hrow 0
  have h1 : vecOfNat ((b / 16) % 16) j = matOfNat b 1 j := by simpa using hrow 1
  have h2 : vecOfNat ((b / 256) % 16) j = matOfNat b 2 j := by
    simpa [show (16 : Nat) ^ 2 = 256 by norm_num] using hrow 2
  have h3 : vecOfNat ((b / 4096) % 16) j = matOfNat b 3 j := by
    simpa [show (16 : Nat) ^ 3 = 4096 by norm_num] using hrow 3
  rw [h0, h1, h2, h3]
  simp only [vecOfNat, testBit_eq_div_mod, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

private lemma mulRowNat_lt (r b : Nat) : mulRowNat r b < 16 := by
  rw [mulRowNat_def]
  have h0 : (if (r % 2 == 1) = true then b % 16 else 0) < 2 ^ 4 := by split <;> omega
  have h1 : (if ((r / 2) % 2 == 1) = true then (b / 16) % 16 else 0) < 2 ^ 4 := by split <;> omega
  have h2 : (if ((r / 4) % 2 == 1) = true then (b / 256) % 16 else 0) < 2 ^ 4 := by split <;> omega
  have h3 : (if ((r / 8) % 2 == 1) = true then (b / 4096) % 16 else 0) < 2 ^ 4 := by
    split <;> omega
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h0 h1) h2) h3

private lemma testBit_pack4 (x0 x1 x2 x3 : Nat) (h0 : x0 < 16) (h1 : x1 < 16)
    (h2 : x2 < 16) (i j : Fin 4) :
    (x0 + x1 * 16 + x2 * 256 + x3 * 4096).testBit (4 * i.val + j.val) =
      (match i with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3).testBit j.val := by
  rw [testBit_eq_div_mod, testBit_eq_div_mod]
  fin_cases i <;> fin_cases j <;> (dsimp; norm_num; omega)

private lemma mul_matOfNat (a b : Nat) :
    matOfNat a * matOfNat b = matOfNat (mulMatNat a b) := by
  ext i j
  rw [Matrix.mul_apply]
  have hlt0 := mulRowNat_lt (a % 16) b
  have hlt1 := mulRowNat_lt ((a / 16) % 16) b
  have hlt2 := mulRowNat_lt ((a / 256) % 16) b
  simp only [matOfNat, Matrix.of_apply, mulMatNat_def,
    testBit_pack4 _ _ _ _ hlt0 hlt1 hlt2 i j]
  have hrow : ∀ r : Fin 4,
      ∑ k : Fin 4, bitZ2 (a.testBit (4 * r.val + k.val)) *
          bitZ2 (b.testBit (4 * k.val + j.val)) =
        vecOfNat (mulRowNat ((a / 16 ^ r.val) % 16) b) j := by
    intro r
    rw [vecOfNat_mulRowNat]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [vecOfNat, matOfNat, Matrix.of_apply, testBit_row_mod]
  have hr := hrow i
  fin_cases i <;> simpa [vecOfNat] using hr

private lemma matOfNat_id : matOfNat 0x8421 = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma transpose_matOfNat (a : Nat) :
    (matOfNat a)ᵀ = matOfNat (transMatNat a) := by
  ext i j
  have hba : ∀ k, bitAt a k < 2 := fun k ↦ by
    rw [bitAt_def]; have := Nat.and_le_right (n := a >>> k) (m := 1); omega
  have hr0 : bitAt a 0 + bitAt a 4 * 2 + bitAt a 8 * 4 + bitAt a 12 * 8 < 16 := by
    have := hba 0; have := hba 4; have := hba 8; have := hba 12; omega
  have hr1 : bitAt a 1 + bitAt a 5 * 2 + bitAt a 9 * 4 + bitAt a 13 * 8 < 16 := by
    have := hba 1; have := hba 5; have := hba 9; have := hba 13; omega
  have hr2 : bitAt a 2 + bitAt a 6 * 2 + bitAt a 10 * 4 + bitAt a 14 * 8 < 16 := by
    have := hba 2; have := hba 6; have := hba 10; have := hba 14; omega
  simp only [Matrix.transpose_apply, matOfNat, Matrix.of_apply, transMatNat_def,
    testBit_pack4 _ _ _ _ hr0 hr1 hr2 i j]
  congr 1
  rw [testBit_eq_bitAt, testBit_eq_div_mod]
  fin_cases i <;> fin_cases j <;>
    (dsimp; norm_num;
     have := hba 0; have := hba 1; have := hba 2; have := hba 3;
     have := hba 4; have := hba 5; have := hba 6; have := hba 7;
     have := hba 8; have := hba 9; have := hba 10; have := hba 11;
     have := hba 12; have := hba 13; have := hba 14; have := hba 15;
     omega)

private lemma matOfNat_xorCombList :
    ∀ (bs : List Nat) (c : Nat),
      matOfNat (xorCombList bs c) =
        ∑ k : Fin bs.length, if c.testBit k.val then matOfNat (bs[k.val]) else 0
  | [], _ => by ext i j; simp [xorCombList_nil, matOfNat, bitZ2]
  | b :: bs, c => by
    have hsucc : (∑ k : Fin (b :: bs).length,
        if c.testBit k.val then matOfNat (b :: bs)[k.val] else 0) =
        (if c.testBit 0 then matOfNat b else 0) +
          ∑ k : Fin bs.length, if c.testBit (k.val + 1) then matOfNat bs[k.val] else 0 := by
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]; rfl
    rw [hsucc]
    simp only [xorCombList_cons, testBit_eq_div_mod, pow_zero, Nat.div_one]
    have htail := matOfNat_xorCombList bs (c / 2)
    have hsum : (∑ k : Fin bs.length,
        if ((c / 2 ^ (k.val + 1)) % 2 == 1) = true then matOfNat bs[k.val] else 0) =
        matOfNat (xorCombList bs (c / 2)) := by
      rw [htail]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [testBit_eq_div_mod, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hsum]
    by_cases h0 : (c % 2 == 1) = true <;> simp [h0, matOfNat_xor]

private lemma testBit_maskOfCoordsAux :
    ∀ (m c n k j : Nat), k < m → j < 4 →
      (maskOfCoordsAux m c n).testBit (4 * k + j) = (c.testBit k && n.testBit j)
  | 0, _, _, _, _, hk, _ => by omega
  | m + 1, c, n, 0, j, _, hj => by
    simp only [maskOfCoordsAux_succ, Nat.mul_zero, Nat.zero_add]
    have hlo : (if (c % 2 == 1) = true then n % 16 else 0) < 16 := by split <;> omega
    have hdiv : ∀ r < 4,
        ((maskOfCoordsAux m (c / 2) n * 16 +
          if (c % 2 == 1) = true then n % 16 else 0) / 2 ^ r) % 2 =
        ((if (c % 2 == 1) = true then n % 16 else 0) / 2 ^ r) % 2 := fun r hr ↦ by
      interval_cases r <;> (norm_num; omega)
    rw [testBit_eq_div_mod, hdiv j hj, testBit_eq_div_mod, testBit_eq_div_mod]
    simp only [pow_zero, Nat.div_one]
    by_cases hc : (c % 2 == 1) = true
    · simp only [hc, ↓reduceIte, Bool.true_and]
      interval_cases j <;> (congr 1; omega)
    · simp [hc]
  | m + 1, c, n, k + 1, j, hk, hj => by
    rw [maskOfCoordsAux_succ]
    have hlo : (if (c % 2 == 1) = true then n % 16 else 0) < 16 := by split <;> omega
    have hsh : (maskOfCoordsAux m (c / 2) n * 16 +
        if (c % 2 == 1) = true then n % 16 else 0) / 2 ^ (4 * (k + 1) + j) =
        maskOfCoordsAux m (c / 2) n / 2 ^ (4 * k + j) := by
      have hp : 2 ^ (4 * (k + 1) + j) = 16 * 2 ^ (4 * k + j) := by
        rw [show 4 * (k + 1) + j = 4 + (4 * k + j) by omega, pow_add]; norm_num
      rw [hp, ← Nat.div_div_eq_div_mul,
        show maskOfCoordsAux m (c / 2) n * 16 = 16 * maskOfCoordsAux m (c / 2) n by ring,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlo, add_zero]
    rw [testBit_eq_div_mod, hsh, ← testBit_eq_div_mod,
      testBit_maskOfCoordsAux m (c / 2) n k j (by omega) hj]
    congr 1
    rw [testBit_eq_div_mod, testBit_eq_div_mod, pow_succ', ← Nat.div_div_eq_div_mul]

/-! ### 4. Rank-`2` Nullspace, Row-Space Avoidance, and Plane Clauses -/

private lemma rank_ge_two_of_hasMinor2 {w r1 r2 c1 c2 : Nat}
    (h : hasMinor2 w r1 r2 c1 c2 = true) : 2 ≤ (matOfNat w).rank := by
  rw [hasMinor2_def] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hr1, hr2⟩, hc1⟩, hc2⟩, hdet⟩
  let M := matOfNat w
  let ir1 : Fin 4 := ⟨r1, hr1⟩
  let ir2 : Fin 4 := ⟨r2, hr2⟩
  let ic1 : Fin 4 := ⟨c1, hc1⟩
  let ic2 : Fin 4 := ⟨c2, hc2⟩
  let v1 : Fin 4 → ZMod 2 := M.mulVecLin (Pi.single ic1 1)
  let v2 : Fin 4 → ZMod 2 := M.mulVecLin (Pi.single ic2 1)
  have hv1 : ∀ i, v1 i = M i ic1 := fun i ↦ by simp [v1, Matrix.mulVec_single]
  have hv2 : ∀ i, v2 i = M i ic2 := fun i ↦ by simp [v2, Matrix.mulVec_single]
  have hdetZ : M ir1 ic1 * M ir2 ic2 + M ir1 ic2 * M ir2 ic1 = 1 := by
    have hbit : ∀ k, bitZ2 (w.testBit k) = (bitAt w k : ZMod 2) := fun k ↦ by
      rw [testBit_eq_bitAt]
      have hlt : bitAt w k < 2 := by
        rw [bitAt_def]; have := Nat.and_le_right (n := w >>> k) (m := 1); omega
      interval_cases (bitAt w k) <;> decide
    simp only [M, matOfNat, Matrix.of_apply, ir1, ir2, ic1, ic2, hbit]
    have hcast : ((bitAt w (4 * r1 + c1) * bitAt w (4 * r2 + c2) +
        bitAt w (4 * r1 + c2) * bitAt w (4 * r2 + c1) : Nat) : ZMod 2) = 1 := by
      rw [← Nat.mod_add_div (_ * _ + _ * _) 2, hdet]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    simpa [Nat.cast_add, Nat.cast_mul] using hcast
  have hli : LinearIndependent (ZMod 2) ![v1, v2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congr_fun hg ir1
    have h2 := congr_fun hg ir2
    simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hv1, hv2] at h1 h2
    have hg0 : g 0 = 0 := by
      calc g 0 = g 0 * (M ir1 ic1 * M ir2 ic2 + M ir1 ic2 * M ir2 ic1) := by rw [hdetZ, mul_one]
        _ = (g 0 * M ir1 ic1 + g 1 * M ir1 ic2) * M ir2 ic2 +
            (g 0 * M ir2 ic1 + g 1 * M ir2 ic2) * M ir1 ic2 := by
              ring_nf
              have h2 : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
              have := h2 (g 1 * M ir1 ic2 * M ir2 ic2)
              linear_combination -this
        _ = 0 := by rw [h1, h2]; simp
    have hg1 : g 1 = 0 := by
      calc g 1 = g 1 * (M ir1 ic1 * M ir2 ic2 + M ir1 ic2 * M ir2 ic1) := by rw [hdetZ, mul_one]
        _ = (g 0 * M ir1 ic1 + g 1 * M ir1 ic2) * M ir2 ic1 +
            (g 0 * M ir2 ic1 + g 1 * M ir2 ic2) * M ir1 ic1 := by
              ring_nf
              have h2 : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
              have := h2 (g 0 * M ir1 ic1 * M ir2 ic1)
              linear_combination -this
        _ = 0 := by rw [h1, h2]; simp
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hle : Submodule.span (ZMod 2) (Set.range ![v1, v2]) ≤ LinearMap.range M.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨Pi.single ic1 1, rfl⟩
    · exact ⟨Pi.single ic2 1, rfl⟩
  have hfin := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hfin
  exact hfin

private lemma linearIndependent_pair_zmod2 {u v : Fin 4 → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    LinearIndependent (ZMod 2) ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have h01 : g 0 = 0 ∧ g 1 = 0 := by
    rcases zmod2_cases (g 0) with h0 | h0 <;> rcases zmod2_cases (g 1) with h1 | h1
    · exact ⟨h0, h1⟩
    · rw [h0, h1, zero_smul, one_smul, zero_add] at hg; exact absurd hg hv
    · rw [h0, h1, one_smul, zero_smul, add_zero] at hg; exact absurd hg hu
    · rw [h0, h1, one_smul, one_smul] at hg
      have heq : u = v := by
        have h2 : v + v = 0 := by ext i; exact CharTwo.add_self_eq_zero (v i)
        calc u = u + (v + v) := by rw [h2, add_zero]
          _ = (u + v) + v := by rw [add_assoc]
          _ = v := by rw [hg, zero_add]
      exact absurd heq huv
  intro i; fin_cases i
  · exact h01.1
  · exact h01.2

private lemma rank_eq_two_and_avoid_dot {M : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    {n1 n2 : Fin 4 → ZMod 2} (hge : 2 ≤ M.rank)
    (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0) (hne : n1 ≠ n2)
    (hm1 : M *ᵥ n1 = 0) (hm2 : M *ᵥ n2 = 0) :
    M.rank = 2 ∧
      ∀ w : Fin 4 → ZMod 2, w ∉ rowSpace M → w ⬝ᵥ n1 = 1 ∨ w ⬝ᵥ n2 = 1 := by
  have hli := linearIndependent_pair_zmod2 hn1 hn2 hne
  have hker_le : Submodule.span (ZMod 2) (Set.range ![n1, n2]) ≤ LinearMap.ker M.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [LinearMap.mem_ker, hm1, hm2]
  have hker_ge : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
    have h := Submodule.finrank_mono hker_le
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at h
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hrank : M.rank = 2 := by
    change 2 ≤ Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) at hge
    change Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = 2
    omega
  refine ⟨hrank, fun w hw ↦ ?_⟩
  let N : Matrix (Fin 2) (Fin 4) (ZMod 2) := Matrix.of ![n1, n2]
  have hrow_le : rowSpace M ≤ LinearMap.ker N.mulVecLin := by
    rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext k
    fin_cases k
    · simpa [N, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct_comm] using congr_fun hm1 i
    · simpa [N, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct_comm] using congr_fun hm2 i
  have hrow_dim : Module.finrank (ZMod 2) (rowSpace M) = 2 := by
    have hrow_eq_range : rowSpace M = LinearMap.range Mᵀ.mulVecLin := by
      rw [rowSpace_def, Matrix.range_mulVecLin]; rfl
    rw [hrow_eq_range]; exact (Matrix.rank_transpose M).trans hrank
  have hN_ge : 2 ≤ Module.finrank (ZMod 2) (LinearMap.range Nᵀ.mulVecLin) := by
    have hsub : Submodule.span (ZMod 2) (Set.range ![n1, n2]) ≤ LinearMap.range Nᵀ.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j; fin_cases i <;> simp [N]
    have h := Submodule.finrank_mono hsub
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at h
  have hN_rank : 2 ≤ Module.finrank (ZMod 2) (LinearMap.range N.mulVecLin) :=
    hN_ge.trans_eq (Matrix.rank_transpose N)
  have hN_rn := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hN_rn
  have heq : rowSpace M = LinearMap.ker N.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hrow_le (by omega)
  have hnotker : w ∉ LinearMap.ker N.mulVecLin := heq ▸ hw
  rw [LinearMap.mem_ker] at hnotker
  by_contra hneither
  push Not at hneither
  apply hnotker
  ext k
  have h0 : w ⬝ᵥ n1 = 0 := by
    rcases zmod2_cases (w ⬝ᵥ n1) with h | h
    · exact h
    · exact absurd h hneither.1
  have h1 : w ⬝ᵥ n2 = 0 := by
    rcases zmod2_cases (w ⬝ᵥ n2) with h | h
    · exact h
    · exact absurd h hneither.2
  fin_cases k
  · simpa [N, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct_comm] using h0
  · simpa [N, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct_comm] using h1

private lemma plane_clauses_of_avoid (a b c d : ZMod 2)
    (h1 : a = 1 ∨ b = 1) (h2 : c = 1 ∨ d = 1) (h3 : a + c = 1 ∨ b + d = 1) :
    (a = 1 ∨ b = 1) ∧ (a = 1 ∨ a + b = 1) ∧ (b = 1 ∨ a + b = 1) ∧
    (c = 1 ∨ d = 1) ∧ (c = 1 ∨ c + d = 1) ∧ (d = 1 ∨ c + d = 1) ∧
    (a + c = 1 ∨ b + d = 1) ∧ (a + c = 1 ∨ (a + c) + (b + d) = 1) ∧
    (b + d = 1 ∨ (a + c) + (b + d) = 1) ∧
    (a = 1 ∨ c = 1) ∧ (a = 1 ∨ a + c = 1) ∧ (c = 1 ∨ a + c = 1) ∧
    (b = 1 ∨ d = 1) ∧ (b = 1 ∨ b + d = 1) ∧ (d = 1 ∨ b + d = 1) ∧
    (a + b = 1 ∨ c + d = 1) ∧ (a + b = 1 ∨ (a + c) + (b + d) = 1) ∧
    (c + d = 1 ∨ (a + c) + (b + d) = 1) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;>
    revert h1 h2 h3 <;> decide

/-! ### 5. Symmetry-Breaking Reductions (`GL(2, 2)` Stabilizer & Gauge Shift) -/

private lemma mul_eq_one_comm_mat {A B : Matrix (Fin 4) (Fin 4) (ZMod 2)} (h : A * B = 1) :
    B * A = 1 := by
  have hdet : IsUnit A.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨B.det, this⟩
  have hB : B = A⁻¹ := by
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul _ hdet]

private lemma vecMul_mem_rowSpace (v : Fin 4 → ZMod 2) (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    v ᵥ* M ∈ rowSpace M := by
  rw [rowSpace_def]
  have hsum : v ᵥ* M = ∑ i : Fin 4, v i • M i := by ext j; simp [Matrix.vecMul, dotProduct]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma mem_rowSpace_iff_exists_vecMul {w : Fin 4 → ZMod 2}
    {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} :
    w ∈ rowSpace M ↔ ∃ v : Fin 4 → ZMod 2, v ᵥ* M = w := by
  constructor
  · intro hw
    rw [rowSpace_def] at hw
    change w ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin 4 ↦ M i) at hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨v, rfl⟩
    exact ⟨v, by ext j; simp [Matrix.vecMul, dotProduct]⟩
  · rintro ⟨v, rfl⟩; exact vecMul_mem_rowSpace v M

private lemma gauge_shift_lift {K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    (R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2))
    (hAvoid : ∀ M : K, M.1.rank = 2 → R M ∉ rowSpace M.1)
    {M0 : K} {M0inv : Matrix (Fin 4) (Fin 4) (ZMod 2)} (hinv : M0.1 * M0inv = 1) :
    ∃ R' : K →ₗ[ZMod 2] (Fin 4 → ZMod 2),
      (∀ M : K, M.1.rank = 2 → R' M ∉ rowSpace M.1) ∧
      R' M0 = 0 ∧
      (∀ (M : K) (n : Fin 4 → ZMod 2), M.1 *ᵥ n = 0 → R' M ⬝ᵥ n = R M ⬝ᵥ n) := by
  have hinvL : M0inv * M0.1 = 1 := mul_eq_one_comm_mat hinv
  let v : Fin 4 → ZMod 2 := R M0 ᵥ* M0inv
  let R' : K →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun M ↦ R M + v ᵥ* M.1
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.vecMul_add]; abel
      map_smul' := fun c M ↦ by simp [Matrix.vecMul_smul, smul_add] }
  refine ⟨R', ?_, ?_, ?_⟩
  · intro M hrank hmem
    have hsub : R M = (R M + v ᵥ* M.1) - v ᵥ* M.1 := by abel
    apply hAvoid M hrank
    rw [hsub]
    exact (rowSpace M.1).sub_mem hmem (vecMul_mem_rowSpace v M.1)
  · change R M0 + (R M0 ᵥ* M0inv) ᵥ* M0.1 = 0
    rw [Matrix.vecMul_vecMul, hinvL, Matrix.vecMul_one]
    ext j; exact CharTwo.add_self_eq_zero _
  · intro M n hMn
    change (R M + v ᵥ* M.1) ⬝ᵥ n = R M ⬝ᵥ n
    rw [add_dotProduct, ← Matrix.dotProduct_mulVec, hMn, dotProduct_zero, add_zero]

private lemma traceInner_lr (A M B G : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    RankMetric.traceInner (A * M * B) G = RankMetric.traceInner M (Aᵀ * G * Bᵀ) := by
  rw [RankMetric.traceInner_def, RankMetric.traceInner_def]
  calc ((A * M * B) * Gᵀ).trace
      = (A * (M * B * Gᵀ)).trace := by simp [Matrix.mul_assoc]
    _ = ((M * B * Gᵀ) * A).trace := Matrix.trace_mul_comm A _
    _ = (M * (B * Gᵀ * A)).trace := by simp [Matrix.mul_assoc]
    _ = (M * (Aᵀ * G * Bᵀ)ᵀ).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma stabilizer_lift {K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    (R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2))
    (hAvoid : ∀ M : K, M.1.rank = 2 → R M ∉ rowSpace M.1)
    {A Ainv B Binv : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hA : A * Ainv = 1) (hB : B * Binv = 1)
    (hK : ∀ M : K, A * M.1 * B ∈ K) :
    ∃ R' : K →ₗ[ZMod 2] (Fin 4 → ZMod 2),
      (∀ M : K, M.1.rank = 2 → R' M ∉ rowSpace M.1) ∧
      (∀ (M : K) (n : Fin 4 → ZMod 2),
        R' M ⬝ᵥ n = R ⟨A * M.1 * B, hK M⟩ ⬝ᵥ (Binv *ᵥ n)) := by
  have hAL : Ainv * A = 1 := mul_eq_one_comm_mat hA
  have hBL : Binv * B = 1 := mul_eq_one_comm_mat hB
  let R' : K →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun M ↦ R ⟨A * M.1 * B, hK M⟩ ᵥ* Binv
      map_add' := fun M₁ M₂ ↦ by
        have h : (⟨A * (M₁.1 + M₂.1) * B, hK (M₁ + M₂)⟩ : K) =
            ⟨A * M₁.1 * B, hK M₁⟩ + ⟨A * M₂.1 * B, hK M₂⟩ := by
          ext; simp [Matrix.mul_add, Matrix.add_mul]
        change R ⟨A * (M₁.1 + M₂.1) * B, _⟩ ᵥ* Binv = _
        rw [h, map_add, Matrix.add_vecMul]
      map_smul' := fun c M ↦ by
        have h : (⟨A * (c • M.1) * B, hK (c • M)⟩ : K) = c • ⟨A * M.1 * B, hK M⟩ := by
          ext; simp
        change R ⟨A * (c • M.1) * B, _⟩ ᵥ* Binv = _
        rw [h, map_smul, Matrix.smul_vecMul]; rfl }
  refine ⟨R', ?_, ?_⟩
  · intro M hrank hmem
    rcases mem_rowSpace_iff_exists_vecMul.mp hmem with ⟨u, hu⟩
    have hRmem : R ⟨A * M.1 * B, hK M⟩ ∈ rowSpace (A * M.1 * B) := by
      rw [mem_rowSpace_iff_exists_vecMul]
      refine ⟨u ᵥ* Ainv, ?_⟩
      calc (u ᵥ* Ainv) ᵥ* (A * M.1 * B)
          = u ᵥ* (Ainv * (A * M.1 * B)) := Matrix.vecMul_vecMul _ _ _
        _ = u ᵥ* ((Ainv * A) * (M.1 * B)) := by simp [Matrix.mul_assoc]
        _ = (u ᵥ* M.1) ᵥ* B := by rw [hAL, Matrix.one_mul, ← Matrix.vecMul_vecMul]
        _ = R' M ᵥ* B := by rw [hu]
        _ = (R ⟨A * M.1 * B, hK M⟩ ᵥ* Binv) ᵥ* B := rfl
        _ = R ⟨A * M.1 * B, hK M⟩ := by rw [Matrix.vecMul_vecMul, hBL, Matrix.vecMul_one]
    have hrank' : (A * M.1 * B).rank = 2 := by
      have hAdet : IsUnit A.det := by
        have := congrArg Matrix.det hA; rw [Matrix.det_mul, Matrix.det_one] at this
        exact isUnit_iff_exists_inv.mpr ⟨Ainv.det, this⟩
      have hBdet : IsUnit B.det := by
        have := congrArg Matrix.det hB; rw [Matrix.det_mul, Matrix.det_one] at this
        exact isUnit_iff_exists_inv.mpr ⟨Binv.det, this⟩
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hBdet,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hAdet, hrank]
    exact hAvoid ⟨A * M.1 * B, hK M⟩ hrank' hRmem
  · intro M n
    exact (Matrix.dotProduct_mulVec (R ⟨A * M.1 * B, hK M⟩) Binv n).symm

/-! ### 6. Soundness of `checkOrbitCert` and Proof of Proposition 5 -/

private lemma mem_fieldKernel_iff_gens {a b : UInt16} {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} :
    M ∈ fieldKernel a b ↔
      ∀ g ∈ spreadFieldBasisNat ++ [a.toNat, b.toNat],
        RankMetric.traceInner M (matOfNat g) = 0 := by
  rw [mem_fieldKernel_iff, mrdField_def, RankMetric.mem_delsarteDual_iff, spreadField_def]
  have hsb : ∀ i : Fin 4, matOfUInt16 (spreadFieldBasis i) =
      matOfNat (spreadFieldBasis i).toNat := fun i ↦ (matOfNat_eq_matOfUInt16 _).symm
  constructor
  · intro ⟨hmrd, ha, hb⟩ g hg
    simp only [spreadFieldBasisNat_def, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with (rfl | rfl | rfl | rfl) | (rfl | rfl)
    · rw [RankMetric.traceInner_comm, show matOfNat 0x829f = matOfUInt16 (spreadFieldBasis 0) by
        simpa [spreadFieldBasis_apply] using matOfNat_eq_matOfUInt16 0x829f]
      exact hmrd _ (Submodule.subset_span ⟨0, rfl⟩)
    · rw [RankMetric.traceInner_comm, show matOfNat 0x41de = matOfUInt16 (spreadFieldBasis 1) by
        simpa [spreadFieldBasis_apply] using matOfNat_eq_matOfUInt16 0x41de]
      exact hmrd _ (Submodule.subset_span ⟨1, rfl⟩)
    · rw [RankMetric.traceInner_comm, show matOfNat 0x29f7 = matOfUInt16 (spreadFieldBasis 2) by
        simpa [spreadFieldBasis_apply] using matOfNat_eq_matOfUInt16 0x29f7]
      exact hmrd _ (Submodule.subset_span ⟨2, rfl⟩)
    · rw [RankMetric.traceInner_comm, show matOfNat 0x1dea = matOfUInt16 (spreadFieldBasis 3) by
        simpa [spreadFieldBasis_apply] using matOfNat_eq_matOfUInt16 0x1dea]
      exact hmrd _ (Submodule.subset_span ⟨3, rfl⟩)
    · rwa [matOfNat_eq_matOfUInt16]
    · rwa [matOfNat_eq_matOfUInt16]
  · intro hgens
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      induction hX using Submodule.span_induction with
      | mem Y hY =>
        rcases hY with ⟨i, rfl⟩
        dsimp only
        rw [RankMetric.traceInner_comm, hsb i]
        fin_cases i <;>
          exact hgens _ (by simp [spreadFieldBasis_apply, spreadFieldBasisNat_def])
      | zero => simp [RankMetric.traceInner_eq_sum]
      | add X₁ X₂ _ _ h₁ h₂ =>
        simp only [RankMetric.traceInner_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        rw [← RankMetric.traceInner_eq_sum, ← RankMetric.traceInner_eq_sum, h₁, h₂, add_zero]
      | smul c X₁ _ h₁ =>
        simp only [RankMetric.traceInner_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum]
        rw [← RankMetric.traceInner_eq_sum, h₁, mul_zero]
    · rw [← matOfNat_eq_matOfUInt16]; exact hgens a.toNat (by simp [spreadFieldBasisNat_def])
    · rw [← matOfNat_eq_matOfUInt16]; exact hgens b.toNat (by simp [spreadFieldBasisNat_def])

private lemma traceInner_xorCombList_zero {M : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    {gens : List Nat} (hM : ∀ g ∈ gens, RankMetric.traceInner M (matOfNat g) = 0) (c : Nat) :
    RankMetric.traceInner M (matOfNat (xorCombList gens c)) = 0 := by
  rw [matOfNat_xorCombList]
  have hsum : ∀ (S : Finset (Fin gens.length))
      (f : Fin gens.length → Matrix (Fin 4) (Fin 4) (ZMod 2)),
      (∀ k ∈ S, RankMetric.traceInner M (f k) = 0) →
      RankMetric.traceInner M (∑ k ∈ S, f k) = 0 := by
    intro S f hf
    induction S using Finset.cons_induction with
    | empty => simp [RankMetric.traceInner_eq_sum]
    | cons k s hks ih =>
      rw [Finset.sum_cons, RankMetric.traceInner_comm, RankMetric.traceInner_eq_sum]
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      rw [← RankMetric.traceInner_eq_sum, ← RankMetric.traceInner_eq_sum,
        RankMetric.traceInner_comm (f k), RankMetric.traceInner_comm (∑ x ∈ s, f x)]
      rw [hf k (Finset.mem_cons_self _ _),
        ih (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)), add_zero]
  refine hsum Finset.univ _ fun k _ ↦ ?_
  split
  · exact hM gens[k.val] (List.getElem_mem k.isLt)
  · simp [RankMetric.traceInner_eq_sum]

private lemma checkAnnPreserved_sound {gens : List Nat} {matAt matBt : Nat} :
    ∀ {gs cs : List Nat},
      checkAnnPreserved gens matAt matBt gs cs = true →
      ∀ g ∈ gs, ∃ c, mulMatNat (mulMatNat matAt g) matBt = xorCombList gens c
  | [], [], _, g, hg => by simp at hg
  | [], _ :: _, h, _, _ => by simp [checkAnnPreserved_nil_cons] at h
  | _ :: _, [], h, _, _ => by simp [checkAnnPreserved_cons_nil] at h
  | g0 :: gs, c0 :: cs, h, g, hg => by
    simp only [checkAnnPreserved_cons_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨c0, h.1.2⟩
    · exact checkAnnPreserved_sound h.2 g hg'

private def evalMask (m : Nat) (x : Fin 40 → ZMod 2) : ZMod 2 :=
  ∑ i : Fin 40, if m.testBit i.val then x i else 0

private lemma evalMask_xor (m1 m2 : Nat) (x : Fin 40 → ZMod 2) :
    evalMask (m1 ^^^ m2) x = evalMask m1 x + evalMask m2 x := by
  simp only [evalMask, ← Finset.sum_add_distrib, Nat.testBit_xor]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases m1.testBit i.val <;> cases m2.testBit i.val <;>
    simp only [Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  exact (CharTwo.add_self_eq_zero (x i)).symm

private def coordsToKernel {a b : UInt16} {basis : List Nat}
    (hB : ∀ g ∈ basis, matOfNat g ∈ fieldKernel a b) (c : Nat) : fieldKernel a b :=
  ⟨matOfNat (xorCombList basis c), by
    rw [matOfNat_xorCombList]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    split
    · exact hB basis[k.val] (List.getElem_mem k.isLt)
    · exact (fieldKernel a b).zero_mem⟩

private lemma coordsToKernel_xor {a b : UInt16} {basis : List Nat}
    (hB : ∀ g ∈ basis, matOfNat g ∈ fieldKernel a b) (c1 c2 : Nat) :
    coordsToKernel hB (c1 ^^^ c2) = coordsToKernel hB c1 + coordsToKernel hB c2 := by
  ext i j
  change matOfNat (xorCombList basis (c1 ^^^ c2)) i j =
    (matOfNat (xorCombList basis c1) + matOfNat (xorCombList basis c2)) i j
  rw [matOfNat_xorCombList, matOfNat_xorCombList, matOfNat_xorCombList, ← Finset.sum_add_distrib]
  simp only [Matrix.sum_apply, Matrix.add_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.testBit_xor]
  cases c1.testBit k.val <;> cases c2.testBit k.val <;>
    simp only [Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Matrix.zero_apply, add_zero, zero_add]
  exact (CharTwo.add_self_eq_zero _).symm

private lemma evalMask_maskOfCoords {a b : UInt16} {basis : List Nat}
    (hlen : basis.length = 10)
    (hB : ∀ g ∈ basis, matOfNat g ∈ fieldKernel a b)
    (R : fieldKernel a b →ₗ[ZMod 2] (Fin 4 → ZMod 2))
    (c n : Nat) :
    evalMask (maskOfCoords c n)
      (fun i : Fin 40 ↦
        R ⟨matOfNat (basis.get ⟨i.val / 4, by omega⟩),
            hB _ (List.get_mem _ _)⟩ ⟨i.val % 4, by omega⟩) =
      R (coordsToKernel hB c) ⬝ᵥ vecOfNat n := by
  let xR : Fin 40 → ZMod 2 := fun i ↦
    R ⟨matOfNat (basis.get ⟨i.val / 4, by omega⟩),
        hB _ (List.get_mem _ _)⟩ ⟨i.val % 4, by omega⟩
  have hM : coordsToKernel hB c =
      ∑ k : Fin 10, if c.testBit k.val then
        ⟨matOfNat (basis.get ⟨k.val, by omega⟩), hB _ (List.get_mem _ _)⟩ else 0 := by
    apply Subtype.ext
    change matOfNat (xorCombList basis c) = _
    rw [matOfNat_xorCombList]
    simp only [Submodule.coe_sum]
    refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun k _ ↦ ?_)
    split <;> simp [List.get_eq_getElem]
  rw [hM, map_sum, sum_dotProduct]
  unfold evalMask
  have hbij : (∑ i : Fin 40, if (maskOfCoords c n).testBit i.val then xR i else 0) =
      ∑ p : Fin 10 × Fin 4,
        if (maskOfCoords c n).testBit (4 * p.1.val + p.2.val) then
          xR ⟨4 * p.1.val + p.2.val, by omega⟩ else 0 := by
    refine Finset.sum_bij (fun i _ ↦ (⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ by
        have h1 : i₁.val / 4 = i₂.val / 4 := congrArg (fun p : Fin 10 × Fin 4 ↦ p.1.val) h
        have h2 : i₁.val % 4 = i₂.val % 4 := congrArg (fun p : Fin 10 × Fin 4 ↦ p.2.val) h
        exact Fin.ext (by omega))
      (fun p _ ↦ ⟨⟨4 * p.1.val + p.2.val, by omega⟩, Finset.mem_univ _,
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩)
      (fun i _ ↦ by
        have h4 : 4 * (i.val / 4) + i.val % 4 = i.val := by omega
        simp [h4])
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbit : ∀ j : Fin 4,
      (maskOfCoords c n).testBit (4 * k.val + j.val) = (c.testBit k.val && n.testBit j.val) :=
    fun j ↦ testBit_maskOfCoordsAux 10 c n k.val j.val k.isLt j.isLt
  have hx : ∀ j : Fin 4,
      xR ⟨4 * k.val + j.val, by omega⟩ =
        R ⟨matOfNat (basis.get ⟨k.val, by omega⟩), hB _ (List.get_mem _ _)⟩ j := by
    intro j
    have hd : (4 * k.val + j.val) / 4 = k.val := by omega
    have hm : (4 * k.val + j.val) % 4 = j.val := by omega
    simp only [xR, hd, hm, Fin.eta]
  simp only [hbit, hx]
  cases hc : c.testBit k.val
  · simp
  · simp only [Bool.true_and, ↓reduceIte, dotProduct, vecOfNat, bitZ2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases n.testBit j.val <;> simp

private lemma pickNonzero2_mat {w1 w2 k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    matOfNat (pickNonzero2 w1 w2 k) =
      (if k.testBit 0 then matOfNat w1 else 0) + (if k.testBit 1 then matOfNat w2 else 0) := by
  interval_cases k
  · change matOfNat w1 = (if true then matOfNat w1 else 0) + (if false then matOfNat w2 else 0)
    simp
  · change matOfNat w2 = (if false then matOfNat w1 else 0) + (if true then matOfNat w2 else 0)
    simp
  · change matOfNat (w1 ^^^ w2) =
      (if true then matOfNat w1 else 0) + (if true then matOfNat w2 else 0)
    simp [matOfNat_xor]

private lemma pickNonzero2_vec {n1 n2 k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    vecOfNat (pickNonzero2 n1 n2 k) =
      (if k.testBit 0 then vecOfNat n1 else 0) + (if k.testBit 1 then vecOfNat n2 else 0) := by
  interval_cases k
  · change vecOfNat n1 = (if true then vecOfNat n1 else 0) + (if false then vecOfNat n2 else 0)
    simp
  · change vecOfNat n2 = (if false then vecOfNat n1 else 0) + (if true then vecOfNat n2 else 0)
    simp
  · change vecOfNat (n1 ^^^ n2) =
      (if true then vecOfNat n1 else 0) + (if true then vecOfNat n2 else 0)
    simp [vecOfNat_xor]

private lemma gl2_action_eq_id {a b c d : ZMod 2} {cm1 cm2 cn1 cn2 gl2 : Nat}
    (hcm1 : 1 ≤ cm1 ∧ cm1 ≤ 3) (hcm2 : 1 ≤ cm2 ∧ cm2 ≤ 3)
    (hcn1 : 1 ≤ cn1 ∧ cn1 ≤ 3) (hcn2 : 1 ≤ cn2 ∧ cn2 ≤ 3)
    (hgl : gl2 = a.val + b.val * 2 + c.val * 4 + d.val * 8)
    (hmul : mul2Nat
      (mul2Nat (bitAt cm1 0 + bitAt cm1 1 * 2 + bitAt cm2 0 * 4 + bitAt cm2 1 * 8) gl2)
      (bitAt cn1 0 + bitAt cn2 0 * 2 + bitAt cn1 1 * 4 + bitAt cn2 1 * 8) = 9) :
    let f : Nat → Nat → ZMod 2 := fun cm cn ↦
      (if cm.testBit 0 then
        (if cn.testBit 0 then a else 0) + (if cn.testBit 1 then b else 0) else 0) +
      (if cm.testBit 1 then
        (if cn.testBit 0 then c else 0) + (if cn.testBit 1 then d else 0) else 0)
    f cm1 cn1 = 1 ∧ f cm1 cn2 = 0 ∧ f cm2 cn1 = 0 ∧ f cm2 cn2 = 1 := by
  rcases hcm1 with ⟨hcm1l, hcm1u⟩; rcases hcm2 with ⟨hcm2l, hcm2u⟩
  rcases hcn1 with ⟨hcn1l, hcn1u⟩; rcases hcn2 with ⟨hcn2l, hcn2u⟩
  subst hgl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;>
    interval_cases cm1 <;> interval_cases cm2 <;>
    interval_cases cn1 <;> interval_cases cn2 <;>
    revert hmul <;> decide

private lemma gl2_code_mem_list {a b c d : ZMod 2}
    (h1 : a = 1 ∨ b = 1) (h2 : c = 1 ∨ d = 1) (h3 : a + c = 1 ∨ b + d = 1) :
    a.val + b.val * 2 + c.val * 4 + d.val * 8 ∈ [9, 6, 11, 13, 7, 14] := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;>
    revert h1 h2 h3 <;> decide

private lemma no_lift_of_checkOrbitCert (cert : OrbitCert)
    (hok : checkOrbitCert cert = true) :
    ¬ ∃ R : fieldKernel (UInt16.ofNat cert.a) (UInt16.ofNat cert.b) →ₗ[ZMod 2] (Fin 4 → ZMod 2),
      ∀ M : fieldKernel (UInt16.ofNat cert.a) (UInt16.ofNat cert.b),
        M.1.rank = 2 → R M ∉ rowSpace M.1 := by
  rintro ⟨R0, hAvoid0⟩
  rw [checkOrbitCert_def] at hok; dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨ha_lt, hb_lt⟩, hbasis⟩, _⟩, _⟩, hm0_inv⟩, hplanes_all⟩, hrest⟩
  cases hbp : cert.planes.get cert.bestPlane with
  | none => simp [hbp] at hrest
  | some bp =>
    rw [hbp] at hrest; dsimp only at hrest
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    rcases hrest with ⟨⟨⟨hstab_gl2, hstab_all⟩, hinit_all⟩, hsteps_ok⟩
    let aU : UInt16 := UInt16.ofNat cert.a
    let bU : UInt16 := UInt16.ofNat cert.b
    have haU : aU.toNat = cert.a := Nat.mod_eq_of_lt ha_lt
    have hbU : bU.toNat = cert.b := Nat.mod_eq_of_lt hb_lt
    let gens := spreadFieldBasisNat ++ [cert.a, cert.b]
    simp only [checkBasis_def, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hbasis
    rcases hbasis with ⟨hblen, hball⟩
    have hB : ∀ w ∈ cert.basis, matOfNat w ∈ fieldKernel aU bU := by
      intro w hw
      have hwg := hball w hw
      simp only [decide_eq_true_eq, Bool.not_eq_true'] at hwg
      rw [mem_fieldKernel_iff_gens, haU, hbU]
      intro g hg; rw [traceInner_matOfNat, hwg.2 g hg]; rfl
    have hPlaneSound : ∀ (p : PlaneCert), checkPlane cert.basis p = true →
        ∀ (R : fieldKernel aU bU →ₗ[ZMod 2] (Fin 4 → ZMod 2)),
          (∀ M : fieldKernel aU bU, M.1.rank = 2 → R M ∉ rowSpace M.1) →
          let M1 := coordsToKernel hB p.c1; let M2 := coordsToKernel hB p.c2
          let n1 := vecOfNat p.n1; let n2 := vecOfNat p.n2
          M1.1 *ᵥ n1 = 0 ∧ M1.1 *ᵥ n2 = 0 ∧ M2.1 *ᵥ n1 = 0 ∧ M2.1 *ᵥ n2 = 0 ∧
          (R M1 ⬝ᵥ n1 = 1 ∨ R M1 ⬝ᵥ n2 = 1) ∧
          (R M2 ⬝ᵥ n1 = 1 ∨ R M2 ⬝ᵥ n2 = 1) ∧
          (R (M1 + M2) ⬝ᵥ n1 = 1 ∨ R (M1 + M2) ⬝ᵥ n2 = 1) := by
      intro p hp R hAv
      rw [checkPlane_def] at hp; dsimp only at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hp
      rcases hp with ⟨⟨⟨⟨⟨⟨⟨hn1pos, hn1lt⟩, hn2pos⟩, hn2lt⟩, hn12⟩, _⟩, _⟩,
        ⟨⟨⟨⟨⟨⟨h11, h12⟩, h21⟩, h22⟩, hm1⟩, hm2⟩, hm3⟩⟩
      have hn1z : vecOfNat p.n1 ≠ 0 := fun h ↦ by have := (vecOfNat_eq_zero_iff hn1lt).mp h; omega
      have hn2z : vecOfNat p.n2 ≠ 0 := fun h ↦ by have := (vecOfNat_eq_zero_iff hn2lt).mp h; omega
      have hn12v : vecOfNat p.n1 ≠ vecOfNat p.n2 := fun h ↦
        hn12 (vecOfNat_injective hn1lt hn2lt h)
      have hmul0 : ∀ c n, mulVecNat (xorCombList cert.basis c) n = 0 →
          (coordsToKernel hB c).1 *ᵥ vecOfNat n = 0 := fun c n h ↦ by
        change matOfNat (xorCombList cert.basis c) *ᵥ vecOfNat n = 0
        rw [mulVec_matOfNat, h]; exact (vecOfNat_eq_zero_iff (by omega)).mpr rfl
      have hv11 := hmul0 p.c1 p.n1 h11; have hv12 := hmul0 p.c1 p.n2 h12
      have hv21 := hmul0 p.c2 p.n1 h21; have hv22 := hmul0 p.c2 p.n2 h22
      have hv31 : (coordsToKernel hB p.c1 + coordsToKernel hB p.c2).1 *ᵥ vecOfNat p.n1 = 0 := by
        simp [Matrix.add_mulVec, hv11, hv21]
      have hv32 : (coordsToKernel hB p.c1 + coordsToKernel hB p.c2).1 *ᵥ vecOfNat p.n2 = 0 := by
        simp [Matrix.add_mulVec, hv12, hv22]
      have hge1 : 2 ≤ (coordsToKernel hB p.c1).1.rank := rank_ge_two_of_hasMinor2 hm1
      have hge2 : 2 ≤ (coordsToKernel hB p.c2).1.rank := rank_ge_two_of_hasMinor2 hm2
      have hge3 : 2 ≤ (coordsToKernel hB p.c1 + coordsToKernel hB p.c2).1.rank := by
        have h3eq : (coordsToKernel hB p.c1 + coordsToKernel hB p.c2).1 =
            matOfNat (xorCombList cert.basis p.c1 ^^^ xorCombList cert.basis p.c2) := by
          rw [matOfNat_xor]; rfl
        rw [h3eq]; exact rank_ge_two_of_hasMinor2 hm3
      have hr1 := rank_eq_two_and_avoid_dot hge1 hn1z hn2z hn12v hv11 hv12
      have hr2 := rank_eq_two_and_avoid_dot hge2 hn1z hn2z hn12v hv21 hv22
      have hr3 := rank_eq_two_and_avoid_dot hge3 hn1z hn2z hn12v hv31 hv32
      exact ⟨hv11, hv12, hv21, hv22,
        hr1.2 _ (hAv _ hr1.1), hr2.2 _ (hAv _ hr2.1), hr3.2 _ (hAv _ hr3.1)⟩
    have hbp_ok : checkPlane cert.basis bp = true := bitTrie_all_get hplanes_all hbp
    have hbp0 := hPlaneSound bp hbp_ok R0 hAvoid0
    let M1bp := coordsToKernel hB bp.c1; let M2bp := coordsToKernel hB bp.c2
    let n1bp := vecOfNat bp.n1; let n2bp := vecOfNat bp.n2
    let a0 := R0 M1bp ⬝ᵥ n1bp; let b0 := R0 M1bp ⬝ᵥ n2bp
    let c0 := R0 M2bp ⬝ᵥ n1bp; let d0 := R0 M2bp ⬝ᵥ n2bp
    have hgl_mem : a0.val + b0.val * 2 + c0.val * 4 + d0.val * 8 ∈ cert.stab.map (·.gl2) := by
      rw [hstab_gl2]
      exact gl2_code_mem_list hbp0.2.2.2.2.1 hbp0.2.2.2.2.2.1
        (by simpa [a0, b0, c0, d0, map_add, add_dotProduct] using hbp0.2.2.2.2.2.2)
    rcases List.mem_map.mp hgl_mem with ⟨s, hs_mem, hs_gl2⟩
    have hs_ok : checkStab gens (xorCombList cert.basis bp.c1) (xorCombList cert.basis bp.c2)
        bp.n1 bp.n2 s = true := List.all_eq_true.mp hstab_all s hs_mem
    rw [checkStab_def] at hs_ok; dsimp only at hs_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs_ok
    rcases hs_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hAinv⟩, hBinv⟩, hann⟩,
      hcm1l⟩, hcm1u⟩, hcm2l⟩, hcm2u⟩, hcn1l⟩, hcn1u⟩, hcn2l⟩, hcn2u⟩,
      hAm1⟩, hAm2⟩, hBn1⟩, hBn2⟩, hmul2⟩
    have hAmat : matOfNat s.matA * matOfNat s.matAinv = 1 := by
      rw [mul_matOfNat, hAinv, matOfNat_id]
    have hBmat : matOfNat s.matB * matOfNat s.matBinv = 1 := by
      rw [mul_matOfNat, hBinv, matOfNat_id]
    have hKstab : ∀ M : fieldKernel aU bU, matOfNat s.matA * M.1 * matOfNat s.matB ∈
        fieldKernel aU bU := by
      intro M; rw [mem_fieldKernel_iff_gens, haU, hbU]; intro g hg
      rw [traceInner_lr, transpose_matOfNat, transpose_matOfNat, mul_matOfNat, mul_matOfNat]
      obtain ⟨coef, hcoef⟩ := checkAnnPreserved_sound hann g hg
      rw [hcoef]
      exact traceInner_xorCombList_zero
        (fun g' hg' ↦
          ((mem_fieldKernel_iff_gens (a := aU) (b := bU)).mp M.2) g' (by rwa [haU, hbU])) coef
    obtain ⟨R1, hAvoid1, hR1dot⟩ := stabilizer_lift R0 hAvoid0 hAmat hBmat hKstab
    have hR1_phi :
        R1 M1bp ⬝ᵥ n1bp = 1 ∧ R1 M1bp ⬝ᵥ n2bp = 0 ∧
        R1 M2bp ⬝ᵥ n1bp = 0 ∧ R1 M2bp ⬝ᵥ n2bp = 1 := by
      have hact : ∀ (M : fieldKernel aU bU) (cm : Nat) (n : Fin 4 → ZMod 2) (cn : Nat),
          matOfNat s.matA * M.1 * matOfNat s.matB =
            (if cm.testBit 0 then M1bp.1 else 0) + (if cm.testBit 1 then M2bp.1 else 0) →
          matOfNat s.matBinv *ᵥ n =
            (if cn.testBit 0 then n1bp else 0) + (if cn.testBit 1 then n2bp else 0) →
          R1 M ⬝ᵥ n =
            (if cm.testBit 0 then (if cn.testBit 0 then a0 else 0) +
              (if cn.testBit 1 then b0 else 0) else 0) +
            (if cm.testBit 1 then (if cn.testBit 0 then c0 else 0) +
              (if cn.testBit 1 then d0 else 0) else 0) := by
        intro M cm n cn hM hN
        rw [hR1dot M n, hN]
        have hMsub : (⟨matOfNat s.matA * M.1 * matOfNat s.matB, hKstab M⟩ : fieldKernel aU bU) =
            (if cm.testBit 0 then M1bp else 0) + (if cm.testBit 1 then M2bp else 0) := by
          apply Subtype.ext
          change matOfNat s.matA * M.1 * matOfNat s.matB = _
          rw [hM, Submodule.coe_add]
          congr 1 <;> split <;> rfl
        rw [hMsub, map_add, add_dotProduct]
        congr 1
        · cases cm.testBit 0
          · simp
          · simp only [↓reduceIte, dotProduct_add]; congr 1 <;> (split <;> simp [a0, b0])
        · cases cm.testBit 1
          · simp
          · simp only [↓reduceIte, dotProduct_add]; congr 1 <;> (split <;> simp [c0, d0])
      have hM1eq : matOfNat s.matA * M1bp.1 * matOfNat s.matB =
          (if s.cm1.testBit 0 then M1bp.1 else 0) + (if s.cm1.testBit 1 then M2bp.1 else 0) := by
        change matOfNat s.matA * matOfNat (xorCombList cert.basis bp.c1) * matOfNat s.matB = _
        rw [mul_matOfNat, mul_matOfNat, hAm1, pickNonzero2_mat hcm1l hcm1u]; rfl
      have hM2eq : matOfNat s.matA * M2bp.1 * matOfNat s.matB =
          (if s.cm2.testBit 0 then M1bp.1 else 0) + (if s.cm2.testBit 1 then M2bp.1 else 0) := by
        change matOfNat s.matA * matOfNat (xorCombList cert.basis bp.c2) * matOfNat s.matB = _
        rw [mul_matOfNat, mul_matOfNat, hAm2, pickNonzero2_mat hcm2l hcm2u]; rfl
      have hN1eq : matOfNat s.matBinv *ᵥ n1bp =
          (if s.cn1.testBit 0 then n1bp else 0) + (if s.cn1.testBit 1 then n2bp else 0) := by
        change matOfNat s.matBinv *ᵥ vecOfNat bp.n1 = _
        rw [mulVec_matOfNat, hBn1, pickNonzero2_vec hcn1l hcn1u]
      have hN2eq : matOfNat s.matBinv *ᵥ n2bp =
          (if s.cn2.testBit 0 then n1bp else 0) + (if s.cn2.testBit 1 then n2bp else 0) := by
        change matOfNat s.matBinv *ᵥ vecOfNat bp.n2 = _
        rw [mulVec_matOfNat, hBn2, pickNonzero2_vec hcn2l hcn2u]
      have hgl := gl2_action_eq_id ⟨hcm1l, hcm1u⟩ ⟨hcm2l, hcm2u⟩ ⟨hcn1l, hcn1u⟩ ⟨hcn2l, hcn2u⟩
        hs_gl2 hmul2
      exact ⟨(hact M1bp s.cm1 n1bp s.cn1 hM1eq hN1eq).trans hgl.1,
        (hact M1bp s.cm1 n2bp s.cn2 hM1eq hN2eq).trans hgl.2.1,
        (hact M2bp s.cm2 n1bp s.cn1 hM2eq hN1eq).trans hgl.2.2.1,
        (hact M2bp s.cm2 n2bp s.cn2 hM2eq hN2eq).trans hgl.2.2.2⟩
    let M0 := coordsToKernel hB cert.cM0
    have hM0inv : M0.1 * matOfNat cert.m0Inv = 1 := by
      change matOfNat (xorCombList cert.basis cert.cM0) * matOfNat cert.m0Inv = 1
      rw [mul_matOfNat, hm0_inv, matOfNat_id]
    obtain ⟨R2, hAvoid2, hR2_M0, hR2_pres⟩ := gauge_shift_lift R1 hAvoid1 hM0inv
    have hR2_phi :
        R2 M1bp ⬝ᵥ n1bp = 1 ∧ R2 M1bp ⬝ᵥ n2bp = 0 ∧
        R2 M2bp ⬝ᵥ n1bp = 0 ∧ R2 M2bp ⬝ᵥ n2bp = 1 := by
      rw [hR2_pres M1bp n1bp hbp0.1, hR2_pres M1bp n2bp hbp0.2.1,
        hR2_pres M2bp n1bp hbp0.2.2.1, hR2_pres M2bp n2bp hbp0.2.2.2.1]
      exact hR1_phi
    let xR : Fin 40 → ZMod 2 := fun i ↦
      R2 ⟨matOfNat (cert.basis.get ⟨i.val / 4, by omega⟩),
          hB _ (List.get_mem _ _)⟩ ⟨i.val % 4, by omega⟩
    let σ : Nat → Bool := fun v ↦
      match cert.masks.get v with
      | some m => decide (evalMask m xR = 1)
      | none => false
    have hEvalMask_coords : ∀ c n, evalMask (maskOfCoords c n) xR =
        R2 (coordsToKernel hB c) ⬝ᵥ vecOfNat n :=
      fun c n ↦ evalMask_maskOfCoords hblen hB R2 c n
    have hInitSat : ∀ hid spec, cert.initClauses.get hid = some spec →
        evalClause σ (initSpecClause spec) = true := by
      intro hid spec hget
      have hsp := bitTrie_all_get hinit_all hget
      cases spec with
      | unit lit ui =>
        simp only [checkInitSpec_unit, Bool.and_eq_true, decide_eq_true_eq] at hsp
        rcases hsp with ⟨hui, hsp⟩
        cases hm : cert.masks.get (lit / 2) with
        | none => simp [hm] at hsp
        | some m =>
          rw [hm] at hsp; dsimp only at hsp
          simp only [Bool.and_eq_true, beq_iff_eq] at hsp
          rcases hsp with ⟨hm_eq, hs_eq⟩
          simp only [initSpecClause_unit, evalClause, List.any_cons, List.any_nil, Bool.or_false,
            evalLit, σ, hm, hm_eq, hs_eq]
          have hM0z : ∀ n, R2 M0 ⬝ᵥ vecOfNat n = 0 := fun n ↦ by rw [hR2_M0, zero_dotProduct]
          interval_cases ui <;>
            simp [unitEqSpec_def, hEvalMask_coords, M0, hM0z, M1bp, M2bp, n1bp, n2bp, hR2_phi]
      | xor3 l0 l1 l2 =>
        rw [checkInitSpec_xor3] at hsp
        cases hm0 : cert.masks.get (l0 / 2) with
        | none => simp [hm0] at hsp
        | some m0 =>
          cases hm1 : cert.masks.get (l1 / 2) with
          | none => simp [hm0, hm1] at hsp
          | some m1 =>
            cases hm2 : cert.masks.get (l2 / 2) with
            | none => simp [hm0, hm1, hm2] at hsp
            | some m2 =>
              rw [hm0, hm1, hm2] at hsp; dsimp only at hsp
              simp only [Bool.and_eq_true, beq_iff_eq] at hsp
              rcases hsp with ⟨hmxor, hpar⟩
              have hev : evalMask m2 xR = evalMask m0 xR + evalMask m1 xR := by
                rw [← hmxor, evalMask_xor]
              simp only [initSpecClause_xor3, evalClause, List.any_cons, List.any_nil,
                Bool.or_false, evalLit, σ, hm0, hm1, hm2, hev]
              have h0 : l0 % 2 < 2 := Nat.mod_lt _ (by omega)
              have h1 : l1 % 2 < 2 := Nat.mod_lt _ (by omega)
              have h2 : l2 % 2 < 2 := Nat.mod_lt _ (by omega)
              generalize evalMask m0 xR = e0
              generalize evalMask m1 xR = e1
              rcases zmod2_cases e0 with rfl | rfl <;> rcases zmod2_cases e1 with rfl | rfl <;>
                interval_cases (l0 % 2) <;> interval_cases (l1 % 2) <;>
                interval_cases (l2 % 2) <;> revert hpar <;> decide
      | plane l0 l1 pi pk =>
        simp only [checkInitSpec_plane, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsp
        rcases hsp with ⟨⟨⟨hl0e, hl1e⟩, hpk⟩, hsp⟩
        cases hp : cert.planes.get pi with
        | none => simp [hp] at hsp
        | some p =>
          cases hm0 : cert.masks.get (l0 / 2) with
          | none => simp [hp, hm0] at hsp
          | some m0 =>
            cases hm1 : cert.masks.get (l1 / 2) with
            | none => simp [hp, hm0, hm1] at hsp
            | some m1 =>
              rw [hp, hm0, hm1] at hsp; dsimp only at hsp
              simp only [Bool.and_eq_true, beq_iff_eq] at hsp
              rcases hsp with ⟨hm0eq, hm1eq⟩
              have hp_ok := bitTrie_all_get hplanes_all hp
              have hps := hPlaneSound p hp_ok R2 hAvoid2
              let a := R2 (coordsToKernel hB p.c1) ⬝ᵥ vecOfNat p.n1
              let b := R2 (coordsToKernel hB p.c1) ⬝ᵥ vecOfNat p.n2
              let c := R2 (coordsToKernel hB p.c2) ⬝ᵥ vecOfNat p.n1
              let d := R2 (coordsToKernel hB p.c2) ⬝ᵥ vecOfNat p.n2
              have hall18 := plane_clauses_of_avoid a b c d
                hps.2.2.2.2.1 hps.2.2.2.2.2.1
                (by simpa [a, b, c, d, map_add, add_dotProduct] using hps.2.2.2.2.2.2)
              have hc3 := coordsToKernel_xor hB p.c1 p.c2
              have hn3 := vecOfNat_xor p.n1 p.n2
              simp only [initSpecClause_plane, evalClause, List.any_cons, List.any_nil,
                Bool.or_false, evalLit, hl0e, hl1e, beq_self_eq_true, beq_true, σ, hm0, hm1,
                hm0eq, hm1eq, Bool.or_eq_true, decide_eq_true_eq]
              rcases hall18 with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14,
                c15, c16, c17⟩
              interval_cases pk <;>
                simp only [planeClauseMasks_def, hEvalMask_coords, hc3, hn3, map_add,
                  add_dotProduct, dotProduct_add] <;>
                assumption
    have hDb0 : DbSat cert.initClauses .empty .empty σ :=
      ⟨hInitSat, fun _ _ h ↦ by simp [BitTrie.get_empty] at h,
        fun _ _ h ↦ by simp [BitTrie.get_empty] at h⟩
    exact checkStepsChunks_sound cert.steps .empty cert.startChunk hDb0 hsteps_ok

/-- For each of the four surviving field-class kernel orbit representatives
`fieldOrbitRep i` (`i : Fin 4`), no linear map
`R : fieldKernel a b →ₗ[ZMod 2] (Fin 4 → ZMod 2)` avoids `rowSpace M` on every rank-`2` matrix
`M ∈ fieldKernel a b`. -/
theorem no_lift_fieldOrbitRep (i : Fin 4) :
    ¬ ∃ R : fieldKernel (fieldOrbitRep i).1 (fieldOrbitRep i).2 →ₗ[ZMod 2] (Fin 4 → ZMod 2),
      ∀ M : fieldKernel (fieldOrbitRep i).1 (fieldOrbitRep i).2,
        M.1.rank = 2 → R M ∉ rowSpace M.1 := by
  fin_cases i
  · have h := no_lift_of_checkOrbitCert orbit0Cert orbit0Cert_ok
    rw [orbit0Cert_a, orbit0Cert_b] at h; exact h
  · have h := no_lift_of_checkOrbitCert orbit1Cert orbit1Cert_ok
    rw [orbit1Cert_a, orbit1Cert_b] at h; exact h
  · have h := no_lift_of_checkOrbitCert orbit2Cert orbit2Cert_ok
    rw [orbit2Cert_a, orbit2Cert_b] at h; exact h
  · have h := no_lift_of_checkOrbitCert orbit3Cert orbit3Cert_ok
    rw [orbit3Cert_a, orbit3Cert_b] at h; exact h

end Papers.arxiv_2608_08478
