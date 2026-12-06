module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Surace, "Reconstruction of finite
   Quasi-Probability and Probability from Principles: The Role of Syntactic Locality",
   arXiv:2602.12334 (v1), https://arxiv.org/abs/2602.12334v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Papers.arxiv_2602_12334.Universes

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.StdBasis

/-!
# Universal Valuations and the Five Structural Principles

This module formalizes universal complex-valued valuations on finite syntactic universes, the
five structural principles governing admissible valuation systems, a concrete non-degenerate
realization (`standardValuationSystem`), and compiling counterexamples to the un-relativised
formulation of Principle V and the unclosed formulation of consistent partial valuations:

1. **Classical truth assignments (`IsClassicalTruthAssignment`)**: Boolean-valued assignments on a
   finite Boolean algebra `L` that are either the degenerate all-false assignment `fun _ ↦ false`
   or a `BoundedLatticeHom L Bool`, together with stability under syntactic sub-universes.
2. **Deduction rules, independent partial domains, and consistent partial valuations**:
   `DeductionRuleFamily`, atom-incidence vectors `atomIndicator`, `IsIndependentPartialDomain`,
   and `IsConsistentPartialValuation`.
3. **Admissible valuation systems (`ValuationSystem`)**: bundles the family `admissible L` of
   complex-valued valuations on finite Boolean algebras together with distinguished truth/falsity
   values `τ ≠ φ`, sub-universe restriction stability, and Principles I–V.
4. **Intended-domain inhabitation (`standardValuationSystem`)**: constructs the canonical
   finitely additive valuation system (`τ = 1`, `φ = 0`, `stdDeductionRule`) and proves that it
   satisfies every axiom of `ValuationSystem`.
5. **Source-discrepancy counterexamples**: constructs compiling counterexamples on `StdUniverse 2`
   and `StdUniverse 3` showing why Principle V requires relativisation (or global atom symmetry)
   and why Principle IV requires independent or deductively closed partial domains.

## Main declarations

- `Papers.arxiv_2602_12334.IsClassicalTruthAssignment`
- `Papers.arxiv_2602_12334.IsClassicalTruthAssignment.restrict`
- `Papers.arxiv_2602_12334.atomIndicator`
- `Papers.arxiv_2602_12334.IsIndependentPartialDomain`
- `Papers.arxiv_2602_12334.DeductionRuleFamily`
- `Papers.arxiv_2602_12334.IsConsistentPartialValuation`
- `Papers.arxiv_2602_12334.ValuationSystem`
- `Papers.arxiv_2602_12334.ValuationSystem.principle2_oneAtom_atom`
- `Papers.arxiv_2602_12334.ValuationSystem.global_universality`
- `Papers.arxiv_2602_12334.ValuationSystem.local_universality_subuniverse`
- `Papers.arxiv_2602_12334.IsAdditiveValuation`
- `Papers.arxiv_2602_12334.stdDeductionRule`
- `Papers.arxiv_2602_12334.standardValuationSystem`
- `Papers.arxiv_2602_12334.errata_principle5_nonunique_counterexample`
- `Papers.arxiv_2602_12334.errata_consistentPartialValuation_counterexample`

## Source correspondence

- Jacopo Surace, *"Reconstruction of finite Quasi-Probability and Probability from Principles:
  The Role of Syntactic Locality"*, `arXiv:2602.12334v1`
  (`main.tex`):
  - Section V (`Universal Valuations of statements`):
    - Restriction stability across sub-universes (line 415):
      `ValuationSystem.restrict_subuniverse`.
    - Principle I (`Compatibility with classical propositional logic`, lines 469–484):
      `IsClassicalTruthAssignment`, `ValuationSystem.tau_ne_phi`,
      `ValuationSystem.principle1_twoValued`, `ValuationSystem.principle1_bot`.
    - Principle II (`Local Deducibility`, lines 579–590) and
      Principle III (`Universality`, lines 658–666):
      `DeductionRuleFamily`, `ValuationSystem.principle2_3_deduction`,
      `ValuationSystem.principle2_oneAtom`, `ValuationSystem.principle2_oneAtom_atom`.
    - Definition 4 (`Consistent partial valuation`, lines 717–738) and
      Principle IV (`Maximum realisability`, lines 748–754):
      `IsConsistentPartialValuation`, `IsIndependentPartialDomain`,
      `ValuationSystem.principle4_realisability`.
    - Principle V (`Symmetry removes valuational freedom`, lines 858–863):
      `ValuationSystem.principle5_symmetry` (repaired on relative sub-universes) and
      `errata_principle5_nonunique_counterexample`.
  - Appendix E (`Universality split`, lines 3070–3128):
    `ValuationSystem.global_universality`, `ValuationSystem.local_universality_subuniverse`.

## Formalization Notes

- Principle V (`main.tex:858–863`) quantifies over valuations on the full ambient universe `L`
  while requiring constancy only on atoms below `s`. When `s ≠ ⊤` (e.g. `s = stdAtom 2 0` in
  `StdUniverse 2`), atoms outside `s` remain unconstrained;
  `errata_principle5_nonunique_counterexample` exhibits two distinct classical valuations with
  `V s = τ` agreeing on all atoms below `s`. Restricting to `relativeUniverse s` (matching
  Appendix A, lines 2368–2378) repairs the statement (`ValuationSystem.principle5_symmetry`).
- Definition 4 (`main.tex:717–738`) and Principle IV (`main.tex:748–754`) test deduction rules
  only on sub-universes already contained in `S`. On `StdUniverse 3`, `S = {⊥, a, b, c, ⊤}`
  contains no sub-universe with `≥ 2` atoms, so `p(⊥) = φ, p(a) = p(b) = p(c) = τ, p(⊤) = φ`
  satisfies Definition 4 vacuously yet cannot extend to any additive valuation
  (`errata_consistentPartialValuation_counterexample`). Restricting Principle IV to
  `IsIndependentPartialDomain` repairs the statement while preserving all applications in
  Appendix A.
-/

public section

namespace Papers.arxiv_2602_12334

universe u

/-! ### Classical truth assignments -/

section ClassicalTruthAssignments

/-- A classical truth assignment on a Boolean algebra `L`: either the degenerate all-false
assignment `fun _ ↦ false` (which arises upon restricting to a sub-universe whose top element is
evaluated as false) or a `BoundedLatticeHom L Bool`. -/
@[expose]
def IsClassicalTruthAssignment (L : Type u) [BooleanAlgebra L] (B : L → Bool) : Prop :=
  (∀ s : L, B s = false) ∨ ∃ h : BoundedLatticeHom L Bool, ∀ s : L, B s = h s

/-- The degenerate all-false assignment is a classical truth assignment. -/
theorem isClassicalTruthAssignment_false (L : Type u) [BooleanAlgebra L] :
    IsClassicalTruthAssignment L (fun _ ↦ false) :=
  Or.inl fun _ ↦ rfl

/-- Every `BoundedLatticeHom L Bool` defines a classical truth assignment. -/
theorem isClassicalTruthAssignment_of_hom {L : Type u} [BooleanAlgebra L]
    (h : BoundedLatticeHom L Bool) :
    IsClassicalTruthAssignment L h :=
  Or.inr ⟨h, fun _ ↦ rfl⟩

/-- Every classical truth assignment maps `⊥` to `false`. -/
theorem IsClassicalTruthAssignment.apply_bot {L : Type u} [BooleanAlgebra L] {B : L → Bool}
    (hB : IsClassicalTruthAssignment L B) : B ⊥ = false := by
  rcases hB with hfalse | ⟨h, heq⟩
  · exact hfalse ⊥
  · rw [heq ⊥, map_bot]
    rfl

/-- Classical truth assignments are stable under restriction to syntactic sub-universes. -/
theorem IsClassicalTruthAssignment.restrict {L : Type u} [BooleanAlgebra L] {B : L → Bool}
    (hB : IsClassicalTruthAssignment L B) (S : SyntacticSubuniverse L) :
    IsClassicalTruthAssignment S (fun x : S ↦ B x.1) := by
  rcases hB with hfalse | ⟨h, heq⟩
  · exact Or.inl fun x ↦ hfalse x.1
  · by_cases htop : h S.topElem = false
    · refine Or.inl fun x ↦ ?_
      dsimp only
      rw [heq x.1]
      have hle : h x.1 ≤ h S.topElem := OrderHomClass.mono h (S.le_topElem x.2)
      rw [htop] at hle
      exact le_bot_iff.mp hle
    · have htop_true : h S.topElem = true := by
        cases hval : h S.topElem with
        | false => exact False.elim (htop hval)
        | true => rfl
      refine Or.inr ⟨
        { toFun := fun x ↦ h x.1
          map_sup' := fun x y ↦ map_sup h x.1 y.1
          map_inf' := fun x y ↦ map_inf h x.1 y.1
          map_top' := htop_true
          map_bot' := map_bot h },
        fun x ↦ heq x.1⟩

/-- For any atom `a` of `L`, the principal filter indicator `s ↦ decide (a ≤ s)` is a
`BoundedLatticeHom L Bool`. -/
@[expose]
noncomputable def atomTruthHom {L : Type u} [BooleanAlgebra L] {a : L} (ha : IsAtom a) :
    BoundedLatticeHom L Bool := by
  classical
  exact
    { toFun := fun s ↦ decide (a ≤ s)
      map_sup' := fun s t ↦ by
        by_cases hs : a ≤ s
        · simp [hs, hs.trans le_sup_left]
        · by_cases ht : a ≤ t
          · simp [hs, ht, ht.trans le_sup_right]
          · have hnot : ¬ a ≤ s ⊔ t := fun h ↦
              ((BooleanAlgebra.isAtom_le_sup_iff ha).mp h).elim hs ht
            simp [hs, ht, hnot]
      map_inf' := fun s t ↦ by
        by_cases hs : a ≤ s <;> by_cases ht : a ≤ t <;> simp [hs, ht]
      map_top' := by
        simp only [le_top, decide_true]
        rfl
      map_bot' := by
        simp only [le_bot_iff, ha.ne_bot, decide_false]
        rfl }

@[simp]
theorem atomTruthHom_apply {L : Type u} [BooleanAlgebra L] {a : L} (ha : IsAtom a) (s : L) :
    let _ : DecidablePred (a ≤ ·) := Classical.decPred _
    atomTruthHom ha s = decide (a ≤ s) := by
  classical
  dsimp only [atomTruthHom, BoundedLatticeHom.coe_mk, LatticeHom.coe_mk]
  congr

end ClassicalTruthAssignments

/-! ### Atom-incidence vectors and independent partial domains -/

section AtomIncidence

/-- The rational atom-incidence vector of a statement `s : L`, assigning `1` to atoms below `s`
and `0` otherwise. -/
@[expose]
noncomputable def atomIndicator (L : Type u) [BooleanAlgebra L] (s : L)
    (a : {a : L // IsAtom a}) : ℚ := by
  classical
  exact if a.1 ≤ s then 1 else 0

@[simp]
theorem atomIndicator_bot (L : Type u) [BooleanAlgebra L] (a : {a : L // IsAtom a}) :
    atomIndicator L ⊥ a = 0 := by
  classical
  simp only [atomIndicator, le_bot_iff, a.2.ne_bot, ↓reduceIte]

@[simp]
theorem atomIndicator_top (L : Type u) [BooleanAlgebra L] (a : {a : L // IsAtom a}) :
    atomIndicator L ⊤ a = 1 := by
  classical
  simp only [atomIndicator, le_top, ↓reduceIte]

theorem atomIndicator_of_le {L : Type u} [BooleanAlgebra L] {s : L} {a : {a : L // IsAtom a}}
    (h : a.1 ≤ s) : atomIndicator L s a = 1 := by
  classical
  simp only [atomIndicator, h, ↓reduceIte]

theorem atomIndicator_of_not_le {L : Type u} [BooleanAlgebra L] {s : L} {a : {a : L // IsAtom a}}
    (h : ¬ a.1 ≤ s) : atomIndicator L s a = 0 := by
  classical
  simp only [atomIndicator, h, ↓reduceIte]

/-- `atomIndicator` is additive on disjoint joins. -/
theorem atomIndicator_sup_of_disjoint {L : Type u} [BooleanAlgebra L] {s t : L}
    (hst : Disjoint s t) :
    atomIndicator L (s ⊔ t) = atomIndicator L s + atomIndicator L t := by
  ext a
  simp only [Pi.add_apply]
  by_cases hs : a.1 ≤ s
  · have ht : ¬ a.1 ≤ t := fun ht ↦ a.2.ne_bot (le_bot_iff.mp ((le_inf hs ht).trans hst.le_bot))
    rw [atomIndicator_of_le (hs.trans le_sup_left), atomIndicator_of_le hs,
      atomIndicator_of_not_le ht, add_zero]
  · by_cases ht : a.1 ≤ t
    · rw [atomIndicator_of_le (ht.trans le_sup_right), atomIndicator_of_not_le hs,
        atomIndicator_of_le ht, zero_add]
    · have hst' : ¬ a.1 ≤ s ⊔ t := fun h ↦
        ((BooleanAlgebra.isAtom_le_sup_iff a.2).mp h).elim hs ht
      rw [atomIndicator_of_not_le hst', atomIndicator_of_not_le hs,
        atomIndicator_of_not_le ht, add_zero]

/-- `atomIndicator` on atoms equals the standard basis vector `Pi.single`. -/
theorem atomIndicator_atom_eq_single {L : Type u} [BooleanAlgebra L]
    [DecidableEq {a : L // IsAtom a}] (a : {a : L // IsAtom a}) :
    atomIndicator L a.1 = Pi.single a 1 := by
  ext b
  by_cases hba : b = a
  · subst hba
    rw [atomIndicator_of_le le_rfl, Pi.single_eq_same]
  · have hnot : ¬ b.1 ≤ a.1 := fun hle ↦
      hba (Subtype.ext ((a.2.le_iff_eq b.2.ne_bot).mp hle))
    rw [atomIndicator_of_not_le hnot, Pi.single_eq_of_ne hba]

/-- The atom-incidence vectors of all atoms in `L` are `ℚ`-linearly independent. -/
theorem linearIndependent_atomIndicator_atoms (L : Type u) [BooleanAlgebra L] :
    LinearIndependent ℚ (fun a : {a : L // IsAtom a} ↦ atomIndicator L a.1) := by
  classical
  have heq : (fun a : {a : L // IsAtom a} ↦ atomIndicator L a.1) =
      fun a : {a : L // IsAtom a} ↦ (Pi.single a (1 : ℚ) : {a : L // IsAtom a} → ℚ) :=
    funext atomIndicator_atom_eq_single
  rw [heq]
  exact Pi.linearIndependent_single_one {a : L // IsAtom a} ℚ

/-- A subset `S : Set L` is an independent partial domain if the `ℚ`-atom-incidence vectors of
its non-bottom elements are linearly independent over `ℚ`. -/
@[expose]
def IsIndependentPartialDomain (L : Type u) [BooleanAlgebra L] (S : Set L) : Prop :=
  LinearIndependent ℚ (fun s : {x : S // x.1 ≠ ⊥} ↦ atomIndicator L s.1.1)

/-- The set `{⊥} ∪ {a | IsAtom a}` is an independent partial domain in any Boolean algebra `L`. -/
theorem isIndependentPartialDomain_bot_insert_atoms (L : Type u) [BooleanAlgebra L] :
    IsIndependentPartialDomain L (insert ⊥ {a : L | IsAtom a}) := by
  let S : Set L := insert ⊥ {a : L | IsAtom a}
  let f : {x : S // x.1 ≠ ⊥} → {a : L // IsAtom a} :=
    fun x ↦ ⟨x.1.1, by
      rcases x.1.2 with hx | hx
      · exact False.elim (x.2 hx)
      · exact hx⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : {a : L // IsAtom a} → L) hxy))
  exact (linearIndependent_atomIndicator_atoms L).comp f hf_inj

/-- In an atomic Boolean algebra `L`, `{⊥, b, a ⊔ b}` is an independent partial domain whenever
`a` is an atom disjoint from `b` and `b ≠ ⊥`. -/
theorem isIndependentPartialDomain_twoAtom_chain {L : Type u} [BooleanAlgebra L] [IsAtomic L]
    {a b : L} (ha : IsAtom a) (hb : b ≠ ⊥) (hab : Disjoint a b) :
    IsIndependentPartialDomain L ({⊥, b, a ⊔ b} : Set L) := by
  classical
  rw [IsIndependentPartialDomain, Fintype.linearIndependent_iff]
  intro g hg
  have hab_ne : a ⊔ b ≠ ⊥ := fun h ↦ ha.ne_bot (le_bot_iff.mp (le_sup_left.trans_eq h))
  let xb : {x : ({⊥, b, a ⊔ b} : Set L) // x.1 ≠ ⊥} := ⟨⟨b, by simp⟩, hb⟩
  let xab : {x : ({⊥, b, a ⊔ b} : Set L) // x.1 ≠ ⊥} := ⟨⟨a ⊔ b, by simp⟩, hab_ne⟩
  have hne : xb ≠ xab := by
    intro heq
    have hval : b = a ⊔ b := congrArg (fun z ↦ z.1.1) heq
    have hale : a ≤ b := le_sup_left.trans_eq hval.symm
    exact ha.ne_bot (le_bot_iff.mp ((le_inf le_rfl hale).trans hab.le_bot))
  have huniv : (Finset.univ : Finset {x : ({⊥, b, a ⊔ b} : Set L) // x.1 ≠ ⊥}) = {xb, xab} := by
    ext ⟨⟨x, hx⟩, hxne⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact False.elim (hxne rfl)
    · exact Or.inl (Subtype.ext (Subtype.ext rfl))
    · exact Or.inr (Subtype.ext (Subtype.ext rfl))
  rw [huniv, Finset.sum_pair hne] at hg
  have ha_not_b : ¬ a ≤ b := fun hale ↦
    ha.ne_bot (le_bot_iff.mp ((le_inf le_rfl hale).trans hab.le_bot))
  have hg_a := congrFun hg ⟨a, ha⟩
  simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, xb, xab,
    atomIndicator_of_not_le (a := ⟨a, ha⟩) ha_not_b,
    atomIndicator_of_le (a := ⟨a, ha⟩) le_sup_left, mul_zero, mul_one, zero_add] at hg_a
  obtain ⟨c₀, hc₀_atom, hc₀_le⟩ := (eq_bot_or_exists_atom_le b).resolve_left hb
  let c : {x : L // IsAtom x} := ⟨c₀, hc₀_atom⟩
  have hc_ab : c.1 ≤ a ⊔ b := hc₀_le.trans le_sup_right
  have hg_c := congrFun hg c
  simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, xb, xab,
    atomIndicator_of_le (a := c) hc₀_le, atomIndicator_of_le (a := c) hc_ab, hg_a,
    add_zero, mul_one] at hg_c
  intro x
  have hxmem : x ∈ ({xb, xab} : Finset _) := by rw [← huniv]; exact Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
  rcases hxmem with rfl | rfl
  · exact hg_c
  · exact hg_a

/-- An independent partial domain contains no syntactic sub-universe with `2` or more atoms. -/
theorem IsIndependentPartialDomain.subuniverse_atomCount_le_one {L : Type u} [BooleanAlgebra L]
    [Finite L] {S : Set L} (hS : IsIndependentPartialDomain L S)
    (L' : SyntacticSubuniverse L) (hsub : (L' : Set L) ⊆ S) :
    atomCount L' ≤ 1 := by
  classical
  by_contra hgt
  have hn : 2 ≤ atomCount L' := by omega
  obtain ⟨e⟩ := exists_orderIso_stdUniverse L'
  let u' : L' := e (stdAtom.{0} (atomCount L') ⟨0, by omega⟩)
  let v' : L' := e (stdAtom.{0} (atomCount L') ⟨1, by omega⟩)
  have hu_atom : IsAtom u' := (e.isAtom_iff _).mpr (isAtom_stdAtom _ _)
  have hv_atom : IsAtom v' := (e.isAtom_iff _).mpr (isAtom_stdAtom _ _)
  have huv_ne : u' ≠ v' := fun h ↦ by
    have hinj := e.injective h
    have h01 : (⟨0, by omega⟩ : Fin (atomCount L')) = ⟨1, by omega⟩ :=
      stdAtom_injective _ hinj
    exact absurd (congrArg Fin.val h01) (by norm_num)
  have huv_disj' : Disjoint u' v' := hu_atom.disjoint_of_ne hv_atom huv_ne
  have huv_disj : Disjoint u'.1 v'.1 := by
    rw [disjoint_iff]
    exact congrArg Subtype.val huv_disj'.eq_bot
  have hu_ne : u'.1 ≠ ⊥ := fun h ↦ hu_atom.ne_bot (Subtype.ext h)
  have hv_ne : v'.1 ≠ ⊥ := fun h ↦ hv_atom.ne_bot (Subtype.ext h)
  have huv_sup_ne : u'.1 ⊔ v'.1 ≠ ⊥ := fun h ↦ hu_ne (le_bot_iff.mp (le_sup_left.trans_eq h))
  let xu : {x : S // x.1 ≠ ⊥} := ⟨⟨u'.1, hsub u'.2⟩, hu_ne⟩
  let xv : {x : S // x.1 ≠ ⊥} := ⟨⟨v'.1, hsub v'.2⟩, hv_ne⟩
  let xuv : {x : S // x.1 ≠ ⊥} := ⟨⟨u'.1 ⊔ v'.1, hsub (L'.sup_mem u'.2 v'.2)⟩, huv_sup_ne⟩
  have h_ne_u : xuv ≠ xu := fun h ↦ by
    have heq : u'.1 ⊔ v'.1 = u'.1 := congrArg (fun z ↦ z.1.1) h
    have hvle : v'.1 ≤ u'.1 := le_sup_right.trans_eq heq
    exact hv_ne (le_bot_iff.mp ((le_inf hvle le_rfl).trans huv_disj.le_bot))
  have h_ne_v : xuv ≠ xv := fun h ↦ by
    have heq : u'.1 ⊔ v'.1 = v'.1 := congrArg (fun z ↦ z.1.1) h
    have hule : u'.1 ≤ v'.1 := le_sup_left.trans_eq heq
    exact hu_ne (le_bot_iff.mp ((le_inf le_rfl hule).trans huv_disj.le_bot))
  have hrel : (1 : ℚ) • atomIndicator L xu.1.1 + (1 : ℚ) • atomIndicator L xv.1.1 +
      (-1 : ℚ) • atomIndicator L xuv.1.1 = 0 := by
    simp only [one_smul, neg_smul, xu, xv, xuv, atomIndicator_sup_of_disjoint huv_disj]
    exact add_neg_cancel _
  let s : Finset {x : S // x.1 ≠ ⊥} := {xu, xv, xuv}
  let g : {x : S // x.1 ≠ ⊥} → ℚ := fun x ↦
    if x = xuv then -1 else if x = xu ∨ x = xv then 1 else 0
  have hsum : ∑ x ∈ s, g x • atomIndicator L x.1.1 = 0 := by
    by_cases huv_eq : xu = xv
    · exact False.elim (huv_ne (Subtype.ext (congrArg (fun z ↦ z.1.1) huv_eq)))
    · have hs_eq : s = insert xuv (insert xu {xv}) := by
        ext z
        simp only [s, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hs_eq, Finset.sum_insert (by simp [h_ne_u, h_ne_v]),
        Finset.sum_insert (by simp [huv_eq]), Finset.sum_singleton]
      simp only [g, ↓reduceIte, h_ne_u.symm, h_ne_v.symm, or_true, true_or]
      abel_nf at hrel ⊢
      exact hrel
  have hg_zero := linearIndependent_iff'.mp hS s g hsum xuv (by simp [s])
  simp only [g, ↓reduceIte] at hg_zero
  norm_num at hg_zero

end AtomIncidence

/-! ### Deduction rules, consistent partial valuations, and valuation systems -/

section ValuationSystems

/-- A universal family of deduction rules `D n hn l hl1 hln`, defined for every universe atom
count `n ≥ 2` and statement rank `1 ≤ l ≤ n`, taking the values of a valuation on
`StdUniverse.{0} n \ {stdLevelElem.{0} n l, ⊥}` and returning the deduced value at
`stdLevelElem.{0} n l`. -/
abbrev DeductionRuleFamily : Type :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (l : ℕ), 1 ≤ l → l ≤ n →
    ({y : StdUniverse.{0} n // y ≠ stdLevelElem.{0} n l ∧ y ≠ ⊥} → ℂ) → ℂ

/-- A partial valuation `p : S → ℂ` on a subset `S ⊆ L` containing `⊥` is consistent (with
respect to bottom value `φ` and deduction rules `D`) if `p ⊥ = φ` and for every syntactic
sub-universe `L' ≤ L` contained in `S` with `atomCount L' ≥ 2`, `p` satisfies the deduction rule
`D` at every non-bottom element of `L'`. -/
@[expose]
def IsConsistentPartialValuation (φ : ℂ) (D : DeductionRuleFamily)
    {L : Type u} [BooleanAlgebra L] [Finite L]
    (S : Set L) (hbot : ⊥ ∈ S) (p : S → ℂ) : Prop :=
  p ⟨⊥, hbot⟩ = φ ∧
    ∀ (L' : SyntacticSubuniverse L) (hsub : (L' : Set L) ⊆ S) (hn : 2 ≤ atomCount L')
      (s : L') (hs : s ≠ ⊥) (e : StdUniverse.{0} (atomCount L') ≃o L'),
      e (stdLevelElem.{0} (atomCount L') (rankOf s)) = s →
      p ⟨s.1, hsub s.2⟩ =
        D (atomCount L') hn (rankOf s)
          (Nat.pos_of_ne_zero fun h ↦ hs (rankOf_eq_zero_iff.mp h))
          (rankOf_le_atomCount s)
          (fun y ↦ p ⟨(e y.1).1, hsub (e y.1).2⟩)

/-- Every partial valuation on an independent partial domain `S` with `p ⊥ = φ` is
automatically consistent. -/
theorem IsIndependentPartialDomain.isConsistentPartialValuation (φ : ℂ) (D : DeductionRuleFamily)
    {L : Type u} [BooleanAlgebra L] [Finite L]
    {S : Set L} (hS : IsIndependentPartialDomain L S) (hbot : ⊥ ∈ S) {p : S → ℂ}
    (hp_bot : p ⟨⊥, hbot⟩ = φ) :
    IsConsistentPartialValuation φ D S hbot p := by
  refine ⟨hp_bot, fun L' hsub hn ↦ ?_⟩
  have hle := hS.subuniverse_atomCount_le_one L' hsub
  omega

/-- A universal valuation system satisfying Syntactic Locality (restriction stability across
syntactic sub-universes) and Principles I–V. -/
structure ValuationSystem : Type (u + 1) where
  /-- Set of admissible valuations `V : L → ℂ` on each finite Boolean universe `L`. -/
  admissible : ∀ (L : Type u) [BooleanAlgebra L] [Finite L], Set (L → ℂ)
  /-- Distinguished value representing classical truth `T`. -/
  τ : ℂ
  /-- Distinguished value representing classical falsity `F` (and `V ⊥`). -/
  φ : ℂ
  /-- Universal rank-indexed deduction rule family `D_{n, l}`. -/
  D : DeductionRuleFamily
  /-- Truth and falsity values are distinct (`τ ≠ φ`). -/
  tau_ne_phi : τ ≠ φ
  /-- Restriction stability: restricting an admissible valuation to a syntactic sub-universe
  yields an admissible valuation on that sub-universe. -/
  restrict_subuniverse : ∀ {L : Type u} [BooleanAlgebra L] [Finite L] {V : L → ℂ},
    V ∈ admissible L → ∀ (S : SyntacticSubuniverse L), (fun x : S ↦ V x.1) ∈ admissible S
  /-- Principle I (i): two-valued `{τ, φ}` valuations are in bijection with classical truth
  assignments. -/
  principle1_twoValued : ∀ {L : Type u} [BooleanAlgebra L] [Finite L] (V : L → ℂ),
    Set.range V ⊆ {τ, φ} →
      (V ∈ admissible L ↔ ∃ B : L → Bool, IsClassicalTruthAssignment L B ∧
        ∀ s : L, V s = if B s then τ else φ)
  /-- Principle I (ii): every admissible valuation assigns `φ` to `⊥`. -/
  principle1_bot : ∀ {L : Type u} [BooleanAlgebra L] [Finite L] {V : L → ℂ},
    V ∈ admissible L → V ⊥ = φ
  /-- Principles II and III: on any universe with `n ≥ 2` atoms, the value of `V` at any
  non-bottom statement `s` of rank `l` is determined by `D_{n, l}` applied to the remaining
  non-bottom values. -/
  principle2_3_deduction : ∀ {L : Type u} [BooleanAlgebra L] [Finite L] {V : L → ℂ},
    V ∈ admissible L → (hn : 2 ≤ atomCount L) → ∀ (s : L) (hs : s ≠ ⊥)
      (e : StdUniverse.{0} (atomCount L) ≃o L),
      e (stdLevelElem.{0} (atomCount L) (rankOf s)) = s →
      V s = D (atomCount L) hn (rankOf s)
        (Nat.pos_of_ne_zero fun h ↦ hs (rankOf_eq_zero_iff.mp h))
        (rankOf_le_atomCount s) (fun y ↦ V (e y.1))
  /-- Principle II (1-atom boundary case): on a 1-atom universe, the top element can take any
  complex value. -/
  principle2_oneAtom : ∀ {L : Type u} [BooleanAlgebra L] [Finite L],
    atomCount L = 1 → ∀ x : ℂ, ∃ V ∈ admissible L, V ⊤ = x
  /-- Principle IV: every consistent partial valuation on an independent partial domain extends to
  an admissible valuation on the full universe. -/
  principle4_realisability : ∀ {L : Type u} [BooleanAlgebra L] [Finite L]
    (S : Set L) (hbot : ⊥ ∈ S) (p : S → ℂ),
    IsIndependentPartialDomain L S →
    IsConsistentPartialValuation φ D S hbot p →
    ∃ V ∈ admissible L, ∀ x : S, V x.1 = p x
  /-- Principle V (relativised symmetry rigidity): on the relative sub-universe `↓ s` of any
  `s ≠ ⊥`, for every `z : ℂ` there exists a unique admissible valuation assigning `z` to `s`
  and equal values to all atoms of `↓ s`. -/
  principle5_symmetry : ∀ {L : Type u} [BooleanAlgebra L] [Finite L] (s : L),
    s ≠ ⊥ → ∀ z : ℂ,
    ∃! V : SyntacticSubuniverse.relativeUniverse s → ℂ,
      V ∈ admissible (SyntacticSubuniverse.relativeUniverse s) ∧
      V ⊤ = z ∧
      ∀ a b : SyntacticSubuniverse.relativeUniverse s, IsAtom a → IsAtom b → V a = V b

/-- Principle II on a one-atom universe: for any atom `a` of a one-atom finite Boolean universe
`L` and any `x : ℂ`, there exists an admissible valuation `V` with `V a = x`. -/
theorem ValuationSystem.principle2_oneAtom_atom (sys : ValuationSystem.{u})
    {L : Type u} [BooleanAlgebra L] [Finite L] (h1 : atomCount L = 1)
    {a : L} (ha : IsAtom a) (x : ℂ) :
    ∃ V ∈ sys.admissible L, V a = x := by
  have ha_top : a = ⊤ :=
    rankOf_eq_atomCount_iff.mp ((rankOf_eq_one_iff.mpr ha).trans h1.symm)
  exact ha_top ▸ sys.principle2_oneAtom h1 x

private def stdUniverseCast {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    StdUniverse.{0} n₁ ≃o StdUniverse.{0} n₂ := by
  subst h
  exact OrderIso.refl _

private lemma stdUniverseCast_stdLevelElem {n₁ n₂ : ℕ} (h : n₁ = n₂) (l : ℕ) :
    stdUniverseCast h (stdLevelElem.{0} n₁ l) = stdLevelElem.{0} n₂ l := by
  subst h
  rfl

private lemma deduction_transport (D : DeductionRuleFamily)
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂)
    {l₁ l₂ : ℕ} (hl : l₁ = l₂) (hl1 : 1 ≤ l₁) (hln1 : l₁ ≤ n₁)
    (hl2 : 1 ≤ l₂) (hln2 : l₂ ≤ n₂)
    {f₁ : {y : StdUniverse.{0} n₁ // y ≠ stdLevelElem.{0} n₁ l₁ ∧ y ≠ ⊥} → ℂ}
    {f₂ : {y : StdUniverse.{0} n₂ // y ≠ stdLevelElem.{0} n₂ l₂ ∧ y ≠ ⊥} → ℂ}
    (hf : ∀ y : {y : StdUniverse.{0} n₁ // y ≠ stdLevelElem.{0} n₁ l₁ ∧ y ≠ ⊥},
      f₁ y = f₂ ⟨stdUniverseCast hn y.1, by subst hn; subst hl; exact y.2⟩) :
    D n₁ h1 l₁ hl1 hln1 f₁ = D n₂ h2 l₂ hl2 hln2 f₂ := by
  subst hn
  subst hl
  congr 1
  funext y
  exact hf y

/-- Global universality: for any Boolean lattice automorphism `φ : L ≃o L` of a finite universe `L`
with `n ≥ 2` atoms, `V (φ s)` is deduced by the same rank-indexed deduction rule `D_{n, l}`
evaluated on `V ∘ φ ∘ e`. -/
theorem ValuationSystem.global_universality (sys : ValuationSystem.{u})
    {L : Type u} [BooleanAlgebra L] [Finite L] {V : L → ℂ} (hV : V ∈ sys.admissible L)
    (hn : 2 ≤ atomCount L) (s : L) (hs : s ≠ ⊥)
    (e : StdUniverse.{0} (atomCount L) ≃o L)
    (he : e (stdLevelElem.{0} (atomCount L) (rankOf s)) = s) (φ : L ≃o L) :
    V (φ s) = sys.D (atomCount L) hn (rankOf s)
      (Nat.pos_of_ne_zero fun h ↦ hs (rankOf_eq_zero_iff.mp h))
      (rankOf_le_atomCount s) (fun y ↦ V (φ (e y.1))) := by
  have hφs : φ s ≠ ⊥ := fun h ↦ hs (φ.injective (h.trans (map_bot φ).symm))
  have hrank : rankOf (φ s) = rankOf s := OrderIso.rankOf_apply φ s
  have he' : (e.trans φ) (stdLevelElem.{0} (atomCount L) (rankOf (φ s))) = φ s := by
    rw [hrank, OrderIso.trans_apply, he]
  rw [sys.principle2_3_deduction hV hn (φ s) hφs (e.trans φ) he']
  exact deduction_transport sys.D rfl hn hn hrank _ _ _ _ fun y ↦ rfl

/-- Local universality across isomorphic syntactic sub-universes: if `S₁, S₂` are isomorphic
syntactic sub-universes of an ambient finite universe `L` with `n ≥ 2` atoms and `φ₁₂ : S₁ ≃o S₂`,
then `V` evaluated at `φ₁₂ s` satisfies the same deduction rule `D_{n, l}` evaluated on
`V ∘ φ₁₂ ∘ e`. -/
theorem ValuationSystem.local_universality_subuniverse (sys : ValuationSystem.{u})
    {L : Type u} [BooleanAlgebra L] [Finite L] {V : L → ℂ} (hV : V ∈ sys.admissible L)
    (S₁ S₂ : SyntacticSubuniverse L) (φ₁₂ : S₁ ≃o S₂)
    (hn : 2 ≤ atomCount S₁) (s : S₁) (hs : s ≠ ⊥)
    (e : StdUniverse.{0} (atomCount S₁) ≃o S₁)
    (he : e (stdLevelElem.{0} (atomCount S₁) (rankOf s)) = s) :
    V (φ₁₂ s).1 = sys.D (atomCount S₁) hn (rankOf s)
      (Nat.pos_of_ne_zero fun h ↦ hs (rankOf_eq_zero_iff.mp h))
      (rankOf_le_atomCount s) (fun y ↦ V (φ₁₂ (e y.1)).1) := by
  have hV₂ : (fun x : S₂ ↦ V x.1) ∈ sys.admissible S₂ := sys.restrict_subuniverse hV S₂
  have hcount : atomCount S₂ = atomCount S₁ := (OrderIso.atomCount_eq φ₁₂).symm
  have hφs : φ₁₂ s ≠ ⊥ := fun h ↦ hs (φ₁₂.injective (h.trans (map_bot φ₁₂).symm))
  have hrank : rankOf (φ₁₂ s) = rankOf s := OrderIso.rankOf_apply φ₁₂ s
  let e' : StdUniverse.{0} (atomCount S₂) ≃o S₂ := (stdUniverseCast hcount).trans (e.trans φ₁₂)
  have he' : e' (stdLevelElem.{0} (atomCount S₂) (rankOf (φ₁₂ s))) = φ₁₂ s := by
    dsimp only [e']
    rw [hrank, OrderIso.trans_apply, OrderIso.trans_apply, stdUniverseCast_stdLevelElem, he]
  rw [sys.principle2_3_deduction hV₂ (hcount.symm ▸ hn) (φ₁₂ s) hφs e' he']
  exact deduction_transport sys.D hcount (hcount.symm ▸ hn) hn hrank _ _ _ _ fun y ↦ rfl

end ValuationSystems

/-! ### Intended-domain inhabitation (`standardValuationSystem`) -/

section StandardValuationSystem

/-- Standard finitely additive valuation predicate on a Boolean algebra `L`: `V ⊥ = 0` and
`V (s ⊔ t) = V s + V t` for disjoint `s, t`. -/
@[expose]
def IsAdditiveValuation (L : Type u) [BooleanAlgebra L] (V : L → ℂ) : Prop :=
  V ⊥ = 0 ∧ ∀ {s t : L}, Disjoint s t → V (s ⊔ t) = V s + V t

/-- A finitely additive valuation distributes over finite suprema of pairwise-disjoint families. -/
theorem isAdditiveValuation_finset_sup {L : Type u} [BooleanAlgebra L] {V : L → ℂ}
    (hV : IsAdditiveValuation L V) {ι : Type*} (I : Finset ι) (f : ι → L)
    (hdisj : (I : Set ι).PairwiseDisjoint f) :
    V (I.sup f) = ∑ i ∈ I, V (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [hV.1]
  | @insert a I ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (I.sup f) :=
      Finset.disjoint_sup_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a I))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (ne_of_mem_of_not_mem hi ha).symm
    rw [hV.2 hdisj_a, ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a I)))]

/-- Every finitely additive valuation on a well-founded Boolean algebra equals the sum of its
values on the atoms below `s`. -/
theorem isAdditiveValuation_eq_sum_atomsBelow {L : Type u} [BooleanAlgebra L]
    [WellFoundedLT L] {V : L → ℂ} (hV : IsAdditiveValuation L V) (s : L) :
    V s = ∑ a ∈ BooleanAlgebra.atomsBelow s, V a.1 := by
  classical
  have hsup : (BooleanAlgebra.atomsBelow s).sup Subtype.val = s := BooleanAlgebra.sup_atomsBelow s
  have hdisj : (↑(BooleanAlgebra.atomsBelow s) : Set {a : L // IsAtom a}).PairwiseDisjoint
      Subtype.val := by
    intro a _ b _ hab
    exact a.2.disjoint_of_ne b.2 (fun h ↦ hab (Subtype.ext h))
  conv_lhs => rw [← hsup]
  exact isAdditiveValuation_finset_sup hV _ _ hdisj

/-- Complement law `V sᶜ = V ⊤ - V s` for finitely additive valuations. -/
theorem isAdditiveValuation_compl {L : Type u} [BooleanAlgebra L] {V : L → ℂ}
    (hV : IsAdditiveValuation L V) (s : L) :
    V sᶜ = V ⊤ - V s := by
  have h := hV.2 (disjoint_compl_right : Disjoint s sᶜ)
  rw [sup_compl_eq_top] at h
  exact eq_sub_of_add_eq' h.symm

/-- Canonical additive deduction rule family on `StdUniverse n`: for `l < n`, expresses
`V (stdLevelElem n l)` as `V (stdLevelElem n l ⊔ stdAtom n l) - V (stdAtom n l)`; for `l = n`,
sums `V (stdAtom n i)` over all `i : Fin n`. -/
@[expose]
noncomputable def stdDeductionRule : DeductionRuleFamily :=
  fun n hn l _ hln f ↦
    if hlt : l < n then
      let al : StdUniverse.{0} n := stdAtom.{0} n ⟨l, hlt⟩
      let sl : StdUniverse.{0} n := stdLevelElem.{0} n l
      have hal_ne : al ≠ ⊥ := (isAtom_stdAtom n ⟨l, hlt⟩).ne_bot
      have hal_ne_sl : al ≠ sl := by
        intro heq
        have hmem : ULift.up ⟨l, hlt⟩ ∈ sl := heq ▸ (mem_stdAtom n ⟨l, hlt⟩ _).mpr rfl
        rw [mem_stdLevelElem] at hmem
        exact Nat.lt_irrefl l hmem
      have hu_ne_bot : sl ⊔ al ≠ ⊥ := fun h ↦
        hal_ne (le_bot_iff.mp (le_sup_right.trans_eq h))
      have hu_ne_sl : sl ⊔ al ≠ sl := by
        intro heq
        have hmem : ULift.up ⟨l, hlt⟩ ∈ sl := heq ▸ Finset.mem_union_right _
          ((mem_stdAtom n ⟨l, hlt⟩ _).mpr rfl)
        rw [mem_stdLevelElem] at hmem
        exact Nat.lt_irrefl l hmem
      f ⟨sl ⊔ al, hu_ne_sl, hu_ne_bot⟩ - f ⟨al, hal_ne_sl, hal_ne⟩
    else
      ∑ i : Fin n,
        f ⟨stdAtom.{0} n i,
          fun heq ↦ by
            have hr := congrArg rankOf heq
            rw [rankOf_stdUniverse, stdAtom_def, Finset.card_singleton,
              rankOf_stdLevelElem n l hln] at hr
            omega,
          (isAtom_stdAtom n i).ne_bot⟩

/-- Every finitely additive valuation satisfies `stdDeductionRule`. -/
theorem stdDeductionRule_eq_of_additive {L : Type u} [BooleanAlgebra L] [Finite L]
    {V : L → ℂ} (hV : IsAdditiveValuation L V) (hn : 2 ≤ atomCount L) (s : L) (hs : s ≠ ⊥)
    (e : StdUniverse.{0} (atomCount L) ≃o L)
    (he : e (stdLevelElem.{0} (atomCount L) (rankOf s)) = s) :
    V s = stdDeductionRule (atomCount L) hn (rankOf s)
      (Nat.pos_of_ne_zero fun h ↦ hs (rankOf_eq_zero_iff.mp h))
      (rankOf_le_atomCount s) (fun y ↦ V (e y.1)) := by
  dsimp only [stdDeductionRule]
  split_ifs with hlt
  · let al : StdUniverse.{0} (atomCount L) := stdAtom.{0} (atomCount L) ⟨rankOf s, hlt⟩
    let sl : StdUniverse.{0} (atomCount L) := stdLevelElem.{0} (atomCount L) (rankOf s)
    have hdisj_std : Disjoint sl al := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_stdLevelElem] at hx1
      rw [mem_stdAtom] at hx2
      subst hx2
      exact Nat.lt_irrefl (rankOf s) hx1
    have hdisj_L : Disjoint s (e al) := by
      rw [← he, disjoint_iff, ← map_inf, hdisj_std.eq_bot, map_bot]
    have hmap : e (sl ⊔ al) = s ⊔ e al := by
      have hsup : e (sl ⊔ al) = e sl ⊔ e al := map_sup e sl al
      rw [hsup, he]
    have hV_sup : V (s ⊔ e al) = V s + V (e al) := hV.2 hdisj_L
    change V s = V (e (sl ⊔ al)) - V (e al)
    rw [hmap, hV_sup]
    ring
  · have hrank_eq : rankOf s = atomCount L := by
      have hle := rankOf_le_atomCount s
      omega
    have hs_top : s = ⊤ := rankOf_eq_atomCount_iff.mp hrank_eq
    subst hs_top
    have hsup_std : (Finset.univ : Finset (Fin (atomCount L))).sup
        (fun i ↦ stdAtom.{0} (atomCount L) i) = ⊤ := sup_univ_stdAtom (atomCount L)
    have hsup_L : (Finset.univ : Finset (Fin (atomCount L))).sup
        (fun i ↦ e (stdAtom.{0} (atomCount L) i)) = ⊤ := by
      have hcomp := Finset.apply_sup_eq_sup_comp e (fun _ _ ↦ map_sup e _ _) (map_bot e)
        (s := (Finset.univ : Finset (Fin (atomCount L)))) (f := stdAtom.{0} (atomCount L))
      change Finset.univ.sup (⇑e ∘ stdAtom.{0} (atomCount L)) = ⊤
      rw [← hcomp, hsup_std, map_top]
    have hdisj_L : ((Finset.univ : Finset (Fin (atomCount L))) : Set _).PairwiseDisjoint
        (fun i ↦ e (stdAtom.{0} (atomCount L) i)) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [disjoint_iff, ← map_inf, (disjoint_stdAtom_of_ne (atomCount L) hij).eq_bot, map_bot]
    conv_lhs => rw [← hsup_L]
    exact isAdditiveValuation_finset_sup hV Finset.univ _ hdisj_L

private lemma twoValued_decomp {L : Type u} [BooleanAlgebra L] {V : L → ℂ}
    (hV : IsAdditiveValuation L V) (hmem : ∀ s : L, V s = 1 ∨ V s = 0) (x y : L) :
    (decide (V (x ⊔ y) = 1) = (decide (V x = 1) ⊔ decide (V y = 1))) ∧
      (decide (V (x ⊓ y) = 1) = (decide (V x = 1) ⊓ decide (V y = 1))) := by
  classical
  have hdisj1 : Disjoint (x \ y) (x ⊓ y) := disjoint_inf_sdiff.symm
  have hdisj2 : Disjoint ((x \ y) ⊔ (x ⊓ y)) (y \ x) :=
    Disjoint.sup_left (disjoint_sdiff_self_left.mono_right sdiff_le)
      ((disjoint_sdiff_self_right : Disjoint x (y \ x)).mono_left inf_le_left)
  have hx_eq : (x \ y) ⊔ (x ⊓ y) = x := sup_sdiff_inf x y
  have hy_eq : (y \ x) ⊔ (x ⊓ y) = y := by
    rw [inf_comm]; exact sup_sdiff_inf y x
  have hxy_eq : ((x \ y) ⊔ (x ⊓ y)) ⊔ (y \ x) = x ⊔ y := by
    rw [hx_eq, sup_sdiff_self_right]
  have hVx : V x = V (x \ y) + V (x ⊓ y) := by
    conv_lhs => rw [← hx_eq]
    exact hV.2 hdisj1
  have hVy : V y = V (y \ x) + V (x ⊓ y) := by
    conv_lhs => rw [← hy_eq]
    exact hV.2 ((disjoint_sdiff_self_left : Disjoint (y \ x) x).mono_right inf_le_left)
  have hVxy : V (x ⊔ y) = V (x \ y) + V (x ⊓ y) + V (y \ x) := by
    conv_lhs => rw [← hxy_eq]
    rw [hV.2 hdisj2, hV.2 hdisj1]
  rcases hmem (x \ y) with h1 | h1 <;> rcases hmem (x ⊓ y) with h2 | h2 <;>
    rcases hmem (y \ x) with h3 | h3
  · have hx1 := hmem x; rw [hVx, h1, h2] at hx1; exfalso; norm_num at hx1
  · have hx1 := hmem x; rw [hVx, h1, h2] at hx1; exfalso; norm_num at hx1
  · have hxy1 := hmem (x ⊔ y); rw [hVxy, h1, h2, h3] at hxy1; exfalso; norm_num at hxy1
  · simp [hVx, hVy, hVxy, h1, h2, h3]
  · have hy1 := hmem y; rw [hVy, h3, h2] at hy1; exfalso; norm_num at hy1
  · simp [hVx, hVy, hVxy, h1, h2, h3]
  · simp [hVx, hVy, hVxy, h1, h2, h3]
  · simp [hVx, hVy, hVxy, h1, h2, h3]

/-- A `{0, 1}`-valued valuation on a finite Boolean algebra is finitely additive if and only if
it arises from a classical truth assignment. -/
theorem isAdditiveValuation_twoValued_iff {L : Type u} [BooleanAlgebra L]
    (V : L → ℂ) (hrange : Set.range V ⊆ ({1, 0} : Set ℂ)) :
    IsAdditiveValuation L V ↔
      ∃ B : L → Bool, IsClassicalTruthAssignment L B ∧ ∀ s : L, V s = if B s then 1 else 0 := by
  classical
  have hmem : ∀ s : L, V s = 1 ∨ V s = 0 := fun s ↦ by
    have h := hrange ⟨s, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
  refine ⟨fun hV ↦ ?_, ?_⟩
  · by_cases htop : V ⊤ = 0
    · refine ⟨fun _ ↦ false, isClassicalTruthAssignment_false L, fun s ↦ ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsum : V s + V sᶜ = 0 := by
        rw [← hV.2 (disjoint_compl_right : Disjoint s sᶜ), sup_compl_eq_top, htop]
      rcases hmem s with hs | hs <;> rcases hmem sᶜ with hsc | hsc
      · exfalso; rw [hs, hsc] at hsum; norm_num at hsum
      · exfalso; rw [hs, hsc] at hsum; norm_num at hsum
      · exact hs
      · exact hs
    · have htop1 : V ⊤ = 1 := (hmem ⊤).resolve_right htop
      let h : BoundedLatticeHom L Bool :=
        { toFun := fun s ↦ decide (V s = 1)
          map_sup' := fun x y ↦ (twoValued_decomp hV hmem x y).1
          map_inf' := fun x y ↦ (twoValued_decomp hV hmem x y).2
          map_top' := by simp [htop1]
          map_bot' := by simp [hV.1] }
      refine ⟨h, isClassicalTruthAssignment_of_hom h, fun s ↦ ?_⟩
      dsimp only [h, BoundedLatticeHom.coe_mk, LatticeHom.coe_mk]
      rcases hmem s with hs | hs <;> simp [hs]
  · rintro ⟨B, hB, hV⟩
    rcases hB with hfalse | ⟨h, heq⟩
    · refine ⟨by simp [hV ⊥, hfalse ⊥], fun {s t} _ ↦ by simp [hV, hfalse]⟩
    · refine ⟨by simp [hV ⊥, heq ⊥], fun {s t} hst ↦ ?_⟩
      simp only [hV, heq, map_sup]
      have hinf : h s ⊓ h t = false := by
        rw [← map_inf, hst.eq_bot, map_bot]
        rfl
      cases hs : h s <;> cases ht : h t <;> simp_all

/-- The canonical finitely additive valuation system (`τ = 1`, `φ = 0`, `admissible L =
IsAdditiveValuation L`), witnessing that `ValuationSystem` is inhabited by non-degenerate
valuations. -/
@[expose]
noncomputable def standardValuationSystem : ValuationSystem.{u} where
  admissible L _ _ := {V : L → ℂ | IsAdditiveValuation L V}
  τ := 1
  φ := 0
  D := stdDeductionRule
  tau_ne_phi := one_ne_zero
  restrict_subuniverse {L _ _ V} hV S :=
    ⟨hV.1, fun {x y} hxy ↦ hV.2 (disjoint_iff.mpr (congrArg Subtype.val hxy.eq_bot))⟩
  principle1_twoValued V hrange := isAdditiveValuation_twoValued_iff V hrange
  principle1_bot hV := hV.1
  principle2_3_deduction hV hn s hs e he := stdDeductionRule_eq_of_additive hV hn s hs e he
  principle2_oneAtom {L _ _} hcount x := by
    classical
    refine ⟨fun s ↦ if s = ⊥ then 0 else x, ⟨by simp, fun {s t} hst ↦ ?_⟩, ?_⟩
    · by_cases hs : s = ⊥
      · subst hs; simp
      · by_cases ht : t = ⊥
        · subst ht; simp
        · have hs_top : s = ⊤ := rankOf_eq_atomCount_iff.mp <| by
            have h1 := rankOf_le_atomCount s
            have h2 : 0 < rankOf s := Nat.pos_of_ne_zero fun h ↦ hs (rankOf_eq_zero_iff.mp h)
            omega
          have ht_top : t = ⊤ := rankOf_eq_atomCount_iff.mp <| by
            have h1 := rankOf_le_atomCount t
            have h2 : 0 < rankOf t := Nat.pos_of_ne_zero fun h ↦ ht (rankOf_eq_zero_iff.mp h)
            omega
          exfalso
          have htop_bot : (⊤ : L) = ⊥ := by
            calc (⊤ : L) = s ⊓ t := by rw [hs_top, ht_top, inf_idem]
              _ = ⊥ := hst.eq_bot
          exact hs (hs_top.trans htop_bot)
    · have htop_ne : (⊤ : L) ≠ ⊥ := fun h ↦ by
        have hsub : Subsingleton L := subsingleton_of_bot_eq_top h.symm
        have hemp : IsEmpty {a : L // IsAtom a} := ⟨fun a ↦ a.2.ne_bot (Subsingleton.elim _ _)⟩
        rw [atomCount_def, Nat.card_of_isEmpty] at hcount
        omega
      simp [htop_ne]
  principle4_realisability {L _ _} S hbot p hS hp_cons := by
    classical
    let M := {a : L // IsAtom a} → ℚ
    let v : {x : S // x.1 ≠ ⊥} → M := fun s ↦ atomIndicator L s.1.1
    have hv : LinearIndependent ℚ v := hS
    let W : Submodule ℚ M := Submodule.span ℚ (Set.range v)
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    let g : {x : S // x.1 ≠ ⊥} → ℂ := fun s ↦ p s.1
    let F : M →ₗ[ℚ] ℂ :=
      (Finsupp.linearCombination ℚ g).comp (hv.repr.comp (W.projectionOnto W' hcompl))
    have hbot_vec : atomIndicator L ⊥ = 0 := by ext a; exact atomIndicator_bot L a
    refine ⟨fun x ↦ F (atomIndicator L x), ⟨?_, ?_⟩, ?_⟩
    · dsimp only
      rw [hbot_vec, map_zero]
    · intro x y hxy
      dsimp only
      rw [atomIndicator_sup_of_disjoint hxy, map_add]
    · intro x
      dsimp only
      by_cases hx : x.1 = ⊥
      · have hx_eq : x = ⟨⊥, hbot⟩ := Subtype.ext hx
        rw [hx, hbot_vec, map_zero, hx_eq, hp_cons.1]
      · let i : {x : S // x.1 ≠ ⊥} := ⟨x, hx⟩
        have hproj : W.projectionOnto W' hcompl (v i) =
            ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ :=
          Submodule.projectionOnto_apply_left hcompl ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
        change F (v i) = g i
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hproj,
          hv.repr_eq_single i ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ rfl,
          Finsupp.linearCombination_single, one_smul]
  principle5_symmetry {L _ _} s hs z := by
    classical
    let R := SyntacticSubuniverse.relativeUniverse s
    have htop_ne : (⊤ : R) ≠ ⊥ := fun h ↦ hs (congrArg Subtype.val h)
    have hcount_pos : 0 < atomCount R := by
      rw [← rankOf_top]
      exact Nat.pos_of_ne_zero fun h ↦ htop_ne (rankOf_eq_zero_iff.mp h)
    let k : ℚ := atomCount R
    have hk_ne : (k : ℂ) ≠ 0 := by
      have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hcount_pos
      exact Complex.ofReal_ne_zero.mpr (Rat.cast_ne_zero.mpr hk_pos.ne')
    let c : ℂ := z / (k : ℂ)
    refine ⟨fun x ↦ (rankOf x : ℂ) * c, ⟨⟨by simp, fun {x y} hxy ↦ ?_⟩, ?_, ?_⟩, ?_⟩
    · dsimp only
      rw [rankOf_sup_of_disjoint hxy, Nat.cast_add, add_mul]
    · dsimp only
      rw [rankOf_top]
      change (k : ℂ) * (z / (k : ℂ)) = z
      exact mul_div_cancel₀ z hk_ne
    · intro a b ha hb
      dsimp only
      rw [rankOf_eq_one_iff.mpr ha, rankOf_eq_one_iff.mpr hb]
    · intro V ⟨hV_add, hV_top, hV_sym⟩
      ext x
      have hcard_atoms : ((BooleanAlgebra.atomsBelow (⊤ : R)).card : ℂ) = (k : ℂ) := by
        dsimp only [k]
        rw [← rankOf_eq_card_atomsBelow, rankOf_top, Rat.cast_natCast]
      by_cases hatoms_empty : (BooleanAlgebra.atomsBelow (⊤ : R)).Nonempty
      · obtain ⟨a₀, _⟩ := hatoms_empty
        have hall_eq : ∀ a : {a : R // IsAtom a}, V a.1 = V a₀.1 := fun a ↦
          hV_sym a.1 a₀.1 a.2 a₀.2
        have htop_sum : V ⊤ = (k : ℂ) * V a₀.1 := by
          rw [isAdditiveValuation_eq_sum_atomsBelow hV_add ⊤]
          simp_rw [hall_eq]
          rw [Finset.sum_const, nsmul_eq_mul, hcard_atoms]
        have hVa₀ : V a₀.1 = c := by
          dsimp only [c]
          rw [eq_div_iff hk_ne, mul_comm, ← htop_sum, hV_top]
        rw [isAdditiveValuation_eq_sum_atomsBelow hV_add x]
        simp_rw [hall_eq, hVa₀]
        rw [Finset.sum_const, nsmul_eq_mul, ← rankOf_eq_card_atomsBelow]
      · exfalso
        rw [Finset.not_nonempty_iff_eq_empty] at hatoms_empty
        have hr0 : rankOf (⊤ : R) = 0 := by
          rw [rankOf_eq_card_atomsBelow, hatoms_empty, Finset.card_empty]
        rw [rankOf_top] at hr0
        omega

end StandardValuationSystem

/-! ### Compiling counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- Counterexample to the un-relativised formulation of symmetry rigidity: in
`standardValuationSystem` on the four-element universe `StdUniverse 2`, taking the non-bottom
statement `s = stdAtom 2 0 ≠ ⊥` and target value `z = 1`, there exist two distinct admissible
valuations `V₁ ≠ V₂` on `StdUniverse 2` with `V₁ s = 1` and `V₂ s = 1` that both assign the same
value to all atoms appearing below `s`. -/
theorem errata_principle5_nonunique_counterexample :
    ∃ (s : StdUniverse.{0} 2) (_ : s ≠ ⊥) (z : ℂ)
      (V₁ V₂ : StdUniverse.{0} 2 → ℂ),
      V₁ ∈ standardValuationSystem.{0}.admissible (StdUniverse.{0} 2) ∧
      V₂ ∈ standardValuationSystem.{0}.admissible (StdUniverse.{0} 2) ∧
      V₁ s = z ∧ V₂ s = z ∧
      (∀ a b : StdUniverse.{0} 2, IsAtom a → a ≤ s → IsAtom b → b ≤ s → V₁ a = V₁ b) ∧
      (∀ a b : StdUniverse.{0} 2, IsAtom a → a ≤ s → IsAtom b → b ≤ s → V₂ a = V₂ b) ∧
      V₁ ≠ V₂ := by
  let s : StdUniverse.{0} 2 := stdAtom.{0} 2 0
  let t : StdUniverse.{0} 2 := stdAtom.{0} 2 1
  have hs : s ≠ ⊥ := (isAtom_stdAtom 2 0).ne_bot
  let h0 : BoundedLatticeHom (StdUniverse.{0} 2) Bool := atomTruthHom (isAtom_stdAtom 2 0)
  let h1 : BoundedLatticeHom (StdUniverse.{0} 2) Bool := atomTruthHom (isAtom_stdAtom 2 1)
  let V₁ : StdUniverse.{0} 2 → ℂ := fun x ↦ if h0 x then 1 else 0
  let W₁ : StdUniverse.{0} 2 → ℂ := fun x ↦ if h1 x then 1 else 0
  let V₂ : StdUniverse.{0} 2 → ℂ := fun x ↦ V₁ x + W₁ x
  have hV₁_adm : V₁ ∈ standardValuationSystem.{0}.admissible (StdUniverse.{0} 2) := by
    rw [standardValuationSystem.{0}.principle1_twoValued V₁ (by
      rintro _ ⟨x, rfl⟩
      dsimp only [V₁, standardValuationSystem]
      split_ifs <;> simp)]
    exact ⟨fun x ↦ h0 x, isClassicalTruthAssignment_of_hom h0, fun _ ↦ rfl⟩
  have hW₁_adm : W₁ ∈ standardValuationSystem.{0}.admissible (StdUniverse.{0} 2) := by
    rw [standardValuationSystem.{0}.principle1_twoValued W₁ (by
      rintro _ ⟨x, rfl⟩
      dsimp only [W₁, standardValuationSystem]
      split_ifs <;> simp)]
    exact ⟨fun x ↦ h1 x, isClassicalTruthAssignment_of_hom h1, fun _ ↦ rfl⟩
  have hV₂_adm : V₂ ∈ standardValuationSystem.{0}.admissible (StdUniverse.{0} 2) := by
    dsimp only [standardValuationSystem] at hV₁_adm hW₁_adm ⊢
    refine ⟨?_, fun {x y} hxy ↦ ?_⟩
    · dsimp only [V₂]
      rw [hV₁_adm.1, hW₁_adm.1, add_zero]
    · dsimp only [V₂]
      rw [hV₁_adm.2 hxy, hW₁_adm.2 hxy]
      ring
  have hs_le_unique : ∀ a : StdUniverse.{0} 2, IsAtom a → a ≤ s → a = s := fun a ha has ↦
    (isAtom_stdAtom 2 0).le_iff_eq ha.ne_bot |>.mp has
  have hnot_st : ¬ s ≤ t := by dsimp only [s, t]; decide
  have hnot_ts : ¬ t ≤ s := by dsimp only [s, t]; decide
  have hV₁_s : V₁ s = 1 := by simp [V₁, h0, s]
  have hW₁_s : W₁ s = 0 := by simp [W₁, h1, s, t, hnot_ts]
  have hV₂_s : V₂ s = 1 := by simp [V₂, hV₁_s, hW₁_s]
  have hV₁_t : V₁ t = 0 := by simp [V₁, h0, s, t, hnot_st]
  have hW₁_t : W₁ t = 1 := by simp [W₁, h1, t]
  have hV₂_t : V₂ t = 1 := by simp [V₂, hV₁_t, hW₁_t]
  refine ⟨s, hs, 1, V₁, V₂, hV₁_adm, hV₂_adm, hV₁_s, hV₂_s,
    fun a b ha has hb hbs ↦ by rw [hs_le_unique a ha has, hs_le_unique b hb hbs],
    fun a b ha has hb hbs ↦ by rw [hs_le_unique a ha has, hs_le_unique b hb hbs],
    fun heq ↦ ?_⟩
  have ht_eq := congrFun heq t
  rw [hV₁_t, hV₂_t] at ht_eq
  norm_num at ht_eq

/-- Counterexample to unrestricted extension of consistent partial valuations: in `StdUniverse 3`,
the subset `S = {⊥, a₀, a₁, a₂, ⊤}` contains no syntactic sub-universe with `≥ 2` atoms, so the
partial valuation assigning `0` to `⊥` and `⊤` and `1` to each atom satisfies
`IsConsistentPartialValuation` vacuously, yet cannot extend to any admissible valuation in
`standardValuationSystem`. -/
theorem errata_consistentPartialValuation_counterexample :
    let a₀ := stdAtom.{0} 3 0
    let a₁ := stdAtom.{0} 3 1
    let a₂ := stdAtom.{0} 3 2
    let S : Set (StdUniverse.{0} 3) := {⊥, a₀, a₁, a₂, ⊤}
    have hbot : ⊥ ∈ S := by simp [S]
    let p : S → ℂ := fun x ↦ if x.1 = ⊥ ∨ x.1 = ⊤ then 0 else 1
    IsConsistentPartialValuation standardValuationSystem.{0}.φ standardValuationSystem.{0}.D S
      hbot p ∧
      ¬ ∃ V ∈ standardValuationSystem.{0}.admissible (StdUniverse.{0} 3),
          ∀ x : S, V x.1 = p x := by
  classical
  intro a₀ a₁ a₂ S hbot p
  refine ⟨⟨by simp [p, standardValuationSystem], fun L' hsub hn ↦ ?_⟩, ?_⟩
  · exfalso
    obtain ⟨e⟩ := exists_orderIso_stdUniverse L'
    let u₀ : L' := e (stdAtom.{0} (atomCount L') ⟨0, by omega⟩)
    let u₁ : L' := e (stdAtom.{0} (atomCount L') ⟨1, by omega⟩)
    have hu₀_atom : IsAtom u₀ := (e.isAtom_iff _).mpr (isAtom_stdAtom _ _)
    have hu₁_atom : IsAtom u₁ := (e.isAtom_iff _).mpr (isAtom_stdAtom _ _)
    have hu₀_ne : u₀.1 ≠ ⊥ := fun h ↦ hu₀_atom.ne_bot (Subtype.ext h)
    have hu₁_ne : u₁.1 ≠ ⊥ := fun h ↦ hu₁_atom.ne_bot (Subtype.ext h)
    have hu₀₁_ne : u₀.1 ≠ u₁.1 := fun h ↦ by
      have hinj := e.injective (Subtype.ext h)
      exact absurd (congrArg Fin.val (stdAtom_injective _ hinj)) (by norm_num)
    have hu₀_not_top : u₀.1 ≠ ⊤ := by
      intro htop
      have hle : u₁.1 ≤ u₀.1 := htop ▸ le_top
      have heq : u₁ = u₀ := (hu₀_atom.le_iff_eq hu₁_atom.ne_bot).mp hle
      exact hu₀₁_ne (congrArg Subtype.val heq).symm
    have hu₁_not_top : u₁.1 ≠ ⊤ := by
      intro htop
      have hle : u₀.1 ≤ u₁.1 := htop ▸ le_top
      have heq : u₀ = u₁ := (hu₁_atom.le_iff_eq hu₀_atom.ne_bot).mp hle
      exact hu₀₁_ne (congrArg Subtype.val heq)
    have hu₀_mem : u₀.1 ∈ ({a₀, a₁, a₂} : Set (StdUniverse.{0} 3)) := by
      have hm := hsub u₀.2
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
      rcases hm with h | h | h | h | h
      · exact False.elim (hu₀_ne h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact False.elim (hu₀_not_top h)
    have hu₁_mem : u₁.1 ∈ ({a₀, a₁, a₂} : Set (StdUniverse.{0} 3)) := by
      have hm := hsub u₁.2
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
      rcases hm with h | h | h | h | h
      · exact False.elim (hu₁_ne h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact False.elim (hu₁_not_top h)
    have hsup_mem : u₀.1 ⊔ u₁.1 ∈ S := hsub (L'.sup_mem u₀.2 u₁.2)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₀_mem hu₁_mem
    rcases hu₀_mem with h0 | h0 | h0 <;> rcases hu₁_mem with h1 | h1 | h1
    · exact hu₀₁_ne (h0.trans h1.symm)
    · rw [h0, h1] at hsup_mem; revert hsup_mem; decide
    · rw [h0, h1] at hsup_mem; revert hsup_mem; decide
    · rw [h0, h1] at hsup_mem; revert hsup_mem; decide
    · exact hu₀₁_ne (h0.trans h1.symm)
    · rw [h0, h1] at hsup_mem; revert hsup_mem; decide
    · rw [h0, h1] at hsup_mem; revert hsup_mem; decide
    · rw [h0, h1] at hsup_mem; revert hsup_mem; decide
    · exact hu₀₁_ne (h0.trans h1.symm)
  · rintro ⟨V, hV, hV_ext⟩
    have ha₀_ne : a₀ ≠ ⊥ ∧ a₀ ≠ ⊤ := by decide
    have ha₁_ne : a₁ ≠ ⊥ ∧ a₁ ≠ ⊤ := by decide
    have ha₂_ne : a₂ ≠ ⊥ ∧ a₂ ≠ ⊤ := by decide
    have hVa₀ : V a₀ = 1 := by
      have h := hV_ext ⟨a₀, by simp [S]⟩
      dsimp only [p] at h
      split_ifs at h with hor
      · exfalso; rcases hor with h0 | h0 <;> exact absurd h0 (by decide)
      · exact h
    have hVa₁ : V a₁ = 1 := by
      have h := hV_ext ⟨a₁, by simp [S]⟩
      dsimp only [p] at h
      split_ifs at h with hor
      · exfalso; rcases hor with h1 | h1 <;> exact absurd h1 (by decide)
      · exact h
    have hVa₂ : V a₂ = 1 := by
      have h := hV_ext ⟨a₂, by simp [S]⟩
      dsimp only [p] at h
      split_ifs at h with hor
      · exfalso; rcases hor with h2 | h2 <;> exact absurd h2 (by decide)
      · exact h
    have hVtop : V ⊤ = 0 := by
      have h := hV_ext ⟨⊤, by simp [S]⟩
      dsimp only [p] at h
      split_ifs at h with hor
      · exact h
      · exfalso; exact hor (Or.inr rfl)
    have htop_eq : (⊤ : StdUniverse.{0} 3) = (a₀ ⊔ a₁) ⊔ a₂ := by decide
    have hd1 : Disjoint a₀ a₁ := disjoint_stdAtom_of_ne 3 (by decide)
    have hd2 : Disjoint (a₀ ⊔ a₁) a₂ :=
      Disjoint.sup_left (disjoint_stdAtom_of_ne 3 (by decide))
        (disjoint_stdAtom_of_ne 3 (by decide))
    rw [htop_eq, hV.2 hd2, hV.2 hd1, hVa₀, hVa₁, hVa₂] at hVtop
    norm_num at hVtop

end ErrataCounterexamples

end Papers.arxiv_2602_12334
