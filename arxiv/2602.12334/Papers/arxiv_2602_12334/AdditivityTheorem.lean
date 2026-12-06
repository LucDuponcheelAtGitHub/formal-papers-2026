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

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.DivisibleHull
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2602_12334.PreProbabilities

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.NormNum

/-!
# Additivity Theorem and Gauge Freedom of Pre-Probability Mappings

This module proves the central reconstruction theorem (Theorem 1) and additive gauge-freedom
theorem (Lemma 2) of Jacopo Surace, *Reconstruction of finite Quasi-Probability and Probability
from Principles: The Role of Syntactic Locality* (`arXiv:2602.12334v1`):

1. **Level-collapse under atomic symmetry (`eq_on_level_of_eq_on_atoms`)**: if an admissible
   valuation on a finite Boolean universe with `n ≥ 2` atoms assigns the same value `x` to every
   atom, then it is constant on each rank/level `1 ≤ l ≤ n`.
2. **Atomic richness (`exists_admissible_eq_on_atoms`, `exists_admissible_stdUniverse_atoms`)**:
   arbitrary complex values can be prescribed simultaneously on all atoms of any finite Boolean
   universe.
3. **Binary join and difference operations (`opG`, `opK`, `opGN`)**: constructs the binary
   composition operation `opG` and difference operation `opK` from the two-atom deduction rules,
   proves `V (a ⊔ b) = opG sys (V a) (V b)` on disjoint statements, and establishes that
   `(ℂ, opG sys, sys.φ)` is a cancellative, commutative, uniquely divisible (torsion-free and
   divisible) abelian group.
4. **Additivity theorem (`exists_preProbabilityMapping`)**: endows a type copy `ValCarrier sys`
   of `ℂ` with the `ℚ`-vector space structure induced by `(ℂ, opG sys, sys.φ)`, proves
   `Module.rank ℚ (ValCarrier sys) = Cardinal.continuum = Module.rank ℚ ℂ`, and extracts a
   bijective pre-probability mapping `ϕ : ℂ → ℂ` with `ϕ sys.φ = 0` and
   `ϕ (opG sys x y) = ϕ x + ϕ y`.
5. **Additive gauge freedom (`unique_preProbabilityMapping_up_to_aFunction`) and invariant
   valuation (`invariant_valuation_iff`, `infinite_preProbabilities_of_exists_ne_phi`)**:
   proves that pre-probability mappings are unique up to post-composition with `a`-functions
   (bijective solutions of Cauchy's functional equation), exhibits `id` as a pre-probability
   mapping for `standardValuationSystem` (`isPreProbabilityMapping_standardValuationSystem_id`),
   shows that the degenerate all-`φ` valuation (`admissible_const_phi`) is the unique admissible
   valuation invariant under all `a`-functions, and proves that every non-degenerate valuation
   generates infinitely many distinct pre-probabilities.

## Main declarations

- `Papers.arxiv_2602_12334.eq_on_level_of_eq_on_atoms`
- `Papers.arxiv_2602_12334.exists_admissible_eq_on_atoms`
- `Papers.arxiv_2602_12334.exists_admissible_stdUniverse_atoms`
- `Papers.arxiv_2602_12334.opG`, `Papers.arxiv_2602_12334.opK`,
  `Papers.arxiv_2602_12334.opGN`
- `Papers.arxiv_2602_12334.val_sup_eq_opG_of_ne_bot`,
  `Papers.arxiv_2602_12334.val_eq_opK_of_ne_bot`,
  `Papers.arxiv_2602_12334.val_sup_eq_opG`
- `Papers.arxiv_2602_12334.opG_comm`, `Papers.arxiv_2602_12334.opG_assoc`,
  `Papers.arxiv_2602_12334.opK_opG`, `Papers.arxiv_2602_12334.opG_left_cancel`,
  `Papers.arxiv_2602_12334.opG_right_cancel`, `Papers.arxiv_2602_12334.opG_phi_right`,
  `Papers.arxiv_2602_12334.opG_phi_left`, `Papers.arxiv_2602_12334.opG_surj_left`,
  `Papers.arxiv_2602_12334.exists_opG_inv`, `Papers.arxiv_2602_12334.opGN_add`,
  `Papers.arxiv_2602_12334.existsUnique_opGN`
- `Papers.arxiv_2602_12334.ValCarrier`, `Papers.arxiv_2602_12334.rank_valCarrier`,
  `Papers.arxiv_2602_12334.nonempty_linearEquiv_valCarrier`
- `Papers.arxiv_2602_12334.exists_preProbabilityMapping`
- `Papers.arxiv_2602_12334.isPreProbabilityMapping_standardValuationSystem_id`
- `Papers.arxiv_2602_12334.isPreProbabilityMapping_comp_aFunction`
- `Papers.arxiv_2602_12334.unique_preProbabilityMapping_up_to_aFunction`
- `Papers.arxiv_2602_12334.admissible_const_phi`
- `Papers.arxiv_2602_12334.invariant_valuation_preProbability_zero`
- `Papers.arxiv_2602_12334.invariant_valuation_comp_aFunction`
- `Papers.arxiv_2602_12334.invariant_valuation_iff`
- `Papers.arxiv_2602_12334.infinite_preProbabilities_of_exists_ne_phi`

## Source correspondence

- Jacopo Surace, *"Reconstruction of finite Quasi-Probability and Probability from Principles:
  The Role of Syntactic Locality"*, `arXiv:2602.12334v1`
  (`main.tex`):
  - Section V.A.5 (Lemma 1, lines 829–842) and Appendix B.1 (lines 2526–2565):
    `eq_on_level_of_eq_on_atoms`.
  - Appendix A.1 (Lemma 8, lines 1889–1906):
    `exists_admissible_eq_on_atoms`, `exists_admissible_stdUniverse_atoms`.
  - Appendix A.2 (lines 1915–2388): `opG`, `opK`, `opGN`, `val_sup_eq_opG_of_ne_bot`,
    `val_eq_opK_of_ne_bot`, `opG_comm`, `opG_assoc`, `opK_opG`, `opG_left_cancel`,
    `opG_right_cancel`, `opG_phi_right`, `opG_phi_left`, `val_sup_eq_opG`, `opG_surj_left`,
    `exists_opG_inv`, `opGN_add`, `existsUnique_opGN`, `opGN_eq_phi_iff`.
  - Section VI (Theorem 1, lines 883–898) and Appendix A.2 Part 2 (lines 2390–2517):
    `ValCarrier`, `rank_valCarrier`, `nonempty_linearEquiv_valCarrier`,
    `exists_preProbabilityMapping`.
  - Section VI (Lemma 2, lines 909–915; invariant valuation remark, lines 923–930) and
    Appendix B.2 (lines 2568–2579): `isPreProbabilityMapping_standardValuationSystem_id`,
    `isPreProbabilityMapping_comp_aFunction`, `unique_preProbabilityMapping_up_to_aFunction`,
    `admissible_const_phi`, `invariant_valuation_preProbability_zero`,
    `invariant_valuation_comp_aFunction`, `invariant_valuation_iff`,
    `infinite_preProbabilities_of_exists_ne_phi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12334

universe u

/-! ### Level-collapse under atomic symmetry -/

section LevelCollapse

private lemma rankOf_coe_relativeUniverse {L : Type u} [BooleanAlgebra L] {t : L}
    (u : SyntacticSubuniverse.relativeUniverse t) :
    rankOf u.1 = rankOf u := by
  rw [rankOf_def, rankOf_def]
  refine Nat.card_congr
    { toFun := fun a ↦ ⟨⟨a.1, (SyntacticSubuniverse.mem_relativeUniverse_iff_le t _).mpr
          (a.2.2.trans ((SyntacticSubuniverse.mem_relativeUniverse_iff_le t u.1).mp u.2))⟩,
        (SyntacticSubuniverse.isAtom_coe_relativeUniverse _).mpr a.2.1, a.2.2⟩
      invFun := fun a ↦ ⟨a.1.1,
        (SyntacticSubuniverse.isAtom_coe_relativeUniverse a.1).mp a.2.1, a.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma ded_congr (sys : ValuationSystem.{u}) {n : ℕ} (hn : 2 ≤ n)
    {l₁ l₂ : ℕ} (hl : l₁ = l₂) (h1₁ : 1 ≤ l₁) (hn₁ : l₁ ≤ n)
    (h1₂ : 1 ≤ l₂) (hn₂ : l₂ ≤ n)
    (f₁ : {y : StdUniverse.{0} n // y ≠ stdLevelElem.{0} n l₁ ∧ y ≠ ⊥} → ℂ)
    (f₂ : {y : StdUniverse.{0} n // y ≠ stdLevelElem.{0} n l₂ ∧ y ≠ ⊥} → ℂ)
    (hf : ∀ y : StdUniverse.{0} n, (hy₁ : y ≠ stdLevelElem.{0} n l₁ ∧ y ≠ ⊥) →
      (hy₂ : y ≠ stdLevelElem.{0} n l₂ ∧ y ≠ ⊥) → f₁ ⟨y, hy₁⟩ = f₂ ⟨y, hy₂⟩) :
    sys.D n hn l₁ h1₁ hn₁ f₁ = sys.D n hn l₂ h1₂ hn₂ f₂ := by
  subst hl
  congr 1
  ext ⟨y, hy⟩
  exact hf y hy hy

private lemma ded_of_orderIso (sys : ValuationSystem.{u}) {R : Type u} [BooleanAlgebra R] [Finite R]
    {n : ℕ} (hn_eq : atomCount R = n) (hn : 2 ≤ n)
    {V : R → ℂ} (hV : V ∈ sys.admissible R)
    (e : StdUniverse.{0} n ≃o R)
    {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n)
    (s : R) (hs_rank : rankOf s = l) (he_s : e (stdLevelElem.{0} n l) = s)
    (g : {y : StdUniverse.{0} n // y ≠ stdLevelElem.{0} n l ∧ y ≠ ⊥} → ℂ)
    (hg : ∀ y : {y : StdUniverse.{0} n // y ≠ stdLevelElem.{0} n l ∧ y ≠ ⊥},
      V (e y.1) = g y) :
    V s = sys.D n hn l hl1 hln g := by
  subst hn_eq
  have hs_ne : s ≠ ⊥ := by
    intro hbot
    have hr : rankOf s = 0 := hbot ▸ rankOf_bot
    omega
  have he_s' : e (stdLevelElem.{0} (atomCount R) (rankOf s)) = s := by
    calc e (stdLevelElem.{0} (atomCount R) (rankOf s))
        = e (stdLevelElem.{0} (atomCount R) l) := by rw [hs_rank]
      _ = s := he_s
  rw [sys.principle2_3_deduction hV hn s hs_ne e he_s']
  exact ded_congr sys hn hs_rank _ (rankOf_le_atomCount s) hl1 hln _ _
    (fun y hy₁ _ ↦ hg ⟨y, by rwa [← hs_rank]⟩)

private lemma ded_top_eq (sys : ValuationSystem.{u}) {R : Type u} [BooleanAlgebra R] [Finite R]
    {n : ℕ} (hn_eq : atomCount R = n) (hn : 2 ≤ n)
    {V : R → ℂ} (hV : V ∈ sys.admissible R)
    (g : {y : StdUniverse.{0} n // y ≠ stdLevelElem.{0} n n ∧ y ≠ ⊥} → ℂ)
    (hg : ∀ (e : StdUniverse.{0} n ≃o R)
      (y : {y : StdUniverse.{0} n // y ≠ stdLevelElem.{0} n n ∧ y ≠ ⊥}),
      V (e y.1) = g y) :
    V ⊤ = sys.D n hn n (by omega) le_rfl g := by
  subst hn_eq
  obtain ⟨e⟩ := exists_orderIso_stdUniverse R
  exact ded_of_orderIso sys rfl hn hV e (by omega) le_rfl ⊤ rankOf_top
    (by rw [stdLevelElem_self, map_top]) g (hg e)

/-- If an admissible valuation on a finite Boolean algebra with `n ≥ 2` atoms assigns the same
value `x` to every atom, then it is constant on each rank/level `1 ≤ l ≤ n`. -/
theorem eq_on_level_of_eq_on_atoms (sys : ValuationSystem.{u}) {L : Type u} [BooleanAlgebra L]
    [Finite L] (hn : 2 ≤ atomCount L) {V : L → ℂ} (hV : V ∈ sys.admissible L) {x : ℂ}
    (hx : ∀ a : L, IsAtom a → V a = x) :
    ∀ l : ℕ, 1 ≤ l → l ≤ atomCount L → ∃ v : ℂ, ∀ s : L, rankOf s = l → V s = v := by
  classical
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl1 hln
    by_cases hl_one : l = 1
    · subst hl_one
      exact ⟨x, fun s hs ↦ hx s (rankOf_eq_one_iff.mp hs)⟩
    · have hl2 : 2 ≤ l := by omega
      let vPrev : ℕ → ℂ := fun m ↦
        if hm : 1 ≤ m ∧ m < l then
          (ih m hm.2 hm.1 (hm.2.le.trans hln)).choose
        else 0
      have hvPrev : ∀ (m : ℕ), 1 ≤ m → m < l → ∀ s : L, rankOf s = m → V s = vPrev m := by
        intro m hm1 hml s hs
        have hm : 1 ≤ m ∧ m < l := ⟨hm1, hml⟩
        dsimp only [vPrev]
        rw [dite_eq_left hm]
        exact (ih m hml hm1 (hml.le.trans hln)).choose_spec s hs
      let g : {y : StdUniverse.{0} l // y ≠ stdLevelElem.{0} l l ∧ y ≠ ⊥} → ℂ :=
        fun y ↦ vPrev (rankOf y.1)
      by_cases hl_top : l = atomCount L
      · subst hl_top
        refine ⟨sys.D (atomCount L) hn (atomCount L) (by omega) le_rfl g, fun s hs ↦ ?_⟩
        have hs_top : s = ⊤ := rankOf_eq_atomCount_iff.mp hs
        subst hs_top
        refine ded_top_eq sys rfl hn hV g fun e y ↦ ?_
        have hy_ne_bot : e y.1 ≠ ⊥ := fun hbot ↦
          y.2.2 (e.injective (hbot.trans (map_bot e).symm))
        have he_lvl : e (stdLevelElem.{0} (atomCount L) (atomCount L)) = ⊤ :=
          (congrArg e (stdLevelElem_self _)).trans (map_top e)
        have hy_ne_top : e y.1 ≠ ⊤ := fun htop ↦
          y.2.1 (e.injective (htop.trans he_lvl.symm))
        have hr_pos : 1 ≤ rankOf (e y.1) :=
          Nat.pos_of_ne_zero fun hz ↦ hy_ne_bot (rankOf_eq_zero_iff.mp hz)
        have hr_lt : rankOf (e y.1) < atomCount L := by
          have hle := rankOf_le_atomCount (e y.1)
          have hne : rankOf (e y.1) ≠ atomCount L := fun heq ↦
            hy_ne_top (rankOf_eq_atomCount_iff.mp heq)
          omega
        exact (hvPrev (rankOf (e y.1)) hr_pos hr_lt (e y.1) rfl).trans
          (congrArg vPrev (OrderIso.rankOf_apply e y.1))
      · refine ⟨sys.D l hl2 l (by omega) le_rfl g, fun s hs ↦ ?_⟩
        let R := SyntacticSubuniverse.relativeUniverse s
        have hcount : atomCount R = l :=
          (SyntacticSubuniverse.atomCount_relativeUniverse s).trans hs
        have hV_R : (fun u : R ↦ V u.1) ∈ sys.admissible R :=
          sys.restrict_subuniverse hV R
        change (fun u : R ↦ V u.1) (⊤ : R) = sys.D l hl2 l (by omega) le_rfl g
        refine ded_top_eq sys hcount hl2 hV_R g fun e y ↦ ?_
        have hy_ne_bot : (e y.1).1 ≠ ⊥ := by
          intro hbot
          have he_bot : e y.1 = ⊥ := Subtype.ext hbot
          exact y.2.2 (e.injective (he_bot.trans (map_bot e).symm))
        have he_lvl : e (stdLevelElem.{0} l l) = ⊤ :=
          (congrArg e (stdLevelElem_self l)).trans (map_top e)
        have hy_ne_s : (e y.1).1 ≠ s := by
          intro heq
          have he_top : e y.1 = ⊤ := Subtype.ext heq
          exact y.2.1 (e.injective (he_top.trans he_lvl.symm))
        have hy_lt_s : (e y.1).1 < s := lt_of_le_of_ne
          ((SyntacticSubuniverse.mem_relativeUniverse_iff_le s (e y.1).1).mp (e y.1).2) hy_ne_s
        have hr_pos : 1 ≤ rankOf (e y.1).1 :=
          Nat.pos_of_ne_zero fun hz ↦ hy_ne_bot (rankOf_eq_zero_iff.mp hz)
        have hr_lt : rankOf (e y.1).1 < l := (rankOf_lt_of_lt hy_lt_s).trans_eq hs
        have hr_eq : rankOf (e y.1).1 = rankOf y.1 :=
          (rankOf_coe_relativeUniverse (e y.1)).trans (OrderIso.rankOf_apply e y.1)
        exact (hvPrev (rankOf (e y.1).1) hr_pos hr_lt (e y.1).1 rfl).trans
          (congrArg vPrev hr_eq)

end LevelCollapse

/-! ### Atomic richness -/

section AtomicRichness

/-- Arbitrary complex values can be prescribed simultaneously on all atoms of any finite Boolean
universe `L` by an admissible valuation. -/
theorem exists_admissible_eq_on_atoms (sys : ValuationSystem.{u}) (L : Type u) [BooleanAlgebra L]
    [Finite L] (f : {a : L // IsAtom a} → ℂ) :
    ∃ V ∈ sys.admissible L, ∀ a : {a : L // IsAtom a}, V a.1 = f a := by
  classical
  let S : Set L := insert (⊥ : L) {a : L | IsAtom a}
  have hbot : ⊥ ∈ S := Set.mem_insert ⊥ _
  let p : S → ℂ := fun y ↦
    if hy : IsAtom y.1 then f ⟨y.1, hy⟩ else sys.φ
  have hp_bot : p ⟨⊥, hbot⟩ = sys.φ := by
    dsimp only [p]
    exact dite_eq_right (fun h : IsAtom (⊥ : L) ↦ False.elim (h.ne_bot rfl))
  have hS : IsIndependentPartialDomain L S := isIndependentPartialDomain_bot_insert_atoms L
  have hp_cons : IsConsistentPartialValuation sys.φ sys.D S hbot p :=
    hS.isConsistentPartialValuation sys.φ sys.D hbot hp_bot
  obtain ⟨V, hV, hVp⟩ := sys.principle4_realisability S hbot p hS hp_cons
  refine ⟨V, hV, fun a ↦ ?_⟩
  have h1 := hVp ⟨a.1, Set.mem_insert_of_mem ⊥ a.2⟩
  dsimp only [p] at h1
  rwa [dite_eq_left a.2] at h1

/-- Arbitrary complex values `x : Fin n → ℂ` can be prescribed on the `n` standard atoms of
`StdUniverse.{u} n` by an admissible valuation. -/
theorem exists_admissible_stdUniverse_atoms (sys : ValuationSystem.{u}) (n : ℕ) (x : Fin n → ℂ) :
    ∃ V ∈ sys.admissible (StdUniverse.{u} n), ∀ i : Fin n, V (stdAtom.{u} n i) = x i := by
  obtain ⟨V, hV, hVa⟩ := exists_admissible_eq_on_atoms sys (StdUniverse.{u} n)
    (fun a ↦ x ((stdAtomEquiv.{u} n).symm a))
  refine ⟨V, hV, fun i ↦ ?_⟩
  exact (hVa ⟨stdAtom.{u} n i, isAtom_stdAtom.{u} n i⟩).trans
    (congrArg x (stdAtomEquiv_symm_stdAtom.{u} n i))

end AtomicRichness

/-! ### Binary join and difference operations `opG`, `opK`, and `opGN` -/

section BinaryOperations

/-- Binary join composition operation `opG sys x y` induced by the two-atom deduction rule
`sys.D 2 _ 2`. -/
@[expose]
noncomputable def opG (sys : ValuationSystem.{u}) (x y : ℂ) : ℂ :=
  sys.D 2 (by norm_num) 2 (by norm_num) le_rfl
    (fun s ↦ if s.1 = stdAtom.{0} 2 0 then x else y)

lemma opG_def (sys : ValuationSystem.{u}) (x y : ℂ) :
    opG sys x y = sys.D 2 (by norm_num) 2 (by norm_num) le_rfl
      (fun s ↦ if s.1 = stdAtom.{0} 2 0 then x else y) := rfl

/-- Binary difference operation `opK sys z y` induced by the two-atom deduction rule
`sys.D 2 _ 1`. -/
@[expose]
noncomputable def opK (sys : ValuationSystem.{u}) (z y : ℂ) : ℂ :=
  sys.D 2 (by norm_num) 1 (by norm_num) (by norm_num)
    (fun s ↦ if s.1 = ⊤ then z else y)

lemma opK_def (sys : ValuationSystem.{u}) (z y : ℂ) :
    opK sys z y = sys.D 2 (by norm_num) 1 (by norm_num) (by norm_num)
      (fun s ↦ if s.1 = ⊤ then z else y) := rfl

private lemma stdUniverse_two_cases (s : StdUniverse.{0} 2) :
    s = ⊥ ∨ s = stdAtom.{0} 2 0 ∨ s = stdAtom.{0} 2 1 ∨ s = ⊤ := by
  by_cases h0 : ULift.up (0 : Fin 2) ∈ s <;> by_cases h1 : ULift.up (1 : Fin 2) ∈ s
  · right; right; right
    ext ⟨i⟩
    fin_cases i <;> simp [h0, h1]
  · right; left
    ext ⟨i⟩
    fin_cases i <;> simp [stdAtom_def, h0, h1]
  · right; right; left
    ext ⟨i⟩
    fin_cases i <;> simp [stdAtom_def, h0, h1]
  · left
    ext ⟨i⟩
    fin_cases i <;> simp [h0, h1]

private lemma stdAtom_two_zero_ne_one :
    stdAtom.{0} 2 0 ≠ stdAtom.{0} 2 1 := by
  intro h
  exact absurd (congrArg Fin.val (stdAtom_injective 2 h)) (by norm_num)

private lemma exists_val_two_atoms (sys : ValuationSystem.{u}) (x y : ℂ) :
    ∃ V ∈ sys.admissible (StdUniverse.{u} 2),
      V (stdAtom.{u} 2 0) = x ∧ V (stdAtom.{u} 2 1) = y := by
  obtain ⟨V, hV, hVa⟩ := exists_admissible_stdUniverse_atoms sys 2
    (fun i : Fin 2 ↦ if i = 0 then x else y)
  exact ⟨V, hV, by simpa using hVa 0, by simpa using hVa 1⟩

/-- On any finite Boolean universe, an admissible valuation evaluates the join of two disjoint
non-bottom statements via `opG`. -/
theorem val_sup_eq_opG_of_ne_bot (sys : ValuationSystem.{u}) {L : Type u} [BooleanAlgebra L]
    [Finite L] {V : L → ℂ} (hV : V ∈ sys.admissible L) {a b : L}
    (hab : Disjoint a b) (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    V (a ⊔ b) = opG sys (V a) (V b) := by
  let S := SyntacticSubuniverse.ofPairDisjoint hab
  let e : StdUniverse.{0} 2 ≃o S := SyntacticSubuniverse.ofPairDisjointOrderIso hab ha hb
  let V_S : S → ℂ := fun u ↦ V u.1
  have hV_S : V_S ∈ sys.admissible S := sys.restrict_subuniverse hV S
  have hcount : atomCount S = 2 := SyntacticSubuniverse.atomCount_ofPairDisjoint hab ha hb
  have hrank : rankOf (⊤ : S) = 2 := rankOf_top.trans hcount
  have he_top : e (stdLevelElem.{0} 2 2) = (⊤ : S) := by
    rw [stdLevelElem_self, map_top]
  change V_S (⊤ : S) = opG sys (V a) (V b)
  rw [opG_def]
  refine ded_of_orderIso sys hcount (by norm_num) hV_S e (by norm_num) le_rfl (⊤ : S) hrank he_top
    (fun s ↦ if s.1 = stdAtom.{0} 2 0 then V a else V b) (fun y ↦ ?_)
  have hy_not_top : y.1 ≠ ⊤ := by simpa [stdLevelElem_self] using y.2.1
  rcases stdUniverse_two_cases y.1 with hbot | h0 | h1 | htop
  · exact False.elim (y.2.2 hbot)
  · simp only [h0, ↓reduceIte]
    exact SyntacticSubuniverse.coe_ofPairDisjointOrderIso_zero hab ha hb ▸ rfl
  · have hne0 : y.1 ≠ stdAtom.{0} 2 0 := h1.symm ▸ stdAtom_two_zero_ne_one.symm
    simp only [hne0, ↓reduceIte]
    exact h1.symm ▸ (SyntacticSubuniverse.coe_ofPairDisjointOrderIso_one hab ha hb ▸ rfl)
  · exact False.elim (hy_not_top htop)

/-- On any finite Boolean universe, an admissible valuation recovers `V a` from `V (a ⊔ b)` and
`V b` for disjoint non-bottom `a, b` via `opK`. -/
theorem val_eq_opK_of_ne_bot (sys : ValuationSystem.{u}) {L : Type u} [BooleanAlgebra L]
    [Finite L] {V : L → ℂ} (hV : V ∈ sys.admissible L) {a b : L}
    (hab : Disjoint a b) (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    V a = opK sys (V (a ⊔ b)) (V b) := by
  let S := SyntacticSubuniverse.ofPairDisjoint hab
  let e : StdUniverse.{0} 2 ≃o S := SyntacticSubuniverse.ofPairDisjointOrderIso hab ha hb
  let V_S : S → ℂ := fun u ↦ V u.1
  have hV_S : V_S ∈ sys.admissible S := sys.restrict_subuniverse hV S
  have hcount : atomCount S = 2 := SyntacticSubuniverse.atomCount_ofPairDisjoint hab ha hb
  let sa : S := ⟨a, SyntacticSubuniverse.left_mem_ofPairDisjoint hab⟩
  have he_a : e (stdAtom.{0} 2 0) = sa :=
    Subtype.ext (SyntacticSubuniverse.coe_ofPairDisjointOrderIso_zero hab ha hb)
  have hsa_atom : IsAtom sa := he_a ▸ (e.isAtom_iff _).mpr (isAtom_stdAtom 2 0)
  have hrank : rankOf sa = 1 := rankOf_eq_one_iff.mpr hsa_atom
  have he_lvl : e (stdLevelElem.{0} 2 1) = sa := by
    rw [stdLevelElem_succ_one, he_a]
  change V_S sa = opK sys (V (a ⊔ b)) (V b)
  rw [opK_def]
  refine ded_of_orderIso sys hcount (by norm_num) hV_S e (by norm_num) (by norm_num)
    sa hrank he_lvl (fun s ↦ if s.1 = ⊤ then V (a ⊔ b) else V b) (fun y ↦ ?_)
  have hy_not_a0 : y.1 ≠ stdAtom.{0} 2 0 := by simpa [stdLevelElem_succ_one] using y.2.1
  rcases stdUniverse_two_cases y.1 with hbot | h0 | h1 | htop
  · exact False.elim (y.2.2 hbot)
  · exact False.elim (hy_not_a0 h0)
  · have hne_top : y.1 ≠ ⊤ := by
      intro h
      rw [h1] at h
      exact absurd (congrArg rankOf h) (by simp [rankOf_stdUniverse, stdAtom_def])
    simp only [hne_top, ↓reduceIte]
    exact h1.symm ▸ (SyntacticSubuniverse.coe_ofPairDisjointOrderIso_one hab ha hb ▸ rfl)
  · simp only [htop, ↓reduceIte]
    change V (e ⊤).1 = V (a ⊔ b)
    rw [map_top]
    rfl

/-- `opG sys` is commutative. -/
theorem opG_comm (sys : ValuationSystem.{u}) (x y : ℂ) :
    opG sys x y = opG sys y x := by
  obtain ⟨V, hV, hVa₀, hVa₁⟩ := exists_val_two_atoms sys x y
  have hd : Disjoint (stdAtom.{u} 2 0) (stdAtom.{u} 2 1) :=
    disjoint_stdAtom_of_ne.{u} 2 (by decide)
  have ha₀ : stdAtom.{u} 2 0 ≠ ⊥ := (isAtom_stdAtom.{u} 2 0).ne_bot
  have ha₁ : stdAtom.{u} 2 1 ≠ ⊥ := (isAtom_stdAtom.{u} 2 1).ne_bot
  calc opG sys x y
      = opG sys (V (stdAtom.{u} 2 0)) (V (stdAtom.{u} 2 1)) := by rw [hVa₀, hVa₁]
    _ = V (stdAtom.{u} 2 0 ⊔ stdAtom.{u} 2 1) :=
        (val_sup_eq_opG_of_ne_bot sys hV hd ha₀ ha₁).symm
    _ = V (stdAtom.{u} 2 1 ⊔ stdAtom.{u} 2 0) := by rw [sup_comm]
    _ = opG sys (V (stdAtom.{u} 2 1)) (V (stdAtom.{u} 2 0)) :=
        val_sup_eq_opG_of_ne_bot sys hV hd.symm ha₁ ha₀
    _ = opG sys y x := by rw [hVa₀, hVa₁]

/-- `opG sys` is associative. -/
theorem opG_assoc (sys : ValuationSystem.{u}) (x y z : ℂ) :
    opG sys (opG sys x y) z = opG sys x (opG sys y z) := by
  let a₀ := stdAtom.{u} 3 0
  let a₁ := stdAtom.{u} 3 1
  let a₂ := stdAtom.{u} 3 2
  obtain ⟨V, hV, hVa⟩ := exists_admissible_stdUniverse_atoms sys 3
    (fun i : Fin 3 ↦ if i = 0 then x else if i = 1 then y else z)
  have hVa₀ : V a₀ = x := by simpa [a₀] using hVa 0
  have hVa₁ : V a₁ = y := by simpa [a₁] using hVa 1
  have hVa₂ : V a₂ = z := by simpa [a₂] using hVa 2
  have ha₀ : a₀ ≠ ⊥ := (isAtom_stdAtom.{u} 3 0).ne_bot
  have ha₁ : a₁ ≠ ⊥ := (isAtom_stdAtom.{u} 3 1).ne_bot
  have ha₂ : a₂ ≠ ⊥ := (isAtom_stdAtom.{u} 3 2).ne_bot
  have hd01 : Disjoint a₀ a₁ := disjoint_stdAtom_of_ne.{u} 3 (by decide)
  have hd12 : Disjoint a₁ a₂ := disjoint_stdAtom_of_ne.{u} 3 (by decide)
  have hd02 : Disjoint a₀ a₂ := disjoint_stdAtom_of_ne.{u} 3 (by decide)
  have hd01_2 : Disjoint (a₀ ⊔ a₁) a₂ := Disjoint.sup_left hd02 hd12
  have hd0_12 : Disjoint a₀ (a₁ ⊔ a₂) := Disjoint.sup_right hd01 hd02
  have ha01 : a₀ ⊔ a₁ ≠ ⊥ := fun h ↦ ha₀ (le_bot_iff.mp (le_sup_left.trans_eq h))
  have ha12 : a₁ ⊔ a₂ ≠ ⊥ := fun h ↦ ha₁ (le_bot_iff.mp (le_sup_left.trans_eq h))
  calc opG sys (opG sys x y) z
      = opG sys (opG sys (V a₀) (V a₁)) (V a₂) := by rw [hVa₀, hVa₁, hVa₂]
    _ = opG sys (V (a₀ ⊔ a₁)) (V a₂) := by
        rw [val_sup_eq_opG_of_ne_bot sys hV hd01 ha₀ ha₁]
    _ = V ((a₀ ⊔ a₁) ⊔ a₂) := (val_sup_eq_opG_of_ne_bot sys hV hd01_2 ha01 ha₂).symm
    _ = V (a₀ ⊔ (a₁ ⊔ a₂)) := by rw [sup_assoc]
    _ = opG sys (V a₀) (V (a₁ ⊔ a₂)) := val_sup_eq_opG_of_ne_bot sys hV hd0_12 ha₀ ha12
    _ = opG sys (V a₀) (opG sys (V a₁) (V a₂)) := by
        rw [val_sup_eq_opG_of_ne_bot sys hV hd12 ha₁ ha₂]
    _ = opG sys x (opG sys y z) := by rw [hVa₀, hVa₁, hVa₂]

/-- Left-recovery identity `opK sys (opG sys x y) x = y`. -/
theorem opK_opG (sys : ValuationSystem.{u}) (x y : ℂ) :
    opK sys (opG sys x y) x = y := by
  obtain ⟨V, hV, hVa₀, hVa₁⟩ := exists_val_two_atoms sys x y
  have hd : Disjoint (stdAtom.{u} 2 0) (stdAtom.{u} 2 1) :=
    disjoint_stdAtom_of_ne.{u} 2 (by decide)
  have ha₀ : stdAtom.{u} 2 0 ≠ ⊥ := (isAtom_stdAtom.{u} 2 0).ne_bot
  have ha₁ : stdAtom.{u} 2 1 ≠ ⊥ := (isAtom_stdAtom.{u} 2 1).ne_bot
  calc opK sys (opG sys x y) x
      = opK sys (opG sys (V (stdAtom.{u} 2 0)) (V (stdAtom.{u} 2 1))) (V (stdAtom.{u} 2 0)) := by
          rw [hVa₀, hVa₁]
    _ = opK sys (V (stdAtom.{u} 2 0 ⊔ stdAtom.{u} 2 1)) (V (stdAtom.{u} 2 0)) := by
          rw [val_sup_eq_opG_of_ne_bot sys hV hd ha₀ ha₁]
    _ = opK sys (V (stdAtom.{u} 2 1 ⊔ stdAtom.{u} 2 0)) (V (stdAtom.{u} 2 0)) := by
          rw [sup_comm]
    _ = V (stdAtom.{u} 2 1) :=
          (val_eq_opK_of_ne_bot sys hV hd.symm ha₁ ha₀).symm
    _ = y := hVa₁

/-- Right-recovery identity `opK sys (opG sys x y) y = x`. -/
theorem opK_opG_right (sys : ValuationSystem.{u}) (x y : ℂ) :
    opK sys (opG sys x y) y = x := by
  rw [opG_comm]
  exact opK_opG sys y x

/-- `opG sys` is left-cancellative. -/
theorem opG_left_cancel (sys : ValuationSystem.{u}) {x y z : ℂ}
    (h : opG sys x y = opG sys x z) : y = z := by
  calc y = opK sys (opG sys x y) x := (opK_opG sys x y).symm
    _ = opK sys (opG sys x z) x := by rw [h]
    _ = z := opK_opG sys x z

/-- `opG sys` is right-cancellative. -/
theorem opG_right_cancel (sys : ValuationSystem.{u}) {x y z : ℂ}
    (h : opG sys x z = opG sys y z) : x = y :=
  opG_left_cancel sys ((opG_comm sys z x).trans (h.trans (opG_comm sys y z)))

private lemma opG_tau_phi (sys : ValuationSystem.{u}) :
    opG sys sys.τ sys.φ = sys.τ := by
  classical
  let a₀ := stdAtom.{u} 2 0
  let a₁ := stdAtom.{u} 2 1
  let h₀ : BoundedLatticeHom (StdUniverse.{u} 2) Bool := atomTruthHom (isAtom_stdAtom.{u} 2 0)
  let V₀ : StdUniverse.{u} 2 → ℂ := fun s ↦ if h₀ s then sys.τ else sys.φ
  have hrange : Set.range V₀ ⊆ {sys.τ, sys.φ} := by
    rintro _ ⟨s, rfl⟩
    dsimp only [V₀]
    split_ifs <;> simp
  have hV₀ : V₀ ∈ sys.admissible (StdUniverse.{u} 2) :=
    (sys.principle1_twoValued V₀ hrange).mpr
      ⟨fun s ↦ h₀ s, isClassicalTruthAssignment_of_hom h₀, fun _ ↦ rfl⟩
  have hVa₀ : V₀ a₀ = sys.τ := by
    dsimp only [V₀, h₀, a₀]
    rw [atomTruthHom_apply]
    simp
  have hVa₁ : V₀ a₁ = sys.φ := by
    dsimp only [V₀, h₀, a₁]
    rw [atomTruthHom_apply]
    have hnot : ¬ a₀ ≤ a₁ := by
      intro hle
      have heq : a₀ = a₁ :=
        (isAtom_stdAtom.{u} 2 1).le_iff_eq (isAtom_stdAtom.{u} 2 0).ne_bot |>.mp hle
      exact (stdAtom_injective.{u} 2).ne (by decide) heq
    simp [a₀, a₁, hnot]
  have hVsup : V₀ (a₀ ⊔ a₁) = sys.τ := by
    dsimp only [V₀]
    have hsup : h₀ (a₀ ⊔ a₁) = true := by
      rw [map_sup]
      dsimp only [h₀]
      rw [atomTruthHom_apply, atomTruthHom_apply]
      simp [a₀]
    simp [hsup]
  have hd : Disjoint a₀ a₁ := disjoint_stdAtom_of_ne.{u} 2 (by decide)
  have ha₀ : a₀ ≠ ⊥ := (isAtom_stdAtom.{u} 2 0).ne_bot
  have ha₁ : a₁ ≠ ⊥ := (isAtom_stdAtom.{u} 2 1).ne_bot
  calc opG sys sys.τ sys.φ
      = opG sys (V₀ a₀) (V₀ a₁) := by rw [hVa₀, hVa₁]
    _ = V₀ (a₀ ⊔ a₁) := (val_sup_eq_opG_of_ne_bot sys hV₀ hd ha₀ ha₁).symm
    _ = sys.τ := hVsup

/-- `sys.φ` is a right neutral element for `opG sys`. -/
theorem opG_phi_right (sys : ValuationSystem.{u}) (x : ℂ) :
    opG sys x sys.φ = x := by
  have hφτ : opG sys sys.φ sys.τ = sys.τ :=
    (opG_comm sys sys.φ sys.τ).trans (opG_tau_phi sys)
  have heq : opG sys (opG sys x sys.φ) sys.τ = opG sys x sys.τ := by
    calc opG sys (opG sys x sys.φ) sys.τ
        = opG sys x (opG sys sys.φ sys.τ) := opG_assoc sys x sys.φ sys.τ
      _ = opG sys x sys.τ := by rw [hφτ]
  exact opG_right_cancel sys heq

/-- `sys.φ` is a left neutral element for `opG sys`. -/
theorem opG_phi_left (sys : ValuationSystem.{u}) (x : ℂ) :
    opG sys sys.φ x = x :=
  (opG_comm sys sys.φ x).trans (opG_phi_right sys x)

/-- On any finite Boolean universe, an admissible valuation evaluates the join of any two disjoint
statements via `opG`. -/
theorem val_sup_eq_opG (sys : ValuationSystem.{u}) {L : Type u} [BooleanAlgebra L] [Finite L]
    {V : L → ℂ} (hV : V ∈ sys.admissible L) {a b : L} (hab : Disjoint a b) :
    V (a ⊔ b) = opG sys (V a) (V b) := by
  by_cases ha : a = ⊥
  · subst ha
    rw [bot_sup_eq, sys.principle1_bot hV, opG_phi_left]
  · by_cases hb : b = ⊥
    · subst hb
      rw [sup_bot_eq, sys.principle1_bot hV, opG_phi_right]
    · exact val_sup_eq_opG_of_ne_bot sys hV hab ha hb

/-- Left translation `x ↦ opG sys x y` is surjective on `ℂ`. -/
theorem opG_surj_left (sys : ValuationSystem.{u}) (y z : ℂ) :
    ∃ x : ℂ, opG sys x y = z := by
  classical
  let a := stdAtom.{u} 2 0
  let b := stdAtom.{u} 2 1
  have ha : IsAtom a := isAtom_stdAtom.{u} 2 0
  have hb : b ≠ ⊥ := (isAtom_stdAtom.{u} 2 1).ne_bot
  have hab : Disjoint a b := disjoint_stdAtom_of_ne.{u} 2 (by decide)
  let S : Set (StdUniverse.{u} 2) := {⊥, b, a ⊔ b}
  have hbot : ⊥ ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have habS : a ⊔ b ∈ S := by simp [S]
  have hab_ne_bot : a ⊔ b ≠ ⊥ := fun h ↦ ha.ne_bot (le_bot_iff.mp (le_sup_left.trans_eq h))
  have hab_ne_b : a ⊔ b ≠ b := by
    intro h
    have hale : a ≤ b := le_sup_left.trans_eq h
    exact ha.ne_bot (le_bot_iff.mp ((le_inf le_rfl hale).trans hab.le_bot))
  let p : S → ℂ := fun s ↦
    if s.1 = ⊥ then sys.φ else if s.1 = b then y else z
  have hp_bot : p ⟨⊥, hbot⟩ = sys.φ := ite_eq_left rfl
  have hp_b : p ⟨b, hbS⟩ = y :=
    (ite_eq_right hb).trans (ite_eq_left rfl)
  have hp_ab : p ⟨a ⊔ b, habS⟩ = z :=
    (ite_eq_right hab_ne_bot).trans (ite_eq_right hab_ne_b)
  have hS : IsIndependentPartialDomain (StdUniverse.{u} 2) S :=
    isIndependentPartialDomain_twoAtom_chain ha hb hab
  have hp_cons : IsConsistentPartialValuation sys.φ sys.D S hbot p :=
    hS.isConsistentPartialValuation sys.φ sys.D hbot hp_bot
  obtain ⟨V, hV, hVp⟩ := sys.principle4_realisability S hbot p hS hp_cons
  refine ⟨V a, ?_⟩
  have hVb : V b = y := (hVp ⟨b, hbS⟩).trans hp_b
  have hVab : V (a ⊔ b) = z := (hVp ⟨a ⊔ b, habS⟩).trans hp_ab
  calc opG sys (V a) y
      = opG sys (V a) (V b) := by rw [hVb]
    _ = V (a ⊔ b) := (val_sup_eq_opG sys hV hab).symm
    _ = z := hVab

/-- Right translation `y ↦ opG sys x y` is surjective on `ℂ`. -/
theorem opG_surj_right (sys : ValuationSystem.{u}) (x z : ℂ) :
    ∃ y : ℂ, opG sys x y = z := by
  obtain ⟨y, hy⟩ := opG_surj_left sys x z
  exact ⟨y, (opG_comm sys x y).trans hy⟩

/-- Every element `y : ℂ` admits an additive inverse `y'` with respect to `(opG sys, sys.φ)`. -/
theorem exists_opG_inv (sys : ValuationSystem.{u}) (y : ℂ) :
    ∃ y' : ℂ, opG sys y' y = sys.φ :=
  opG_surj_left sys y sys.φ

/-- Iterated `n`-fold composition `opGN sys n x` of `x` under `opG sys`, with `opGN sys 0 x = sys.φ`
and `opGN sys (n + 1) x = opG sys x (opGN sys n x)`. -/
@[expose]
noncomputable def opGN (sys : ValuationSystem.{u}) : ℕ → ℂ → ℂ
  | 0, _ => sys.φ
  | n + 1, x => opG sys x (opGN sys n x)

@[simp]
theorem opGN_zero (sys : ValuationSystem.{u}) (x : ℂ) : opGN sys 0 x = sys.φ := rfl

@[simp]
theorem opGN_succ (sys : ValuationSystem.{u}) (n : ℕ) (x : ℂ) :
    opGN sys (n + 1) x = opG sys x (opGN sys n x) := rfl

theorem opGN_one (sys : ValuationSystem.{u}) (x : ℂ) : opGN sys 1 x = x :=
  opG_phi_right sys x

@[simp]
theorem opGN_phi (sys : ValuationSystem.{u}) (n : ℕ) : opGN sys n sys.φ = sys.φ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [opGN_succ sys, ih, opG_phi_right sys]

/-- Additivity of `opGN` in the iteration count: `opGN sys (m + n) x = opG sys (opGN sys m x)
(opGN sys n x)`. -/
theorem opGN_add (sys : ValuationSystem.{u}) (m n : ℕ) (x : ℂ) :
    opGN sys (m + n) x = opG sys (opGN sys m x) (opGN sys n x) := by
  induction m with
  | zero => rw [zero_add, opGN_zero sys, opG_phi_left sys]
  | succ m ih =>
    rw [Nat.succ_add, opGN_succ sys, ih, ← opG_assoc sys, ← opGN_succ sys]

private lemma top_val_eq_opGN_of_atoms (sys : ValuationSystem.{u}) (n : ℕ)
    {V : SyntacticSubuniverse.relativeUniverse (⊤ : StdUniverse.{u} n) → ℂ}
    (hV : V ∈ sys.admissible _) {x : ℂ}
    (hx : ∀ i : Fin n, V ⟨stdAtom.{u} n i,
      (SyntacticSubuniverse.mem_relativeUniverse_iff_le ⊤ _).mpr le_top⟩ = x) :
    V ⊤ = opGN sys n x := by
  let L := StdUniverse.{u} n
  let R := SyntacticSubuniverse.relativeUniverse (⊤ : L)
  let lvl : ℕ → R := fun k ↦
    ⟨stdLevelElem.{u} n k, (SyntacticSubuniverse.mem_relativeUniverse_iff_le (⊤ : L) _).mpr le_top⟩
  let atm : Fin n → R := fun i ↦
    ⟨stdAtom.{u} n i, (SyntacticSubuniverse.mem_relativeUniverse_iff_le (⊤ : L) _).mpr le_top⟩
  have hlvl_k : ∀ k : ℕ, k ≤ n → V (lvl k) = opGN sys k x := by
    intro k
    induction k with
    | zero =>
      intro _
      have hbot : lvl 0 = ⊥ := Subtype.ext (stdLevelElem_zero.{u} n)
      rw [hbot, sys.principle1_bot hV, opGN_zero]
    | succ k ih =>
      intro hk
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      have hsup : lvl (k + 1) = lvl k ⊔ atm ⟨k, hk_lt⟩ :=
        Subtype.ext (stdLevelElem_succ.{u} n k hk_lt)
      have hdisj_fin : Disjoint (stdLevelElem.{u} n k) (stdAtom.{u} n ⟨k, hk_lt⟩) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rw [mem_stdLevelElem] at hu1
        rw [mem_stdAtom] at hu2
        subst hu2
        exact Nat.lt_irrefl k hu1
      have hdisj : Disjoint (lvl k) (atm ⟨k, hk_lt⟩) := by
        rw [disjoint_iff]
        exact Subtype.ext (Finset.disjoint_iff_inter_eq_empty.mp hdisj_fin)
      rw [hsup, val_sup_eq_opG sys hV hdisj, ih hk_lt.le, hx ⟨k, hk_lt⟩, opG_comm, opGN_succ]
  have htop : (⊤ : R) = lvl n := Subtype.ext (stdLevelElem_self.{u} n).symm
  rw [htop]
  exact hlvl_k n le_rfl

/-- For every `n ≥ 1` and `y : ℂ`, there exists a unique `x : ℂ` such that `opGN sys n x = y`
(divisibility and torsion-freeness of `opG sys`). -/
theorem existsUnique_opGN (sys : ValuationSystem.{u}) (n : ℕ) (hn : 1 ≤ n) (y : ℂ) :
    ∃! x : ℂ, opGN sys n x = y := by
  let L := StdUniverse.{u} n
  let R := SyntacticSubuniverse.relativeUniverse (⊤ : L)
  have htop_ne : (⊤ : L) ≠ ⊥ := by
    intro hbot
    have ha := (isAtom_stdAtom.{u} n ⟨0, hn⟩).ne_bot
    exact ha (le_bot_iff.mp (hbot ▸ le_top))
  obtain ⟨V₀, ⟨hV₀, hV₀_top, hV₀_sym⟩, hV₀_uniq⟩ := sys.principle5_symmetry (⊤ : L) htop_ne y
  let atm : Fin n → R := fun i ↦
    ⟨stdAtom.{u} n i, (SyntacticSubuniverse.mem_relativeUniverse_iff_le (⊤ : L) _).mpr le_top⟩
  have hatm_atom : ∀ i : Fin n, IsAtom (atm i) := fun i ↦
    (SyntacticSubuniverse.isAtom_coe_relativeUniverse (atm i)).mpr (isAtom_stdAtom.{u} n i)
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨V₀ (atm i₀), ?_, ?_⟩
  · have hatm_eq : ∀ i : Fin n, V₀ (atm i) = V₀ (atm i₀) := fun i ↦
      hV₀_sym (atm i) (atm i₀) (hatm_atom i) (hatm_atom i₀)
    exact (top_val_eq_opGN_of_atoms sys n hV₀ hatm_eq).symm.trans hV₀_top
  · intro x hx
    obtain ⟨Vx, hVx, hVx_atoms⟩ := exists_admissible_eq_on_atoms sys R (fun _ ↦ x)
    have hVx_top : Vx ⊤ = y := by
      have hatm_x : ∀ i : Fin n, Vx (atm i) = x := fun i ↦ hVx_atoms ⟨atm i, hatm_atom i⟩
      exact (top_val_eq_opGN_of_atoms sys n hVx hatm_x).trans hx
    have hVx_sym : ∀ a b : R, IsAtom a → IsAtom b → Vx a = Vx b := fun a b ha hb ↦ by
      rw [hVx_atoms ⟨a, ha⟩, hVx_atoms ⟨b, hb⟩]
    have hVx_eq : Vx = V₀ := hV₀_uniq Vx ⟨hVx, hVx_top, hVx_sym⟩
    calc x = Vx (atm i₀) := (hVx_atoms ⟨atm i₀, hatm_atom i₀⟩).symm
      _ = V₀ (atm i₀) := by rw [hVx_eq]

/-- For every `n ≥ 1`, `opGN sys n` is injective. -/
theorem opGN_injective (sys : ValuationSystem.{u}) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (opGN sys n) := by
  intro x₁ x₂ h
  obtain ⟨_, _, huniq⟩ := existsUnique_opGN sys n hn (opGN sys n x₂)
  exact (huniq x₁ h).trans (huniq x₂ rfl).symm

/-- For every `n ≥ 1`, `opGN sys n x = sys.φ` if and only if `x = sys.φ` (torsion-freeness). -/
theorem opGN_eq_phi_iff (sys : ValuationSystem.{u}) {n : ℕ} (hn : 1 ≤ n) (x : ℂ) :
    opGN sys n x = sys.φ ↔ x = sys.φ := by
  refine ⟨fun h ↦ opGN_injective sys hn (h.trans (opGN_phi sys n).symm), fun h ↦ ?_⟩
  rw [h, opGN_phi]

end BinaryOperations

/-! ### `ℚ`-vector space structure on `ValCarrier` and Theorem 1 -/

section AdditivityTheorem

/-- Type copy of `ℂ` carrying the divisible torsion-free abelian group and `ℚ`-vector space
structure induced by `(ℂ, opG sys, sys.φ)`. -/
@[ext]
structure ValCarrier (sys : ValuationSystem.{u}) : Type where
  /-- The underlying complex valuation value. -/
  val : ℂ

/-- Canonical equivalence between `ValCarrier sys` and `ℂ`. -/
@[expose]
def valCarrierEquivComplex (sys : ValuationSystem.{u}) : ValCarrier sys ≃ ℂ where
  toFun := ValCarrier.val
  invFun := ValCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instAddCommMonoidValCarrier (sys : ValuationSystem.{u}) :
    AddCommMonoid (ValCarrier sys) where
  zero := ⟨sys.φ⟩
  add x y := ⟨opG sys x.val y.val⟩
  nsmul n x := ⟨opGN sys n x.val⟩
  nsmul_zero _ := rfl
  nsmul_succ n x := ValCarrier.ext (opG_comm sys x.val (opGN sys n x.val))
  add_assoc x y z := ValCarrier.ext (opG_assoc sys x.val y.val z.val)
  zero_add x := ValCarrier.ext (opG_phi_left sys x.val)
  add_zero x := ValCarrier.ext (opG_phi_right sys x.val)
  add_comm x y := ValCarrier.ext (opG_comm sys x.val y.val)

noncomputable instance instNegValCarrier (sys : ValuationSystem.{u}) :
    Neg (ValCarrier sys) where
  neg x := ⟨(exists_opG_inv sys x.val).choose⟩

noncomputable instance instAddCommGroupValCarrier (sys : ValuationSystem.{u}) :
    AddCommGroup (ValCarrier sys) where
  __ := instAddCommMonoidValCarrier sys
  __ := instNegValCarrier sys
  zsmul := zsmulRec
  neg_add_cancel x := ValCarrier.ext (exists_opG_inv sys x.val).choose_spec

@[simp]
theorem valCarrier_zero_val (sys : ValuationSystem.{u}) :
    (0 : ValCarrier sys).val = sys.φ := rfl

@[simp]
theorem valCarrier_add_val (sys : ValuationSystem.{u}) (x y : ValCarrier sys) :
    (x + y).val = opG sys x.val y.val := rfl

@[simp]
theorem valCarrier_nsmul_val (sys : ValuationSystem.{u}) (n : ℕ) (x : ValCarrier sys) :
    (n • x).val = opGN sys n x.val := rfl

instance instHasUniqueDivValCarrier (sys : ValuationSystem.{u}) :
    HasUniqueDiv (ValCarrier sys) where
  nsmul_right_injective n hn x y hxy :=
    ValCarrier.ext (x := x) (y := y)
      (opGN_injective sys (n := n) (Nat.pos_of_ne_zero hn) (congrArg ValCarrier.val hxy))

noncomputable instance instDivisibleByNatValCarrier (sys : ValuationSystem.{u}) :
    DivisibleBy (ValCarrier sys) ℕ :=
  divisibleByOfSMulRightSurj (ValCarrier sys) ℕ fun {n} hn y ↦ by
    obtain ⟨x, hx, _⟩ := existsUnique_opGN sys n (Nat.pos_of_ne_zero hn) y.val
    exact ⟨⟨x⟩, ValCarrier.ext hx⟩

noncomputable instance instSMulRatValCarrier (sys : ValuationSystem.{u}) :
    SMul ℚ (ValCarrier sys) where
  smul q x := DivisibleBy.div (q.num • x) q.den

noncomputable instance instModuleRatValCarrier (sys : ValuationSystem.{u}) :
    Module ℚ (ValCarrier sys) :=
  (DivisibleHull.coe_injective (M := ValCarrier sys)).module ℚ
    (DivisibleHull.coeAddMonoidHom (ValCarrier sys))
    (fun q x ↦ by
      let d : ℕ+ := ⟨q.den, q.den_pos⟩
      calc DivisibleHull.mk (DivisibleBy.div (q.num • x) q.den) 1
          = DivisibleHull.mk (q.num • x) d := by
              rw [DivisibleHull.mk_eq_mk_iff_smul_eq_smul]
              change q.den • DivisibleBy.div (q.num • x) q.den = 1 • (q.num • x)
              rw [one_smul]
              exact DivisibleBy.div_cancel (q.num • x) q.den_nz
        _ = DivisibleHull.mk (q.num • x) (d * 1) := by
              rw [mul_one]
        _ = q • DivisibleHull.mk x 1 :=
              (DivisibleHull.qsmul_mk q x 1).symm)

/-- The `ℚ`-vector space `ValCarrier sys` has dimension equal to the continuum. -/
theorem rank_valCarrier (sys : ValuationSystem.{u}) :
    Module.rank ℚ (ValCarrier sys) = Cardinal.continuum := by
  have hmk : Cardinal.mk (ValCarrier sys) = Cardinal.continuum :=
    (Cardinal.mk_congr (valCarrierEquivComplex sys)).trans Cardinal.mk_complex
  refine (Module.Free.rank_eq_mk_of_infinite_lt ℚ (ValCarrier sys) ?_).trans hmk
  simpa [hmk] using Cardinal.aleph0_lt_continuum

/-- `ValCarrier sys` and `ℂ` are isomorphic as `ℚ`-vector spaces. -/
theorem nonempty_linearEquiv_valCarrier (sys : ValuationSystem.{u}) :
    Nonempty (ValCarrier sys ≃ₗ[ℚ] ℂ) :=
  Module.nonempty_linearEquiv_iff_rank_eq.mpr
    ((rank_valCarrier sys).trans Complex.rank_rat_complex.symm)

/-- **Additivity Theorem**: for any valuation system `sys`, there exists a bijective
pre-probability mapping `ϕ : ℂ → ℂ` with `ϕ sys.φ = 0` and `ϕ (opG sys x y) = ϕ x + ϕ y`, such
that `ϕ ∘ V` is a pre-probability on every finite Boolean universe for every admissible
valuation `V`. -/
theorem exists_preProbabilityMapping (sys : ValuationSystem.{u}) :
    ∃ ϕ : ℂ → ℂ,
      IsPreProbabilityMapping sys ϕ ∧
      ϕ sys.φ = 0 ∧
      ∀ x y : ℂ, ϕ (opG sys x y) = ϕ x + ϕ y := by
  obtain ⟨e⟩ := nonempty_linearEquiv_valCarrier sys
  let ϕ : ℂ → ℂ := fun z ↦ e ⟨z⟩
  have hbij : Function.Bijective ϕ :=
    e.bijective.comp (valCarrierEquivComplex sys).symm.bijective
  have hphi : ϕ sys.φ = 0 := by
    change e (0 : ValCarrier sys) = 0
    exact map_zero e
  have hopG : ∀ x y : ℂ, ϕ (opG sys x y) = ϕ x + ϕ y := fun x y ↦ by
    change e (⟨x⟩ + ⟨y⟩) = e ⟨x⟩ + e ⟨y⟩
    exact map_add e ⟨x⟩ ⟨y⟩
  refine ⟨ϕ, ⟨hbij, fun L _ _ V hV ↦ ?_⟩, hphi, hopG⟩
  refine IsAdditiveValuation.isPreProbability ⟨?_, fun {s t} hst ↦ ?_⟩
  · change ϕ (V ⊥) = 0
    rw [sys.principle1_bot hV, hphi]
  · change ϕ (V (s ⊔ t)) = ϕ (V s) + ϕ (V t)
    rw [val_sup_eq_opG sys hV hst, hopG]

end AdditivityTheorem

/-! ### Gauge freedom of pre-probability mappings and invariant valuation -/

section GaugeFreedom

/-- Every pre-probability mapping transforms `opG sys` into ordinary complex addition. -/
theorem IsPreProbabilityMapping.map_opG {sys : ValuationSystem.{u}} {ϕ : ℂ → ℂ}
    (hϕ : IsPreProbabilityMapping sys ϕ) (x y : ℂ) :
    ϕ (opG sys x y) = ϕ x + ϕ y := by
  obtain ⟨V, hV, hVa₀, hVa₁⟩ := exists_val_two_atoms sys x y
  have hd : Disjoint (stdAtom.{u} 2 0) (stdAtom.{u} 2 1) :=
    disjoint_stdAtom_of_ne.{u} 2 (by decide)
  have hpre : IsPreProbability (StdUniverse.{u} 2) (ϕ ∘ V) := hϕ.2 (StdUniverse.{u} 2) V hV
  calc ϕ (opG sys x y)
      = ϕ (opG sys (V (stdAtom.{u} 2 0)) (V (stdAtom.{u} 2 1))) := by rw [hVa₀, hVa₁]
    _ = ϕ (V (stdAtom.{u} 2 0 ⊔ stdAtom.{u} 2 1)) := by rw [val_sup_eq_opG sys hV hd]
    _ = (ϕ ∘ V) (stdAtom.{u} 2 0 ⊔ stdAtom.{u} 2 1) := rfl
    _ = (ϕ ∘ V) (stdAtom.{u} 2 0) + (ϕ ∘ V) (stdAtom.{u} 2 1) :=
          hpre.map_sup_of_disjoint hd
    _ = ϕ x + ϕ y := by simp [hVa₀, hVa₁]

/-- Every pre-probability mapping sends `sys.φ` to `0`. -/
theorem IsPreProbabilityMapping.map_phi {sys : ValuationSystem.{u}} {ϕ : ℂ → ℂ}
    (hϕ : IsPreProbabilityMapping sys ϕ) :
    ϕ sys.φ = 0 := by
  obtain ⟨V, hV, _⟩ := exists_admissible_stdUniverse_atoms sys 1 (fun _ ↦ 0)
  have hpre : IsPreProbability (StdUniverse.{u} 1) (ϕ ∘ V) := hϕ.2 (StdUniverse.{u} 1) V hV
  calc ϕ sys.φ
      = ϕ (V ⊥) := by rw [sys.principle1_bot hV]
    _ = (ϕ ∘ V) ⊥ := rfl
    _ = 0 := hpre.map_bot

/-- Post-composing a pre-probability mapping with an `a`-function yields a pre-probability
mapping. -/
theorem isPreProbabilityMapping_comp_aFunction {sys : ValuationSystem.{u}} {ϕ : ℂ → ℂ}
    (hϕ : IsPreProbabilityMapping sys ϕ) {a : ℂ → ℂ} (ha : IsAFunction a) :
    IsPreProbabilityMapping sys (a ∘ ϕ) :=
  ⟨ha.1.comp hϕ.1, fun L _ _ V hV ↦ (hϕ.2 L V hV).comp_aFunction ha⟩

/-- Any two pre-probability mappings for `sys` differ by post-composition with a unique
`a`-function. -/
theorem unique_preProbabilityMapping_up_to_aFunction {sys : ValuationSystem.{u}}
    {ϕ₁ ϕ₂ : ℂ → ℂ} (h₁ : IsPreProbabilityMapping sys ϕ₁)
    (h₂ : IsPreProbabilityMapping sys ϕ₂) :
    ∃! a : ℂ → ℂ, IsAFunction a ∧ ∀ x : ℂ, ϕ₂ x = a (ϕ₁ x) := by
  let e₁ : ℂ ≃ ℂ := Equiv.ofBijective ϕ₁ h₁.1
  let a : ℂ → ℂ := fun u ↦ ϕ₂ (e₁.symm u)
  have he₁_symm : ∀ x : ℂ, e₁.symm (ϕ₁ x) = x := fun x ↦ e₁.symm_apply_apply x
  have he₁_apply : ∀ u : ℂ, ϕ₁ (e₁.symm u) = u := fun u ↦ e₁.apply_symm_apply u
  refine ⟨a, ⟨⟨h₂.1.comp e₁.symm.bijective, fun u v ↦ ?_⟩, fun x ↦ ?_⟩, fun a' ⟨_, ha'⟩ ↦ ?_⟩
  · have hadd : ϕ₁ (opG sys (e₁.symm u) (e₁.symm v)) = u + v := by
      rw [h₁.map_opG, he₁_apply u, he₁_apply v]
    have hinv : e₁.symm (u + v) = opG sys (e₁.symm u) (e₁.symm v) := by
      rw [← hadd, he₁_symm]
    dsimp only [a]
    rw [hinv, h₂.map_opG]
  · dsimp only [a]
    rw [he₁_symm]
  · ext u
    calc a' u = a' (ϕ₁ (e₁.symm u)) := by rw [he₁_apply u]
      _ = ϕ₂ (e₁.symm u) := (ha' (e₁.symm u)).symm
      _ = a u := rfl

/-- For the degenerate invariant valuation `V s = sys.φ` (`∀ s`), every induced pre-probability
`ϕ ∘ V` is identically zero. -/
theorem invariant_valuation_preProbability_zero {sys : ValuationSystem.{u}} {L : Type u}
    [BooleanAlgebra L] [Finite L] {V : L → ℂ} (hV : V ∈ sys.admissible L)
    (hinv : ∀ s : L, V s = sys.φ) {ϕ : ℂ → ℂ} (hϕ : IsPreProbabilityMapping sys ϕ)
    (s : L) :
    (ϕ ∘ V) s = 0 := by
  have hbot : (ϕ ∘ V) ⊥ = 0 := (hϕ.2 L V hV).map_bot
  have hVs : V s = V ⊥ := (hinv s).trans (sys.principle1_bot hV).symm
  calc (ϕ ∘ V) s
      = ϕ (V s) := rfl
    _ = ϕ (V ⊥) := by rw [hVs]
    _ = (ϕ ∘ V) ⊥ := rfl
    _ = 0 := hbot

/-- On the degenerate invariant valuation `V s = sys.φ`, post-composition with any `a`-function
leaves the induced pre-probability `ϕ ∘ V` unchanged. -/
theorem invariant_valuation_comp_aFunction {sys : ValuationSystem.{u}} {L : Type u}
    [BooleanAlgebra L] [Finite L] {V : L → ℂ} (hV : V ∈ sys.admissible L)
    (hinv : ∀ s : L, V s = sys.φ) {ϕ : ℂ → ℂ} (hϕ : IsPreProbabilityMapping sys ϕ)
    {a : ℂ → ℂ} (ha : IsAFunction a) (s : L) :
    (a ∘ ϕ ∘ V) s = (ϕ ∘ V) s := by
  have h0 : (ϕ ∘ V) s = 0 := invariant_valuation_preProbability_zero hV hinv hϕ s
  change a ((ϕ ∘ V) s) = (ϕ ∘ V) s
  rw [h0, ha.map_zero]

/-- Intended-domain non-vacuity witness: the identity map `id : ℂ → ℂ` is a pre-probability
mapping for `standardValuationSystem`. -/
theorem isPreProbabilityMapping_standardValuationSystem_id :
    IsPreProbabilityMapping standardValuationSystem.{u} id :=
  ⟨Function.bijective_id, fun _ _ _ _ hV ↦ hV.isPreProbability⟩

/-- The degenerate all-`φ` valuation `fun _ ↦ sys.φ` is admissible on every finite Boolean
universe `L`, corresponding to the degenerate all-false classical truth assignment
(`main.tex:923–926`). -/
theorem admissible_const_phi (sys : ValuationSystem.{u}) (L : Type u)
    [BooleanAlgebra L] [Finite L] :
    (fun _ : L ↦ sys.φ) ∈ sys.admissible L := by
  have hrange : Set.range (fun _ : L ↦ sys.φ) ⊆ {sys.τ, sys.φ} := by
    rintro _ ⟨_, rfl⟩
    exact Or.inr rfl
  exact (sys.principle1_twoValued (fun _ : L ↦ sys.φ) hrange).mpr
    ⟨fun _ ↦ false, isClassicalTruthAssignment_false L, fun _ ↦ rfl⟩

private lemma isAFunction_const_mul {c : ℂ} (hc : c ≠ 0) :
    IsAFunction (fun z : ℂ ↦ c * z) :=
  ⟨⟨fun _ _ h ↦ mul_left_cancel₀ hc h,
    fun w ↦ ⟨c⁻¹ * w, by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]⟩⟩,
    fun x y ↦ mul_add c x y⟩

/-- The degenerate all-`φ` valuation is the unique admissible valuation whose induced
pre-probability representation `ϕ ∘ V` is invariant under all `a`-functions
(`main.tex:923–930`). -/
theorem invariant_valuation_iff {sys : ValuationSystem.{u}} {L : Type u}
    [BooleanAlgebra L] [Finite L] {V : L → ℂ} (hV : V ∈ sys.admissible L)
    {ϕ : ℂ → ℂ} (hϕ : IsPreProbabilityMapping sys ϕ) :
    (∀ a : ℂ → ℂ, IsAFunction a → a ∘ ϕ ∘ V = ϕ ∘ V) ↔ ∀ s : L, V s = sys.φ := by
  refine ⟨fun hinv s ↦ ?_, fun hconst a ha ↦
    funext fun s ↦ invariant_valuation_comp_aFunction hV hconst hϕ ha s⟩
  have h2 : IsAFunction (fun z : ℂ ↦ (2 : ℂ) * z) := isAFunction_const_mul two_ne_zero
  have heq : (2 : ℂ) * ϕ (V s) = ϕ (V s) := congrFun (hinv _ h2) s
  have hzero : ϕ (V s) = 0 := by
    have hsub : ((2 : ℂ) - 1) * ϕ (V s) = 0 := by
      calc ((2 : ℂ) - 1) * ϕ (V s) = (2 : ℂ) * ϕ (V s) - ϕ (V s) := by ring
        _ = 0 := sub_eq_zero.mpr heq
    have h21 : (2 : ℂ) - 1 = 1 := by norm_num
    rw [h21, one_mul] at hsub
    exact hsub
  exact hϕ.1.1 (hzero.trans hϕ.map_phi.symm)

/-- Whenever a valuation `V` takes at least one value different from `sys.φ`, post-composition
with `a`-functions produces infinitely many distinct pre-probabilities `a ∘ ϕ ∘ V`
(`main.tex:928–929`). -/
theorem infinite_preProbabilities_of_exists_ne_phi {sys : ValuationSystem.{u}} {L : Type u}
    {V : L → ℂ} (hne : ∃ s : L, V s ≠ sys.φ)
    {ϕ : ℂ → ℂ} (hϕ : IsPreProbabilityMapping sys ϕ) :
    {R : L → ℂ | ∃ a : ℂ → ℂ, IsAFunction a ∧ R = a ∘ ϕ ∘ V}.Infinite := by
  obtain ⟨s, hs⟩ := hne
  have hϕs : ϕ (V s) ≠ 0 := fun h0 ↦ hs (hϕ.1.1 (h0.trans hϕ.map_phi.symm))
  let f : ℕ → (L → ℂ) := fun n t ↦ ((n + 1 : ℕ) : ℂ) * ϕ (V t)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro m n hmn
    have hval : ((m + 1 : ℕ) : ℂ) * ϕ (V s) = ((n + 1 : ℕ) : ℂ) * ϕ (V s) := congrFun hmn s
    have hcast : ((m + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) := mul_right_cancel₀ hϕs hval
    have hnat : m + 1 = n + 1 := Nat.cast_injective hcast
    omega
  · intro n
    have hne0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact ⟨fun z ↦ ((n + 1 : ℕ) : ℂ) * z, isAFunction_const_mul hne0, rfl⟩

end GaugeFreedom

end Papers.arxiv_2602_12334
