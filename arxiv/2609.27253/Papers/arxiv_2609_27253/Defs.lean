module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yibo Gao, Yulin Peng, Hanlin Xu, "Bounded
   joins of biclosed sets", arXiv:2609.27253, https://arxiv.org/abs/2609.27253v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.GroupTheory.Coxeter.BruhatCover
public import PaperLib.GroupTheory.Coxeter.RootBiclosed

import Mathlib.Tactic.Group

/-!
# Reachability, Bruhat Preclosure, Carriers, and Parabolic Reduction

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by `B`, acting on `B →₀ ℝ` via `cs.geometricRepresentation` with positive geometric roots
`cs.posGeometricRoots` (`Φ⁺`), left root inversions `cs.rootInversions w` (`I(w)`), and right root
inversions `cs.rightRootInversions w` (`I_R(w)`). Working in full generality under standard Lean
axioms without any finiteness hypothesis on `B` or `W`, this module develops the foundational
definitions, order-theoretic dualities, carrier formulas, and parabolic reduction lemmas for
`arXiv:2609.27253v2`:

1. **Extended weak order, boundedness, reachability, Bruhat preclosure, and Dyer's conjecture**:
   `BiclosedSets`, `IsBounded`, `ReachableStep`, `reachableSet` (`ℛ(C)`), `bruhatPreclosure`
   (`C̄`), and `DyerBruhatPreclosureJoinConjecture`, together with complete unfolding, induction,
   monotonicity, and backward-step characterizations.
2. **Anti-carriers, carriers, suffix-prefix duality, and carrier formulas**:
   `antiCarriers` (`𝒜_u(α)`), `carriers` (`𝒞_u(β)`), `IsGreatestAntiCarrier`, `IsLeastCarrier`,
   `LeftWeakCovBy` (`⋖_L`), the order-reversing bijection `h ↦ h⁻¹ * u` between `[1, u]_R` and
   `[1, u]_L` identifying anti-carriers of `-u β` with carriers of `β`, and the Bruhat-cover,
   interval-inheritance, and unique left-weak lower-cover formulas for least carriers.
3. **Parabolic reduction compatibility**: compatibility of `reflectionOfPosRoot`, `reachableSet`,
   `bruhatPreclosure`, `RightWeakLE`, and `BruhatLE` with standard parabolic subsystems
   `cs.parabolicSystem K` along `cs.parabolicRootEmb K`, together with parabolic lower-interval
   closure in both the right weak and Bruhat orders.

## Main declarations

* `Papers.arxiv_2609_27253.BiclosedSets`, `Papers.arxiv_2609_27253.IsBounded`,
  `Papers.arxiv_2609_27253.ReachableStep`, `Papers.arxiv_2609_27253.reachableSet`,
  `Papers.arxiv_2609_27253.bruhatPreclosure`,
  `Papers.arxiv_2609_27253.DyerBruhatPreclosureJoinConjecture`.
* `Papers.arxiv_2609_27253.antiCarriers`, `Papers.arxiv_2609_27253.carriers`,
  `Papers.arxiv_2609_27253.IsGreatestAntiCarrier`, `Papers.arxiv_2609_27253.IsLeastCarrier`,
  `Papers.arxiv_2609_27253.LeftWeakCovBy`.
* `Papers.arxiv_2609_27253.rightWeakLE_iff_leftWeakLE_inv_mul`,
  `Papers.arxiv_2609_27253.mem_carriers_inv_mul_iff`,
  `Papers.arxiv_2609_27253.isLeastCarrier_inv_mul_iff`,
  `Papers.arxiv_2609_27253.exists_isLeastCarrier_iff_exists_isGreatestAntiCarrier`.
* `Papers.arxiv_2609_27253.isLeastCarrier_of_bruhatCovBy_mul_reflection`,
  `Papers.arxiv_2609_27253.isLeastCarrier_of_mem_carriers`,
  `Papers.arxiv_2609_27253.leftWeakCovBy_mul_reflection_of_isLeastCarrier`,
  `Papers.arxiv_2609_27253.eq_mul_reflection_of_isLeastCarrier_of_leftWeakCovBy`.
* `Papers.arxiv_2609_27253.parabolicSystem_reflectionOfPosRoot`,
  `Papers.arxiv_2609_27253.parabolicSystem_reachableSet`,
  `Papers.arxiv_2609_27253.parabolicSystem_bruhatPreclosure`,
  `Papers.arxiv_2609_27253.parabolicSystem_rightWeakLE_iff`,
  `Papers.arxiv_2609_27253.parabolicSystem_bruhatLE_iff`,
  `Papers.arxiv_2609_27253.mem_parabolic_of_bruhatLE`.

## Source correspondence

`main.tex` (`arXiv:2609.27253v2`):

* Section 1 & Subsection 2.3: `BiclosedSets`, `IsBounded`, `ReachableStep`,
  `reachableSet`, `bruhatPreclosure`, `DyerBruhatPreclosureJoinConjecture`.
* Subsection 3.1 (parabolic reduction to finite rank): `parabolicSystem_reflectionOfPosRoot`,
  `parabolicSystem_reachableSet`, `parabolicSystem_bruhatPreclosure`,
  `parabolicSystem_rightWeakLE_iff`, `parabolicSystem_bruhatLE_iff`, `mem_parabolic_of_bruhatLE`.
* Subsection 3.2: `antiCarriers`, `carriers`, `IsGreatestAntiCarrier`, `IsLeastCarrier`,
  `LeftWeakCovBy`, `rightWeakLE_iff_leftWeakLE_inv_mul`, `mem_carriers_inv_mul_iff`,
  `isLeastCarrier_inv_mul_iff`, `exists_isLeastCarrier_iff_exists_isGreatestAntiCarrier`,
  `isLeastCarrier_of_bruhatCovBy_mul_reflection`, `isLeastCarrier_of_mem_carriers`,
  `leftWeakCovBy_mul_reflection_of_isLeastCarrier`,
  `eq_mul_reflection_of_isLeastCarrier_of_leftWeakCovBy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27253

/-! ### Extended weak order, boundedness, reachability, Bruhat preclosure, and Dyer's conjecture -/

section ReachabilityAndPreclosure

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The extended weak order `ℬ(Φ⁺)` of a Coxeter system `cs`: the inclusion poset of `2`-biclosed
subsets of `cs.posGeometricRoots`. -/
abbrev BiclosedSets : Type _ :=
  {E : Set (B →₀ ℝ) // cs.IsTwoBiclosed E}

/-- Order comparison in `BiclosedSets cs` is subset inclusion on underlying root sets. -/
theorem biclosedSets_le_iff {E F : BiclosedSets cs} : E ≤ F ↔ E.1 ⊆ F.1 :=
  Iff.rfl

/-- Least upper bound characterization in the extended weak order `BiclosedSets cs`. -/
theorem isLUB_biclosedSets_iff {S : Set (BiclosedSets cs)} {U : BiclosedSets cs} :
    IsLUB S U ↔
      (∀ E ∈ S, E.1 ⊆ U.1) ∧ ∀ B : BiclosedSets cs, (∀ E ∈ S, E.1 ⊆ B.1) → U.1 ⊆ B.1 :=
  Iff.rfl

/-- A subset `C ⊆ B →₀ ℝ` is bounded in `cs` if it is contained in `cs.rootInversions x` for some
group element `x : W`. -/
def IsBounded (C : Set (B →₀ ℝ)) : Prop :=
  ∃ x : W, C ⊆ cs.rootInversions x

/-- Definitional unfolding of `IsBounded`. -/
theorem isBounded_def (C : Set (B →₀ ℝ)) :
    IsBounded cs C = (∃ x : W, C ⊆ cs.rootInversions x) := (rfl)

/-- Equivalence characterization of `IsBounded`. -/
@[simp, grind =]
theorem isBounded_iff {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)} :
    IsBounded cs C ↔ ∃ x : W, C ⊆ cs.rootInversions x :=
  Iff.rfl

/-- Every root inversion set `cs.rootInversions x` is bounded. -/
theorem isBounded_rootInversions (x : W) : IsBounded cs (cs.rootInversions x) :=
  ⟨x, Set.Subset.rfl⟩

/-- The empty root set is bounded. -/
theorem isBounded_empty : IsBounded cs ∅ :=
  ⟨1, Set.empty_subset _⟩

/-- Boundedness is downward closed under subset inclusion. -/
theorem IsBounded.mono {cs : CoxeterSystem M W} {C₁ C₂ : Set (B →₀ ℝ)} (h : C₁ ⊆ C₂)
    (hb : IsBounded cs C₂) : IsBounded cs C₁ := by
  obtain ⟨x, hx⟩ := isBounded_iff.mp hb
  exact isBounded_iff.mpr ⟨x, h.trans hx⟩

/-- Every bounded subset consists of positive geometric roots. -/
theorem IsBounded.subset_posGeometricRoots {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)}
    (hb : IsBounded cs C) : C ⊆ cs.posGeometricRoots := by
  obtain ⟨x, hx⟩ := isBounded_iff.mp hb
  exact hx.trans (cs.rootInversions_subset_posGeometricRoots x)

/-- Single increasing Bruhat-graph step `u → u * t_α` labeled by a positive root `α ∈ C` with
`cs.length u < cs.length (u * t_α)`. -/
def ReachableStep (C : Set (B →₀ ℝ)) (u v : W) : Prop :=
  ∃ α ∈ C, ∃ hα : α ∈ cs.posGeometricRoots,
    v = u * (cs.reflectionOfPosRoot ⟨α, hα⟩).1 ∧ cs.length u < cs.length v

/-- Definitional unfolding of `ReachableStep`. -/
theorem reachableStep_def (C : Set (B →₀ ℝ)) (u v : W) :
    ReachableStep cs C u v =
      (∃ α ∈ C, ∃ hα : α ∈ cs.posGeometricRoots,
        v = u * (cs.reflectionOfPosRoot ⟨α, hα⟩).1 ∧ cs.length u < cs.length v) := (rfl)

/-- Equivalence characterization of `ReachableStep`. -/
@[simp, grind =]
theorem reachableStep_iff {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)} {u v : W} :
    ReachableStep cs C u v ↔
      ∃ α ∈ C, ∃ hα : α ∈ cs.posGeometricRoots,
        v = u * (cs.reflectionOfPosRoot ⟨α, hα⟩).1 ∧ cs.length u < cs.length v :=
  Iff.rfl

/-- Every `ReachableStep` strictly increases Coxeter length. -/
theorem ReachableStep.length_lt {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)} {u v : W}
    (h : ReachableStep cs C u v) : cs.length u < cs.length v := by
  obtain ⟨_, _, _, _, hlt⟩ := reachableStep_iff.mp h
  exact hlt

/-- Monotonicity of `ReachableStep` in the label set `C`. -/
theorem ReachableStep.mono {cs : CoxeterSystem M W} {C₁ C₂ : Set (B →₀ ℝ)} (h : C₁ ⊆ C₂)
    {u v : W} (hstep : ReachableStep cs C₁ u v) : ReachableStep cs C₂ u v := by
  obtain ⟨α, hαC, hα, hv, hlt⟩ := reachableStep_iff.mp hstep
  exact reachableStep_iff.mpr ⟨α, h hαC, hα, hv, hlt⟩

/-- Right multiplication by `t_α` for `α ∈ C` yields a `ReachableStep` whenever the length
increases. -/
theorem reachableStep_mul_reflectionOfPosRoot {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)} {u : W}
    (α : cs.posGeometricRoots) (hαC : α.1 ∈ C)
    (hlen : cs.length u < cs.length (u * (cs.reflectionOfPosRoot α).1)) :
    ReachableStep cs C u (u * (cs.reflectionOfPosRoot α).1) :=
  ⟨α.1, hαC, α.2, rfl, hlen⟩

/-- The reachable set `ℛ(C)` of `C`: the set of group elements reachable from `1` by a finite
sequence of `ReachableStep`s labeled by `C`. -/
def reachableSet (C : Set (B →₀ ℝ)) : Set W :=
  {w : W | Relation.ReflTransGen (ReachableStep cs C) 1 w}

/-- Definitional unfolding of `reachableSet`. -/
theorem reachableSet_def (C : Set (B →₀ ℝ)) :
    reachableSet cs C = {w : W | Relation.ReflTransGen (ReachableStep cs C) 1 w} := (rfl)

/-- Membership in `reachableSet cs C` as reflexive-transitive closure of `ReachableStep cs C` from
the identity. -/
@[grind =]
theorem mem_reachableSet {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)} {w : W} :
    w ∈ reachableSet cs C ↔ Relation.ReflTransGen (ReachableStep cs C) 1 w :=
  Iff.rfl

/-- The identity element belongs to `reachableSet cs C` via the zero-step path. -/
@[simp]
theorem one_mem_reachableSet (C : Set (B →₀ ℝ)) : (1 : W) ∈ reachableSet cs C :=
  Relation.ReflTransGen.refl

/-- Monotonicity of `reachableSet` in the root label set `C`. -/
theorem reachableSet_mono {cs : CoxeterSystem M W} {C₁ C₂ : Set (B →₀ ℝ)} (h : C₁ ⊆ C₂) :
    reachableSet cs C₁ ⊆ reachableSet cs C₂ := by
  intro _ hw
  induction hw with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail (hst.mono h)

/-- Closure of `reachableSet cs C` under a single `ReachableStep`. -/
theorem ReachableStep.mem_reachableSet {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)} {u v : W}
    (hu : u ∈ reachableSet cs C) (hstep : ReachableStep cs C u v) :
    v ∈ reachableSet cs C :=
  Relation.ReflTransGen.tail hu hstep

/-- Path induction principle for elements of `reachableSet cs C`. -/
theorem reachableSet_induction {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)} {motive : W → Prop}
    (hone : motive 1)
    (hstep : ∀ u v, u ∈ reachableSet cs C → ReachableStep cs C u v → motive u → motive v)
    {w : W} (hw : w ∈ reachableSet cs C) : motive w := by
  induction hw with
  | refl => exact hone
  | tail hu hst ih => exact hstep _ _ hu hst ih

/-- Backward last-step characterization of `w ∈ reachableSet cs C`: either `w = 1` or `w` is
obtained by a `ReachableStep` from some `u ∈ reachableSet cs C`. -/
theorem mem_reachableSet_iff_eq_one_or_exists_step {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)}
    {w : W} :
    w ∈ reachableSet cs C ↔
      w = 1 ∨ ∃ u ∈ reachableSet cs C, ReachableStep cs C u w := by
  rw [mem_reachableSet, Relation.ReflTransGen.cases_tail_iff]
  simp only [mem_reachableSet]

/-- The reachable set of the empty root set is `{1}`. -/
@[simp]
theorem reachableSet_empty : reachableSet cs ∅ = {1} := by
  ext w
  rw [mem_reachableSet_iff_eq_one_or_exists_step]
  simp

/-- The Bruhat preclosure `C̄` of `C`: the set of positive geometric roots `α` whose corresponding
reflection `t_α` lies in `reachableSet cs C`. -/
def bruhatPreclosure (C : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {α : B →₀ ℝ | ∃ hα : α ∈ cs.posGeometricRoots,
    (cs.reflectionOfPosRoot ⟨α, hα⟩).1 ∈ reachableSet cs C}

/-- Definitional unfolding of `bruhatPreclosure`. -/
theorem bruhatPreclosure_def (C : Set (B →₀ ℝ)) :
    bruhatPreclosure cs C =
      {α : B →₀ ℝ | ∃ hα : α ∈ cs.posGeometricRoots,
        (cs.reflectionOfPosRoot ⟨α, hα⟩).1 ∈ reachableSet cs C} := (rfl)

/-- Membership characterization of `bruhatPreclosure cs C`. -/
@[simp, grind =]
theorem mem_bruhatPreclosure {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)} {α : B →₀ ℝ} :
    α ∈ bruhatPreclosure cs C ↔
      ∃ hα : α ∈ cs.posGeometricRoots,
        (cs.reflectionOfPosRoot ⟨α, hα⟩).1 ∈ reachableSet cs C :=
  Iff.rfl

/-- Every element of `bruhatPreclosure cs C` is a positive geometric root. -/
theorem bruhatPreclosure_subset_posGeometricRoots (C : Set (B →₀ ℝ)) :
    bruhatPreclosure cs C ⊆ cs.posGeometricRoots :=
  fun _ ⟨hα, _⟩ ↦ hα

/-- Every positive geometric root belonging to `C` belongs to `bruhatPreclosure cs C` via the
single-step path `1 → t_α`. -/
theorem mem_bruhatPreclosure_of_mem {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)} {α : B →₀ ℝ}
    (hαC : α ∈ C) (hα : α ∈ cs.posGeometricRoots) :
    α ∈ bruhatPreclosure cs C := by
  refine ⟨hα, ?_⟩
  have hpos : 0 < cs.length (cs.reflectionOfPosRoot ⟨α, hα⟩).1 :=
    (cs.reflectionOfPosRoot ⟨α, hα⟩).2.odd_length.pos
  have hstep : ReachableStep cs C 1 (cs.reflectionOfPosRoot ⟨α, hα⟩).1 :=
    ⟨α, hαC, hα, (one_mul _).symm, by rwa [cs.length_one]⟩
  exact hstep.mem_reachableSet (one_mem_reachableSet cs C)

/-- Extensive property of `bruhatPreclosure` on subsets of `cs.posGeometricRoots`. -/
theorem subset_bruhatPreclosure {cs : CoxeterSystem M W} {C : Set (B →₀ ℝ)}
    (hC : C ⊆ cs.posGeometricRoots) :
    C ⊆ bruhatPreclosure cs C :=
  fun _ hαC ↦ mem_bruhatPreclosure_of_mem hαC (hC hαC)

/-- Monotonicity of `bruhatPreclosure`. -/
theorem bruhatPreclosure_mono {cs : CoxeterSystem M W} {C₁ C₂ : Set (B →₀ ℝ)} (h : C₁ ⊆ C₂) :
    bruhatPreclosure cs C₁ ⊆ bruhatPreclosure cs C₂ :=
  fun _ ⟨hα, hmem⟩ ↦ ⟨hα, reachableSet_mono h hmem⟩

/-- The Bruhat preclosure of the empty set is empty. -/
@[simp]
theorem bruhatPreclosure_empty : bruhatPreclosure cs ∅ = ∅ := by
  ext α
  simp only [mem_bruhatPreclosure, reachableSet_empty, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_exists]
  intro hα h1
  have hpos := (cs.reflectionOfPosRoot ⟨α, hα⟩).2.odd_length.pos
  rw [h1, cs.length_one] at hpos
  omega

/-- Dyer's Bruhat-preclosure join conjecture for a Coxeter system `cs`: for every pair `E, F` of
`2`-biclosed sets of positive roots, `bruhatPreclosure cs (E ∪ F)` is `2`-biclosed and is the least
upper bound of `E` and `F` in the extended weak order `BiclosedSets cs`. -/
def DyerBruhatPreclosureJoinConjecture : Prop :=
  ∀ E F : BiclosedSets cs,
    ∃ h : cs.IsTwoBiclosed (bruhatPreclosure cs (E.1 ∪ F.1)),
      IsLUB ({E, F} : Set (BiclosedSets cs)) ⟨bruhatPreclosure cs (E.1 ∪ F.1), h⟩

/-- Definitional unfolding of `DyerBruhatPreclosureJoinConjecture`. -/
theorem dyerBruhatPreclosureJoinConjecture_def :
    DyerBruhatPreclosureJoinConjecture cs =
      (∀ E F : BiclosedSets cs,
        ∃ h : cs.IsTwoBiclosed (bruhatPreclosure cs (E.1 ∪ F.1)),
          IsLUB ({E, F} : Set (BiclosedSets cs)) ⟨bruhatPreclosure cs (E.1 ∪ F.1), h⟩) := (rfl)

/-- Equivalence characterization of `DyerBruhatPreclosureJoinConjecture`. -/
theorem dyerBruhatPreclosureJoinConjecture_iff {cs : CoxeterSystem M W} :
    DyerBruhatPreclosureJoinConjecture cs ↔
      ∀ E F : BiclosedSets cs,
        ∃ h : cs.IsTwoBiclosed (bruhatPreclosure cs (E.1 ∪ F.1)),
          IsLUB ({E, F} : Set (BiclosedSets cs)) ⟨bruhatPreclosure cs (E.1 ∪ F.1), h⟩ :=
  Iff.rfl

end ReachabilityAndPreclosure

/-! ### Anti-carriers, carriers, prefix-suffix anti-isomorphism, and carrier formulas -/

section Carriers

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Conjugation of `cs.reflectionOfPosRoot β` by `z : W` when `z β` is a positive root. -/
theorem reflectionOfPosRoot_geometricRepresentation {cs : CoxeterSystem M W} (z : W)
    (β : cs.posGeometricRoots) (hz : cs.geometricRepresentation z β.1 ∈ cs.posGeometricRoots) :
    (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation z β.1, hz⟩).1 =
      z * (cs.reflectionOfPosRoot β).1 * z⁻¹ := by
  obtain ⟨g, i, hgi⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp β.2).1
  have ht_eq : (cs.reflectionOfPosRoot β).1 = g * cs.simple i * g⁻¹ :=
    cs.reflectionOfPosRoot_coe_of_eq hgi
  have horb : cs.geometricRepresentation (z * g) (Finsupp.single i 1) =
      cs.geometricRepresentation z β.1 := by
    rw [map_mul, mul_apply_eq_comp, hgi]
  rw [cs.reflectionOfPosRoot_coe_of_eq horb, ht_eq]
  group

/-- Conjugation of `cs.reflectionOfPosRoot β` by `z : W` when `-z β` is a positive root. -/
theorem reflectionOfPosRoot_neg_geometricRepresentation {cs : CoxeterSystem M W} (z : W)
    (β : cs.posGeometricRoots) (hz : -cs.geometricRepresentation z β.1 ∈ cs.posGeometricRoots) :
    (cs.reflectionOfPosRoot ⟨-cs.geometricRepresentation z β.1, hz⟩).1 =
      z * (cs.reflectionOfPosRoot β).1 * z⁻¹ := by
  obtain ⟨g, i, hgi⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp β.2).1
  have ht_eq : (cs.reflectionOfPosRoot β).1 = g * cs.simple i * g⁻¹ :=
    cs.reflectionOfPosRoot_coe_of_eq hgi
  have hs_neg : cs.geometricRepresentation (cs.simple i) (Finsupp.single i 1) =
      -Finsupp.single i 1 := by
    rw [cs.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply_single_self]
  have horb : cs.geometricRepresentation (z * g * cs.simple i) (Finsupp.single i 1) =
      -cs.geometricRepresentation z β.1 := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hs_neg, map_neg, map_neg, hgi]
  have hsi : (cs.simple i)⁻¹ = cs.simple i := (cs.isReflection_simple i).inv
  rw [cs.reflectionOfPosRoot_coe_of_eq horb, ht_eq]
  calc z * g * cs.simple i * cs.simple i * (z * g * cs.simple i)⁻¹
      = z * g * (cs.simple i * cs.simple i) * ((cs.simple i)⁻¹ * g⁻¹ * z⁻¹) := by group
    _ = z * (g * cs.simple i * g⁻¹) * z⁻¹ := by
        rw [cs.simple_mul_simple_self, hsi]
        group

/-- The set `𝒜_u(α)` of anti-carriers of `α` below `u`: elements `h` in the right weak lower
interval `[1, u]_R` avoiding `α` in their left root inversion set `I(h)`. -/
def antiCarriers (u : W) (α : B →₀ ℝ) : Set W :=
  {h : W | cs.RightWeakLE h u ∧ α ∉ cs.rootInversions h}

/-- Definitional unfolding of `antiCarriers`. -/
theorem antiCarriers_def (u : W) (α : B →₀ ℝ) :
    antiCarriers cs u α = {h : W | cs.RightWeakLE h u ∧ α ∉ cs.rootInversions h} := (rfl)

/-- Membership characterization of `antiCarriers cs u α`. -/
@[grind =]
theorem mem_antiCarriers {cs : CoxeterSystem M W} {u h : W} {α : B →₀ ℝ} :
    h ∈ antiCarriers cs u α ↔ cs.RightWeakLE h u ∧ α ∉ cs.rootInversions h :=
  Iff.rfl

/-- The identity element belongs to every anti-carrier set `antiCarriers cs u α`. -/
@[simp]
theorem one_mem_antiCarriers (u : W) (α : B →₀ ℝ) : (1 : W) ∈ antiCarriers cs u α :=
  ⟨cs.one_rightWeakLE u, by simp [cs.rootInversions_one]⟩

/-- `antiCarriers cs u α` is a lower ideal of `[1, u]_R`. -/
theorem mem_antiCarriers_of_rightWeakLE {cs : CoxeterSystem M W} {u h₁ h₂ : W} {α : B →₀ ℝ}
    (hh₁₂ : cs.RightWeakLE h₁ h₂) (hh₂ : h₂ ∈ antiCarriers cs u α) :
    h₁ ∈ antiCarriers cs u α :=
  ⟨hh₁₂.trans hh₂.1, fun hmem ↦ hh₂.2 ((cs.rightWeakLE_iff_rootInversions_subset.mp hh₁₂) hmem)⟩

/-- The set `𝒞_u(β)` of carriers of `β` below `u`: elements `d` in the left weak lower interval
`[1, u]_L` whose right root inversion set `I_R(d)` contains `β`. -/
def carriers (u : W) (β : B →₀ ℝ) : Set W :=
  {d : W | cs.LeftWeakLE d u ∧ β ∈ cs.rightRootInversions d}

/-- Definitional unfolding of `carriers`. -/
theorem carriers_def (u : W) (β : B →₀ ℝ) :
    carriers cs u β = {d : W | cs.LeftWeakLE d u ∧ β ∈ cs.rightRootInversions d} := (rfl)

/-- Membership characterization of `carriers cs u β`. -/
@[grind =]
theorem mem_carriers {cs : CoxeterSystem M W} {u d : W} {β : B →₀ ℝ} :
    d ∈ carriers cs u β ↔ cs.LeftWeakLE d u ∧ β ∈ cs.rightRootInversions d :=
  Iff.rfl

/-- `u` belongs to `carriers cs u β` whenever `β ∈ cs.rightRootInversions u`. -/
theorem mem_carriers_self {cs : CoxeterSystem M W} {u : W} {β : B →₀ ℝ}
    (hβ : β ∈ cs.rightRootInversions u) :
    u ∈ carriers cs u β :=
  ⟨cs.leftWeakLE_refl u, hβ⟩

/-- `carriers cs u β` is an upper ideal inside `[1, u]_L`. -/
theorem mem_carriers_of_leftWeakLE {cs : CoxeterSystem M W} {u d₁ d₂ : W} {β : B →₀ ℝ}
    (hd₁ : d₁ ∈ carriers cs u β) (hd₁₂ : cs.LeftWeakLE d₁ d₂) (hd₂u : cs.LeftWeakLE d₂ u) :
    d₂ ∈ carriers cs u β :=
  ⟨hd₂u, (cs.leftWeakLE_iff_rightRootInversions_subset.mp hd₁₂) hd₁.2⟩

/-- Monotonicity of `carriers cs u β` in `u` with respect to left weak order. -/
theorem carriers_mono_leftWeakLE {cs : CoxeterSystem M W} {b z : W} (hbz : cs.LeftWeakLE b z)
    (β : B →₀ ℝ) :
    carriers cs b β ⊆ carriers cs z β :=
  fun _ hd ↦ ⟨hd.1.trans hbz, hd.2⟩

/-- `v` is the greatest element of `antiCarriers cs u α` in the right weak order. -/
def IsGreatestAntiCarrier (u : W) (α : B →₀ ℝ) (v : W) : Prop :=
  v ∈ antiCarriers cs u α ∧ ∀ h ∈ antiCarriers cs u α, cs.RightWeakLE h v

/-- Definitional unfolding of `IsGreatestAntiCarrier`. -/
theorem isGreatestAntiCarrier_def (u : W) (α : B →₀ ℝ) (v : W) :
    IsGreatestAntiCarrier cs u α v =
      (v ∈ antiCarriers cs u α ∧ ∀ h ∈ antiCarriers cs u α, cs.RightWeakLE h v) := (rfl)

/-- Equivalence characterization of `IsGreatestAntiCarrier`. -/
@[simp, grind =]
theorem isGreatestAntiCarrier_iff {cs : CoxeterSystem M W} {u v : W} {α : B →₀ ℝ} :
    IsGreatestAntiCarrier cs u α v ↔
      v ∈ antiCarriers cs u α ∧ ∀ h ∈ antiCarriers cs u α, cs.RightWeakLE h v :=
  Iff.rfl

/-- Uniqueness of the greatest anti-carrier in right weak order. -/
theorem IsGreatestAntiCarrier.unique {cs : CoxeterSystem M W} {u : W} {α : B →₀ ℝ} {v₁ v₂ : W}
    (h₁ : IsGreatestAntiCarrier cs u α v₁) (h₂ : IsGreatestAntiCarrier cs u α v₂) :
    v₁ = v₂ :=
  (h₂.2 v₁ h₁.1).antisymm (h₁.2 v₂ h₂.1)

/-- Membership projection for `IsGreatestAntiCarrier`. -/
theorem IsGreatestAntiCarrier.mem_antiCarriers {cs : CoxeterSystem M W} {u v : W} {α : B →₀ ℝ}
    (h : IsGreatestAntiCarrier cs u α v) : v ∈ antiCarriers cs u α :=
  h.1

/-- Right-weak upper-bound projection for `IsGreatestAntiCarrier`. -/
theorem IsGreatestAntiCarrier.rightWeakLE {cs : CoxeterSystem M W} {u v : W} {α : B →₀ ℝ}
    (h : IsGreatestAntiCarrier cs u α v) : cs.RightWeakLE v u :=
  h.1.1

/-- Avoidance projection for `IsGreatestAntiCarrier`. -/
theorem IsGreatestAntiCarrier.notMem_rootInversions {cs : CoxeterSystem M W} {u v : W}
    {α : B →₀ ℝ} (h : IsGreatestAntiCarrier cs u α v) : α ∉ cs.rootInversions v :=
  h.1.2

/-- Maximality projection for `IsGreatestAntiCarrier`. -/
theorem IsGreatestAntiCarrier.le_of_mem {cs : CoxeterSystem M W} {u v h : W} {α : B →₀ ℝ}
    (hv : IsGreatestAntiCarrier cs u α v) (hh : h ∈ antiCarriers cs u α) :
    cs.RightWeakLE h v :=
  hv.2 h hh

/-- `p` is the least element of `carriers cs u β` in the left weak order. -/
def IsLeastCarrier (u : W) (β : B →₀ ℝ) (p : W) : Prop :=
  p ∈ carriers cs u β ∧ ∀ d ∈ carriers cs u β, cs.LeftWeakLE p d

/-- Definitional unfolding of `IsLeastCarrier`. -/
theorem isLeastCarrier_def (u : W) (β : B →₀ ℝ) (p : W) :
    IsLeastCarrier cs u β p =
      (p ∈ carriers cs u β ∧ ∀ d ∈ carriers cs u β, cs.LeftWeakLE p d) := (rfl)

/-- Equivalence characterization of `IsLeastCarrier`. -/
@[simp, grind =]
theorem isLeastCarrier_iff {cs : CoxeterSystem M W} {u p : W} {β : B →₀ ℝ} :
    IsLeastCarrier cs u β p ↔
      p ∈ carriers cs u β ∧ ∀ d ∈ carriers cs u β, cs.LeftWeakLE p d :=
  Iff.rfl

/-- Uniqueness of the least carrier in left weak order. -/
theorem IsLeastCarrier.unique {cs : CoxeterSystem M W} {u : W} {β : B →₀ ℝ} {p₁ p₂ : W}
    (h₁ : IsLeastCarrier cs u β p₁) (h₂ : IsLeastCarrier cs u β p₂) :
    p₁ = p₂ :=
  (h₁.2 p₂ h₂.1).antisymm (h₂.2 p₁ h₁.1)

/-- Membership projection for `IsLeastCarrier`. -/
theorem IsLeastCarrier.mem_carriers {cs : CoxeterSystem M W} {u p : W} {β : B →₀ ℝ}
    (h : IsLeastCarrier cs u β p) : p ∈ carriers cs u β :=
  h.1

/-- Left-weak upper-bound projection for `IsLeastCarrier`. -/
theorem IsLeastCarrier.leftWeakLE {cs : CoxeterSystem M W} {u p : W} {β : B →₀ ℝ}
    (h : IsLeastCarrier cs u β p) : cs.LeftWeakLE p u :=
  h.1.1

/-- Right-inversion membership projection for `IsLeastCarrier`. -/
theorem IsLeastCarrier.mem_rightRootInversions {cs : CoxeterSystem M W} {u p : W} {β : B →₀ ℝ}
    (h : IsLeastCarrier cs u β p) : β ∈ cs.rightRootInversions p :=
  h.1.2

/-- Minimality projection for `IsLeastCarrier`. -/
theorem IsLeastCarrier.le_of_mem {cs : CoxeterSystem M W} {u p d : W} {β : B →₀ ℝ}
    (hp : IsLeastCarrier cs u β p) (hd : d ∈ carriers cs u β) :
    cs.LeftWeakLE p d :=
  hp.2 d hd

/-- Covering relation `u ⋖_L w` in the left weak order of `cs`: `cs.LeftWeakLE u w` and
`cs.length u + 1 = cs.length w`. -/
def LeftWeakCovBy (u w : W) : Prop :=
  cs.LeftWeakLE u w ∧ cs.length u + 1 = cs.length w

/-- Definitional unfolding of `LeftWeakCovBy`. -/
theorem leftWeakCovBy_def (u w : W) :
    LeftWeakCovBy cs u w = (cs.LeftWeakLE u w ∧ cs.length u + 1 = cs.length w) := (rfl)

/-- Equivalence characterization of `LeftWeakCovBy`. -/
@[simp, grind =]
theorem leftWeakCovBy_iff {cs : CoxeterSystem M W} {u w : W} :
    LeftWeakCovBy cs u w ↔ cs.LeftWeakLE u w ∧ cs.length u + 1 = cs.length w :=
  Iff.rfl

/-- Left-weak order projection from `LeftWeakCovBy`. -/
theorem LeftWeakCovBy.leftWeakLE {cs : CoxeterSystem M W} {u w : W} (h : LeftWeakCovBy cs u w) :
    cs.LeftWeakLE u w :=
  h.1

/-- Length-step projection from `LeftWeakCovBy`. -/
theorem LeftWeakCovBy.length_add_one_eq {cs : CoxeterSystem M W} {u w : W}
    (h : LeftWeakCovBy cs u w) : cs.length u + 1 = cs.length w :=
  h.2

/-- Distinctness of endpoints in a left-weak cover. -/
theorem LeftWeakCovBy.ne {cs : CoxeterSystem M W} {u w : W} (h : LeftWeakCovBy cs u w) :
    u ≠ w := by
  rintro rfl
  have := h.2
  omega

/-- Every cover in the left weak order is also a cover in the Bruhat order. -/
theorem LeftWeakCovBy.bruhatCovBy {cs : CoxeterSystem M W} {u w : W} (h : LeftWeakCovBy cs u w) :
    cs.BruhatCovBy u w :=
  cs.bruhatCovBy_iff.mpr ⟨h.1.bruhatLE, h.2⟩

/-- Simple-reflection characterization of `LeftWeakCovBy`: `u ⋖_L w` if and only if `w = s_i * u`
with `cs.length u + 1 = cs.length w` for some `i : B`. -/
theorem leftWeakCovBy_iff_exists_simple_mul {cs : CoxeterSystem M W} {u w : W} :
    LeftWeakCovBy cs u w ↔ ∃ i : B, w = cs.simple i * u ∧ cs.length u + 1 = cs.length w := by
  rw [leftWeakCovBy_iff, cs.leftWeakLE_iff]
  refine ⟨fun ⟨hadd, hlen⟩ ↦ ?_, ?_⟩
  · have h1 : cs.length (w * u⁻¹) = 1 := by omega
    obtain ⟨i, hi⟩ := cs.length_eq_one_iff.mp h1
    exact ⟨i, mul_inv_eq_iff_eq_mul.mp hi, hlen⟩
  · rintro ⟨i, rfl, hlen⟩
    refine ⟨?_, hlen⟩
    have hmul : cs.simple i * u * u⁻¹ = cs.simple i := by group
    rw [hmul, cs.length_simple]
    omega

/-- Removing a left descent `i` of `w` produces a left-weak cover `s_i * w ⋖_L w`. -/
theorem leftWeakCovBy_simple_mul_of_isLeftDescent {cs : CoxeterSystem M W} {w : W} {i : B}
    (hi : cs.IsLeftDescent w i) :
    LeftWeakCovBy cs (cs.simple i * w) w := by
  rw [leftWeakCovBy_iff_exists_simple_mul]
  refine ⟨i, ?_, cs.isLeftDescent_iff.mp hi⟩
  rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]

/-- Multiplying on the left by a non-descent simple reflection `s_i` produces a left-weak cover
`u ⋖_L s_i * u`. -/
theorem leftWeakCovBy_simple_mul_of_not_isLeftDescent {cs : CoxeterSystem M W} {u : W} {i : B}
    (hi : ¬ cs.IsLeftDescent u i) :
    LeftWeakCovBy cs u (cs.simple i * u) :=
  leftWeakCovBy_iff_exists_simple_mul.mpr ⟨i, rfl, (cs.not_isLeftDescent_iff.mp hi).symm⟩

/-- Taking the complementary suffix `h ↦ h⁻¹ * u` sends the right weak interval `[1, u]_R` into the
left weak interval `[1, u]_L`. -/
theorem leftWeakLE_inv_mul_of_rightWeakLE {cs : CoxeterSystem M W} {h u : W}
    (hh : cs.RightWeakLE h u) :
    cs.LeftWeakLE (h⁻¹ * u) u := by
  rw [cs.rightWeakLE_iff] at hh
  rw [cs.leftWeakLE_iff]
  have heq : u * (h⁻¹ * u)⁻¹ = h := by group
  rw [heq]
  exact hh

/-- Taking the complementary prefix `d ↦ u * d⁻¹` sends the left weak interval `[1, u]_L` into the
right weak interval `[1, u]_R`. -/
theorem rightWeakLE_mul_inv_of_leftWeakLE {cs : CoxeterSystem M W} {d u : W}
    (hd : cs.LeftWeakLE d u) :
    cs.RightWeakLE (u * d⁻¹) u := by
  rw [cs.leftWeakLE_iff] at hd
  rw [cs.rightWeakLE_iff]
  have heq : (u * d⁻¹)⁻¹ * u = d := by group
  rw [heq]
  exact hd

/-- The map `h ↦ h⁻¹ * u` is an order-reversing bijection from `[1, u]_R` onto `[1, u]_L`. -/
theorem rightWeakLE_iff_leftWeakLE_inv_mul {cs : CoxeterSystem M W} {h₁ h₂ u : W}
    (h₁u : cs.RightWeakLE h₁ u) (h₂u : cs.RightWeakLE h₂ u) :
    cs.RightWeakLE h₁ h₂ ↔ cs.LeftWeakLE (h₂⁻¹ * u) (h₁⁻¹ * u) := by
  rw [cs.rightWeakLE_iff] at h₁u h₂u ⊢
  rw [cs.leftWeakLE_iff]
  have heq : h₁⁻¹ * u * (h₂⁻¹ * u)⁻¹ = h₁⁻¹ * h₂ := by group
  rw [heq]
  omega

/-- Under the anti-isomorphism `h ↦ h⁻¹ * u` between `[1, u]_R` and `[1, u]_L`, carriers of
`β ∈ I_R(u)` correspond to anti-carriers of `-u β`. -/
theorem mem_carriers_inv_mul_iff {cs : CoxeterSystem M W} {u h : W} {β : B →₀ ℝ}
    (hh : cs.RightWeakLE h u) (hβ : β ∈ cs.rightRootInversions u) :
    h⁻¹ * u ∈ carriers cs u β ↔ h ∈ antiCarriers cs u (-cs.geometricRepresentation u β) := by
  rw [mem_carriers, mem_antiCarriers]
  have hd_le : cs.LeftWeakLE (h⁻¹ * u) u := leftWeakLE_inv_mul_of_rightWeakLE hh
  obtain ⟨hβ_pos, huβ_neg⟩ := cs.mem_rightRootInversions.mp hβ
  have hα_pos : -cs.geometricRepresentation u β ∈ cs.posGeometricRoots :=
    cs.neg_mem_posGeometricRoots_iff.mpr huβ_neg
  have hd_root : cs.geometricRepresentation (h⁻¹ * u) β ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff (h⁻¹ * u)).mpr
      (cs.mem_posGeometricRoots.mp hβ_pos).1
  have hact : cs.geometricRepresentation h⁻¹ (-cs.geometricRepresentation u β) =
      -cs.geometricRepresentation (h⁻¹ * u) β := by
    rw [map_neg, ← mul_apply_eq_comp, ← map_mul]
  refine ⟨fun ⟨_, hmem⟩ ↦ ⟨hh, fun hinv ↦ ?_⟩, fun ⟨_, hnot⟩ ↦ ⟨hd_le, ?_⟩⟩
  · have h1 := (cs.mem_rootInversions.mp hinv).2
    rw [hact, cs.neg_mem_negGeometricRoots_iff] at h1
    have h2 := (cs.mem_rightRootInversions.mp hmem).2
    exact cs.disjoint_posGeometricRoots_negGeometricRoots.le_bot ⟨h1, h2⟩
  · refine cs.mem_rightRootInversions.mpr ⟨hβ_pos, ?_⟩
    by_contra hnot_neg
    have hd_pos : cs.geometricRepresentation (h⁻¹ * u) β ∈ cs.posGeometricRoots :=
      (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hd_root).mpr hnot_neg
    refine hnot (cs.mem_rootInversions.mpr ⟨hα_pos, ?_⟩)
    rw [hact, cs.neg_mem_negGeometricRoots_iff]
    exact hd_pos

/-- `v⁻¹ * u` is the least carrier of `β ∈ I_R(u)` below `u` if and only if `v` is the greatest
anti-carrier of `-u β` below `u`. -/
theorem isLeastCarrier_inv_mul_iff {cs : CoxeterSystem M W} {u v : W} {β : B →₀ ℝ}
    (hβ : β ∈ cs.rightRootInversions u) (hv : cs.RightWeakLE v u) :
    IsLeastCarrier cs u β (v⁻¹ * u) ↔
      IsGreatestAntiCarrier cs u (-cs.geometricRepresentation u β) v := by
  rw [isLeastCarrier_iff, isGreatestAntiCarrier_iff]
  refine ⟨fun ⟨hmem, hmin⟩ ↦ ?_, fun ⟨hmem, hmax⟩ ↦ ?_⟩
  · refine ⟨(mem_carriers_inv_mul_iff hv hβ).mp hmem, fun h hh ↦ ?_⟩
    have hh_mem : h⁻¹ * u ∈ carriers cs u β := (mem_carriers_inv_mul_iff hh.1 hβ).mpr hh
    exact (rightWeakLE_iff_leftWeakLE_inv_mul hh.1 hv).mpr (hmin (h⁻¹ * u) hh_mem)
  · refine ⟨(mem_carriers_inv_mul_iff hv hβ).mpr hmem, fun d hd ↦ ?_⟩
    have hdu : cs.RightWeakLE (u * d⁻¹) u := rightWeakLE_mul_inv_of_leftWeakLE hd.1
    have hd_eq : (u * d⁻¹)⁻¹ * u = d := by group
    have hd' : (u * d⁻¹)⁻¹ * u ∈ carriers cs u β := by rwa [hd_eq]
    have h_anti : u * d⁻¹ ∈ antiCarriers cs u (-cs.geometricRepresentation u β) :=
      (mem_carriers_inv_mul_iff hdu hβ).mp hd'
    have hle := (rightWeakLE_iff_leftWeakLE_inv_mul hdu hv).mp (hmax (u * d⁻¹) h_anti)
    rwa [hd_eq] at hle

/-- For `β ∈ I_R(u)`, `carriers cs u β` has a least element if and only if
`antiCarriers cs u (-u β)` has a greatest element. -/
theorem exists_isLeastCarrier_iff_exists_isGreatestAntiCarrier {cs : CoxeterSystem M W} {u : W}
    {β : B →₀ ℝ} (hβ : β ∈ cs.rightRootInversions u) :
    (∃ p, IsLeastCarrier cs u β p) ↔
      ∃ v, IsGreatestAntiCarrier cs u (-cs.geometricRepresentation u β) v := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have hpu : cs.RightWeakLE (u * p⁻¹) u := rightWeakLE_mul_inv_of_leftWeakLE hp.1.1
    have hp_eq : (u * p⁻¹)⁻¹ * u = p := by group
    have hp' : IsLeastCarrier cs u β ((u * p⁻¹)⁻¹ * u) := by rwa [hp_eq]
    exact ⟨u * p⁻¹, (isLeastCarrier_inv_mul_iff hβ hpu).mp hp'⟩
  · exact ⟨v⁻¹ * u, (isLeastCarrier_inv_mul_iff hβ hv.1.1).mpr hv⟩

/-- Bruhat-cover formula for least carriers: if `z * t_β ⋖_B z`, then `(z ∧_R z * t_β)⁻¹ * z` is
the least carrier of `β` below `z`. -/
theorem isLeastCarrier_of_bruhatCovBy_mul_reflection {cs : CoxeterSystem M W} {z : W}
    (β : cs.posGeometricRoots)
    (hcov : cs.BruhatCovBy (z * (cs.reflectionOfPosRoot β).1) z) :
    IsLeastCarrier cs z β.1
      ((cs.rightWeakInf z (z * (cs.reflectionOfPosRoot β).1))⁻¹ * z) := by
  have hlen : cs.length (z * (cs.reflectionOfPosRoot β).1) + 1 = cs.length z :=
    hcov.length_add_one_eq
  have hnot_gt : ¬ cs.length z < cs.length (z * (cs.reflectionOfPosRoot β).1) := by omega
  have hnot_pos : cs.geometricRepresentation z β.1 ∉ cs.posGeometricRoots :=
    fun hpos ↦ hnot_gt ((cs.length_mul_reflectionOfPosRoot_gt_iff z β).mpr hpos)
  have hzβ_root : cs.geometricRepresentation z β.1 ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff z).mpr
      (cs.mem_posGeometricRoots.mp β.2).1
  have hzβ_neg : cs.geometricRepresentation z β.1 ∈ cs.negGeometricRoots := by
    by_contra hnot_neg
    exact hnot_pos
      ((cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hzβ_root).mpr hnot_neg)
  have hβ_inv : β.1 ∈ cs.rightRootInversions z :=
    cs.mem_rightRootInversions.mpr ⟨β.2, hzβ_neg⟩
  set α := -cs.geometricRepresentation z β.1
  have hα_pos : α ∈ cs.posGeometricRoots := cs.neg_mem_posGeometricRoots_iff.mpr hzβ_neg
  have hα_inv : α ∈ cs.rootInversions z := by
    rw [cs.rootInversions_eq_neg_geometricRepresentation_rightRootInversions]
    exact ⟨β.1, hβ_inv, rfl⟩
  have hconj :
      (cs.reflectionOfPosRoot ⟨α, cs.rootInversions_subset_posGeometricRoots z hα_inv⟩).1 * z =
        z * (cs.reflectionOfPosRoot β).1 := by
    have h1 := reflectionOfPosRoot_neg_geometricRepresentation z β hα_pos
    have hsub : (⟨α, cs.rootInversions_subset_posGeometricRoots z hα_inv⟩ :
        cs.posGeometricRoots) = ⟨α, hα_pos⟩ := Subtype.ext rfl
    rw [hsub, h1]
    group
  have hlen_α :
      cs.length
        ((cs.reflectionOfPosRoot ⟨α, cs.rootInversions_subset_posGeometricRoots z hα_inv⟩).1 * z) +
        1 = cs.length z := by
    rwa [hconj]
  obtain ⟨hv_le, hα_not_v, hv_max⟩ := cs.isGreatest_antiCarriers_rightWeakInf hα_inv hlen_α
  rw [hconj] at hv_le hα_not_v hv_max
  refine (isLeastCarrier_inv_mul_iff hβ_inv hv_le).mpr ?_
  exact ⟨⟨hv_le, hα_not_v⟩, fun h hh ↦ hv_max h hh.1 hh.2⟩

/-- Inheritance of least carriers on smaller suffix intervals: if `p` is the least carrier of `β`
below `z` and `b ∈ carriers cs z β`, then `p` is also the least carrier of `β` below `b`. -/
theorem isLeastCarrier_of_mem_carriers {cs : CoxeterSystem M W} {z b p : W} {β : B →₀ ℝ}
    (hp : IsLeastCarrier cs z β p) (hb : b ∈ carriers cs z β) :
    IsLeastCarrier cs b β p :=
  ⟨⟨hp.2 b hb, hp.1.2⟩, fun d hd ↦ hp.2 d (carriers_mono_leftWeakLE hb.1 β hd)⟩

private lemma rightRootInversions_simple (i : B) :
    cs.rightRootInversions (cs.simple i) = {Finsupp.single i 1} := by
  rw [cs.rightRootInversions_def, (cs.isReflection_simple i).inv]
  have h := cs.rootInversions_mul_simple_of_not_isRightDescent (cs.not_isRightDescent_one i)
  simpa [cs.rootInversions_one] using h

/-- Uniqueness of the lower cover of a least carrier in left weak order: if `p` is the least
carrier of `β` below `z`, then every element `q` covered by `p` in left weak order equals
`p * t_β`. -/
theorem eq_mul_reflection_of_isLeastCarrier_of_leftWeakCovBy {cs : CoxeterSystem M W} {z p q : W}
    {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) (hp : IsLeastCarrier cs z β p)
    (hq : LeftWeakCovBy cs q p) :
    q = p * (cs.reflectionOfPosRoot ⟨β, hβ⟩).1 := by
  obtain ⟨i, hp_eq, hlen⟩ := leftWeakCovBy_iff_exists_simple_mul.mp hq
  have hlen_add : cs.length (cs.simple i * q) = cs.length (cs.simple i) + cs.length q := by
    rw [← hp_eq, cs.length_simple]
    omega
  have hprod := (cs.rightRootInversions_mul_of_length_add hlen_add).1
  rw [← hp_eq, rightRootInversions_simple cs i, Set.image_singleton] at hprod
  have hβ_not_q : β ∉ cs.rightRootInversions q := by
    intro hβq
    have hqz : cs.LeftWeakLE q z := hq.1.trans hp.1.1
    have hpq : cs.LeftWeakLE p q := hp.2 q ⟨hqz, hβq⟩
    have := hpq.length_le
    omega
  have hβ_p : β ∈ cs.rightRootInversions p := hp.1.2
  rw [hprod] at hβ_p
  rcases hβ_p with hβq | hβ_eq
  · exact absurd hβq hβ_not_q
  · rw [Set.mem_singleton_iff] at hβ_eq
    have ht_eq : (cs.reflectionOfPosRoot ⟨β, hβ⟩).1 = q⁻¹ * cs.simple i * q := by
      have h := cs.reflectionOfPosRoot_coe_of_eq (β := ⟨β, hβ⟩) hβ_eq.symm
      simpa using h
    rw [ht_eq, hp_eq]
    exact (calc cs.simple i * q * (q⁻¹ * cs.simple i * q)
        = (cs.simple i * cs.simple i) * q := by group
      _ = q := by rw [cs.simple_mul_simple_self, one_mul]).symm

/-- Unique lower-cover formula for least carriers: if `p` is the least carrier of `β` below `z`,
then `p * t_β ⋖_L p`. -/
theorem leftWeakCovBy_mul_reflection_of_isLeastCarrier {cs : CoxeterSystem M W} {z p : W}
    {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) (hp : IsLeastCarrier cs z β p) :
    LeftWeakCovBy cs (p * (cs.reflectionOfPosRoot ⟨β, hβ⟩).1) p := by
  have hp_ne : p ≠ 1 := by
    rintro rfl
    have hmem := hp.1.2
    rw [cs.rightRootInversions_one] at hmem
    exact hmem
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hp_ne
  have hcov : LeftWeakCovBy cs (cs.simple i * p) p :=
    leftWeakCovBy_simple_mul_of_isLeftDescent hi
  have heq := eq_mul_reflection_of_isLeastCarrier_of_leftWeakCovBy hβ hp hcov
  rwa [← heq]

end Carriers

/-! ### Parabolic reduction compatibility -/

section ParabolicReduction

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Compatibility of `reflectionOfPosRoot` with standard parabolic subsystems `cs.parabolicSystem K`
along `cs.parabolicRootEmb K`. -/
theorem parabolicSystem_reflectionOfPosRoot (K : Set B)
    (v : (cs.parabolicSystem K).posGeometricRoots) :
    (((cs.parabolicSystem K).reflectionOfPosRoot v).1 : W) =
      (cs.reflectionOfPosRoot
        ⟨cs.parabolicRootEmb K v.1,
          (cs.parabolicRootEmb_mem_posGeometricRoots_iff K v.1).mpr v.2⟩).1 := by
  let csK := cs.parabolicSystem K
  obtain ⟨u, j, huj⟩ := csK.mem_geometricRoots.mp (csK.mem_posGeometricRoots.mp v.2).1
  have htK : (csK.reflectionOfPosRoot v).1 = u * csK.simple j * u⁻¹ :=
    csK.reflectionOfPosRoot_coe_of_eq huj
  have horb : cs.geometricRepresentation u.1 (Finsupp.single j.1 1) =
      cs.parabolicRootEmb K v.1 := by
    rw [← cs.parabolicRootEmb_single K j,
      cs.geometricRepresentation_parabolicSystem_parabolicRootEmb, huj]
  rw [htK, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, cs.parabolicSystem_simple K j,
    cs.reflectionOfPosRoot_coe_of_eq horb]

/-- Compatibility of `reachableSet` with standard parabolic subsystems `cs.parabolicSystem K` for
root sets `C ⊆ cs.posSubRoots (cs.parabolic K)`. -/
theorem parabolicSystem_reachableSet {cs : CoxeterSystem M W} {K : Set B} {C : Set (B →₀ ℝ)}
    (hC : C ⊆ cs.posSubRoots (cs.parabolic K)) :
    (Subtype.val : cs.parabolic K → W) ''
        reachableSet (cs.parabolicSystem K) (cs.parabolicRootEmb K ⁻¹' C) =
      reachableSet cs C := by
  let csK := cs.parabolicSystem K
  set CK : Set (K →₀ ℝ) := cs.parabolicRootEmb K ⁻¹' C
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine reachableSet_induction (motive := fun x ↦ x.1 ∈ reachableSet cs C)
      (one_mem_reachableSet cs C) (fun u v _ hstep ih ↦ ?_) hx
    obtain ⟨γ, hγCK, hγ, rfl, hlen⟩ := reachableStep_iff.mp hstep
    have hα : cs.parabolicRootEmb K γ ∈ cs.posGeometricRoots :=
      (cs.parabolicRootEmb_mem_posGeometricRoots_iff K γ).mpr hγ
    have hrefl := parabolicSystem_reflectionOfPosRoot cs K ⟨γ, hγ⟩
    have hstepW : ReachableStep cs C u.1 (u * (csK.reflectionOfPosRoot ⟨γ, hγ⟩).1).1 := by
      refine ⟨cs.parabolicRootEmb K γ, hγCK, hα, ?_, ?_⟩
      · rw [Subgroup.coe_mul, hrefl]
      · rwa [cs.parabolicSystem_length K, cs.parabolicSystem_length K] at hlen
    exact hstepW.mem_reachableSet ih
  · intro w hw
    refine reachableSet_induction
      (motive := fun w ↦ w ∈ (Subtype.val : cs.parabolic K → W) '' reachableSet csK CK)
      ⟨1, one_mem_reachableSet csK CK, rfl⟩ (fun u v _ hstep ih ↦ ?_) hw
    obtain ⟨x, hx, rfl⟩ := ih
    obtain ⟨α, hαC, hα, rfl, hlen⟩ := reachableStep_iff.mp hstep
    have hα_sub : α ∈ cs.parabolicRootEmb K '' csK.posGeometricRoots := by
      rw [cs.parabolicRootEmb_image_posGeometricRoots K]
      exact hC hαC
    obtain ⟨γ, hγ, rfl⟩ := hα_sub
    have hrefl := parabolicSystem_reflectionOfPosRoot cs K ⟨γ, hγ⟩
    let y : cs.parabolic K := x * (csK.reflectionOfPosRoot ⟨γ, hγ⟩).1
    have hy_coe : y.1 = x.1 * (cs.reflectionOfPosRoot ⟨cs.parabolicRootEmb K γ, hα⟩).1 := by
      dsimp only [y]
      rw [Subgroup.coe_mul, hrefl]
    have hstepK : ReachableStep csK CK x y := by
      refine ⟨γ, hαC, hγ, rfl, ?_⟩
      rw [cs.parabolicSystem_length K, cs.parabolicSystem_length K, hy_coe]
      exact hlen
    exact ⟨y, hstepK.mem_reachableSet hx, hy_coe⟩

/-- Compatibility of `bruhatPreclosure` with standard parabolic subsystems `cs.parabolicSystem K`
for root sets `C ⊆ cs.posSubRoots (cs.parabolic K)`. -/
theorem parabolicSystem_bruhatPreclosure {cs : CoxeterSystem M W} {K : Set B} {C : Set (B →₀ ℝ)}
    (hC : C ⊆ cs.posSubRoots (cs.parabolic K)) :
    cs.parabolicRootEmb K ''
        bruhatPreclosure (cs.parabolicSystem K) (cs.parabolicRootEmb K ⁻¹' C) =
      bruhatPreclosure cs C := by
  let csK := cs.parabolicSystem K
  set CK : Set (K →₀ ℝ) := cs.parabolicRootEmb K ⁻¹' C
  apply Set.Subset.antisymm
  · rintro _ ⟨γ, hγ_pre, rfl⟩
    obtain ⟨hγ, hmem⟩ := mem_bruhatPreclosure.mp hγ_pre
    have hα : cs.parabolicRootEmb K γ ∈ cs.posGeometricRoots :=
      (cs.parabolicRootEmb_mem_posGeometricRoots_iff K γ).mpr hγ
    refine ⟨hα, ?_⟩
    rw [← parabolicSystem_reachableSet hC]
    exact ⟨(csK.reflectionOfPosRoot ⟨γ, hγ⟩).1, hmem,
      parabolicSystem_reflectionOfPosRoot cs K ⟨γ, hγ⟩⟩
  · intro α hα_pre
    obtain ⟨hα, hmem⟩ := mem_bruhatPreclosure.mp hα_pre
    rw [← parabolicSystem_reachableSet hC] at hmem
    obtain ⟨t, ht_reach, ht_coe⟩ := hmem
    have hα_sub : α ∈ cs.posSubRoots (cs.parabolic K) :=
      cs.mem_posSubRoots.mpr ⟨hα, ht_coe ▸ t.2⟩
    rw [← cs.parabolicRootEmb_image_posGeometricRoots K] at hα_sub
    obtain ⟨γ, hγ, rfl⟩ := hα_sub
    refine ⟨γ, ⟨hγ, ?_⟩, rfl⟩
    have hrefl := parabolicSystem_reflectionOfPosRoot cs K ⟨γ, hγ⟩
    have ht_eq : (csK.reflectionOfPosRoot ⟨γ, hγ⟩).1 = t :=
      Subtype.ext (hrefl.trans ht_coe.symm)
    rwa [ht_eq]

/-- Right weak order in `cs.parabolicSystem K` is the restriction of right weak order in `cs`. -/
theorem parabolicSystem_rightWeakLE_iff (K : Set B) (u v : cs.parabolic K) :
    (cs.parabolicSystem K).RightWeakLE u v ↔ cs.RightWeakLE u.1 v.1 := by
  rw [(cs.parabolicSystem K).rightWeakLE_iff, cs.rightWeakLE_iff,
    cs.parabolicSystem_length K u, cs.parabolicSystem_length K (u⁻¹ * v),
    cs.parabolicSystem_length K v, Subgroup.coe_mul, Subgroup.coe_inv]

/-- Every standard parabolic subgroup `cs.parabolic K` is a lower set (order ideal) in the Bruhat
order of `cs`. -/
theorem mem_parabolic_of_bruhatLE {cs : CoxeterSystem M W} {K : Set B} {y x : W}
    (hyx : cs.BruhatLE y x) (hx : x ∈ cs.parabolic K) :
    y ∈ cs.parabolic K := by
  obtain ⟨ω, hω_red, hωK, hωx⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hx
  obtain ⟨σ, hσω, rfl⟩ := hyx.exists_sublist_wordProd_eq ω hωx
  exact cs.wordProd_mem_parabolic fun i hi ↦ hωK i (hσω.subset hi)

/-- Every standard parabolic subgroup `cs.parabolic K` is a lower set (order ideal) in the right
weak order of `cs`. -/
theorem mem_parabolic_of_rightWeakLE {cs : CoxeterSystem M W} {K : Set B} {y x : W}
    (hyx : cs.RightWeakLE y x) (hx : x ∈ cs.parabolic K) :
    y ∈ cs.parabolic K :=
  mem_parabolic_of_bruhatLE hyx.bruhatLE hx

/-- Bruhat order in `cs.parabolicSystem K` is the restriction of Bruhat order in `cs`. -/
theorem parabolicSystem_bruhatLE_iff (K : Set B) (u v : cs.parabolic K) :
    (cs.parabolicSystem K).BruhatLE u v ↔ cs.BruhatLE u.1 v.1 := by
  let csK := cs.parabolicSystem K
  obtain ⟨ω, hω, rfl⟩ := csK.exists_isReduced v
  have hω' : cs.IsReduced (ω.map Subtype.val) := (cs.parabolicSystem_isReduced_iff K ω).mp hω
  rw [cs.parabolicSystem_wordProd K ω, csK.bruhatLE_iff_exists_sublist_wordProd_eq hω,
    cs.bruhatLE_iff_exists_sublist_wordProd_eq hω']
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσω, rfl⟩
    exact ⟨σ.map Subtype.val, hσω.map Subtype.val, (cs.parabolicSystem_wordProd K σ).symm⟩
  · rintro ⟨τ, hτω, hτu⟩
    obtain ⟨σ, hσω, rfl⟩ := List.sublist_map_iff.mp hτω
    refine ⟨σ, hσω, Subtype.ext ?_⟩
    rw [cs.parabolicSystem_wordProd K σ, hτu]

/-- For `x ∈ cs.parabolic K`, `cs.rootInversions x` is contained in
`cs.posSubRoots (cs.parabolic K)`. -/
theorem rootInversions_subset_posSubRoots_of_mem_parabolic {cs : CoxeterSystem M W} {K : Set B}
    {x : W} (hx : x ∈ cs.parabolic K) :
    cs.rootInversions x ⊆ cs.posSubRoots (cs.parabolic K) := by
  rw [← cs.parabolicRootEmb_image_rootInversions K ⟨x, hx⟩,
    ← cs.parabolicRootEmb_image_posGeometricRoots K]
  exact Set.image_mono ((cs.parabolicSystem K).rootInversions_subset_posGeometricRoots ⟨x, hx⟩)

/-- For `x : cs.parabolic K`, `C ⊆ cs.rootInversions x.1` implies that the preimage
`cs.parabolicRootEmb K ⁻¹' C` is contained in `(cs.parabolicSystem K).rootInversions x`. -/
theorem preimage_parabolicRootEmb_subset_rootInversions {cs : CoxeterSystem M W} {K : Set B}
    {C : Set (B →₀ ℝ)} {x : cs.parabolic K} (hC : C ⊆ cs.rootInversions x.1) :
    cs.parabolicRootEmb K ⁻¹' C ⊆ (cs.parabolicSystem K).rootInversions x := by
  intro γ hγ
  have hmem : cs.parabolicRootEmb K γ ∈
      cs.parabolicRootEmb K '' (cs.parabolicSystem K).rootInversions x := by
    rw [cs.parabolicRootEmb_image_rootInversions K x]
    exact hC hγ
  obtain ⟨γ', hγ', heq⟩ := hmem
  rwa [← cs.parabolicRootEmb_injective K heq]

end ParabolicReduction

end Papers.arxiv_2609_27253

end
