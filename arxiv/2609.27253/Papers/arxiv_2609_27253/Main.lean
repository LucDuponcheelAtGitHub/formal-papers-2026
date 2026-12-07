module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yibo Gao, Yulin Peng, Hanlin Xu, "Bounded
   joins of biclosed sets", arXiv:2609.27253, https://arxiv.org/abs/2609.27253v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_27253.Closure
public import Papers.arxiv_2609_27253.Selection

import PaperLib.GroupTheory.Coxeter.TitsCone
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Bounded Joins of Biclosed Sets: Main Theorem and Join Corollaries

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by `B`, acting on `B →₀ ℝ` via `cs.geometricRepresentation` with positive geometric roots
`cs.posGeometricRoots` (`Φ⁺`) and left root inversion sets `cs.rootInversions w` (`I(w)`).
Working in full generality without any finiteness hypothesis on `B` or `W`, this module
establishes the main bounded coclosed reachability theorem and join corollaries of
`arXiv:2609.27253v2`:

1. **Unconditional inversion-set reachability (`reachableSet_rootInversions_eq`,
   `bruhatPreclosure_rootInversions_eq`)**: under standard Lean axioms, for every `w : W`,
   `reachableSet cs (cs.rootInversions w) = (· * w⁻¹) '' {y : W | cs.BruhatLE y w}` and
   `bruhatPreclosure cs (cs.rootInversions w) = cs.rootInversions w`.
2. **Main theorem (`main_theorem`, `main_theorem_of_twoClosure_eq`)**: combining `Closure` (which
   applies `CoxeterSystem.twoClosure_upperComplementInversions_eq`, proved under standard Lean
   axioms) and `Selection`, if `C` is
   `2`-coclosed and `C ⊆ cs.rootInversions x`, then there exists a unique `w : W` with
   `cs.twoClosure C = cs.rootInversions w`; moreover `cs.RightWeakLE w x`,
   `reachableSet cs C = reachableSet cs (cs.rootInversions w) = (· * w⁻¹) '' {y | cs.BruhatLE y w}`,
   and `bruhatPreclosure cs C = cs.twoClosure C = cs.rootInversions w`.
3. **Join corollaries (`exists_isLUB_bruhatPreclosure_iUnion`,
   `exists_isLUB_bruhatPreclosure_iUnion_of_finite_posGeometricRoots`,
   `dyerBruhatPreclosureJoinConjecture_of_finite_posGeometricRoots`,
   `bruhatPreclosure_union_rootInversions_eq_rightWeakBddSup`)**: for any family `(Eᵢ)` in
   `BiclosedSets cs` whose union is bounded (in particular, any family when `cs.posGeometricRoots`
   is finite), `bruhatPreclosure cs (⋃ i, (E i).1)` is `2`-biclosed and is the least upper bound
   of `Set.range E` in `BiclosedSets cs`; hence `DyerBruhatPreclosureJoinConjecture cs` holds
   whenever `cs.posGeometricRoots` is finite, and bounded joins of inversion sets satisfy
   `bruhatPreclosure cs (cs.rootInversions u ∪ cs.rootInversions v) =
   cs.rootInversions (cs.rightWeakBddSup h)`.
4. **Joint non-vacuity (`nonVacuity_main_and_joins_permThree`)**: verifies joint satisfiability
   of the main theorem and join corollaries on the concrete non-abelian finite Coxeter system
   `TauCeti.permCoxeterSystem 3` (`S₃`).

## Main declarations

* `Papers.arxiv_2609_27253.reachableSet_rootInversions_eq`
* `Papers.arxiv_2609_27253.bruhatPreclosure_rootInversions_eq`
* `Papers.arxiv_2609_27253.main_theorem_of_twoClosure_eq`
* `Papers.arxiv_2609_27253.main_theorem`
* `Papers.arxiv_2609_27253.existsUnique_main_theorem`
* `Papers.arxiv_2609_27253.main_theorem_of_isBounded`
* `Papers.arxiv_2609_27253.bruhatPreclosure_eq_twoClosure_of_isBounded`
* `Papers.arxiv_2609_27253.bruhatPreclosure_eq_rootInversions_of_twoClosure_eq`
* `Papers.arxiv_2609_27253.reachableSet_eq_bruhatIic_mul_inv_of_twoClosure_eq`
* `Papers.arxiv_2609_27253.rootInversions_longestElement`
* `Papers.arxiv_2609_27253.isBounded_of_subset_posGeometricRoots_of_finite`
* `Papers.arxiv_2609_27253.exists_isLUB_bruhatPreclosure_iUnion`
* `Papers.arxiv_2609_27253.exists_isLUB_bruhatPreclosure_iUnion_of_finite_posGeometricRoots`
* `Papers.arxiv_2609_27253.isLUB_bruhatPreclosure_union_of_isBounded`
* `Papers.arxiv_2609_27253.dyerBruhatPreclosureJoinConjecture_of_finite_posGeometricRoots`
* `Papers.arxiv_2609_27253.bruhatPreclosure_union_rootInversions_eq_rightWeakBddSup`
* `Papers.arxiv_2609_27253.nonVacuity_main_and_joins_permThree`

## Source correspondence

`main.tex` (`arXiv:2609.27253v2`):

* Section 1, Theorem 1.2 & Subsection 3.5:
  `main_theorem_of_twoClosure_eq`, `main_theorem`, `existsUnique_main_theorem`,
  `main_theorem_of_isBounded`.
* Section 1, Corollary 1.3, Conjecture 1.1, &
  Subsection 3.5: `exists_isLUB_bruhatPreclosure_iUnion`,
  `exists_isLUB_bruhatPreclosure_iUnion_of_finite_posGeometricRoots`,
  `isLUB_bruhatPreclosure_union_of_isBounded`,
  `dyerBruhatPreclosureJoinConjecture_of_finite_posGeometricRoots`,
  `bruhatPreclosure_union_rootInversions_eq_rightWeakBddSup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27253

/-! ### Bounded Coclosed Reachability and Bruhat Preclosure -/

section MainTheorem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Root-sign characterization of shifted Bruhat membership: for a positive root `γ`,
`t_γ ∈ [1, w]_B * w⁻¹` if and only if `γ ∈ I(w)`. -/
private lemma mem_bruhatIic_mul_inv_reflectionOfPosRoot_iff {cs : CoxeterSystem M W} {w : W}
    (γ : cs.posGeometricRoots) :
    (cs.reflectionOfPosRoot γ).1 ∈ (· * w⁻¹) '' {y : W | cs.BruhatLE y w} ↔
      γ.1 ∈ cs.rootInversions w := by
  set t : W := (cs.reflectionOfPosRoot γ).1
  have ht : cs.IsReflection t := (cs.reflectionOfPosRoot γ).2
  refine ⟨fun ⟨y, hyw, hy⟩ ↦ ?_, fun hγw ↦ ?_⟩
  · have hy_eq : y = t * w := by
      dsimp only at hy
      calc y = (y * w⁻¹) * w := (inv_mul_cancel_right y w).symm
        _ = t * w := by rw [hy]
    rw [hy_eq] at hyw
    have hle : cs.length (t * w) ≤ cs.length w := hyw.length_le
    have hne : cs.length (t * w) ≠ cs.length w := ht.length_mul_right_ne w
    have hnot_gt : ¬ cs.length w < cs.length (t * w) := by omega
    have hnot_pos : cs.geometricRepresentation w⁻¹ γ.1 ∉ cs.posGeometricRoots :=
      fun hpos ↦ hnot_gt ((cs.length_reflectionOfPosRoot_mul_gt_iff w γ).mpr hpos)
    have hroot : cs.geometricRepresentation w⁻¹ γ.1 ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
        (cs.mem_posGeometricRoots.mp γ.2).1
    refine cs.mem_rootInversions.mpr ⟨γ.2, ?_⟩
    by_contra hnot_neg
    exact hnot_pos ((cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hroot).mpr hnot_neg)
  · have hneg : cs.geometricRepresentation w⁻¹ γ.1 ∈ cs.negGeometricRoots :=
      (cs.mem_rootInversions.mp hγw).2
    have hnot_pos : cs.geometricRepresentation w⁻¹ γ.1 ∉ cs.posGeometricRoots :=
      fun hpos ↦ cs.disjoint_posGeometricRoots_negGeometricRoots.le_bot ⟨hpos, hneg⟩
    have hnot_gt : ¬ cs.length w < cs.length (t * w) :=
      fun hgt ↦ hnot_pos ((cs.length_reflectionOfPosRoot_mul_gt_iff w γ).mp hgt)
    have hne : cs.length (t * w) ≠ cs.length w := ht.length_mul_right_ne w
    have hlt : cs.length (t * w) < cs.length w := by omega
    have hw_eq : t * (t * w) = w := by rw [← mul_assoc, ht.mul_self, one_mul]
    have hstep0 : cs.BruhatStep (t * w) (t * (t * w)) :=
      cs.bruhatStep_mul_left ht (by rwa [hw_eq])
    have hstep : cs.BruhatStep (t * w) w := congrArg (cs.BruhatStep (t * w)) hw_eq ▸ hstep0
    exact ⟨t * w, hstep.bruhatLE, mul_inv_cancel_right t w⟩

/-- Whenever `reachableSet cs C = (· * w⁻¹) '' {y : W | cs.BruhatLE y w}`, the Bruhat preclosure
`bruhatPreclosure cs C` coincides with `cs.rootInversions w`. -/
private lemma bruhatPreclosure_eq_rootInversions_of_reachableSet_eq {cs : CoxeterSystem M W}
    {C : Set (B →₀ ℝ)} {w : W}
    (hreach : reachableSet cs C = (· * w⁻¹) '' {y : W | cs.BruhatLE y w}) :
    bruhatPreclosure cs C = cs.rootInversions w := by
  ext γ
  rw [mem_bruhatPreclosure]
  refine ⟨fun ⟨hγ, hmem⟩ ↦ ?_, fun hγw ↦ ?_⟩
  · rw [hreach] at hmem
    exact (mem_bruhatIic_mul_inv_reflectionOfPosRoot_iff ⟨γ, hγ⟩).mp hmem
  · have hγ : γ ∈ cs.posGeometricRoots := cs.rootInversions_subset_posGeometricRoots w hγw
    refine ⟨hγ, ?_⟩
    rw [hreach]
    exact (mem_bruhatIic_mul_inv_reflectionOfPosRoot_iff ⟨γ, hγ⟩).mpr hγw

/-- Unconditional reachability characterization for any inversion set `cs.rootInversions w`
(proved under standard Lean axioms):
`reachableSet cs (cs.rootInversions w) = (· * w⁻¹) '' {y : W | cs.BruhatLE y w}`. -/
theorem reachableSet_rootInversions_eq (cs : CoxeterSystem M W) (w : W) :
    reachableSet cs (cs.rootInversions w) = (· * w⁻¹) '' {y : W | cs.BruhatLE y w} := by
  refine Set.Subset.antisymm (reachableSet_rootInversions_subset cs w) ?_
  refine bruhatIic_mul_inv_subset_reachableSet_of_bruhatCovBy fun y hyw hne ↦ ?_
  obtain ⟨β, hβ, hcov, hyt_w, -⟩ := exists_bruhatCovBy_and_isLeastCarrier cs ⟨hyw, hne⟩
  refine ⟨β, hβ, hcov, hyt_w, ?_⟩
  rw [cs.rootInversions_eq_neg_geometricRepresentation_rightRootInversions]
  exact ⟨β, hβ, rfl⟩

/-- Every root inversion set `cs.rootInversions w` is fixed by `bruhatPreclosure cs` (proved under
standard Lean axioms). -/
theorem bruhatPreclosure_rootInversions_eq (cs : CoxeterSystem M W) (w : W) :
    bruhatPreclosure cs (cs.rootInversions w) = cs.rootInversions w :=
  bruhatPreclosure_eq_rootInversions_of_reachableSet_eq (reachableSet_rootInversions_eq cs w)

/-- Main reachability and Bruhat-preclosure identities given `hcocl : cs.IsTwoCoclosed C` and
`hw : cs.twoClosure C = cs.rootInversions w`: `reachableSet cs C`, `reachableSet cs (I(w))`,
and `[1, w]_B * w⁻¹` are equal, and `bruhatPreclosure cs C = cs.twoClosure C = I(w)`. -/
theorem main_theorem_of_twoClosure_eq (cs : CoxeterSystem M W) {C : Set (B →₀ ℝ)} {w : W}
    (hcocl : cs.IsTwoCoclosed C) (hw : cs.twoClosure C = cs.rootInversions w) :
    reachableSet cs C = reachableSet cs (cs.rootInversions w) ∧
      reachableSet cs (cs.rootInversions w) = (· * w⁻¹) '' {y : W | cs.BruhatLE y w} ∧
      bruhatPreclosure cs C = cs.twoClosure C ∧
      bruhatPreclosure cs C = cs.rootInversions w := by
  have hCw : C ⊆ cs.rootInversions w := hw ▸ cs.subset_twoClosure C
  have hsub1 : reachableSet cs C ⊆ reachableSet cs (cs.rootInversions w) :=
    reachableSet_mono hCw
  have hsub2 : reachableSet cs (cs.rootInversions w) ⊆ (· * w⁻¹) '' {y : W | cs.BruhatLE y w} :=
    reachableSet_rootInversions_subset cs w
  have hsub3 : (· * w⁻¹) '' {y : W | cs.BruhatLE y w} ⊆ reachableSet cs C :=
    bruhatIic_mul_inv_subset_reachableSet_of_bruhatCovBy_isLeastCarrier hcocl hw
      fun y hyw hne ↦ exists_bruhatCovBy_and_isLeastCarrier cs ⟨hyw, hne⟩
  have hreach_eq : reachableSet cs C = reachableSet cs (cs.rootInversions w) :=
    Set.Subset.antisymm hsub1 (hsub2.trans hsub3)
  have hreach_iw : reachableSet cs (cs.rootInversions w) =
      (· * w⁻¹) '' {y : W | cs.BruhatLE y w} :=
    Set.Subset.antisymm hsub2 (hsub3.trans hsub1)
  have hpre_iw : bruhatPreclosure cs C = cs.rootInversions w :=
    bruhatPreclosure_eq_rootInversions_of_reachableSet_eq (hreach_eq.trans hreach_iw)
  exact ⟨hreach_eq, hreach_iw, hpre_iw.trans hw.symm, hpre_iw⟩

/-- If `C ⊆ cs.posGeometricRoots` is `2`-coclosed and bounded by `x : W`
(`C ⊆ cs.rootInversions x`), then there is a unique `w : W` with
`cs.twoClosure C = cs.rootInversions w`; moreover `cs.RightWeakLE w x`,
`reachableSet cs C = reachableSet cs (cs.rootInversions w) = (· * w⁻¹) '' {y | cs.BruhatLE y w}`,
and `bruhatPreclosure cs C = cs.twoClosure C`. -/
theorem main_theorem (cs : CoxeterSystem M W) {C : Set (B →₀ ℝ)} {x : W}
    (hcocl : cs.IsTwoCoclosed C) (hCx : C ⊆ cs.rootInversions x) :
    ∃ w : W,
      (cs.twoClosure C = cs.rootInversions w ∧
        ∀ w' : W, cs.twoClosure C = cs.rootInversions w' → w' = w) ∧
      cs.RightWeakLE w x ∧
      reachableSet cs C = reachableSet cs (cs.rootInversions w) ∧
      reachableSet cs (cs.rootInversions w) = (· * w⁻¹) '' {y : W | cs.BruhatLE y w} ∧
      bruhatPreclosure cs C = cs.twoClosure C := by
  obtain ⟨w, hw, hw_uniq⟩ :=
    existsUnique_twoClosure_eq_rootInversions hcocl (isBounded_iff.mpr ⟨x, hCx⟩)
  obtain ⟨hreach_eq, hreach_iw, hpre_cl, -⟩ := main_theorem_of_twoClosure_eq cs hcocl hw
  exact ⟨w, ⟨hw, hw_uniq⟩, twoClosure_eq_rootInversions_rightWeakLE hw hCx,
    hreach_eq, hreach_iw, hpre_cl⟩

/-- `∃!` formulation of `main_theorem`: there is a unique `w : W` satisfying
`cs.twoClosure C = cs.rootInversions w` together with `cs.RightWeakLE w x`,
`reachableSet cs C = reachableSet cs (cs.rootInversions w) = (· * w⁻¹) '' {y | cs.BruhatLE y w}`,
and `bruhatPreclosure cs C = cs.twoClosure C`. -/
theorem existsUnique_main_theorem (cs : CoxeterSystem M W) {C : Set (B →₀ ℝ)} {x : W}
    (hcocl : cs.IsTwoCoclosed C) (hCx : C ⊆ cs.rootInversions x) :
    ∃! w : W,
      cs.twoClosure C = cs.rootInversions w ∧
      cs.RightWeakLE w x ∧
      reachableSet cs C = reachableSet cs (cs.rootInversions w) ∧
      reachableSet cs (cs.rootInversions w) = (· * w⁻¹) '' {y : W | cs.BruhatLE y w} ∧
      bruhatPreclosure cs C = cs.twoClosure C := by
  obtain ⟨w, ⟨hw, hw_uniq⟩, hwx, hreach_eq, hreach_iw, hpre_cl⟩ := main_theorem cs hcocl hCx
  refine ⟨w, ⟨hw, hwx, hreach_eq, hreach_iw, hpre_cl⟩, ?_⟩
  rintro w' ⟨hw', -⟩
  exact hw_uniq w' hw'

/-- Boundedness formulation of `main_theorem`: if `C` is `2`-coclosed and `IsBounded cs C`, then
there is a unique `w : W` with `cs.twoClosure C = cs.rootInversions w`, satisfying
`cs.RightWeakLE w u` for every `u : W` with `C ⊆ cs.rootInversions u`,
`reachableSet cs C = reachableSet cs (cs.rootInversions w) = (· * w⁻¹) '' {y | cs.BruhatLE y w}`,
and `bruhatPreclosure cs C = cs.twoClosure C`. -/
theorem main_theorem_of_isBounded (cs : CoxeterSystem M W) {C : Set (B →₀ ℝ)}
    (hcocl : cs.IsTwoCoclosed C) (hbdd : IsBounded cs C) :
    ∃ w : W,
      (cs.twoClosure C = cs.rootInversions w ∧
        ∀ w' : W, cs.twoClosure C = cs.rootInversions w' → w' = w) ∧
      (∀ u : W, C ⊆ cs.rootInversions u → cs.RightWeakLE w u) ∧
      reachableSet cs C = reachableSet cs (cs.rootInversions w) ∧
      reachableSet cs (cs.rootInversions w) = (· * w⁻¹) '' {y : W | cs.BruhatLE y w} ∧
      bruhatPreclosure cs C = cs.twoClosure C := by
  obtain ⟨x, hCx⟩ := isBounded_iff.mp hbdd
  obtain ⟨w, hw_u, -, hreach_eq, hreach_iw, hpre_cl⟩ := main_theorem cs hcocl hCx
  exact ⟨w, hw_u, fun u hCu ↦ twoClosure_eq_rootInversions_rightWeakLE hw_u.1 hCu,
    hreach_eq, hreach_iw, hpre_cl⟩

/-- Projection from `main_theorem_of_isBounded`: for any bounded `2`-coclosed set `C`,
`bruhatPreclosure cs C = cs.twoClosure C`. -/
theorem bruhatPreclosure_eq_twoClosure_of_isBounded (cs : CoxeterSystem M W) {C : Set (B →₀ ℝ)}
    (hcocl : cs.IsTwoCoclosed C) (hbdd : IsBounded cs C) :
    bruhatPreclosure cs C = cs.twoClosure C :=
  (main_theorem_of_isBounded cs hcocl hbdd).choose_spec.2.2.2.2

/-- Projection from `main_theorem_of_twoClosure_eq`: when `hcocl : cs.IsTwoCoclosed C` and
`hw : cs.twoClosure C = cs.rootInversions w`, `bruhatPreclosure cs C = cs.rootInversions w`. -/
theorem bruhatPreclosure_eq_rootInversions_of_twoClosure_eq (cs : CoxeterSystem M W)
    {C : Set (B →₀ ℝ)} {w : W} (hcocl : cs.IsTwoCoclosed C)
    (hw : cs.twoClosure C = cs.rootInversions w) :
    bruhatPreclosure cs C = cs.rootInversions w :=
  (main_theorem_of_twoClosure_eq cs hcocl hw).2.2.2

/-- Projection from `main_theorem_of_twoClosure_eq`: when `hcocl : cs.IsTwoCoclosed C` and
`hw : cs.twoClosure C = cs.rootInversions w`,
`reachableSet cs C = (· * w⁻¹) '' {y : W | cs.BruhatLE y w}`. -/
theorem reachableSet_eq_bruhatIic_mul_inv_of_twoClosure_eq (cs : CoxeterSystem M W)
    {C : Set (B →₀ ℝ)} {w : W} (hcocl : cs.IsTwoCoclosed C)
    (hw : cs.twoClosure C = cs.rootInversions w) :
    reachableSet cs C = (· * w⁻¹) '' {y : W | cs.BruhatLE y w} := by
  obtain ⟨h1, h2, -, -⟩ := main_theorem_of_twoClosure_eq cs hcocl hw
  exact h1.trans h2

end MainTheorem

/-! ### Bounded Joins in Extended Weak Order -/

section JoinCorollaries

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- In a finite Coxeter system (`[Finite W]`), the left root inversion set of `cs.longestElement`
equals all of `cs.posGeometricRoots`. -/
theorem rootInversions_longestElement (cs : CoxeterSystem M W) [Finite W] :
    cs.rootInversions cs.longestElement = cs.posGeometricRoots := by
  refine Set.Subset.antisymm (cs.rootInversions_subset_posGeometricRoots cs.longestElement)
    fun β hβ ↦ ?_
  refine (cs.mem_leftInversions_reflectionOfPosRoot_iff cs.longestElement ⟨β, hβ⟩).mp ?_
  rw [cs.leftInversions_longestElement]
  exact (cs.reflectionOfPosRoot ⟨β, hβ⟩).2

/-- When `cs.posGeometricRoots` is finite, every subset of `cs.posGeometricRoots` is bounded
(by `cs.longestElement` of the finite group `W`). -/
theorem isBounded_of_subset_posGeometricRoots_of_finite (cs : CoxeterSystem M W)
    (hfin : cs.posGeometricRoots.Finite) {C : Set (B →₀ ℝ)} (hC : C ⊆ cs.posGeometricRoots) :
    IsBounded cs C := by
  have : Finite W := cs.posGeometricRoots_finite_iff_finite.mp hfin
  exact isBounded_iff.mpr
    ⟨cs.longestElement, hC.trans (rootInversions_longestElement cs).symm.subset⟩

/-- For any family `(E i)` in `BiclosedSets cs` whose union is bounded in `cs`,
`bruhatPreclosure cs (⋃ i, (E i).1)` is `2`-biclosed, equals `cs.twoClosure (⋃ i, (E i).1)` and
`cs.rootInversions v` for some `v : W`, and is the least upper bound of `Set.range E` in
`BiclosedSets cs`. -/
theorem exists_isLUB_bruhatPreclosure_iUnion (cs : CoxeterSystem M W) {ι : Sort*}
    (E : ι → BiclosedSets cs) (hbdd : IsBounded cs (⋃ i : ι, (E i).1)) :
    ∃ h : cs.IsTwoBiclosed (bruhatPreclosure cs (⋃ i : ι, (E i).1)),
      IsLUB (Set.range E) ⟨bruhatPreclosure cs (⋃ i : ι, (E i).1), h⟩ ∧
      bruhatPreclosure cs (⋃ i : ι, (E i).1) = cs.twoClosure (⋃ i : ι, (E i).1) ∧
      ∃ v : W, bruhatPreclosure cs (⋃ i : ι, (E i).1) = cs.rootInversions v := by
  set C : Set (B →₀ ℝ) := ⋃ i : ι, (E i).1
  have hcocl : cs.IsTwoCoclosed C :=
    cs.isTwoCoclosed_iUnion (fun i ↦ (E i).1) fun i ↦
      (cs.isTwoBiclosed_def (E i).1 ▸ (E i).2).2
  obtain ⟨v, hw_u, -, -, -, hpre_cl⟩ := main_theorem_of_isBounded cs hcocl hbdd
  have hpre_v : bruhatPreclosure cs C = cs.rootInversions v := hpre_cl.trans hw_u.1
  have hbic : cs.IsTwoBiclosed (bruhatPreclosure cs C) := by
    rw [hpre_v]
    exact cs.isTwoBiclosed_rootInversions v
  refine ⟨hbic, ?_, hpre_cl, v, hpre_v⟩
  rw [isLUB_biclosedSets_iff]
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    change (E i).1 ⊆ bruhatPreclosure cs C
    rw [hpre_cl]
    exact (Set.subset_iUnion (fun j ↦ (E j).1) i).trans (cs.subset_twoClosure C)
  · have hCB : C ⊆ B.1 := Set.iUnion_subset fun i ↦ hB (E i) ⟨i, rfl⟩
    change bruhatPreclosure cs C ⊆ B.1
    rw [hpre_cl]
    exact cs.twoClosure_minimal hCB (cs.isTwoBiclosed_def B.1 ▸ B.2).1

/-- Finite-root specialization: if `cs.posGeometricRoots` is finite, then for every family `(E i)`
in `BiclosedSets cs`, `bruhatPreclosure cs (⋃ i, (E i).1)` is `2`-biclosed and is the least upper
bound of `Set.range E` in `BiclosedSets cs`. -/
theorem exists_isLUB_bruhatPreclosure_iUnion_of_finite_posGeometricRoots (cs : CoxeterSystem M W)
    {ι : Sort*} (E : ι → BiclosedSets cs) (hfin : cs.posGeometricRoots.Finite) :
    ∃ h : cs.IsTwoBiclosed (bruhatPreclosure cs (⋃ i : ι, (E i).1)),
      IsLUB (Set.range E) ⟨bruhatPreclosure cs (⋃ i : ι, (E i).1), h⟩ := by
  have hC : (⋃ i : ι, (E i).1) ⊆ cs.posGeometricRoots :=
    Set.iUnion_subset fun i ↦
      (cs.isTwoClosed_def (E i).1 ▸ (cs.isTwoBiclosed_def (E i).1 ▸ (E i).2).1).1
  have hbdd : IsBounded cs (⋃ i : ι, (E i).1) :=
    isBounded_of_subset_posGeometricRoots_of_finite cs hfin hC
  obtain ⟨h, hlub, -⟩ := exists_isLUB_bruhatPreclosure_iUnion cs E hbdd
  exact ⟨h, hlub⟩

/-- Binary bounded join in `BiclosedSets cs`: if `E, F : BiclosedSets cs` have bounded union
`IsBounded cs (E.1 ∪ F.1)`, then `bruhatPreclosure cs (E.1 ∪ F.1)` is `2`-biclosed, equals
`cs.twoClosure (E.1 ∪ F.1)` and `cs.rootInversions v` for some `v : W`, and is the least upper
bound of `{E, F}` in `BiclosedSets cs`. -/
theorem isLUB_bruhatPreclosure_union_of_isBounded (cs : CoxeterSystem M W)
    {E F : BiclosedSets cs} (hbdd : IsBounded cs (E.1 ∪ F.1)) :
    ∃ h : cs.IsTwoBiclosed (bruhatPreclosure cs (E.1 ∪ F.1)),
      IsLUB ({E, F} : Set (BiclosedSets cs)) ⟨bruhatPreclosure cs (E.1 ∪ F.1), h⟩ ∧
      bruhatPreclosure cs (E.1 ∪ F.1) = cs.twoClosure (E.1 ∪ F.1) ∧
      ∃ v : W, bruhatPreclosure cs (E.1 ∪ F.1) = cs.rootInversions v := by
  let fam : Bool → BiclosedSets cs := fun b ↦ cond b E F
  have hunion : (⋃ b : Bool, (fam b).1) = E.1 ∪ F.1 := by
    ext α
    simp only [Set.mem_iUnion, fam, Bool.exists_bool, Bool.cond_false, Bool.cond_true,
      Set.mem_union]
    exact or_comm
  have hrange : Set.range fam = ({E, F} : Set (BiclosedSets cs)) := by
    ext G
    simp only [Set.mem_range, fam, Bool.exists_bool, Bool.cond_false, Bool.cond_true,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    exact or_comm
  rw [← hunion] at hbdd ⊢
  rw [← hrange]
  exact exists_isLUB_bruhatPreclosure_iUnion cs fam hbdd

/-- Dyer's Bruhat-preclosure join conjecture holds for every Coxeter system whose positive
geometric root system `cs.posGeometricRoots` is finite (in particular, every finite Coxeter
system). -/
theorem dyerBruhatPreclosureJoinConjecture_of_finite_posGeometricRoots (cs : CoxeterSystem M W)
    (hfin : cs.posGeometricRoots.Finite) :
    DyerBruhatPreclosureJoinConjecture cs := by
  rw [dyerBruhatPreclosureJoinConjecture_iff]
  intro E F
  have hE : E.1 ⊆ cs.posGeometricRoots :=
    (cs.isTwoClosed_def E.1 ▸ (cs.isTwoBiclosed_def E.1 ▸ E.2).1).1
  have hF : F.1 ⊆ cs.posGeometricRoots :=
    (cs.isTwoClosed_def F.1 ▸ (cs.isTwoBiclosed_def F.1 ▸ F.2).1).1
  obtain ⟨h, hlub, -⟩ := isLUB_bruhatPreclosure_union_of_isBounded cs
    (isBounded_of_subset_posGeometricRoots_of_finite cs hfin (Set.union_subset hE hF))
  exact ⟨h, hlub⟩

/-- Bounded pair of root inversion sets: whenever `u, v : W` admit a common right-weak upper
bound, `bruhatPreclosure cs (cs.rootInversions u ∪ cs.rootInversions v)` equals
`cs.rootInversions (cs.rightWeakBddSup h)`. -/
theorem bruhatPreclosure_union_rootInversions_eq_rightWeakBddSup (cs : CoxeterSystem M W)
    {u v : W} (h : ∃ z : W, cs.RightWeakLE u z ∧ cs.RightWeakLE v z) :
    bruhatPreclosure cs (cs.rootInversions u ∪ cs.rootInversions v) =
      cs.rootInversions (cs.rightWeakBddSup h) := by
  let Eu : BiclosedSets cs := ⟨cs.rootInversions u, cs.isTwoBiclosed_rootInversions u⟩
  let Ev : BiclosedSets cs := ⟨cs.rootInversions v, cs.isTwoBiclosed_rootInversions v⟩
  let w : W := cs.rightWeakBddSup h
  let Ew : BiclosedSets cs := ⟨cs.rootInversions w, cs.isTwoBiclosed_rootInversions w⟩
  have hsub_u : Eu.1 ⊆ Ew.1 :=
    cs.rightWeakLE_iff_rootInversions_subset.mp (cs.le_rightWeakBddSup_left h)
  have hsub_v : Ev.1 ⊆ Ew.1 :=
    cs.rightWeakLE_iff_rootInversions_subset.mp (cs.le_rightWeakBddSup_right h)
  have hbdd : IsBounded cs (Eu.1 ∪ Ev.1) := isBounded_iff.mpr ⟨w, Set.union_subset hsub_u hsub_v⟩
  obtain ⟨hbic, hlub, -, q, hpre_q⟩ := isLUB_bruhatPreclosure_union_of_isBounded cs hbdd
  have hEu_le : Eu ≤ ⟨bruhatPreclosure cs (Eu.1 ∪ Ev.1), hbic⟩ :=
    hlub.1 (Set.mem_insert Eu {Ev})
  have hEv_le : Ev ≤ ⟨bruhatPreclosure cs (Eu.1 ∪ Ev.1), hbic⟩ :=
    hlub.1 (Set.mem_insert_of_mem Eu (Set.mem_singleton Ev))
  have hu_le_q : cs.RightWeakLE u q := by
    refine cs.rightWeakLE_iff_rootInversions_subset.mpr ?_
    rw [← hpre_q]
    exact hEu_le
  have hv_le_q : cs.RightWeakLE v q := by
    refine cs.rightWeakLE_iff_rootInversions_subset.mpr ?_
    rw [← hpre_q]
    exact hEv_le
  have hw_le_q : cs.RightWeakLE w q := cs.rightWeakBddSup_le h hu_le_q hv_le_q
  have hq_sub_w : cs.rootInversions q ⊆ cs.rootInversions w := by
    have hle : ⟨bruhatPreclosure cs (Eu.1 ∪ Ev.1), hbic⟩ ≤ Ew := by
      refine hlub.2 ?_
      rintro G (rfl | rfl)
      · exact hsub_u
      · exact hsub_v
    change bruhatPreclosure cs (Eu.1 ∪ Ev.1) ⊆ Ew.1 at hle
    rwa [← hpre_q]
  have hq_eq_w : cs.rootInversions q = cs.rootInversions w :=
    Set.Subset.antisymm hq_sub_w (cs.rightWeakLE_iff_rootInversions_subset.mp hw_le_q)
  exact hpre_q.trans hq_eq_w

end JoinCorollaries

/-! ### Joint Non-Vacuity on `S₃` (`TauCeti.permCoxeterSystem 3`) -/

section NonVacuity

private lemma permThree_eq_swap_zero_two_of_leftDescents {w : Equiv.Perm (Fin 3)}
    (h0 : (TauCeti.permCoxeterSystem 3).IsLeftDescent w ⟨0, by decide⟩)
    (h1 : (TauCeti.permCoxeterSystem 3).IsLeftDescent w ⟨1, by decide⟩) :
    w = Equiv.swap 0 2 := by
  rw [TauCeti.isLeftDescent_permCoxeterSystem_iff] at h0 h1
  have hs0_succ : TauCeti.BraidGroup.strandSucc (⟨0, by decide⟩ : Fin (3 - 1)) = 1 := by
    ext; rw [TauCeti.BraidGroup.val_strandSucc]; rfl
  have hs0 : TauCeti.BraidGroup.strand (⟨0, by decide⟩ : Fin (3 - 1)) = 0 := by
    ext; rw [TauCeti.BraidGroup.val_strand]; rfl
  have hs1_succ : TauCeti.BraidGroup.strandSucc (⟨1, by decide⟩ : Fin (3 - 1)) = 2 := by
    ext; rw [TauCeti.BraidGroup.val_strandSucc]; rfl
  have hs1 : TauCeti.BraidGroup.strand (⟨1, by decide⟩ : Fin (3 - 1)) = 1 := by
    ext; rw [TauCeti.BraidGroup.val_strand]; rfl
  rw [hs0_succ, hs0, Fin.lt_def] at h0
  rw [hs1_succ, hs1, Fin.lt_def] at h1
  have hw0 : (w⁻¹ 0).1 = 2 := by have := (w⁻¹ 0).isLt; omega
  have hw1 : (w⁻¹ 1).1 = 1 := by omega
  have hw2 : (w⁻¹ 2).1 = 0 := by omega
  have hinv : w⁻¹ = Equiv.swap 0 2 := by
    ext x
    fin_cases x
    · exact hw0
    · exact hw1
    · exact hw2
  have hswap : (Equiv.swap (0 : Fin 3) 2)⁻¹ = Equiv.swap 0 2 := by decide
  calc w = (w⁻¹)⁻¹ := (inv_inv w).symm
    _ = (Equiv.swap 0 2)⁻¹ := by rw [hinv]
    _ = Equiv.swap 0 2 := hswap

/-- Joint non-vacuity witness on the finite non-abelian Coxeter system `S₃`
(`TauCeti.permCoxeterSystem 3`): taking the union `C = I(s₀) ∪ I(s₁)` of the simple root inversion
sets, `C` is `2`-coclosed and bounded by `cs.longestElement` (`= Equiv.swap 0 2`), `main_theorem`
strictly enlarges `C` (`C.ncard = 2 < 3 = (cs.twoClosure C).ncard`) to
`cs.rootInversions cs.longestElement`, `DyerBruhatPreclosureJoinConjecture cs` holds, and
`exists_isLUB_bruhatPreclosure_iUnion_of_finite_posGeometricRoots` yields
`bruhatPreclosure cs (I(s₀) ∪ I(s₁)) = I(cs.longestElement)` (`s₀ ∨_R s₁ = w₀`). -/
theorem nonVacuity_main_and_joins_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    let s0 := cs.simple ⟨0, by decide⟩
    let s1 := cs.simple ⟨1, by decide⟩
    let C := cs.rootInversions s0 ∪ cs.rootInversions s1
    let E : Bool → BiclosedSets cs := fun b ↦
      cond b ⟨cs.rootInversions s0, cs.isTwoBiclosed_rootInversions s0⟩
        ⟨cs.rootInversions s1, cs.isTwoBiclosed_rootInversions s1⟩
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.IsTwoCoclosed C ∧
      C ⊆ cs.rootInversions cs.longestElement ∧
      C.ncard = 2 ∧
      (cs.twoClosure C).ncard = 3 ∧
      C ≠ cs.twoClosure C ∧
      cs.twoClosure C = cs.rootInversions cs.longestElement ∧
      bruhatPreclosure cs C = cs.rootInversions cs.longestElement ∧
      reachableSet cs C =
        (· * cs.longestElement⁻¹) '' {y : Equiv.Perm (Fin 3) | cs.BruhatLE y cs.longestElement} ∧
      DyerBruhatPreclosureJoinConjecture cs ∧
      E true ≠ E false ∧
      ∃ h : cs.IsTwoBiclosed (bruhatPreclosure cs (⋃ b : Bool, (E b).1)),
        IsLUB (Set.range E) ⟨bruhatPreclosure cs (⋃ b : Bool, (E b).1), h⟩ ∧
        bruhatPreclosure cs (⋃ b : Bool, (E b).1) = cs.rootInversions cs.longestElement := by
  let cs := TauCeti.permCoxeterSystem 3
  let i0 : Fin (3 - 1) := ⟨0, by decide⟩
  let i1 : Fin (3 - 1) := ⟨1, by decide⟩
  let s0 := cs.simple i0
  let s1 := cs.simple i1
  let C := cs.rootInversions s0 ∪ cs.rootInversions s1
  let E : Bool → BiclosedSets cs := fun b ↦
    cond b ⟨cs.rootInversions s0, cs.isTwoBiclosed_rootInversions s0⟩
      ⟨cs.rootInversions s1, cs.isTwoBiclosed_rootInversions s1⟩
  have hUnion_eq : (⋃ b : Bool, (E b).1) = C := by
    ext α
    simp only [Set.mem_iUnion, E, C, Bool.exists_bool, Bool.cond_false, Bool.cond_true,
      Set.mem_union]
    exact or_comm
  have hcocl : cs.IsTwoCoclosed C := by
    rw [← hUnion_eq]
    exact cs.isTwoCoclosed_iUnion (fun b ↦ (E b).1) fun b ↦
      (cs.isTwoBiclosed_def (E b).1 ▸ (E b).2).2
  have hfin : cs.posGeometricRoots.Finite :=
    cs.posGeometricRoots_finite_iff_finite.mpr inferInstance
  have hCx : C ⊆ cs.rootInversions cs.longestElement := by
    rw [rootInversions_longestElement cs]
    exact Set.union_subset (cs.rootInversions_subset_posGeometricRoots s0)
      (cs.rootInversions_subset_posGeometricRoots s1)
  obtain ⟨w, ⟨hw_cl, -⟩, -, hreach_eq, hreach_iw, hpre_cl⟩ := main_theorem cs hcocl hCx
  have hs0_w : cs.RightWeakLE s0 w := by
    refine cs.rightWeakLE_iff_rootInversions_subset.mpr ?_
    rw [← hw_cl]
    exact (Set.subset_union_left).trans (cs.subset_twoClosure C)
  have hs1_w : cs.RightWeakLE s1 w := by
    refine cs.rightWeakLE_iff_rootInversions_subset.mpr ?_
    rw [← hw_cl]
    exact (Set.subset_union_right).trans (cs.subset_twoClosure C)
  have hw_eq_swap : w = Equiv.swap 0 2 :=
    permThree_eq_swap_zero_two_of_leftDescents
      (cs.simple_rightWeakLE_iff_isLeftDescent.mp hs0_w)
      (cs.simple_rightWeakLE_iff_isLeftDescent.mp hs1_w)
  have hw0_eq_swap : cs.longestElement = Equiv.swap 0 2 :=
    permThree_eq_swap_zero_two_of_leftDescents
      (cs.simple_rightWeakLE_iff_isLeftDescent.mp (cs.rightWeakLE_longestElement s0))
      (cs.simple_rightWeakLE_iff_isLeftDescent.mp (cs.rightWeakLE_longestElement s1))
  have hw_eq_w0 : w = cs.longestElement := hw_eq_swap.trans hw0_eq_swap.symm
  subst hw_eq_w0
  have hw0_len : cs.length cs.longestElement = 3 := by
    rw [hw0_eq_swap, TauCeti.permCoxeterSystem_length_eq_card_inversion]
    decide
  have hcl_card : (cs.twoClosure C).ncard = 3 := by
    rw [hw_cl, cs.ncard_rootInversions, hw0_len]
  have hs0_card : (cs.rootInversions s0).ncard = 1 := by
    rw [cs.ncard_rootInversions, cs.length_simple]
  have hs1_card : (cs.rootInversions s1).ncard = 1 := by
    rw [cs.ncard_rootInversions, cs.length_simple]
  have hs0_ne_s1 : s0 ≠ s1 := by
    intro heq
    have h01 : i0 = i1 := cs.simple_injective heq
    exact (by decide : i0 ≠ i1) h01
  have hdisj : Disjoint (cs.rootInversions s0) (cs.rootInversions s1) := by
    obtain ⟨α0, hα0⟩ := Set.ncard_eq_one.mp hs0_card
    obtain ⟨α1, hα1⟩ := Set.ncard_eq_one.mp hs1_card
    rw [hα0, hα1, Set.disjoint_singleton]
    intro heq
    apply hs0_ne_s1
    apply cs.rootInversions_injective
    rw [hα0, hα1, heq]
  have hC_card : C.ncard = 2 := by
    dsimp only [C]
    rw [Set.ncard_union_eq hdisj (cs.finite_rootInversions s0) (cs.finite_rootInversions s1),
      hs0_card, hs1_card]
  have hC_ne : C ≠ cs.twoClosure C := by
    intro heq
    have := congrArg Set.ncard heq
    omega
  have hE_ne : E true ≠ E false := by
    intro heq
    have hval := congrArg Subtype.val heq
    exact hs0_ne_s1 (cs.rootInversions_injective hval)
  obtain ⟨hLUB_bic, hLUB⟩ :=
    exists_isLUB_bruhatPreclosure_iUnion_of_finite_posGeometricRoots cs E hfin
  have hpre_w0 : bruhatPreclosure cs C = cs.rootInversions cs.longestElement :=
    hpre_cl.trans hw_cl
  refine ⟨inferInstance, hcocl, hCx, hC_card, hcl_card, hC_ne, hw_cl, hpre_w0,
    hreach_eq.trans hreach_iw,
    dyerBruhatPreclosureJoinConjecture_of_finite_posGeometricRoots cs hfin, hE_ne,
    hLUB_bic, hLUB, ?_⟩
  rw [hUnion_eq]
  exact hpre_w0

end NonVacuity

end Papers.arxiv_2609_27253

end
