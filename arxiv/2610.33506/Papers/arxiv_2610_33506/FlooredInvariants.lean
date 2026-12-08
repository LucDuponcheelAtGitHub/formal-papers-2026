module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandeep Kumar, Brij Kishore Tyagi, "On some
   bounds for cardinal invariants of the space of quasicontinuous functions with the topology of
   pointwise convergence", arXiv:2610.33506, https://arxiv.org/abs/2610.33506. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33506.Prerequisites.Topology.Cardinal.WeakLindelof
public import PaperLib.Topology.ContinuousMap.Quasicontinuous

import Mathlib.Analysis.Real.Cardinality

/-!
# Tkachuk–Hodel $\aleph_0$-Floored Cardinal Invariants

Definitions, `@[simp]` normal-form bridges to `PaperLib` cardinal invariants, single-space
inequalities, the upper bound $w(Q_p(X, Y)) \le \max(\aleph_0, \mathrm{lift}\,\#X)$ for
second-countable $Y$, the exact evaluation $w(Q_p(\mathbb{R}, \mathbb{R})) = \mathfrak{c}$, and
countable evaluations on $\mathbb{R}$ (`arXiv:2610.33506`, Sections 3 and 4).

## Main declarations

- `Papers.arxiv_2610_33506.aleph0_add_eq_max`:
  $\aleph_0 + \kappa = \max(\aleph_0, \kappa)$.
- `Papers.arxiv_2610_33506.pointChar`, `Papers.arxiv_2610_33506.char`,
  `Papers.arxiv_2610_33506.pointTight`, `Papers.arxiv_2610_33506.tight`,
  `Papers.arxiv_2610_33506.pointPseudochar`, `Papers.arxiv_2610_33506.pseudochar`,
  `Papers.arxiv_2610_33506.lindelofNum`, `Papers.arxiv_2610_33506.weakLindelofNum`,
  `Papers.arxiv_2610_33506.hereditaryLindelofNum`,
  `Papers.arxiv_2610_33506.IsHereditarilyLindelof`,
  `Papers.arxiv_2610_33506.densityCard`,
  `Papers.arxiv_2610_33506.hereditaryDensityCard`,
  `Papers.arxiv_2610_33506.IsHereditarilySeparable`,
  `Papers.arxiv_2610_33506.pointDensityTight`, `Papers.arxiv_2610_33506.densityTight`,
  `Papers.arxiv_2610_33506.cellularityCard`, `Papers.arxiv_2610_33506.spreadCard`,
  `Papers.arxiv_2610_33506.weightCard`:
  $\aleph_0$-floored cardinal invariants together with `_def`, `@[simp, grind =]` `_eq_max` /
  `_iff` bridges, and single-space ordering lemmas.
- `Papers.arxiv_2610_33506.weightCard_pointwiseQuasicontinuousMap_le`,
  `Papers.arxiv_2610_33506.weightCard_pointwiseQuasicontinuousMap_real`:
  $w(Q_p(X, Y)) \le \max(\aleph_0, \mathrm{lift}\,\#X)$ and
  $w(Q_p(\mathbb{R}, \mathbb{R})) = \mathfrak{c}$.
- `Papers.arxiv_2610_33506.char_real`, `Papers.arxiv_2610_33506.lindelofNum_real`,
  `Papers.arxiv_2610_33506.weakLindelofNum_real`,
  `Papers.arxiv_2610_33506.hereditaryLindelofNum_real`,
  `Papers.arxiv_2610_33506.hereditaryDensityCard_real`,
  `Papers.arxiv_2610_33506.densityTight_real`,
  `Papers.arxiv_2610_33506.cellularityCard_real`,
  `Papers.arxiv_2610_33506.spreadCard_real`:
  exact $\aleph_0$ evaluations on $\mathbb{R}$.

## Source correspondence

- `On_some_bounds_for_cardinal_invariants.tex`, cardinal invariant
  definitions (lines 178–180, 240–244, 332–336, 409–413, 445–449) and cited bounds
  (`w(Q_p(\mathbb{R}, \mathbb{R})) = \mathfrak{c}` in Remarks 2 and 4).

## Formalization Notes

None.
-/

public section

open Cardinal Filter Function PaperLib.TopologicalSpace Set TopologicalSpace Topology
open scoped Topology

universe u v

namespace Papers.arxiv_2610_33506

/-- Cardinal identity $\aleph_0 + \kappa = \max(\aleph_0, \kappa)$ connecting the additive floor
convention (`ℵ₀ + min/sup ...`) to `max ℵ₀ ...`. -/
theorem aleph0_add_eq_max (κ : Cardinal.{u}) : Cardinal.aleph0 + κ = max Cardinal.aleph0 κ := by
  by_cases h : Cardinal.aleph0 ≤ κ
  · rw [Cardinal.add_eq_right h h, max_eq_right h]
  · have hlt : κ < Cardinal.aleph0 := not_le.mp h
    rw [Cardinal.add_eq_left le_rfl hlt.le, max_eq_left hlt.le]

section InvariantDefs

variable {X : Type u} [TopologicalSpace X]

/-- Point character $\chi(x, X) = \aleph_0 + \mathrm{pointCharacter}(x)$. -/
@[expose] noncomputable def pointChar (x : X) : Cardinal.{u} :=
  Cardinal.aleph0 + pointCharacter x

/-- Definitional unfolding of `pointChar`. -/
theorem pointChar_def (x : X) : pointChar x = Cardinal.aleph0 + pointCharacter x := rfl

@[simp, grind =] theorem pointChar_eq_max (x : X) :
    pointChar x = max Cardinal.aleph0 (pointCharacter x) :=
  aleph0_add_eq_max _

variable (X) in
/-- Space character $\chi(X) = \aleph_0 + \mathrm{spaceCharacter}(X)$
(`max ℵ₀ (spaceCharacter X)`), agreeing with $\sup_{x \in X} \chi(x, X)$ on nonempty spaces. -/
@[expose] noncomputable def char : Cardinal.{u} :=
  Cardinal.aleph0 + spaceCharacter X

variable (X) in
/-- Definitional unfolding of `char`. -/
theorem char_def : char X = Cardinal.aleph0 + spaceCharacter X := rfl

variable (X) in
@[simp, grind =] theorem char_eq_max :
    char X = max Cardinal.aleph0 (spaceCharacter X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Lower floor bound $\aleph_0 \le \chi(X)$. -/
theorem aleph0_le_char : Cardinal.aleph0 ≤ char X := by simp

variable (X) in
/-- Raw character is bounded above by floored character: `spaceCharacter X ≤ char X`. -/
theorem spaceCharacter_le_char : spaceCharacter X ≤ char X := by simp

variable (X) in
/-- On a nonempty space $X$, $\chi(X) = \sup_{x \in X} \chi(x, X)$. -/
theorem char_eq_iSup_pointChar [Nonempty X] : char X = ⨆ x : X, pointChar x := by
  have hbdd : BddAbove (Set.range fun y : X ↦ pointChar y) :=
    ⟨char X, by
      rintro _ ⟨y, rfl⟩
      dsimp only
      rw [pointChar_eq_max, char_eq_max]
      exact max_le_max le_rfl (pointCharacter_le_spaceCharacter y)⟩
  refine le_antisymm ?_ (ciSup_le' fun x ↦ ?_)
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    rw [char_eq_max]
    refine max_le ?_ ?_
    · exact (le_max_left _ (pointCharacter x₀)).trans
        ((pointChar_eq_max x₀).symm.trans_le (le_ciSup hbdd x₀))
    · rw [spaceCharacter_def]
      exact ciSup_le' fun x ↦ (le_max_right Cardinal.aleph0 _).trans
        ((pointChar_eq_max x).symm.trans_le (le_ciSup hbdd x))
  · rw [pointChar_eq_max, char_eq_max]
    exact max_le_max le_rfl (pointCharacter_le_spaceCharacter x)

/-- Point tightness $t(X, x) = \aleph_0 + \mathrm{pointTightness}(x)$. -/
@[expose] noncomputable def pointTight (x : X) : Cardinal.{u} :=
  Cardinal.aleph0 + pointTightness x

/-- Definitional unfolding of `pointTight`. -/
theorem pointTight_def (x : X) : pointTight x = Cardinal.aleph0 + pointTightness x := rfl

@[simp, grind =] theorem pointTight_eq_max (x : X) :
    pointTight x = max Cardinal.aleph0 (pointTightness x) :=
  aleph0_add_eq_max _

variable (X) in
/-- Space tightness $t(X) = \aleph_0 + \mathrm{topologicalTightness}(X)$. -/
@[expose] noncomputable def tight : Cardinal.{u} :=
  Cardinal.aleph0 + topologicalTightness X

variable (X) in
/-- Definitional unfolding of `tight`. -/
theorem tight_def : tight X = Cardinal.aleph0 + topologicalTightness X := rfl

variable (X) in
@[simp, grind =] theorem tight_eq_max :
    tight X = max Cardinal.aleph0 (topologicalTightness X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Lower floor bound $\aleph_0 \le t(X)$. -/
theorem aleph0_le_tight : Cardinal.aleph0 ≤ tight X := by simp

variable (X) in
/-- Raw tightness is bounded above by floored tightness: `topologicalTightness X ≤ tight X`. -/
theorem topologicalTightness_le_tight : topologicalTightness X ≤ tight X := by simp

/-- Point pseudocharacter $\psi(x, X) = \aleph_0 + \mathrm{pointPseudocharacter}(x)$. -/
@[expose] noncomputable def pointPseudochar (x : X) : Cardinal.{u} :=
  Cardinal.aleph0 + pointPseudocharacter x

/-- Definitional unfolding of `pointPseudochar`. -/
theorem pointPseudochar_def (x : X) :
    pointPseudochar x = Cardinal.aleph0 + pointPseudocharacter x := rfl

@[simp, grind =] theorem pointPseudochar_eq_max (x : X) :
    pointPseudochar x = max Cardinal.aleph0 (pointPseudocharacter x) :=
  aleph0_add_eq_max _

variable (X) in
/-- Space pseudocharacter $\psi(X) = \aleph_0 + \mathrm{spacePseudocharacter}(X)$. -/
@[expose] noncomputable def pseudochar : Cardinal.{u} :=
  Cardinal.aleph0 + spacePseudocharacter X

variable (X) in
/-- Definitional unfolding of `pseudochar`. -/
theorem pseudochar_def : pseudochar X = Cardinal.aleph0 + spacePseudocharacter X := rfl

variable (X) in
@[simp, grind =] theorem pseudochar_eq_max :
    pseudochar X = max Cardinal.aleph0 (spacePseudocharacter X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Lower floor bound $\aleph_0 \le \psi(X)$. -/
theorem aleph0_le_pseudochar : Cardinal.aleph0 ≤ pseudochar X := by simp

variable (X) in
/-- Lindelöf number $l(X) = \aleph_0 + \mathrm{lindelofDegree}(X)$. -/
@[expose] noncomputable def lindelofNum : Cardinal.{u} :=
  Cardinal.aleph0 + lindelofDegree X

variable (X) in
/-- Definitional unfolding of `lindelofNum`. -/
theorem lindelofNum_def : lindelofNum X = Cardinal.aleph0 + lindelofDegree X := rfl

variable (X) in
@[simp, grind =] theorem lindelofNum_eq_max :
    lindelofNum X = max Cardinal.aleph0 (lindelofDegree X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Lower floor bound $\aleph_0 \le l(X)$. -/
theorem aleph0_le_lindelofNum : Cardinal.aleph0 ≤ lindelofNum X := by simp

variable (X) in
/-- A topological space $X$ is Lindelöf if and only if $l(X) = \aleph_0$. -/
theorem lindelofSpace_iff_lindelofNum_eq_aleph0 :
    LindelofSpace X ↔ lindelofNum X = Cardinal.aleph0 := by
  rw [lindelofSpace_iff_lindelofDegree_le_aleph0, lindelofNum_eq_max]
  exact ⟨max_eq_left, fun h ↦ (le_max_right _ _).trans_eq h⟩

variable (X) in
/-- Weak Lindelöf number $wl(X) = \aleph_0 + \mathrm{weakLindelofDegree}(X)$. -/
@[expose] noncomputable def weakLindelofNum : Cardinal.{u} :=
  Cardinal.aleph0 + weakLindelofDegree X

variable (X) in
/-- Definitional unfolding of `weakLindelofNum`. -/
theorem weakLindelofNum_def : weakLindelofNum X = Cardinal.aleph0 + weakLindelofDegree X := rfl

variable (X) in
@[simp, grind =] theorem weakLindelofNum_eq_max :
    weakLindelofNum X = max Cardinal.aleph0 (weakLindelofDegree X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Lower floor bound $\aleph_0 \le wl(X)$. -/
theorem aleph0_le_weakLindelofNum : Cardinal.aleph0 ≤ weakLindelofNum X := by simp

variable (X) in
/-- A space $X$ is weakly Lindelöf if and only if $wl(X) = \aleph_0$. -/
theorem isWeaklyLindelof_iff_weakLindelofNum_eq_aleph0 :
    IsWeaklyLindelof X ↔ weakLindelofNum X = Cardinal.aleph0 := by
  rw [isWeaklyLindelof_iff, weakLindelofNum_eq_max]
  exact ⟨max_eq_left, fun h ↦ (le_max_right _ _).trans_eq h⟩

variable (X) in
/-- Hereditary Lindelöf number $hl(X) = \aleph_0 + \mathrm{hereditaryLindelofDegree}(X)$. -/
@[expose] noncomputable def hereditaryLindelofNum : Cardinal.{u} :=
  Cardinal.aleph0 + hereditaryLindelofDegree X

variable (X) in
/-- Definitional unfolding of `hereditaryLindelofNum`. -/
theorem hereditaryLindelofNum_def :
    hereditaryLindelofNum X = Cardinal.aleph0 + hereditaryLindelofDegree X := rfl

variable (X) in
@[simp, grind =] theorem hereditaryLindelofNum_eq_max :
    hereditaryLindelofNum X = max Cardinal.aleph0 (hereditaryLindelofDegree X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Lower floor bound $\aleph_0 \le hl(X)$. -/
theorem aleph0_le_hereditaryLindelofNum :
    Cardinal.aleph0 ≤ hereditaryLindelofNum X := by simp

variable (X) in
/-- Hereditarily Lindelöf spaces ($hl(X) = \aleph_0$). -/
@[expose] def IsHereditarilyLindelof : Prop :=
  hereditaryLindelofNum X = Cardinal.aleph0

variable (X) in
/-- Definitional unfolding of `IsHereditarilyLindelof`. -/
theorem isHereditarilyLindelof_def :
    IsHereditarilyLindelof X = (hereditaryLindelofNum X = Cardinal.aleph0) := rfl

variable (X) in
@[simp, grind =] theorem isHereditarilyLindelof_iff :
    IsHereditarilyLindelof X ↔ hereditaryLindelofDegree X ≤ Cardinal.aleph0 := by
  rw [IsHereditarilyLindelof, hereditaryLindelofNum_eq_max]
  exact ⟨fun h ↦ (le_max_right _ _).trans_eq h, max_eq_left⟩

variable (X) in
/-- Density $d(X) = \aleph_0 + \mathrm{topologicalDensity}(X)$. -/
@[expose] noncomputable def densityCard : Cardinal.{u} :=
  Cardinal.aleph0 + topologicalDensity X

variable (X) in
/-- Definitional unfolding of `densityCard`. -/
theorem densityCard_def : densityCard X = Cardinal.aleph0 + topologicalDensity X := rfl

variable (X) in
@[simp, grind =] theorem densityCard_eq_max :
    densityCard X = max Cardinal.aleph0 (topologicalDensity X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Hereditary density $hd(X) = \aleph_0 + \mathrm{hereditaryDensity}(X)$. -/
@[expose] noncomputable def hereditaryDensityCard : Cardinal.{u} :=
  Cardinal.aleph0 + hereditaryDensity X

variable (X) in
/-- Definitional unfolding of `hereditaryDensityCard`. -/
theorem hereditaryDensityCard_def :
    hereditaryDensityCard X = Cardinal.aleph0 + hereditaryDensity X := rfl

variable (X) in
@[simp, grind =] theorem hereditaryDensityCard_eq_max :
    hereditaryDensityCard X = max Cardinal.aleph0 (hereditaryDensity X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Lower floor bound $\aleph_0 \le hd(X)$. -/
theorem aleph0_le_hereditaryDensityCard :
    Cardinal.aleph0 ≤ hereditaryDensityCard X := by simp

variable (X) in
/-- Hereditarily separable spaces ($hd(X) = \aleph_0$). -/
@[expose] def IsHereditarilySeparable : Prop :=
  hereditaryDensityCard X = Cardinal.aleph0

variable (X) in
/-- Definitional unfolding of `IsHereditarilySeparable`. -/
theorem isHereditarilySeparable_def :
    IsHereditarilySeparable X = (hereditaryDensityCard X = Cardinal.aleph0) := rfl

variable (X) in
@[simp, grind =] theorem isHereditarilySeparable_iff :
    IsHereditarilySeparable X ↔ hereditaryDensity X ≤ Cardinal.aleph0 := by
  rw [IsHereditarilySeparable, hereditaryDensityCard_eq_max]
  exact ⟨fun h ↦ (le_max_right _ _).trans_eq h, max_eq_left⟩

/-- Point density tightness $dt(x, X) = \aleph_0 + \mathrm{pointDensityTightness}(x)$. -/
@[expose] noncomputable def pointDensityTight (x : X) : Cardinal.{u} :=
  Cardinal.aleph0 + pointDensityTightness x

/-- Definitional unfolding of `pointDensityTight`. -/
theorem pointDensityTight_def (x : X) :
    pointDensityTight x = Cardinal.aleph0 + pointDensityTightness x := rfl

@[simp, grind =] theorem pointDensityTight_eq_max (x : X) :
    pointDensityTight x = max Cardinal.aleph0 (pointDensityTightness x) :=
  aleph0_add_eq_max _

variable (X) in
/-- Density tightness $dt(X) = \aleph_0 + \mathrm{densityTightness}(X)$. -/
@[expose] noncomputable def densityTight : Cardinal.{u} :=
  Cardinal.aleph0 + densityTightness X

variable (X) in
/-- Definitional unfolding of `densityTight`. -/
theorem densityTight_def : densityTight X = Cardinal.aleph0 + densityTightness X := rfl

variable (X) in
@[simp, grind =] theorem densityTight_eq_max :
    densityTight X = max Cardinal.aleph0 (densityTightness X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Lower floor bound $\aleph_0 \le dt(X)$. -/
theorem aleph0_le_densityTight : Cardinal.aleph0 ≤ densityTight X := by simp

variable (X) in
/-- Cellularity (Souslin number) $c(X) = \aleph_0 + \mathrm{cellularity}(X)$. -/
@[expose] noncomputable def cellularityCard : Cardinal.{u} :=
  Cardinal.aleph0 + cellularity X

variable (X) in
/-- Definitional unfolding of `cellularityCard`. -/
theorem cellularityCard_def : cellularityCard X = Cardinal.aleph0 + cellularity X := rfl

variable (X) in
@[simp, grind =] theorem cellularityCard_eq_max :
    cellularityCard X = max Cardinal.aleph0 (cellularity X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Lower floor bound $\aleph_0 \le c(X)$. -/
theorem aleph0_le_cellularityCard : Cardinal.aleph0 ≤ cellularityCard X := by simp

variable (X) in
/-- A space $X$ has the Souslin property if and only if $c(X) = \aleph_0$. -/
theorem hasSuslinProperty_iff_cellularityCard_eq_aleph0 :
    HasSuslinProperty X ↔ cellularityCard X = Cardinal.aleph0 := by
  rw [hasSuslinProperty_iff, cellularityCard_eq_max]
  exact ⟨max_eq_left, fun h ↦ (le_max_right _ _).trans_eq h⟩

variable (X) in
/-- Spread $s(X) = \aleph_0 + \mathrm{topologicalSpread}(X)$. -/
@[expose] noncomputable def spreadCard : Cardinal.{u} :=
  Cardinal.aleph0 + topologicalSpread X

variable (X) in
/-- Definitional unfolding of `spreadCard`. -/
theorem spreadCard_def : spreadCard X = Cardinal.aleph0 + topologicalSpread X := rfl

variable (X) in
@[simp, grind =] theorem spreadCard_eq_max :
    spreadCard X = max Cardinal.aleph0 (topologicalSpread X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Lower floor bound $\aleph_0 \le s(X)$. -/
theorem aleph0_le_spreadCard : Cardinal.aleph0 ≤ spreadCard X := by simp

variable (X) in
/-- Weight $w(X) = \aleph_0 + \mathrm{topologicalWeight}(X)$. -/
@[expose] noncomputable def weightCard : Cardinal.{u} :=
  Cardinal.aleph0 + topologicalWeight X

variable (X) in
/-- Definitional unfolding of `weightCard`. -/
theorem weightCard_def : weightCard X = Cardinal.aleph0 + topologicalWeight X := rfl

variable (X) in
@[simp, grind =] theorem weightCard_eq_max :
    weightCard X = max Cardinal.aleph0 (topologicalWeight X) :=
  aleph0_add_eq_max _

variable (X) in
/-- Lower floor bound $\aleph_0 \le w(X)$. -/
theorem aleph0_le_weightCard : Cardinal.aleph0 ≤ weightCard X := by simp

end InvariantDefs

section SingleSpace

variable {X : Type u} [TopologicalSpace X]

/-- A space $X$ is first countable if and only if $\chi(X) = \aleph_0$. -/
theorem firstCountableTopology_iff_char_eq_aleph0 :
    FirstCountableTopology X ↔ char X = Cardinal.aleph0 := by
  rw [← spaceCharacter_le_aleph0_iff_firstCountableTopology, char_eq_max]
  exact ⟨max_eq_left, fun h ↦ (le_max_right _ _).trans_eq h⟩

/-- A space $X$ has countable tightness if and only if $t(X) = \aleph_0$. -/
theorem isCountablyTight_iff_tight_eq_aleph0 :
    IsCountablyTight X ↔ tight X = Cardinal.aleph0 := by
  rw [isCountablyTight_iff_topologicalTightness_le_aleph0, tight_eq_max]
  exact ⟨max_eq_left, fun h ↦ (le_max_right _ _).trans_eq h⟩

/-- Tightness is at most character: $t(X) \le \chi(X)$. -/
theorem tight_le_char : tight X ≤ char X := by
  rw [tight_eq_max, char_eq_max]
  exact max_le_max le_rfl (topologicalTightness_le_spaceCharacter X)

/-- Pseudocharacter is at most character: $\psi(X) \le \chi(X)$. -/
theorem pseudochar_le_char : pseudochar X ≤ char X := by
  rw [pseudochar_eq_max, char_eq_max]
  exact max_le_max le_rfl (spacePseudocharacter_le_spaceCharacter X)

/-- Weak Lindelöf number is at most Lindelöf number: $wl(X) \le l(X)$. -/
theorem weakLindelofNum_le_lindelofNum : weakLindelofNum X ≤ lindelofNum X := by
  rw [weakLindelofNum_eq_max, lindelofNum_eq_max]
  exact max_le_max le_rfl (weakLindelofDegree_le_lindelofDegree X)

/-- Density tightness is at most tightness: $dt(X) \le t(X)$. -/
theorem densityTight_le_tight : densityTight X ≤ tight X := by
  rw [densityTight_eq_max, tight_eq_max]
  exact max_le_max le_rfl (densityTightness_le_topologicalTightness X)

/-- Cellularity is at most spread: $c(X) \le s(X)$. -/
theorem cellularityCard_le_spreadCard : cellularityCard X ≤ spreadCard X := by
  rw [cellularityCard_eq_max, spreadCard_eq_max]
  exact max_le_max le_rfl (cellularity_le_topologicalSpread X)

/-- Spread is at most hereditary density: $s(X) \le hd(X)$. -/
theorem spreadCard_le_hereditaryDensityCard : spreadCard X ≤ hereditaryDensityCard X := by
  rw [spreadCard_eq_max, hereditaryDensityCard_eq_max]
  exact max_le_max le_rfl (topologicalSpread_le_hereditaryDensity X)

/-- Spread is at most hereditary Lindelöf number: $s(X) \le hl(X)$. -/
theorem spreadCard_le_hereditaryLindelofNum : spreadCard X ≤ hereditaryLindelofNum X := by
  rw [spreadCard_eq_max, hereditaryLindelofNum_eq_max]
  exact max_le_max le_rfl (topologicalSpread_le_hereditaryLindelofDegree X)

/-- Hereditary density is at most weight: $hd(X) \le w(X)$. -/
theorem hereditaryDensityCard_le_weightCard : hereditaryDensityCard X ≤ weightCard X := by
  rw [hereditaryDensityCard_eq_max, weightCard_eq_max]
  exact max_le_max le_rfl (hereditaryDensity_le_topologicalWeight X)

/-- Hereditary Lindelöf number is at most weight: $hl(X) \le w(X)$. -/
theorem hereditaryLindelofNum_le_weightCard : hereditaryLindelofNum X ≤ weightCard X := by
  rw [hereditaryLindelofNum_eq_max, weightCard_eq_max]
  exact max_le_max le_rfl (hereditaryLindelofDegree_le_topologicalWeight X)

/-- Lindelöf number is at most hereditary Lindelöf number: $l(X) \le hl(X)$. -/
theorem lindelofNum_le_hereditaryLindelofNum : lindelofNum X ≤ hereditaryLindelofNum X := by
  rw [lindelofNum_eq_max, hereditaryLindelofNum_eq_max]
  exact max_le_max le_rfl (lindelofDegree_le_hereditaryLindelofDegree X)

/-- Lindelöf number is at most weight: $l(X) \le w(X)$. -/
theorem lindelofNum_le_weightCard : lindelofNum X ≤ weightCard X :=
  lindelofNum_le_hereditaryLindelofNum.trans hereditaryLindelofNum_le_weightCard

end SingleSpace

/-- Upper bound $w(Q_p(X, Y)) \le \max(\aleph_0, \mathrm{lift}\,\#X)$ for any space $X$ and
second-countable space $Y$. -/
theorem weightCard_pointwiseQuasicontinuousMap_le (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology Y] :
    weightCard (PointwiseQuasicontinuousMap X Y) ≤
      max Cardinal.aleph0 (Cardinal.lift.{v} #X) := by
  rw [weightCard_eq_max]
  refine max_le (le_max_left _ _) ?_
  obtain ⟨ℬ, hℬ, hcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight (X → Y)
  have hsub : topologicalWeight (PointwiseQuasicontinuousMap X Y) ≤ topologicalWeight (X → Y) := by
    rw [← hcard]
    have hind : IsInducing
        (DFunLike.coe : PointwiseQuasicontinuousMap X Y → (X → Y)) :=
      PointwiseQuasicontinuousMap.isInducing_coeFn
    have hbasis : IsTopologicalBasis
        ((fun B : Set (X → Y) ↦ (DFunLike.coe ⁻¹' B : Set (PointwiseQuasicontinuousMap X Y))) ''
          ℬ) := by
      rw [hind.eq_induced]
      exact hℬ.induced _
    exact (topologicalWeight_le_card_of_isTopologicalBasis hbasis).trans Cardinal.mk_image_le
  exact hsub.trans (topologicalWeight_pi_le_max_aleph0 X Y)

/-- On $\mathbb{R}$, $w(Q_p(\mathbb{R}, \mathbb{R})) = \mathfrak{c}$. -/
theorem weightCard_pointwiseQuasicontinuousMap_real :
    weightCard (PointwiseQuasicontinuousMap ℝ ℝ) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have h := weightCard_pointwiseQuasicontinuousMap_le ℝ ℝ
    simpa [Cardinal.mk_real, max_eq_right Cardinal.aleph0_le_continuum] using h
  · classical
    let f : ℝ → PointwiseQuasicontinuousMap ℝ ℝ := fun a ↦
      PointwiseQuasicontinuousMap.ofQuasicontinuousMap
        ⟨fun t ↦ if t ∈ closure (Set.Ioo a (a + 1)) then (1 : ℝ) else 0,
          isQuasicontinuous_ite_mem_closure_of_isOpen isOpen_Ioo 1 0⟩
    have hf_eval : ∀ a t : ℝ, f a t = if t ∈ Set.Icc a (a + 1) then (1 : ℝ) else 0 := fun a t ↦ by
      change (if t ∈ closure (Set.Ioo a (a + 1)) then (1 : ℝ) else 0) = _
      rw [closure_Ioo (by linarith : a ≠ a + 1)]
      by_cases hm : t ∈ Set.Icc a (a + 1)
      · rw [ite_eq_left hm, ite_eq_left hm]
      · rw [ite_eq_right hm, ite_eq_right hm]
    have hinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : f a a = 1 := by rw [hf_eval, ite_eq_left ⟨le_rfl, by linarith⟩]
        have h2 : f b a = 0 := by rw [hf_eval, ite_eq_right (fun hm ↦ not_le_of_gt hlt hm.1)]
        have heq : f a a = f b a := congrArg (fun g : PointwiseQuasicontinuousMap ℝ ℝ ↦ g a) hab
        linarith
      · have h1 : f b b = 1 := by rw [hf_eval, ite_eq_left ⟨le_rfl, by linarith⟩]
        have h2 : f a b = 0 := by rw [hf_eval, ite_eq_right (fun hm ↦ not_le_of_gt hgt hm.1)]
        have heq : f a b = f b b := congrArg (fun g : PointwiseQuasicontinuousMap ℝ ℝ ↦ g b) hab
        linarith
    have hdisc : DiscreteTopology ↥(Set.range f) := by
      rw [discreteTopology_subtype_iff_exists_isOpen]
      rintro ⟨_, a, rfl⟩
      let V : Set ℝ := Set.Ioo (1 / 2 : ℝ) (3 / 2)
      let N : Set (PointwiseQuasicontinuousMap ℝ ℝ) :=
        PointwiseQuasicontinuousMap.subbaseSet a V ∩
          PointwiseQuasicontinuousMap.subbaseSet (a + 1) V
      refine ⟨N, (PointwiseQuasicontinuousMap.isOpen_subbaseSet isOpen_Ioo).inter
          (PointwiseQuasicontinuousMap.isOpen_subbaseSet isOpen_Ioo), ?_, ?_⟩
      · constructor
        · change f a a ∈ V
          rw [hf_eval, ite_eq_left ⟨le_rfl, by linarith⟩]
          exact ⟨by norm_num, by norm_num⟩
        · change f a (a + 1) ∈ V
          rw [hf_eval, ite_eq_left ⟨by linarith, le_rfl⟩]
          exact ⟨by norm_num, by norm_num⟩
      · rintro _ ⟨⟨hga, hga1⟩, b, rfl⟩
        change f b a ∈ V at hga
        change f b (a + 1) ∈ V at hga1
        have ha_mem : a ∈ Set.Icc b (b + 1) := by
          by_contra hnot
          rw [hf_eval, ite_eq_right hnot] at hga
          linarith [hga.1]
        have ha1_mem : a + 1 ∈ Set.Icc b (b + 1) := by
          by_contra hnot
          rw [hf_eval, ite_eq_right hnot] at hga1
          linarith [hga1.1]
        have hab : b = a := by linarith [ha_mem.1, ha1_mem.2]
        exact Set.mem_singleton_iff.mpr (congrArg f hab)
    calc
      Cardinal.continuum = #ℝ := Cardinal.mk_real.symm
      _ = #(Set.range f) := (Cardinal.mk_range_eq f hinj).symm
      _ ≤ topologicalSpread (PointwiseQuasicontinuousMap ℝ ℝ) :=
        card_le_topologicalSpread_of_discreteTopology hdisc
      _ ≤ hereditaryDensity (PointwiseQuasicontinuousMap ℝ ℝ) :=
        topologicalSpread_le_hereditaryDensity _
      _ ≤ topologicalWeight (PointwiseQuasicontinuousMap ℝ ℝ) :=
        hereditaryDensity_le_topologicalWeight _
      _ ≤ weightCard (PointwiseQuasicontinuousMap ℝ ℝ) := by
        rw [weightCard_eq_max]; exact le_max_right _ _

/-- The $\aleph_0$-floored character of $\mathbb{R}$ equals $\aleph_0$. -/
theorem char_real : char ℝ = Cardinal.aleph0 :=
  firstCountableTopology_iff_char_eq_aleph0.mp inferInstance

/-- The $\aleph_0$-floored Lindelöf number of $\mathbb{R}$ equals $\aleph_0$. -/
theorem lindelofNum_real : lindelofNum ℝ = Cardinal.aleph0 :=
  (lindelofSpace_iff_lindelofNum_eq_aleph0 ℝ).mp inferInstance

/-- The $\aleph_0$-floored weak Lindelöf number of $\mathbb{R}$ equals $\aleph_0$. -/
theorem weakLindelofNum_real : weakLindelofNum ℝ = Cardinal.aleph0 := by
  simp [weakLindelofDegree_real]

/-- The $\aleph_0$-floored hereditary Lindelöf number of $\mathbb{R}$ equals $\aleph_0$. -/
theorem hereditaryLindelofNum_real : hereditaryLindelofNum ℝ = Cardinal.aleph0 := by
  simp [hereditaryLindelofDegree_real]

/-- The $\aleph_0$-floored hereditary density of $\mathbb{R}$ equals $\aleph_0$. -/
theorem hereditaryDensityCard_real : hereditaryDensityCard ℝ = Cardinal.aleph0 := by
  simp [hereditaryDensity_real]

/-- The $\aleph_0$-floored density tightness of $\mathbb{R}$ equals $\aleph_0$. -/
theorem densityTight_real : densityTight ℝ = Cardinal.aleph0 := by
  simp [densityTightness_real]

/-- The $\aleph_0$-floored cellularity of $\mathbb{R}$ equals $\aleph_0$. -/
theorem cellularityCard_real : cellularityCard ℝ = Cardinal.aleph0 :=
  (hasSuslinProperty_iff_cellularityCard_eq_aleph0 ℝ).mp hasSuslinProperty_real

/-- The $\aleph_0$-floored spread of $\mathbb{R}$ equals $\aleph_0$. -/
theorem spreadCard_real : spreadCard ℝ = Cardinal.aleph0 := by
  refine le_antisymm ?_ (aleph0_le_spreadCard ℝ)
  exact spreadCard_le_hereditaryDensityCard.trans_eq hereditaryDensityCard_real

end Papers.arxiv_2610_33506
