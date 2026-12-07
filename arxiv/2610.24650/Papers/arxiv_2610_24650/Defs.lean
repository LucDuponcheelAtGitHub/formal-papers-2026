module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Flimmel, "Void probabilities for
   perturbed lattices under mixing", arXiv:2610.24650, https://arxiv.org/abs/2610.24650.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import PaperLib.Probability.PointProcess.StationaryPalm.Stationarity
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Statistics.TimeSeries.Mixing
public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Measurability


/-!
# Section 2 Definitions, Fubini Disintegration, and Stationarity for Perturbed Lattices

Formalizes Section 2 of Daniela Flimmel, *Void probabilities for perturbed lattices under
mixing* (`arXiv:2610.24650v1`):

- **Integer lattice algebraic and modular separation helpers**: `latticePoint_zero`,
  `latticePoint_add`, `latticePoint_neg`, `latticePoint_injective`,
  `latticeCube_eq_vadd_latticePoint`, and `le_dist_latticePoint_of_mod_eq` for
  `TauCeti.latticePoint`.
- **Stationary fields and perturbed lattices**: `IsStationaryField`, `perturbedLattice`,
  `IsPerturbedLattice`, `IsIndepPerturbedLattice`, `IsStationarizedLattice`,
  `isIndepPerturbedLattice_of_iIndepFun_identDistrib`, and `isPerturbedLattice_of_stationarized`.
- **Void probabilities and Fubini disintegration**: `voidProbField`,
  `voidProbField_eq_toReal_voidProb`, `voidProbField_eq_lintegral`, and `voidProbField_eq_integral`.
- **Spatial stationarity**: `IsPerturbedLattice.isStationaryRandomMeasure` and
  `IsPerturbedLattice.voidProbField_vadd`.
- **Mixing coefficients and hitting probabilities**: `fieldSubSigma`, `latticeSetEDist`,
  `latticeSetDist`, `ofReal_le_latticeSetEDist_iff`, `fieldAlpha`, and `hitProb` via
  `ProbabilityTheory.alphaMixing`.

## Source correspondence

- `void_probabilities_v3__1_.tex` (`arXiv:2610.24650v1`):
  - Section 2: `IsStationaryField`, `perturbedLattice`,
    `IsPerturbedLattice`, `IsIndepPerturbedLattice`, `IsStationarizedLattice`.
  - Section 2 (void probabilities): `voidProbField`.
  - Section 2:
    `ProbabilityTheory.alphaMixing`, `fieldSubSigma`, `latticeSetEDist`, `latticeSetDist`,
    `fieldAlpha`.
  - Section 3: `hitProb`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2610_24650

/-! ### 1. Integer Lattice Embedding Helpers and Modular Separation -/

section LatticePoint

/-- Embedding of the origin `0 : Fin d → ℤ` under `TauCeti.latticePoint`. -/
theorem latticePoint_zero (d : ℕ) :
    (TauCeti.latticePoint (0 : Fin d → ℤ) : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext m; simp

/-- Additivity of `TauCeti.latticePoint` with respect to lattice index addition. -/
theorem latticePoint_add {d : ℕ} (i j : Fin d → ℤ) :
    TauCeti.latticePoint (i + j) = TauCeti.latticePoint i + TauCeti.latticePoint j := by
  ext m; simp

/-- Negation of `TauCeti.latticePoint` with respect to lattice index negation. -/
theorem latticePoint_neg {d : ℕ} (i : Fin d → ℤ) :
    TauCeti.latticePoint (-i) = -TauCeti.latticePoint i := by
  ext m; simp

/-- Injectivity of `TauCeti.latticePoint` on `Fin d → ℤ`. -/
theorem latticePoint_injective (d : ℕ) :
    Function.Injective (TauCeti.latticePoint : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) := by
  intro i j hij
  ext m
  have hm := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x m) hij
  simpa using hm

/-- Every unit lattice cell `latticeCube d k` is the translate of `halfOpenUnitCube d` by
`TauCeti.latticePoint k`. -/
theorem latticeCube_eq_vadd_latticePoint (d : ℕ) (k : Fin d → ℤ) :
    ProbabilityTheory.latticeCube d k =
      TauCeti.latticePoint k +ᵥ ProbabilityTheory.halfOpenUnitCube d := by
  rw [ProbabilityTheory.latticeCube_eq_vadd_halfOpenUnitCube d k]
  congr 1
  ext m
  simp

/-- Two distinct lattice points congruent modulo `L` in every coordinate are separated by
Euclidean distance at least `L`. -/
theorem le_dist_latticePoint_of_mod_eq {d L : ℕ} {i j : Fin d → ℤ} (hij : i ≠ j)
    (hmod : ∀ m, (i m : ℤ) % (L : ℤ) = (j m : ℤ) % (L : ℤ)) :
    (L : ℝ) ≤ dist (TauCeti.latticePoint i) (TauCeti.latticePoint j) := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hij
  have heq_mod : (i m - j m) % (L : ℤ) = 0 := by
    rw [Int.sub_emod, hmod m, sub_self, Int.zero_emod]
  have hdvd : (L : ℤ) ∣ i m - j m := Int.dvd_of_emod_eq_zero heq_mod
  have hne : i m - j m ≠ 0 := sub_ne_zero.mpr hm
  have hnat_le : L ≤ (i m - j m).natAbs := by
    have hL : L = (L : ℤ).natAbs := (Int.natAbs_natCast L).symm
    rw [hL]
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd)
  have habs_int : (L : ℤ) ≤ |i m - j m| := by
    calc (L : ℤ) ≤ ((i m - j m).natAbs : ℤ) := by exact_mod_cast hnat_le
      _ = |i m - j m| := Int.natCast_natAbs (i m - j m)
  have habs_real : (L : ℝ) ≤ |(i m : ℝ) - (j m : ℝ)| := by
    have hcast : ((L : ℤ) : ℝ) ≤ ((|i m - j m| : ℤ) : ℝ) := by exact_mod_cast habs_int
    simpa [Int.cast_abs] using hcast
  have hcoord : |(i m : ℝ) - (j m : ℝ)| ≤
      dist (TauCeti.latticePoint i) (TauCeti.latticePoint j) := by
    simpa [dist_eq_norm, Real.norm_eq_abs, TauCeti.latticePoint_apply] using
      PiLp.norm_apply_le (TauCeti.latticePoint i - TauCeti.latticePoint j) m
  exact habs_real.trans hcoord

end LatticePoint

/-! ### 2. Strictly Stationary Random Fields on `ℤ^d` -/

section StationaryField

/-- A random field `p : (Fin d → ℤ) → Ω → E` is strictly stationary under `P` if each coordinate
`p i` is measurable and every lattice translation `i ↦ i + j` preserves the joint distribution of
`p` under `P`. -/
def IsStationaryField {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (d : ℕ) (P : Measure Ω) (p : (Fin d → ℤ) → Ω → E) : Prop :=
  (∀ i, Measurable (p i)) ∧
    ∀ j : Fin d → ℤ, IdentDistrib (fun ω i ↦ p (i + j) ω) (fun ω i ↦ p i ω) P P

/-- Defining equation for `IsStationaryField`. -/
theorem isStationaryField_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (d : ℕ) (P : Measure Ω) (p : (Fin d → ℤ) → Ω → E) :
    IsStationaryField d P p = ((∀ i, Measurable (p i)) ∧
      ∀ j : Fin d → ℤ, IdentDistrib (fun ω i ↦ p (i + j) ω) (fun ω i ↦ p i ω) P P) := (rfl)

/-- Equivalence characterization for `IsStationaryField`. -/
@[simp, grind =]
theorem isStationaryField_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (d : ℕ) (P : Measure Ω) (p : (Fin d → ℤ) → Ω → E) :
    IsStationaryField d P p ↔ (∀ i, Measurable (p i)) ∧
      ∀ j : Fin d → ℤ, IdentDistrib (fun ω i ↦ p (i + j) ω) (fun ω i ↦ p i ω) P P := Iff.rfl

/-- Coordinate measurability of a stationary random field. -/
theorem IsStationaryField.measurable_eval {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {d : ℕ} {P : Measure Ω} {p : (Fin d → ℤ) → Ω → E} (hp : IsStationaryField d P p)
    (i : Fin d → ℤ) : Measurable (p i) :=
  hp.1 i

/-- Joint measurability of a stationary random field as a path-valued map. -/
theorem IsStationaryField.measurable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {d : ℕ} {P : Measure Ω} {p : (Fin d → ℤ) → Ω → E} (hp : IsStationaryField d P p) :
    Measurable (fun ω i ↦ p i ω) :=
  measurable_pi_iff.mpr hp.1

/-- Marginal equality in distribution of any two coordinates `p i` and `p j` of a stationary
random field. -/
theorem IsStationaryField.identDistrib_eval {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {d : ℕ} {P : Measure Ω} {p : (Fin d → ℤ) → Ω → E} (hp : IsStationaryField d P p)
    (i j : Fin d → ℤ) : IdentDistrib (p i) (p j) P P := by
  have hcomp := (hp.2 (i - j)).comp (measurable_pi_apply j)
  simpa only [Function.comp_def, add_sub_cancel] using hcomp

/-- Forward index-shift invariance in distribution of a stationary random field. -/
theorem IsStationaryField.identDistrib_add {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {d : ℕ} {P : Measure Ω} {p : (Fin d → ℤ) → Ω → E} (hp : IsStationaryField d P p)
    (j : Fin d → ℤ) :
    IdentDistrib (fun ω i ↦ p (i + j) ω) (fun ω i ↦ p i ω) P P :=
  hp.2 j

/-- Backward index-shift invariance in distribution of a stationary random field. -/
theorem IsStationaryField.identDistrib_sub {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {d : ℕ} {P : Measure Ω} {p : (Fin d → ℤ) → Ω → E} (hp : IsStationaryField d P p)
    (j : Fin d → ℤ) :
    IdentDistrib (fun ω i ↦ p (i - j) ω) (fun ω i ↦ p i ω) P P := by
  simpa only [sub_eq_add_neg] using hp.2 (-j)

end StationaryField

/-! ### 3. Perturbed, Independently Perturbed, and Stationarized Lattices -/

section PerturbedLattice

/-- The perturbed lattice random counting measure `∑ i ∈ ℤ^d, δ_{i + p_i + U}` on
`EuclideanSpace ℝ (Fin d)` associated with displacement field `p` and shift `U`. -/
def perturbedLattice {Ω : Type*} (d : ℕ)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum fun i : Fin d → ℤ ↦ Measure.dirac (TauCeti.latticePoint i + p i ω + U ω)

/-- Defining equation for `perturbedLattice`. -/
theorem perturbedLattice_def {Ω : Type*} (d : ℕ)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    perturbedLattice d p U ω =
      Measure.sum fun i : Fin d → ℤ ↦ Measure.dirac (TauCeti.latticePoint i + p i ω + U ω) := (rfl)

/-- Evaluation of `perturbedLattice d p U ω` on a measurable set `B`. -/
theorem perturbedLattice_apply {Ω : Type*} (d : ℕ)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    perturbedLattice d p U ω B =
      ∑' i : Fin d → ℤ, Measure.dirac (TauCeti.latticePoint i + p i ω + U ω) B := by
  rw [perturbedLattice_def, Measure.sum_apply _ hB]

/-- Equivalence between `perturbedLattice d p U ω B = 0` and absence of all displaced lattice
points from `B`. -/
theorem perturbedLattice_apply_eq_zero_iff {Ω : Type*} (d : ℕ)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (B : Set (EuclideanSpace ℝ (Fin d))) :
    perturbedLattice d p U ω B = 0 ↔ ∀ i, TauCeti.latticePoint i + p i ω + U ω ∉ B := by
  rw [perturbedLattice_def]
  let x : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun i ↦ TauCeti.latticePoint i + p i ω + U ω
  change Measure.sum (fun i ↦ Measure.dirac (x i)) B = 0 ↔ ∀ i, x i ∉ B
  refine ⟨fun hsum i hi ↦ ?_, fun hnot ↦ ?_⟩
  · have h1 : (1 : ℝ≥0∞) = Measure.dirac (x i) {x i} := by
      rw [Measure.dirac_apply' (x i) (measurableSet_singleton (x i))]
      simp
    have hle1 : Measure.dirac (x i) {x i} ≤ Measure.dirac (x i) B :=
      measure_mono (Set.singleton_subset_iff.mpr hi)
    have hle2 : Measure.dirac (x i) B ≤ Measure.sum (fun j ↦ Measure.dirac (x j)) B :=
      Measure.le_sum (fun j ↦ Measure.dirac (x j)) i B
    have hbot : (1 : ℝ≥0∞) ≤ 0 := h1.trans_le (hle1.trans (hle2.trans_eq hsum))
    exact one_ne_zero (le_bot_iff.mp hbot)
  · have hsub : B ⊆ (Set.range x)ᶜ := fun y hy ⟨i, hi⟩ ↦ hnot i (hi ▸ hy)
    have hmeas : MeasurableSet (Set.range x)ᶜ := (Set.countable_range x).measurableSet.compl
    have hzero : Measure.sum (fun i ↦ Measure.dirac (x i)) (Set.range x)ᶜ = 0 := by
      rw [Measure.sum_apply _ hmeas, tsum_eq_zero_iff]
      intro i
      rw [Measure.dirac_apply' _ hmeas, indicator_of_notMem (by simp)]
    exact measure_mono_null hsub hzero

/-- Predicate asserting that `(p, U)` on `(Ω, P)` defines a stationary perturbed lattice:
`P` is a probability measure, `p` is a strictly stationary random field on `ℤ^d`, `U` is a
measurable random vector uniformly distributed on `[0, 1)^d`, and `p` and `U` are
independent. -/
def IsPerturbedLattice {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsProbabilityMeasure P ∧
    IsStationaryField d P p ∧
    Measurable U ∧
    P.map U = volume.restrict (ProbabilityTheory.halfOpenUnitCube d) ∧
    IndepFun (fun ω i ↦ p i ω) U P

/-- Defining equation for `IsPerturbedLattice`. -/
theorem isPerturbedLattice_def {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) :
    IsPerturbedLattice d P p U = (IsProbabilityMeasure P ∧
      IsStationaryField d P p ∧
      Measurable U ∧
      P.map U = volume.restrict (ProbabilityTheory.halfOpenUnitCube d) ∧
      IndepFun (fun ω i ↦ p i ω) U P) := (rfl)

/-- Equivalence characterization for `IsPerturbedLattice`. -/
@[simp, grind =]
theorem isPerturbedLattice_iff {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) :
    IsPerturbedLattice d P p U ↔ IsProbabilityMeasure P ∧
      IsStationaryField d P p ∧
      Measurable U ∧
      P.map U = volume.restrict (ProbabilityTheory.halfOpenUnitCube d) ∧
      IndepFun (fun ω i ↦ p i ω) U P := Iff.rfl

/-- Sample-space probability property of a perturbed lattice. -/
theorem IsPerturbedLattice.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U) :
    IsProbabilityMeasure P :=
  h.1

/-- Stationarity of the displacement field of a perturbed lattice. -/
theorem IsPerturbedLattice.isStationaryField {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U) :
    IsStationaryField d P p :=
  h.2.1

/-- Measurability of the stationarizing shift `U` of a perturbed lattice. -/
theorem IsPerturbedLattice.measurable_shift {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U) :
    Measurable U :=
  h.2.2.1

/-- Pushforward law of the stationarizing shift `U` of a perturbed lattice. -/
theorem IsPerturbedLattice.map_shift {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U) :
    P.map U = volume.restrict (ProbabilityTheory.halfOpenUnitCube d) :=
  h.2.2.2.1

/-- `HasLaw` formulation for the uniform stationarizing shift `U` on `[0, 1)^d`. -/
theorem IsPerturbedLattice.hasLaw_shift {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U) :
    HasLaw U (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) P :=
  ⟨h.measurable_shift.aemeasurable, h.map_shift⟩

/-- Independence between the displacement field `p` and the stationarizing shift `U`. -/
theorem IsPerturbedLattice.indepFun {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U) :
    IndepFun (fun ω i ↦ p i ω) U P :=
  h.2.2.2.2

/-- Giry measurability of `perturbedLattice d p U`. -/
theorem IsPerturbedLattice.measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U) :
    Measurable (perturbedLattice d p U) := by
  have hpts : Measurable fun ω (i : Fin d → ℤ) ↦ TauCeti.latticePoint i + p i ω + U ω :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_const.add (h.isStationaryField.measurable_eval i)).add h.measurable_shift
  exact TauCeti.MeasureTheory.measurable_sum_dirac.comp hpts

/-- Predicate asserting that `(p, U)` defines an independently perturbed lattice: a perturbed
lattice whose displacements `{p_i : i ∈ ℤ^d}` are mutually independent. -/
def IsIndepPerturbedLattice {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsPerturbedLattice d P p U ∧ iIndepFun p P

/-- Defining equation for `IsIndepPerturbedLattice`. -/
theorem isIndepPerturbedLattice_def {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) :
    IsIndepPerturbedLattice d P p U = (IsPerturbedLattice d P p U ∧ iIndepFun p P) := (rfl)

/-- Equivalence characterization for `IsIndepPerturbedLattice`. -/
@[simp, grind =]
theorem isIndepPerturbedLattice_iff {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) :
    IsIndepPerturbedLattice d P p U ↔ IsPerturbedLattice d P p U ∧ iIndepFun p P := Iff.rfl

/-- Underlying perturbed-lattice structure of an independently perturbed lattice. -/
theorem IsIndepPerturbedLattice.isPerturbedLattice {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsIndepPerturbedLattice d P p U) :
    IsPerturbedLattice d P p U :=
  h.1

/-- Mutual independence of the displacement field in an independently perturbed lattice. -/
theorem IsIndepPerturbedLattice.iIndepFun {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsIndepPerturbedLattice d P p U) :
    iIndepFun p P :=
  h.2

/-- Predicate asserting that `(p, U)` defines a stationarized lattice: `P` is a probability
measure, each `p i` is measurable and almost surely zero, and `U` is uniform on `[0, 1)^d`. -/
def IsStationarizedLattice {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ i, Measurable (p i)) ∧
    (∀ i, p i =ᵐ[P] 0) ∧
    Measurable U ∧
    P.map U = volume.restrict (ProbabilityTheory.halfOpenUnitCube d)

/-- Defining equation for `IsStationarizedLattice`. -/
theorem isStationarizedLattice_def {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) :
    IsStationarizedLattice d P p U = (IsProbabilityMeasure P ∧
      (∀ i, Measurable (p i)) ∧
      (∀ i, p i =ᵐ[P] 0) ∧
      Measurable U ∧
      P.map U = volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) := (rfl)

/-- Equivalence characterization for `IsStationarizedLattice`. -/
@[simp, grind =]
theorem isStationarizedLattice_iff {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) :
    IsStationarizedLattice d P p U ↔ IsProbabilityMeasure P ∧
      (∀ i, Measurable (p i)) ∧
      (∀ i, p i =ᵐ[P] 0) ∧
      Measurable U ∧
      P.map U = volume.restrict (ProbabilityTheory.halfOpenUnitCube d) := Iff.rfl

/-- An i.i.d. displacement field independent of a uniform shift `U` on `[0, 1)^d` forms an
independently perturbed lattice. -/
theorem isIndepPerturbedLattice_of_iIndepFun_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hp_meas : ∀ i, Measurable (p i))
    (hp_indep : iIndepFun p P)
    (hp_id : ∀ i, IdentDistrib (p i) (p 0) P P)
    (hU_meas : Measurable U)
    (hU_law : P.map U = volume.restrict (ProbabilityTheory.halfOpenUnitCube d))
    (hpU_indep : IndepFun (fun ω i ↦ p i ω) U P) :
    IsIndepPerturbedLattice d P p U := by
  refine ⟨⟨inferInstance, ⟨hp_meas, fun j ↦ ?_⟩, hU_meas, hU_law, hpU_indep⟩, hp_indep⟩
  refine ⟨(measurable_pi_iff.mpr fun i ↦ hp_meas (i + j)).aemeasurable,
    (measurable_pi_iff.mpr hp_meas).aemeasurable, ?_⟩
  have h1 := (hp_indep.precomp (Equiv.addRight j).injective).map_fun_eq_infinitePi_map
    (fun i ↦ hp_meas (i + j))
  have h2 := hp_indep.map_fun_eq_infinitePi_map hp_meas
  change P.map (fun ω i ↦ p (i + j) ω) = P.map (fun ω i ↦ p i ω)
  rw [h1, h2]
  congrm Measure.infinitePi fun i ↦ ?_
  exact (hp_id (i + j)).map_eq.trans (hp_id i).map_eq.symm

/-- Every stationarized lattice (`p_i = 0` almost surely for all `i`) is a perturbed lattice. -/
theorem isPerturbedLattice_of_stationarized {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsStationarizedLattice d P p U) :
    IsPerturbedLattice d P p U := by
  obtain ⟨hP, hp_meas, hp_zero, hU_meas, hU_law⟩ := h
  have hae : ∀ᵐ ω ∂P, ∀ i, p i ω = 0 := ae_all_iff.mpr hp_zero
  have hstat : IsStationaryField d P p := by
    refine ⟨hp_meas, fun j ↦ ?_⟩
    have hae_j : (fun ω i ↦ p (i + j) ω) =ᵐ[P] (fun ω i ↦ p i ω) :=
      hae.mono fun ω hω ↦ funext fun i ↦ (hω (i + j)).trans (hω i).symm
    exact IdentDistrib.of_ae_eq
      (measurable_pi_iff.mpr fun i ↦ hp_meas (i + j)).aemeasurable hae_j
  have hindep : IndepFun (fun ω i ↦ p i ω) U P := by
    have hconst : IndepFun (fun _ : Ω ↦ (fun _ : Fin d → ℤ ↦ (0 : EuclideanSpace ℝ (Fin d))))
        U P := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      by_cases h0 : (fun _ : Fin d → ℤ ↦ (0 : EuclideanSpace ℝ (Fin d))) ∈ s
      · have hs : (fun _ : Ω ↦ (fun _ : Fin d → ℤ ↦ (0 : EuclideanSpace ℝ (Fin d)))) ⁻¹' s =
            univ := by ext; simp [h0]
        rw [hs, univ_inter, measure_univ, one_mul]
      · have hs : (fun _ : Ω ↦ (fun _ : Fin d → ℤ ↦ (0 : EuclideanSpace ℝ (Fin d)))) ⁻¹' s =
            ∅ := by ext; simp [h0]
        rw [hs, empty_inter, measure_empty, zero_mul]
    have hae_zero : (fun ω i ↦ p i ω) =ᵐ[P]
        (fun _ : Ω ↦ (fun _ : Fin d → ℤ ↦ (0 : EuclideanSpace ℝ (Fin d)))) :=
      hae.mono fun ω hω ↦ funext hω
    exact hconst.congr hae_zero.symm EventuallyEq.rfl
  exact ⟨hP, hstat, hU_meas, hU_law, hindep⟩

end PerturbedLattice

/-! ### 4. Void Probabilities and Fubini Disintegration -/

section VoidProbabilities

private lemma measureReal_le_one_of {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (hP : IsProbabilityMeasure P) (s : Set Ω) : P.real s ≤ 1 := by
  rw [Measure.real_def]
  have hle : P s ≤ P univ := measure_mono (subset_univ s)
  rw [measure_univ] at hle
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

private lemma measureReal_mono_of {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (hP : IsFiniteMeasure P) {s t : Set Ω} (hst : s ⊆ t) : P.real s ≤ P.real t := by
  rw [Measure.real_def, Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top P t) (measure_mono hst)

/-- Void probability `ℙ(Ξ(B) = 0)` of the perturbed lattice `perturbedLattice d p U` on a
subset `B ⊆ ℝ^d`. -/
def voidProbField {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  P.real {ω | perturbedLattice d p U ω B = 0}

/-- Defining equation for `voidProbField`. -/
theorem voidProbField_def {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) :
    voidProbField d P p U B = P.real {ω | perturbedLattice d p U ω B = 0} := (rfl)

/-- Bridge relating the real-valued `voidProbField` to `MeasureTheory.Measure.voidProb`. -/
theorem voidProbField_eq_toReal_voidProb {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) :
    voidProbField d P p U B = (P.voidProb (perturbedLattice d p U) B).toReal := by
  rw [voidProbField_def, Measure.voidProb_def, Measure.real_def]

/-- Nonnegativity of `voidProbField`. -/
theorem voidProbField_nonneg {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ voidProbField d P p U B :=
  ENNReal.toReal_nonneg

/-- Upper bound `voidProbField d P p U B ≤ 1` when `P` is a probability measure. -/
theorem voidProbField_le_one {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    [hP : IsProbabilityMeasure P] (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) :
    voidProbField d P p U B ≤ 1 :=
  measureReal_le_one_of P hP _

/-- Antitonicity of `voidProbField d P p U` with respect to set inclusion. -/
theorem voidProbField_antitone {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    [IsFiniteMeasure P] (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) :
    Antitone (voidProbField d P p U) := by
  intro A B hAB
  rw [voidProbField_eq_toReal_voidProb, voidProbField_eq_toReal_voidProb]
  have hle := Measure.voidProb_antitone P (perturbedLattice d p U) hAB
  simp_rw [Measure.voidProb_def] at hle ⊢
  exact ENNReal.toReal_mono (measure_ne_top P _) hle

/-- Void probability of the empty set is `1` under any probability measure. -/
@[simp]
theorem voidProbField_empty {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    [IsProbabilityMeasure P] (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → EuclideanSpace ℝ (Fin d)) :
    voidProbField d P p U ∅ = 1 := by
  rw [voidProbField_eq_toReal_voidProb, Measure.voidProb_empty, measure_univ, ENNReal.toReal_one]

private lemma measurableSet_voidEvent_prod {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    MeasurableSet {z : ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      ∀ i, TauCeti.latticePoint i + z.1 i + z.2 ∉ B} := by
  have heq : {z : ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      ∀ i, TauCeti.latticePoint i + z.1 i + z.2 ∉ B} =
      ⋂ i : Fin d → ℤ,
        (fun z : ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          TauCeti.latticePoint i + z.1 i + z.2) ⁻¹' Bᶜ := by
    ext z; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    hB.compl.preimage ((measurable_const.add ((measurable_pi_apply i).comp measurable_fst)).add
      measurable_snd)

/-- Fubini disintegration of `voidProbField` as an extended-nonnegative Lebesgue integral over
`[0, 1)^d`. -/
theorem voidProbField_eq_lintegral {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    ENNReal.ofReal (voidProbField d P p U B) =
      ∫⁻ u in ProbabilityTheory.halfOpenUnitCube d,
        P {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B} ∂volume := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  rw [voidProbField_eq_toReal_voidProb, Measure.voidProb_def,
    ENNReal.ofReal_toReal (measure_ne_top P _)]
  simp_rw [perturbedLattice_apply_eq_zero_iff]
  let E : Set (((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
    {z | ∀ i, TauCeti.latticePoint i + z.1 i + z.2 ∉ B}
  have hE : MeasurableSet E := measurableSet_voidEvent_prod hB
  let X : Ω → ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ (fun i ↦ p i ω, U ω)
  have hX : Measurable X := h.isStationaryField.measurable.prodMk h.measurable_shift
  have hpre : {ω | ∀ i, TauCeti.latticePoint i + p i ω + U ω ∉ B} = X ⁻¹' E := rfl
  rw [hpre, ← Measure.map_apply hX hE,
    h.indepFun.map_prod_eq_prod_map_map h.isStationaryField.measurable.aemeasurable
      h.measurable_shift.aemeasurable,
    h.map_shift]
  set μp : Measure ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) := P.map (fun ω i ↦ p i ω)
  have hprob_p : IsProbabilityMeasure μp :=
    ⟨by rw [Measure.map_apply h.isStationaryField.measurable MeasurableSet.univ,
          preimage_univ, measure_univ]⟩
  have hfin_U : IsFiniteMeasure (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) :=
    ⟨by rw [Measure.restrict_apply_univ, ProbabilityTheory.volume_halfOpenUnitCube]
        exact ENNReal.one_lt_top⟩
  rw [Measure.prod_apply_symm hE]
  refine lintegral_congr fun u ↦ ?_
  have hEu : MeasurableSet ((fun q ↦ (q, u)) ⁻¹' E) := hE.preimage measurable_prodMk_right
  rw [Measure.map_apply h.isStationaryField.measurable hEu]
  rfl

/-- Measurability and integrability on `[0, 1)^d` of the conditional void probability
`u ↦ ℙ(∀ i, i + p_i + u ∉ B)` for a perturbed lattice. -/
theorem integrableOn_voidProb_cond {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    IntegrableOn (fun u ↦ P.real {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B})
      (ProbabilityTheory.halfOpenUnitCube d) volume := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  let E : Set (((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
    {z | ∀ i, TauCeti.latticePoint i + z.1 i + z.2 ∉ B}
  have hE : MeasurableSet E := measurableSet_voidEvent_prod hB
  set μp : Measure ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) := P.map (fun ω i ↦ p i ω)
  have hprob_p : IsProbabilityMeasure μp :=
    ⟨by rw [Measure.map_apply h.isStationaryField.measurable MeasurableSet.univ,
          preimage_univ, measure_univ]⟩
  have hmeas : Measurable fun u ↦ P.real {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B} := by
    have heq : (fun u ↦ P.real {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B}) =
        fun u ↦ (μp ((fun q ↦ (q, u)) ⁻¹' E)).toReal := by
      ext u
      simp only [Measure.real_def]
      rw [Measure.map_apply h.isStationaryField.measurable (hE.preimage measurable_prodMk_right)]
      rfl
    rw [heq]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hE)
  refine IntegrableOn.of_bound
    (by rw [ProbabilityTheory.volume_halfOpenUnitCube]; exact ENNReal.one_lt_top)
    hmeas.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)
  dsimp only [Measure.real]
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hle : P {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B} ≤ P univ :=
    measure_mono (subset_univ _)
  rw [measure_univ] at hle
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

/-- Fubini disintegration of `voidProbField` as a Bochner integral over `[0, 1)^d`. -/
theorem voidProbField_eq_integral {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    voidProbField d P p U B =
      ∫ u in ProbabilityTheory.halfOpenUnitCube d,
        P.real {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B} ∂volume := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hint := integrableOn_voidProb_cond h hB
  have hlint : ∫⁻ u in ProbabilityTheory.halfOpenUnitCube d,
      ENNReal.ofReal (P.real {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B}) ∂volume =
      ENNReal.ofReal (voidProbField d P p U B) := by
    rw [voidProbField_eq_lintegral h hB]
    exact lintegral_congr fun u ↦ ENNReal.ofReal_toReal (measure_ne_top P _)
  rw [integral_eq_lintegral_of_nonneg_ae
    (f := fun u ↦ P.real {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B})
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hint.aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal (voidProbField_nonneg d P p U B)]

end VoidProbabilities

/-! ### 5. Spatial Stationarity of Perturbed Lattices -/

section Stationarity

private def floorIdx (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun m ↦ ⌊y m⌋

private def fractPt (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y - TauCeti.latticePoint (floorIdx d y)

private lemma measurable_fractPt (d : ℕ) : Measurable (fractPt d) := by
  have hfl : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ TauCeti.latticePoint (floorIdx d y) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ TauCeti.latticePoint (floorIdx d y)) =
        WithLp.toLp 2 ∘ fun y (m : Fin d) ↦ (⌊y m⌋ : ℝ) := by
      ext y m; simp [floorIdx]
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun m ↦ ?_)
    have hm : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ⌊y m⌋ := by fun_prop
    exact measurable_from_top.comp hm
  exact measurable_id.sub hfl

private lemma fractPt_latticePoint_add (d : ℕ) (k : Fin d → ℤ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ ProbabilityTheory.halfOpenUnitCube d) :
    floorIdx d (TauCeti.latticePoint k + v) = k ∧ fractPt d (TauCeti.latticePoint k + v) = v := by
  rw [ProbabilityTheory.mem_halfOpenUnitCube] at hv
  have hk : floorIdx d (TauCeti.latticePoint k + v) = k := by
    ext m
    have hvm := hv m
    simp only [floorIdx, PiLp.add_apply, TauCeti.latticePoint_apply]
    rw [Int.floor_eq_iff]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hk, ?_⟩
  simp only [fractPt, hk, add_sub_cancel_left]

private lemma map_fractPt_sub_volume_restrict (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)).map (fun u ↦ fractPt d (u - x)) =
      volume.restrict (ProbabilityTheory.halfOpenUnitCube d) := by
  have hfract := measurable_fractPt d
  have hsub_meas : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦ fractPt d (u - x) :=
    hfract.comp (measurable_sub_const' x)
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hsub_meas hA, Measure.restrict_apply (hsub_meas hA),
    Measure.restrict_apply hA]
  let Q₀ : Set (EuclideanSpace ℝ (Fin d)) := ProbabilityTheory.halfOpenUnitCube d
  have hQ₀ : MeasurableSet Q₀ := ProbabilityTheory.measurableSet_halfOpenUnitCube d
  let W : Set (EuclideanSpace ℝ (Fin d)) := (-x) +ᵥ Q₀
  have hW : MeasurableSet W := hQ₀.const_vadd (-x)
  have hshift_vol : volume ((fun u ↦ fractPt d (u - x)) ⁻¹' A ∩ Q₀) =
      volume (fractPt d ⁻¹' A ∩ W) := by
    have hpre : (fun u ↦ fractPt d (u - x)) ⁻¹' A ∩ Q₀ =
        (fun u ↦ u + (-x)) ⁻¹' (fractPt d ⁻¹' A ∩ W) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, W, Set.mem_vadd_set, vadd_eq_add]
      rw [← sub_eq_add_neg]
      refine and_congr_right fun _ ↦ ⟨fun hu ↦ ⟨u, hu, by abel⟩, fun ⟨v, hv, huv⟩ ↦ ?_⟩
      have heq : v = u := add_left_cancel (huv.trans (by abel))
      exact heq ▸ hv
    rw [hpre]
    exact (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (-x)).measure_preimage ((hfract hA).inter hW).nullMeasurableSet
  rw [hshift_vol]
  have hunion_W : fractPt d ⁻¹' A ∩ W =
      ⋃ k : Fin d → ℤ, (fractPt d ⁻¹' A ∩ W) ∩ ProbabilityTheory.latticeCube d k := by
    rw [← inter_iUnion, ProbabilityTheory.iUnion_latticeCube, inter_univ]
  have hdisj_W : Pairwise (Disjoint on fun k : Fin d → ℤ ↦
      (fractPt d ⁻¹' A ∩ W) ∩ ProbabilityTheory.latticeCube d k) :=
    fun k₁ k₂ hne ↦
      (ProbabilityTheory.pairwise_disjoint_latticeCube d hne).mono
        inter_subset_right inter_subset_right
  rw [hunion_W, measure_iUnion hdisj_W fun k ↦
    ((hfract hA).inter hW).inter (ProbabilityTheory.measurableSet_latticeCube d k)]
  let S : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ {v ∈ Q₀ | TauCeti.latticePoint k + v ∈ W}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    hQ₀.inter (hW.preimage (measurable_const_add (TauCeti.latticePoint k)))
  have hpiece : ∀ k : Fin d → ℤ,
      volume ((fractPt d ⁻¹' A ∩ W) ∩ ProbabilityTheory.latticeCube d k) = volume (A ∩ S k) := by
    intro k
    have hT : MeasurableSet ((fractPt d ⁻¹' A ∩ W) ∩ ProbabilityTheory.latticeCube d k) :=
      ((hfract hA).inter hW).inter (ProbabilityTheory.measurableSet_latticeCube d k)
    have hpre : (TauCeti.latticePoint k + ·) ⁻¹'
        ((fractPt d ⁻¹' A ∩ W) ∩ ProbabilityTheory.latticeCube d k) = A ∩ S k := by
      ext v
      simp only [mem_preimage, mem_inter_iff, S, mem_ofPred_eq]
      rw [latticeCube_eq_vadd_latticePoint d k]
      have hv_cube : TauCeti.latticePoint k + v ∈ TauCeti.latticePoint k +ᵥ Q₀ ↔ v ∈ Q₀ := by
        simp only [Set.mem_vadd_set, vadd_eq_add]
        exact ⟨fun ⟨w, hw, hkw⟩ ↦ add_left_cancel hkw ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
      rw [hv_cube]
      by_cases hv : v ∈ Q₀
      · rw [(fractPt_latticePoint_add d k hv).2]
        tauto
      · simp [hv]
    rw [← (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.latticePoint k)).measure_preimage hT.nullMeasurableSet, hpre]
  simp_rw [hpiece]
  have hunion_S : (⋃ k : Fin d → ℤ, A ∩ S k) = A ∩ Q₀ := by
    ext v
    simp only [mem_iUnion, mem_inter_iff, S, mem_ofPred_eq]
    refine ⟨fun ⟨k, hvA, hvQ, _⟩ ↦ ⟨hvA, hvQ⟩, fun ⟨hvA, hvQ⟩ ↦ ?_⟩
    let k : Fin d → ℤ := fun m ↦ -⌊v m + x m⌋
    refine ⟨k, hvA, hvQ, ?_⟩
    have hmem : v + x + TauCeti.latticePoint k ∈ Q₀ := by
      dsimp only [Q₀]
      rw [ProbabilityTheory.mem_halfOpenUnitCube]
      intro m
      simp only [PiLp.add_apply, TauCeti.latticePoint_apply, k, Int.cast_neg, ← sub_eq_add_neg]
      exact ⟨sub_nonneg.mpr (Int.floor_le (v m + x m)),
        sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (v m + x m))⟩
    refine ⟨v + x + TauCeti.latticePoint k, hmem, ?_⟩
    simp only [vadd_eq_add]
    abel
  have hdisj_S : Pairwise (Disjoint on fun k : Fin d → ℤ ↦ A ∩ S k) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro v ⟨_, _, ⟨w₁, hw₁, hkw₁⟩⟩ ⟨_, _, ⟨w₂, hw₂, hkw₂⟩⟩
    simp only [vadd_eq_add] at hkw₁ hkw₂
    have h1 : v + x ∈ ProbabilityTheory.latticeCube d (-k₁) := by
      rw [latticeCube_eq_vadd_latticePoint d (-k₁)]
      refine ⟨w₁, hw₁, ?_⟩
      simp only [vadd_eq_add, latticePoint_neg]
      calc -TauCeti.latticePoint k₁ + w₁
          = -TauCeti.latticePoint k₁ + (x + (TauCeti.latticePoint k₁ + v)) := by
            rw [← hkw₁]; abel
        _ = v + x := by abel
    have h2 : v + x ∈ ProbabilityTheory.latticeCube d (-k₂) := by
      rw [latticeCube_eq_vadd_latticePoint d (-k₂)]
      refine ⟨w₂, hw₂, ?_⟩
      simp only [vadd_eq_add, latticePoint_neg]
      calc -TauCeti.latticePoint k₂ + w₂
          = -TauCeti.latticePoint k₂ + (x + (TauCeti.latticePoint k₂ + v)) := by
            rw [← hkw₂]; abel
        _ = v + x := by abel
    exact (ProbabilityTheory.pairwise_disjoint_latticeCube d (neg_injective.ne hne)).le_bot
      ⟨h1, h2⟩
  rw [← measure_iUnion hdisj_S fun k ↦ hA.inter (hS_meas k), hunion_S]

/-- Every perturbed lattice `perturbedLattice d p U` is a stationary random measure on
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsPerturbedLattice.isStationaryRandomMeasure {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U) :
    IsStationaryRandomMeasure P (perturbedLattice d p U) := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  rw [isStationaryRandomMeasure_iff]
  refine ⟨hprob, h.measurable, fun x ↦ ?_⟩
  refine ⟨((Measure.measurable_shift x).comp h.measurable).aemeasurable,
    h.measurable.aemeasurable, ?_⟩
  let Ψ : ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
      Measure (EuclideanSpace ℝ (Fin d)) :=
    fun q ↦ Measure.sum fun j : Fin d → ℤ ↦ Measure.dirac (TauCeti.latticePoint j + q.1 j + q.2)
  have hΨ : Measurable Ψ := by
    refine TauCeti.MeasureTheory.measurable_sum_dirac.comp (measurable_pi_iff.mpr fun j ↦ ?_)
    exact (measurable_const.add ((measurable_pi_apply j).comp measurable_fst)).add measurable_snd
  let Φ : ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
      ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
    fun q ↦ (fun j ↦ q.1 (j - floorIdx d (q.2 - x)), fractPt d (q.2 - x))
  have hΦ : Measurable Φ := by
    refine (measurable_pi_iff.mpr fun j ↦ ?_).prodMk
      ((measurable_fractPt d).comp (measurable_snd.sub measurable_const))
    refine measurable_iff_comap_le.mpr fun s hs ↦ ?_
    rcases hs with ⟨t, ht, rfl⟩
    have hpre : (fun q : ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        q.1 (j - floorIdx d (q.2 - x))) ⁻¹' t =
        ⋃ k : Fin d → ℤ,
          {q | floorIdx d (q.2 - x) = k} ∩ {q | q.1 (j - k) ∈ t} := by
      ext q; simp
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter ?_ ?_
    · have hk : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | floorIdx d (y - x) = k} := by
        have heq : {y : EuclideanSpace ℝ (Fin d) | floorIdx d (y - x) = k} =
            ⋂ m : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ ⌊y m - x m⌋) ⁻¹' {k m} := by
          ext y; simp [floorIdx, funext_iff]
        rw [heq]
        refine MeasurableSet.iInter fun m ↦ ?_
        have hm : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ⌊y m - x m⌋ := by fun_prop
        exact hm (measurableSet_singleton (k m))
      exact hk.preimage measurable_snd
    · exact ht.preimage ((measurable_pi_apply (j - k)).comp measurable_fst)
  let X : Ω → ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ (fun j ↦ p j ω, U ω)
  have hX : Measurable X := h.isStationaryField.measurable.prodMk h.measurable_shift
  have hN_eq : perturbedLattice d p U = Ψ ∘ X := by
    ext ω B hB
    rw [Function.comp_apply, perturbedLattice_apply _ _ _ _ hB]
    simp only [Ψ, X, Measure.sum_apply _ hB]
  have hshift_eq : (fun ω ↦ (perturbedLattice d p U ω).shift x) = Ψ ∘ Φ ∘ X := by
    ext ω B hB
    rw [Function.comp_apply, Function.comp_apply, Measure.shift_apply,
      perturbedLattice_apply _ _ _ _ ((measurable_sub_const' x) hB)]
    simp only [Ψ, Φ, X, Measure.sum_apply _ hB]
    have hdir : ∀ i : Fin d → ℤ,
        Measure.dirac (TauCeti.latticePoint i + p i ω + U ω) ((fun y ↦ y - x) ⁻¹' B) =
          Measure.dirac (TauCeti.latticePoint (i + floorIdx d (U ω - x)) + p i ω +
            fractPt d (U ω - x)) B := by
      intro i
      rw [← Measure.shift_apply x (Measure.dirac _) B, Measure.shift_dirac]
      congr 1
      simp only [fractPt]
      rw [latticePoint_add]
      abel_nf
    simp_rw [hdir]
    rw [← (Equiv.addRight (floorIdx d (U ω - x))).tsum_eq
      (fun j ↦ Measure.dirac (TauCeti.latticePoint j + p (j - floorIdx d (U ω - x)) ω +
        fractPt d (U ω - x)) B)]
    refine tsum_congr fun i ↦ ?_
    change Measure.dirac (TauCeti.latticePoint (i + floorIdx d (U ω - x)) + p i ω +
        fractPt d (U ω - x)) B =
      Measure.dirac (TauCeti.latticePoint (i + floorIdx d (U ω - x)) +
        p ((i + floorIdx d (U ω - x)) - floorIdx d (U ω - x)) ω +
        fractPt d (U ω - x)) B
    rw [add_sub_cancel_right]
  set μp : Measure ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) := P.map (fun ω j ↦ p j ω)
  set μU : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (ProbabilityTheory.halfOpenUnitCube d)
  have hprob_p : IsProbabilityMeasure μp :=
    ⟨by rw [Measure.map_apply h.isStationaryField.measurable MeasurableSet.univ,
          preimage_univ, measure_univ]⟩
  have hfin_U : IsFiniteMeasure μU :=
    ⟨by rw [Measure.restrict_apply_univ, ProbabilityTheory.volume_halfOpenUnitCube]
        exact ENNReal.one_lt_top⟩
  have hmap_X : P.map X = μp.prod μU := by
    rw [h.indepFun.map_prod_eq_prod_map_map h.isStationaryField.measurable.aemeasurable
      h.measurable_shift.aemeasurable, h.map_shift]
  have hmap_Φ : (μp.prod μU).map Φ = μp.prod μU := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hΦ hS, Measure.prod_apply_symm (hΦ hS), Measure.prod_apply_symm hS]
    have hsec : ∀ u : EuclideanSpace ℝ (Fin d),
        μp ((fun q ↦ (q, u)) ⁻¹' (Φ ⁻¹' S)) =
          μp ((fun q ↦ (q, fractPt d (u - x))) ⁻¹' S) := by
      intro u
      let k := floorIdx d (u - x)
      let v := fractPt d (u - x)
      have hm_sub : Measurable (fun q : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) ↦
          fun j ↦ q (j - k)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j - k)
      have hsub_law : μp.map (fun q (j : Fin d → ℤ) ↦ q (j - k)) = μp := by
        rw [Measure.map_map hm_sub h.isStationaryField.measurable]
        exact (h.isStationaryField.identDistrib_sub k).map_eq
      have hSv : MeasurableSet ((fun q ↦ (q, v)) ⁻¹' S) := hS.preimage measurable_prodMk_right
      exact (Measure.map_apply hm_sub hSv).symm.trans
        (congrArg (fun ρ ↦ ρ ((fun q ↦ (q, v)) ⁻¹' S)) hsub_law)
    simp_rw [hsec]
    have hmeas_sec : Measurable fun v : EuclideanSpace ℝ (Fin d) ↦
        μp ((fun q ↦ (q, v)) ⁻¹' S) :=
      measurable_measure_prodMk_right hS
    have hsub_meas : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦ fractPt d (u - x) :=
      (measurable_fractPt d).comp (measurable_sub_const' x)
    rw [← lintegral_map hmeas_sec hsub_meas, map_fractPt_sub_volume_restrict d x]
  rw [hshift_eq, hN_eq, ← Measure.map_map hΨ (hΦ.comp hX), ← Measure.map_map hΦ hX,
    hmap_X, hmap_Φ, ← Measure.map_map hΨ hX, hmap_X]

/-- Spatial translation invariance of `voidProbField` for any perturbed lattice:
`ℙ(Ξ(v + B) = 0) = ℙ(Ξ(B) = 0)` for all `v ∈ ℝ^d` and measurable `B ⊆ ℝ^d`. -/
theorem IsPerturbedLattice.voidProbField_vadd {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (h : IsPerturbedLattice d P p U)
    (v : EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) :
    voidProbField d P p U (v +ᵥ B) = voidProbField d P p U B := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  rw [voidProbField_eq_toReal_voidProb, voidProbField_eq_toReal_voidProb]
  have hid : P.voidProb (perturbedLattice d p U) (v +ᵥ B) =
      P.voidProb (perturbedLattice d p U) B := by
    have hshift : P.voidProb (perturbedLattice d p U) (v +ᵥ B) =
        P.voidProb (fun ω ↦ (perturbedLattice d p U ω).shift v) B := by
      rw [Measure.voidProb_def, Measure.voidProb_def]
      refine congrArg P (Set.ext fun ω ↦ ?_)
      simp only [mem_ofPred_eq]
      rw [Measure.shift_apply_image v (perturbedLattice d p U ω) B]
      have himg : (· + v) '' B = v +ᵥ B := by
        ext y
        simp only [mem_image, Set.mem_vadd_set, vadd_eq_add]
        exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, by rw [← hzy, add_comm]⟩,
          fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, by rw [← hzy, add_comm]⟩⟩
      rw [himg]
    exact hshift.trans ((h.isStationaryRandomMeasure.identDistrib_shift v).voidProb_eq hB)
  rw [hid]

end Stationarity

/-! ### 6. Mixing Coefficients of Sub-`σ`-Algebras and Random Fields -/

section Mixing

private lemma abs_measureReal_inter_sub_mul_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (hP : IsProbabilityMeasure P) (A B : Set Ω) :
    |P.real (A ∩ B) - P.real A * P.real B| ≤ 1 := by
  have hAB0 : 0 ≤ P.real (A ∩ B) := ENNReal.toReal_nonneg
  have hAB1 : P.real (A ∩ B) ≤ 1 := measureReal_le_one_of P hP (A ∩ B)
  have hA0 : 0 ≤ P.real A := ENNReal.toReal_nonneg
  have hA1 : P.real A ≤ 1 := measureReal_le_one_of P hP A
  have hB0 : 0 ≤ P.real B := ENNReal.toReal_nonneg
  have hB1 : P.real B ≤ 1 := measureReal_le_one_of P hP B
  have hmul0 : 0 ≤ P.real A * P.real B := mul_nonneg hA0 hB0
  have hmul1 : P.real A * P.real B ≤ 1 :=
    (mul_le_mul hA1 hB1 hB0 zero_le_one).trans_eq (one_mul 1)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma alphaMixing_le_one_of {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) [hP : @IsProbabilityMeasure Ω mΩ P] (m₁ m₂ : MeasurableSpace Ω) :
    @ProbabilityTheory.alphaMixing Ω m₁ m₂ mΩ P ≤ 1 :=
  (@ProbabilityTheory.alphaMixing_le_iff Ω m₁ m₂ mΩ P ⟨hP.measure_univ.le.trans_lt
    ENNReal.one_lt_top⟩ 1).mpr fun A B _ _ ↦
    @abs_measureReal_inter_sub_mul_le_one Ω mΩ P hP A B

/-- Sub-`σ`-algebra `σ(p_C)` generated by the restriction of a random field `p` to `C ⊆ ℤ^d`. -/
@[instance_reducible]
def fieldSubSigma {Ω E : Type*} [MeasurableSpace E] {d : ℕ}
    (p : (Fin d → ℤ) → Ω → E) (C : Set (Fin d → ℤ)) : MeasurableSpace Ω :=
  ⨆ i ∈ C, MeasurableSpace.comap (p i) inferInstance

/-- Defining equation for `fieldSubSigma`. -/
theorem fieldSubSigma_def {Ω E : Type*} [MeasurableSpace E] {d : ℕ}
    (p : (Fin d → ℤ) → Ω → E) (C : Set (Fin d → ℤ)) :
    fieldSubSigma p C = ⨆ i ∈ C, MeasurableSpace.comap (p i) inferInstance := (rfl)

/-- If every coordinate `p i` is measurable with respect to the ambient `σ`-algebra on `Ω`, then
`fieldSubSigma p C` is a sub-`σ`-algebra of the ambient `σ`-algebra. -/
theorem fieldSubSigma_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] {d : ℕ}
    {p : (Fin d → ℤ) → Ω → E} (hp : ∀ i, Measurable (p i)) (C : Set (Fin d → ℤ)) :
    fieldSubSigma p C ≤ mΩ :=
  iSup₂_le fun i _ ↦ (hp i).comap_le

/-- Monotonicity of `fieldSubSigma p` with respect to the index subset `C`. -/
theorem fieldSubSigma_mono {Ω E : Type*} [MeasurableSpace E] {d : ℕ}
    (p : (Fin d → ℤ) → Ω → E) {C₁ C₂ : Set (Fin d → ℤ)} (hC : C₁ ⊆ C₂) :
    fieldSubSigma p C₁ ≤ fieldSubSigma p C₂ :=
  iSup_le_iSup_of_subset hC

/-- Every coordinate `p i` with `i ∈ C` is measurable with respect to `fieldSubSigma p C`. -/
theorem measurable_fieldSubSigma_of_mem {Ω E : Type*} [MeasurableSpace E] {d : ℕ}
    (p : (Fin d → ℤ) → Ω → E) {C : Set (Fin d → ℤ)} {i : Fin d → ℤ} (hi : i ∈ C) :
    Measurable[fieldSubSigma p C] (p i) :=
  Measurable.of_comap_le
    (le_iSup₂ (f := fun i (_ : i ∈ C) ↦ MeasurableSpace.comap (p i) inferInstance) i hi)

/-- Extended-nonnegative Euclidean distance `inf {edist i j : i ∈ A, j ∈ B}` between two
subsets `A, B ⊆ ℤ^d`. -/
def latticeSetEDist (d : ℕ) (A B : Set (Fin d → ℤ)) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ i ∈ A, ∃ j ∈ B, r = edist (TauCeti.latticePoint i) (TauCeti.latticePoint j)}

/-- Defining equation for `latticeSetEDist`. -/
theorem latticeSetEDist_def (d : ℕ) (A B : Set (Fin d → ℤ)) :
    latticeSetEDist d A B =
      sInf {r : ℝ≥0∞ | ∃ i ∈ A, ∃ j ∈ B,
        r = edist (TauCeti.latticePoint i) (TauCeti.latticePoint j)} := (rfl)

/-- Lower-bound characterization `ENNReal.ofReal r ≤ latticeSetEDist d A B ↔ ∀ i ∈ A, ∀ j ∈ B,
r ≤ dist (TauCeti.latticePoint i) (TauCeti.latticePoint j)`. -/
theorem ofReal_le_latticeSetEDist_iff {d : ℕ} {r : ℝ} {A B : Set (Fin d → ℤ)} :
    ENNReal.ofReal r ≤ latticeSetEDist d A B ↔
      ∀ i ∈ A, ∀ j ∈ B, r ≤ dist (TauCeti.latticePoint i) (TauCeti.latticePoint j) := by
  rw [latticeSetEDist_def, le_sInf_iff]
  refine ⟨fun h i hi j hj ↦ ?_, fun h x ⟨i, hi, j, hj, hx⟩ ↦ ?_⟩
  · have hle := h (edist (TauCeti.latticePoint i) (TauCeti.latticePoint j)) ⟨i, hi, j, hj, rfl⟩
    rw [edist_dist] at hle
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hle
  · rw [hx, edist_dist]
    exact ENNReal.ofReal_le_ofReal (h i hi j hj)

/-- Real-valued Euclidean distance `d_{ℤ^d}(A, B) = inf {‖i - j‖ : i ∈ A, j ∈ B}` between
subsets `A, B ⊆ ℤ^d`, defined as `0` when either set is empty. -/
def latticeSetDist (d : ℕ) (A B : Set (Fin d → ℤ)) : ℝ := by
  classical
  exact if A.Nonempty ∧ B.Nonempty then
    sInf ((fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      dist (TauCeti.latticePoint p.1) (TauCeti.latticePoint p.2)) '' (A ×ˢ B))
  else 0

/-- Defining equation for `latticeSetDist`. -/
theorem latticeSetDist_def (d : ℕ) (A B : Set (Fin d → ℤ)) :
    latticeSetDist d A B = by
      classical
      exact if A.Nonempty ∧ B.Nonempty then
        sInf ((fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
          dist (TauCeti.latticePoint p.1) (TauCeti.latticePoint p.2)) '' (A ×ˢ B))
      else 0 := (rfl)

/-- Nonnegativity of `latticeSetDist d A B`. -/
theorem latticeSetDist_nonneg (d : ℕ) (A B : Set (Fin d → ℤ)) :
    0 ≤ latticeSetDist d A B := by
  classical
  rw [latticeSetDist_def]
  split_ifs with h
  · exact le_csInf ((h.1.prod h.2).image _) fun _ ⟨_, _, hx⟩ ↦ hx ▸ dist_nonneg
  · exact le_rfl

/-- Connection between `latticeSetDist` and `latticeSetEDist` for nonempty sets. -/
theorem ofReal_latticeSetDist {d : ℕ} {A B : Set (Fin d → ℤ)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ENNReal.ofReal (latticeSetDist d A B) = latticeSetEDist d A B := by
  classical
  refine le_antisymm ?_ ?_
  · rw [ofReal_le_latticeSetEDist_iff]
    intro i hi j hj
    rw [latticeSetDist_def]
    split_ifs with h
    · exact csInf_le ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ dist_nonneg⟩ ⟨(i, j), ⟨hi, hj⟩, rfl⟩
    · exact absurd ⟨hA, hB⟩ h
  · obtain ⟨i₀, hi₀⟩ := hA
    obtain ⟨j₀, hj₀⟩ := hB
    have hA' : A.Nonempty := ⟨i₀, hi₀⟩
    have hB' : B.Nonempty := ⟨j₀, hj₀⟩
    have hmem : edist (TauCeti.latticePoint i₀) (TauCeti.latticePoint j₀) ∈
        {r : ℝ≥0∞ | ∃ i ∈ A, ∃ j ∈ B,
          r = edist (TauCeti.latticePoint i) (TauCeti.latticePoint j)} :=
      ⟨i₀, hi₀, j₀, hj₀, rfl⟩
    have hlt : latticeSetEDist d A B < ⊤ :=
      (sInf_le hmem).trans_lt (by rw [edist_dist]; exact ENNReal.ofReal_lt_top)
    rw [← ENNReal.ofReal_toReal hlt.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [latticeSetDist_def]
    split_ifs with h
    · refine le_csInf ((hA'.prod hB').image _) ?_
      rintro _ ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
      have hle : ENNReal.ofReal (latticeSetEDist d A B).toReal ≤
          edist (TauCeti.latticePoint i) (TauCeti.latticePoint j) := by
        rw [ENNReal.ofReal_toReal hlt.ne]
        exact sInf_le ⟨i, hi, j, hj, rfl⟩
      rw [edist_dist] at hle
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hle
    · exact absurd ⟨hA', hB'⟩ h

/-- Lower-bound characterization for `latticeSetDist` on nonempty sets. -/
theorem le_latticeSetDist_iff {d : ℕ} {r : ℝ} {A B : Set (Fin d → ℤ)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    r ≤ latticeSetDist d A B ↔
      ∀ i ∈ A, ∀ j ∈ B, r ≤ dist (TauCeti.latticePoint i) (TauCeti.latticePoint j) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (latticeSetDist_nonneg d A B),
    ofReal_latticeSetDist hA hB, ofReal_le_latticeSetEDist_iff]

/-- Spatial `α`-mixing coefficient `α_{k, l}(r)` of a random field `p` on `ℤ^d` under `P`. -/
def fieldAlpha {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (d : ℕ)
    (P : Measure Ω) (p : (Fin d → ℤ) → Ω → E) (k l : ℕ∞) (r : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ A B : Set (Fin d → ℤ),
    A.encard ≤ k ∧ B.encard ≤ l ∧ ENNReal.ofReal r ≤ latticeSetEDist d A B ∧
    x = ProbabilityTheory.alphaMixing (fieldSubSigma p A) (fieldSubSigma p B) P}

/-- Defining equation for `fieldAlpha`. -/
theorem fieldAlpha_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (d : ℕ)
    (P : Measure Ω) (p : (Fin d → ℤ) → Ω → E) (k l : ℕ∞) (r : ℝ) :
    fieldAlpha d P p k l r = sSup {x : ℝ | ∃ A B : Set (Fin d → ℤ),
      A.encard ≤ k ∧ B.encard ≤ l ∧ ENNReal.ofReal r ≤ latticeSetEDist d A B ∧
      x = ProbabilityTheory.alphaMixing (fieldSubSigma p A) (fieldSubSigma p B) P} := (rfl)

private lemma nonempty_fieldAlpha_set {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (d : ℕ) (P : Measure Ω) (p : (Fin d → ℤ) → Ω → E) (k l : ℕ∞) (r : ℝ) :
    {x : ℝ | ∃ A B : Set (Fin d → ℤ),
      A.encard ≤ k ∧ B.encard ≤ l ∧ ENNReal.ofReal r ≤ latticeSetEDist d A B ∧
      x = ProbabilityTheory.alphaMixing (fieldSubSigma p A) (fieldSubSigma p B) P}.Nonempty := by
  refine ⟨ProbabilityTheory.alphaMixing (fieldSubSigma p ∅) (fieldSubSigma p ∅) P,
    ∅, ∅, by simp, by simp, ?_, rfl⟩
  rw [ofReal_le_latticeSetEDist_iff]
  intro i hi
  exact False.elim hi

private lemma bddAbove_fieldAlpha_set {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P] (p : (Fin d → ℤ) → Ω → E)
    (k l : ℕ∞) (r : ℝ) :
    BddAbove {x : ℝ | ∃ A B : Set (Fin d → ℤ),
      A.encard ≤ k ∧ B.encard ≤ l ∧ ENNReal.ofReal r ≤ latticeSetEDist d A B ∧
      x = ProbabilityTheory.alphaMixing (fieldSubSigma p A) (fieldSubSigma p B) P} :=
  ⟨1, fun _ ⟨A, B, _, _, _, hx⟩ ↦
    hx ▸ alphaMixing_le_one_of P (fieldSubSigma p A) (fieldSubSigma p B)⟩

/-- Nonnegativity of `fieldAlpha d P p k l r`. -/
theorem fieldAlpha_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (d : ℕ) (P : Measure Ω) (p : (Fin d → ℤ) → Ω → E) (k l : ℕ∞) (r : ℝ) :
    0 ≤ fieldAlpha d P p k l r :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hx⟩ ↦ hx ▸ ProbabilityTheory.alphaMixing_nonneg _ _ P

/-- Upper bound `fieldAlpha d P p k l r ≤ 1` under any probability measure `P`. -/
theorem fieldAlpha_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P] (p : (Fin d → ℤ) → Ω → E)
    (k l : ℕ∞) (r : ℝ) :
    fieldAlpha d P p k l r ≤ 1 :=
  csSup_le (nonempty_fieldAlpha_set d P p k l r) fun _ ⟨A, B, _, _, _, hx⟩ ↦
    hx ▸ alphaMixing_le_one_of P (fieldSubSigma p A) (fieldSubSigma p B)

/-- Bounding the `α`-mixing coefficient of two coordinate blocks `A, B ⊆ ℤ^d` by `fieldAlpha`. -/
theorem alphaMixing_fieldSubSigma_le_fieldAlpha {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (p : (Fin d → ℤ) → Ω → E) {A B : Set (Fin d → ℤ)} {k l : ℕ∞} {r : ℝ}
    (hA : A.encard ≤ k) (hB : B.encard ≤ l)
    (hr : ENNReal.ofReal r ≤ latticeSetEDist d A B) :
    ProbabilityTheory.alphaMixing (fieldSubSigma p A) (fieldSubSigma p B) P ≤
      fieldAlpha d P p k l r :=
  le_csSup (bddAbove_fieldAlpha_set d P p k l r) ⟨A, B, hA, hB, hr, rfl⟩

/-- Antitonicity of `fieldAlpha d P p k l` in the separation radius `r`. -/
theorem fieldAlpha_anti_right {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (p : (Fin d → ℤ) → Ω → E) (k l : ℕ∞) :
    Antitone (fieldAlpha d P p k l) := by
  intro r₁ r₂ hr
  refine csSup_le_csSup (bddAbove_fieldAlpha_set d P p k l r₁)
    (nonempty_fieldAlpha_set d P p k l r₂) ?_
  rintro x ⟨A, B, hA, hB, hr₂, rfl⟩
  exact ⟨A, B, hA, hB, (ENNReal.ofReal_le_ofReal hr).trans hr₂, rfl⟩

/-- Monotonicity of `fieldAlpha d P p · · r` in the cardinality bounds `k` and `l`. -/
theorem fieldAlpha_mono_left {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (p : (Fin d → ℤ) → Ω → E) {k₁ k₂ l₁ l₂ : ℕ∞} (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) (r : ℝ) :
    fieldAlpha d P p k₁ l₁ r ≤ fieldAlpha d P p k₂ l₂ r := by
  refine csSup_le_csSup (bddAbove_fieldAlpha_set d P p k₂ l₂ r)
    (nonempty_fieldAlpha_set d P p k₁ l₁ r) ?_
  rintro x ⟨A, B, hA, hB, hr, rfl⟩
  exact ⟨A, B, hA.trans hk, hB.trans hl, hr, rfl⟩

end Mixing

/-! ### 7. Site Hitting Probabilities -/

section HittingProbability

/-- Hitting probability `q_i(u, B) = ℙ(i + p_i + u ∈ B)` that the point originating from lattice
site `i` lands in `B` when the stationarizing shift is fixed at `u`. -/
def hitProb {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ)
    (u : EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  P.real {ω | TauCeti.latticePoint i + p i ω + u ∈ B}

/-- Defining equation for `hitProb`. -/
theorem hitProb_def {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ)
    (u : EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) :
    hitProb d P p i u B = P.real {ω | TauCeti.latticePoint i + p i ω + u ∈ B} := (rfl)

/-- Nonnegativity of `hitProb d P p i u B`. -/
theorem hitProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ)
    (u : EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ hitProb d P p i u B :=
  ENNReal.toReal_nonneg

/-- Upper bound `hitProb d P p i u B ≤ 1` under any probability measure `P`. -/
theorem hitProb_le_one {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    [hP : IsProbabilityMeasure P] (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ)
    (u : EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) :
    hitProb d P p i u B ≤ 1 :=
  measureReal_le_one_of P hP _

/-- Monotonicity of `hitProb d P p i u` with respect to set inclusion. -/
theorem hitProb_mono {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    [hP : IsFiniteMeasure P] (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ)
    (u : EuclideanSpace ℝ (Fin d)) :
    Monotone (hitProb d P p i u) :=
  fun _ _ hAB ↦ measureReal_mono_of P hP (fun _ hω ↦ hAB hω)

/-- Shift reduction of `hitProb` to the origin index `0` for a stationary displacement field. -/
theorem IsStationaryField.hitProb_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hp : IsStationaryField d P p) (i : Fin d → ℤ) (u : EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    hitProb d P p i u B = hitProb d P p 0 (u + TauCeti.latticePoint i) B := by
  rw [hitProb_def, hitProb_def]
  have hid := hp.identDistrib_eval i 0
  have hB' : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | TauCeti.latticePoint i + y + u ∈ B} :=
    hB.preimage ((measurable_const.add measurable_id).add measurable_const)
  have hmem : P.real {ω | TauCeti.latticePoint i + p i ω + u ∈ B} =
      P.real {ω | TauCeti.latticePoint i + p 0 ω + u ∈ B} := by
    simp only [Measure.real_def]
    exact congrArg ENNReal.toReal (hid.measure_mem_eq hB')
  rw [hmem]
  refine congrArg P.real (Set.ext fun ω ↦ ?_)
  simp only [mem_ofPred_eq, latticePoint_zero, zero_add]
  rw [show TauCeti.latticePoint i + p 0 ω + u = p 0 ω + (u + TauCeti.latticePoint i) by abel]

/-- Lattice-translation equivariance of `hitProb` for a stationary displacement field. -/
theorem IsStationaryField.hitProb_vadd {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hp : IsStationaryField d P p) (i j : Fin d → ℤ) (u : EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    hitProb d P p (i + j) u (TauCeti.latticePoint i +ᵥ B) = hitProb d P p j u B := by
  have hBv : MeasurableSet (TauCeti.latticePoint i +ᵥ B) := hB.const_vadd (TauCeti.latticePoint i)
  rw [hp.hitProb_eq (i + j) u hBv, hp.hitProb_eq j u hB, hitProb_def, hitProb_def]
  refine congrArg P.real (Set.ext fun ω ↦ ?_)
  simp only [mem_ofPred_eq, latticePoint_zero, zero_add, latticePoint_add, Set.mem_vadd_set,
    vadd_eq_add]
  refine ⟨fun ⟨b, hb, hbeq⟩ ↦ ?_, fun hmem ↦ ⟨p 0 ω + (u + TauCeti.latticePoint j), hmem, by abel⟩⟩
  have heq : p 0 ω + (u + TauCeti.latticePoint j) = b := by
    calc p 0 ω + (u + TauCeti.latticePoint j) =
          (TauCeti.latticePoint i + (p 0 ω + (u + TauCeti.latticePoint j))) -
            TauCeti.latticePoint i :=
        (add_sub_cancel_left _ _).symm
      _ = (TauCeti.latticePoint i + b) - TauCeti.latticePoint i := by
        rw [show TauCeti.latticePoint i + (p 0 ω + (u + TauCeti.latticePoint j)) =
          TauCeti.latticePoint i + b by rw [hbeq]; abel]
      _ = b := add_sub_cancel_left _ _
  exact heq ▸ hb

/-- Complement identity `ℙ(i + p_i + u ∉ B) = 1 - q_i(u, B)` for measurable `B`. -/
theorem measureReal_notMem_eq_one_sub_hitProb {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin d → ℤ)
    (hp : Measurable (p i)) (u : EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    P.real {ω | TauCeti.latticePoint i + p i ω + u ∉ B} = 1 - hitProb d P p i u B := by
  rw [hitProb_def]
  have hmeas : MeasurableSet {ω | TauCeti.latticePoint i + p i ω + u ∈ B} :=
    hB.preimage ((measurable_const.add hp).add measurable_const)
  have hcompl : {ω | TauCeti.latticePoint i + p i ω + u ∉ B} =
      {ω | TauCeti.latticePoint i + p i ω + u ∈ B}ᶜ := rfl
  rw [hcompl, Measure.real_def, Measure.real_def, measure_compl hmeas (measure_ne_top P _),
    ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) (measure_ne_top P _),
    measure_univ, ENNReal.toReal_one]

end HittingProbability

end Papers.arxiv_2610_24650
