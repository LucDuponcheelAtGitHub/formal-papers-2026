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

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Density
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2610_24650.Defs

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real


/-!
# Void Probabilities for Independently Perturbed Lattices

Formalizes Subsection 3.1 of Daniela Flimmel, *Void probabilities for perturbed lattices under
mixing* (`arXiv:2610.24650v1`):

- **Summability and infinite product of hitting probabilities**: `summable_hitProb`,
  `multipliable_one_sub_hitProb`, `hasProd_one_sub_hitProb`, and
  `tprod_one_sub_hitProb_le_exp_neg_tsum`.
- **Product representation and exponential bound under independence**:
  `voidProb_eq_integral_tprod_of_indep` and `voidProb_le_integral_exp_neg_tsum_of_indep`.
- **Periodized density and exponential-in-volume decay**: `periodizedDensity`,
  `periodizedDensity_add_latticePoint`, `periodizedDensity_sub_latticePoint`,
  `periodizedDensityEssInf`, `lintegral_periodizedDensity_halfOpenUnitCube`,
  `essInf_periodizedDensity_ne_top`, `ae_le_periodizedDensity`,
  `tsum_hitProb_eq_setLIntegral_periodizedDensity`, `mul_volume_le_tsum_hitProb`,
  `voidProb_le_exp_neg_mul_volume_of_hasPDF`, `voidProb_le_exp_neg_mul_volume_of_density`,
  `voidProb_le_exp_neg_mul_volume_of_density_ge_on_unitCube`, and
  `exists_pos_voidProb_le_exp_neg_mul_volume_of_continuousOn_unitCube`.

## Source correspondence

- `void_probabilities_v3__1_.tex` (`arXiv:2610.24650v1`):
  - Subsection 3.1: `voidProb_eq_integral_tprod_of_indep`,
    `voidProb_le_integral_exp_neg_tsum_of_indep`.
  - Subsection 3.1: `periodizedDensity`, `periodizedDensityEssInf`,
    `voidProb_le_exp_neg_mul_volume_of_hasPDF`, `voidProb_le_exp_neg_mul_volume_of_density`.
  - Subsection 3.1 (Remark 2): `voidProb_le_exp_neg_mul_volume_of_density_ge_on_unitCube`,
    `exists_pos_voidProb_le_exp_neg_mul_volume_of_continuousOn_unitCube`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2610_24650

/-! ### 1. Summability and Infinite Product of Hitting Probabilities -/

section HittingSummability

private def hitIndexBox (d R : ℕ) (y : EuclideanSpace ℝ (Fin d)) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun m : Fin d ↦ Finset.Icc (-(R : ℤ) - ⌈y m⌉) ((R : ℤ) - ⌊y m⌋)

private lemma mem_hitIndexBox_of_add_mem_closedCube {d R : ℕ}
    {y : EuclideanSpace ℝ (Fin d)} {i : Fin d → ℤ}
    (hy : y + TauCeti.latticePoint i ∈ ProbabilityTheory.closedCube d R) :
    i ∈ hitIndexBox d R y := by
  rw [ProbabilityTheory.mem_closedCube] at hy
  simp only [hitIndexBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro m
  have hym := hy m
  simp only [PiLp.add_apply, TauCeti.latticePoint_apply] at hym
  have hceil : y m ≤ (⌈y m⌉ : ℝ) := Int.le_ceil (y m)
  have hfloor : (⌊y m⌋ : ℝ) ≤ y m := Int.floor_le (y m)
  refine ⟨?_, ?_⟩
  · have hcast : ((-(R : ℤ) - ⌈y m⌉ : ℤ) : ℝ) ≤ (i m : ℝ) := by
      push_cast
      linarith
    exact Int.cast_le.mp hcast
  · have hcast : (i m : ℝ) ≤ (((R : ℤ) - ⌊y m⌋ : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_le.mp hcast

private lemma card_hitIndexBox_le (d R : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    (hitIndexBox d R y).card ≤ (2 * R + 3) ^ d := by
  rw [hitIndexBox, Fintype.card_piFinset]
  have hcoord : ∀ m : Fin d, (Finset.Icc (-(R : ℤ) - ⌈y m⌉) ((R : ℤ) - ⌊y m⌋)).card ≤
      2 * R + 3 := by
    intro m
    rw [Int.card_Icc]
    have hceil_lt : (⌈y m⌉ : ℤ) ≤ ⌊y m⌋ + 1 := by
      refine Int.ceil_le.mpr ?_
      push_cast
      exact (Int.lt_floor_add_one (y m)).le
    have hbound : ((R : ℤ) - ⌊y m⌋) + 1 - (-(R : ℤ) - ⌈y m⌉) ≤ ((2 * R + 3 : ℕ) : ℤ) := by
      omega
    exact Int.toNat_le.mpr hbound
  calc ∏ m : Fin d, (Finset.Icc (-(R : ℤ) - ⌈y m⌉) ((R : ℤ) - ⌊y m⌋)).card
      ≤ ∏ _ : Fin d, (2 * R + 3) := by
        gcongr with m
        exact hcoord m
    _ = (2 * R + 3) ^ d := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For a stationary displacement field and a bounded measurable set `B`, the hitting probabilities
`i ↦ hitProb d P p i u B` are summable over `i : Fin d → ℤ`. -/
theorem summable_hitProb {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hp : IsStationaryField d P p) (u : EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) :
    Summable (fun i : Fin d → ℤ ↦ hitProb d P p i u B) := by
  obtain ⟨R, hBR_half⟩ := ProbabilityTheory.exists_subset_halfOpenCube_of_isBounded hBb
  have hBR : B ⊆ ProbabilityTheory.closedCube d R :=
    hBR_half.trans (ProbabilityTheory.halfOpenCube_subset_closedCube d R)
  refine summable_of_sum_le (fun i ↦ hitProb_nonneg d P p i u B) (c := ((2 * R + 3 : ℕ) : ℝ) ^ d)
    fun s ↦ ?_
  let A : (Fin d → ℤ) → Set Ω := fun i ↦ {ω | p 0 ω + u + TauCeti.latticePoint i ∈ B}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    hBm.preimage (((hp.measurable_eval 0).add measurable_const).add measurable_const)
  have hhit_eq : ∀ i, hitProb d P p i u B = ∫ ω, (A i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    intro i
    rw [hp.hitProb_eq i u hBm, hitProb_def, integral_indicator (hA_meas i), integral_const]
    simp only [Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
    refine congrArg (fun S : Set Ω ↦ (P S).toReal) (Set.ext fun ω ↦ ?_)
    simp only [A, mem_ofPred_eq, latticePoint_zero, zero_add]
    rw [show p 0 ω + (u + TauCeti.latticePoint i) = p 0 ω + u + TauCeti.latticePoint i by abel]
  simp_rw [hhit_eq]
  have hint : ∀ i ∈ s, Integrable (fun ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω) P := fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (hA_meas i)
  rw [← integral_finsetSum s hint]
  have hpt : ∀ ω : Ω, (∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) ≤
      ((2 * R + 3 : ℕ) : ℝ) ^ d := by
    intro ω
    classical
    have hsum_card : (∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) =
        ((s.filter (fun i ↦ ω ∈ A i)).card : ℝ) := by
      simp [Set.indicator_apply, Finset.sum_boole]
    have hsub : s.filter (fun i ↦ ω ∈ A i) ⊆ hitIndexBox d R (p 0 ω + u) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      exact mem_hitIndexBox_of_add_mem_closedCube (hBR hi.2)
    have hcard_le : (s.filter (fun i ↦ ω ∈ A i)).card ≤ (2 * R + 3) ^ d :=
      (Finset.card_le_card hsub).trans (card_hitIndexBox_le d R (p 0 ω + u))
    rw [hsum_card]
    exact_mod_cast hcard_le
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    integrable_finsetSum s hint
  calc ∫ ω, (∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P
      ≤ ∫ _ : Ω, ((2 * R + 3 : ℕ) : ℝ) ^ d ∂P :=
        integral_mono hsum_int (integrable_const _) hpt
    _ = ((2 * R + 3 : ℕ) : ℝ) ^ d := by
        simp

private lemma multipliable_one_sub_of_nonneg_of_le_one {ι : Type*} {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    Multipliable (fun i ↦ 1 - q i) := by
  classical
  let Φ : Finset ι → ℝ := fun s ↦ ∏ i ∈ s, (1 - q i)
  have hanti : Antitone Φ := by
    intro s t hst
    dsimp only [Φ]
    rw [← Finset.prod_sdiff hst]
    have hs_nonneg : 0 ≤ ∏ i ∈ s, (1 - q i) :=
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hq1 i)
    have hdiff_le : ∏ i ∈ t \ s, (1 - q i) ≤ 1 := by
      calc ∏ i ∈ t \ s, (1 - q i)
          ≤ ∏ _ ∈ t \ s, (1 : ℝ) := by
            gcongr
            · exact fun i _ ↦ sub_nonneg.mpr (hq1 i)
            · exact sub_le_self 1 (hq0 _)
        _ = 1 := Finset.prod_const_one
    calc (∏ i ∈ t \ s, (1 - q i)) * (∏ i ∈ s, (1 - q i))
        ≤ 1 * (∏ i ∈ s, (1 - q i)) := mul_le_mul_of_nonneg_right hdiff_le hs_nonneg
      _ = ∏ i ∈ s, (1 - q i) := one_mul _
  have hbdd : BddBelow (Set.range Φ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hq1 i)
  exact ⟨_, tendsto_atTop_ciInf hanti hbdd⟩

/-- Multipliability of `i ↦ 1 - hitProb d P p i u B` over `i : Fin d → ℤ`. -/
theorem multipliable_one_sub_hitProb {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) :
    Multipliable (fun i : Fin d → ℤ ↦ 1 - hitProb d P p i u B) :=
  multipliable_one_sub_of_nonneg_of_le_one
    (fun i ↦ hitProb_nonneg d P p i u B) (fun i ↦ hitProb_le_one d P p i u B)

/-- Finite-subset product convergence for `i ↦ 1 - hitProb d P p i u B`. -/
theorem hasProd_one_sub_hitProb {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (B : Set (EuclideanSpace ℝ (Fin d))) :
    HasProd (fun i : Fin d → ℤ ↦ 1 - hitProb d P p i u B)
      (∏' i : Fin d → ℤ, (1 - hitProb d P p i u B)) :=
  (multipliable_one_sub_hitProb P p u B).hasProd

/-- Exponential upper bound `∏' i, (1 - hitProb d P p i u B) ≤ exp (-∑' i, hitProb d P p i u B)`
from `1 - x ≤ exp (-x)`. -/
theorem tprod_one_sub_hitProb_le_exp_neg_tsum {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hp : IsStationaryField d P p) (u : EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) :
    ∏' i : Fin d → ℤ, (1 - hitProb d P p i u B) ≤
      Real.exp (-∑' i : Fin d → ℤ, hitProb d P p i u B) := by
  have hprod := hasProd_one_sub_hitProb P p u B
  have hsum := summable_hitProb hp u hBb hBm
  have hexp : HasProd (fun i : Fin d → ℤ ↦ Real.exp (-hitProb d P p i u B))
      (Real.exp (-∑' i : Fin d → ℤ, hitProb d P p i u B)) := by
    have hneg := hsum.neg.hasSum.rexp
    simpa only [Function.comp_def, tsum_neg] using hneg
  refine le_of_tendsto_of_tendsto' hprod hexp fun s ↦ ?_
  gcongr
  · exact fun i _ ↦ sub_nonneg.mpr (hitProb_le_one d P p i u B)
  · linarith [Real.add_one_le_exp (-hitProb d P p b u B)]

end HittingSummability

/-! ### 2. Product Representation and Exponential Bound Under Independence -/

section IndependentProduct

private lemma monotone_latticeIndexFinset (d : ℕ) :
    Monotone (ProbabilityTheory.latticeIndexFinset d) := by
  intro a b hab k hk
  rw [ProbabilityTheory.mem_latticeIndexFinset] at hk ⊢
  intro m
  have hkm := hk m
  omega

private lemma mem_latticeIndexFinset_exists (d : ℕ) (i : Fin d → ℤ) :
    ∃ n : ℕ, i ∈ ProbabilityTheory.latticeIndexFinset d n := by
  refine ⟨(Finset.univ.sup fun m : Fin d ↦ (i m).natAbs) + 1, ?_⟩
  rw [ProbabilityTheory.mem_latticeIndexFinset]
  intro m
  have hle : (i m).natAbs ≤ Finset.univ.sup fun m' : Fin d ↦ (i m').natAbs :=
    Finset.le_sup (f := fun m' : Fin d ↦ (i m').natAbs) (Finset.mem_univ m)
  omega

private lemma tendsto_latticeIndexFinset_atTop (d : ℕ) :
    Tendsto (ProbabilityTheory.latticeIndexFinset d) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  classical
  choose n hn using mem_latticeIndexFinset_exists d
  refine ⟨s.sup n, fun k hk i hi ↦ ?_⟩
  exact monotone_latticeIndexFinset d ((Finset.le_sup hi).trans hk) (hn i)

private lemma condVoidProb_eq_tprod_of_indep {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hΞ : IsIndepPerturbedLattice d P p U)
    (u : EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hBm : MeasurableSet B) :
    P.real {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B} =
      ∏' i : Fin d → ℤ, (1 - hitProb d P p i u B) := by
  have hprob : IsProbabilityMeasure P := hΞ.isPerturbedLattice.isProbabilityMeasure
  have hp : IsStationaryField d P p := hΞ.isPerturbedLattice.isStationaryField
  let E : (Fin d → ℤ) → Set Ω := fun i ↦ {ω | TauCeti.latticePoint i + p i ω + u ∉ B}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    hBm.compl.preimage ((measurable_const.add (hp.measurable_eval i)).add measurable_const)
  have hfin_prod : ∀ s : Finset (Fin d → ℤ),
      P.real (⋂ i ∈ s, E i) = ∏ i ∈ s, (1 - hitProb d P p i u B) := by
    intro s
    let sets : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
      fun i ↦ {x | TauCeti.latticePoint i + x + u ∉ B}
    have hsets_meas : ∀ i, MeasurableSet (sets i) := fun i ↦
      hBm.compl.preimage ((measurable_const.add measurable_id).add measurable_const)
    have hinter : (⋂ i ∈ s, E i) = ⋂ i ∈ s, p i ⁻¹' sets i := rfl
    rw [hinter, Measure.real_def,
      hΞ.iIndepFun.measure_inter_preimage_eq_mul s (fun i _ ↦ hsets_meas i),
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact measureReal_notMem_eq_one_sub_hitProb P p i (hp.measurable_eval i) u hBm
  let F : ℕ → Set Ω := fun n ↦ ⋂ i ∈ ProbabilityTheory.latticeIndexFinset d n, E i
  have hF_meas : ∀ n, NullMeasurableSet (F n) P := fun n ↦
    (MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦ hE_meas i).nullMeasurableSet
  have hF_anti : Antitone F := fun a b hab ↦
    biInter_subset_biInter_left (monotone_latticeIndexFinset d hab)
  have htend_lhs : Tendsto (fun n ↦ P.real (F n)) atTop (𝓝 (P.real (⋂ n, F n))) := by
    have hm := tendsto_measure_iInter_atTop hF_meas hF_anti ⟨0, measure_ne_top P _⟩
    exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp hm
  have hinter_all : (⋂ n, F n) = {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B} := by
    ext ω
    simp only [F, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h i ↦ ?_, fun h _ i _ ↦ h i⟩
    obtain ⟨n, hn⟩ := mem_latticeIndexFinset_exists d i
    exact h n i hn
  rw [hinter_all] at htend_lhs
  have htend_rhs : Tendsto (fun n ↦ P.real (F n)) atTop
      (𝓝 (∏' i : Fin d → ℤ, (1 - hitProb d P p i u B))) := by
    have hcomp := (hasProd_one_sub_hitProb P p u B).comp (tendsto_latticeIndexFinset_atTop d)
    refine hcomp.congr fun n ↦ ?_
    exact (hfin_prod (ProbabilityTheory.latticeIndexFinset d n)).symm
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Product representation for the void probability of an independently perturbed lattice on a
bounded Borel set `B`:
`voidProbField d P p U B = ∫ u in [0, 1)^d, ∏' i, (1 - hitProb d P p i u B) du`. -/
theorem voidProb_eq_integral_tprod_of_indep {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hΞ : IsIndepPerturbedLattice d P p U)
    {B : Set (EuclideanSpace ℝ (Fin d))} (_ : Bornology.IsBounded B)
    (hBm : MeasurableSet B) :
    voidProbField d P p U B =
      ∫ u in ProbabilityTheory.halfOpenUnitCube d,
        ∏' i : Fin d → ℤ, (1 - hitProb d P p i u B) ∂volume := by
  rw [voidProbField_eq_integral hΞ.isPerturbedLattice hBm]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  exact condVoidProb_eq_tprod_of_indep hΞ u hBm

private lemma measurable_hitProb {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hp : IsStationaryField d P p) (i : Fin d → ℤ)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBm : MeasurableSet B) :
    Measurable (fun u ↦ hitProb d P p i u B) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {z | TauCeti.latticePoint i + z.1 + z.2 ∈ B}
  have hS : MeasurableSet S :=
    hBm.preimage ((measurable_const.add measurable_fst).add measurable_snd)
  set μi : Measure (EuclideanSpace ℝ (Fin d)) := P.map (p i)
  have hprob_i : IsProbabilityMeasure μi :=
    ⟨by rw [Measure.map_apply (hp.measurable_eval i) MeasurableSet.univ,
          preimage_univ, measure_univ]⟩
  have heq : (fun u ↦ hitProb d P p i u B) =
      fun u ↦ (μi ((fun x ↦ (x, u)) ⁻¹' S)).toReal := by
    ext u
    simp only [hitProb_def, Measure.real_def]
    rw [Measure.map_apply (hp.measurable_eval i) (hS.preimage measurable_prodMk_right)]
    rfl
  rw [heq]
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hS)

private lemma measurable_tsum_hitProb {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hp : IsStationaryField d P p)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) :
    Measurable (fun u ↦ ∑' i : Fin d → ℤ, hitProb d P p i u B) := by
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) u ↦ ∑ i ∈ ProbabilityTheory.latticeIndexFinset d n, hitProb d P p i u B)
    (fun n ↦ Finset.measurable_sum _ fun i _ ↦ measurable_hitProb P hp i hBm) ?_
  rw [tendsto_pi_nhds]
  intro u
  exact (summable_hitProb hp u hBb hBm).hasSum.comp (tendsto_latticeIndexFinset_atTop d)

/-- Exponential upper bound for the void probability of an independently perturbed lattice on a
bounded Borel set `B`:
`voidProbField d P p U B ≤ ∫ u in [0, 1)^d, exp (-∑' i, hitProb d P p i u B) du`. -/
theorem voidProb_le_integral_exp_neg_tsum_of_indep {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hΞ : IsIndepPerturbedLattice d P p U)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) :
    voidProbField d P p U B ≤
      ∫ u in ProbabilityTheory.halfOpenUnitCube d,
        Real.exp (-∑' i : Fin d → ℤ, hitProb d P p i u B) ∂volume := by
  have hprob : IsProbabilityMeasure P := hΞ.isPerturbedLattice.isProbabilityMeasure
  have hp : IsStationaryField d P p := hΞ.isPerturbedLattice.isStationaryField
  rw [voidProbField_eq_integral hΞ.isPerturbedLattice hBm]
  have hint_lhs := integrableOn_voidProb_cond hΞ.isPerturbedLattice hBm
  have hmeas_rhs : Measurable (fun u ↦ Real.exp (-∑' i : Fin d → ℤ, hitProb d P p i u B)) :=
    Real.continuous_exp.measurable.comp (measurable_tsum_hitProb P hp hBb hBm).neg
  have hint_rhs : IntegrableOn (fun u ↦ Real.exp (-∑' i : Fin d → ℤ, hitProb d P p i u B))
      (ProbabilityTheory.halfOpenUnitCube d) volume := by
    refine IntegrableOn.of_bound
      (by rw [ProbabilityTheory.volume_halfOpenUnitCube]; exact ENNReal.one_lt_top)
      hmeas_rhs.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact tsum_nonneg fun i ↦ hitProb_nonneg d P p i u B
  refine setIntegral_mono_on hint_lhs hint_rhs
    (ProbabilityTheory.measurableSet_halfOpenUnitCube d) fun u _ ↦ ?_
  rw [condVoidProb_eq_tprod_of_indep hΞ u hBm]
  exact tprod_one_sub_hitProb_le_exp_neg_tsum hp u hBb hBm

end IndependentProduct

/-! ### 3. Periodized Density and Exponential-in-Volume Decay -/

section PeriodizedDensity

/-- Periodized density `g(x) = ∑' i ∈ ℤ^d, f(x - i)` of an `ℝ≥0∞`-valued density `f` on
`EuclideanSpace ℝ (Fin d)`. -/
def periodizedDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∑' i : Fin d → ℤ, f (x - TauCeti.latticePoint i)

/-- Defining equation for `periodizedDensity`. -/
theorem periodizedDensity_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin d)) :
    periodizedDensity f x = ∑' i : Fin d → ℤ, f (x - TauCeti.latticePoint i) := (rfl)

/-- Lattice-addition periodicity of `periodizedDensity`. -/
theorem periodizedDensity_add_latticePoint {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    periodizedDensity f (x + TauCeti.latticePoint k) = periodizedDensity f x := by
  simp only [periodizedDensity_def]
  rw [← (Equiv.subRight k).tsum_eq (fun j ↦ f (x - TauCeti.latticePoint j))]
  refine tsum_congr fun i ↦ ?_
  simp only [Equiv.subRight_apply, TauCeti.latticePoint_sub]
  rw [show x + TauCeti.latticePoint k - TauCeti.latticePoint i =
    x - (TauCeti.latticePoint i - TauCeti.latticePoint k) by abel]

/-- Lattice-subtraction periodicity of `periodizedDensity`. -/
theorem periodizedDensity_sub_latticePoint {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    periodizedDensity f (x - TauCeti.latticePoint k) = periodizedDensity f x := by
  rw [sub_eq_add_neg, ← latticePoint_neg, periodizedDensity_add_latticePoint]

/-- Real-valued essential infimum of `periodizedDensity f` on the half-open unit cube
`[0, 1)^d`. -/
def periodizedDensityEssInf {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) : ℝ :=
  (essInf (periodizedDensity f) (volume.restrict (ProbabilityTheory.halfOpenUnitCube d))).toReal

/-- Defining equation for `periodizedDensityEssInf`. -/
theorem periodizedDensityEssInf_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    periodizedDensityEssInf f =
      (essInf (periodizedDensity f)
        (volume.restrict (ProbabilityTheory.halfOpenUnitCube d))).toReal := (rfl)

/-- When `f` is the density of `p 0` under a probability measure `P`, the integral of
`periodizedDensity f` over `[0, 1)^d` equals `1`. -/
theorem lintegral_periodizedDensity_halfOpenUnitCube {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hmap : P.map (p 0) = volume.withDensity f) :
    ∫⁻ x in ProbabilityTheory.halfOpenUnitCube d, periodizedDensity f x ∂volume = 1 := by
  simp only [periodizedDensity_def]
  have hae : ∀ i : Fin d → ℤ, AEMeasurable (fun x ↦ f (x - TauCeti.latticePoint i))
      (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) := fun i ↦
    (hf.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume (TauCeti.latticePoint i)).quasiMeasurePreserving).restrict
  rw [lintegral_tsum hae]
  have hpiece : ∀ i : Fin d → ℤ,
      ∫⁻ x in ProbabilityTheory.halfOpenUnitCube d, f (x - TauCeti.latticePoint i) ∂volume =
        ∫⁻ y in ProbabilityTheory.latticeCube d (-i), f y ∂volume := by
    intro i
    rw [← lintegral_indicator (ProbabilityTheory.measurableSet_halfOpenUnitCube d),
      ← lintegral_indicator (ProbabilityTheory.measurableSet_latticeCube d (-i))]
    have hmp := measurePreserving_add_right
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (TauCeti.latticePoint i)
    have hemb : MeasurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin d) ↦ y + TauCeti.latticePoint i) :=
      (Homeomorph.addRight (TauCeti.latticePoint i)).measurableEmbedding
    rw [← hmp.lintegral_comp_emb hemb]
    refine lintegral_congr fun y ↦ ?_
    have hmem : y + TauCeti.latticePoint i ∈ ProbabilityTheory.halfOpenUnitCube d ↔
        y ∈ ProbabilityTheory.latticeCube d (-i) := by
      rw [ProbabilityTheory.mem_halfOpenUnitCube, ProbabilityTheory.mem_latticeCube]
      refine forall_congr' fun m ↦ ?_
      simp only [PiLp.add_apply, TauCeti.latticePoint_apply, Pi.neg_apply, Int.cast_neg]
      constructor <;> intro h <;> constructor <;> linarith
    by_cases hy : y ∈ ProbabilityTheory.latticeCube d (-i)
    · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy, add_sub_cancel_right]
    · rw [indicator_of_notMem (fun h ↦ hy (hmem.mp h)), indicator_of_notMem hy]
  simp_rw [hpiece, ← withDensity_apply f (ProbabilityTheory.measurableSet_latticeCube d _)]
  have hneg : (∑' i : Fin d → ℤ, (volume.withDensity f) (ProbabilityTheory.latticeCube d (-i))) =
      ∑' k : Fin d → ℤ, (volume.withDensity f) (ProbabilityTheory.latticeCube d k) :=
    (Equiv.neg (Fin d → ℤ)).tsum_eq
      (fun k : Fin d → ℤ ↦ (volume.withDensity f) (ProbabilityTheory.latticeCube d k))
  rw [hneg, ← measure_iUnion (ProbabilityTheory.pairwise_disjoint_latticeCube d)
      (ProbabilityTheory.measurableSet_latticeCube d),
    ProbabilityTheory.iUnion_latticeCube, ← hmap, measure_univ]

/-- The essential infimum of `periodizedDensity f` on `[0, 1)^d` is at most `1`. -/
theorem essInf_periodizedDensity_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hmap : P.map (p 0) = volume.withDensity f) :
    essInf (periodizedDensity f) (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) ≤ 1 := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (ProbabilityTheory.halfOpenUnitCube d)
  calc essInf (periodizedDensity f) μ₀
      = ∫⁻ _ : EuclideanSpace ℝ (Fin d), essInf (periodizedDensity f) μ₀ ∂μ₀ := by
        rw [lintegral_const, Measure.restrict_apply_univ,
          ProbabilityTheory.volume_halfOpenUnitCube, mul_one]
    _ ≤ ∫⁻ x, periodizedDensity f x ∂μ₀ :=
        lintegral_mono_ae (ae_essInf_le (f := periodizedDensity f) (μ := μ₀))
    _ = 1 := lintegral_periodizedDensity_halfOpenUnitCube hf hmap

/-- The essential infimum of `periodizedDensity f` on `[0, 1)^d` is finite (`≠ ⊤`). -/
theorem essInf_periodizedDensity_ne_top {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hmap : P.map (p 0) = volume.withDensity f) :
    essInf (periodizedDensity f) (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) ≠ ⊤ :=
  ((essInf_periodizedDensity_le_one hf hmap).trans_lt ENNReal.one_lt_top).ne

/-- A lower bound `ENNReal.ofReal c ≤ essInf_{x ∈ [0, 1)^d} periodizedDensity f x` propagates
to `volume`-almost every point of `EuclideanSpace ℝ (Fin d)` by lattice periodicity. -/
theorem ae_le_periodizedDensity {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {c : ℝ}
    (hc : ENNReal.ofReal c ≤
      essInf (periodizedDensity f) (volume.restrict (ProbabilityTheory.halfOpenUnitCube d))) :
    ∀ᵐ y ∂volume, ENNReal.ofReal c ≤ periodizedDensity f y := by
  have hae_cube : ∀ᵐ x ∂(volume.restrict (ProbabilityTheory.halfOpenUnitCube d)),
      ENNReal.ofReal c ≤ periodizedDensity f x :=
    (ae_essInf_le (f := periodizedDensity f)).mono fun _ hx ↦ hc.trans hx
  rw [ae_restrict_iff' (ProbabilityTheory.measurableSet_halfOpenUnitCube d)] at hae_cube
  let N₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | x ∈ ProbabilityTheory.halfOpenUnitCube d ∧ ¬ ENNReal.ofReal c ≤ periodizedDensity f x}
  have hN₀_null : volume N₀ = 0 := by
    rw [ae_iff] at hae_cube
    convert hae_cube using 2
    ext x
    simp [N₀]
  have hsub : {y : EuclideanSpace ℝ (Fin d) | ¬ ENNReal.ofReal c ≤ periodizedDensity f y} ⊆
      ⋃ k : Fin d → ℤ, TauCeti.latticePoint k +ᵥ N₀ := by
    intro y hy
    simp only [mem_iUnion, Set.mem_vadd_set, vadd_eq_add, N₀, mem_ofPred_eq]
    let k : Fin d → ℤ := fun m ↦ ⌊y m⌋
    refine ⟨k, y - TauCeti.latticePoint k, ⟨?_, ?_⟩, add_sub_cancel _ _⟩
    · rw [ProbabilityTheory.mem_halfOpenUnitCube]
      intro m
      simp only [PiLp.sub_apply, TauCeti.latticePoint_apply, k]
      exact ⟨sub_nonneg.mpr (Int.floor_le (y m)),
        sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (y m))⟩
    · rwa [periodizedDensity_sub_latticePoint]
  have hunion_null : volume (⋃ k : Fin d → ℤ, TauCeti.latticePoint k +ᵥ N₀) = 0 := by
    refine measure_iUnion_null fun k ↦ ?_
    have hmp := measurePreserving_add_left
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (-TauCeti.latticePoint k)
    have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ -TauCeti.latticePoint k + y) ⁻¹' N₀ =
        TauCeti.latticePoint k +ᵥ N₀ := by
      ext y
      simp only [mem_preimage, Set.mem_vadd_set, vadd_eq_add]
      refine ⟨fun hy ↦ ⟨-TauCeti.latticePoint k + y, hy, by abel⟩, fun ⟨w, hw, hwy⟩ ↦ ?_⟩
      have heq : w = -TauCeti.latticePoint k + y := by
        calc w = -TauCeti.latticePoint k + (TauCeti.latticePoint k + w) := by abel
          _ = -TauCeti.latticePoint k + y := by rw [hwy]
      exact heq ▸ hw
    rw [← hpre, hmp.measure_preimage (NullMeasurableSet.of_null hN₀_null), hN₀_null]
  rw [ae_iff]
  exact measure_mono_null hsub hunion_null

/-- Tonelli identity expressing the total hitting mass `∑' i, hitProb d P p i u B` in terms of
the integral of the shifted periodized density `y ↦ periodizedDensity f (y - u)` over `B`. -/
theorem tsum_hitProb_eq_setLIntegral_periodizedDensity {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hp : IsStationaryField d P p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hmap : P.map (p 0) = volume.withDensity f)
    (u : EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) :
    ENNReal.ofReal (∑' i : Fin d → ℤ, hitProb d P p i u B) =
      ∫⁻ y in B, periodizedDensity f (y - u) ∂volume := by
  have hsum := summable_hitProb hp u hBb hBm
  have hofReal_tsum : ENNReal.ofReal (∑' i : Fin d → ℤ, hitProb d P p i u B) =
      ∑' i : Fin d → ℤ, ENNReal.ofReal (hitProb d P p i u B) := by
    have htend : HasSum (fun i : Fin d → ℤ ↦ ENNReal.ofReal (hitProb d P p i u B))
        (ENNReal.ofReal (∑' i : Fin d → ℤ, hitProb d P p i u B)) := by
      have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum.hasSum
      refine hc.congr fun s ↦ ?_
      exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hitProb_nonneg d P p i u B
    exact htend.tsum_eq.symm
  rw [hofReal_tsum]
  have hterm : ∀ i : Fin d → ℤ, ENNReal.ofReal (hitProb d P p i u B) =
      ∫⁻ y in B, f ((y - u) - TauCeti.latticePoint i) ∂volume := by
    intro i
    rw [hp.hitProb_eq i u hBm, hitProb_def, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
    let Bi : Set (EuclideanSpace ℝ (Fin d)) := {x | x + (u + TauCeti.latticePoint i) ∈ B}
    have hBi : MeasurableSet Bi := hBm.preimage (measurable_id.add measurable_const)
    have hpre :
        {ω | TauCeti.latticePoint 0 + p 0 ω + (u + TauCeti.latticePoint i) ∈ B} = p 0 ⁻¹' Bi := by
      ext ω
      simp only [Bi, mem_ofPred_eq, mem_preimage, latticePoint_zero, zero_add]
    rw [hpre, ← Measure.map_apply (hp.measurable_eval 0) hBi, hmap, withDensity_apply f hBi,
      ← lintegral_indicator hBi, ← lintegral_indicator hBm]
    have hmp := measurePreserving_sub_right
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (u + TauCeti.latticePoint i)
    have hemb : MeasurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin d) ↦ y - (u + TauCeti.latticePoint i)) :=
      (Homeomorph.subRight (u + TauCeti.latticePoint i)).measurableEmbedding
    rw [← hmp.lintegral_comp_emb hemb]
    refine lintegral_congr fun y ↦ ?_
    have hmem : y - (u + TauCeti.latticePoint i) ∈ Bi ↔ y ∈ B := by
      simp only [Bi, mem_ofPred_eq, sub_add_cancel]
    by_cases hy : y ∈ B
    · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy, sub_add_eq_sub_sub]
    · rw [indicator_of_notMem (fun h ↦ hy (hmem.mp h)), indicator_of_notMem hy]
  simp_rw [hterm]
  have hae : ∀ i : Fin d → ℤ, AEMeasurable (fun y ↦ f ((y - u) - TauCeti.latticePoint i))
      (volume.restrict B) := fun i ↦ by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ f ((y - u) - TauCeti.latticePoint i)) =
        fun y ↦ f (y - (u + TauCeti.latticePoint i)) := by
      ext y
      rw [sub_add_eq_sub_sub]
    rw [heq]
    exact (hf.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume
        (u + TauCeti.latticePoint i)).quasiMeasurePreserving).restrict
  rw [← lintegral_tsum hae]
  rfl

/-- Lower bound `c * (volume B).toReal ≤ ∑' i, hitProb d P p i u B` when `periodizedDensity f`
has essential infimum at least `ENNReal.ofReal c` on `[0, 1)^d`. -/
theorem mul_volume_le_tsum_hitProb {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hp : IsStationaryField d P p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hmap : P.map (p 0) = volume.withDensity f)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ENNReal.ofReal c ≤
      essInf (periodizedDensity f) (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)))
    (u : EuclideanSpace ℝ (Fin d))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) :
    c * (volume B).toReal ≤ ∑' i : Fin d → ℤ, hitProb d P p i u B := by
  obtain ⟨R, hBR⟩ := ProbabilityTheory.exists_subset_halfOpenCube_of_isBounded hBb
  have hB_lt_top : volume B < ⊤ := by
    refine (measure_mono hBR).trans_lt ?_
    rw [ProbabilityTheory.volume_halfOpenCube]
    exact ENNReal.ofReal_lt_top
  have hae_shift : ∀ᵐ y ∂volume, ENNReal.ofReal c ≤ periodizedDensity f (y - u) :=
    (measurePreserving_sub_right volume u).quasiMeasurePreserving.ae (ae_le_periodizedDensity hc)
  have hae_B : ∀ᵐ y ∂(volume.restrict B), ENNReal.ofReal c ≤ periodizedDensity f (y - u) :=
    ae_restrict_of_ae hae_shift
  have hlint : ENNReal.ofReal (c * (volume B).toReal) ≤
      ENNReal.ofReal (∑' i : Fin d → ℤ, hitProb d P p i u B) := by
    rw [tsum_hitProb_eq_setLIntegral_periodizedDensity hp hf hmap u hBb hBm,
      ENNReal.ofReal_mul hc0, ENNReal.ofReal_toReal hB_lt_top.ne]
    calc ENNReal.ofReal c * volume B
        = ∫⁻ _ in B, ENNReal.ofReal c ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in B, periodizedDensity f (y - u) ∂volume :=
          lintegral_mono_ae hae_B
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun i ↦ hitProb_nonneg d P p i u B)).mp hlint

private theorem voidProb_le_exp_neg_mul_volume_of_ennreal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hΞ : IsIndepPerturbedLattice d P p U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hmap : P.map (p 0) = volume.withDensity f)
    (hc : 0 < periodizedDensityEssInf f)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) :
    voidProbField d P p U B ≤
      Real.exp (-periodizedDensityEssInf f * (volume B).toReal) := by
  have hprob : IsProbabilityMeasure P := hΞ.isPerturbedLattice.isProbabilityMeasure
  have hp : IsStationaryField d P p := hΞ.isPerturbedLattice.isStationaryField
  have hne_top : essInf (periodizedDensity f)
      (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) ≠ ⊤ :=
    essInf_periodizedDensity_ne_top hf hmap
  have hc_le : ENNReal.ofReal (periodizedDensityEssInf f) ≤
      essInf (periodizedDensity f) (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) := by
    rw [periodizedDensityEssInf_def, ENNReal.ofReal_toReal hne_top]
  have htsum_ge : ∀ u : EuclideanSpace ℝ (Fin d),
      periodizedDensityEssInf f * (volume B).toReal ≤ ∑' i : Fin d → ℤ, hitProb d P p i u B :=
    fun u ↦ mul_volume_le_tsum_hitProb hp hf hmap hc.le hc_le u hBb hBm
  have hmeas_lhs : Measurable (fun u ↦ Real.exp (-∑' i : Fin d → ℤ, hitProb d P p i u B)) :=
    Real.continuous_exp.measurable.comp (measurable_tsum_hitProb P hp hBb hBm).neg
  have hint_lhs : IntegrableOn (fun u ↦ Real.exp (-∑' i : Fin d → ℤ, hitProb d P p i u B))
      (ProbabilityTheory.halfOpenUnitCube d) volume := by
    refine IntegrableOn.of_bound
      (by rw [ProbabilityTheory.volume_halfOpenUnitCube]; exact ENNReal.one_lt_top)
      hmeas_lhs.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact tsum_nonneg fun i ↦ hitProb_nonneg d P p i u B
  have hint_rhs : IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-periodizedDensityEssInf f * (volume B).toReal))
      (ProbabilityTheory.halfOpenUnitCube d) volume :=
    integrableOn_const
      (by rw [ProbabilityTheory.volume_halfOpenUnitCube]; exact ENNReal.one_ne_top)
  have hint_mono :
      ∫ u in ProbabilityTheory.halfOpenUnitCube d,
        Real.exp (-∑' i : Fin d → ℤ, hitProb d P p i u B) ∂volume ≤
      ∫ _ in ProbabilityTheory.halfOpenUnitCube d,
        Real.exp (-periodizedDensityEssInf f * (volume B).toReal) ∂volume := by
    refine setIntegral_mono_on hint_lhs hint_rhs
      (ProbabilityTheory.measurableSet_halfOpenUnitCube d) fun u _ ↦ ?_
    refine Real.exp_le_exp.mpr ?_
    rw [neg_mul]
    exact neg_le_neg (htsum_ge u)
  have hint_const_eq :
      ∫ _ in ProbabilityTheory.halfOpenUnitCube d,
        Real.exp (-periodizedDensityEssInf f * (volume B).toReal) ∂volume =
      Real.exp (-periodizedDensityEssInf f * (volume B).toReal) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def,
      ProbabilityTheory.volume_halfOpenUnitCube, ENNReal.toReal_one, one_mul]
  exact (voidProb_le_integral_exp_neg_tsum_of_indep hΞ hBb hBm).trans
    (hint_mono.trans_eq hint_const_eq)

/-- Exponential-in-volume upper bound for the void probability of an independently perturbed
lattice whose marginal displacement `p 0` has a probability density function `HasPDF` with
positive periodized essential infimum on `[0, 1)^d`. -/
theorem voidProb_le_exp_neg_mul_volume_of_hasPDF {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hΞ : IsIndepPerturbedLattice d P p U)
    [MeasureTheory.HasPDF (p 0) P volume]
    (hc : 0 < periodizedDensityEssInf (MeasureTheory.pdf (p 0) P volume))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) :
    voidProbField d P p U B ≤
      Real.exp (-periodizedDensityEssInf (MeasureTheory.pdf (p 0) P volume) *
        (volume B).toReal) :=
  voidProb_le_exp_neg_mul_volume_of_ennreal hΞ
    (MeasureTheory.measurable_pdf (p 0) P volume).aemeasurable
    (MeasureTheory.map_eq_withDensity_pdf (p 0) P volume) hc hBb hBm

/-- Exponential-in-volume upper bound for the void probability of an independently perturbed
lattice whose marginal displacement `p 0` has nonnegative density `f : EuclideanSpace ℝ (Fin d) → ℝ`
with positive periodized essential infimum on `[0, 1)^d`. -/
theorem voidProb_le_exp_neg_mul_volume_of_density {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hΞ : IsIndepPerturbedLattice d P p U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hmap : P.map (p 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hc : 0 < periodizedDensityEssInf (fun x ↦ ENNReal.ofReal (f x)))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) :
    voidProbField d P p U B ≤
      Real.exp (-periodizedDensityEssInf (fun x ↦ ENNReal.ofReal (f x)) *
        (volume B).toReal) := by
  have hf_coe : (fun x ↦ ENNReal.ofReal (f x)) =
      fun x ↦ ENNReal.ofNNReal ⟨f x, hf_nonneg x⟩ :=
    funext fun x ↦ ENNReal.ofReal_eq_coe_nnreal (hf_nonneg x)
  have hf_aemeas : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
    hf_meas.ennreal_ofReal.aemeasurable
  rw [hf_coe] at hmap hc ⊢
  exact voidProb_le_exp_neg_mul_volume_of_ennreal hΞ (hf_coe ▸ hf_aemeas) hmap hc hBb hBm

/-- Sufficient condition for positive periodized essential infimum: if `f x ≥ c` for all
`x ∈ [0, 1)^d` with `0 ≤ c`, then `c ≤ periodizedDensityEssInf (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem le_periodizedDensityEssInf_of_ge_on_unitCube {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hmap : P.map (p 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {c : ℝ} (hc0 : 0 ≤ c)
    (hf_ge : ∀ x ∈ ProbabilityTheory.halfOpenUnitCube d, c ≤ f x) :
    c ≤ periodizedDensityEssInf (fun x ↦ ENNReal.ofReal (f x)) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hne_top : essInf (periodizedDensity g)
      (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) ≠ ⊤ :=
    essInf_periodizedDensity_ne_top hf_meas.ennreal_ofReal.aemeasurable hmap
  have hae : ∀ᵐ x ∂(volume.restrict (ProbabilityTheory.halfOpenUnitCube d)),
      ENNReal.ofReal c ≤ periodizedDensity g x := by
    refine ae_restrict_of_forall_mem (ProbabilityTheory.measurableSet_halfOpenUnitCube d)
      fun x hx ↦ ?_
    have h1 : ENNReal.ofReal c ≤ g x := ENNReal.ofReal_le_ofReal (hf_ge x hx)
    have h2 : g x ≤ periodizedDensity g x := by
      have h0 : g x = g (x - TauCeti.latticePoint 0) := by
        rw [latticePoint_zero, sub_zero]
      rw [h0, periodizedDensity_def]
      exact le_tsum (fun i ↦ g (x - TauCeti.latticePoint i)) (0 : Fin d → ℤ)
    exact h1.trans h2
  have hle : ENNReal.ofReal c ≤
      essInf (periodizedDensity g) (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) :=
    le_essInf_of_ae_le _ hae
  rw [periodizedDensityEssInf_def, ← ENNReal.toReal_ofReal hc0]
  exact ENNReal.toReal_mono hne_top hle

/-- Exponential-in-volume upper bound for the void probability of an independently perturbed
lattice whose marginal density `f` satisfies `f x ≥ c > 0` for all `x ∈ [0, 1)^d`. -/
theorem voidProb_le_exp_neg_mul_volume_of_density_ge_on_unitCube
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hΞ : IsIndepPerturbedLattice d P p U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hmap : P.map (p 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {c : ℝ} (hc_pos : 0 < c)
    (hf_ge : ∀ x ∈ ProbabilityTheory.halfOpenUnitCube d, c ≤ f x)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) :
    voidProbField d P p U B ≤ Real.exp (-c * (volume B).toReal) := by
  have hprob : IsProbabilityMeasure P := hΞ.isPerturbedLattice.isProbabilityMeasure
  have hc_le : c ≤ periodizedDensityEssInf (fun x ↦ ENNReal.ofReal (f x)) :=
    le_periodizedDensityEssInf_of_ge_on_unitCube hf_meas hmap hc_pos.le hf_ge
  have hbound := voidProb_le_exp_neg_mul_volume_of_density hΞ hf_meas hf_nonneg hmap
    (hc_pos.trans_le hc_le) hBb hBm
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  rw [neg_mul, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hc_le ENNReal.toReal_nonneg)

/-- Any density `f` that is continuous and strictly positive on `[0, 1]^d` admits a constant
`c > 0` yielding the exponential-in-volume void-probability bound `exp (-c * |B|)` for all
bounded Borel sets `B`. -/
theorem exists_pos_voidProb_le_exp_neg_mul_volume_of_continuousOn_unitCube
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hΞ : IsIndepPerturbedLattice d P p U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hmap : P.map (p 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_cont : ContinuousOn f (ProbabilityTheory.unitCube d))
    (hf_pos : ∀ x ∈ ProbabilityTheory.unitCube d, 0 < f x) :
    ∃ c > 0, ∀ {B : Set (EuclideanSpace ℝ (Fin d))},
      Bornology.IsBounded B → MeasurableSet B →
        voidProbField d P p U B ≤ Real.exp (-c * (volume B).toReal) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ProbabilityTheory.unitCube d := by
    rw [ProbabilityTheory.mem_unitCube]
    intro m
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨x₀, hx₀, hx₀_min⟩ :=
    (ProbabilityTheory.isCompact_unitCube d).exists_isMinOn ⟨0, h0⟩ hf_cont
  refine ⟨f x₀, hf_pos x₀ hx₀, fun hBb hBm ↦ ?_⟩
  exact voidProb_le_exp_neg_mul_volume_of_density_ge_on_unitCube hΞ hf_meas hf_nonneg hmap
    (hf_pos x₀ hx₀)
    (fun x hx ↦ hx₀_min (ProbabilityTheory.halfOpenUnitCube_subset_unitCube d hx)) hBb hBm

end PeriodizedDensity

end Papers.arxiv_2610_24650
