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

public import Papers.arxiv_2610_24650.GrowingSets
public import Papers.arxiv_2610_24650.Independent

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration


/-!
# Intended-Domain Non-Vacuity Witnesses for Perturbed Lattices

Constructs and verifies three concrete, non-degenerate perturbed-lattice models on
`EuclideanSpace ℝ (Fin d)` witnessing all definitions and main results in
`Papers.arxiv_2610_24650`:

1. **Unperturbed stationarized lattice**: `isStationarizedLattice_canonical`,
   `isIndepPerturbedLattice_canonical`, and `fieldAlpha_stationarized_eq_zero`.
2. **Independently perturbed lattice with uniform `[0, 1)^d` displacements**:
   `uniformProdSpace`, `uniformProdMeasure`, `isIndepPerturbedLattice_uniformProd`,
   `fieldAlpha_uniformProd_eq_zero`, `map_eval_uniformProd`, `hasPDF_uniformProd`,
   `periodizedDensityEssInf_uniformProd_eq_one`, `one_le_periodizedDensityEssInf_uniformProd`,
   and `exists_joint_witness_indep_mixing`.
3. **Dependent 1-step moving-average perturbed lattice (`m`-dependent, non-i.i.d.)**:
   `eVec`, `movingAvgDisp`, `isStationaryField_movingAvg`, `isPerturbedLattice_movingAvg`,
   `fieldAlpha_movingAvg_eq_zero_of_gt`, `not_isIndepPerturbedLattice_movingAvg`, and
   `exists_joint_witness_dependent_mixing`.
4. **Unit-cube geometry helpers**: `isBounded_unitCube`, `measurableSet_unitCube`,
   `nonempty_interior_unitCube`, and `volume_smul_unitCube`.

## Source correspondence

- `void_probabilities_v3__1_.tex` (`arXiv:2610.24650v1`):
  - Section 2: stationarized, independently perturbed, and
    dependent stationary perturbed lattice witnesses.
  - Section 3 (, , ,
    , , , Remarks 1–2):
    joint intended-domain instantiations and nontrivial exponential/polynomial void bounds.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2610_24650

/-! ### 1. Unit Cube Geometry and Shared Independence Helpers -/

section SharedHelpers

private lemma isProbabilityMeasure_volume_halfOpenUnitCube (d : ℕ) :
    IsProbabilityMeasure (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, ProbabilityTheory.volume_halfOpenUnitCube]⟩

private lemma isBounded_smul_unitCube (d : ℕ) (t : ℝ) :
    Bornology.IsBounded (t • ProbabilityTheory.unitCube d) :=
  ((ProbabilityTheory.isCompact_unitCube d).image (continuous_const_smul t)).isBounded

private lemma measurableSet_smul_unitCube (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet (t • ProbabilityTheory.unitCube d) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [show (0 : ℝ) • ProbabilityTheory.unitCube d = ({0} : Set (EuclideanSpace ℝ (Fin d))) from by
      ext x; simp only [Set.mem_smul_set, zero_smul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hx ↦ ⟨0, ProbabilityTheory.mem_unitCube.mpr
        fun _ ↦ ⟨le_rfl, zero_le_one⟩, hx.symm⟩⟩]
    exact measurableSet_singleton 0
  · rw [show t • ProbabilityTheory.unitCube d =
        (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) ⁻¹' ProbabilityTheory.unitCube d from by
      ext x; simp only [Set.mem_smul_set, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, inv_smul_smul₀ ht_pos.ne'],
        fun hx ↦ ⟨t⁻¹ • x, hx, smul_inv_smul₀ ht_pos.ne' x⟩⟩]
    exact (ProbabilityTheory.measurableSet_unitCube d).preimage
      (continuous_const_smul t⁻¹).measurable

private lemma indep_fieldSubSigma_of_iIndepFun {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {d : ℕ} {P : Measure Ω} {Z : (Fin d → ℤ) → Ω → E}
    (hZ_indep : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    {S T : Set (Fin d → ℤ)} (hST : Disjoint S T) :
    Indep (fieldSubSigma Z S) (fieldSubSigma Z T) P := by
  have hind := hZ_indep.indepFun_set S T hST hZ_meas
  have hcomap : ∀ C : Set (Fin d → ℤ),
      MeasurableSpace.comap (fun ω (i : C) ↦ Z i ω) MeasurableSpace.pi = fieldSubSigma Z C :=
    fun C ↦ by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      simp_rw [MeasurableSpace.comap_comp]; rw [fieldSubSigma_def, iSup_subtype']; rfl
  change Indep (MeasurableSpace.comap (fun ω (i : S) ↦ Z i ω) MeasurableSpace.pi)
    (MeasurableSpace.comap (fun ω (i : T) ↦ Z i ω) MeasurableSpace.pi) P at hind
  rwa [hcomap S, hcomap T] at hind

private lemma fieldAlpha_eq_zero_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hp_indep : iIndepFun p P) (hp_meas : ∀ i, Measurable (p i)) {r : ℝ} (hr : 0 < r) :
    fieldAlpha d P p ⊤ ⊤ r = 0 := by
  refine le_antisymm ?_ (fieldAlpha_nonneg d P p ⊤ ⊤ r)
  rw [fieldAlpha_def]
  refine csSup_le ⟨0, ∅, ∅, by simp, by simp, by simp [ofReal_le_latticeSetEDist_iff],
    (ProbabilityTheory.alphaMixing_eq_zero_iff_indep.mpr
      (indep_fieldSubSigma_of_iIndepFun hp_indep hp_meas (empty_disjoint ∅))).symm⟩ ?_
  rintro x ⟨A, B, _, _, hrAB, rfl⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun i hiA hiB ↦ by
    have hle := ofReal_le_latticeSetEDist_iff.mp hrAB i hiA i hiB
    rw [dist_self] at hle; exact not_lt_of_ge hle hr
  exact (ProbabilityTheory.alphaMixing_eq_zero_iff_indep.mpr
    (indep_fieldSubSigma_of_iIndepFun hp_indep hp_meas hdisj)).le

private lemma measureReal_eq_one_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) (hae : ∀ᵐ ω ∂P, ω ∈ s) :
    P.real s = 1 := by
  have hzero : P sᶜ = 0 := ae_iff.mp hae
  rw [Measure.real_def, ← compl_compl s, measure_compl hs.compl (measure_ne_top P _),
    measure_univ, hzero, tsub_zero, ENNReal.toReal_one]

/-- Boundedness of the closed unit cube `ProbabilityTheory.unitCube d`. -/
theorem isBounded_unitCube (d : ℕ) : Bornology.IsBounded (ProbabilityTheory.unitCube d) :=
  ProbabilityTheory.isBounded_unitCube d

/-- Measurability of the closed unit cube `ProbabilityTheory.unitCube d`. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (ProbabilityTheory.unitCube d) :=
  ProbabilityTheory.measurableSet_unitCube d

/-- The closed unit cube `ProbabilityTheory.unitCube d` has nonempty interior in every dimension
`d : ℕ`. -/
theorem nonempty_interior_unitCube (d : ℕ) :
    (interior (ProbabilityTheory.unitCube d)).Nonempty := by
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))
  refine ⟨x₀, mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩)⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy; rw [ProbabilityTheory.mem_unitCube]; intro m
  have hm : |y m - 1 / 2| < 1 / 2 := by
    have hle : ‖(y - x₀) m‖ ≤ ‖y - x₀‖ := PiLp.norm_apply_le (y - x₀) m
    simpa [x₀, Real.norm_eq_abs] using hle.trans_lt hy
  rw [abs_sub_lt_iff] at hm; exact ⟨by linarith, by linarith⟩

/-- Lebesgue volume of the dilated closed unit cube `t • ProbabilityTheory.unitCube d` equals
`t ^ d` for every `t ≥ 0`. -/
theorem volume_smul_unitCube (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (volume (t • ProbabilityTheory.unitCube d)).toReal = t ^ d := by
  rw [Measure.addHaar_smul_of_nonneg volume ht (ProbabilityTheory.unitCube d),
    finrank_euclideanSpace_fin, ProbabilityTheory.volume_unitCube, mul_one,
    ENNReal.toReal_ofReal (pow_nonneg ht d)]

private lemma good_sites_closedCube_bounds {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hΞ : IsPerturbedLattice d P p U) (k : ℕ)
    (h1 : ∀ u ∈ ProbabilityTheory.halfOpenUnitCube d,
      hitProb d P p 0 u (ProbabilityTheory.closedCube d k) = 1) :
    (∀ r : ℝ, 1 ≤ r →
      voidProbField d P p U (ProbabilityTheory.closedCube d k) ≤
        Real.exp (-generalVoidConst d * 1 * 1 / r ^ d) +
          (1 / r ^ d) * fieldAlpha d P p 1 ⊤ r) ∧
    (∃ c > 0, ∀ r : ℝ, 1 ≤ r →
      voidProbField d P p U (ProbabilityTheory.closedCube d k) ≤
        Real.exp (-c * 1 * 1 / r ^ d) + (1 / r ^ d) * fieldAlpha d P p 1 ⊤ r) := by
  have hGood : ∀ u ∈ ProbabilityTheory.halfOpenUnitCube d,
      ((1 : ℕ) : ℝ≥0∞) ≤
        {i : Fin d → ℤ | 1 ≤ hitProb d P p i u (ProbabilityTheory.closedCube d k)}.encard :=
    fun u hu ↦ by
      have h0 : (0 : Fin d → ℤ) ∈
          {i : Fin d → ℤ | 1 ≤ hitProb d P p i u (ProbabilityTheory.closedCube d k)} := by
        simpa only [mem_ofPred_eq] using (h1 u hu).ge
      exact_mod_cast (Set.encard_singleton (0 : Fin d → ℤ)).symm.le.trans
        (Set.encard_le_encard (Set.singleton_subset_iff.mpr h0))
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · simpa only [Nat.cast_one, mul_one] using voidProb_le_of_good_sites_const hΞ
      (ProbabilityTheory.measurableSet_closedCube d k) zero_lt_one hGood hr
  · obtain ⟨c, hc, h⟩ := voidProb_le_of_good_sites hΞ (ProbabilityTheory.isBounded_closedCube d k)
      (ProbabilityTheory.measurableSet_closedCube d k) zero_lt_one hGood
    exact ⟨c, hc, fun r hr ↦ by simpa only [Nat.cast_one, mul_one] using h r hr⟩

private lemma joint_growing_mixing_bounds {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hΞ : IsPerturbedLattice d P p U)
    {Cα a : ℝ} (hCα : 0 < Cα) (ha : 0 < a)
    (hExp : ∀ r : ℝ, 1 ≤ r → fieldAlpha d P p 1 ⊤ r ≤ Cα * Real.exp (-a * r))
    (hPoly : ∀ pExp : ℝ, 0 < pExp → ∃ Cp > 0,
      ∀ r : ℝ, 1 ≤ r → fieldAlpha d P p 1 ⊤ r ≤ Cp * r ^ (-pExp))
    (hFin : ∃ m : ℝ, ∀ r : ℝ, m < r → fieldAlpha d P p 1 ⊤ r = 0) :
    let K : Set (EuclideanSpace ℝ (Fin d)) := ProbabilityTheory.unitCube d
    (∀ (I : Finset (Fin d → ℤ)), I.Nonempty →
      let B := ⋃ k ∈ I, ProbabilityTheory.latticeCube d k
      ∀ r : ℝ, 1 ≤ r → voidProbField d P p U B ≤
        Real.exp (-cubeVoidConst d (P.map (p 0)) * (volume B).toReal / r ^ d) +
          ((volume B).toReal / r ^ d) * fieldAlpha d P p 1 ⊤ r) ∧
    (∀ t : ℝ, innerCubeThreshold d K ≤ t → ∀ r : ℝ, 1 ≤ r → voidProbField d P p U (t • K) ≤
      Real.exp (-growingSetVoidConst d K (P.map (p 0)) * t ^ d / r ^ d) +
        (volume K).toReal * (t ^ d / r ^ d) * fieldAlpha d P p 1 ⊤ r) ∧
    (∃ c₁ > 0, ∃ c₂ > 0, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      voidProbField d P p U (t • K) ≤ c₁ * Real.exp (-c₂ * t ^ ((d : ℝ) / ((d : ℝ) + 1)))) ∧
    (∀ pExp : ℝ, 0 < pExp →
      ((fun t : ℝ ↦ voidProbField d P p U (t • K)) =O[Filter.atTop]
        (fun t : ℝ ↦ t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ)))) ∧
      ∀ η : ℝ, η < pExp →
        (fun t : ℝ ↦ voidProbField d P p U (t • K)) =O[Filter.atTop] (fun t : ℝ ↦ t ^ (-η))) ∧
    (∃ cK > 0, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      voidProbField d P p U (t • K) ≤ Real.exp (-cK * t ^ d)) ∧
    (∃ c > 0, ∀ (I : Finset (Fin d → ℤ)), I.Nonempty →
      let B := ⋃ k ∈ I, ProbabilityTheory.latticeCube d k
      voidProbField d P p U B ≤ Real.exp (-c * (volume B).toReal)) := by
  have hKb := isBounded_unitCube d; have hKm := measurableSet_unitCube d
  have hKi := nonempty_interior_unitCube d
  refine ⟨fun I _ r hr ↦ voidProb_biUnion_latticeCube_le_of_marginal hΞ I hr,
    fun t ht r hr ↦ voidProb_smul_le_of_nonempty_interior_const hΞ hKb hKm hKi ht hr,
    voidProb_smul_le_of_exp_mixing hΞ hKb hKm hKi hCα ha hExp, fun pExp hpExp ↦ ?_,
    voidProb_smul_le_of_finite_range hΞ hKb hKm hKi hFin,
    voidProb_biUnion_latticeCube_le_of_finite_range hΞ hFin⟩
  obtain ⟨Cp, hCp, hPmix⟩ := hPoly pExp hpExp
  exact ⟨voidProb_smul_isBigO_of_poly_mixing hΞ hKb hKm hKi hCp hpExp hPmix,
    fun η hη ↦ voidProb_smul_isBigO_rpow_of_poly_mixing hΞ hKb hKm hKi hCp hpExp hPmix hη⟩

end SharedHelpers

/-! ### 2. Witness 1: Canonical Unperturbed Stationarized Lattice -/

section Witness1Stationarized

/-- The unperturbed stationarized lattice `p₀ = 0`, `U₀ = id` on `[0, 1)^d` satisfies
`IsStationarizedLattice`. -/
theorem isStationarizedLattice_canonical (d : ℕ) :
    IsStationarizedLattice d (volume.restrict (ProbabilityTheory.halfOpenUnitCube d))
      (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) id := by
  rw [isStationarizedLattice_iff]
  exact ⟨isProbabilityMeasure_volume_halfOpenUnitCube d, fun _ ↦ measurable_const,
    fun _ ↦ ae_of_all _ fun _ ↦ rfl, measurable_id, Measure.map_id⟩

/-- The unperturbed stationarized lattice `p₀ = 0`, `U₀ = id` on `[0, 1)^d` satisfies
`IsIndepPerturbedLattice`. -/
theorem isIndepPerturbedLattice_canonical (d : ℕ) :
    IsIndepPerturbedLattice d (volume.restrict (ProbabilityTheory.halfOpenUnitCube d))
      (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) id := by
  have hprob := isProbabilityMeasure_volume_halfOpenUnitCube d
  let p₀ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
  refine ⟨isPerturbedLattice_of_stationarized (isStationarizedLattice_canonical d), ?_⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  by_cases h0 : ∀ i ∈ S, (0 : EuclideanSpace ℝ (Fin d)) ∈ sets i
  · rw [show (⋂ i ∈ S, p₀ i ⁻¹' sets i) = univ from by
        ext; simp only [mem_iInter, mem_preimage, mem_univ, iff_true, p₀]; exact h0,
      measure_univ, Finset.prod_eq_one fun i hi ↦ by
        rw [show p₀ i ⁻¹' sets i = univ from by ext; simp [p₀, h0 i hi], measure_univ]]
  · push Not at h0; obtain ⟨i₀, hi₀S, hi₀⟩ := h0
    rw [show (⋂ i ∈ S, p₀ i ⁻¹' sets i) = ∅ from by
        ext; simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false, not_forall, p₀]
        exact ⟨i₀, hi₀S, hi₀⟩, measure_empty]
    exact (Finset.prod_eq_zero (f := fun i ↦
      (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) (p₀ i ⁻¹' sets i)) hi₀S (by
        rw [show p₀ i₀ ⁻¹' sets i₀ = ∅ from by ext; simp [p₀, hi₀], measure_empty])).symm

/-- All spatial `α`-mixing coefficients `fieldAlpha` of the unperturbed stationarized lattice
vanish for every `r > 0`. -/
theorem fieldAlpha_stationarized_eq_zero (d : ℕ) (r : ℝ) (hr : 0 < r) :
    fieldAlpha d (volume.restrict (ProbabilityTheory.halfOpenUnitCube d))
      (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) ⊤ ⊤ r = 0 := by
  have hprob := isProbabilityMeasure_volume_halfOpenUnitCube d
  exact fieldAlpha_eq_zero_of_iIndepFun (isIndepPerturbedLattice_canonical d).iIndepFun
    (fun _ ↦ measurable_const) hr

end Witness1Stationarized

/-! ### 3. Witness 2: Independently Perturbed Lattice with Uniform `[0, 1)^d` Displacements -/

section Witness2UniformProd

/-- Sample space `Ω = ℝ^d × (ℤ^d → ℝ^d)` carrying the shift `U` and displacement field `p`. -/
abbrev uniformProdSpace (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d))

/-- Canonical product probability measure `Unif([0, 1)^d) × Unif([0, 1)^d)^{ℤ^d}` on
`uniformProdSpace d`. -/
abbrev uniformProdMeasure (d : ℕ) : Measure (uniformProdSpace d) :=
  (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)).prod (Measure.infinitePi fun _ :
    Fin d → ℤ ↦ volume.restrict (ProbabilityTheory.halfOpenUnitCube d))

private lemma isProbabilityMeasure_uniformProdMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformProdMeasure d) := by
  have hμ := isProbabilityMeasure_volume_halfOpenUnitCube d
  have hν : ∀ _ : Fin d → ℤ, IsProbabilityMeasure
      (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) := fun _ ↦ hμ
  exact inferInstance

private lemma map_snd_uniformProd (d : ℕ) :
    (uniformProdMeasure d).map Prod.snd =
      Measure.infinitePi fun _ : Fin d → ℤ ↦
        volume.restrict (ProbabilityTheory.halfOpenUnitCube d) := by
  have hμ := isProbabilityMeasure_volume_halfOpenUnitCube d
  rw [uniformProdMeasure, Measure.map_snd_prod, measure_univ, one_smul]

private lemma map_coord_uniformProd (d : ℕ) (i : Fin d → ℤ) :
    (uniformProdMeasure d).map (fun ω : uniformProdSpace d ↦ ω.2 i) =
      volume.restrict (ProbabilityTheory.halfOpenUnitCube d) := by
  have hμ := isProbabilityMeasure_volume_halfOpenUnitCube d
  rw [show (fun ω : uniformProdSpace d ↦ ω.2 i) =
      (fun x : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) ↦ x i) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply i) measurable_snd, map_snd_uniformProd d]
  exact Measure.infinitePi_map_eval
    (fun _ : Fin d → ℤ ↦ volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) i

/-- The product-space model `(uniformProdMeasure d, fun i ω ↦ ω.2 i, Prod.fst)` is an
independently perturbed lattice in every dimension `d : ℕ`. -/
theorem isIndepPerturbedLattice_uniformProd (d : ℕ) :
    IsIndepPerturbedLattice d (uniformProdMeasure d) (fun i ω ↦ ω.2 i) Prod.fst := by
  have hμ := isProbabilityMeasure_volume_halfOpenUnitCube d
  have hP := isProbabilityMeasure_uniformProdMeasure d
  let p : (Fin d → ℤ) → uniformProdSpace d → EuclideanSpace ℝ (Fin d) := fun i ω ↦ ω.2 i
  have hp_meas : ∀ i, Measurable (p i) := fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hp_indep : iIndepFun p (uniformProdMeasure d) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hp_meas,
      show (fun ω i ↦ p i ω) = (Prod.snd : uniformProdSpace d → _) from rfl, map_snd_uniformProd d]
    congrm Measure.infinitePi fun i ↦ ?_; exact (map_coord_uniformProd d i).symm
  exact isIndepPerturbedLattice_of_iIndepFun_identDistrib hp_meas hp_indep
    (fun i ↦ ⟨(hp_meas i).aemeasurable, (hp_meas 0).aemeasurable,
      (map_coord_uniformProd d i).trans (map_coord_uniformProd d 0).symm⟩)
    measurable_fst (by rw [uniformProdMeasure, Measure.map_fst_prod, measure_univ, one_smul])
    (indepFun_prod (μ := volume.restrict (ProbabilityTheory.halfOpenUnitCube d))
      (ν := Measure.infinitePi fun _ : Fin d → ℤ ↦
        volume.restrict (ProbabilityTheory.halfOpenUnitCube d))
      measurable_id measurable_id).symm

/-- All spatial `α`-mixing coefficients `fieldAlpha` of `uniformProdMeasure d` vanish for
`r > 0`. -/
theorem fieldAlpha_uniformProd_eq_zero (d : ℕ) (r : ℝ) (hr : 0 < r) :
    fieldAlpha d (uniformProdMeasure d) (fun i ω ↦ ω.2 i) ⊤ ⊤ r = 0 := by
  have hP := isProbabilityMeasure_uniformProdMeasure d
  exact fieldAlpha_eq_zero_of_iIndepFun (isIndepPerturbedLattice_uniformProd d).iIndepFun
    (fun i ↦ (measurable_pi_apply i).comp measurable_snd) hr

/-- Marginal law of `p 0` under `uniformProdMeasure d` expressed via `volume.withDensity`. -/
theorem map_eval_uniformProd (d : ℕ) :
    (uniformProdMeasure d).map (fun ω : uniformProdSpace d ↦ ω.2 0) =
      volume.withDensity ((ProbabilityTheory.halfOpenUnitCube d).indicator 1) := by
  rw [map_coord_uniformProd d 0,
    withDensity_indicator (ProbabilityTheory.measurableSet_halfOpenUnitCube d), withDensity_one]

/-- The marginal displacement `p 0` under `uniformProdMeasure d` admits a probability density
function `MeasureTheory.HasPDF` with respect to `volume`. -/
theorem hasPDF_uniformProd (d : ℕ) :
    MeasureTheory.HasPDF (fun ω : uniformProdSpace d ↦ ω.2 0) (uniformProdMeasure d) volume :=
  hasPDF_of_map_eq_withDensity ((measurable_pi_apply 0).comp measurable_snd).aemeasurable
    ((ProbabilityTheory.halfOpenUnitCube d).indicator 1)
    (measurable_const.indicator
      (ProbabilityTheory.measurableSet_halfOpenUnitCube d)).aemeasurable
    (map_eval_uniformProd d)

/-- Exact value `periodizedDensityEssInf (pdf (p 0) P volume) = 1` for `uniformProdMeasure d`. -/
theorem periodizedDensityEssInf_uniformProd_eq_one (d : ℕ) :
    periodizedDensityEssInf
      (MeasureTheory.pdf (fun ω : uniformProdSpace d ↦ ω.2 0)
        (uniformProdMeasure d) volume) = 1 := by
  have hP := isProbabilityMeasure_uniformProdMeasure d
  let p : (Fin d → ℤ) → uniformProdSpace d → EuclideanSpace ℝ (Fin d) := fun i ω ↦ ω.2 i
  have hpdf : MeasureTheory.HasPDF (p 0) (uniformProdMeasure d) volume := hasPDF_uniformProd d
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := (ProbabilityTheory.halfOpenUnitCube d).indicator 1
  have hae_eq := (pdf.eq_of_map_eq_withDensity f (measurable_const.indicator
    (ProbabilityTheory.measurableSet_halfOpenUnitCube d)).aemeasurable).mp (map_eval_uniformProd d)
  have hle1 := essInf_periodizedDensity_le_one
    (MeasureTheory.measurable_pdf (p 0) (uniformProdMeasure d) volume).aemeasurable
    (MeasureTheory.map_eq_withDensity_pdf (p 0) (uniformProdMeasure d) volume)
  have hge1 : 1 ≤ essInf (periodizedDensity (MeasureTheory.pdf (p 0) (uniformProdMeasure d) volume))
      (volume.restrict (ProbabilityTheory.halfOpenUnitCube d)) := by
    refine le_essInf_of_ae_le _ ?_
    filter_upwards [ae_restrict_of_ae hae_eq,
      ae_restrict_mem (ProbabilityTheory.measurableSet_halfOpenUnitCube d)] with x hx_pdf hx_cube
    have hx_ind : f x = 1 := indicator_of_mem hx_cube (fun _ ↦ (1 : ℝ≥0∞))
    have h0_le :
        MeasureTheory.pdf (p 0) (uniformProdMeasure d) volume (x - TauCeti.latticePoint 0) ≤
          periodizedDensity (MeasureTheory.pdf (p 0) (uniformProdMeasure d) volume) x := by
      rw [periodizedDensity_def]
      exact le_tsum (fun i ↦ MeasureTheory.pdf (p 0) (uniformProdMeasure d) volume
        (x - TauCeti.latticePoint i)) (0 : Fin d → ℤ)
    rw [latticePoint_zero, sub_zero, hx_pdf, hx_ind] at h0_le; exact h0_le
  rw [periodizedDensityEssInf_def, le_antisymm hle1 hge1, ENNReal.toReal_one]

/-- Lower bound `1 ≤ periodizedDensityEssInf (pdf (p 0) P volume)` for `uniformProdMeasure d`. -/
theorem one_le_periodizedDensityEssInf_uniformProd (d : ℕ) :
    1 ≤ periodizedDensityEssInf
      (MeasureTheory.pdf (fun ω : uniformProdSpace d ↦ ω.2 0)
        (uniformProdMeasure d) volume) :=
  (periodizedDensityEssInf_uniformProd_eq_one d).ge

private lemma map_eval_uniformProd_realIndicator (d : ℕ) :
    (uniformProdMeasure d).map (fun ω : uniformProdSpace d ↦ ω.2 0) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        ((ProbabilityTheory.unitCube d).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  rw [map_eval_uniformProd d]; refine withDensity_congr_ae ?_
  have hsdiff :
      volume (ProbabilityTheory.unitCube d \ ProbabilityTheory.halfOpenUnitCube d) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (ProbabilityTheory.volume_closedCube_sdiff_halfOpenCube d 1)
    rw [Set.mem_sdiff, ProbabilityTheory.mem_unitCube, ProbabilityTheory.mem_halfOpenUnitCube] at hx
    rw [Set.mem_sdiff, ProbabilityTheory.mem_closedCube, ProbabilityTheory.mem_halfOpenCube]
    exact ⟨fun m ↦ ⟨by linarith [(hx.1 m).1], by norm_num; exact (hx.1 m).2⟩, fun h ↦ hx.2 fun m ↦
      ⟨(hx.1 m).1, by simpa using (h m).2⟩⟩
  have hae_not : ∀ᵐ x ∂volume,
      x ∉ ProbabilityTheory.unitCube d \ ProbabilityTheory.halfOpenUnitCube d :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hsdiff)
  filter_upwards [hae_not] with x hx
  by_cases hx_half : x ∈ ProbabilityTheory.halfOpenUnitCube d
  · simp [hx_half, ProbabilityTheory.halfOpenUnitCube_subset_unitCube d hx_half]
  · simp [hx_half, show x ∉ ProbabilityTheory.unitCube d from fun hu ↦ hx ⟨hu, hx_half⟩]

private lemma ae_mem_halfOpenUnitCube_coord (d : ℕ) (k : Fin d → ℤ) :
    ∀ᵐ ω ∂(uniformProdMeasure d), ω.2 k ∈ ProbabilityTheory.halfOpenUnitCube d := by
  have hmeas : Measurable (fun ω : uniformProdSpace d ↦ ω.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  refine ae_iff.mpr ?_
  change (uniformProdMeasure d)
    ((fun ω : uniformProdSpace d ↦ ω.2 k) ⁻¹' (ProbabilityTheory.halfOpenUnitCube d)ᶜ) = 0
  rw [← Measure.map_apply hmeas (ProbabilityTheory.measurableSet_halfOpenUnitCube d).compl,
    map_coord_uniformProd d k,
    Measure.restrict_apply (ProbabilityTheory.measurableSet_halfOpenUnitCube d).compl,
    compl_inter_self, measure_empty]

private lemma hitProb_closedCube_eq_one_of_uniformProd (d : ℕ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ ProbabilityTheory.halfOpenUnitCube d) :
    hitProb d (uniformProdMeasure d) (fun i ω ↦ ω.2 i) 0 u (ProbabilityTheory.closedCube d 2) =
      1 := by
  have hP := isProbabilityMeasure_uniformProdMeasure d
  rw [hitProb_def]; rw [ProbabilityTheory.mem_halfOpenUnitCube] at hu
  have hae_mem : ∀ᵐ ω ∂(uniformProdMeasure d),
      TauCeti.latticePoint 0 + (fun i ω ↦ ω.2 i) 0 ω + u ∈ ProbabilityTheory.closedCube d 2 := by
    filter_upwards [ae_mem_halfOpenUnitCube_coord d 0] with ω hω
    rw [ProbabilityTheory.mem_halfOpenUnitCube] at hω; rw [ProbabilityTheory.mem_closedCube]
    intro m; simp only [latticePoint_zero, zero_add, PiLp.add_apply]
    have h1 := hω m; have h2 := hu m; constructor <;> norm_num <;> linarith
  exact measureReal_eq_one_of_ae_mem ((ProbabilityTheory.measurableSet_closedCube d 2).preimage
    ((measurable_const.add ((measurable_pi_apply 0).comp measurable_snd)).add measurable_const))
    hae_mem

/-- Joint intended-domain witness for all independent and mixing void-probability theorems:
in every dimension `d : ℕ`, `uniformProdMeasure d` with displacement field `p i ω = ω.2 i`,
shift `U ω = ω.1`, and observation window `K = ProbabilityTheory.unitCube d` jointly satisfies
Theorem 1, Proposition 1, Theorem 2, Corollary 1 (exponential and polynomial mixing), Remark 1,
Proposition 2, Corollary 2 (`HasPDF` and `withDensity`), and Remark 2, yielding explicit
exponential-in-volume decay `voidProbField d P p U B ≤ exp (-|B|)` (and `< 1` on `t • K` for
`1 ≤ d`, `t > 0`). -/
theorem exists_joint_witness_indep_mixing (d : ℕ) :
    let P := uniformProdMeasure d
    let p : (Fin d → ℤ) → uniformProdSpace d → EuclideanSpace ℝ (Fin d) := fun i ω ↦ ω.2 i
    let U : uniformProdSpace d → EuclideanSpace ℝ (Fin d) := Prod.fst
    let K : Set (EuclideanSpace ℝ (Fin d)) := ProbabilityTheory.unitCube d
    let f : EuclideanSpace ℝ (Fin d) → ℝ := K.indicator (fun _ ↦ (1 : ℝ))
    IsIndepPerturbedLattice d P p U ∧
      (Bornology.IsBounded K ∧ MeasurableSet K ∧ (interior K).Nonempty) ∧
      (∀ r : ℝ, 1 ≤ r →
        voidProbField d P p U (ProbabilityTheory.closedCube d 2) ≤
          Real.exp (-generalVoidConst d * 1 * 1 / r ^ d) +
            (1 / r ^ d) * fieldAlpha d P p 1 ⊤ r) ∧
      (∃ c > 0, ∀ r : ℝ, 1 ≤ r →
        voidProbField d P p U (ProbabilityTheory.closedCube d 2) ≤
          Real.exp (-c * 1 * 1 / r ^ d) + (1 / r ^ d) * fieldAlpha d P p 1 ⊤ r) ∧
      (∀ (I : Finset (Fin d → ℤ)), I.Nonempty →
        let B := ⋃ k ∈ I, ProbabilityTheory.latticeCube d k
        ∀ r : ℝ, 1 ≤ r →
          voidProbField d P p U B ≤
            Real.exp (-cubeVoidConst d (P.map (p 0)) * (volume B).toReal / r ^ d) +
              ((volume B).toReal / r ^ d) * fieldAlpha d P p 1 ⊤ r) ∧
      (∀ t : ℝ, innerCubeThreshold d K ≤ t → ∀ r : ℝ, 1 ≤ r →
        voidProbField d P p U (t • K) ≤
          Real.exp (-growingSetVoidConst d K (P.map (p 0)) * t ^ d / r ^ d) +
            (volume K).toReal * (t ^ d / r ^ d) * fieldAlpha d P p 1 ⊤ r) ∧
      (∃ c₁ > 0, ∃ c₂ > 0, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
        voidProbField d P p U (t • K) ≤
          c₁ * Real.exp (-c₂ * t ^ ((d : ℝ) / ((d : ℝ) + 1)))) ∧
      (∀ pExp : ℝ, 0 < pExp →
        ((fun t : ℝ ↦ voidProbField d P p U (t • K)) =O[Filter.atTop]
          (fun t : ℝ ↦ t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ)))) ∧
        ∀ η : ℝ, η < pExp →
          (fun t : ℝ ↦ voidProbField d P p U (t • K)) =O[Filter.atTop] (fun t : ℝ ↦ t ^ (-η))) ∧
      (∃ cK > 0, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
        voidProbField d P p U (t • K) ≤ Real.exp (-cK * t ^ d)) ∧
      (∃ c > 0, ∀ (I : Finset (Fin d → ℤ)), I.Nonempty →
        let B := ⋃ k ∈ I, ProbabilityTheory.latticeCube d k
        voidProbField d P p U B ≤ Real.exp (-c * (volume B).toReal)) ∧
      (∀ t : ℝ, 0 < t →
        voidProbField d P p U (t • K) =
          ∫ u in ProbabilityTheory.halfOpenUnitCube d,
            ∏' i : Fin d → ℤ, (1 - hitProb d P p i u (t • K)) ∂volume) ∧
      (∀ t : ℝ, 0 < t →
        voidProbField d P p U (t • K) ≤
          ∫ u in ProbabilityTheory.halfOpenUnitCube d,
            Real.exp (-∑' i : Fin d → ℤ, hitProb d P p i u (t • K)) ∂volume) ∧
      (MeasureTheory.HasPDF (p 0) P volume ∧
        1 ≤ periodizedDensityEssInf (MeasureTheory.pdf (p 0) P volume) ∧
        ∀ t : ℝ, 0 < t →
          voidProbField d P p U (t • K) ≤
            Real.exp (-periodizedDensityEssInf (MeasureTheory.pdf (p 0) P volume) *
              (volume (t • K)).toReal)) ∧
      (Measurable f ∧ (∀ x, 0 ≤ f x) ∧
        P.map (p 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
        ContinuousOn f K ∧ (∀ x ∈ K, 0 < f x) ∧
        ∀ t : ℝ, 0 < t →
          voidProbField d P p U (t • K) ≤
            Real.exp (-periodizedDensityEssInf (fun x ↦ ENNReal.ofReal (f x)) *
              (volume (t • K)).toReal)) ∧
      (∀ {B : Set (EuclideanSpace ℝ (Fin d))},
        Bornology.IsBounded B → MeasurableSet B →
          voidProbField d P p U B ≤ Real.exp (-(volume B).toReal)) ∧
      (∀ t : ℝ, 0 ≤ t → voidProbField d P p U (t • K) ≤ Real.exp (-t ^ d)) ∧
      (1 ≤ d → ∀ t : ℝ, 0 < t → voidProbField d P p U (t • K) < 1) := by
  intro P p U K f
  have hP := isProbabilityMeasure_uniformProdMeasure d
  have hIndep := isIndepPerturbedLattice_uniformProd d
  have hΞ := hIndep.isPerturbedLattice; have hKm := measurableSet_unitCube d
  obtain ⟨hThm1Const, hThm1⟩ :=
    good_sites_closedCube_bounds hΞ 2 (fun _ hu ↦ hitProb_closedCube_eq_one_of_uniformProd d hu)
  have hα0 : ∀ r : ℝ, 0 < r → fieldAlpha d P p 1 ⊤ r = 0 := fun r hr ↦
    le_antisymm ((fieldAlpha_mono_left P p le_top le_top r).trans_eq
      (fieldAlpha_uniformProd_eq_zero d r hr)) (fieldAlpha_nonneg d P p 1 ⊤ r)
  obtain ⟨hProp1, hThm2, hCor1Exp, hCor1Poly, hRem1Grow, hRem1Cube⟩ :=
    joint_growing_mixing_bounds hΞ zero_lt_one zero_lt_one
      (fun r hr ↦ by rw [hα0 r (by linarith)]; positivity)
      (fun pExp _ ↦ ⟨1, zero_lt_one, fun r hr ↦ by rw [hα0 r (by linarith)]; positivity⟩) ⟨0, hα0⟩
  have hPDF : MeasureTheory.HasPDF (p 0) P volume := hasPDF_uniformProd d
  have hEss : 1 ≤ periodizedDensityEssInf (MeasureTheory.pdf (p 0) P volume) :=
    one_le_periodizedDensityEssInf_uniformProd d
  have hf_meas : Measurable f := measurable_const.indicator hKm
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_map : P.map (p 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
    map_eval_uniformProd_realIndicator d
  have hf_ge : ∀ x ∈ ProbabilityTheory.halfOpenUnitCube d, (1 : ℝ) ≤ f x := fun x hx ↦ by
    change (1 : ℝ) ≤ K.indicator (fun _ ↦ (1 : ℝ)) x
    rw [indicator_of_mem (ProbabilityTheory.halfOpenUnitCube_subset_unitCube d hx)]
  have hf_ess : 0 < periodizedDensityEssInf (fun x ↦ ENNReal.ofReal (f x)) := lt_of_lt_of_le
    zero_lt_one (le_periodizedDensityEssInf_of_ge_on_unitCube hf_meas hf_map zero_le_one hf_ge)
  have hRem2 : ∀ {B : Set (EuclideanSpace ℝ (Fin d))},
      Bornology.IsBounded B → MeasurableSet B →
        voidProbField d P p U B ≤ Real.exp (-(volume B).toReal) := fun hBb hBm ↦ by
    simpa using voidProb_le_exp_neg_mul_volume_of_density_ge_on_unitCube hIndep hf_meas hf_nonneg
      hf_map zero_lt_one hf_ge hBb hBm
  have hSmulBound : ∀ t : ℝ, 0 ≤ t → voidProbField d P p U (t • K) ≤ Real.exp (-t ^ d) :=
    fun t ht ↦ (hRem2 (isBounded_smul_unitCube d t)
      (measurableSet_smul_unitCube d ht)).trans_eq (by rw [volume_smul_unitCube d ht])
  have hKb_t := isBounded_smul_unitCube d; have hKm_t := @measurableSet_smul_unitCube d
  exact ⟨hIndep, ⟨isBounded_unitCube d, hKm, nonempty_interior_unitCube d⟩, hThm1Const, hThm1,
    hProp1, hThm2, hCor1Exp, hCor1Poly, hRem1Grow, hRem1Cube,
    fun t ht ↦ voidProb_eq_integral_tprod_of_indep hIndep (hKb_t t) (hKm_t ht.le),
    fun t ht ↦ voidProb_le_integral_exp_neg_tsum_of_indep hIndep (hKb_t t) (hKm_t ht.le),
    ⟨hPDF, hEss, fun t ht ↦
      voidProb_le_exp_neg_mul_volume_of_hasPDF hIndep (by linarith) (hKb_t t) (hKm_t ht.le)⟩,
    ⟨hf_meas, hf_nonneg, hf_map,
      continuousOn_const.congr fun _ hx ↦ indicator_of_mem hx (fun _ ↦ (1 : ℝ)),
      fun x hx ↦ by
        change 0 < K.indicator (fun _ ↦ (1 : ℝ)) x; rw [indicator_of_mem hx]; exact zero_lt_one,
      fun t ht ↦ voidProb_le_exp_neg_mul_volume_of_density hIndep hf_meas hf_nonneg hf_map hf_ess
        (hKb_t t) (hKm_t ht.le)⟩,
    hRem2, hSmulBound, fun _ t ht ↦
      (hSmulBound t ht.le).trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos ht d)))⟩

end Witness2UniformProd

/-! ### 4. Witness 3: Dependent 1-Step Moving-Average Perturbed Lattice -/

section Witness3MovingAvg

/-- All-ones lattice shift vector `(1, ..., 1) ∈ ℤ^d`. -/
def eVec (d : ℕ) : Fin d → ℤ := fun _ ↦ 1

/-- Defining equation for `eVec`. -/
theorem eVec_def (d : ℕ) : eVec d = fun _ ↦ 1 := (rfl)

/-- Coordinate evaluation of `eVec d`. -/
@[simp, grind =]
theorem eVec_apply (d : ℕ) (m : Fin d) : eVec d m = 1 := (rfl)

/-- Dependent 1-step moving-average displacement field `p_i(ω) = Z_i(ω) + Z_{i + e}(ω)` on
`uniformProdSpace d`. -/
def movingAvgDisp (d : ℕ) (i : Fin d → ℤ) (ω : uniformProdSpace d) : EuclideanSpace ℝ (Fin d) :=
  ω.2 i + ω.2 (i + eVec d)

/-- Defining equation for `movingAvgDisp`. -/
theorem movingAvgDisp_def (d : ℕ) (i : Fin d → ℤ) (ω : uniformProdSpace d) :
    movingAvgDisp d i ω = ω.2 i + ω.2 (i + eVec d) := (rfl)

/-- Evaluation of `movingAvgDisp`. -/
@[simp, grind =]
theorem movingAvgDisp_apply (d : ℕ) (i : Fin d → ℤ) (ω : uniformProdSpace d) :
    movingAvgDisp d i ω = ω.2 i + ω.2 (i + eVec d) := (rfl)

private def movingAvgMap (d : ℕ) :
    ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) → ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :=
  fun z i ↦ z i + z (i + eVec d)

private lemma measurable_movingAvgMap (d : ℕ) : Measurable (movingAvgMap d) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add (measurable_pi_apply (i + eVec d))

/-- The 1-step moving-average displacement field `movingAvgDisp d` is strictly stationary under
`uniformProdMeasure d`. -/
theorem isStationaryField_movingAvg (d : ℕ) :
    IsStationaryField d (uniformProdMeasure d) (movingAvgDisp d) := by
  have hstatZ := (isIndepPerturbedLattice_uniformProd d).isPerturbedLattice.isStationaryField
  rw [isStationaryField_iff]
  refine ⟨fun i ↦ ((measurable_pi_apply i).comp measurable_snd).add
    ((measurable_pi_apply (i + eVec d)).comp measurable_snd), fun j ↦ ?_⟩
  rw [show (fun ω (i : Fin d → ℤ) ↦ movingAvgDisp d (i + j) ω) =
        movingAvgMap d ∘ (fun ω (i : Fin d → ℤ) ↦ ω.2 (i + j)) from by
      ext ω i m; simp [movingAvgMap, add_right_comm],
    show (fun ω (i : Fin d → ℤ) ↦ movingAvgDisp d i ω) =
        movingAvgMap d ∘ (fun ω (i : Fin d → ℤ) ↦ ω.2 i) from by ext ω i m; simp [movingAvgMap]]
  exact (hstatZ.identDistrib_add j).comp (measurable_movingAvgMap d)

/-- `(uniformProdMeasure d, movingAvgDisp d, Prod.fst)` defines a stationary perturbed lattice in
every dimension `d : ℕ`. -/
theorem isPerturbedLattice_movingAvg (d : ℕ) :
    IsPerturbedLattice d (uniformProdMeasure d) (movingAvgDisp d) Prod.fst := by
  have hΞZ := (isIndepPerturbedLattice_uniformProd d).isPerturbedLattice
  rw [isPerturbedLattice_iff]
  refine ⟨hΞZ.isProbabilityMeasure, isStationaryField_movingAvg d, measurable_fst,
    hΞZ.map_shift, ?_⟩
  rw [show (fun ω (i : Fin d → ℤ) ↦ movingAvgDisp d i ω) =
    movingAvgMap d ∘ (fun ω (i : Fin d → ℤ) ↦ ω.2 i) from by ext ω i m; simp [movingAvgMap]]
  exact hΞZ.indepFun.comp (measurable_movingAvgMap d) measurable_id

private lemma norm_latticePoint_eVec (d : ℕ) :
    ‖TauCeti.latticePoint (eVec d)‖ = Real.sqrt (d : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp [TauCeti.latticePoint_apply, eVec_apply]

/-- Finite-range (`m`-dependent) mixing of `movingAvgDisp d`: `fieldAlpha d P pDep 1 ⊤ r = 0` for
all `r > Real.sqrt d`. -/
theorem fieldAlpha_movingAvg_eq_zero_of_gt (d : ℕ) (r : ℝ) (hr : Real.sqrt (d : ℝ) < r) :
    fieldAlpha d (uniformProdMeasure d) (movingAvgDisp d) 1 ⊤ r = 0 := by
  have hP := isProbabilityMeasure_uniformProdMeasure d
  let Z : (Fin d → ℤ) → uniformProdSpace d → EuclideanSpace ℝ (Fin d) := fun i ω ↦ ω.2 i
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hZ_indep := (isIndepPerturbedLattice_uniformProd d).iIndepFun
  have hsub_sigma : ∀ C : Set (Fin d → ℤ),
      fieldSubSigma (movingAvgDisp d) C ≤ fieldSubSigma Z (C ∪ (fun i ↦ i + eVec d) '' C) :=
    fun C ↦ by
      rw [fieldSubSigma_def]
      exact iSup₂_le fun i hi ↦ Measurable.comap_le
        ((measurable_fieldSubSigma_of_mem Z (Or.inl hi)).add
          (measurable_fieldSubSigma_of_mem Z (Or.inr ⟨i, hi, rfl⟩)))
  refine le_antisymm ?_ (fieldAlpha_nonneg d _ (movingAvgDisp d) 1 ⊤ r)
  rw [fieldAlpha_def]
  have hdisj0 : Disjoint (∅ ∪ (fun i ↦ i + eVec d) '' (∅ : Set (Fin d → ℤ)))
      (∅ ∪ (fun i ↦ i + eVec d) '' (∅ : Set (Fin d → ℤ))) := by simp
  refine csSup_le ⟨0, ∅, ∅, by simp, by simp, by simp [ofReal_le_latticeSetEDist_iff],
    (ProbabilityTheory.alphaMixing_eq_zero_iff_indep.mpr (indep_of_indep_of_le
      (indep_fieldSubSigma_of_iIndepFun hZ_indep hZ_meas hdisj0)
      (hsub_sigma ∅) (hsub_sigma ∅))).symm⟩ ?_
  rintro x ⟨A, B, _, _, hrAB, rfl⟩
  have hdisj : Disjoint (A ∪ (fun i ↦ i + eVec d) '' A) (B ∪ (fun j ↦ j + eVec d) '' B) := by
    rw [Set.disjoint_left]; intro k hkA hkB
    have hlt : ∀ i ∈ A, ∀ j ∈ B,
        Real.sqrt (d : ℝ) < dist (TauCeti.latticePoint i) (TauCeti.latticePoint j) :=
      fun i hiA j hiB ↦ hr.trans_le (ofReal_le_latticeSetEDist_iff.mp hrAB i hiA j hiB)
    rcases hkA with hkA | ⟨i, hiA, hi_eq⟩ <;> rcases hkB with hkB | ⟨j, hiB, hj_eq⟩
    · exact absurd (by simpa using hlt k hkA k hkB) (not_lt_of_ge (Real.sqrt_nonneg (d : ℝ)))
    · have h := hlt k hkA j hiB
      rw [← hj_eq, dist_eq_norm, latticePoint_add, add_sub_cancel_left, norm_latticePoint_eVec] at h
      linarith
    · have h := hlt i hiA k hkB
      rw [← hi_eq, dist_comm, dist_eq_norm, latticePoint_add, add_sub_cancel_left,
        norm_latticePoint_eVec] at h
      linarith
    · obtain rfl : i = j := add_right_cancel (hi_eq.trans hj_eq.symm)
      exact absurd (by simpa using hlt i hiA i hiB) (not_lt_of_ge (Real.sqrt_nonneg (d : ℝ)))
  exact (ProbabilityTheory.alphaMixing_eq_zero_iff_indep.mpr (indep_of_indep_of_le
    (indep_fieldSubSigma_of_iIndepFun hZ_indep hZ_meas hdisj)
    (hsub_sigma A) (hsub_sigma B))).le

private lemma map_coordEntry_uniformProd (d : ℕ) (m₀ : Fin d) (k : Fin d → ℤ) :
    (uniformProdMeasure d).map (fun ω : uniformProdSpace d ↦ ω.2 k m₀) =
      volume.restrict (Set.Ico (0 : ℝ) 1) := by
  let π₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x m₀
  have hπ₀ : Measurable π₀ := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m₀).measurable
  rw [show (fun ω : uniformProdSpace d ↦ ω.2 k m₀) = π₀ ∘ (fun ω : uniformProdSpace d ↦ ω.2 k)
    from rfl, ← Measure.map_map hπ₀ ((measurable_pi_apply k).comp measurable_snd),
    map_coord_uniformProd d k]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hπ₀ hA, Measure.restrict_apply (hπ₀ hA), Measure.restrict_apply hA]
  let S : Set (Fin d → ℝ) :=
    Set.univ.pi (fun m : Fin d ↦ if m = m₀ then A ∩ Set.Ico (0 : ℝ) 1 else Set.Ico (0 : ℝ) 1)
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun m ↦ by split_ifs <;> simp [hA, measurableSet_Ico]
  have hpre : (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹' S =
      π₀ ⁻¹' A ∩ ProbabilityTheory.halfOpenUnitCube d := by
    ext x
    simp only [S, mem_preimage, mem_univ_pi, mem_inter_iff, π₀,
      ProbabilityTheory.mem_halfOpenUnitCube]
    refine ⟨fun hx ↦ ⟨?_, fun m ↦ ?_⟩, fun ⟨hxA, hxQ⟩ m ↦ ?_⟩
    · have hm₀ := hx m₀; simp only [↓reduceIte, mem_inter_iff] at hm₀; exact hm₀.1
    · have hm := hx m; split_ifs at hm with h <;> [exact hm.2; exact hm]
    · split_ifs with h <;> [exact h ▸ ⟨hxA, hxQ m₀⟩; exact hxQ m]
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hS_meas.nullMeasurableSet,
    volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
  simp only [↓reduceIte]
  rw [Finset.prod_eq_one fun m hm ↦ by
    split_ifs with h <;> [exact absurd h (Finset.ne_of_mem_erase hm); simp [Real.volume_Ico]],
    mul_one]

private lemma restrict_Ico_eq_restrict_Ioc_real (a b : ℝ) :
    (volume : Measure ℝ).restrict (Set.Ico a b) = volume.restrict (Set.Ioc a b) := by
  refine Measure.restrict_congr_set ?_
  have hae : ∀ᵐ (x : ℝ) ∂volume, x ≠ a ∧ x ≠ b := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (Real.volume_singleton (a := a)) (Real.volume_singleton (a := b)))
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (by_contra fun hxb ↦ hx ⟨hxa, hxb⟩)
  filter_upwards [hae] with x ⟨hxa, hxb⟩
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 hxa.symm, h2.le⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.le, lt_of_le_of_ne h2 hxb⟩⟩

private lemma measurable_coordEntry (d : ℕ) (m₀ : Fin d) (k : Fin d → ℤ) :
    Measurable (fun ω : uniformProdSpace d ↦ ω.2 k m₀) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m₀).measurable.comp
    ((measurable_pi_apply k).comp measurable_snd)

private lemma integrable_pow_coordEntry_uniformProd (d : ℕ) (m₀ : Fin d) (k : Fin d → ℤ) (n : ℕ) :
    Integrable (fun ω : uniformProdSpace d ↦ (ω.2 k m₀) ^ n) (uniformProdMeasure d) := by
  have hint_map : Integrable (fun x : ℝ ↦ x ^ n)
      ((uniformProdMeasure d).map (fun ω : uniformProdSpace d ↦ ω.2 k m₀)) := by
    rw [map_coordEntry_uniformProd d m₀ k, restrict_Ico_eq_restrict_Ioc_real 0 1]
    exact ((continuous_pow n).intervalIntegrable 0 1).1
  exact (integrable_map_measure hint_map.aestronglyMeasurable
    (measurable_coordEntry d m₀ k).aemeasurable).mp hint_map

private lemma integral_pow_coordEntry_uniformProd (d : ℕ) (m₀ : Fin d) (k : Fin d → ℤ) (n : ℕ) :
    ∫ ω : uniformProdSpace d, (ω.2 k m₀) ^ n ∂(uniformProdMeasure d) = 1 / ((n : ℝ) + 1) := by
  rw [← integral_map (φ := fun ω : uniformProdSpace d ↦ ω.2 k m₀) (f := fun x : ℝ ↦ x ^ n)
      (measurable_coordEntry d m₀ k).aemeasurable (continuous_pow n).aestronglyMeasurable,
    map_coordEntry_uniformProd d m₀ k, restrict_Ico_eq_restrict_Ioc_real 0 1,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp [integral_pow]

/-- For `0 < d`, `movingAvgDisp d` is NOT an independently perturbed lattice because adjacent
displacements `p_0` and `p_e` share a uniform summand (`Cov(p_{0,0}, p_{e,0}) = 1/12 ≠ 0`). -/
theorem not_isIndepPerturbedLattice_movingAvg {d : ℕ} (hd : 0 < d) :
    ¬ IsIndepPerturbedLattice d (uniformProdMeasure d) (movingAvgDisp d) Prod.fst := by
  intro hIndep
  let m₀ : Fin d := ⟨0, hd⟩; let π₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x m₀
  have hπ₀ : Measurable π₀ := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m₀).measurable
  let Y : (Fin d → ℤ) → uniformProdSpace d → ℝ := fun k ω ↦ ω.2 k m₀
  have hY_meas : ∀ k, Measurable (Y k) := measurable_coordEntry d m₀
  have hY_indep : iIndepFun Y (uniformProdMeasure d) :=
    (isIndepPerturbedLattice_uniformProd d).iIndepFun.comp (fun _ ↦ π₀) (fun _ ↦ hπ₀)
  have hY_int : ∀ k, Integrable (Y k) (uniformProdMeasure d) := fun k ↦ by
    simpa [Y] using integrable_pow_coordEntry_uniformProd d m₀ k 1
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂(uniformProdMeasure d) = 1 / 2 := fun k ↦ by
    simpa [Y] using (integral_pow_coordEntry_uniformProd d m₀ k 1).trans (by norm_num)
  let e : Fin d → ℤ := eVec d
  have h0e : (0 : Fin d → ℤ) ≠ e := fun h ↦ by simpa [e] using congrFun h m₀
  have h02e : (0 : Fin d → ℤ) ≠ e + e := fun h ↦ by simpa [e] using congrFun h m₀
  have he2e : e ≠ e + e := fun h ↦ by simpa [e] using congrFun h m₀
  have hind_p : IndepFun (fun ω ↦ movingAvgDisp d 0 ω m₀) (fun ω ↦ movingAvgDisp d e ω m₀)
      (uniformProdMeasure d) := (hIndep.iIndepFun.indepFun h0e).comp hπ₀ hπ₀
  have hint_sq : Integrable (fun ω ↦ (Y e ω) ^ 2) (uniformProdMeasure d) :=
    integrable_pow_coordEntry_uniformProd d m₀ e 2
  have hint_prod : ∀ {i j : Fin d → ℤ}, i ≠ j →
      Integrable (fun ω ↦ Y i ω * Y j ω) (uniformProdMeasure d) := fun hij ↦
    (hY_indep.indepFun hij).integrable_mul (hY_int _) (hY_int _)
  have hint_mul_eq : ∀ {i j : Fin d → ℤ}, i ≠ j →
      ∫ ω, Y i ω * Y j ω ∂(uniformProdMeasure d) = 1 / 4 := fun {i j} hij ↦ by
    rw [(hY_indep.indepFun hij).integral_fun_mul_eq_mul_integral
      (hY_int i).aestronglyMeasurable (hY_int j).aestronglyMeasurable]
    change (∫ ω, Y i ω ∂(uniformProdMeasure d)) * (∫ ω, Y j ω ∂(uniformProdMeasure d)) = 1 / 4
    rw [hY_mean i, hY_mean j]; norm_num
  have hLHS : ∫ ω, movingAvgDisp d 0 ω m₀ * movingAvgDisp d e ω m₀ ∂(uniformProdMeasure d) = 1 := by
    rw [hind_p.integral_fun_mul_eq_mul_integral ((hY_meas 0).add (hY_meas e)).aestronglyMeasurable
      ((hY_meas e).add (hY_meas (e + e))).aestronglyMeasurable]
    change (∫ ω, (Y 0 ω + Y e ω) ∂(uniformProdMeasure d)) *
      (∫ ω, (Y e ω + Y (e + e) ω) ∂(uniformProdMeasure d)) = 1
    rw [integral_add (hY_int 0) (hY_int e), integral_add (hY_int e) (hY_int (e + e)),
      hY_mean 0, hY_mean e, hY_mean (e + e)]; norm_num
  have hRHS : ∫ ω, movingAvgDisp d 0 ω m₀ * movingAvgDisp d e ω m₀ ∂(uniformProdMeasure d) =
      13 / 12 := by
    have hsq_eq : ∫ ω, (Y e ω) ^ 2 ∂(uniformProdMeasure d) = 1 / 3 := by
      simpa [Y] using (integral_pow_coordEntry_uniformProd d m₀ e 2).trans (by norm_num)
    have h1 := integral_add (((hint_prod h0e).add hint_sq).add (hint_prod h02e)) (hint_prod he2e)
    have h2 := integral_add ((hint_prod h0e).add hint_sq) (hint_prod h02e)
    have h3 := integral_add (hint_prod h0e) hint_sq
    simp only [Pi.add_apply] at h1 h2 h3
    rw [show (fun ω ↦ movingAvgDisp d 0 ω m₀ * movingAvgDisp d e ω m₀) = fun ω ↦
        ((Y 0 ω * Y e ω + Y e ω ^ 2) + Y 0 ω * Y (e + e) ω) + Y e ω * Y (e + e) ω from by
      ext ω; simp only [movingAvgDisp_apply, PiLp.add_apply, zero_add, Y, e]; ring,
      h1, h2, h3, hint_mul_eq h0e, hsq_eq, hint_mul_eq h02e, hint_mul_eq he2e]; norm_num
  linarith

private lemma hitProb_closedCube3_eq_one_of_movingAvg (d : ℕ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ ProbabilityTheory.halfOpenUnitCube d) :
    hitProb d (uniformProdMeasure d) (movingAvgDisp d) 0 u
      (ProbabilityTheory.closedCube d 3) = 1 := by
  have hP := isProbabilityMeasure_uniformProdMeasure d
  rw [hitProb_def]; rw [ProbabilityTheory.mem_halfOpenUnitCube] at hu
  have hae_mem : ∀ᵐ ω ∂(uniformProdMeasure d),
      TauCeti.latticePoint 0 + movingAvgDisp d 0 ω + u ∈ ProbabilityTheory.closedCube d 3 := by
    filter_upwards [ae_mem_halfOpenUnitCube_coord d 0,
      ae_mem_halfOpenUnitCube_coord d (0 + eVec d)] with ω hω0 hω1
    rw [ProbabilityTheory.mem_halfOpenUnitCube] at hω0 hω1; rw [ProbabilityTheory.mem_closedCube]
    intro m; simp only [latticePoint_zero, zero_add, movingAvgDisp_apply, PiLp.add_apply] at hω1 ⊢
    have h1 := hω0 m; have h2 := hω1 m; have h3 := hu m; constructor <;> norm_num <;> linarith
  exact measureReal_eq_one_of_ae_mem ((ProbabilityTheory.measurableSet_closedCube d 3).preimage
    ((measurable_const.add ((isStationaryField_movingAvg d).measurable_eval 0)).add
      measurable_const)) hae_mem

/-- Joint intended-domain witness for dependent (`m`-dependent, non-i.i.d.) stationary perturbed
lattices: for every `d > 0`, `(uniformProdMeasure d, movingAvgDisp d, Prod.fst)` is a genuine
stationary perturbed lattice that is NOT independently perturbed (`¬ IsIndepPerturbedLattice`),
satisfies finite-range dependence (`r > √d`), exponential mixing, and polynomial mixing, and
jointly inhabits Theorem 1, Proposition 1, Theorem 2, Corollary 1(1), Corollary 1(2), and Remark 1
on `K = ProbabilityTheory.unitCube d`. -/
theorem exists_joint_witness_dependent_mixing {d : ℕ} (hd : 0 < d) :
    let P := uniformProdMeasure d
    let pDep := movingAvgDisp d
    let U : uniformProdSpace d → EuclideanSpace ℝ (Fin d) := Prod.fst
    let K : Set (EuclideanSpace ℝ (Fin d)) := ProbabilityTheory.unitCube d
    IsPerturbedLattice d P pDep U ∧
      ¬ IsIndepPerturbedLattice d P pDep U ∧
      (∀ r : ℝ, Real.sqrt (d : ℝ) < r → fieldAlpha d P pDep 1 ⊤ r = 0) ∧
      (∀ r : ℝ, 1 ≤ r →
        fieldAlpha d P pDep 1 ⊤ r ≤ Real.exp (Real.sqrt (d : ℝ)) * Real.exp (-1 * r)) ∧
      (∀ pExp : ℝ, 0 < pExp → ∀ r : ℝ, 1 ≤ r →
        fieldAlpha d P pDep 1 ⊤ r ≤ (Real.sqrt (d : ℝ) + 1) ^ pExp * r ^ (-pExp)) ∧
      (∀ r : ℝ, 1 ≤ r →
        voidProbField d P pDep U (ProbabilityTheory.closedCube d 3) ≤
          Real.exp (-generalVoidConst d * 1 * 1 / r ^ d) +
            (1 / r ^ d) * fieldAlpha d P pDep 1 ⊤ r) ∧
      (∃ c > 0, ∀ r : ℝ, 1 ≤ r →
        voidProbField d P pDep U (ProbabilityTheory.closedCube d 3) ≤
          Real.exp (-c * 1 * 1 / r ^ d) + (1 / r ^ d) * fieldAlpha d P pDep 1 ⊤ r) ∧
      (∀ (I : Finset (Fin d → ℤ)), I.Nonempty →
        let B := ⋃ k ∈ I, ProbabilityTheory.latticeCube d k
        ∀ r : ℝ, 1 ≤ r →
          voidProbField d P pDep U B ≤
            Real.exp (-cubeVoidConst d (P.map (pDep 0)) * (volume B).toReal / r ^ d) +
              ((volume B).toReal / r ^ d) * fieldAlpha d P pDep 1 ⊤ r) ∧
      (∀ t : ℝ, innerCubeThreshold d K ≤ t → ∀ r : ℝ, 1 ≤ r →
        voidProbField d P pDep U (t • K) ≤
          Real.exp (-growingSetVoidConst d K (P.map (pDep 0)) * t ^ d / r ^ d) +
            (volume K).toReal * (t ^ d / r ^ d) * fieldAlpha d P pDep 1 ⊤ r) ∧
      (∃ c₁ > 0, ∃ c₂ > 0, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
        voidProbField d P pDep U (t • K) ≤
          c₁ * Real.exp (-c₂ * t ^ ((d : ℝ) / ((d : ℝ) + 1)))) ∧
      (∀ pExp : ℝ, 0 < pExp →
        ((fun t : ℝ ↦ voidProbField d P pDep U (t • K)) =O[Filter.atTop]
          (fun t : ℝ ↦ t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ)))) ∧
        ∀ η : ℝ, η < pExp →
          (fun t : ℝ ↦ voidProbField d P pDep U (t • K)) =O[Filter.atTop] (fun t : ℝ ↦ t ^ (-η))) ∧
      (∃ cK > 0, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
        voidProbField d P pDep U (t • K) ≤ Real.exp (-cK * t ^ d)) ∧
      (∃ c > 0, ∀ (I : Finset (Fin d → ℤ)), I.Nonempty →
        let B := ⋃ k ∈ I, ProbabilityTheory.latticeCube d k
        voidProbField d P pDep U B ≤ Real.exp (-c * (volume B).toReal)) := by
  intro P pDep U K
  have hP := isProbabilityMeasure_uniformProdMeasure d; have hΞ := isPerturbedLattice_movingAvg d
  have hFinRange := fieldAlpha_movingAvg_eq_zero_of_gt d
  have hExpMix : ∀ r : ℝ, 1 ≤ r →
      fieldAlpha d P pDep 1 ⊤ r ≤ Real.exp (Real.sqrt (d : ℝ)) * Real.exp (-1 * r) := fun r _ ↦ by
    by_cases hgt : Real.sqrt (d : ℝ) < r
    · rw [hFinRange r hgt]; positivity
    · exact (fieldAlpha_le_one d P pDep 1 ⊤ r).trans
        (by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [not_lt.mp hgt]))
  have hPolyMix : ∀ pExp : ℝ, 0 < pExp → ∀ r : ℝ, 1 ≤ r →
      fieldAlpha d P pDep 1 ⊤ r ≤ (Real.sqrt (d : ℝ) + 1) ^ pExp * r ^ (-pExp) :=
    fun pExp hpExp r hr ↦ by
      by_cases hgt : Real.sqrt (d : ℝ) < r
      · rw [hFinRange r hgt]; positivity
      · have hr_pos : 0 < r := zero_lt_one.trans_le hr
        exact (fieldAlpha_le_one d P pDep 1 ⊤ r).trans (by
          rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv,
            one_le_div (Real.rpow_pos_of_pos hr_pos pExp)]
          exact Real.rpow_le_rpow hr_pos.le (by linarith [not_lt.mp hgt]) hpExp.le)
  obtain ⟨hThm1Const, hThm1⟩ :=
    good_sites_closedCube_bounds hΞ 3 (fun _ hu ↦ hitProb_closedCube3_eq_one_of_movingAvg d hu)
  obtain ⟨hProp1, hThm2, hCor1Exp, hCor1Poly, hRem1Grow, hRem1Cube⟩ :=
    joint_growing_mixing_bounds hΞ (Real.exp_pos _) zero_lt_one hExpMix (fun pExp hpExp ↦
      ⟨(Real.sqrt (d : ℝ) + 1) ^ pExp, Real.rpow_pos_of_pos (by positivity) pExp,
        hPolyMix pExp hpExp⟩) ⟨Real.sqrt (d : ℝ), hFinRange⟩
  exact ⟨hΞ, not_isIndepPerturbedLattice_movingAvg hd, hFinRange, hExpMix, hPolyMix,
    hThm1Const, hThm1, hProp1, hThm2, hCor1Exp, hCor1Poly, hRem1Grow, hRem1Cube⟩

end Witness3MovingAvg

end Papers.arxiv_2610_24650
