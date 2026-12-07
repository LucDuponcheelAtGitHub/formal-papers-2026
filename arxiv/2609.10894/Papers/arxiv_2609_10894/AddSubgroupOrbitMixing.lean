module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A dynamic point of view on
   universality for random matrices over finite local rings", arXiv:2609.10894v1,
   https://arxiv.org/abs/2609.10894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10894.CompressedFourierBounds
public import Papers.arxiv_2609_10894.SawinWoodFormula

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real

/-!
# Bordered Orbit Laws and Additive-Subgroup Orbit Mixing

Defines the bordered unitriangular orbit laws `iidBorderOrbitLaw` and `unifBorderOrbitLaw`,
establishes their pushforward bridge to `infMatrixMeasure`, and proves exponential total-variation
orbit mixing under the full-ring non-concentration hypothesis `NotSupportedOnAddSubgroupCoset ξ`.
The general sharp theorem `exists_theta_probTvDist_unitriangularOrbit_border_le` in
`OrbitMixingBound` combines this branch (`suppDiffSubgroup ξ = ⊤`) with the proper-subgroup
ideal/subring duality branch.

## Main declarations

* `Papers.arxiv_2609_10894.iidBorderOrbitLaw`,
  `Papers.arxiv_2609_10894.iidBorderOrbitLaw_def`,
  `Papers.arxiv_2609_10894.instIsProbabilityMeasureIidBorderOrbitLaw`: unitriangular orbit law
  of an `(n + 1) × (n + u + 1)` matrix with i.i.d. entries `~ ξ`.
* `Papers.arxiv_2609_10894.unifBorderOrbitLaw`,
  `Papers.arxiv_2609_10894.unifBorderOrbitLaw_def`,
  `Papers.arxiv_2609_10894.instIsProbabilityMeasureUnifBorderOrbitLaw`: unitriangular orbit law
  of an `(n + 1) × (n + u + 1)` matrix with i.i.d. `n × (n + u)` top-left corner and independent
  uniform border.
* `Papers.arxiv_2609_10894.iidMatMeasure_prod_border_map_borderMat`,
  `Papers.arxiv_2609_10894.infMatrixMeasure_map_unitriangularOrbitMap_infCornerMatrix`,
  `Papers.arxiv_2609_10894.infMatrixMeasure_map_infCornerMatrix_map_unitriangularOrbitMap`:
  pushforward bridges identifying `iidBorderOrbitLaw` with the `(n + 1) × (n + u + 1)` corner
  orbit law under `infMatrixMeasure ξ`.
* `Papers.arxiv_2609_10894.exists_theta_probTvDist_unitriangularOrbit_border_le_of_addSubgroup`:
  exponential total-variation mixing bound under `NotSupportedOnAddSubgroupCoset ξ`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2609_10894

/-! ### 1. Bordered orbit laws and infinite-matrix corner bridges -/

section BorderOrbitLaws

/-- Law of the unitriangular orbit of a bordered `(n + 1) × (n + u + 1)` matrix with all entries
i.i.d. distributed according to `ξ`. -/
noncomputable def iidBorderOrbitLaw {R : Type*} [CommRing R] [MeasurableSpace R]
    (ξ : Measure R) (n u : ℕ) : Measure (UnitriangularOrbit R (n + 1) (n + u + 1)) :=
  let μ_mat := iidMatMeasure ξ n (n + u)
  let μ_b := (Measure.pi fun _ : Fin n ↦ ξ).prod ((Measure.pi fun _ : Fin (n + u) ↦ ξ).prod ξ)
  (μ_mat.prod μ_b).map fun p ↦
    unitriangularOrbitMap (borderMat (matOfPair p.1) p.2.1 p.2.2.1 p.2.2.2)

/-- Definitional unfolding of `iidBorderOrbitLaw`. -/
theorem iidBorderOrbitLaw_def {R : Type*} [CommRing R] [MeasurableSpace R]
    (ξ : Measure R) (n u : ℕ) :
    iidBorderOrbitLaw ξ n u =
      ((iidMatMeasure ξ n (n + u)).prod
        ((Measure.pi fun _ : Fin n ↦ ξ).prod ((Measure.pi fun _ : Fin (n + u) ↦ ξ).prod ξ))).map
        fun p ↦ unitriangularOrbitMap (borderMat (matOfPair p.1) p.2.1 p.2.2.1 p.2.2.2) := by
  rfl

instance instIsProbabilityMeasureIidBorderOrbitLaw {R : Type*} [CommRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    (n u : ℕ) : IsProbabilityMeasure (iidBorderOrbitLaw ξ n u) := by
  rw [iidBorderOrbitLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.aemeasurable fun _ _ ↦ (Set.toFinite _).measurableSet)).mpr inferInstance

/-- Law of the unitriangular orbit of a bordered `(n + 1) × (n + u + 1)` matrix whose top-left
`n × (n + u)` corner is i.i.d. `~ ξ` and whose border `(v, w, c)` is independent uniform. -/
noncomputable def unifBorderOrbitLaw {R : Type*} [CommRing R] [Finite R] [MeasurableSpace R]
    (ξ : Measure R) (n u : ℕ) : Measure (UnitriangularOrbit R (n + 1) (n + u + 1)) :=
  let : Fintype R := Fintype.ofFinite R
  let μ_mat := iidMatMeasure ξ n (n + u)
  let μ_unif := uniformFinMeasure ((Fin n → R) × (Fin (n + u) → R) × R)
  (μ_mat.prod μ_unif).map fun p ↦
    unitriangularOrbitMap (borderMat (matOfPair p.1) p.2.1 p.2.2.1 p.2.2.2)

/-- Characterization of `unifBorderOrbitLaw` when `R` carries a `Fintype` instance. -/
theorem unifBorderOrbitLaw_def {R : Type*} [CommRing R] [Fintype R] [MeasurableSpace R]
    (ξ : Measure R) (n u : ℕ) :
    unifBorderOrbitLaw ξ n u =
      ((iidMatMeasure ξ n (n + u)).prod
        (uniformFinMeasure ((Fin n → R) × (Fin (n + u) → R) × R))).map fun p ↦
        unitriangularOrbitMap (borderMat (matOfPair p.1) p.2.1 p.2.2.1 p.2.2.2) := by
  dsimp only [unifBorderOrbitLaw]
  congr 3
  exact Subsingleton.elim _ _

instance instIsProbabilityMeasureUnifBorderOrbitLaw {R : Type*} [CommRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    (n u : ℕ) : IsProbabilityMeasure (unifBorderOrbitLaw ξ n u) := by
  let : Fintype R := Fintype.ofFinite R
  have : Nonempty R := ⟨0⟩
  rw [unifBorderOrbitLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.aemeasurable fun _ _ ↦ (Set.toFinite _).measurableSet)).mpr inferInstance

/-- Pushing the product of `iidMatMeasure ξ n m` and the i.i.d. border law forward along
`borderMat` recovers the `(n + 1) × (m + 1)` corner law of `infMatrixMeasure ξ`. -/
theorem iidMatMeasure_prod_border_map_borderMat
    {R : Type*} [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (n m : ℕ) :
    (((iidMatMeasure ξ n m).prod
        ((Measure.pi fun _ : Fin n ↦ ξ).prod ((Measure.pi fun _ : Fin m ↦ ξ).prod ξ))).map
      fun p ↦ borderMat (matOfPair p.1) p.2.1 p.2.2.1 p.2.2.2) =
    (infMatrixMeasure ξ).map (infCornerMatrix (n + 1) (m + 1)) := by
  let : Fintype R := Fintype.ofFinite R
  rw [infMatrixMeasure_map_infCornerMatrix]
  refine Measure.ext_of_singleton fun A ↦ ?_
  let φ₁ : (Fin n × Fin m → R) × ((Fin n → R) × (Fin m → R) × R) →
      Matrix (Fin (n + 1)) (Fin (m + 1)) R :=
    fun p ↦ borderMat (matOfPair p.1) p.2.1 p.2.2.1 p.2.2.2
  let φ₂ : (Fin (n + 1) × Fin (m + 1) → R) → Matrix (Fin (n + 1)) (Fin (m + 1)) R :=
    fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have hm₁ : Measurable φ₁ := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hm₂ : Measurable φ₂ := fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [Measure.map_apply hm₁ (measurableSet_singleton A),
    Measure.map_apply hm₂ (measurableSet_singleton A)]
  let xA : Fin n × Fin m → R := fun q ↦ A q.1.castSucc q.2.castSucc
  let vA : Fin n → R := fun i ↦ A i.castSucc (Fin.last m)
  let wA : Fin m → R := fun j ↦ A (Fin.last n) j.castSucc
  let cA : R := A (Fin.last n) (Fin.last m)
  have hpre₁ : φ₁ ⁻¹' {A} = {(xA, (vA, (wA, cA)))} := by
    ext ⟨x, ⟨v, ⟨w, c⟩⟩⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, φ₁]
    refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · ext ⟨i, j⟩
      have hij := congrFun (congrFun h i.castSucc) j.castSucc
      rwa [borderMat_castSucc_castSucc, matOfPair_apply] at hij
    · ext i
      have hi := congrFun (congrFun h i.castSucc) (Fin.last m)
      rwa [borderMat_castSucc_last] at hi
    · ext j
      have hj := congrFun (congrFun h (Fin.last n)) j.castSucc
      rwa [borderMat_last_castSucc] at hj
    · have hc := congrFun (congrFun h (Fin.last n)) (Fin.last m)
      rwa [borderMat_last_last] at hc
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      ext r c
      refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
      · exact borderMat_last_last _ _ _ _
      · exact borderMat_last_castSucc _ _ _ _ j
      · exact borderMat_castSucc_last _ _ _ _ i
      · simp [borderMat_castSucc_castSucc, xA]
  have hpre₂ : φ₂ ⁻¹' {A} = {fun q : Fin (n + 1) × Fin (m + 1) ↦ A q.1 q.2} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, φ₂, ← Matrix.ext_iff, Matrix.of_apply]
    exact ⟨fun h ↦ funext fun ⟨i, j⟩ ↦ h i j, fun h i j ↦ congrFun h (i, j)⟩
  rw [hpre₁, hpre₂, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    iidMatMeasure_def, Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton,
    Measure.pi_singleton]
  symm
  calc (∏ q : Fin (n + 1) × Fin (m + 1), ξ {A q.1 q.2})
      = ∏ r : Fin (n + 1), ∏ c : Fin (m + 1), ξ {A r c} := Fintype.prod_prod_type _
    _ = (∏ i : Fin n, ∏ c : Fin (m + 1), ξ {A i.castSucc c}) *
          (∏ c : Fin (m + 1), ξ {A (Fin.last n) c}) := Fin.prod_univ_castSucc _
    _ = ((∏ i : Fin n, ∏ j : Fin m, ξ {A i.castSucc j.castSucc}) *
          (∏ i : Fin n, ξ {A i.castSucc (Fin.last m)})) *
          ((∏ j : Fin m, ξ {A (Fin.last n) j.castSucc}) * ξ {A (Fin.last n) (Fin.last m)}) := by
        simp_rw [Fin.prod_univ_castSucc (n := m)]
        rw [Finset.prod_mul_distrib]
    _ = (∏ q : Fin n × Fin m, ξ {xA q}) *
          ((∏ i : Fin n, ξ {vA i}) * ((∏ j : Fin m, ξ {wA j}) * ξ {cA})) := by
        rw [← Fintype.prod_prod_type (fun q : Fin n × Fin m ↦ ξ {xA q}), mul_assoc]

/-- Pushing the `(n + 1) × (n + u + 1)` corner law of `infMatrixMeasure ξ` forward along
`unitriangularOrbitMap` recovers `iidBorderOrbitLaw ξ n u`. -/
theorem infMatrixMeasure_map_infCornerMatrix_map_unitriangularOrbitMap
    {R : Type*} [CommRing R] [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (n u : ℕ) :
    ((infMatrixMeasure ξ).map (infCornerMatrix (n + 1) (n + u + 1))).map unitriangularOrbitMap =
      iidBorderOrbitLaw ξ n u := by
  let : Fintype R := Fintype.ofFinite R
  have hm1 : Measurable (unitriangularOrbitMap :
      Matrix (Fin (n + 1)) (Fin (n + u + 1)) R → UnitriangularOrbit R (n + 1) (n + u + 1)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hm2 : Measurable (fun p : (Fin n × Fin (n + u) → R) ×
      ((Fin n → R) × (Fin (n + u) → R) × R) ↦
      borderMat (matOfPair p.1) p.2.1 p.2.2.1 p.2.2.2) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [← iidMatMeasure_prod_border_map_borderMat ξ n (n + u), iidBorderOrbitLaw_def,
    Measure.map_map hm1 hm2]
  rfl

/-- Pushing `infMatrixMeasure ξ` forward along `(n + 1) × (n + u + 1)` corner extraction followed
by `unitriangularOrbitMap` recovers `iidBorderOrbitLaw ξ n u`. -/
theorem infMatrixMeasure_map_unitriangularOrbitMap_infCornerMatrix
    {R : Type*} [CommRing R] [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (n u : ℕ) :
    (infMatrixMeasure ξ).map
        (fun M ↦ unitriangularOrbitMap (infCornerMatrix (n + 1) (n + u + 1) M)) =
      iidBorderOrbitLaw ξ n u := by
  let : Fintype R := Fintype.ofFinite R
  have hm1 : Measurable (unitriangularOrbitMap :
      Matrix (Fin (n + 1)) (Fin (n + u + 1)) R → UnitriangularOrbit R (n + 1) (n + u + 1)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [← infMatrixMeasure_map_infCornerMatrix_map_unitriangularOrbitMap ξ n u,
    Measure.map_map hm1 (measurable_infCornerMatrix (n + 1) (n + u + 1))]
  rfl

end BorderOrbitLaws

/-! ### 2. Exponential mixing under `NotSupportedOnAddSubgroupCoset` -/

section AddSubgroupOrbitMixing

private lemma exists_nat_const_mul_pow_lt_one {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (k K₀ : ℕ) : ∃ K : ℕ, K₀ ≤ K ∧ (C * (K : ℝ)) ^ k * a ^ K < 1 := by
  have htend : Filter.Tendsto (fun K : ℕ ↦ (C * (K : ℝ)) ^ k * a ^ K) Filter.atTop (𝓝 0) := by
    have h0 := (tendsto_pow_const_mul_const_pow_of_lt_one k ha0 ha1).const_mul (C ^ k)
    simpa [mul_pow, mul_assoc] using h0
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend 1 zero_lt_one
  refine ⟨max K₀ N, le_max_left _ _, ?_⟩
  have hlt := hN (max K₀ N) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
    (pow_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) _) (pow_nonneg ha0 _))] at hlt
  exact hlt

private lemma pow_div_le_rpow_of_le_one {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (K : ℕ) (hK : 1 ≤ K)
    (n : ℕ) : a ^ (n / K) ≤ a⁻¹ * (a ^ ((1 : ℝ) / K)) ^ n := by
  have hlt : n < K * (n / K + 1) := Nat.lt_mul_div_succ n (by omega)
  have hrpow1 : a ^ ((1 : ℝ) / K) ≤ 1 := Real.rpow_le_one ha0.le ha1 (by positivity)
  have hrpow0 : 0 ≤ a ^ ((1 : ℝ) / K) := Real.rpow_nonneg ha0.le _
  have hpowK : (a ^ ((1 : ℝ) / K)) ^ K = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  calc a ^ (n / K) = a⁻¹ * (a * a ^ (n / K)) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul]
    _ = a⁻¹ * a ^ (n / K + 1) := by rw [pow_succ']
    _ = a⁻¹ * (a ^ ((1 : ℝ) / K)) ^ (K * (n / K + 1)) := by rw [pow_mul, hpowK]
    _ ≤ a⁻¹ * (a ^ ((1 : ℝ) / K)) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hrpow0 hrpow1 hlt.le)
          (inv_nonneg.mpr ha0.le)

private lemma one_le_pow_div_le_rpow {b : ℝ} (hb1 : 1 ≤ b) (K : ℕ) (hK : 1 ≤ K) (n : ℕ) :
    b ^ (n / K) ≤ (b ^ ((1 : ℝ) / K)) ^ n := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  have hrpow1 : 1 ≤ b ^ ((1 : ℝ) / K) := Real.one_le_rpow hb1 (by positivity)
  have hpowK : (b ^ ((1 : ℝ) / K)) ^ K = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  calc b ^ (n / K) = (b ^ ((1 : ℝ) / K)) ^ (K * (n / K)) := by rw [pow_mul, hpowK]
    _ ≤ (b ^ ((1 : ℝ) / K)) ^ n := pow_le_pow_right₀ hrpow1 (Nat.mul_div_le n K)

private lemma choose_le_choose_of_two_mul_le {n k K : ℕ} (hkK : k ≤ K) (hKn : 2 * K ≤ n) :
    n.choose k ≤ n.choose K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkK
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : n.choose k ≤ n.choose (k + d) := ih (by omega) (by omega)
    have h2 : n.choose (k + d) ≤ n.choose (k + d + 1) := by
      have hmul := Nat.choose_succ_right_eq n (k + d)
      have hle : k + d + 1 ≤ n - (k + d) := by omega
      have h3 : n.choose (k + d) * (k + d + 1) ≤ n.choose (k + d) * (n - (k + d)) :=
        Nat.mul_le_mul_left _ hle
      rw [← hmul] at h3
      exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos _)
    simpa [Nat.add_assoc] using h1.trans h2

private lemma choose_le_exp_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) hmem
    exact hterm.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg _) _)
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  calc (n.choose k : ℝ)
      ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := h1
    _ = ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [div_pow, div_mul_div_comm, mul_comm ((n : ℝ) ^ k), ← div_mul_div_comm,
          div_self (pow_ne_zero _ hk_pos.ne'), one_mul]
    _ ≤ ((n : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_left (hexp ▸ h2) (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; ring

private lemma rpow_mul_rpow_lt_one {a b : ℝ} {p₁ p₂ K₁ K₂ : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hlt : a ^ (p₁ * K₂) * b ^ (p₂ * K₁) < 1) :
    a ^ ((p₁ : ℝ) / K₁) * b ^ ((p₂ : ℝ) / K₂) < 1 := by
  have hpos : 0 < a ^ ((p₁ : ℝ) / K₁) * b ^ ((p₂ : ℝ) / K₂) := by positivity
  rw [← Real.rpow_lt_one_iff' hpos.le (by positivity : (0 : ℝ) < ((K₁ * K₂ : ℕ) : ℝ))]
  have hpow : (a ^ ((p₁ : ℝ) / K₁) * b ^ ((p₂ : ℝ) / K₂)) ^ ((K₁ * K₂ : ℕ) : ℝ) =
      a ^ (p₁ * K₂) * b ^ (p₂ * K₁) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha.le,
      ← Real.rpow_mul hb.le]
    have h1 : (p₁ : ℝ) / K₁ * (K₁ * K₂ : ℕ) = ((p₁ * K₂ : ℕ) : ℝ) := by push_cast; field_simp
    have h2 : (p₂ : ℝ) / K₂ * (K₁ * K₂ : ℕ) = ((p₂ * K₁ : ℕ) : ℝ) := by push_cast; field_simp
    rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
  exact hpow ▸ hlt

private lemma probTvDist_borderOrbitLaw_le {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {η δ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ χ : AddChar R ℂ, χ ≠ 1 → ‖∫ r : R, (χ r : ℂ) ∂ξ‖ ≤ 1 - δ)
    (n u r K₀ : ℕ) (hKr : K₀ ≤ r) :
    probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) ≤
      (Nat.card R : ℝ) ^ ((n - r) + (n + u - r) + 1) *
        ((1 - δ) ^ (K₀ + 1) +
          (Nat.choose r K₀ : ℝ) * (1 - η) ^ ((r - K₀) / Nat.clog 2 (Nat.card R))) +
      ((2 : ℝ) ^ n * (1 - η) ^ ((n + u + 1 - r) * (n + 1 - r)) +
        (∑ k ∈ Finset.Icc 1 K₀, (Nat.choose n k : ℝ) * (Nat.card R : ℝ) ^ k) *
          (Nat.choose (n + u) r : ℝ) * (1 - η) ^ r +
        (∑ k ∈ Finset.Icc 1 K₀, (Nat.choose (n + u) k : ℝ) * (Nat.card R : ℝ) ^ k) *
          (Nat.choose n r : ℝ) * (1 - η) ^ r) := by
  classical
  let : Fintype R := Fintype.ofFinite R
  have : Nonempty R := ⟨0⟩
  let μ_mat := iidMatMeasure ξ n (n + u)
  let μ_iid := (Measure.pi fun _ : Fin n ↦ ξ).prod ((Measure.pi fun _ : Fin (n + u) ↦ ξ).prod ξ)
  let μ_unif : Measure ((Fin n → R) × (Fin (n + u) → R) × R) := uniformFinMeasure _
  let F : (Fin n × Fin (n + u) → R) →
      ((Fin n → R) × (Fin (n + u) → R) × R) → UnitriangularOrbit R (n + 1) (n + u + 1) :=
    fun x b ↦ unitriangularOrbitMap (borderMat (matOfPair x) b.1 b.2.1 b.2.2)
  have hmap_bind : ∀ (ν : Measure ((Fin n → R) × (Fin (n + u) → R) × R)) [IsProbabilityMeasure ν],
      (μ_mat.prod ν).map (fun p ↦ F p.1 p.2) = μ_mat.bind (fun x ↦ ν.map (F x)) := by
    intro ν _
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hmeasF : Measurable (fun p : (Fin n × Fin (n + u) → R) ×
        ((Fin n → R) × (Fin (n + u) → R) × R) ↦ F p.1 p.2) :=
      fun _ _ ↦ (Set.toFinite _).measurableSet
    have hmeasFx : ∀ x, Measurable (F x) := fun _ _ _ ↦ (Set.toFinite _).measurableSet
    have hm : AEMeasurable (fun x ↦ ν.map (F x)) μ_mat :=
      Measurable.aemeasurable fun _ _ ↦ (Set.toFinite _).measurableSet
    rw [Measure.map_apply hmeasF (measurableSet_singleton y),
      Measure.bind_apply (measurableSet_singleton y) hm]
    simp_rw [Measure.map_apply (hmeasFx _) (measurableSet_singleton y)]
    rw [Measure.prod_apply (hmeasF (measurableSet_singleton y))]
    rfl
  have hiid_eq : iidBorderOrbitLaw ξ n u = μ_mat.bind (fun x ↦ μ_iid.map (F x)) := by
    rw [iidBorderOrbitLaw_def]; exact hmap_bind μ_iid
  have hunif_eq : unifBorderOrbitLaw ξ n u = μ_mat.bind (fun x ↦ μ_unif.map (F x)) := by
    rw [unifBorderOrbitLaw_def]; exact hmap_bind μ_unif
  have hbind : probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) ≤
      ∑ x : Fin n × Fin (n + u) → R,
        μ_mat.real {x} * probTvDist (μ_iid.map (F x)) (μ_unif.map (F x)) := by
    have hmeasFx : ∀ x, Measurable (F x) := fun _ _ _ ↦ (Set.toFinite _).measurableSet
    have : ∀ x, IsProbabilityMeasure (μ_iid.map (F x)) :=
      fun x ↦ (Measure.isProbabilityMeasure_map_iff (hmeasFx x).aemeasurable).mpr inferInstance
    have : ∀ x, IsProbabilityMeasure (μ_unif.map (F x)) :=
      fun x ↦ (Measure.isProbabilityMeasure_map_iff (hmeasFx x).aemeasurable).mpr inferInstance
    rw [hiid_eq, hunif_eq]
    have h1 := probTvDist_bind_le μ_mat μ_mat (fun x ↦ μ_iid.map (F x)) (fun x ↦ μ_unif.map (F x))
    simpa [probTvDist_self] using h1
  let B_good : ℝ := (Nat.card R : ℝ) ^ ((n - r) + (n + u - r) + 1) *
    ((1 - δ) ^ (K₀ + 1) +
      (Nat.choose r K₀ : ℝ) * (1 - η) ^ ((r - K₀) / Nat.clog 2 (Nat.card R)))
  have hsum_le : (∑ x : Fin n × Fin (n + u) → R,
        μ_mat.real {x} * probTvDist (μ_iid.map (F x)) (μ_unif.map (F x))) ≤
      B_good + μ_mat.real {x | ¬ IsGoodMatrix (matOfPair x) r K₀} := by
    calc ∑ x : Fin n × Fin (n + u) → R,
          μ_mat.real {x} * probTvDist (μ_iid.map (F x)) (μ_unif.map (F x))
        ≤ ∑ x : Fin n × Fin (n + u) → R,
            μ_mat.real {x} *
              (B_good + if ¬ IsGoodMatrix (matOfPair x) r K₀ then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          by_cases hx : IsGoodMatrix (matOfPair x) r K₀
          · simp only [hx, not_true_eq_false, ↓reduceIte, add_zero]
            exact probTvDist_cond_goodMatrix_le ξ hη0 hη1 hη hδ0 hδ1 hδ hKr (matOfPair x) hx
          · simp only [hx, not_false_eq_true, ↓reduceIte]
            have hB0 : 0 ≤ B_good := by positivity
            exact (probTvDist_le_one _ _).trans (le_add_of_nonneg_left hB0)
      _ = B_good + μ_mat.real {x | ¬ IsGoodMatrix (matOfPair x) r K₀} := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          have hμ1 : ∑ x : Fin n × Fin (n + u) → R, μ_mat.real {x} = 1 := by
            dsimp only [μ_mat]; rw [iidMatMeasure_def]; exact sum_pi_real_univ ξ
          rw [hμ1, one_mul]
          congr 1
          rw [measureReal_eq_sum_filter, Finset.sum_filter]
          exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  have hbad_cover : {x : Fin n × Fin (n + u) → R | ¬ IsGoodMatrix (matOfPair x) r K₀} ⊆
      {x | Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) n) < r} ∪
      ({x | ∃ φ : Fin n → AddChar R ℂ, 1 ≤ charSupportCard φ ∧ charSupportCard φ ≤ K₀ ∧
          r ≤ leftDualColCount (matOfPair x) φ} ∪
       {x | ∃ ζ : Fin (n + u) → AddChar R ℂ, 1 ≤ charSupportCard ζ ∧ charSupportCard ζ ≤ K₀ ∧
          r ≤ rightDualRowCount (matOfPair x) ζ}) := by
    intro x hx
    change ¬ IsGoodMatrix (matOfPair x) r K₀ at hx
    rw [isGoodMatrix_iff] at hx
    by_cases h1 : r ≤ Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) n)
    · right
      by_cases h2 : ∀ φ : Fin n → AddChar R ℂ,
          1 ≤ charSupportCard φ → charSupportCard φ ≤ K₀ → leftDualColCount (matOfPair x) φ < r
      · right
        change ∃ ζ : Fin (n + u) → AddChar R ℂ,
          1 ≤ charSupportCard ζ ∧ charSupportCard ζ ≤ K₀ ∧ r ≤ rightDualRowCount (matOfPair x) ζ
        by_contra h3
        push Not at h3
        exact hx ⟨h1, h2, h3⟩
      · left; push Not at h2; exact h2
    · left; exact not_le.mp h1
  have hbad_le : μ_mat.real {x | ¬ IsGoodMatrix (matOfPair x) r K₀} ≤
      (2 : ℝ) ^ n * (1 - η) ^ ((n + u + 1 - r) * (n + 1 - r)) +
        (∑ k ∈ Finset.Icc 1 K₀, (Nat.choose n k : ℝ) * (Nat.card R : ℝ) ^ k) *
          (Nat.choose (n + u) r : ℝ) * (1 - η) ^ r +
        (∑ k ∈ Finset.Icc 1 K₀, (Nat.choose (n + u) k : ℝ) * (Nat.card R : ℝ) ^ k) *
          (Nat.choose n r : ℝ) * (1 - η) ^ r := by
    dsimp only [μ_mat]
    rw [iidMatMeasure_def]
    refine (measureReal_mono hbad_cover (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add le_rfl (measureReal_union_le _ _)).trans ?_
    rw [← add_assoc]
    exact add_le_add
      (add_le_add (prob_finrank_rowSpan_lt_le ξ hη0 hη1 hη n (n + u) r)
        (prob_exists_leftDual_fail_le ξ hη1 hη n (n + u) K₀ r))
      (prob_exists_rightDual_fail_le ξ hη1 hη n (n + u) K₀ r)
  exact hbind.trans (hsum_le.trans (add_le_add le_rfl hbad_le))

private lemma div_two_le_sub_sub {n s K₀ : ℕ} (hs : 4 * s ≤ n) (hK : 4 * K₀ ≤ n) :
    n / 2 ≤ n - s - K₀ := by
  omega

private lemma one_le_four_mul_exp_mul {K : ℕ} (hK : 1 ≤ K) :
    (1 : ℝ) ≤ 4 * Real.exp 1 * (K : ℝ) := by
  have h1 : (1 : ℝ) ≤ 4 * Real.exp 1 := by linarith only [Real.one_le_exp zero_le_one]
  exact one_le_mul_of_one_le_of_one_le h1 (by exact_mod_cast hK)

private lemma one_le_four_mul_exp_mul_mul {q K : ℕ} (hq : 1 ≤ q) (hK : 1 ≤ K) :
    (1 : ℝ) ≤ 4 * Real.exp 1 * (q : ℝ) * (K : ℝ) :=
  one_le_mul_of_one_le_of_one_le (one_le_four_mul_exp_mul hq) (by exact_mod_cast hK)

private lemma exp_mul_div_le_four_mul_exp_mul {n s K : ℕ} (hs : 1 ≤ s) (hdiv : n < K * (s + 1)) :
    Real.exp 1 * (n : ℝ) / (s : ℝ) ≤ 4 * Real.exp 1 * (K : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  rw [div_le_iff₀ hs_pos]
  have hnat : n ≤ 4 * K * s := calc
    n ≤ K * (s + 1) := hdiv.le
    _ ≤ K * (4 * s) := Nat.mul_le_mul_left K (by omega)
    _ = 4 * K * s := by ring
  have hreal : (n : ℝ) ≤ 4 * (K : ℝ) * (s : ℝ) := by exact_mod_cast hnat
  calc Real.exp 1 * (n : ℝ)
      ≤ Real.exp 1 * (4 * (K : ℝ) * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (Real.exp_pos 1).le
    _ = 4 * Real.exp 1 * (K : ℝ) * (s : ℝ) := by ring

private lemma exp_mul_add_div_le_four_mul_exp_mul {n u s K : ℕ} (hs : 1 ≤ s) (hK : 1 ≤ K)
    (hu : u ≤ s) (hdiv : n < K * (s + 1)) :
    Real.exp 1 * ((n + u : ℕ) : ℝ) / ((u + s : ℕ) : ℝ) ≤ 4 * Real.exp 1 * (K : ℝ) := by
  have hus_pos : (0 : ℝ) < ((u + s : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hus_pos]
  have hnat : n + u ≤ 4 * K * (u + s) := calc
    n + u ≤ K * (s + 1) + s := Nat.add_le_add hdiv.le hu
    _ ≤ K * (2 * s) + 2 * K * s :=
        Nat.add_le_add (Nat.mul_le_mul_left K (by omega))
          (by calc s = 1 * s := (one_mul s).symm
            _ ≤ (2 * K) * s := Nat.mul_le_mul_right s (by omega))
    _ = 4 * K * s := by ring
    _ ≤ 4 * K * (u + s) := Nat.mul_le_mul_left (4 * K) (Nat.le_add_left s u)
  have hreal : ((n + u : ℕ) : ℝ) ≤ 4 * (K : ℝ) * ((u + s : ℕ) : ℝ) := by exact_mod_cast hnat
  calc Real.exp 1 * ((n + u : ℕ) : ℝ)
      ≤ Real.exp 1 * (4 * (K : ℝ) * ((u + s : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (Real.exp_pos 1).le
    _ = 4 * Real.exp 1 * (K : ℝ) * ((u + s : ℕ) : ℝ) := by ring

private lemma exp_mul_add_div_le_four_mul_exp_mul' {n u K₀ K₂ : ℕ} (hK₀ : 1 ≤ K₀) (hK₂ : 1 ≤ K₂)
    (hu : u ≤ K₀) (hdiv : n < K₂ * (K₀ + 1)) :
    Real.exp 1 * ((n + u : ℕ) : ℝ) / (K₀ : ℝ) ≤ 4 * Real.exp 1 * (K₂ : ℝ) := by
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
  rw [div_le_iff₀ hK₀_pos]
  have hnat : n + u ≤ 4 * K₂ * K₀ := calc
    n + u ≤ K₂ * (K₀ + 1) + K₀ := Nat.add_le_add hdiv.le hu
    _ ≤ K₂ * (2 * K₀) + 2 * K₂ * K₀ :=
        Nat.add_le_add (Nat.mul_le_mul_left K₂ (by omega))
          (by calc K₀ = 1 * K₀ := (one_mul K₀).symm
            _ ≤ (2 * K₂) * K₀ := Nat.mul_le_mul_right K₀ (by omega))
    _ = 4 * K₂ * K₀ := by ring
  have hreal : ((n + u : ℕ) : ℝ) ≤ 4 * (K₂ : ℝ) * (K₀ : ℝ) := by exact_mod_cast hnat
  calc Real.exp 1 * ((n + u : ℕ) : ℝ)
      ≤ Real.exp 1 * (4 * (K₂ : ℝ) * (K₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (Real.exp_pos 1).le
    _ = 4 * Real.exp 1 * (K₂ : ℝ) * (K₀ : ℝ) := by ring

private lemma probTvDist_borderOrbitLaw_large_n_le
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {η δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : ∀ χ : AddChar R ℂ, χ ≠ 1 → ‖∫ r : R, (χ r : ℂ) ∂ξ‖ ≤ 1 - δ)
    {K₁ K₂ M_cutoff : ℕ} (hK₁_ge4 : 4 ≤ K₁) (hK₂_ge4 : 4 ≤ K₂)
    (hM₀_le : (2 : ℝ) ^ K₁ * (1 - η) ^ M_cutoff ≤ 1 / 2)
    {θ₀ θ C_lin : ℝ} (hθ₀_pos : 0 < θ₀)
    (hlin_bound : ∀ n : ℕ, (n : ℝ) * θ₀ ^ n ≤ C_lin * θ ^ n)
    (hb_good1 : (Nat.card R : ℝ) ^ ((2 : ℝ) / K₁) * (1 - δ) ^ ((1 : ℝ) / K₂) ≤ θ₀)
    (hb_good2 : (Nat.card R : ℝ) ^ ((2 : ℝ) / K₁) *
        ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) *
          (1 - η) ^ ((1 : ℝ) / (2 * Nat.clog 2 (Nat.card R)))) ≤ θ₀)
    (hb_rank : ((1 / 2 : ℝ)) ^ ((1 : ℝ) / K₁) ≤ θ₀)
    (hb_dual : (4 * Real.exp 1 * (Nat.card R : ℝ) * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) *
        (4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁) * (1 - η) ^ ((1 : ℝ) / 2) ≤ θ₀)
    (u n : ℕ) (hn_K₁ : K₁ ≤ n) (hn_K₂ : K₂ ≤ n) (hn_M : M_cutoff * K₁ ≤ n)
    (hn_u₁ : u * K₁ ≤ n) (hn_u₂ : u * K₂ ≤ n) :
    let qR := Nat.card R
    let α := 1 - η
    let C_u : ℝ := (qR : ℝ) ^ (u + 1) * (1 + α⁻¹) + 1 +
      (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * α⁻¹ + α⁻¹
    probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) ≤
      C_u * (C_lin * θ ^ n) := by
  classical
  let : Fintype R := Fintype.ofFinite R
  set α : ℝ := 1 - η
  set β : ℝ := 1 - δ
  have h1η_pos : 0 < α := sub_pos.mpr hη1
  have h1η_lt1 : α < 1 := sub_lt_self _ hη0
  have h1δ_pos : 0 < β := sub_pos.mpr hδ1
  have h1δ_lt1 : β < 1 := sub_lt_self _ hδ0
  let qR : ℕ := Nat.card R
  have hqR2 : 2 ≤ qR := by
    rw [show qR = Fintype.card R from Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hqR_pos : (0 : ℝ) < (qR : ℝ) := by positivity
  have hqR1 : (1 : ℝ) ≤ (qR : ℝ) := by exact_mod_cast (by omega : 1 ≤ qR)
  let kR : ℕ := Nat.clog 2 qR
  have hkR1 : 1 ≤ kR := by
    by_contra h0
    have hk0 : Nat.clog 2 qR = 0 := by omega
    have hclog := Nat.le_pow_clog (by norm_num : 1 < 2) qR
    rw [hk0, pow_zero] at hclog; omega
  have hK₁_pos : 1 ≤ K₁ := by omega
  have hK₂_pos : 1 ≤ K₂ := by omega
  let b_good1 : ℝ := (qR : ℝ) ^ ((2 : ℝ) / K₁) * β ^ ((1 : ℝ) / K₂)
  let b_good2 : ℝ := (qR : ℝ) ^ ((2 : ℝ) / K₁) *
    ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) * α ^ ((1 : ℝ) / (2 * kR)))
  let b_rank : ℝ := ((1 / 2 : ℝ)) ^ ((1 : ℝ) / K₁)
  let b_dual : ℝ := (4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) *
    (4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁) * α ^ ((1 : ℝ) / 2)
  let s : ℕ := n / K₁
  let K₀ : ℕ := n / K₂
  let r : ℕ := n - s
  have hs1 : 1 ≤ s := Nat.div_pos hn_K₁ hK₁_pos
  have hK₀1 : 1 ≤ K₀ := Nat.div_pos hn_K₂ hK₂_pos
  have hK₀_4 : 4 * K₀ ≤ n := (Nat.mul_le_mul_right K₀ hK₂_ge4).trans (Nat.mul_div_le n K₂)
  have hs_4 : 4 * s ≤ n := (Nat.mul_le_mul_right s hK₁_ge4).trans (Nat.mul_div_le n K₁)
  have hK₀_half : 2 * K₀ ≤ n := by omega
  have hKr : K₀ ≤ r := by
    have := div_two_le_sub_sub hs_4 hK₀_4
    change K₀ ≤ n - s
    omega
  have hrn : r ≤ n := Nat.sub_le _ _
  have hr_half : n / 2 ≤ r - K₀ := div_two_le_sub_sub hs_4 hK₀_4
  have hr_half' : n / 2 ≤ r := hr_half.trans (Nat.sub_le _ _)
  have hq2s_le : (qR : ℝ) ^ (2 * s) ≤ ((qR : ℝ) ^ ((2 : ℝ) / K₁)) ^ n := by
    rw [pow_mul]
    refine (one_le_pow_div_le_rpow (one_le_pow₀ hqR1) K₁ hK₁_pos n).trans (le_of_eq ?_)
    congr 1; rw [← Real.rpow_natCast (qR : ℝ) 2, ← Real.rpow_mul hqR_pos.le]; congr 1; ring
  have htv := probTvDist_borderOrbitLaw_le ξ hη0.le hη1.le hη hδ0.le hδ1.le hδ n u r K₀ hKr
  have hqR_exp : (qR : ℝ) ^ ((n - r) + (n + u - r) + 1) =
      (qR : ℝ) ^ (u + 1) * (qR : ℝ) ^ (2 * s) := by
    have : (n - r) + (n + u - r) + 1 = (u + 1) + 2 * s := by
      change (n - (n - s)) + (n + u - (n - s)) + 1 = (u + 1) + 2 * s
      have : s ≤ n := Nat.div_le_self n K₁
      omega
    rw [this, pow_add]
  have hθ_n1 : θ₀ ^ n ≤ C_lin * θ ^ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact (le_mul_of_one_le_left (by positivity) hn1).trans (hlin_bound n)
  have hb1_le : (qR : ℝ) ^ (2 * s) * β ^ (K₀ + 1) ≤ C_lin * θ ^ n := by
    have hβ_lt : β ^ (K₀ + 1) ≤ (β ^ ((1 : ℝ) / K₂)) ^ n := by
      have hlt : n ≤ K₂ * (K₀ + 1) := (Nat.lt_mul_div_succ n hK₂_pos).le
      have hpow : (β ^ ((1 : ℝ) / K₂)) ^ K₂ = β := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1δ_pos.le, one_div_mul_cancel (by positivity),
          Real.rpow_one]
      calc β ^ (K₀ + 1) = (β ^ ((1 : ℝ) / K₂)) ^ (K₂ * (K₀ + 1)) := by rw [pow_mul, hpow]
        _ ≤ (β ^ ((1 : ℝ) / K₂)) ^ n := pow_le_pow_of_le_one (Real.rpow_nonneg h1δ_pos.le _)
            (Real.rpow_le_one h1δ_pos.le h1δ_lt1.le (by positivity)) hlt
    calc (qR : ℝ) ^ (2 * s) * β ^ (K₀ + 1)
        ≤ ((qR : ℝ) ^ ((2 : ℝ) / K₁)) ^ n * (β ^ ((1 : ℝ) / K₂)) ^ n :=
          mul_le_mul hq2s_le hβ_lt (by positivity) (by positivity)
      _ = b_good1 ^ n := (mul_pow _ _ _).symm
      _ ≤ θ₀ ^ n := pow_le_pow_left₀ (by positivity) hb_good1 n
      _ ≤ C_lin * θ ^ n := hθ_n1
  have hchoose_K₀ : (n.choose K₀ : ℝ) ≤ ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂)) ^ n := by
    have h1 := choose_le_exp_div_pow n K₀ hK₀1
    have h2 := exp_mul_div_le_four_mul_exp_mul hK₀1 (Nat.lt_mul_div_succ n hK₂_pos)
    exact (h1.trans (pow_le_pow_left₀ (by positivity) h2 K₀)).trans
      (one_le_pow_div_le_rpow (one_le_four_mul_exp_mul hK₂_pos) K₂ hK₂_pos n)
  have hb2_le : (qR : ℝ) ^ (2 * s) * (r.choose K₀ : ℝ) * α ^ ((r - K₀) / kR) ≤
      α⁻¹ * (C_lin * θ ^ n) := by
    have hch : (r.choose K₀ : ℝ) ≤ (n.choose K₀ : ℝ) := by
      exact_mod_cast Nat.choose_le_choose K₀ hrn
    have hdiv : n / (2 * kR) ≤ (r - K₀) / kR := by
      have := Nat.div_le_div_right (c := kR) hr_half
      rwa [Nat.div_div_eq_div_mul] at this
    have hα_exp : α ^ ((r - K₀) / kR) ≤ α⁻¹ * (α ^ ((1 : ℝ) / (2 * kR))) ^ n := by
      refine (pow_le_pow_of_le_one h1η_pos.le h1η_lt1.le hdiv).trans ?_
      simpa [Nat.cast_mul, Nat.cast_ofNat] using
        pow_div_le_rpow_of_le_one h1η_pos h1η_lt1.le (2 * kR) (by omega) n
    calc (qR : ℝ) ^ (2 * s) * (r.choose K₀ : ℝ) * α ^ ((r - K₀) / kR)
        ≤ ((qR : ℝ) ^ ((2 : ℝ) / K₁)) ^ n *
            ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂)) ^ n *
            (α⁻¹ * (α ^ ((1 : ℝ) / (2 * kR))) ^ n) := by
          refine mul_le_mul
            (mul_le_mul hq2s_le (hch.trans hchoose_K₀) (by positivity) (by positivity))
            hα_exp (by positivity) (by positivity)
      _ = α⁻¹ * b_good2 ^ n := by simp only [b_good2, mul_pow]; ring
      _ ≤ α⁻¹ * θ₀ ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hb_good2 n) (by positivity)
      _ ≤ α⁻¹ * (C_lin * θ ^ n) := mul_le_mul_of_nonneg_left hθ_n1 (by positivity)
  have hrank_le : (2 : ℝ) ^ n * α ^ ((n + u + 1 - r) * (n + 1 - r)) ≤ C_lin * θ ^ n := by
    have hM_le_s : M_cutoff ≤ s := by rw [Nat.le_div_iff_mul_le hK₁_pos]; exact hn_M
    have hs_le_n : s ≤ n := Nat.div_le_self n K₁
    have hexp_le : M_cutoff * (s + 1) ≤ (n + u + 1 - r) * (n + 1 - r) := by
      change M_cutoff * (s + 1) ≤ (n + u + 1 - (n - s)) * (n + 1 - (n - s))
      exact Nat.mul_le_mul (by omega) (by omega)
    have h2_le : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ K₁) ^ (s + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (Nat.lt_mul_div_succ n hK₁_pos).le
    have hα_le : α ^ ((n + u + 1 - r) * (n + 1 - r)) ≤ (α ^ M_cutoff) ^ (s + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one h1η_pos.le h1η_lt1.le hexp_le
    have hb_rank_lt1 : b_rank < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    have h12_le : ((1 / 2 : ℝ)) ^ (s + 1) ≤ b_rank ^ n := by
      have hlt : n ≤ K₁ * (s + 1) := (Nat.lt_mul_div_succ n hK₁_pos).le
      have hpow : b_rank ^ K₁ = (1 / 2 : ℝ) := by
        simp only [b_rank]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          one_div_mul_cancel (by positivity), Real.rpow_one]
      calc ((1 / 2 : ℝ)) ^ (s + 1) = b_rank ^ (K₁ * (s + 1)) := by rw [pow_mul, hpow]
        _ ≤ b_rank ^ n := pow_le_pow_of_le_one (by positivity) hb_rank_lt1.le hlt
    calc (2 : ℝ) ^ n * α ^ ((n + u + 1 - r) * (n + 1 - r))
        ≤ ((2 : ℝ) ^ K₁) ^ (s + 1) * (α ^ M_cutoff) ^ (s + 1) :=
          mul_le_mul h2_le hα_le (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ K₁ * α ^ M_cutoff) ^ (s + 1) := (mul_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ (s + 1) := pow_le_pow_left₀ (by positivity) hM₀_le (s + 1)
      _ ≤ b_rank ^ n := h12_le
      _ ≤ θ₀ ^ n := pow_le_pow_left₀ (by positivity) hb_rank n
      _ ≤ C_lin * θ ^ n := hθ_n1
  have hα_r : α ^ r ≤ α⁻¹ * (α ^ ((1 : ℝ) / 2)) ^ n :=
    (pow_le_pow_of_le_one h1η_pos.le h1η_lt1.le hr_half').trans
      (pow_div_le_rpow_of_le_one h1η_pos h1η_lt1.le 2 (by norm_num) n)
  have hge1_qK₂ : (1 : ℝ) ≤ 4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ) :=
    one_le_four_mul_exp_mul_mul (by omega) hK₂_pos
  have hsum_n_le : ∑ k ∈ Finset.Icc 1 K₀, (n.choose k : ℝ) * (qR : ℝ) ^ k ≤
      (n : ℝ) * ((4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂)) ^ n := by
    have hterm : ∀ k ∈ Finset.Icc 1 K₀, (n.choose k : ℝ) * (qR : ℝ) ^ k ≤
        (4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ K₀ := by
      intro k hk
      have hkK₀ : k ≤ K₀ := (Finset.mem_Icc.mp hk).2
      have hch : (n.choose k : ℝ) ≤ (n.choose K₀ : ℝ) := by
        exact_mod_cast choose_le_choose_of_two_mul_le hkK₀ hK₀_half
      have hq : (qR : ℝ) ^ k ≤ (qR : ℝ) ^ K₀ := pow_le_pow_right₀ hqR1 hkK₀
      have h1 := choose_le_exp_div_pow n K₀ hK₀1
      have h2 := exp_mul_div_le_four_mul_exp_mul hK₀1 (Nat.lt_mul_div_succ n hK₂_pos)
      calc (n.choose k : ℝ) * (qR : ℝ) ^ k
          ≤ (n.choose K₀ : ℝ) * (qR : ℝ) ^ K₀ := mul_le_mul hch hq (by positivity) (by positivity)
        _ ≤ (4 * Real.exp 1 * (K₂ : ℝ)) ^ K₀ * (qR : ℝ) ^ K₀ :=
            mul_le_mul_of_nonneg_right (h1.trans (pow_le_pow_left₀ (by positivity) h2 K₀))
              (by positivity)
        _ = (4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ K₀ := by rw [← mul_pow]; congr 1; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hK₀_n : ((K₀ + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : K₀ + 1 - 1 ≤ n)
    exact mul_le_mul hK₀_n (one_le_pow_div_le_rpow hge1_qK₂ K₂ hK₂_pos n)
      (by positivity) (by positivity)
  have hleft_le : (∑ k ∈ Finset.Icc 1 K₀, (n.choose k : ℝ) * (qR : ℝ) ^ k) *
        ((n + u).choose r : ℝ) * α ^ r ≤
      (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * α⁻¹ * (C_lin * θ ^ n) := by
    have hch_nu : ((n + u).choose r : ℝ) ≤
        (4 * Real.exp 1 * (K₁ : ℝ)) ^ u *
          ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n := by
      have hs_le_n : s ≤ n := Nat.div_le_self n K₁
      have heq : (n + u).choose r = (n + u).choose (u + s) := by
        rw [← Nat.choose_symm (hrn.trans (Nat.le_add_right n u))]
        congr 1; change n + u - (n - s) = u + s; omega
      rw [heq]
      have hu_le_s : u ≤ s := by rw [Nat.le_div_iff_mul_le hK₁_pos]; exact hn_u₁
      have h1 := choose_le_exp_div_pow (n + u) (u + s) (by omega)
      have h2 := exp_mul_add_div_le_four_mul_exp_mul hs1 hK₁_pos hu_le_s
        (Nat.lt_mul_div_succ n hK₁_pos)
      have hpow_le := h1.trans (pow_le_pow_left₀ (by positivity) h2 (u + s))
      rw [pow_add] at hpow_le
      exact hpow_le.trans (mul_le_mul_of_nonneg_left
        (one_le_pow_div_le_rpow (one_le_four_mul_exp_mul hK₁_pos) K₁ hK₁_pos n) (by positivity))
    calc (∑ k ∈ Finset.Icc 1 K₀, (n.choose k : ℝ) * (qR : ℝ) ^ k) * ((n + u).choose r : ℝ) * α ^ r
        ≤ ((n : ℝ) * ((4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂)) ^ n) *
            ((4 * Real.exp 1 * (K₁ : ℝ)) ^ u *
              ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n) *
            (α⁻¹ * (α ^ ((1 : ℝ) / 2)) ^ n) := by
          refine mul_le_mul (mul_le_mul hsum_n_le hch_nu (by positivity) (by positivity))
            hα_r (by positivity) (by positivity)
      _ = (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * α⁻¹ * ((n : ℝ) * b_dual ^ n) := by
          simp only [b_dual, mul_pow]; ring
      _ ≤ (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * α⁻¹ * ((n : ℝ) * θ₀ ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hb_dual n) (by positivity)) (by positivity)
      _ ≤ (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * α⁻¹ * (C_lin * θ ^ n) :=
          mul_le_mul_of_nonneg_left (hlin_bound n) (by positivity)
  have hright_le : (∑ k ∈ Finset.Icc 1 K₀, ((n + u).choose k : ℝ) * (qR : ℝ) ^ k) *
        (n.choose r : ℝ) * α ^ r ≤ α⁻¹ * (C_lin * θ ^ n) := by
    have hsum_nu : ∑ k ∈ Finset.Icc 1 K₀, ((n + u).choose k : ℝ) * (qR : ℝ) ^ k ≤
        (n : ℝ) * ((4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂)) ^ n := by
      have hu_le : u ≤ K₀ := by rw [Nat.le_div_iff_mul_le hK₂_pos]; exact hn_u₂
      have hterm : ∀ k ∈ Finset.Icc 1 K₀, ((n + u).choose k : ℝ) * (qR : ℝ) ^ k ≤
          (4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ K₀ := by
        intro k hk
        have hkK₀ : k ≤ K₀ := (Finset.mem_Icc.mp hk).2
        have hch : ((n + u).choose k : ℝ) ≤ ((n + u).choose K₀ : ℝ) := by
          exact_mod_cast choose_le_choose_of_two_mul_le hkK₀ (hK₀_half.trans (Nat.le_add_right n u))
        have hq : (qR : ℝ) ^ k ≤ (qR : ℝ) ^ K₀ := pow_le_pow_right₀ hqR1 hkK₀
        have h1 := choose_le_exp_div_pow (n + u) K₀ hK₀1
        have h2 := exp_mul_add_div_le_four_mul_exp_mul' hK₀1 hK₂_pos hu_le
          (Nat.lt_mul_div_succ n hK₂_pos)
        calc ((n + u).choose k : ℝ) * (qR : ℝ) ^ k
            ≤ ((n + u).choose K₀ : ℝ) * (qR : ℝ) ^ K₀ :=
              mul_le_mul hch hq (by positivity) (by positivity)
          _ ≤ (4 * Real.exp 1 * (K₂ : ℝ)) ^ K₀ * (qR : ℝ) ^ K₀ :=
              mul_le_mul_of_nonneg_right (h1.trans (pow_le_pow_left₀ (by positivity) h2 K₀))
                (by positivity)
          _ = (4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ K₀ := by rw [← mul_pow]; congr 1; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hK₀_n : ((K₀ + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : K₀ + 1 - 1 ≤ n)
      exact mul_le_mul hK₀_n (one_le_pow_div_le_rpow hge1_qK₂ K₂ hK₂_pos n)
        (by positivity) (by positivity)
    have hch_n : (n.choose r : ℝ) ≤ ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n := by
      have hs_le_n : s ≤ n := Nat.div_le_self n K₁
      have hnr_eq : n - r = s := by change n - (n - s) = s; omega
      rw [← Nat.choose_symm hrn, hnr_eq]
      have h1 := choose_le_exp_div_pow n s hs1
      have h2 := exp_mul_div_le_four_mul_exp_mul hs1 (Nat.lt_mul_div_succ n hK₁_pos)
      exact (h1.trans (pow_le_pow_left₀ (by positivity) h2 s)).trans
        (one_le_pow_div_le_rpow (one_le_four_mul_exp_mul hK₁_pos) K₁ hK₁_pos n)
    calc (∑ k ∈ Finset.Icc 1 K₀, ((n + u).choose k : ℝ) * (qR : ℝ) ^ k) * (n.choose r : ℝ) * α ^ r
        ≤ ((n : ℝ) * ((4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂)) ^ n) *
            ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n *
            (α⁻¹ * (α ^ ((1 : ℝ) / 2)) ^ n) :=
          mul_le_mul (mul_le_mul hsum_nu hch_n (by positivity) (by positivity))
            hα_r (by positivity) (by positivity)
      _ = α⁻¹ * ((n : ℝ) * b_dual ^ n) := by simp only [b_dual, mul_pow]; ring
      _ ≤ α⁻¹ * ((n : ℝ) * θ₀ ^ n) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hb_dual n) (by positivity)) (by positivity)
      _ ≤ α⁻¹ * (C_lin * θ ^ n) := mul_le_mul_of_nonneg_left (hlin_bound n) (by positivity)
  calc probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u)
      ≤ (qR : ℝ) ^ (u + 1) * ((qR : ℝ) ^ (2 * s) * β ^ (K₀ + 1)) +
          (qR : ℝ) ^ (u + 1) * ((qR : ℝ) ^ (2 * s) * (r.choose K₀ : ℝ) * α ^ ((r - K₀) / kR)) +
          (2 : ℝ) ^ n * α ^ ((n + u + 1 - r) * (n + 1 - r)) +
          (∑ k ∈ Finset.Icc 1 K₀, (n.choose k : ℝ) * (qR : ℝ) ^ k) *
            ((n + u).choose r : ℝ) * α ^ r +
          (∑ k ∈ Finset.Icc 1 K₀, ((n + u).choose k : ℝ) * (qR : ℝ) ^ k) *
            (n.choose r : ℝ) * α ^ r := by
        refine htv.trans (le_of_eq ?_); rw [hqR_exp]; ring
    _ ≤ (qR : ℝ) ^ (u + 1) * (C_lin * θ ^ n) +
          (qR : ℝ) ^ (u + 1) * (α⁻¹ * (C_lin * θ ^ n)) +
          (C_lin * θ ^ n) +
          (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * α⁻¹ * (C_lin * θ ^ n) +
          α⁻¹ * (C_lin * θ ^ n) := by
        refine add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hb1_le (by positivity))
          (mul_le_mul_of_nonneg_left hb2_le (by positivity))) hrank_le) hleft_le) hright_le
    _ = ((qR : ℝ) ^ (u + 1) * (1 + α⁻¹) + 1 +
          (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * α⁻¹ + α⁻¹) * (C_lin * θ ^ n) := by ring

/-- Exponential bordered unitriangular orbit mixing under `NotSupportedOnAddSubgroupCoset ξ`. -/
theorem exists_theta_probTvDist_unitriangularOrbit_border_le_of_addSubgroup
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ]
    (hξ : NotSupportedOnAddSubgroupCoset ξ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ u : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) ≤ C * θ ^ n := by
  classical
  let : Fintype R := Fintype.ofFinite R
  obtain ⟨η, ⟨hη0, hη1⟩, hη⟩ := exists_coset_bound_of_notSupportedOnAddSubgroupCoset hξ
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hδ⟩ := exists_character_bound_of_notSupportedOnAddSubgroupCoset hξ
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
  have h1η_lt1 : 1 - η < 1 := sub_lt_self _ hη0
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1δ_lt1 : 1 - δ < 1 := sub_lt_self _ hδ0
  set α : ℝ := 1 - η
  set β : ℝ := 1 - δ
  let qR : ℕ := Nat.card R
  have hqR2 : 2 ≤ qR := by
    rw [show qR = Fintype.card R from Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hqR_pos : (0 : ℝ) < (qR : ℝ) := by positivity
  have hqR1 : (1 : ℝ) ≤ (qR : ℝ) := by exact_mod_cast (by omega : 1 ≤ qR)
  let kR : ℕ := Nat.clog 2 qR
  have hkR1 : 1 ≤ kR := by
    by_contra h0
    have hk0 : Nat.clog 2 qR = 0 := by omega
    have hclog := Nat.le_pow_clog (by norm_num : 1 < 2) qR
    rw [hk0, pow_zero] at hclog; omega
  let Mpow : ℕ := max 8 (4 * kR)
  obtain ⟨K₂, hK₂_ge4, hK₂_lt⟩ := exists_nat_const_mul_pow_lt_one
    (C := 4 * Real.exp 1 * (qR : ℝ)) (by positivity) h1η_pos.le h1η_lt1 Mpow 4
  have hK₂_pos : 1 ≤ K₂ := by omega
  let rmax : ℝ := max α β
  have hrmax_pos : 0 < rmax := lt_max_of_lt_left h1η_pos
  have hrmax_lt1 : rmax < 1 := max_lt h1η_lt1 h1δ_lt1
  let Epow : ℕ := max (8 * kR) (2 * K₂)
  have htend_E : Filter.Tendsto (fun K : ℕ ↦ (qR : ℝ) ^ Epow * rmax ^ K) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax_pos.le hrmax_lt1).const_mul
      ((qR : ℝ) ^ Epow)
  rw [Metric.tendsto_atTop] at htend_E
  obtain ⟨N_E, hN_E⟩ := htend_E 1 zero_lt_one
  obtain ⟨K₁, hK₁_ge, hK₁_lt_exp⟩ := exists_nat_const_mul_pow_lt_one
    (C := 4 * Real.exp 1) (by positivity) h1η_pos.le h1η_lt1 8 (max 4 N_E)
  have hK₁_ge4 : 4 ≤ K₁ := le_trans (le_max_left _ _) hK₁_ge
  have hK₁_pos : 1 ≤ K₁ := by omega
  have hK₁_lt_E : (qR : ℝ) ^ Epow * rmax ^ K₁ < 1 := by
    have hlt := hN_E K₁ (le_trans (le_max_right _ _) hK₁_ge)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have htend_M0 : Filter.Tendsto (fun M : ℕ ↦ (2 : ℝ) ^ K₁ * α ^ M) Filter.atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h1η_pos.le h1η_lt1).const_mul ((2 : ℝ) ^ K₁)
  rw [Metric.tendsto_atTop] at htend_M0
  obtain ⟨M₀, hM₀⟩ := htend_M0 (1 / 2) (by norm_num)
  have hM₀_le : (2 : ℝ) ^ K₁ * α ^ max 1 M₀ ≤ 1 / 2 := by
    have hlt := hM₀ (max 1 M₀) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt.le
  let M_cutoff : ℕ := max 1 M₀
  let b_good1 : ℝ := (qR : ℝ) ^ ((2 : ℝ) / K₁) * β ^ ((1 : ℝ) / K₂)
  let b_good2 : ℝ := (qR : ℝ) ^ ((2 : ℝ) / K₁) *
    ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) * α ^ ((1 : ℝ) / (2 * kR)))
  let b_rank : ℝ := ((1 / 2 : ℝ)) ^ ((1 : ℝ) / K₁)
  let b_dual : ℝ := (4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) *
    (4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁) * α ^ ((1 : ℝ) / 2)
  have hb_good1_lt1 : b_good1 < 1 := by
    have h := rpow_mul_rpow_lt_one (a := (qR : ℝ)) (b := β) (p₁ := 2) (p₂ := 1)
      hqR_pos h1δ_pos hK₁_pos hK₂_pos (calc
        (qR : ℝ) ^ (2 * K₂) * β ^ (1 * K₁)
            ≤ (qR : ℝ) ^ Epow * rmax ^ K₁ := by
              rw [one_mul]
              exact mul_le_mul (pow_le_pow_right₀ hqR1 (le_max_right _ _))
                (pow_le_pow_left₀ h1δ_pos.le (le_max_right _ _) _) (by positivity) (by positivity)
        _ < 1 := hK₁_lt_E)
    simpa [b_good1] using h
  have hge1_qK₂ : (1 : ℝ) ≤ 4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ) :=
    one_le_four_mul_exp_mul_mul (by omega) hK₂_pos
  have hK₂_half_lt :
      (4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) * α ^ ((1 : ℝ) / (4 * kR)) < 1 := by
    have hle_q : 4 * Real.exp 1 * (K₂ : ℝ) ≤ 4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hqR1) (by positivity)
    have h := rpow_mul_rpow_lt_one (a := 4 * Real.exp 1 * (K₂ : ℝ)) (b := α)
      (p₁ := 1) (p₂ := 1) (K₁ := K₂) (K₂ := 4 * kR)
      (by positivity) h1η_pos hK₂_pos (by omega) (calc
        (4 * Real.exp 1 * (K₂ : ℝ)) ^ (1 * (4 * kR)) * α ^ (1 * K₂)
            ≤ (4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ Mpow * α ^ K₂ := by
              rw [one_mul, one_mul]
              exact mul_le_mul_of_nonneg_right
                ((pow_le_pow_left₀ (by positivity) hle_q _).trans
                  (pow_le_pow_right₀ hge1_qK₂ (le_max_right 8 (4 * kR))))
                (by positivity)
        _ < 1 := by simpa [mul_assoc] using hK₂_lt)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have hb_good2_lt1 : b_good2 < 1 := by
    have hsub : (4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) * α ^ ((1 : ℝ) / (2 * kR)) <
        α ^ ((1 : ℝ) / (4 * kR)) := by
      have hsplit : α ^ ((1 : ℝ) / (2 * kR)) =
          α ^ ((1 : ℝ) / (4 * kR)) * α ^ ((1 : ℝ) / (4 * kR)) := by
        rw [← Real.rpow_add h1η_pos]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      exact mul_lt_of_lt_one_left (by positivity) hK₂_half_lt
    refine (mul_lt_mul_of_pos_left hsub (by positivity)).trans ?_
    have h := rpow_mul_rpow_lt_one (a := (qR : ℝ)) (b := α)
      (p₁ := 2) (p₂ := 1) (K₁ := K₁) (K₂ := 4 * kR)
      hqR_pos h1η_pos hK₁_pos (by omega) (calc
        (qR : ℝ) ^ (2 * (4 * kR)) * α ^ (1 * K₁)
            ≤ (qR : ℝ) ^ Epow * rmax ^ K₁ := by
              rw [one_mul, show 2 * (4 * kR) = 8 * kR from by ring]
              exact mul_le_mul (pow_le_pow_right₀ hqR1 (le_max_left _ _))
                (pow_le_pow_left₀ h1η_pos.le (le_max_left _ _) _) (by positivity) (by positivity)
        _ < 1 := hK₁_lt_E)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have hb_rank_lt1 : b_rank < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hb_dual_lt1 : b_dual < 1 := by
    have hb1 : (4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) * α ^ ((1 : ℝ) / 8) < 1 := by
      have h := rpow_mul_rpow_lt_one (a := 4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) (b := α)
        (p₁ := 1) (p₂ := 1) (K₁ := K₂) (K₂ := 8)
        (by positivity) h1η_pos hK₂_pos (by norm_num) (by
          rw [one_mul, one_mul]
          calc (4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ 8 * α ^ K₂
              ≤ (4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ Mpow * α ^ K₂ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hge1_qK₂ (le_max_left 8 (4 * kR)))
                  (by positivity)
            _ < 1 := by simpa [mul_assoc] using hK₂_lt)
      simpa using h
    have hb2 : (4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁) * α ^ ((1 : ℝ) / 8) < 1 := by
      have h := rpow_mul_rpow_lt_one (a := 4 * Real.exp 1 * (K₁ : ℝ)) (b := α)
        (p₁ := 1) (p₂ := 1) (K₁ := K₁) (K₂ := 8)
        (by positivity) h1η_pos hK₁_pos (by norm_num) (by simpa [one_mul] using hK₁_lt_exp)
      simpa using h
    have hsplit : α ^ ((1 : ℝ) / 2) =
        α ^ ((1 : ℝ) / 8) * α ^ ((1 : ℝ) / 8) * α ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add h1η_pos, ← Real.rpow_add h1η_pos]; congr 1; norm_num
    have ha4 : α ^ ((1 : ℝ) / 4) < 1 := Real.rpow_lt_one h1η_pos.le h1η_lt1 (by norm_num)
    calc b_dual =
          ((4 * Real.exp 1 * (qR : ℝ) * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) * α ^ ((1 : ℝ) / 8)) *
            ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁) * α ^ ((1 : ℝ) / 8)) *
            α ^ ((1 : ℝ) / 4) := by dsimp only [b_dual]; rw [hsplit]; ring
      _ < 1 * 1 * 1 :=
          mul_lt_mul'' (mul_lt_mul'' hb1 hb2 (by positivity) (by positivity))
            ha4 (by positivity) (by positivity)
      _ = 1 := by norm_num
  let θ₀ : ℝ := max (max b_good1 b_good2) (max b_rank b_dual)
  have hθ₀_pos : 0 < θ₀ := lt_max_of_lt_left (lt_max_of_lt_left (by positivity))
  have hθ₀_lt1 : θ₀ < 1 :=
    max_lt (max_lt hb_good1_lt1 hb_good2_lt1) (max_lt hb_rank_lt1 hb_dual_lt1)
  let θ : ℝ := (1 + θ₀) / 2
  have hθ_gt0 : 0 < θ := by dsimp only [θ]; linarith only [hθ₀_pos]
  have hθ_pos : 0 ≤ θ := hθ_gt0.le
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith only [hθ₀_lt1]
  have hθ₀_lt_θ : θ₀ < θ := by dsimp only [θ]; linarith only [hθ₀_lt1]
  have htend_lin : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (θ₀ / θ) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (div_nonneg hθ₀_pos.le hθ_gt0.le)
      ((div_lt_one hθ_gt0).mpr hθ₀_lt_θ)
  rw [Metric.tendsto_atTop] at htend_lin
  obtain ⟨N_lin, hN_lin⟩ := htend_lin 1 zero_lt_one
  let C_lin : ℝ := max 1 (∑ i ∈ Finset.range (N_lin + 1), (i : ℝ))
  have hlin_bound : ∀ n : ℕ, (n : ℝ) * θ₀ ^ n ≤ C_lin * θ ^ n := by
    intro n
    by_cases hn : n ≤ N_lin
    · have hle : (n : ℝ) ≤ C_lin :=
        (Finset.single_le_sum (f := fun i : ℕ ↦ (i : ℝ)) (fun i _ ↦ Nat.cast_nonneg i)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
      exact mul_le_mul hle (pow_le_pow_left₀ hθ₀_pos.le hθ₀_lt_θ.le n) (by positivity)
        (le_trans zero_le_one (le_max_left _ _))
    · have hlt := hN_lin n (not_lt.mp (by omega))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_pow,
        mul_div_assoc', div_lt_one (pow_pos hθ_gt0 n)] at hlt
      exact hlt.le.trans (le_mul_of_one_le_left (pow_nonneg hθ_pos n) (le_max_left _ _))
  refine ⟨θ, hθ_pos, hθ_lt1, fun u ↦ ?_⟩
  let N₀ : ℕ := max (max K₁ K₂) (max (M_cutoff * K₁) (max (u * K₁) (u * K₂)))
  let C_u : ℝ := (qR : ℝ) ^ (u + 1) * (1 + α⁻¹) + 1 +
    (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * α⁻¹ + α⁻¹
  let C : ℝ := max (C_u * C_lin) ((θ ^ N₀)⁻¹)
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · have hn_K₁ : K₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_K₂ : K₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_M : M_cutoff * K₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_u₁ : u * K₁ ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hn_u₂ : u * K₂ ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hgood := probTvDist_borderOrbitLaw_large_n_le ξ hη0 hη1 hη hδ0 hδ1 hδ
      hK₁_ge4 hK₂_ge4 hM₀_le hθ₀_pos hlin_bound
      (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))
      u n hn_K₁ hn_K₂ hn_M hn_u₁ hn_u₂
    exact hgood.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hθ_pos n))
  · have hlt : n ≤ N₀ := (not_le.mp hn).le
    have hpow_le : θ ^ N₀ ≤ θ ^ n := pow_le_pow_of_le_one hθ_pos hθ_lt1.le hlt
    have hpos_pow : 0 < θ ^ N₀ := pow_pos hθ_gt0 N₀
    calc probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u)
        ≤ 1 := probTvDist_le_one _ _
      _ = (θ ^ N₀)⁻¹ * θ ^ N₀ := (inv_mul_cancel₀ hpos_pow.ne').symm
      _ ≤ (θ ^ N₀)⁻¹ * θ ^ n := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ C * θ ^ n := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hθ_pos n)

end AddSubgroupOrbitMixing

end Papers.arxiv_2609_10894
