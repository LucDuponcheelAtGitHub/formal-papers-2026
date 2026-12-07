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

public import Papers.arxiv_2609_10894.AddSubgroupOrbitMixing
public import Papers.arxiv_2609_10894.IdealSubringGoodMatrix

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real

/-!
# Exponential Total-Variation Orbit Mixing for Bordered Random Matrices

Exponential total-variation mixing bound (Equation (2.2) of `arXiv:2609.10894v1`) comparing the
unitriangular orbit law of an `(n + 1) × (n + u + 1)` matrix with i.i.d. entries `~ ξ` against the
orbit law when the right/bottom border `(v, w, c)` is replaced by an independent uniform border,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_10894.exists_theta_probTvDist_unitriangularOrbit_border_le`: exponential
  total-variation mixing bound with rate `θ ∈ [0, 1)` depending only on `(R, ξ)`, proved under
  the sharp non-concentration condition `NotSupportedOnIdealOrUnitSubringCoset ξ` (re-exporting
  `iidBorderOrbitLaw`, `unifBorderOrbitLaw`, and `AddSubgroupOrbitMixing` bridges).

## Source correspondence

* Nikita Lvov, *A dynamic point of view on universality for random matrices over finite local
  rings* (`arXiv:2609.10894v1`, `ErgodicUniversalityFinal.tex`), Section 2, Equation (2.2)
  (lines 233–253): `exists_theta_probTvDist_unitriangularOrbit_border_le`.

## Formalization Notes

* On the left factor of `unitriangularOrbitMap`, the upper-unitriangular group acts by transpose
  (`Lᵀ M U`), which is required for the border-elimination identity
  `unitriangularAction_borderElim_borderMat` and hence for Equation (2.2) (lines 233–253).
* We make explicit `[CommRing R]` and require the sharp non-concentration hypothesis
  `NotSupportedOnIdealOrUnitSubringCoset ξ` (avoiding translates of proper ideals and unit
  multiples of proper unital subrings).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2609_10894

/-! ### Exponential total-variation orbit mixing theorem -/

section OrbitMixing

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

private lemma probTvDist_borderOrbitLaw_H0_le {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀)
    (hSub : ∀ S : Subring R, S ≠ ⊤ → ¬ (H₀ ≤ S.toAddSubgroup)) {c₀ : R}
    (hH₀_eq1 : ξ ((c₀ + ·) '' (H₀ : Set R)) = 1)
    {η₀ δ₀ : ℝ} (hη₀0 : 0 ≤ η₀) (hη₀1 : η₀ ≤ 1)
    (hη₀ : ∀ (K : AddSubgroup R), K ≤ H₀ → K ≠ H₀ → ∀ c : R,
      ξ.real ((c + ·) '' (K : Set R)) ≤ 1 - η₀)
    (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1)
    (hδ₀ : ∀ χ : AddChar R ℂ, (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ r : R, (χ r : ℂ) ∂ξ‖ ≤ 1 - δ₀)
    {n u r K₀ E : ℕ} (hKr : K₀ ≤ r) (hE_pos : 1 ≤ E)
    (hE_base : (40 * (Nat.card R : ℝ)) ^ 2 ≤ (6 / 5 : ℝ) ^ E)
    (hr_eps : Nat.card R * E ≤ r)
    (hr_delta : (Nat.card R : ℝ) * (1 - δ₀) ^ (r / (Nat.card R * E)) ≤ 1 / 20)
    (hr_det : (2 : ℝ) ^ (Nat.card R + 1) * (246 / 320 : ℝ) ^ r ≤ 1)
    (hK₀_le : K₀ ≤ r / E) :
    probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) ≤
      (Nat.card R : ℝ) ^ ((n - r) + (n + u - r) + 1) *
        ((1 - δ₀) ^ (K₀ + 1) +
          (Nat.choose r K₀ : ℝ) * (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀))) +
      ((2 : ℝ) ^ n * (1 - η₀) ^ ((n + u + 1 - r) * (n + 1 - r)) +
        2 * ((n.choose r : ℝ) * ((n + u).choose r : ℝ) * (r.choose K₀ : ℝ) * (Nat.card R : ℝ) *
          ((2 : ℝ) ^ (Nat.card R + 1) * (5166 / 6400 : ℝ) ^ r)) +
        (n.choose r : ℝ) * ((n + u).choose r : ℝ) * (r.choose K₀ : ℝ) *
          ((Nat.card R : ℝ) ^ (n - r) + (Nat.card R : ℝ) ^ (n + u - r)) *
          (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀))) := by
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
    rw [Measure.prod_apply (hmeasF (measurableSet_singleton y))]; rfl
  have hbind : probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) ≤
      ∑ x : Fin n × Fin (n + u) → R,
        μ_mat.real {x} * probTvDist (μ_iid.map (F x)) (μ_unif.map (F x)) := by
    have hmeasFx : ∀ x, Measurable (F x) := fun _ _ _ ↦ (Set.toFinite _).measurableSet
    have : ∀ x, IsProbabilityMeasure (μ_iid.map (F x)) :=
      fun x ↦ (Measure.isProbabilityMeasure_map_iff (hmeasFx x).aemeasurable).mpr inferInstance
    have : ∀ x, IsProbabilityMeasure (μ_unif.map (F x)) :=
      fun x ↦ (Measure.isProbabilityMeasure_map_iff (hmeasFx x).aemeasurable).mpr inferInstance
    rw [iidBorderOrbitLaw_def, unifBorderOrbitLaw_def, hmap_bind μ_iid, hmap_bind μ_unif]
    simpa [probTvDist_self] using probTvDist_bind_le μ_mat μ_mat
      (fun x ↦ μ_iid.map (F x)) (fun x ↦ μ_unif.map (F x))
  let B_good : ℝ := (Nat.card R : ℝ) ^ ((n - r) + (n + u - r) + 1) *
    ((1 - δ₀) ^ (K₀ + 1) +
      (Nat.choose r K₀ : ℝ) * (1 - η₀) ^ ((r / 4) / Nat.clog 2 (Nat.card H₀)))
  have hsum_le : (∑ x : Fin n × Fin (n + u) → R,
        μ_mat.real {x} * probTvDist (μ_iid.map (F x)) (μ_unif.map (F x))) ≤
      B_good + μ_mat.real {x | ¬ IsGoodMatrixForH0 H₀ (matOfPair x) r K₀} := by
    calc ∑ x : Fin n × Fin (n + u) → R,
          μ_mat.real {x} * probTvDist (μ_iid.map (F x)) (μ_unif.map (F x))
        ≤ ∑ x : Fin n × Fin (n + u) → R,
            μ_mat.real {x} *
              (B_good + if ¬ IsGoodMatrixForH0 H₀ (matOfPair x) r K₀ then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          by_cases hx : IsGoodMatrixForH0 H₀ (matOfPair x) r K₀
          · simp only [hx, not_true_eq_false, ↓reduceIte, add_zero]
            exact probTvDist_cond_goodMatrixForH0_le ξ h1H₀ hH₀_eq1 hη₀0 hη₀1 hη₀ hδ₀0.le hδ₀1.le
              hδ₀ hKr (matOfPair x) hx
          · simp only [hx, not_false_eq_true, ↓reduceIte]
            exact (probTvDist_le_one _ _).trans (le_add_of_nonneg_left (by positivity))
      _ = B_good + μ_mat.real {x | ¬ IsGoodMatrixForH0 H₀ (matOfPair x) r K₀} := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          have hμ1 : ∑ x : Fin n × Fin (n + u) → R, μ_mat.real {x} = 1 := by
            dsimp only [μ_mat]; rw [iidMatMeasure_def]; exact sum_pi_real_univ ξ
          rw [hμ1, one_mul]; congr 1
          rw [measureReal_eq_sum_filter, Finset.sum_filter]
          exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  have hbad := prob_not_isGoodMatrixForH0_le ξ h1H₀ hSub hH₀_eq1 hη₀0 hη₀1 hη₀ hδ₀0 hδ₀1 hδ₀
    hKr hE_pos hE_base hr_eps hr_delta hr_det hK₀_le (n := n) (m := n + u)
  exact hbind.trans (hsum_le.trans (add_le_add le_rfl hbad))

private lemma probTvDist_borderOrbitLaw_H0_large_n_le
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    {H₀ : AddSubgroup R} (h1H₀ : (1 : R) ∈ H₀)
    (hSub : ∀ S : Subring R, S ≠ ⊤ → ¬ (H₀ ≤ S.toAddSubgroup)) {c₀ : R}
    (hH₀_eq1 : ξ ((c₀ + ·) '' (H₀ : Set R)) = 1)
    {η₀ δ₀ : ℝ} (hη₀0 : 0 < η₀) (hη₀1 : η₀ < 1)
    (hη₀ : ∀ (K : AddSubgroup R), K ≤ H₀ → K ≠ H₀ → ∀ c : R,
      ξ.real ((c + ·) '' (K : Set R)) ≤ 1 - η₀)
    (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ < 1)
    (hδ₀ : ∀ χ : AddChar R ℂ, (∃ h ∈ H₀, χ h ≠ 1) → ‖∫ r : R, (χ r : ℂ) ∂ξ‖ ≤ 1 - δ₀)
    {E K₁ M_cutoff : ℕ} (hE_ge2 : 2 ≤ E) (hK₁_ge4 : 4 ≤ K₁)
    (hE_base : (40 * (Nat.card R : ℝ)) ^ 2 ≤ (6 / 5 : ℝ) ^ E)
    (hM₀_le : (2 : ℝ) ^ K₁ * (1 - η₀) ^ M_cutoff ≤ 1 / 2)
    {θ : ℝ} (hb_good1 : (Nat.card R : ℝ) ^ ((2 : ℝ) / K₁) * (1 - δ₀) ^ ((1 : ℝ) / (2 * E)) ≤ θ)
    (hb_good2 : (Nat.card R : ℝ) ^ ((2 : ℝ) / K₁) *
      (4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E)) *
      (1 - η₀) ^ ((1 : ℝ) / (8 * Nat.clog 2 (Nat.card H₀))) ≤ θ)
    (hb_rank : ((1 / 2 : ℝ)) ^ ((1 : ℝ) / K₁) ≤ θ)
    (hb_hit : (4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) *
      (4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E)) *
      (5166 / 6400 : ℝ) ^ ((1 : ℝ) / 2) ≤ θ)
    (hb_dual : (4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) *
      (Nat.card R : ℝ) ^ ((1 : ℝ) / K₁) *
      (4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E)) *
      (1 - η₀) ^ ((1 : ℝ) / (8 * Nat.clog 2 (Nat.card H₀))) ≤ θ)
    (u n : ℕ) (hn_K₁ : K₁ ≤ n) (hn_K₂ : 2 * E ≤ n) (hn_M : M_cutoff * K₁ ≤ n)
    (hn_u₁ : u * K₁ ≤ n) (hn_eps : 2 * (Nat.card R * E) ≤ n)
    (hn_delta : (Nat.card R : ℝ) * (1 - δ₀) ^ ((n - n / K₁) / (Nat.card R * E)) ≤ 1 / 20)
    (hn_det : (2 : ℝ) ^ (Nat.card R + 1) * (246 / 320 : ℝ) ^ (n - n / K₁) ≤ 1) :
    let qR := Nat.card R
    let α := 1 - η₀
    let γ : ℝ := 5166 / 6400
    let C_u : ℝ := (qR : ℝ) ^ (u + 1) * (1 + α⁻¹) + 1 +
      2 * (qR : ℝ) * (2 : ℝ) ^ (qR + 1) * γ⁻¹ * (4 * Real.exp 1 * (K₁ : ℝ)) ^ u +
      (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * (1 + (qR : ℝ) ^ u) * α⁻¹
    probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) ≤ C_u * θ ^ n := by
  classical
  let : Fintype R := Fintype.ofFinite R
  set α : ℝ := 1 - η₀
  set β : ℝ := 1 - δ₀
  set γ : ℝ := 5166 / 6400
  have h1η_pos : 0 < α := sub_pos.mpr hη₀1
  have h1η_lt1 : α < 1 := sub_lt_self _ hη₀0
  have h1δ_pos : 0 < β := sub_pos.mpr hδ₀1
  have h1δ_lt1 : β < 1 := sub_lt_self _ hδ₀0
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hγ_lt1 : γ < 1 := by norm_num [γ]
  let qR : ℕ := Nat.card R
  have hqR_pos : (0 : ℝ) < (qR : ℝ) := by exact_mod_cast Nat.card_pos (α := R)
  have hqR1 : (1 : ℝ) ≤ (qR : ℝ) := by exact_mod_cast Nat.card_pos (α := R)
  have h2H₀ : 2 ≤ Nat.card H₀ := card_addSubgroup_ge_two_of_one_mem H₀ h1H₀
  let cH : ℕ := Nat.clog 2 (Nat.card H₀)
  have hcH1 : 1 ≤ cH := by
    by_contra h0
    have hk0 : Nat.clog 2 (Nat.card H₀) = 0 := by omega
    have hclog := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.card H₀)
    rw [hk0, pow_zero] at hclog; omega
  let K₂ : ℕ := 2 * E
  have hE_pos : 1 ≤ E := by omega
  have hK₁_pos : 1 ≤ K₁ := by omega
  have hK₂_pos : 1 ≤ K₂ := by omega
  have hK₂_ge4 : 4 ≤ K₂ := by omega
  let s : ℕ := n / K₁
  let K₀ : ℕ := n / K₂
  let r : ℕ := n - s
  have hs1 : 1 ≤ s := Nat.div_pos hn_K₁ hK₁_pos
  have hK₀1 : 1 ≤ K₀ := Nat.div_pos hn_K₂ hK₂_pos
  have hs_4 : 4 * s ≤ n := (Nat.mul_le_mul_right s hK₁_ge4).trans (Nat.mul_div_le n K₁)
  have h2r : n ≤ 2 * r := by change n ≤ 2 * (n - s); omega
  have hr_half : n / 2 ≤ r := by change n / 2 ≤ n - s; omega
  have hqE : qR * E ≤ n / 2 :=
    Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by rw [mul_comm]; exact hn_eps)
  have hr_eps : qR * E ≤ r := hqE.trans hr_half
  have hK₀_le : K₀ ≤ r / E := (Nat.le_div_iff_mul_le hE_pos).mpr <| by
    have h1 : K₀ * (2 * E) ≤ n := Nat.div_mul_le_self n (2 * E)
    nlinarith
  have hKr : K₀ ≤ r := hK₀_le.trans (Nat.div_le_self r E)
  have hrn : r ≤ n := Nat.sub_le _ _
  have hnr_eq : n - r = s := by change n - (n - s) = s; have := Nat.div_le_self n K₁; omega
  have hq2s_le : (qR : ℝ) ^ (2 * s) ≤ ((qR : ℝ) ^ ((2 : ℝ) / K₁)) ^ n := by
    rw [pow_mul]
    refine (one_le_pow_div_le_rpow (one_le_pow₀ hqR1) K₁ hK₁_pos n).trans (le_of_eq ?_)
    congr 1; rw [← Real.rpow_natCast (qR : ℝ) 2, ← Real.rpow_mul hqR_pos.le]; congr 1; ring
  have hqs_le : (qR : ℝ) ^ s ≤ ((qR : ℝ) ^ ((1 : ℝ) / K₁)) ^ n :=
    one_le_pow_div_le_rpow hqR1 K₁ hK₁_pos n
  have htv := probTvDist_borderOrbitLaw_H0_le ξ h1H₀ hSub hH₀_eq1 hη₀0.le hη₀1.le hη₀
    hδ₀0 hδ₀1 hδ₀ (n := n) (u := u) hKr hE_pos hE_base hr_eps hn_delta hn_det hK₀_le
  have hqR_exp : (qR : ℝ) ^ ((n - r) + (n + u - r) + 1) =
      (qR : ℝ) ^ (u + 1) * (qR : ℝ) ^ (2 * s) := by
    have : (n - r) + (n + u - r) + 1 = (u + 1) + 2 * s := by omega
    rw [this, pow_add]
  have hK₂_term : (4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) =
      (4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E)) :=
    congr_arg₂ (· ^ ·) rfl (by simp [K₂])
  have hchoose_K₀ : (n.choose K₀ : ℝ) ≤ ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂)) ^ n := by
    have h1 := choose_le_exp_div_pow n K₀ hK₀1
    have h2 := exp_mul_div_le_four_mul_exp_mul hK₀1 (Nat.lt_mul_div_succ n hK₂_pos)
    exact (h1.trans (pow_le_pow_left₀ (by positivity) h2 K₀)).trans
      (one_le_pow_div_le_rpow (one_le_four_mul_exp_mul hK₂_pos) K₂ hK₂_pos n)
  have hr_K₀ : (r.choose K₀ : ℝ) ≤ ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂)) ^ n :=
    (by exact_mod_cast Nat.choose_le_choose K₀ hrn : (r.choose K₀ : ℝ) ≤ n.choose K₀).trans
      hchoose_K₀
  have hα_exp : α ^ ((r / 4) / cH) ≤ α⁻¹ * (α ^ ((1 : ℝ) / (8 * cH))) ^ n := by
    have hdiv : n / (8 * cH) ≤ (r / 4) / cH := by
      have h1 : n / 8 ≤ r / 4 := by
        have := Nat.div_le_div_right (c := 4) hr_half
        rwa [Nat.div_div_eq_div_mul] at this
      have h2 := Nat.div_le_div_right (c := cH) h1
      rwa [Nat.div_div_eq_div_mul] at h2
    refine (pow_le_pow_of_le_one h1η_pos.le h1η_lt1.le hdiv).trans ?_
    simpa [Nat.cast_mul, Nat.cast_ofNat] using
      pow_div_le_rpow_of_le_one h1η_pos h1η_lt1.le (8 * cH) (by omega) n
  have hθ_nonneg : 0 ≤ θ := by
    have hb : 0 ≤ ((1 / 2 : ℝ)) ^ ((1 : ℝ) / K₁) := by positivity
    exact hb.trans hb_rank
  have hb1_le : (qR : ℝ) ^ (2 * s) * β ^ (K₀ + 1) ≤ θ ^ n := by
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
      _ = ((qR : ℝ) ^ ((2 : ℝ) / K₁) * β ^ ((1 : ℝ) / (2 * E))) ^ n := by
          rw [← mul_pow]; simp only [K₂, Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ θ ^ n := pow_le_pow_left₀ (by positivity) hb_good1 n
  have hb2_le : (qR : ℝ) ^ (2 * s) * (r.choose K₀ : ℝ) * α ^ ((r / 4) / cH) ≤ α⁻¹ * θ ^ n := by
    calc (qR : ℝ) ^ (2 * s) * (r.choose K₀ : ℝ) * α ^ ((r / 4) / cH)
        ≤ ((qR : ℝ) ^ ((2 : ℝ) / K₁)) ^ n *
            ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂)) ^ n *
            (α⁻¹ * (α ^ ((1 : ℝ) / (8 * cH))) ^ n) :=
          mul_le_mul (mul_le_mul hq2s_le hr_K₀ (by positivity) (by positivity))
            hα_exp (by positivity) (by positivity)
      _ = α⁻¹ * ((qR : ℝ) ^ ((2 : ℝ) / K₁) *
            (4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E)) *
            α ^ ((1 : ℝ) / (8 * cH))) ^ n := by
          rw [hK₂_term, mul_pow, mul_pow]; ring
      _ ≤ α⁻¹ * θ ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hb_good2 n) (by positivity)
  have hrank_le : (2 : ℝ) ^ n * α ^ ((n + u + 1 - r) * (n + 1 - r)) ≤ θ ^ n := by
    have hM_le_s : M_cutoff ≤ s := by rw [Nat.le_div_iff_mul_le hK₁_pos]; exact hn_M
    have hs_le_n : s ≤ n := Nat.div_le_self n K₁
    have hexp_le : M_cutoff * (s + 1) ≤ (n + u + 1 - r) * (n + 1 - r) := by
      change M_cutoff * (s + 1) ≤ (n + u + 1 - (n - s)) * (n + 1 - (n - s))
      exact Nat.mul_le_mul (by omega) (by omega)
    have h2_le : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ K₁) ^ (s + 1) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.lt_mul_div_succ n hK₁_pos).le
    have hα_le : α ^ ((n + u + 1 - r) * (n + 1 - r)) ≤ (α ^ M_cutoff) ^ (s + 1) := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one h1η_pos.le h1η_lt1.le hexp_le
    have h12_le : ((1 / 2 : ℝ)) ^ (s + 1) ≤ (((1 / 2 : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n := by
      have hlt : n ≤ K₁ * (s + 1) := (Nat.lt_mul_div_succ n hK₁_pos).le
      have hpow : (((1 / 2 : ℝ)) ^ ((1 : ℝ) / K₁)) ^ K₁ = (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          one_div_mul_cancel (by positivity), Real.rpow_one]
      calc ((1 / 2 : ℝ)) ^ (s + 1) = (((1 / 2 : ℝ)) ^ ((1 : ℝ) / K₁)) ^ (K₁ * (s + 1)) := by
            rw [pow_mul, hpow]
        _ ≤ (((1 / 2 : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n := pow_le_pow_of_le_one (by positivity)
            (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)).le hlt
    calc (2 : ℝ) ^ n * α ^ ((n + u + 1 - r) * (n + 1 - r))
        ≤ ((2 : ℝ) ^ K₁) ^ (s + 1) * (α ^ M_cutoff) ^ (s + 1) :=
          mul_le_mul h2_le hα_le (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ K₁ * α ^ M_cutoff) ^ (s + 1) := (mul_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ (s + 1) := pow_le_pow_left₀ (by positivity) hM₀_le (s + 1)
      _ ≤ (((1 / 2 : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n := h12_le
      _ ≤ θ ^ n := pow_le_pow_left₀ (by positivity) hb_rank n
  have hch_n : (n.choose r : ℝ) ≤ ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n := by
    rw [← Nat.choose_symm hrn, hnr_eq]
    have h1 := choose_le_exp_div_pow n s hs1
    have h2 := exp_mul_div_le_four_mul_exp_mul hs1 (Nat.lt_mul_div_succ n hK₁_pos)
    exact (h1.trans (pow_le_pow_left₀ (by positivity) h2 s)).trans
      (one_le_pow_div_le_rpow (one_le_four_mul_exp_mul hK₁_pos) K₁ hK₁_pos n)
  have hch_nu : ((n + u).choose r : ℝ) ≤
      (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n := by
    have heq : (n + u).choose r = (n + u).choose (u + s) := by
      rw [← Nat.choose_symm (hrn.trans (Nat.le_add_right n u))]
      congr 1; change n + u - (n - s) = u + s; have := Nat.div_le_self n K₁; omega
    rw [heq]
    have hu_le_s : u ≤ s := by rw [Nat.le_div_iff_mul_le hK₁_pos]; exact hn_u₁
    have h1 := choose_le_exp_div_pow (n + u) (u + s) (by omega)
    have h2 := exp_mul_add_div_le_four_mul_exp_mul hs1 hK₁_pos hu_le_s
      (Nat.lt_mul_div_succ n hK₁_pos)
    have hpow_le := h1.trans (pow_le_pow_left₀ (by positivity) h2 (u + s))
    rw [pow_add] at hpow_le
    exact hpow_le.trans (mul_le_mul_of_nonneg_left
      (one_le_pow_div_le_rpow (one_le_four_mul_exp_mul hK₁_pos) K₁ hK₁_pos n) (by positivity))
  have hhit_le : 2 * ((n.choose r : ℝ) * ((n + u).choose r : ℝ) * (r.choose K₀ : ℝ) * (qR : ℝ) *
        ((2 : ℝ) ^ (qR + 1) * γ ^ r)) ≤
      (2 * (qR : ℝ) * (2 : ℝ) ^ (qR + 1) * γ⁻¹ * (4 * Real.exp 1 * (K₁ : ℝ)) ^ u) * θ ^ n := by
    have hγ_r : γ ^ r ≤ γ⁻¹ * (γ ^ ((1 : ℝ) / 2)) ^ n :=
      (pow_le_pow_of_le_one hγ_pos.le hγ_lt1.le hr_half).trans
        (pow_div_le_rpow_of_le_one hγ_pos hγ_lt1.le 2 (by norm_num) n)
    calc 2 * ((n.choose r : ℝ) * ((n + u).choose r : ℝ) * (r.choose K₀ : ℝ) * (qR : ℝ) *
          ((2 : ℝ) ^ (qR + 1) * γ ^ r))
        ≤ 2 * (((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n *
            ((4 * Real.exp 1 * (K₁ : ℝ)) ^ u *
              ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n) *
            ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂)) ^ n * (qR : ℝ) *
            ((2 : ℝ) ^ (qR + 1) * (γ⁻¹ * (γ ^ ((1 : ℝ) / 2)) ^ n))) := by
          gcongr
      _ = (2 * (qR : ℝ) * (2 : ℝ) ^ (qR + 1) * γ⁻¹ * (4 * Real.exp 1 * (K₁ : ℝ)) ^ u) *
            ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) *
              (4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E)) *
              γ ^ ((1 : ℝ) / 2)) ^ n := by
          have h2div : ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n *
              ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n =
              ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁)) ^ n := by
            rw [← mul_pow, ← Real.rpow_add (by positivity)]
            congr 2; ring
          rw [hK₂_term]
          calc 2 * (((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n *
                ((4 * Real.exp 1 * (K₁ : ℝ)) ^ u *
                  ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n) *
                ((4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E))) ^ n * (qR : ℝ) *
                ((2 : ℝ) ^ (qR + 1) * (γ⁻¹ * (γ ^ ((1 : ℝ) / 2)) ^ n)))
              = (2 * (qR : ℝ) * (2 : ℝ) ^ (qR + 1) * γ⁻¹ * (4 * Real.exp 1 * (K₁ : ℝ)) ^ u) *
                  ((((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n *
                    ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n) *
                    ((4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E))) ^ n *
                    (γ ^ ((1 : ℝ) / 2)) ^ n) := by ring
            _ = _ := by rw [h2div, ← mul_pow, ← mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb_hit n)
          (by positivity)
  have hdual_le : (n.choose r : ℝ) * ((n + u).choose r : ℝ) * (r.choose K₀ : ℝ) *
        ((qR : ℝ) ^ (n - r) + (qR : ℝ) ^ (n + u - r)) * α ^ ((r / 4) / cH) ≤
      ((4 * Real.exp 1 * (K₁ : ℝ)) ^ u * (1 + (qR : ℝ) ^ u) * α⁻¹) * θ ^ n := by
    have hq_sum : (qR : ℝ) ^ (n - r) + (qR : ℝ) ^ (n + u - r) =
        (1 + (qR : ℝ) ^ u) * (qR : ℝ) ^ s := by
      have hnu : n + u - r = s + u := by omega
      rw [hnr_eq, hnu, pow_add]; ring
    calc (n.choose r : ℝ) * ((n + u).choose r : ℝ) * (r.choose K₀ : ℝ) *
          ((qR : ℝ) ^ (n - r) + (qR : ℝ) ^ (n + u - r)) * α ^ ((r / 4) / cH)
        = (n.choose r : ℝ) * ((n + u).choose r : ℝ) * (r.choose K₀ : ℝ) *
            ((1 + (qR : ℝ) ^ u) * (qR : ℝ) ^ s) * α ^ ((r / 4) / cH) := by rw [hq_sum]
      _ ≤ ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n *
            ((4 * Real.exp 1 * (K₁ : ℝ)) ^ u *
              ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n) *
            ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂)) ^ n *
            ((1 + (qR : ℝ) ^ u) * ((qR : ℝ) ^ ((1 : ℝ) / K₁)) ^ n) *
            (α⁻¹ * (α ^ ((1 : ℝ) / (8 * cH))) ^ n) := by gcongr
      _ = ((4 * Real.exp 1 * (K₁ : ℝ)) ^ u * (1 + (qR : ℝ) ^ u) * α⁻¹) *
            ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) * (qR : ℝ) ^ ((1 : ℝ) / K₁) *
              (4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E)) *
              α ^ ((1 : ℝ) / (8 * cH))) ^ n := by
          have h2div : ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n *
              ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n =
              ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁)) ^ n := by
            rw [← mul_pow, ← Real.rpow_add (by positivity)]
            congr 2; ring
          rw [hK₂_term]
          calc ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n *
                ((4 * Real.exp 1 * (K₁ : ℝ)) ^ u *
                  ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n) *
                ((4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E))) ^ n *
                ((1 + (qR : ℝ) ^ u) * ((qR : ℝ) ^ ((1 : ℝ) / K₁)) ^ n) *
                (α⁻¹ * (α ^ ((1 : ℝ) / (8 * cH))) ^ n)
              = ((4 * Real.exp 1 * (K₁ : ℝ)) ^ u * (1 + (qR : ℝ) ^ u) * α⁻¹) *
                  ((((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n *
                    ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁)) ^ n) *
                    ((qR : ℝ) ^ ((1 : ℝ) / K₁)) ^ n *
                    ((4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E))) ^ n *
                    (α ^ ((1 : ℝ) / (8 * cH))) ^ n) := by ring
            _ = _ := by rw [h2div, ← mul_pow, ← mul_pow, ← mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb_dual n)
          (by positivity)
  calc probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u)
      ≤ (qR : ℝ) ^ (u + 1) * ((qR : ℝ) ^ (2 * s) * β ^ (K₀ + 1)) +
          (qR : ℝ) ^ (u + 1) * ((qR : ℝ) ^ (2 * s) * (r.choose K₀ : ℝ) * α ^ ((r / 4) / cH)) +
          (2 : ℝ) ^ n * α ^ ((n + u + 1 - r) * (n + 1 - r)) +
          2 * ((n.choose r : ℝ) * ((n + u).choose r : ℝ) * (r.choose K₀ : ℝ) * (qR : ℝ) *
            ((2 : ℝ) ^ (qR + 1) * γ ^ r)) +
          (n.choose r : ℝ) * ((n + u).choose r : ℝ) * (r.choose K₀ : ℝ) *
            ((qR : ℝ) ^ (n - r) + (qR : ℝ) ^ (n + u - r)) * α ^ ((r / 4) / cH) := by
        refine htv.trans (le_of_eq ?_); rw [hqR_exp]; ring
    _ ≤ (qR : ℝ) ^ (u + 1) * θ ^ n + (qR : ℝ) ^ (u + 1) * (α⁻¹ * θ ^ n) + θ ^ n +
          (2 * (qR : ℝ) * (2 : ℝ) ^ (qR + 1) * γ⁻¹ * (4 * Real.exp 1 * (K₁ : ℝ)) ^ u) * θ ^ n +
          ((4 * Real.exp 1 * (K₁ : ℝ)) ^ u * (1 + (qR : ℝ) ^ u) * α⁻¹) * θ ^ n := by
        gcongr
    _ = ((qR : ℝ) ^ (u + 1) * (1 + α⁻¹) + 1 +
          2 * (qR : ℝ) * (2 : ℝ) ^ (qR + 1) * γ⁻¹ * (4 * Real.exp 1 * (K₁ : ℝ)) ^ u +
          (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * (1 + (qR : ℝ) ^ u) * α⁻¹) * θ ^ n := by ring

private lemma exists_theta_probTvDist_unitriangularOrbit_border_le_of_one_mem_subgroup
    {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ]
    (h1H₀ : (1 : R) ∈ suppDiffSubgroup ξ)
    (hSub : ∀ S : Subring R, S ≠ ⊤ → ¬ (suppDiffSubgroup ξ ≤ S.toAddSubgroup)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ u : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) ≤ C * θ ^ n := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let H₀ := suppDiffSubgroup ξ
  obtain ⟨c₀, hc₀⟩ := exists_mem_supp_pos ξ
  have hH₀_eq1 : ξ ((c₀ + ·) '' (H₀ : Set R)) = 1 :=
    measure_coset_suppDiffSubgroup_eq_one ξ hc₀
  obtain ⟨η₀, ⟨hη₀0, hη₀1⟩, hη₀⟩ := exists_coset_bound_on_suppDiffSubgroup ξ
  obtain ⟨δ₀, ⟨hδ₀0, hδ₀1⟩, hδ₀⟩ := exists_character_bound_on_suppDiffSubgroup ξ
  set α : ℝ := 1 - η₀
  set β : ℝ := 1 - δ₀
  set γ : ℝ := 5166 / 6400
  have h1η_pos : 0 < α := sub_pos.mpr hη₀1
  have h1η_lt1 : α < 1 := sub_lt_self _ hη₀0
  have h1δ_pos : 0 < β := sub_pos.mpr hδ₀1
  have h1δ_lt1 : β < 1 := sub_lt_self _ hδ₀0
  have hγ_pos : 0 < γ := by norm_num [γ]
  have hγ_lt1 : γ < 1 := by norm_num [γ]
  let qR : ℕ := Nat.card R
  have hqR_pos : (0 : ℝ) < (qR : ℝ) := by exact_mod_cast Nat.card_pos (α := R)
  have hqR1 : (1 : ℝ) ≤ (qR : ℝ) := by exact_mod_cast Nat.card_pos (α := R)
  have h2H₀ : 2 ≤ Nat.card H₀ := card_addSubgroup_ge_two_of_one_mem H₀ h1H₀
  let cH : ℕ := Nat.clog 2 (Nat.card H₀)
  have hcH1 : 1 ≤ cH := by
    by_contra h0
    have hk0 : Nat.clog 2 (Nat.card H₀) = 0 := by omega
    have hclog := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.card H₀)
    rw [hk0, pow_zero] at hclog; omega
  let r_αγ : ℝ := max α γ
  have hr_αγ_pos : 0 < r_αγ := lt_max_of_lt_left h1η_pos
  have hr_αγ_lt1 : r_αγ < 1 := max_lt h1η_lt1 hγ_lt1
  have htend_Ebase : Filter.Tendsto (fun K : ℕ ↦ ((40 * (qR : ℝ)) ^ 2) * (5 / 6 : ℝ) ^ K)
      Filter.atTop (𝓝 0) := by
    have h56 : Filter.Tendsto (fun K : ℕ ↦ (5 / 6 : ℝ) ^ K) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h56.const_mul ((40 * (qR : ℝ)) ^ 2)
  rw [Metric.tendsto_atTop] at htend_Ebase
  obtain ⟨N_Eb, hN_Eb⟩ := htend_Ebase 1 zero_lt_one
  obtain ⟨E, hE_ge, hE_lt⟩ := exists_nat_const_mul_pow_lt_one (C := 8 * Real.exp 1) (by positivity)
    hr_αγ_pos.le hr_αγ_lt1 (max 4 (16 * cH)) (max 2 N_Eb)
  have hE_ge2 : 2 ≤ E := le_trans (le_max_left _ _) hE_ge
  have hE_pos : 1 ≤ E := by omega
  have hE_base : (40 * (qR : ℝ)) ^ 2 ≤ (6 / 5 : ℝ) ^ E := by
    have hlt := hN_Eb E (le_trans (le_max_right _ _) hE_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hinv : (5 / 6 : ℝ) ^ E = ((6 / 5 : ℝ) ^ E)⁻¹ := by
      rw [← inv_pow]; congr 1; norm_num
    rw [hinv, ← div_eq_mul_inv, div_lt_one (by positivity)] at hlt
    exact hlt.le
  let K₂ : ℕ := 2 * E
  have hK₂_pos : 1 ≤ K₂ := by omega
  have h8E1 : (1 : ℝ) ≤ 8 * Real.exp 1 * (E : ℝ) := by
    have := one_le_four_mul_exp_mul hE_pos
    have : (4 : ℝ) * Real.exp 1 * (E : ℝ) ≤ 8 * Real.exp 1 * (E : ℝ) := by
      have : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      nlinarith
    linarith
  have hK₂_α : (4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) * α ^ ((1 : ℝ) / (16 * cH)) < 1 := by
    have h := rpow_mul_rpow_lt_one (a := 4 * Real.exp 1 * (K₂ : ℝ)) (b := α)
      (p₁ := 1) (p₂ := 1) (K₁ := K₂) (K₂ := 16 * cH)
      (by positivity) h1η_pos hK₂_pos (by omega) (by
        rw [one_mul, one_mul]
        have heq : 4 * Real.exp 1 * (K₂ : ℝ) = 8 * Real.exp 1 * (E : ℝ) := by
          simp only [K₂, Nat.cast_mul, Nat.cast_ofNat]; ring
        rw [heq]
        calc (8 * Real.exp 1 * (E : ℝ)) ^ (16 * cH) * α ^ (2 * E)
            ≤ (8 * Real.exp 1 * (E : ℝ)) ^ (max 4 (16 * cH)) * (r_αγ ^ E) ^ 2 := by
              rw [show α ^ (2 * E) = (α ^ E) ^ 2 by rw [mul_comm, pow_mul]]
              exact mul_le_mul (pow_le_pow_right₀ h8E1 (le_max_right _ _))
                (pow_le_pow_left₀ (by positivity)
                  (pow_le_pow_left₀ h1η_pos.le (le_max_left _ _) _) 2)
                (by positivity) (by positivity)
          _ ≤ (8 * Real.exp 1 * (E : ℝ)) ^ (max 4 (16 * cH)) * r_αγ ^ E :=
              mul_le_mul_of_nonneg_left (sq_le (pow_nonneg hr_αγ_pos.le E)
                (pow_le_one₀ hr_αγ_pos.le hr_αγ_lt1.le)) (by positivity)
          _ < 1 := hE_lt)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have hK₂_γ : (4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) * γ ^ ((1 : ℝ) / 4) < 1 := by
    have h := rpow_mul_rpow_lt_one (a := 4 * Real.exp 1 * (K₂ : ℝ)) (b := γ)
      (p₁ := 1) (p₂ := 1) (K₁ := K₂) (K₂ := 4)
      (by positivity) hγ_pos hK₂_pos (by norm_num) (by
        rw [one_mul, one_mul]
        have heq : 4 * Real.exp 1 * (K₂ : ℝ) = 8 * Real.exp 1 * (E : ℝ) := by
          simp only [K₂, Nat.cast_mul, Nat.cast_ofNat]; ring
        rw [heq]
        calc (8 * Real.exp 1 * (E : ℝ)) ^ 4 * γ ^ (2 * E)
            ≤ (8 * Real.exp 1 * (E : ℝ)) ^ (max 4 (16 * cH)) * (r_αγ ^ E) ^ 2 := by
              rw [show γ ^ (2 * E) = (γ ^ E) ^ 2 by rw [mul_comm, pow_mul]]
              exact mul_le_mul (pow_le_pow_right₀ h8E1 (le_max_left _ _))
                (pow_le_pow_left₀ (by positivity)
                  (pow_le_pow_left₀ hγ_pos.le (le_max_right _ _) _) 2)
                (by positivity) (by positivity)
          _ ≤ (8 * Real.exp 1 * (E : ℝ)) ^ (max 4 (16 * cH)) * r_αγ ^ E :=
              mul_le_mul_of_nonneg_left (sq_le (pow_nonneg hr_αγ_pos.le E)
                (pow_le_one₀ hr_αγ_pos.le hr_αγ_lt1.le)) (by positivity)
          _ < 1 := hE_lt)
    simpa using h
  let r_all : ℝ := max r_αγ β
  have hr_all_pos : 0 < r_all := lt_max_of_lt_left hr_αγ_pos
  have hr_all_lt1 : r_all < 1 := max_lt hr_αγ_lt1 h1δ_lt1
  let kPow : ℕ := max (48 * cH) (max 8 (2 * K₂))
  obtain ⟨K₁, hK₁_ge4, hK₁_lt⟩ := exists_nat_const_mul_pow_lt_one
    (C := 4 * Real.exp 1 * (qR : ℝ)) (by positivity) hr_all_pos.le hr_all_lt1 kPow 4
  have hK₁_pos : 1 ≤ K₁ := by omega
  have hge1_qK₁ : (1 : ℝ) ≤ 4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ) :=
    one_le_four_mul_exp_mul_mul (Nat.card_pos (α := R)) hK₁_pos
  have hqR_le_all : (qR : ℝ) ≤ 4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ) := by
    have := one_le_four_mul_exp_mul hK₁_pos
    calc (qR : ℝ) = (qR : ℝ) * 1 := (mul_one _).symm
      _ ≤ (qR : ℝ) * (4 * Real.exp 1 * (K₁ : ℝ)) := mul_le_mul_of_nonneg_left this hqR_pos.le
      _ = 4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ) := by ring
  have hK₁_le_all : 4 * Real.exp 1 * (K₁ : ℝ) ≤ 4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hqR1) (by positivity)
  have htend_M0 : Filter.Tendsto (fun M : ℕ ↦ (2 : ℝ) ^ K₁ * α ^ M) Filter.atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h1η_pos.le h1η_lt1).const_mul ((2 : ℝ) ^ K₁)
  rw [Metric.tendsto_atTop] at htend_M0
  obtain ⟨M₀, hM₀⟩ := htend_M0 (1 / 2) (by norm_num)
  let M_cutoff : ℕ := max 1 M₀
  have hM₀_le : (2 : ℝ) ^ K₁ * α ^ M_cutoff ≤ 1 / 2 := by
    have hlt := hM₀ M_cutoff (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt.le
  let b_good1 : ℝ := (qR : ℝ) ^ ((2 : ℝ) / K₁) * β ^ ((1 : ℝ) / (2 * E))
  let b_good2 : ℝ := (qR : ℝ) ^ ((2 : ℝ) / K₁) *
    (4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E)) * α ^ ((1 : ℝ) / (8 * cH))
  let b_rank : ℝ := ((1 / 2 : ℝ)) ^ ((1 : ℝ) / K₁)
  let b_hit : ℝ := (4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) *
    (4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E)) * γ ^ ((1 : ℝ) / 2)
  let b_dual : ℝ := (4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) * (qR : ℝ) ^ ((1 : ℝ) / K₁) *
    (4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E)) * α ^ ((1 : ℝ) / (8 * cH))
  have hb_good1_lt1 : b_good1 < 1 := by
    have h := rpow_mul_rpow_lt_one (a := (qR : ℝ)) (b := β) (p₁ := 2) (p₂ := 1)
      (K₁ := K₁) (K₂ := K₂) hqR_pos h1δ_pos hK₁_pos hK₂_pos (by
        rw [one_mul]
        calc (qR : ℝ) ^ (2 * K₂) * β ^ K₁
            ≤ (4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ)) ^ kPow * r_all ^ K₁ :=
              mul_le_mul ((pow_le_pow_left₀ hqR_pos.le hqR_le_all _).trans
                (pow_le_pow_right₀ hge1_qK₁
                  (le_trans (le_max_right 8 (2 * K₂)) (le_max_right _ _))))
                (pow_le_pow_left₀ h1δ_pos.le (le_max_right _ _) K₁) (by positivity) (by positivity)
          _ < 1 := hK₁_lt)
    simpa [b_good1, K₂, Nat.cast_mul, Nat.cast_ofNat] using h
  have hK₁_q_α : (qR : ℝ) ^ ((2 : ℝ) / K₁) * α ^ ((1 : ℝ) / (16 * cH)) < 1 := by
    have h := rpow_mul_rpow_lt_one (a := (qR : ℝ)) (b := α) (p₁ := 2) (p₂ := 1)
      (K₁ := K₁) (K₂ := 16 * cH) hqR_pos h1η_pos hK₁_pos (by omega) (by
        rw [one_mul]
        have hk2 : 2 * (16 * cH) ≤ kPow := by dsimp only [kPow]; omega
        calc (qR : ℝ) ^ (2 * (16 * cH)) * α ^ K₁
            ≤ (4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ)) ^ kPow * r_all ^ K₁ :=
              mul_le_mul ((pow_le_pow_left₀ hqR_pos.le hqR_le_all _).trans
                (pow_le_pow_right₀ hge1_qK₁ hk2))
                (pow_le_pow_left₀ h1η_pos.le (le_trans (le_max_left _ _) (le_max_left _ _)) K₁)
                (by positivity) (by positivity)
          _ < 1 := hK₁_lt)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have hK₂_term : (4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) =
      (4 * Real.exp 1 * ((2 * E : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * E)) :=
    congr_arg₂ (· ^ ·) rfl (by simp [K₂])
  have hb_good2_lt1 : b_good2 < 1 := by
    have hsplit : α ^ ((1 : ℝ) / (8 * cH)) =
        α ^ ((1 : ℝ) / (16 * cH)) * α ^ ((1 : ℝ) / (16 * cH)) := by
      rw [← Real.rpow_add h1η_pos]; congr 1; ring
    have heq : b_good2 = ((qR : ℝ) ^ ((2 : ℝ) / K₁) * α ^ ((1 : ℝ) / (16 * cH))) *
        ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) * α ^ ((1 : ℝ) / (16 * cH))) := by
      dsimp only [b_good2]; rw [hK₂_term, hsplit]; ring
    rw [heq]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using
      mul_lt_mul'' hK₁_q_α hK₂_α (by positivity) (by positivity)
  have hb_rank_lt1 : b_rank < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hK₁_γ : (4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) * γ ^ ((1 : ℝ) / 4) < 1 := by
    have h := rpow_mul_rpow_lt_one (a := 4 * Real.exp 1 * (K₁ : ℝ)) (b := γ)
      (p₁ := 2) (p₂ := 1) (K₁ := K₁) (K₂ := 4)
      (by positivity) hγ_pos hK₁_pos (by norm_num) (by
        rw [one_mul]
        have hk8 : 2 * 4 ≤ kPow := by dsimp only [kPow]; omega
        calc (4 * Real.exp 1 * (K₁ : ℝ)) ^ (2 * 4) * γ ^ K₁
            ≤ (4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ)) ^ kPow * r_all ^ K₁ :=
              mul_le_mul ((pow_le_pow_left₀ (by positivity) hK₁_le_all _).trans
                (pow_le_pow_right₀ hge1_qK₁ hk8))
                (pow_le_pow_left₀ hγ_pos.le (le_trans (le_max_right _ _) (le_max_left _ _)) K₁)
                (by positivity) (by positivity)
          _ < 1 := hK₁_lt)
    simpa using h
  have hb_hit_lt1 : b_hit < 1 := by
    have hsplit : γ ^ ((1 : ℝ) / 2) = γ ^ ((1 : ℝ) / 4) * γ ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hγ_pos]; congr 1; norm_num
    have heq : b_hit = ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) * γ ^ ((1 : ℝ) / 4)) *
        ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) * γ ^ ((1 : ℝ) / 4)) := by
      dsimp only [b_hit]; rw [hK₂_term, hsplit]; ring
    rw [heq]
    simpa using mul_lt_mul'' hK₁_γ hK₂_γ (by positivity) (by positivity)
  have hK₁_qK₁_α : (4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) * (qR : ℝ) ^ ((1 : ℝ) / K₁) *
      α ^ ((1 : ℝ) / (16 * cH)) < 1 := by
    have hle1 : (4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) * (qR : ℝ) ^ ((1 : ℝ) / K₁) ≤
        (4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ)) ^ ((3 : ℝ) / K₁) := by
      have h3 : (4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ)) ^ ((3 : ℝ) / K₁) =
          (4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) *
          (4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ)) ^ ((1 : ℝ) / K₁) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      rw [h3]
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) hK₁_le_all (by positivity))
        (Real.rpow_le_rpow hqR_pos.le hqR_le_all (by positivity)) (by positivity) (by positivity)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle1 (by positivity)) ?_
    have h := rpow_mul_rpow_lt_one (a := 4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ)) (b := α)
      (p₁ := 3) (p₂ := 1) (K₁ := K₁) (K₂ := 16 * cH)
      (by positivity) h1η_pos hK₁_pos (by omega) (by
        rw [one_mul]
        have hk3 : 3 * (16 * cH) ≤ kPow := by dsimp only [kPow]; omega
        calc (4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ)) ^ (3 * (16 * cH)) * α ^ K₁
            ≤ (4 * Real.exp 1 * (qR : ℝ) * (K₁ : ℝ)) ^ kPow * r_all ^ K₁ :=
              mul_le_mul (pow_le_pow_right₀ hge1_qK₁ hk3)
                (pow_le_pow_left₀ h1η_pos.le (le_trans (le_max_left _ _) (le_max_left _ _)) K₁)
                (by positivity) (by positivity)
          _ < 1 := hK₁_lt)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have hb_dual_lt1 : b_dual < 1 := by
    have hsplit : α ^ ((1 : ℝ) / (8 * cH)) =
        α ^ ((1 : ℝ) / (16 * cH)) * α ^ ((1 : ℝ) / (16 * cH)) := by
      rw [← Real.rpow_add h1η_pos]; congr 1; ring
    have heq : b_dual =
        ((4 * Real.exp 1 * (K₁ : ℝ)) ^ ((2 : ℝ) / K₁) * (qR : ℝ) ^ ((1 : ℝ) / K₁) *
          α ^ ((1 : ℝ) / (16 * cH))) *
        ((4 * Real.exp 1 * (K₂ : ℝ)) ^ ((1 : ℝ) / K₂) * α ^ ((1 : ℝ) / (16 * cH))) := by
      dsimp only [b_dual]; rw [hK₂_term, hsplit]; ring
    rw [heq]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using
      mul_lt_mul'' hK₁_qK₁_α hK₂_α (by positivity) (by positivity)
  let θ : ℝ := max (max b_good1 b_good2) (max b_rank (max b_hit b_dual))
  have hθ_gt0 : 0 < θ := lt_max_of_lt_right (lt_max_of_lt_left (by positivity))
  have hθ_lt1 : θ < 1 := max_lt (max_lt hb_good1_lt1 hb_good2_lt1)
    (max_lt hb_rank_lt1 (max_lt hb_hit_lt1 hb_dual_lt1))
  have htend_delta : Filter.Tendsto (fun r : ℕ ↦ (qR : ℝ) * β ^ (r / (qR * E)))
      Filter.atTop (𝓝 0) := by
    have hqE : 1 ≤ qR * E := Nat.mul_pos (Nat.card_pos (α := R)) hE_pos
    have hpow : Filter.Tendsto (fun r : ℕ ↦ (qR : ℝ) * (β⁻¹ * (β ^ ((1 : ℝ) / (qR * E))) ^ r))
        Filter.atTop (𝓝 0) := by
      have hblt1 : β ^ ((1 : ℝ) / (qR * E)) < 1 :=
        Real.rpow_lt_one h1δ_pos.le h1δ_lt1 (by positivity)
      have hpow0 : Filter.Tendsto (fun r : ℕ ↦ (β ^ ((1 : ℝ) / (qR * E))) ^ r)
          Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hblt1
      simpa using (hpow0.const_mul β⁻¹).const_mul (qR : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Filter.Eventually.of_forall fun _ ↦ by positivity) (Filter.Eventually.of_forall fun r ↦ ?_)
    simpa [Nat.cast_mul] using mul_le_mul_of_nonneg_left
      (pow_div_le_rpow_of_le_one h1δ_pos h1δ_lt1.le (qR * E) hqE r) hqR_pos.le
  rw [Metric.tendsto_atTop] at htend_delta
  obtain ⟨R_delta, hR_delta⟩ := htend_delta (1 / 20) (by norm_num)
  have htend_det : Filter.Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (qR + 1) * (246 / 320 : ℝ) ^ r)
      Filter.atTop (𝓝 0) := by
    have hdet0 : Filter.Tendsto (fun r : ℕ ↦ (246 / 320 : ℝ) ^ r) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hdet0.const_mul ((2 : ℝ) ^ (qR + 1))
  rw [Metric.tendsto_atTop] at htend_det
  obtain ⟨R_det, hR_det⟩ := htend_det 1 zero_lt_one
  refine ⟨θ, hθ_gt0.le, hθ_lt1, fun u ↦ ?_⟩
  let N₀ : ℕ := max (max K₁ K₂)
    (max (M_cutoff * K₁) (max (u * K₁) (max (2 * (qR * E)) (max (2 * R_delta) (2 * R_det)))))
  let C_u : ℝ := (qR : ℝ) ^ (u + 1) * (1 + α⁻¹) + 1 +
    2 * (qR : ℝ) * (2 : ℝ) ^ (qR + 1) * γ⁻¹ * (4 * Real.exp 1 * (K₁ : ℝ)) ^ u +
    (4 * Real.exp 1 * (K₁ : ℝ)) ^ u * (1 + (qR : ℝ) ^ u) * α⁻¹
  let C : ℝ := max C_u ((θ ^ N₀)⁻¹)
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · have hn_K₁ : K₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_K₂ : K₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_M : M_cutoff * K₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_u₁ : u * K₁ ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hn_eps : 2 * (qR * E) ≤ n :=
      le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
    have hr_half : n / 2 ≤ n - n / K₁ := by
      have hs4 : 4 * (n / K₁) ≤ n :=
        (Nat.mul_le_mul_right _ hK₁_ge4).trans (Nat.mul_div_le n K₁)
      omega
    have hn_Rdelta : R_delta ≤ n - n / K₁ := by
      have h2R : 2 * R_delta ≤ n := by
        have h1 : 2 * R_delta ≤ N₀ :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))))
        exact h1.trans hn
      omega
    have hn_Rdet : R_det ≤ n - n / K₁ := by
      have h2R : 2 * R_det ≤ n := by
        have h1 : 2 * R_det ≤ N₀ :=
          le_max_of_le_right <| le_max_of_le_right <| le_max_of_le_right <|
            le_max_of_le_right <| le_max_right _ _
        exact h1.trans hn
      omega
    have hn_delta : (qR : ℝ) * β ^ ((n - n / K₁) / (qR * E)) ≤ 1 / 20 := by
      have hlt := hR_delta (n - n / K₁) hn_Rdelta
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact hlt.le
    have hn_det : (2 : ℝ) ^ (qR + 1) * (246 / 320 : ℝ) ^ (n - n / K₁) ≤ 1 := by
      have hlt := hR_det (n - n / K₁) hn_Rdet
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact hlt.le
    have hgood := probTvDist_borderOrbitLaw_H0_large_n_le ξ h1H₀ hSub hH₀_eq1 hη₀0 hη₀1 hη₀
      hδ₀0 hδ₀1 hδ₀ hE_ge2 hK₁_ge4 hE_base hM₀_le
      (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      u n hn_K₁ hn_K₂ hn_M hn_u₁ hn_eps hn_delta hn_det
    exact hgood.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hθ_gt0.le n))
  · have hlt : n ≤ N₀ := (not_le.mp hn).le
    have hpow_le : θ ^ N₀ ≤ θ ^ n := pow_le_pow_of_le_one hθ_gt0.le hθ_lt1.le hlt
    have hpos_pow : 0 < θ ^ N₀ := pow_pos hθ_gt0 N₀
    calc probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u)
        ≤ 1 := probTvDist_le_one _ _
      _ = (θ ^ N₀)⁻¹ * θ ^ N₀ := (inv_mul_cancel₀ hpos_pow.ne').symm
      _ ≤ (θ ^ N₀)⁻¹ * θ ^ n := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ C * θ ^ n := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hθ_gt0.le n)

private noncomputable def orbitSmulEquiv {R : Type*} [CommRing R] (a b : ℕ) (u : Rˣ) :
    UnitriangularOrbit R a b ≃ UnitriangularOrbit R a b where
  toFun := Quotient.lift (fun M ↦ unitriangularOrbitMap ((u : R) • M))
    fun M₁ M₂ hrel ↦ unitriangularOrbitMap_eq_iff.mpr <| by
      rcases hrel with ⟨L, U, hL, hU, rfl⟩
      refine ⟨L, U, hL, hU, ?_⟩
      change (u : R) • (L.transpose * M₁ * U) = L.transpose * ((u : R) • M₁) * U
      rw [Matrix.mul_smul, Matrix.smul_mul]
  invFun := Quotient.lift (fun M ↦ unitriangularOrbitMap (((u⁻¹ : Rˣ) : R) • M))
    fun M₁ M₂ hrel ↦ unitriangularOrbitMap_eq_iff.mpr <| by
      rcases hrel with ⟨L, U, hL, hU, rfl⟩
      refine ⟨L, U, hL, hU, ?_⟩
      change ((u⁻¹ : Rˣ) : R) • (L.transpose * M₁ * U) =
        L.transpose * (((u⁻¹ : Rˣ) : R) • M₁) * U
      rw [Matrix.mul_smul, Matrix.smul_mul]
  left_inv o := Quotient.inductionOn o fun M ↦ by
    change unitriangularOrbitMap (((u⁻¹ : Rˣ) : R) • ((u : R) • M)) = unitriangularOrbitMap M
    rw [smul_smul, Units.inv_mul, one_smul]
  right_inv o := Quotient.inductionOn o fun M ↦ by
    change unitriangularOrbitMap ((u : R) • (((u⁻¹ : Rˣ) : R) • M)) = unitriangularOrbitMap M
    rw [smul_smul, Units.mul_inv, one_smul]

private lemma smul_borderMat {R : Type*} [CommRing R] {n m : ℕ} (c : R)
    (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R) (w : Fin m → R) (b : R) :
    c • borderMat M v w b = borderMat (c • M) (fun i ↦ c * v i) (fun j ↦ c * w j) (c * b) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.smul_apply, smul_eq_mul]

private lemma pi_map_mul_unit {R : Type*} [CommRing R] [Finite R] [MeasurableSpace R]
    [MeasurableSingletonClass R] {ι : Type*} [Fintype ι] (ξ : Measure R)
    [IsProbabilityMeasure ξ] (u : Rˣ) :
    (Measure.pi fun _ : ι ↦ ξ.map ((u : R) * ·)) =
      (Measure.pi fun _ : ι ↦ ξ).map (fun (v : ι → R) (i : ι) ↦ (u : R) * v i) := by
  classical
  let g : R → R := ((u : R) * ·)
  have hg : Function.Bijective g := Function.bijective_iff_has_inverse.mpr
    ⟨(((u⁻¹ : Rˣ) : R) * ·),
      fun x ↦ by simp [g, ← mul_assoc], fun x ↦ by simp [g, ← mul_assoc]⟩
  have hmeas_g : Measurable g := fun _ _ ↦ (Set.toFinite _).measurableSet
  have : IsProbabilityMeasure (ξ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_g.aemeasurable).mpr inferInstance
  have hmeas_pi : Measurable (fun (v : ι → R) (i : ι) ↦ g (v i)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  refine Measure.ext_of_singleton fun y ↦ ?_
  let eFn : (ι → R) ≃ (ι → R) := Equiv.piCongrRight fun _ ↦ Equiv.ofBijective g hg
  have hpre : (fun v i ↦ g (v i)) ⁻¹' {y} = {eFn.symm y} := by
    ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, Equiv.eq_symm_apply]
    constructor <;> intro h
    · ext i; exact h ▸ rfl
    · ext i; exact congrArg (fun f ↦ f i) h
  rw [Measure.map_apply hmeas_pi (measurableSet_singleton y), hpre,
    Measure.pi_singleton, Measure.pi_singleton]
  refine Fintype.prod_congr _ _ fun i ↦ ?_
  have hpre1 : g ⁻¹' {y i} = {(eFn.symm y) i} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h
    · exact hg.injective (by simpa [g, eFn] using h.trans (congrArg
        (fun f : ι → R ↦ f i) (eFn.apply_symm_apply y)).symm)
    · rw [h]; exact congrArg (fun f : ι → R ↦ f i) (eFn.apply_symm_apply y)
  rw [Measure.map_apply hmeas_g (measurableSet_singleton (y i)), hpre1]

private lemma iidBorderOrbitLaw_map_smul {R : Type*} [CommRing R] [Finite R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ] (u : Rˣ) (n k : ℕ) :
    iidBorderOrbitLaw (ξ.map ((u : R) * ·)) n k =
      (iidBorderOrbitLaw ξ n k).map (orbitSmulEquiv (n + 1) (n + k + 1) u) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let g : R → R := ((u : R) * ·)
  have hmeas_g : Measurable g := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hiid_mat : iidMatMeasure (ξ.map g) n (n + k) =
      (iidMatMeasure ξ n (n + k)).map (fun x p ↦ g (x p)) := by
    simpa [iidMatMeasure_def] using pi_map_mul_unit (ι := Fin n × Fin (n + k)) ξ u
  have hmeas_mat : Measurable (fun (x : Fin n × Fin (n + k) → R) p ↦ g (x p)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hmeas_n : Measurable (fun (v : Fin n → R) i ↦ g (v i)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hmeas_nk : Measurable (fun (w : Fin (n + k) → R) j ↦ g (w j)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [iidBorderOrbitLaw_def, iidBorderOrbitLaw_def, hiid_mat, pi_map_mul_unit (ι := Fin n) ξ u,
    pi_map_mul_unit (ι := Fin (n + k)) ξ u]
  have hprod_b :
      ((Measure.pi fun _ : Fin n ↦ ξ).map (fun v i ↦ g (v i))).prod
        (((Measure.pi fun _ : Fin (n + k) ↦ ξ).map (fun w j ↦ g (w j))).prod (ξ.map g)) =
      ((Measure.pi fun _ : Fin n ↦ ξ).prod ((Measure.pi fun _ : Fin (n + k) ↦ ξ).prod ξ)).map
        (Prod.map (fun v i ↦ g (v i)) (Prod.map (fun w j ↦ g (w j)) g)) := by
    rw [Measure.map_prod_map (Measure.pi fun _ : Fin (n + k) ↦ ξ) ξ hmeas_nk hmeas_g,
      Measure.map_prod_map (Measure.pi fun _ : Fin n ↦ ξ)
        ((Measure.pi fun _ : Fin (n + k) ↦ ξ).prod ξ) hmeas_n (hmeas_nk.prodMap hmeas_g)]
  have hmeas_b : Measurable
      (Prod.map (fun (v : Fin n → R) i ↦ g (v i))
        (Prod.map (fun (w : Fin (n + k) → R) j ↦ g (w j)) g)) :=
    hmeas_n.prodMap (hmeas_nk.prodMap hmeas_g)
  rw [hprod_b, Measure.map_prod_map (iidMatMeasure ξ n (n + k))
    ((Measure.pi fun _ : Fin n ↦ ξ).prod ((Measure.pi fun _ : Fin (n + k) ↦ ξ).prod ξ))
    hmeas_mat hmeas_b]
  have hmeas_orb : Measurable (fun p : (Fin n × Fin (n + k) → R) ×
      ((Fin n → R) × (Fin (n + k) → R) × R) ↦
      unitriangularOrbitMap (borderMat (matOfPair p.1) p.2.1 p.2.2.1 p.2.2.2)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hmeas_smul : Measurable (orbitSmulEquiv (n + 1) (n + k + 1) u) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [Measure.map_map hmeas_orb (hmeas_mat.prodMap hmeas_b), Measure.map_map hmeas_smul hmeas_orb]
  congr 1; ext ⟨x, v, w, b⟩
  change unitriangularOrbitMap
      (borderMat (matOfPair fun p ↦ g (x p)) (fun i ↦ g (v i)) (fun j ↦ g (w j)) (g b)) =
    orbitSmulEquiv (n + 1) (n + k + 1) u
      (unitriangularOrbitMap (borderMat (matOfPair x) v w b))
  have hm : matOfPair (fun p ↦ g (x p)) = (u : R) • matOfPair x := by ext i j; rfl
  rw [show borderMat (matOfPair fun p ↦ g (x p)) (fun i ↦ g (v i)) (fun j ↦ g (w j)) (g b) =
      (u : R) • borderMat (matOfPair x) v w b by
    rw [hm, smul_borderMat]]
  rfl

private lemma unifBorderOrbitLaw_map_smul {R : Type*} [CommRing R] [Finite R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ] (u : Rˣ) (n k : ℕ) :
    unifBorderOrbitLaw (ξ.map ((u : R) * ·)) n k =
      (unifBorderOrbitLaw ξ n k).map (orbitSmulEquiv (n + 1) (n + k + 1) u) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  have : Nonempty R := ⟨0⟩
  let g : R → R := ((u : R) * ·)
  have hg : Function.Bijective g := Function.bijective_iff_has_inverse.mpr
    ⟨(((u⁻¹ : Rˣ) : R) * ·),
      fun x ↦ by simp [g, ← mul_assoc], fun x ↦ by simp [g, ← mul_assoc]⟩
  have hiid_mat : iidMatMeasure (ξ.map g) n (n + k) =
      (iidMatMeasure ξ n (n + k)).map (fun x p ↦ g (x p)) := by
    simpa [iidMatMeasure_def] using pi_map_mul_unit (ι := Fin n × Fin (n + k)) ξ u
  let eB : ((Fin n → R) × (Fin (n + k) → R) × R) ≃ ((Fin n → R) × (Fin (n + k) → R) × R) :=
    Equiv.prodCongr (Equiv.piCongrRight fun _ ↦ Equiv.ofBijective g hg)
      (Equiv.prodCongr (Equiv.piCongrRight fun _ ↦ Equiv.ofBijective g hg) (Equiv.ofBijective g hg))
  have hunif_b : uniformFinMeasure ((Fin n → R) × (Fin (n + k) → R) × R) =
      (uniformFinMeasure ((Fin n → R) × (Fin (n + k) → R) × R)).map (fun b ↦ eB b) := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hmeas_b : Measurable (fun b ↦ eB b) := fun _ _ ↦ (Set.toFinite _).measurableSet
    have hpre : (fun b ↦ eB b) ⁻¹' {y} = {eB.symm y} := by ext b; simp [Equiv.eq_symm_apply]
    rw [Measure.map_apply hmeas_b (measurableSet_singleton y), hpre,
      uniformFinMeasure_singleton, uniformFinMeasure_singleton]
  have h1 : Measurable (fun (x : Fin n × Fin (n + k) → R) p ↦ g (x p)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have h2 : Measurable (fun b : (Fin n → R) × (Fin (n + k) → R) × R ↦ eB b) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [unifBorderOrbitLaw_def, unifBorderOrbitLaw_def, hiid_mat]
  conv_lhs => rw [hunif_b]
  rw [Measure.map_prod_map (iidMatMeasure ξ n (n + k))
      (uniformFinMeasure ((Fin n → R) × (Fin (n + k) → R) × R)) h1 h2]
  have hmeas_orb : Measurable (fun p : (Fin n × Fin (n + k) → R) ×
      ((Fin n → R) × (Fin (n + k) → R) × R) ↦
      unitriangularOrbitMap (borderMat (matOfPair p.1) p.2.1 p.2.2.1 p.2.2.2)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hmeas_smul : Measurable (orbitSmulEquiv (n + 1) (n + k + 1) u) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [Measure.map_map hmeas_orb (h1.prodMap h2), Measure.map_map hmeas_smul hmeas_orb]
  congr 1; ext ⟨x, v, w, b⟩
  change unitriangularOrbitMap (borderMat (matOfPair fun p ↦ g (x p)) (eB (v, w, b)).1
      (eB (v, w, b)).2.1 (eB (v, w, b)).2.2) =
    orbitSmulEquiv (n + 1) (n + k + 1) u
      (unitriangularOrbitMap (borderMat (matOfPair x) v w b))
  have hm : matOfPair (fun p ↦ g (x p)) = (u : R) • matOfPair x := by ext i j; rfl
  rw [hm]; rw [show (eB (v, w, b)).1 = fun i ↦ (u : R) * v i from rfl,
    show (eB (v, w, b)).2.1 = fun j ↦ (u : R) * w j from rfl,
    show (eB (v, w, b)).2.2 = (u : R) * b from rfl, ← smul_borderMat]
  rfl

/-- **Exponential bordered unitriangular orbit mixing (Equation (2.2))**:
For any finite commutative local ring `R` and entry law `ξ` satisfying the sharp non-concentration
condition `NotSupportedOnIdealOrUnitSubringCoset ξ` (not supported on any coset of a proper ideal
or any coset of a unit-multiple of a proper unital subring), there exists `θ ∈ [0, 1)` depending
only on `(R, ξ)` such that for every `u : ℕ`, there is `C ≥ 0` with
`probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) ≤ C * θ ^ n` for all `n : ℕ`. -/
theorem exists_theta_probTvDist_unitriangularOrbit_border_le
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ]
    (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ u : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) ≤ C * θ ^ n := by
  classical
  by_cases htop : suppDiffSubgroup ξ = ⊤
  · exact exists_theta_probTvDist_unitriangularOrbit_border_le_of_addSubgroup R ξ
      (notSupportedOnAddSubgroupCoset_of_suppDiffSubgroup_eq_top htop)
  · obtain ⟨u₀, hu₀⟩ := exists_unit_mem_suppDiffSubgroup hξ
    let u₀inv : R := ((u₀⁻¹ : Rˣ) : R)
    let g : R → R := (u₀inv * ·)
    have hmeas_g : Measurable g := fun _ _ ↦ (Set.toFinite _).measurableSet
    let ξ' : Measure R := ξ.map g
    have : IsProbabilityMeasure ξ' :=
      (Measure.isProbabilityMeasure_map_iff hmeas_g.aemeasurable).mpr inferInstance
    have h1_mem : (1 : R) ∈ suppDiffSubgroup ξ' := by
      have hsub_le : (suppDiffSubgroup ξ).map (AddMonoidHom.mulLeft u₀inv) ≤
          suppDiffSubgroup ξ' := by
        rintro _ ⟨z, hz, rfl⟩
        rw [suppDiffSubgroup_def] at hz ⊢
        induction hz using AddSubgroup.closure_induction with
        | mem w hw =>
          rcases hw with ⟨x, y, hx, hy, rfl⟩
          refine AddSubgroup.subset_closure ⟨g x, g y, ?_, ?_, ?_⟩
          · rw [Measure.map_apply hmeas_g (measurableSet_singleton _)]
            exact lt_of_lt_of_le hx (measure_mono (Set.singleton_subset_iff.mpr rfl))
          · rw [Measure.map_apply hmeas_g (measurableSet_singleton _)]
            exact lt_of_lt_of_le hy (measure_mono (Set.singleton_subset_iff.mpr rfl))
          · change u₀inv * (x - y) = u₀inv * x - u₀inv * y; ring
        | zero => simp
        | add a b _ _ iha ihb =>
          rw [map_add]; exact AddSubgroup.add_mem _ iha ihb
        | neg a _ iha =>
          rw [map_neg]; exact AddSubgroup.neg_mem _ iha
      exact hsub_le ⟨(u₀ : R), hu₀, by simp [u₀inv]⟩
    have hSub' : ∀ S : Subring R, S ≠ ⊤ → ¬ (suppDiffSubgroup ξ' ≤ S.toAddSubgroup) := by
      intro S hS hle
      obtain ⟨c₀, hc₀⟩ := exists_mem_supp_pos ξ
      have hc₀' : 0 < ξ' {g c₀} := by
        rw [Measure.map_apply hmeas_g (measurableSet_singleton _)]
        exact lt_of_lt_of_le hc₀ (measure_mono (Set.singleton_subset_iff.mpr rfl))
      have hcos1 : ξ' ((g c₀ + ·) '' (suppDiffSubgroup ξ' : Set R)) = 1 :=
        measure_coset_suppDiffSubgroup_eq_one ξ' hc₀'
      have hsub1 : ξ' ((g c₀ + ·) '' (S : Set R)) = 1 := by
        refine le_antisymm (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ) ?_
        rw [← hcos1]
        exact measure_mono (Set.image_mono hle)
      have hcos_lt : ξ ((c₀ + ·) '' (((u₀ : R) * ·) '' (S : Set R))) < 1 := hξ.2 S hS u₀ c₀
      have heq_img : g ⁻¹' ((g c₀ + ·) '' (S : Set R)) =
          (c₀ + ·) '' (((u₀ : R) * ·) '' (S : Set R)) := by
        ext x
        constructor
        · rintro ⟨s, hs, hs_eq⟩
          refine ⟨(u₀ : R) * s, ⟨s, hs, rfl⟩, ?_⟩
          have h' : u₀inv * x = u₀inv * c₀ + s := hs_eq.symm
          calc c₀ + (u₀ : R) * s = (u₀ : R) * (u₀inv * c₀ + s) := by
                rw [mul_add, ← mul_assoc, show (u₀ : R) * u₀inv = 1 from Units.mul_inv u₀, one_mul]
            _ = (u₀ : R) * (u₀inv * x) := by rw [← h']
            _ = x := by rw [← mul_assoc, show (u₀ : R) * u₀inv = 1 from Units.mul_inv u₀, one_mul]
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          refine ⟨s, hs, ?_⟩
          change u₀inv * c₀ + s = u₀inv * (c₀ + (u₀ : R) * s)
          rw [mul_add, ← mul_assoc, show u₀inv * (u₀ : R) = 1 from Units.inv_mul u₀, one_mul]
      have hpre_eq : ξ' ((g c₀ + ·) '' (S : Set R)) =
          ξ ((c₀ + ·) '' (((u₀ : R) * ·) '' (S : Set R))) := by
        rw [Measure.map_apply hmeas_g (Set.toFinite _).measurableSet, heq_img]
      rw [hsub1] at hpre_eq
      exact lt_irrefl (1 : ℝ≥0∞) (hpre_eq ▸ hcos_lt)
    obtain ⟨θ, hθ0, hθ1, hmix⟩ :=
      exists_theta_probTvDist_unitriangularOrbit_border_le_of_one_mem_subgroup ξ' h1_mem hSub'
    refine ⟨θ, hθ0, hθ1, fun u ↦ ?_⟩
    obtain ⟨C, hC0, hbound⟩ := hmix u
    refine ⟨C, hC0, fun n ↦ ?_⟩
    have htv_eq : probTvDist (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) =
        probTvDist (iidBorderOrbitLaw ξ' n u) (unifBorderOrbitLaw ξ' n u) := by
      have hiid_eq : iidBorderOrbitLaw ξ' n u =
          (iidBorderOrbitLaw ξ n u).map (orbitSmulEquiv (n + 1) (n + u + 1) u₀⁻¹) := by
        simpa [ξ', g, u₀inv] using iidBorderOrbitLaw_map_smul ξ u₀⁻¹ n u
      have hunif_eq : unifBorderOrbitLaw ξ' n u =
          (unifBorderOrbitLaw ξ n u).map (orbitSmulEquiv (n + 1) (n + u + 1) u₀⁻¹) := by
        simpa [ξ', g, u₀inv] using unifBorderOrbitLaw_map_smul ξ u₀⁻¹ n u
      let e := orbitSmulEquiv (n + 1) (n + u + 1) u₀⁻¹
      have he_meas : Measurable e := fun _ _ ↦ (Set.toFinite _).measurableSet
      have he_symm_meas : Measurable e.symm := fun _ _ ↦ (Set.toFinite _).measurableSet
      refine le_antisymm ?_ ?_
      · have hle := probTvDist_map_le (iidBorderOrbitLaw ξ' n u) (unifBorderOrbitLaw ξ' n u)
          he_symm_meas
        have h1 : (iidBorderOrbitLaw ξ' n u).map e.symm = iidBorderOrbitLaw ξ n u := by
          rw [hiid_eq, Measure.map_map he_symm_meas he_meas, Equiv.symm_comp_self, Measure.map_id]
        have h2 : (unifBorderOrbitLaw ξ' n u).map e.symm = unifBorderOrbitLaw ξ n u := by
          rw [hunif_eq, Measure.map_map he_symm_meas he_meas, Equiv.symm_comp_self, Measure.map_id]
        rwa [h1, h2] at hle
      · rw [hiid_eq, hunif_eq]
        exact probTvDist_map_le (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u) he_meas
    rw [htv_eq]
    exact hbound n

end OrbitMixing

end Papers.arxiv_2609_10894
