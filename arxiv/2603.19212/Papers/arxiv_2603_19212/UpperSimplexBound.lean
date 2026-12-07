module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19212.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2603_19212.SmirnovStats

/-!
# Upper-Simplex Layer-Cake Decomposition and Analytic Helpers

Measurability, integrability, the dyadic layer-cake bound (Ford 2006, Lemma 3.6) relating
`U_k(v)` to `Vol(T(k, v, m + 1))`, and the volume, Stirling, weighted AM-GM, telescoping,
and factorial-tail estimates supporting `UpperSimplex.lean` for Jeremy Schlitt,
*Multiplication tables for integers with restricted prime factors* (`arXiv:2603.19212v2`).

## Main declarations

- `Papers.arxiv_2603_19212.measurableSet_upperSimplexRegion`
- `Papers.arxiv_2603_19212.measurableSet_upperBarrierRegion`
- `Papers.arxiv_2603_19212.upperIntegrand_nonneg`
- `Papers.arxiv_2603_19212.upperIntegrand_le_one`
- `Papers.arxiv_2603_19212.integrableOn_upperIntegrand`
- `Papers.arxiv_2603_19212.upperSimplexIntegral_le_tsum_volume_upperBarrierRegion`
- `Papers.arxiv_2603_19212.volume_upperSimplexRegion`
- `Papers.arxiv_2603_19212.volume_orderedSimplex_Icc`
- `Papers.arxiv_2603_19212.volume_rescaled_smirnov_left`
- `Papers.arxiv_2603_19212.volume_rescaled_smirnov_right`
- `Papers.arxiv_2603_19212.pow_mul_sub_pow_le`
- `Papers.arxiv_2603_19212.stirling_binom_ratio_le`
- `Papers.arxiv_2603_19212.sum_symmetric_three_halves_le`
- `Papers.arxiv_2603_19212.middle_factorial_tail_le`
- `Papers.arxiv_2603_19212.volume_single_block_raw`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Proof of Lemma 4.5 (Ford 2006 Lemma 3.6 dyadic layer-cake inequality):
  `upperSimplexIntegral_le_tsum_volume_upperBarrierRegion`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19212

open MeasureTheory Set Finset
open scoped ENNReal NNReal Pointwise

/-! ### Measurability, Pointwise Bounds, and Dyadic Layer-Cake Decomposition -/

/-- The ordered unit simplex `upperSimplexRegion k` is Lebesgue measurable. -/
lemma measurableSet_upperSimplexRegion (k : ℕ) : MeasurableSet (upperSimplexRegion k) := by
  have h : upperSimplexRegion k =
      (⋂ i : Fin k, {ξ : Fin k → ℝ | 0 ≤ ξ i}) ∩
      (⋂ i : Fin k, {ξ : Fin k → ℝ | ξ i ≤ 1}) ∩
      (⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≤ j), {ξ : Fin k → ℝ | ξ i ≤ ξ j}) := by
    ext ξ; simp only [mem_upperSimplexRegion_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      Monotone]
    tauto
  rw [h]
  exact ((MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i))
    |>.inter (MeasurableSet.iInter fun i ↦
      measurableSet_le (measurable_pi_apply i) measurable_const))
    |>.inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))

/-- The auxiliary barrier region `upperBarrierRegion k v γ` is Lebesgue measurable. -/
lemma measurableSet_upperBarrierRegion (k : ℕ) (v γ : ℝ) :
    MeasurableSet (upperBarrierRegion k v γ) := by
  have h : upperBarrierRegion k v γ = upperSimplexRegion k ∩
      ⋂ j : Fin k, {ξ : Fin k → ℝ | (2 : ℝ) ^ ((j.1 + 1 : ℝ) - γ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1), (2 : ℝ) ^ (v * ξ i)} := by
    ext ξ; simp only [mem_upperBarrierRegion_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [h]
  refine (measurableSet_upperSimplexRegion k).inter (MeasurableSet.iInter fun j ↦ ?_)
  refine measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ ?_)
  exact measurable_const.pow (measurable_const.mul (measurable_pi_apply i))

/-- The integrand `upperIntegrand k v ξ` is nonnegative everywhere. -/
lemma upperIntegrand_nonneg (k : ℕ) (v : ℝ) (ξ : Fin k → ℝ) :
    0 ≤ upperIntegrand k v ξ := by
  rw [upperIntegrand_def, Finset.le_inf'_iff]
  intro j _
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), (2 : ℝ) ^ (v * ξ i) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  positivity

/-- The integrand `upperIntegrand k v ξ` is at most `1` everywhere (taking `j = 0`). -/
lemma upperIntegrand_le_one (k : ℕ) (v : ℝ) (ξ : Fin k → ℝ) :
    upperIntegrand k v ξ ≤ 1 := by
  rw [upperIntegrand_def]
  refine (Finset.inf'_le (f := fun j : Fin (k + 1) ↦ (2 : ℝ) ^ (-(j.1 : ℝ)) *
    ((∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), (2 : ℝ) ^ (v * ξ i)) + 1))
    (Finset.mem_univ (0 : Fin (k + 1)))).trans_eq ?_
  simp

private lemma continuous_finset_inf'_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs fun i ↦ f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hse : s.Nonempty
    · have heq : (fun x ↦ (insert a s).inf' hs fun i ↦ f i x) =
          fun x ↦ min (f a x) (s.inf' hse fun i ↦ f i x) := by
        ext x; exact Finset.inf'_insert hse _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hse fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hse
      simpa using hf a (Finset.mem_insert_self a ∅)

/-- The integrand `upperIntegrand k v` is continuous, hence measurable. -/
private lemma continuous_upperIntegrand (k : ℕ) (v : ℝ) :
    Continuous (upperIntegrand k v) := by
  have hdef : upperIntegrand k v = fun ξ ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (k + 1) ↦
        (2 : ℝ) ^ (-(j.1 : ℝ)) *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), (2 : ℝ) ^ (v * ξ i)) + 1) := by
    ext ξ; exact upperIntegrand_def k v ξ
  rw [hdef]
  refine continuous_finset_inf'_aux Finset.univ Finset.univ_nonempty
    (fun (j : Fin (k + 1)) (ξ : Fin k → ℝ) ↦ (2 : ℝ) ^ (-(j.1 : ℝ)) *
      ((∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), (2 : ℝ) ^ (v * ξ i)) + 1))
    fun j _ ↦ ?_
  have hsum : Continuous (fun ξ : Fin k → ℝ ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), (2 : ℝ) ^ (v * ξ i)) := by
    classical
    induction (Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1)) using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.rpow (continuous_const.mul (continuous_apply a))
        fun _ ↦ Or.inl (by norm_num)).add ih
  exact continuous_const.mul (hsum.add continuous_const)

/-- The ordered unit simplex has Lebesgue measure at most `1`. -/
lemma volume_upperSimplexRegion_le_one (k : ℕ) :
    volume (upperSimplexRegion k) ≤ 1 := by
  have hsub : upperSimplexRegion k ⊆ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) := by
    intro ξ hξ i _
    exact ⟨(mem_upperSimplexRegion_iff.mp hξ).1 i, (mem_upperSimplexRegion_iff.mp hξ).2.1 i⟩
  calc volume (upperSimplexRegion k)
      ≤ volume (Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)) := measure_mono hsub
    _ = ∏ _ : Fin k, volume (Set.Icc (0 : ℝ) 1) := volume_pi_pi _
    _ = 1 := by simp [Real.volume_Icc]

/-- The integrand `upperIntegrand k v` is integrable on `upperSimplexRegion k`. -/
lemma integrableOn_upperIntegrand (k : ℕ) (v : ℝ) :
    IntegrableOn (upperIntegrand k v) (upperSimplexRegion k) volume := by
  have hfin : volume (upperSimplexRegion k) < ⊤ :=
    (volume_upperSimplexRegion_le_one k).trans_lt ENNReal.one_lt_top
  refine IntegrableOn.of_bound hfin (continuous_upperIntegrand k v).aestronglyMeasurable 1 ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (upperIntegrand_nonneg k v ξ)]
  exact upperIntegrand_le_one k v ξ

/-- Dyadic layer-cake bound (Ford 2006, Lemma 3.6): for `v ≥ 0`,
`U_k(v) ≤ ∑' m : ℕ, 2^(1 - m) * Vol(T(k, v, m + 1))`. -/
theorem upperSimplexIntegral_le_tsum_volume_upperBarrierRegion (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    upperSimplexIntegral k v ≤
      ∑' m : ℕ, (2 : ℝ) ^ (1 - (m : ℝ)) *
        (volume (upperBarrierRegion k v ((m : ℝ) + 1))).toReal := by
  rw [upperSimplexIntegral_def]
  have hmeas_int : Measurable (upperIntegrand k v) := (continuous_upperIntegrand k v).measurable
  have hmeas_S : MeasurableSet (upperSimplexRegion k) := measurableSet_upperSimplexRegion k
  have hfin_S : volume (upperSimplexRegion k) < ⊤ :=
    (volume_upperSimplexRegion_le_one k).trans_lt ENNReal.one_lt_top
  let A : ℕ → Set (Fin k → ℝ) := fun m ↦
    upperSimplexRegion k ∩ {ξ | (2 : ℝ) ^ (-(m : ℝ)) < upperIntegrand k v ξ ∧
      upperIntegrand k v ξ ≤ (2 : ℝ) ^ (1 - (m : ℝ))}
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
    hmeas_S.inter ((measurableSet_lt measurable_const hmeas_int).inter
      (measurableSet_le hmeas_int measurable_const))
  have hA_sub : ∀ m, A m ⊆ upperBarrierRegion k v ((m : ℝ) + 1) := by
    intro m ξ ⟨hξS, hgt, _⟩
    refine mem_upperBarrierRegion_iff.mpr ⟨hξS, fun j ↦ ?_⟩
    let j' : Fin (k + 1) := ⟨j.1 + 1, by omega⟩
    have hinf : upperIntegrand k v ξ ≤ (2 : ℝ) ^ (-(j'.1 : ℝ)) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j'.1),
          (2 : ℝ) ^ (v * ξ i)) + 1) := by
      rw [upperIntegrand_def]
      exact Finset.inf'_le _ (Finset.mem_univ j')
    have hlt := hgt.trans_le hinf
    have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.1 < j'.1) =
        Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1) := by
      ext i; simp [j']
    rw [hfilt] at hlt
    set S := ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1), (2 : ℝ) ^ (v * ξ i)
    have hS_ge1 : 1 ≤ S := by
      have hmem : j ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1) := by simp
      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (v * ξ j) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_nonneg hv ((mem_upperSimplexRegion_iff.mp hξS).1 j))
        _ ≤ S := Finset.single_le_sum (f := fun i : Fin k ↦ (2 : ℝ) ^ (v * ξ i))
            (fun i _ ↦ by positivity) hmem
    have hS1_le : S + 1 ≤ 2 * S := by linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((j.1 + 1 : ℝ)) := by positivity
    have hmul : (2 : ℝ) ^ ((j.1 + 1 : ℝ) - (m : ℝ)) < S + 1 := by
      have h1 : (2 : ℝ) ^ ((j.1 + 1 : ℝ)) * (2 : ℝ) ^ (-(m : ℝ)) <
          (2 : ℝ) ^ ((j.1 + 1 : ℝ)) * ((2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℝ)) * (S + 1)) :=
        mul_lt_mul_of_pos_left hlt h2pos
      have hlhs : (2 : ℝ) ^ ((j.1 + 1 : ℝ)) * (2 : ℝ) ^ (-(m : ℝ)) =
          (2 : ℝ) ^ ((j.1 + 1 : ℝ) - (m : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
      have hrhs : (2 : ℝ) ^ ((j.1 + 1 : ℝ)) * ((2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℝ)) * (S + 1)) =
          S + 1 := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have : (j.1 + 1 : ℝ) + -((j.1 + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
        rw [this, Real.rpow_zero, one_mul]
      linarith
    have hdiv : (2 : ℝ) ^ ((j.1 + 1 : ℝ) - ((m : ℝ) + 1)) ≤ S := by
      have h2eq : (2 : ℝ) ^ ((j.1 + 1 : ℝ) - (m : ℝ)) =
          2 * (2 : ℝ) ^ ((j.1 + 1 : ℝ) - ((m : ℝ) + 1)) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ ((j.1 + 1 : ℝ) - ((m : ℝ) + 1)) =
            (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((j.1 + 1 : ℝ) - ((m : ℝ) + 1)) by simp,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      linarith
    exact hdiv
  have hpos_int : ∀ ξ, 0 < upperIntegrand k v ξ := fun ξ ↦ by
    rw [upperIntegrand_def, Finset.lt_inf'_iff]
    intro j _
    have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), (2 : ℝ) ^ (v * ξ i) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    positivity
  have hcov : upperSimplexRegion k ⊆ ⋃ m : ℕ, A m := by
    intro ξ hξ
    have hpos := hpos_int ξ
    have hle1 := upperIntegrand_le_one k v ξ
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_nonpos : Real.log (upperIntegrand k v ξ) ≤ 0 := Real.log_nonpos hpos.le hle1
    let m : ℕ := ⌊-Real.log (upperIntegrand k v ξ) / Real.log 2⌋₊ + 1
    refine mem_iUnion.mpr ⟨m, hξ, ?_, ?_⟩
    · have hlt : -Real.log (upperIntegrand k v ξ) / Real.log 2 < (m : ℝ) := by
        dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _
      have h1 : -(m : ℝ) * Real.log 2 < Real.log (upperIntegrand k v ξ) := by
        have := (div_lt_iff₀ hlog2).mp hlt
        linarith
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      exact (Real.exp_lt_exp.mpr h1).trans_eq (Real.exp_log hpos)
    · have hle : ((m : ℝ) - 1) ≤ -Real.log (upperIntegrand k v ξ) / Real.log 2 := by
        have hnn : 0 ≤ -Real.log (upperIntegrand k v ξ) / Real.log 2 :=
          div_nonneg (neg_nonneg.mpr hlog_nonpos) hlog2.le
        have := Nat.floor_le hnn
        dsimp only [m]; push_cast; linarith
      have h1 : Real.log (upperIntegrand k v ξ) ≤ (1 - (m : ℝ)) * Real.log 2 := by
        have := (le_div_iff₀ hlog2).mp hle
        linarith
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr h1)
  have hpw : ∀ ξ ∈ upperSimplexRegion k,
      ENNReal.ofReal (upperIntegrand k v ξ) ≤
        ∑' m : ℕ, (A m).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (1 - (m : ℝ)))) ξ := by
    intro ξ hξ
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hcov hξ)
    refine le_trans ?_ (le_tsum (f := fun m : ℕ ↦
      (A m).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (1 - (m : ℝ)))) ξ) m)
    rw [indicator_of_mem hm]
    exact ENNReal.ofReal_le_ofReal hm.2.2
  have hlint : ∫⁻ ξ in upperSimplexRegion k, ENNReal.ofReal (upperIntegrand k v ξ) ≤
      ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (1 - (m : ℝ))) *
        volume (upperBarrierRegion k v ((m : ℝ) + 1)) := by
    calc ∫⁻ ξ in upperSimplexRegion k, ENNReal.ofReal (upperIntegrand k v ξ)
        ≤ ∫⁻ ξ in upperSimplexRegion k,
            ∑' m : ℕ, (A m).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (1 - (m : ℝ)))) ξ :=
          setLIntegral_mono' hmeas_S hpw
      _ = ∑' m : ℕ, ∫⁻ ξ in upperSimplexRegion k,
            (A m).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (1 - (m : ℝ)))) ξ :=
          lintegral_tsum fun m ↦ (measurable_const.indicator (hA_meas m)).aemeasurable
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (1 - (m : ℝ))) *
            volume (upperBarrierRegion k v ((m : ℝ) + 1)) := by
          refine tsum_le_tsum fun m ↦ ?_
          rw [setLIntegral_indicator (hA_meas m), setLIntegral_const]
          have hsub : A m ∩ upperSimplexRegion k ⊆ upperBarrierRegion k v ((m : ℝ) + 1) :=
            inter_subset_left.trans (hA_sub m)
          exact mul_le_mul_right (measure_mono hsub) _
  have hsum_term : Summable fun m : ℕ ↦ (2 : ℝ) ^ (1 - (m : ℝ)) *
      (volume (upperBarrierRegion k v ((m : ℝ) + 1))).toReal := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (fun m ↦ ?_) ((summable_geometric_two).mul_left 2)
    have hvol : (volume (upperBarrierRegion k v ((m : ℝ) + 1))).toReal ≤ 1 := by
      have hsub : upperBarrierRegion k v ((m : ℝ) + 1) ⊆ upperSimplexRegion k :=
        fun _ h ↦ (mem_upperBarrierRegion_iff.mp h).1
      exact (ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono hsub).trans (volume_upperSimplexRegion_le_one k))).trans_eq
        ENNReal.toReal_one
    have hpow : (2 : ℝ) ^ (1 - (m : ℝ)) = 2 * ((1 / 2 : ℝ) ^ m) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast,
        div_eq_mul_inv, one_div, inv_pow]
    rw [hpow]
    calc 2 * (1 / 2 : ℝ) ^ m * (volume (upperBarrierRegion k v ((m : ℝ) + 1))).toReal
        ≤ 2 * (1 / 2 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = 2 * (1 / 2 : ℝ) ^ m := mul_one _
  have htsum_eq : ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (1 - (m : ℝ))) *
        volume (upperBarrierRegion k v ((m : ℝ) + 1)) =
      ENNReal.ofReal (∑' m : ℕ, (2 : ℝ) ^ (1 - (m : ℝ)) *
        (volume (upperBarrierRegion k v ((m : ℝ) + 1))).toReal) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      hsum_term]
    refine tsum_congr fun m ↦ ?_
    have hfin : volume (upperBarrierRegion k v ((m : ℝ) + 1)) ≠ ⊤ :=
      ((measure_mono fun _ h ↦ (mem_upperBarrierRegion_iff.mp h).1).trans_lt hfin_S).ne
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]
  have hint_eq := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (upperSimplexRegion k))
    (Filter.Eventually.of_forall fun ξ ↦ upperIntegrand_nonneg k v ξ)
    (continuous_upperIntegrand k v).aestronglyMeasurable
  rw [hint_eq]
  rw [htsum_eq] at hlint
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg fun m ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg))

/-! ### Elementary Volume, Stirling, and Combinatorial Helpers -/

/-- The Lebesgue volume of the ordered unit simplex `upperSimplexRegion k` is `1 / k!`. -/
lemma volume_upperSimplexRegion (k : ℕ) :
    (volume (upperSimplexRegion k)).toReal = 1 / (k.factorial : ℝ) := by
  have heq : smirnovRegion k ((k : ℝ) + 1) 1 = upperSimplexRegion k := by
    ext ξ
    simp only [mem_smirnovRegion_iff, mem_upperSimplexRegion_iff, div_one]
    refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨h0, h1, hm⟩ ↦ ⟨h0, h1, hm, fun i ↦ ?_⟩⟩
    have hi : (i.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
    linarith [h0 i]
  have hprob : smirnovProb k ((k : ℝ) + 1) 1 = 1 := by
    rw [smirnovProb_def, measureReal_def]
    have hset : Set.univ.pi (fun _ : Fin k ↦ Set.Ioc (0 : ℝ) 1) ⊆
        {x : Fin k → ℝ | ∀ i : Fin k,
          ((i.1 + 1 : ℝ) - ((k : ℝ) + 1)) / 1 ≤ TauCeti.orderStatistic i x} := by
      intro x hx i
      have hi : (i.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
      have hord_nn : 0 ≤ TauCeti.orderStatistic i x := by
        by_contra hlt
        push Not at hlt
        have hcard := (TauCeti.orderStatistic_lt_iff i x 0).mp hlt
        have hemp : (Finset.univ.filter fun j : Fin k ↦ x j < 0) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          exact (hx j (mem_univ j)).1.le
        rw [hemp, Finset.card_empty] at hcard
        omega
      linarith
    have hμ_one : (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1)
        (Set.univ.pi (fun _ : Fin k ↦ Set.Ioc (0 : ℝ) 1)) = 1 := by
      rw [Measure.pi_pi]
      refine Finset.prod_eq_one fun _ _ ↦ ?_
      rw [TauCeti.Probability.uniformMeasure_apply]
      simp [Real.volume_Ioc]
    have hle : (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1)
        {x : Fin k → ℝ | ∀ i : Fin k,
          ((i.1 + 1 : ℝ) - ((k : ℝ) + 1)) / 1 ≤ TauCeti.orderStatistic i x} ≤ 1 := prob_le_one
    have hge : 1 ≤ (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1)
        {x : Fin k → ℝ | ∀ i : Fin k,
          ((i.1 + 1 : ℝ) - ((k : ℝ) + 1)) / 1 ≤ TauCeti.orderStatistic i x} :=
      hμ_one ▸ measure_mono hset
    rw [le_antisymm hle hge, ENNReal.toReal_one]
  have hbridge := smirnovProb_eq_factorial_mul_volume k ((k : ℝ) + 1) 1
  rw [heq, hprob] at hbridge
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  field_simp [hfac.ne']
  linarith

/-- Volume of an ordered simplex inside `[s, t]^q` is `(t - s)^q / q!` when `s ≤ t`. -/
lemma volume_orderedSimplex_Icc (q : ℕ) {s t : ℝ} (hst : s ≤ t) :
    (volume {x : Fin q → ℝ | (∀ i, s ≤ x i) ∧ (∀ i, x i ≤ t) ∧ Monotone x}).toReal =
      (t - s) ^ q / (q.factorial : ℝ) := by
  by_cases heq : s = t
  · subst heq
    by_cases hq : q = 0
    · subst hq
      have hset : {x : Fin 0 → ℝ | (∀ i, s ≤ x i) ∧ (∀ i, x i ≤ s) ∧ Monotone x} =
          Set.univ.pi (fun _ : Fin 0 ↦ Set.univ) := by
        ext x; simp [Monotone]
      rw [hset, volume_pi_pi]
      simp
    · have hsub : {x : Fin q → ℝ | (∀ i, s ≤ x i) ∧ (∀ i, x i ≤ s) ∧ Monotone x} ⊆
          {fun _ : Fin q ↦ s} := by
        intro x hx; ext i; exact le_antisymm (hx.2.1 i) (hx.1 i)
      have hzero : volume {x : Fin q → ℝ | (∀ i, s ≤ x i) ∧ (∀ i, x i ≤ s) ∧ Monotone x} = 0 := by
        refine measure_mono_null hsub ?_
        have : Nonempty (Fin q) := ⟨⟨0, Nat.pos_of_ne_zero hq⟩⟩
        exact measure_singleton _
      simp [hzero, zero_pow hq]
  · have hlt : s < t := lt_of_le_of_ne hst heq
    have hts : 0 < t - s := sub_pos.mpr hlt
    have hpre : {x : Fin q → ℝ | (∀ i, s ≤ x i) ∧ (∀ i, x i ≤ t) ∧ Monotone x} =
        (fun y : Fin q → ℝ ↦ (-(fun _ ↦ s)) + y) ⁻¹' ((t - s) • upperSimplexRegion q) := by
      ext x
      simp only [mem_ofPred_eq, Set.mem_preimage, Set.mem_smul_set]
      constructor
      · intro ⟨hlo, hhi, hm⟩
        refine ⟨fun i ↦ (x i - s) / (t - s), ?_, ?_⟩
        · refine mem_upperSimplexRegion_iff.mpr ⟨fun i ↦ div_nonneg (sub_nonneg.mpr (hlo i)) hts.le,
            fun i ↦ (div_le_one hts).mpr (sub_le_sub_right (hhi i) s), fun i j hij ↦
            div_le_div_of_nonneg_right (sub_le_sub_right (hm hij) s) hts.le⟩
        · ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hts.ne']; ring
      · rintro ⟨ξ, hξ, hEq⟩
        rcases mem_upperSimplexRegion_iff.mp hξ with ⟨h0, h1, hm⟩
        have hx : ∀ i, x i = s + (t - s) * ξ i := fun i ↦ by
          have := congr_fun hEq i
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this
          linarith
        refine ⟨fun i ↦ by rw [hx]; nlinarith [h0 i],
          fun i ↦ by rw [hx]; nlinarith [h1 i],
          fun i j hij ↦ by rw [hx, hx]; nlinarith [hm hij]⟩
    rw [hpre, measure_preimage_add, Measure.addHaar_smul, Module.finrank_pi, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), abs_of_pos (pow_pos hts q),
      volume_upperSimplexRegion, mul_one_div]

/-- Volume of a rescaled left-block Smirnov region in `[0, s]^p`. -/
lemma volume_rescaled_smirnov_left (p : ℕ) {s u : ℝ} (hs : 0 < s) :
    volume {x : Fin p → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ s) ∧ Monotone x ∧
        ∀ i : Fin p, (i.1 + 1 : ℝ) - u ≤ x i} =
      ENNReal.ofReal (s ^ p / (p.factorial : ℝ) * smirnovProb p u s) := by
  have himg : {x : Fin p → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ s) ∧ Monotone x ∧
        ∀ i : Fin p, (i.1 + 1 : ℝ) - u ≤ x i} = s • smirnovRegion p u s := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_smul_set, mem_smirnovRegion_iff]
    constructor
    · intro ⟨h0, hsx, hm, hbar⟩
      refine ⟨fun i ↦ x i / s, ⟨fun i ↦ div_nonneg (h0 i) hs.le,
        fun i ↦ (div_le_one hs).mpr (hsx i),
        fun i j hij ↦ div_le_div_of_nonneg_right (hm hij) hs.le,
        fun i ↦ div_le_div_of_nonneg_right (hbar i) hs.le⟩, ?_⟩
      ext i; simp only [Pi.smul_apply, smul_eq_mul]; exact mul_div_cancel₀ _ hs.ne'
    · rintro ⟨ξ, ⟨h0, h1, hm, hbar⟩, rfl⟩
      refine ⟨fun i ↦ mul_nonneg hs.le (h0 i),
        fun i ↦ by simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [h1 i],
        fun i j hij ↦ mul_le_mul_of_nonneg_left (hm hij) hs.le,
        fun i ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (div_le_iff₀' hs).mp (hbar i)
  have hfin : volume (smirnovRegion p u s) ≠ ⊤ := by
    have hsub : smirnovRegion p u s ⊆ upperSimplexRegion p :=
      fun ξ h ↦ mem_upperSimplexRegion_iff.mpr
        ⟨(mem_smirnovRegion_iff.mp h).1, (mem_smirnovRegion_iff.mp h).2.1,
          (mem_smirnovRegion_iff.mp h).2.2.1⟩
    exact ((measure_mono hsub).trans_lt
      ((volume_upperSimplexRegion_le_one p).trans_lt ENNReal.one_lt_top)).ne
  have hvol : (volume (smirnovRegion p u s)).toReal = smirnovProb p u s / (p.factorial : ℝ) := by
    have hbr := smirnovProb_eq_factorial_mul_volume p u s
    have hfac : (0 : ℝ) < (p.factorial : ℝ) := by positivity
    field_simp [hfac.ne'] at hbr ⊢
    linarith
  rw [himg, Measure.addHaar_smul, Module.finrank_pi, Fintype.card_fin, abs_of_pos (pow_pos hs p),
    ← ENNReal.ofReal_toReal hfin, hvol, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Volume of a shifted and rescaled right-block Smirnov region in `[t, v]^d`. -/
lemma volume_rescaled_smirnov_right (d : ℕ) {t v u : ℝ} (htv : t < v) :
    volume {x : Fin d → ℝ | (∀ i, t ≤ x i) ∧ (∀ i, x i ≤ v) ∧ Monotone x ∧
        ∀ i : Fin d, t + ((i.1 + 1 : ℝ) - u) ≤ x i} =
      ENNReal.ofReal ((v - t) ^ d / (d.factorial : ℝ) * smirnovProb d u (v - t)) := by
  have hvt : 0 < v - t := sub_pos.mpr htv
  have hpre : {x : Fin d → ℝ | (∀ i, t ≤ x i) ∧ (∀ i, x i ≤ v) ∧ Monotone x ∧
        ∀ i : Fin d, t + ((i.1 + 1 : ℝ) - u) ≤ x i} =
      (fun y : Fin d → ℝ ↦ (-(fun _ ↦ t)) + y) ⁻¹'
        {z : Fin d → ℝ | (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ v - t) ∧ Monotone z ∧
          ∀ i : Fin d, (i.1 + 1 : ℝ) - u ≤ z i} := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_preimage, Pi.add_apply, Pi.neg_apply]
    constructor
    · intro ⟨hlo, hhi, hm, hbar⟩
      exact ⟨fun i ↦ by linarith [hlo i], fun i ↦ by linarith [hhi i],
        fun i j hij ↦ by simp only [Pi.add_apply, Pi.neg_apply]; linarith [hm hij],
        fun i ↦ by linarith [hbar i]⟩
    · intro ⟨hlo, hhi, hm, hbar⟩
      exact ⟨fun i ↦ by linarith [hlo i], fun i ↦ by linarith [hhi i],
        fun i j hij ↦ by
          have := hm hij
          simp only [Pi.add_apply, Pi.neg_apply] at this
          linarith,
        fun i ↦ by linarith [hbar i]⟩
  rw [hpre, measure_preimage_add, volume_rescaled_smirnov_left d hvt]

/-- Weighted AM-GM bound: for `p ≥ 1`, `d ≥ 1`, and `0 ≤ t ≤ v`,
`t^p * (v - t)^d ≤ v^(p + d) * (p^p * d^d / (p + d)^(p + d))`. -/
lemma pow_mul_sub_pow_le {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) {t v : ℝ}
    (ht0 : 0 ≤ t) (htv : t ≤ v) :
    t ^ p * (v - t) ^ d ≤
      v ^ (p + d) * ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hN_pos : (0 : ℝ) < ((p + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p + d)
  have hN_eq : ((p + d : ℕ) : ℝ) = (p : ℝ) + (d : ℝ) := by push_cast; rfl
  have hw1 : 0 ≤ (p : ℝ) / ((p + d : ℕ) : ℝ) := by positivity
  have hw2 : 0 ≤ (d : ℝ) / ((p + d : ℕ) : ℝ) := by positivity
  have hwsum : (p : ℝ) / ((p + d : ℕ) : ℝ) + (d : ℝ) / ((p + d : ℕ) : ℝ) = 1 := by
    rw [← add_div, ← hN_eq, div_self hN_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (div_nonneg ht0 hp_pos.le) (div_nonneg (sub_nonneg.mpr htv) hd_pos.le) hwsum
  have hrhs : (p : ℝ) / ((p + d : ℕ) : ℝ) * (t / (p : ℝ)) +
      (d : ℝ) / ((p + d : ℕ) : ℝ) * ((v - t) / (d : ℝ)) = v / ((p + d : ℕ) : ℝ) := by
    field_simp [hp_pos.ne', hd_pos.ne', hN_pos.ne']; ring
  rw [hrhs] at hamgm
  have hpow := pow_le_pow_left₀ (by positivity) hamgm (p + d)
  rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (div_nonneg ht0 hp_pos.le),
    ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (div_nonneg (sub_nonneg.mpr htv) hd_pos.le),
    div_mul_cancel₀ _ hN_pos.ne', div_mul_cancel₀ _ hN_pos.ne',
    Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow, div_pow] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (p : ℝ) ^ p * (d : ℝ) ^ d)
  have hlhs_eq : t ^ p / (p : ℝ) ^ p * ((v - t) ^ d / (d : ℝ) ^ d) *
      ((p : ℝ) ^ p * (d : ℝ) ^ d) = t ^ p * (v - t) ^ d := by
    field_simp [hp_pos.ne', hd_pos.ne']
  rw [hlhs_eq] at hmul
  exact hmul.trans_eq (by ring)

/-- Stirling bound on the central binomial-type ratio: for `p ≥ 1`, `d ≥ 1`, setting `N = p + d`,
`(N! / (p! * d!)) * (p^p * d^d / N^N) ≤ √N / (√p * √d)`. -/
lemma stirling_binom_ratio_le {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) :
    (((p + d).factorial : ℝ) / ((p.factorial : ℝ) * (d.factorial : ℝ))) *
        ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d)) ≤
      Real.sqrt ((p + d : ℕ) : ℝ) / (Real.sqrt (p : ℝ) * Real.sqrt (d : ℝ)) := by
  set N := p + d
  have hN1 : 1 ≤ N := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN1
  have hN_ub : (N.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (N : ℝ) *
      ((N : ℝ) / Real.exp 1) ^ N := by
    rw [hm]
    have hle := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    rw [Function.comp_apply, Function.comp_apply, Stirling.stirlingSeq_one,
      Stirling.stirlingSeq] at hle
    have h1 := (div_le_iff₀ (by positivity : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1))).mp hle
    rw [Real.sqrt_mul (by norm_num)] at h1
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    exact h1.trans_eq (by field_simp [h2ne])
  have hp_lb : Real.sqrt (2 * Real.pi * (p : ℝ)) * ((p : ℝ) / Real.exp 1) ^ p ≤
      (p.factorial : ℝ) := Stirling.le_factorial_stirling p
  have hd_lb : Real.sqrt (2 * Real.pi * (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ d ≤
      (d.factorial : ℝ) := Stirling.le_factorial_stirling d
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hfac_div : (N.factorial : ℝ) / ((p.factorial : ℝ) * (d.factorial : ℝ)) ≤
      (Real.exp 1 * Real.sqrt (N : ℝ) * ((N : ℝ) / Real.exp 1) ^ N) /
        ((Real.sqrt (2 * Real.pi * (p : ℝ)) * ((p : ℝ) / Real.exp 1) ^ p) *
          (Real.sqrt (2 * Real.pi * (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ d)) := by
    exact div_le_div₀ (by positivity) hN_ub (by positivity)
      (mul_le_mul hp_lb hd_lb (by positivity) (by positivity))
  have hstep1 := mul_le_mul_of_nonneg_right hfac_div
    (by positivity : 0 ≤ (p : ℝ) ^ p * (d : ℝ) ^ d / (N : ℝ) ^ N)
  have hsimp : (Real.exp 1 * Real.sqrt (N : ℝ) * ((N : ℝ) / Real.exp 1) ^ N) /
        ((Real.sqrt (2 * Real.pi * (p : ℝ)) * ((p : ℝ) / Real.exp 1) ^ p) *
          (Real.sqrt (2 * Real.pi * (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ d)) *
        ((p : ℝ) ^ p * (d : ℝ) ^ d / (N : ℝ) ^ N) =
      (Real.exp 1 / (2 * Real.pi)) *
        (Real.sqrt (N : ℝ) / (Real.sqrt (p : ℝ) * Real.sqrt (d : ℝ))) := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [Real.sqrt_mul h2pi_pos.le, Real.sqrt_mul h2pi_pos.le, div_pow, div_pow, div_pow,
      show (Real.exp 1) ^ N = (Real.exp 1) ^ p * (Real.exp 1) ^ d from pow_add _ p d]
    have hne_e : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hne_p : (p : ℝ) ^ p ≠ 0 := by positivity
    have hne_d : (d : ℝ) ^ d ≠ 0 := by positivity
    have hne_N : (N : ℝ) ^ N ≠ 0 := by positivity
    have hne_sqp : Real.sqrt (p : ℝ) ≠ 0 := by positivity
    have hne_sqd : Real.sqrt (d : ℝ) ≠ 0 := by positivity
    have hne_sq2pi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hne_e, hne_p, hne_d, hne_N, hne_sqp, hne_sqd, hne_sq2pi]
    exact (Real.sq_sqrt h2pi_pos.le).symm
  rw [hsimp] at hstep1
  have he_lt : Real.exp 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
  exact hstep1.trans (by
    calc (Real.exp 1 / (2 * Real.pi)) *
          (Real.sqrt (N : ℝ) / (Real.sqrt (p : ℝ) * Real.sqrt (d : ℝ)))
        ≤ 1 * (Real.sqrt (N : ℝ) / (Real.sqrt (p : ℝ) * Real.sqrt (d : ℝ))) :=
          mul_le_mul_of_nonneg_right he_lt (by positivity)
      _ = _ := one_mul _)

/-- Elementary telescoping bound: `∑_{a=1}^M 1 / (a * √a) ≤ 3`. -/
private lemma sum_inv_mul_sqrt_le (M : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, 1 / ((a : ℝ) * Real.sqrt (a : ℝ)) ≤ 3 := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · suffices h : ∀ n : ℕ, 1 ≤ n →
          ∑ a ∈ Finset.Icc 1 n, 1 / ((a : ℝ) * Real.sqrt (a : ℝ)) ≤ 3 - 2 / Real.sqrt (n : ℝ) by
        have := h (m + 1) (by omega)
        have hpos : (0 : ℝ) ≤ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
        linarith
      intro n hn
      induction n with
      | zero => omega
      | succ r ihr =>
        by_cases hr : r = 0
        · subst hr; simp; norm_num
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
          have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hstep : 1 / (((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 1 : ℕ) : ℝ)) ≤
              2 / Real.sqrt (r : ℝ) - 2 / Real.sqrt ((r + 1 : ℕ) : ℝ) := by
            have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
            have hr1p : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
            have hsr : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrp
            have hsr1 : 0 < Real.sqrt ((r + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hr1p
            have hle_s : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r + 1 : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by push_cast; linarith)
            have hdiff : Real.sqrt ((r + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (r : ℝ) ^ 2 = 1 := by
              rw [Real.sq_sqrt hr1p.le, Real.sq_sqrt hrp.le]; push_cast; ring
            have hprod : (Real.sqrt ((r + 1 : ℕ) : ℝ) - Real.sqrt (r : ℝ)) *
                (Real.sqrt ((r + 1 : ℕ) : ℝ) + Real.sqrt (r : ℝ)) = 1 := by
              linarith
            rw [div_sub_div _ _ hsr.ne' hsr1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : Real.sqrt (r : ℝ) * Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
              calc Real.sqrt (r : ℝ) * Real.sqrt ((r + 1 : ℕ) : ℝ)
                  ≤ Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 1 : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_right hle_s hsr1.le
                _ = ((r + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hr1p.le
            have h2 : 1 ≤ 2 * (Real.sqrt ((r + 1 : ℕ) : ℝ) - Real.sqrt (r : ℝ)) *
                Real.sqrt ((r + 1 : ℕ) : ℝ) := by
              have h3 : Real.sqrt ((r + 1 : ℕ) : ℝ) + Real.sqrt (r : ℝ) ≤
                  2 * Real.sqrt ((r + 1 : ℕ) : ℝ) := by linarith
              have h4 := mul_le_mul_of_nonneg_left h3
                (sub_nonneg.mpr hle_s)
              linarith
            nlinarith
          linarith [ihr hr1]

/-- Key symmetric sum bound: for every `k : ℕ`,
`∑_{a=1}^{k-1} (k * √k) / (a * √a * (k - a) * √(k - a)) ≤ 18`. -/
lemma sum_symmetric_three_halves_le (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 (k - 1),
      ((k : ℝ) * Real.sqrt (k : ℝ)) /
        (((a : ℝ) * Real.sqrt (a : ℝ)) * (((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ))) ≤
      18 := by
  by_cases hk : k ≤ 1
  · have : Finset.Icc 1 (k - 1) = ∅ := by ext x; simp; omega
    rw [this]; simp
  · push Not at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpt : ∀ a ∈ Finset.Icc 1 (k - 1),
        ((k : ℝ) * Real.sqrt (k : ℝ)) /
          (((a : ℝ) * Real.sqrt (a : ℝ)) * (((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ))) ≤
          3 * (1 / ((a : ℝ) * Real.sqrt (a : ℝ))) +
          3 * (1 / (((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ))) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hak : a ≤ k - 1 := (Finset.mem_Icc.mp ha).2
      have hka1 : 1 ≤ k - a := by omega
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      have hka_pos : (0 : ℝ) < ((k - a : ℕ) : ℝ) := by exact_mod_cast hka1
      have hsum_eq : (a : ℝ) + ((k - a : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le (by omega)
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rcases le_total (a : ℝ) ((k - a : ℕ) : ℝ) with hle | hle
      · have hhalf : (k : ℝ) ≤ 2 * ((k - a : ℕ) : ℝ) := by linarith
        have hsq : Real.sqrt (k : ℝ) ≤ (3 / 2) * Real.sqrt ((k - a : ℕ) : ℝ) := by
          calc Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * ((k - a : ℕ) : ℝ)) := Real.sqrt_le_sqrt hhalf
            _ = Real.sqrt 2 * Real.sqrt ((k - a : ℕ) : ℝ) := Real.sqrt_mul (by norm_num) _
            _ ≤ (3 / 2) * Real.sqrt ((k - a : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
        have h3 : (k : ℝ) * Real.sqrt (k : ℝ) ≤
            3 * (((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ)) := by
          calc (k : ℝ) * Real.sqrt (k : ℝ)
              ≤ (2 * ((k - a : ℕ) : ℝ)) * ((3 / 2) * Real.sqrt ((k - a : ℕ) : ℝ)) :=
                mul_le_mul hhalf hsq (Real.sqrt_nonneg _) (by positivity)
            _ = 3 * (((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ)) := by ring
        have hle1 : ((k : ℝ) * Real.sqrt (k : ℝ)) /
            (((a : ℝ) * Real.sqrt (a : ℝ)) * (((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ))) ≤
            3 * (1 / ((a : ℝ) * Real.sqrt (a : ℝ))) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (a : ℝ) * Real.sqrt (a : ℝ))]
        linarith [show (0 : ℝ) ≤ 3 * (1 / (((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ))) by
          positivity]
      · have hhalf : (k : ℝ) ≤ 2 * (a : ℝ) := by linarith
        have hsq : Real.sqrt (k : ℝ) ≤ (3 / 2) * Real.sqrt (a : ℝ) := by
          calc Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * (a : ℝ)) := Real.sqrt_le_sqrt hhalf
            _ = Real.sqrt 2 * Real.sqrt (a : ℝ) := Real.sqrt_mul (by norm_num) _
            _ ≤ (3 / 2) * Real.sqrt (a : ℝ) :=
              mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
        have h3 : (k : ℝ) * Real.sqrt (k : ℝ) ≤ 3 * ((a : ℝ) * Real.sqrt (a : ℝ)) := by
          calc (k : ℝ) * Real.sqrt (k : ℝ)
              ≤ (2 * (a : ℝ)) * ((3 / 2) * Real.sqrt (a : ℝ)) :=
                mul_le_mul hhalf hsq (Real.sqrt_nonneg _) (by positivity)
            _ = 3 * ((a : ℝ) * Real.sqrt (a : ℝ)) := by ring
        have hle2 : ((k : ℝ) * Real.sqrt (k : ℝ)) /
            (((a : ℝ) * Real.sqrt (a : ℝ)) * (((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ))) ≤
            3 * (1 / (((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ))) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h3
            (by positivity : 0 ≤ ((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ))]
        linarith [show (0 : ℝ) ≤ 3 * (1 / ((a : ℝ) * Real.sqrt (a : ℝ))) by positivity]
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    have hbij : ∑ a ∈ Finset.Icc 1 (k - 1),
        1 / (((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ)) =
        ∑ a ∈ Finset.Icc 1 (k - 1), 1 / ((a : ℝ) * Real.sqrt (a : ℝ)) := by
      refine Finset.sum_bij (fun a _ ↦ k - a) (fun a ha ↦ ?_) (fun a1 ha1 a2 ha2 h ↦ ?_)
        (fun b hb ↦ ⟨k - b, ?_, ?_⟩) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Icc] at ha ⊢; omega
      · simp only [Finset.mem_Icc] at ha1 ha2; omega
      · simp only [Finset.mem_Icc] at hb ⊢; omega
      · simp only [Finset.mem_Icc] at hb; omega
    rw [hbij] at hsum_le
    linarith [sum_inv_mul_sqrt_le (k - 1)]

private lemma add_one_le_four_mul_three_halves_pow (r : ℕ) :
    (r : ℝ) + 1 ≤ 4 * (3 / 2 : ℝ) ^ r := by
  induction r with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : m ≤ 1
    · interval_cases m <;> norm_num
    · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      have hstep : ((m + 1 : ℕ) : ℝ) + 1 ≤ (3 / 2 : ℝ) * ((m : ℝ) + 1) := by
        push_cast; linarith
      calc ((m + 1 : ℕ) : ℝ) + 1 ≤ (3 / 2 : ℝ) * ((m : ℝ) + 1) := hstep
        _ ≤ (3 / 2 : ℝ) * (4 * (3 / 2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 4 * (3 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma pow_div_factorial_le_three_pow (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (3 : ℝ) ^ m := by
  have hexp : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have he3 : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
    rw [show (m : ℝ) = (m : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) m
  exact hexp.trans he3

private lemma one_add_half_le_three_halves_pow (r : ℕ) :
    1 + (r : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]; push_cast
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

private lemma sixty_mul_le_two_pow {n : ℕ} (hn : 14 ≤ n) :
    60 * (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 14
    · have : m + 1 = 14 := by omega
      rw [this]; norm_num
    · have hm14 : 14 ≤ m := by omega
      have hm_r : (14 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm14
      push_cast; rw [pow_succ]
      nlinarith [ih hm14]

/-- Super-exponential decay of the middle-block factorial factor for `n ≥ 14`, `r : ℕ`. -/
lemma middle_factorial_tail_le {n r : ℕ} (hn : 14 ≤ n) :
    let L0 := ⌊(2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5⌋₊
    let L := L0 / 2
    1600 ≤ L ∧
      ((L : ℝ) + 2) * (10 : ℝ) ^ L * ((r : ℝ) + 1) ^ (L - 1) / (((L - 2).factorial : ℝ)) ≤
        (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r := by
  intro L0 L
  have h2n_ge : (16384 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h32_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have h32_lin : 1 + (r : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ r := one_add_half_le_three_halves_pow r
  have h2n_lin : 60 * (n : ℝ) ≤ (2 : ℝ) ^ n := sixty_mul_le_two_pow hn
  have hL0_lb : (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5 - 1 < (L0 : ℝ) := Nat.sub_one_lt_floor _
  have hL_ge_div : (L0 : ℝ) / 2 - 1 ≤ (L : ℝ) := by
    have hdiv : L0 ≤ 2 * L + 1 := by dsimp only [L]; omega
    have hdiv_r : (L0 : ℝ) ≤ 2 * (L : ℝ) + 1 := by exact_mod_cast hdiv
    linarith
  have hL_lb_raw : (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 10 - 2 ≤ (L : ℝ) := by linarith
  have hL_lb : (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 12 ≤ (L : ℝ) := by
    have h1 : (16384 : ℝ) ≤ (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r := by nlinarith
    linarith
  have hL_1600 : 1600 ≤ L := by
    have h1 : (1600 : ℝ) ≤ (L : ℝ) := by
      have h2 : (16384 : ℝ) ≤ (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r := by nlinarith
      linarith
    exact_mod_cast h1
  refine ⟨hL_1600, ?_⟩
  set M := L - 2
  have hM_ge : 1598 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_eq : (M : ℝ) = (L : ℝ) - 2 := by
    dsimp only [M]; rw [Nat.cast_sub (by omega : 2 ≤ L)]; norm_num
  have hL_eq : L = M + 2 := by omega
  have hL1_eq : L - 1 = M + 1 := by omega
  have hM_big : 300 * ((r : ℝ) + 1) ≤ (M : ℝ) := by
    have hr := add_one_le_four_mul_three_halves_pow r
    have h1 : 1365 * (3 / 2 : ℝ) ^ r ≤ (L : ℝ) := by nlinarith
    nlinarith
  have hfac_inv : 1 / (M.factorial : ℝ) ≤ (3 / (M : ℝ)) ^ M := by
    have h1 := pow_div_factorial_le_three_pow M
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 := (div_le_iff₀ (by positivity : 0 < (M.factorial : ℝ))).mp h1
    nlinarith
  have hlhs_le : ((L : ℝ) + 2) * (10 : ℝ) ^ L * ((r : ℝ) + 1) ^ (L - 1) / (M.factorial : ℝ) ≤
      ((L : ℝ) + 2) * 100 * ((r : ℝ) + 1) * (1 / 10 : ℝ) ^ M := by
    rw [hL1_eq, hL_eq, div_eq_mul_one_div]
    calc (((M + 2 : ℕ) : ℝ) + 2) * (10 : ℝ) ^ (M + 2) * ((r : ℝ) + 1) ^ (M + 1) *
          (1 / (M.factorial : ℝ))
        ≤ (((M + 2 : ℕ) : ℝ) + 2) * (10 : ℝ) ^ (M + 2) * ((r : ℝ) + 1) ^ (M + 1) *
            (3 / (M : ℝ)) ^ M :=
          mul_le_mul_of_nonneg_left hfac_inv (by positivity)
      _ = (((M + 2 : ℕ) : ℝ) + 2) * 100 * ((r : ℝ) + 1) *
            ((30 * ((r : ℝ) + 1) / (M : ℝ)) ^ M) := by
          rw [pow_add (10 : ℝ), pow_succ ((r : ℝ) + 1), div_pow, div_pow, mul_pow]
          rw [show (30 : ℝ) ^ M = (10 : ℝ) ^ M * (3 : ℝ) ^ M by
            rw [← mul_pow]; norm_num]
          ring
      _ ≤ (((M + 2 : ℕ) : ℝ) + 2) * 100 * ((r : ℝ) + 1) * (1 / 10 : ℝ) ^ M := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ M) (by positivity)
          rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
  have hpoly_le : ((L : ℝ) + 2) * 100 * ((r : ℝ) + 1) ≤ (2 : ℝ) ^ M := by
    have hr_le : ((r : ℝ) + 1) ≤ (M : ℝ) := by linarith
    have hL2_le : (L : ℝ) + 2 ≤ 2 * (M : ℝ) := by
      have : (1598 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
      linarith
    have hquad : ((L : ℝ) + 2) * 100 * ((r : ℝ) + 1) ≤ 200 * (M : ℝ) ^ 2 := by
      nlinarith
    have h2M : 200 * (M : ℝ) ^ 2 ≤ (2 : ℝ) ^ M := by
      have hgen : ∀ t : ℕ, 20 ≤ t → 200 * (t : ℝ) ^ 2 ≤ (2 : ℝ) ^ t := by
        intro t ht
        induction t with
        | zero => omega
        | succ u ihu =>
          by_cases hu : u < 20
          · have : u + 1 = 20 := by omega
            rw [this]; norm_num
          · have hu20 : 20 ≤ u := by omega
            have hu_r : (20 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu20
            rw [pow_succ (2 : ℝ)]; push_cast
            nlinarith [ihu hu20]
      exact hgen M (by omega)
    exact hquad.trans h2M
  have hstep3 : ((L : ℝ) + 2) * 100 * ((r : ℝ) + 1) * (1 / 10 : ℝ) ^ M ≤ (1 / 5 : ℝ) ^ M := by
    calc ((L : ℝ) + 2) * 100 * ((r : ℝ) + 1) * (1 / 10 : ℝ) ^ M
        ≤ (2 : ℝ) ^ M * (1 / 10 : ℝ) ^ M := mul_le_mul_of_nonneg_right hpoly_le (by positivity)
      _ = (2 * (1 / 10 : ℝ)) ^ M := (mul_pow _ _ _).symm
      _ = (1 / 5 : ℝ) ^ M := by norm_num
  have hM_ge_nr : 4 * n + 2 * r ≤ M := by
    have h1 : (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 12 - 2 ≤ (M : ℝ) := by linarith
    have h2 : 60 * (n : ℝ) * (1 + (r : ℝ) / 2) ≤ (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r :=
      mul_le_mul h2n_lin h32_lin (by positivity) (by positivity)
    have hn_r : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hr_r : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have h3 : (4 * (n : ℝ) + 2 * (r : ℝ)) ≤ (M : ℝ) := by nlinarith
    exact_mod_cast h3
  have h5_le : (1 / 5 : ℝ) ^ M ≤ (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r := by
    calc (1 / 5 : ℝ) ^ M
        ≤ (1 / 5 : ℝ) ^ (4 * n + 2 * r) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hM_ge_nr
      _ = ((1 / 5 : ℝ) ^ 4) ^ n * ((1 / 5 : ℝ) ^ 2) ^ r := by
          rw [pow_add, pow_mul, pow_mul]
      _ ≤ (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) n)
            (pow_le_pow_left₀ (by positivity) (by norm_num) r) (by positivity) (by positivity)
  exact hlhs_le.trans (hstep3.trans h5_le)

/-! ### Five-Block Coordinate Splitting and Single-Block Volume Bound -/

private def blockIndexEquiv {k : ℕ} {m j : Fin k} (hmj : m.1 < j.1) :
    (Unit ⊕ Unit) ⊕ (Fin m.1 ⊕ (Fin (j.1 - m.1 - 1) ⊕ Fin (k - 1 - j.1))) ≃ Fin k where
  toFun
    | Sum.inl (Sum.inl ()) => j
    | Sum.inl (Sum.inr ()) => m
    | Sum.inr (Sum.inl i) => ⟨i.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl i)) => ⟨m.1 + 1 + i.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inr i)) => ⟨j.1 + 1 + i.1, by omega⟩
  invFun i :=
    if h1 : i.1 = j.1 then Sum.inl (Sum.inl ())
    else if h2 : i.1 = m.1 then Sum.inl (Sum.inr ())
    else if h3 : i.1 < m.1 then Sum.inr (Sum.inl ⟨i.1, h3⟩)
    else if h4 : i.1 < j.1 then Sum.inr (Sum.inr (Sum.inl ⟨i.1 - m.1 - 1, by omega⟩))
    else Sum.inr (Sum.inr (Sum.inr ⟨i.1 - j.1 - 1, by omega⟩))
  left_inv x := by
    rcases x with (⟨⟩ | ⟨⟩) | (i | (i | i))
    · simp
    · simp [Nat.ne_of_lt hmj]
    · have h1 : i.1 ≠ j.1 := by omega
      have h2 : i.1 ≠ m.1 := by omega
      simp [h1, h2, i.isLt]
    · have h1 : m.1 + 1 + i.1 ≠ j.1 := by omega
      have h2 : m.1 + 1 + i.1 ≠ m.1 := by omega
      have h3 : ¬ (m.1 + 1 + i.1 < m.1) := by omega
      have h4 : m.1 + 1 + i.1 < j.1 := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]
      congr 3; ext; dsimp only; omega
    · have h1 : j.1 + 1 + i.1 ≠ j.1 := by omega
      have h2 : j.1 + 1 + i.1 ≠ m.1 := by omega
      have h3 : ¬ (j.1 + 1 + i.1 < m.1) := by omega
      have h4 : ¬ (j.1 + 1 + i.1 < j.1) := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]
      congr 3; ext; dsimp only; omega
  right_inv i := by
    dsimp only
    split_ifs with h1 h2 h3 h4
    · exact Fin.ext h1.symm
    · exact Fin.ext h2.symm
    · rfl
    · ext; dsimp only; omega
    · ext; dsimp only; omega

private noncomputable def blockSplitEquiv {k : ℕ} {m j : Fin k} (hmj : m.1 < j.1) :
    (Fin k → ℝ) ≃ᵐ
      (ℝ × ℝ) × ((Fin m.1 → ℝ) × ((Fin (j.1 - m.1 - 1) → ℝ) × (Fin (k - 1 - j.1) → ℝ))) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) (blockIndexEquiv hmj)).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi _).trans
      (((MeasurableEquiv.sumPiEquivProdPi _).trans
          ((MeasurableEquiv.funUnique Unit ℝ).prodCongr
            (MeasurableEquiv.funUnique Unit ℝ))).prodCongr
        ((MeasurableEquiv.sumPiEquivProdPi _).trans
          ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.sumPiEquivProdPi _)))))

private lemma blockSplitEquiv_apply {k : ℕ} {m j : Fin k} (hmj : m.1 < j.1) (x : Fin k → ℝ) :
    blockSplitEquiv hmj x =
      ((x j, x m),
        (fun i : Fin m.1 ↦ x ⟨i.1, by omega⟩,
          (fun i : Fin (j.1 - m.1 - 1) ↦ x ⟨m.1 + 1 + i.1, by omega⟩,
            fun i : Fin (k - 1 - j.1) ↦ x ⟨j.1 + 1 + i.1, by omega⟩))) := by
  rfl

private lemma measurePreserving_blockSplitEquiv {k : ℕ} {m j : Fin k} (hmj : m.1 < j.1) :
    MeasurePreserving (blockSplitEquiv hmj) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) (blockIndexEquiv hmj)).symm
      volume volume :=
    (measurePreserving_piCongrLeft (fun _ : Fin k ↦ (volume : Measure ℝ))
      (blockIndexEquiv hmj)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (Unit ⊕ Unit) ⊕ (Fin m.1 ⊕ (Fin (j.1 - m.1 - 1) ⊕ Fin (k - 1 - j.1))) ↦ ℝ))
      volume volume :=
    measurePreserving_sumPiEquivProdPi _
  have h3a : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit ↦ ℝ)).trans
        ((MeasurableEquiv.funUnique Unit ℝ).prodCongr (MeasurableEquiv.funUnique Unit ℝ)))
      volume volume :=
    ((volume_preserving_funUnique Unit ℝ).prod (volume_preserving_funUnique Unit ℝ)).comp
      (measurePreserving_sumPiEquivProdPi _)
  have h3b : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi
          (fun _ : Fin m.1 ⊕ (Fin (j.1 - m.1 - 1) ⊕ Fin (k - 1 - j.1)) ↦ ℝ)).trans
        ((MeasurableEquiv.refl (Fin m.1 → ℝ)).prodCongr
          (MeasurableEquiv.sumPiEquivProdPi
            (fun _ : Fin (j.1 - m.1 - 1) ⊕ Fin (k - 1 - j.1) ↦ ℝ))))
      volume volume := by
    have hmp1 : MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi
          (fun _ : Fin m.1 ⊕ (Fin (j.1 - m.1 - 1) ⊕ Fin (k - 1 - j.1)) ↦ ℝ))
        volume volume := measurePreserving_sumPiEquivProdPi _
    have hmp2 : MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi
          (fun _ : Fin (j.1 - m.1 - 1) ⊕ Fin (k - 1 - j.1) ↦ ℝ))
        volume volume := measurePreserving_sumPiEquivProdPi _
    exact ((MeasurePreserving.id volume).prod hmp2).comp hmp1
  exact (h3a.prod h3b).comp (h2.comp h1)

/-- Raw Fubini-and-AM-GM volume estimate for a single `(j, n, r)` block cell before
multiplying by `(k + 1)!` and applying Stirling's bound. -/
lemma volume_single_block_raw {C_S : ℝ} (hCS : 1 ≤ C_S)
    (hsmir : ∀ {m : ℕ}, 1 ≤ m → ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < u + v - (m : ℝ) →
      smirnovProb m u v ≤ C_S * (u + 1) * (u + v - (m : ℝ) + 1) / (m : ℝ))
    {k v : ℕ} (hv : 1 ≤ v) {γ : ℝ} (hγ : 0 ≤ γ) {n r : ℕ} (hn : 14 ≤ n)
    (hny : (k : ℝ) - (v : ℝ) < γ + (n : ℝ) + 1)
    {j : Fin k} (hL0j : ⌊(2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5⌋₊ ≤ j.1 + 1) :
    let L0 := ⌊(2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5⌋₊
    let L := L0 / 2
    let m : Fin k := ⟨j.1 - (L - 1), by omega⟩
    let p := m.1
    let q := j.1 - m.1 - 1
    let d := k - 1 - j.1
    let y_hi : ℝ := γ + (n : ℝ) + 1
    let y_lo : ℝ := γ + (n : ℝ)
    let E : Set (Fin k → ℝ) :=
      {ξ | ξ ∈ upperSimplexRegion k ∧
        0 < (v : ℝ) * ξ m ∧ (v : ℝ) * ξ m < (v : ℝ) * ξ j ∧ (v : ℝ) * ξ j < (v : ℝ) ∧
        (j.1 + 1 : ℝ) - y_hi ≤ (v : ℝ) * ξ j ∧ (v : ℝ) * ξ j ≤ (j.1 + 1 : ℝ) - y_lo ∧
        (v : ℝ) * ξ j - ((r : ℝ) + 1) ≤ (v : ℝ) * ξ m ∧
        ∀ i : Fin k, (i.1 + 1 : ℝ) - y_hi ≤ (v : ℝ) * ξ i}
    (volume E).toReal ≤
      (if j.1 = k - 1 then
        (v : ℝ) ^ p / (p.factorial : ℝ) * (C_S * (y_hi + 1) * ((L : ℝ) + 2) / (p : ℝ)) *
          (((r : ℝ) + 1) ^ q / (q.factorial : ℝ))
       else
        ((v : ℝ) ^ (p + d) * ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d))) /
          ((p.factorial : ℝ) * (d.factorial : ℝ)) *
          (C_S * (y_hi + 1) * ((L : ℝ) + 2) / (p : ℝ)) *
          (3 * C_S * ((v : ℝ) - (k : ℝ) + y_hi + 3) / (d : ℝ)) *
          (((r : ℝ) + 1) ^ q / (q.factorial : ℝ))) *
        ((r : ℝ) + 1) / (v : ℝ) ^ k := by
  intro L0 L m p q d y_hi y_lo E
  obtain ⟨hL1600, _⟩ := middle_factorial_tail_le (r := r) hn
  have h2L : 2 * L ≤ L0 := Nat.mul_div_le L0 2
  have hm_val : m.1 = j.1 + 1 - L := by dsimp only [m]; omega
  have hmj : m.1 < j.1 := by omega
  have hp_ge2 : 2 ≤ p := by dsimp only [p]; omega
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hy_pos : 0 < y_hi := by dsimp only [y_hi]; positivity
  let S_ts : Set (ℝ × ℝ) :=
    {ts | 0 < ts.1 ∧ ts.1 < (v : ℝ) ∧ (j.1 + 1 : ℝ) - y_hi ≤ ts.1 ∧ ts.1 ≤ (j.1 + 1 : ℝ) - y_lo ∧
      0 < ts.2 ∧ ts.2 < ts.1 ∧ ts.1 - ((r : ℝ) + 1) ≤ ts.2 ∧ (p + 1 : ℝ) - y_hi ≤ ts.2}
  let L_set : ℝ → Set (Fin p → ℝ) := fun s ↦
    {xL | (∀ i, 0 ≤ xL i) ∧ (∀ i, xL i ≤ s) ∧ Monotone xL ∧
      ∀ i : Fin p, (i.1 + 1 : ℝ) - y_hi ≤ xL i}
  let M_set : ℝ → ℝ → Set (Fin q → ℝ) := fun s t ↦
    {xM | (∀ i, s ≤ xM i) ∧ (∀ i, xM i ≤ t) ∧ Monotone xM}
  let R_set : ℝ → Set (Fin d → ℝ) := fun t ↦
    {xR | (∀ i, t ≤ xR i) ∧ (∀ i, xR i ≤ (v : ℝ)) ∧ Monotone xR ∧
      ∀ i : Fin d, t + ((i.1 + 1 : ℝ) - 2) ≤ xR i}
  let T_prod : Set ((ℝ × ℝ) × ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ)))) :=
    {w | w.1 ∈ S_ts ∧ w.2.1 ∈ L_set w.1.2 ∧ w.2.2.1 ∈ M_set w.1.2 w.1.1 ∧
      w.2.2.2 ∈ R_set w.1.1}
  have hsub : (v : ℝ) • E ⊆ (blockSplitEquiv hmj) ⁻¹' T_prod := by
    rintro x ⟨ξ, ⟨hξS, hxm0, hxmj, hxj_lt, hxj_lo, hxj_hi, hxmr, hbar⟩, rfl⟩
    rcases mem_upperSimplexRegion_iff.mp hξS with ⟨h0, h1, hmono⟩
    rw [Set.mem_preimage, blockSplitEquiv_apply]
    refine ⟨⟨lt_trans hxm0 hxmj, hxj_lt, hxj_lo, hxj_hi, hxm0, hxmj, hxmr, hbar m⟩,
      ⟨fun i ↦ mul_nonneg hv_pos.le (h0 _),
       fun i ↦ mul_le_mul_of_nonneg_left (hmono (Fin.mk_le_mk.mpr (le_of_lt i.isLt))) hv_pos.le,
       fun _ _ hi ↦ mul_le_mul_of_nonneg_left (hmono (Fin.mk_le_mk.mpr hi)) hv_pos.le,
       fun i ↦ hbar ⟨i.1, by omega⟩⟩,
      ⟨fun i ↦ mul_le_mul_of_nonneg_left (hmono (Fin.mk_le_mk.mpr (by omega))) hv_pos.le,
       fun i ↦ mul_le_mul_of_nonneg_left (hmono (Fin.mk_le_mk.mpr (by omega))) hv_pos.le,
       fun _ _ hi ↦ mul_le_mul_of_nonneg_left (hmono (Fin.mk_le_mk.mpr (by omega))) hv_pos.le⟩,
      ⟨fun i ↦ mul_le_mul_of_nonneg_left (hmono (Fin.mk_le_mk.mpr (by omega))) hv_pos.le,
       fun i ↦ by change (v : ℝ) * ξ _ ≤ (v : ℝ); nlinarith [h1 ⟨j.1 + 1 + i.1, by omega⟩],
       fun _ _ hi ↦ mul_le_mul_of_nonneg_left (hmono (Fin.mk_le_mk.mpr (by omega))) hv_pos.le,
       fun i ↦ by
         have hbi := hbar ⟨j.1 + 1 + i.1, by omega⟩
         dsimp only [] at hbi; push_cast at hbi
         dsimp only [y_hi, y_lo] at hxj_hi hbi ⊢
         change (v : ℝ) * ξ j + ((i.1 + 1 : ℝ) - 2) ≤ (v : ℝ) * ξ ⟨j.1 + 1 + i.1, by omega⟩
         linarith⟩⟩
  have hS_meas : MeasurableSet S_ts := by
    have heq : S_ts = {w : ℝ × ℝ | 0 < w.1} ∩ {w | w.1 < (v : ℝ)} ∩
        {w | (j.1 + 1 : ℝ) - y_hi ≤ w.1} ∩ {w | w.1 ≤ (j.1 + 1 : ℝ) - y_lo} ∩
        {w | 0 < w.2} ∩ {w | w.2 < w.1} ∩
        {w | w.1 - ((r : ℝ) + 1) ≤ w.2} ∩ {w | (p + 1 : ℝ) - y_hi ≤ w.2} := by
      ext w; simp [S_ts]; tauto
    rw [heq]
    exact (((((((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)).inter
      (measurableSet_le measurable_const measurable_fst)).inter
      (measurableSet_le measurable_fst measurable_const)).inter
      (measurableSet_lt measurable_const measurable_snd)).inter
      (measurableSet_lt measurable_snd measurable_fst)).inter
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd)).inter
      (measurableSet_le measurable_const measurable_snd)
  have hT_meas : MeasurableSet T_prod := by
    let hs_m : (ℝ × ℝ) × ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ))) → ℝ := fun w ↦ w.1.2
    let ht_m : (ℝ × ℝ) × ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ))) → ℝ := fun w ↦ w.1.1
    have hsm : Measurable hs_m := measurable_snd.comp measurable_fst
    have htm : Measurable ht_m := measurable_fst.comp measurable_fst
    have hL_meas : MeasurableSet
        {w : (ℝ × ℝ) × ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ))) | w.2.1 ∈ L_set w.1.2} := by
      have heq : {w : (ℝ × ℝ) × ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ))) |
          w.2.1 ∈ L_set w.1.2} = (⋂ i : Fin p, {w | 0 ≤ w.2.1 i}) ∩
          (⋂ i : Fin p, {w | w.2.1 i ≤ hs_m w}) ∩
          (⋂ i : Fin p, ⋂ l : Fin p, ⋂ (_ : i ≤ l), {w | w.2.1 i ≤ w.2.1 l}) ∩
          (⋂ i : Fin p, {w | (i.1 + 1 : ℝ) - y_hi ≤ w.2.1 i}) := by
        ext w; simp only [mem_ofPred_eq, L_set, mem_inter_iff, mem_iInter, Monotone, hs_m]; tauto
      rw [heq]
      have hc : ∀ i : Fin p, Measurable (fun w : (ℝ × ℝ) ×
          ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ))) ↦ w.2.1 i) :=
        fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      exact (((MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hc i)).inter
        (MeasurableSet.iInter fun i ↦ measurableSet_le (hc i) hsm)).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
          MeasurableSet.iInter fun _ ↦ measurableSet_le (hc i) (hc l))).inter
        (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hc i))
    have hM_meas : MeasurableSet
        {w : (ℝ × ℝ) × ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ))) |
          w.2.2.1 ∈ M_set w.1.2 w.1.1} := by
      have heq : {w : (ℝ × ℝ) × ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ))) |
          w.2.2.1 ∈ M_set w.1.2 w.1.1} = (⋂ i : Fin q, {w | hs_m w ≤ w.2.2.1 i}) ∩
          (⋂ i : Fin q, {w | w.2.2.1 i ≤ ht_m w}) ∩
          (⋂ i : Fin q, ⋂ l : Fin q, ⋂ (_ : i ≤ l), {w | w.2.2.1 i ≤ w.2.2.1 l}) := by
        ext w; simp only [mem_ofPred_eq, M_set, mem_inter_iff, mem_iInter, Monotone, hs_m, ht_m]
        tauto
      rw [heq]
      have hc : ∀ i : Fin q, Measurable (fun w : (ℝ × ℝ) ×
          ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ))) ↦ w.2.2.1 i) :=
        fun i ↦ (measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
      exact ((MeasurableSet.iInter fun i ↦ measurableSet_le hsm (hc i)).inter
        (MeasurableSet.iInter fun i ↦ measurableSet_le (hc i) htm)).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
          MeasurableSet.iInter fun _ ↦ measurableSet_le (hc i) (hc l))
    have hR_meas : MeasurableSet
        {w : (ℝ × ℝ) × ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ))) | w.2.2.2 ∈ R_set w.1.1} := by
      have heq : {w : (ℝ × ℝ) × ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ))) |
          w.2.2.2 ∈ R_set w.1.1} = (⋂ i : Fin d, {w | ht_m w ≤ w.2.2.2 i}) ∩
          (⋂ i : Fin d, {w | w.2.2.2 i ≤ (v : ℝ)}) ∩
          (⋂ i : Fin d, ⋂ l : Fin d, ⋂ (_ : i ≤ l), {w | w.2.2.2 i ≤ w.2.2.2 l}) ∩
          (⋂ i : Fin d, {w | ht_m w + ((i.1 + 1 : ℝ) - 2) ≤ w.2.2.2 i}) := by
        ext w; simp only [mem_ofPred_eq, R_set, mem_inter_iff, mem_iInter, Monotone, ht_m]; tauto
      rw [heq]
      have hc : ∀ i : Fin d, Measurable (fun w : (ℝ × ℝ) ×
          ((Fin p → ℝ) × ((Fin q → ℝ) × (Fin d → ℝ))) ↦ w.2.2.2 i) :=
        fun i ↦ (measurable_pi_apply i).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact (((MeasurableSet.iInter fun i ↦ measurableSet_le htm (hc i)).inter
        (MeasurableSet.iInter fun i ↦ measurableSet_le (hc i) measurable_const)).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
          MeasurableSet.iInter fun _ ↦ measurableSet_le (hc i) (hc l))).inter
        (MeasurableSet.iInter fun i ↦ measurableSet_le (htm.add measurable_const) (hc i))
    have hT_eq : T_prod = (Prod.fst ⁻¹' S_ts) ∩ {w | w.2.1 ∈ L_set w.1.2} ∩
        {w | w.2.2.1 ∈ M_set w.1.2 w.1.1} ∩ {w | w.2.2.2 ∈ R_set w.1.1} := by
      ext w; simp [T_prod]; tauto
    rw [hT_eq]
    exact (((hS_meas.preimage measurable_fst).inter hL_meas).inter hM_meas).inter hR_meas
  have hvol_Sts : volume S_ts ≤ ENNReal.ofReal ((r : ℝ) + 1) := by
    let S_box : Set (ℝ × ℝ) :=
      {ts | ts.1 ∈ Set.Icc ((j.1 + 1 : ℝ) - y_hi) ((j.1 + 1 : ℝ) - y_lo) ∧
        ts.2 ∈ Set.Icc (ts.1 - ((r : ℝ) + 1)) ts.1}
    have hS_sub : S_ts ⊆ S_box := fun ts hts ↦
      ⟨⟨hts.2.2.1, hts.2.2.2.1⟩, ⟨hts.2.2.2.2.2.2.1, hts.2.2.2.2.2.1.le⟩⟩
    have hSbox_meas : MeasurableSet S_box := by
      have heq : S_box = {ts : ℝ × ℝ | (j.1 + 1 : ℝ) - y_hi ≤ ts.1} ∩
          {ts | ts.1 ≤ (j.1 + 1 : ℝ) - y_lo} ∩ {ts | ts.1 - ((r : ℝ) + 1) ≤ ts.2} ∩
          {ts | ts.2 ≤ ts.1} := by ext ts; simp [S_box]; tauto
      rw [heq]
      exact (((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)).inter
        (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd)).inter
        (measurableSet_le measurable_snd measurable_fst)
    calc volume S_ts ≤ volume S_box := measure_mono hS_sub
      _ = ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' S_box) := Measure.prod_apply hSbox_meas
      _ ≤ ∫⁻ t : ℝ, (Set.Icc ((j.1 + 1 : ℝ) - y_hi) ((j.1 + 1 : ℝ) - y_lo)).indicator
            (fun _ ↦ ENNReal.ofReal ((r : ℝ) + 1)) t := by
          refine lintegral_mono fun t ↦ ?_
          by_cases ht : t ∈ Set.Icc ((j.1 + 1 : ℝ) - y_hi) ((j.1 + 1 : ℝ) - y_lo)
          · rw [indicator_of_mem ht]
            have hfib : Prod.mk t ⁻¹' S_box = Set.Icc (t - ((r : ℝ) + 1)) t := by
              ext s; simp only [Set.mem_preimage, mem_ofPred_eq, S_box, ht, true_and]
            rw [hfib, Real.volume_Icc]
            exact le_of_eq (congrArg ENNReal.ofReal (by ring))
          · rw [indicator_of_notMem ht]
            have hfib : Prod.mk t ⁻¹' S_box = ∅ := by
              ext s
              simp only [Set.mem_preimage, mem_ofPred_eq, S_box, ht, false_and,
                Set.mem_empty_iff_false]
            rw [hfib, measure_empty]
      _ = ENNReal.ofReal ((r : ℝ) + 1) *
            volume (Set.Icc ((j.1 + 1 : ℝ) - y_hi) ((j.1 + 1 : ℝ) - y_lo)) :=
          lintegral_indicator_const measurableSet_Icc _
      _ = ENNReal.ofReal ((r : ℝ) + 1) := by
          rw [Real.volume_Icc, show ((j.1 + 1 : ℝ) - y_lo) - ((j.1 + 1 : ℝ) - y_hi) = 1 by
            dsimp only [y_hi, y_lo]; ring, ENNReal.ofReal_one, mul_one]
  set B_const : ℝ :=
    (if j.1 = k - 1 then
      (v : ℝ) ^ p / (p.factorial : ℝ) * (C_S * (y_hi + 1) * ((L : ℝ) + 2) / (p : ℝ)) *
        (((r : ℝ) + 1) ^ q / (q.factorial : ℝ))
     else
      ((v : ℝ) ^ (p + d) * ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d))) /
        ((p.factorial : ℝ) * (d.factorial : ℝ)) *
        (C_S * (y_hi + 1) * ((L : ℝ) + 2) / (p : ℝ)) *
        (3 * C_S * ((v : ℝ) - (k : ℝ) + y_hi + 3) / (d : ℝ)) *
        (((r : ℝ) + 1) ^ q / (q.factorial : ℝ)))
  have hB_nn : 0 ≤ B_const := by
    dsimp only [B_const]; split_ifs
    · positivity
    · have : 0 < (v : ℝ) - (k : ℝ) + y_hi + 3 := by linarith
      positivity
  have hfiber : ∀ ts : ℝ × ℝ,
      volume (Prod.mk ts ⁻¹' T_prod) ≤ S_ts.indicator (fun _ ↦ ENNReal.ofReal B_const) ts := by
    intro ts
    by_cases hts : ts ∈ S_ts
    · rw [indicator_of_mem hts]
      have hfib_eq : Prod.mk ts ⁻¹' T_prod =
          L_set ts.2 ×ˢ (M_set ts.2 ts.1 ×ˢ R_set ts.1) := by
        ext w; simp [T_prod, hts]
      rw [hfib_eq, Measure.volume_eq_prod, Measure.prod_prod,
        Measure.volume_eq_prod, Measure.prod_prod]
      rcases hts with ⟨ht0, htv, ht_lo, ht_hi, hs0, hst, hsr, hs_bar⟩
      have hL_vol : volume (L_set ts.2) ≤ ENNReal.ofReal
          (ts.1 ^ p / (p.factorial : ℝ) * (C_S * (y_hi + 1) * ((L : ℝ) + 2) / (p : ℝ))) := by
        rw [volume_rescaled_smirnov_left p hs0]
        apply ENNReal.ofReal_le_ofReal
        have hwL_pos : 0 < y_hi + ts.2 - (p : ℝ) := by linarith
        have hwL_ub : y_hi + ts.2 - (p : ℝ) ≤ (L : ℝ) + 1 := by
          have hp_eq : (p : ℝ) = (j.1 + 1 : ℝ) - (L : ℝ) := by
            have : p + L = j.1 + 1 := by dsimp only [p]; omega
            have h' : (p : ℝ) + (L : ℝ) = (j.1 + 1 : ℝ) := by exact_mod_cast this
            linarith
          dsimp only [y_hi, y_lo] at ht_hi ⊢; linarith
        have hQ_ub : smirnovProb p y_hi ts.2 ≤ C_S * (y_hi + 1) * ((L : ℝ) + 2) / (p : ℝ) :=
          (hsmir (by omega) hy_pos hs0 hwL_pos).trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity))
        exact mul_le_mul
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs0.le hst.le p) (by positivity))
          hQ_ub (smirnovProb_nonneg p y_hi ts.2) (by positivity)
      have hM_vol : volume (M_set ts.2 ts.1) ≤
          ENNReal.ofReal (((r : ℝ) + 1) ^ q / (q.factorial : ℝ)) := by
        have hfin : volume (M_set ts.2 ts.1) ≠ ⊤ := by
          have hsubM : M_set ts.2 ts.1 ⊆ Set.univ.pi (fun _ : Fin q ↦ Set.Icc ts.2 ts.1) :=
            fun x hx i _ ↦ ⟨hx.1 i, hx.2.1 i⟩
          refine ((measure_mono hsubM).trans_lt ?_).ne
          rw [volume_pi_pi]
          exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
        rw [← ENNReal.ofReal_toReal hfin, volume_orderedSimplex_Icc q hst.le]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (sub_nonneg.mpr hst.le) (by linarith) q) (by positivity))
      by_cases hjk : j.1 = k - 1
      · have hd0 : d = 0 := by dsimp only [d]; omega
        have hR_le1 : volume (R_set ts.1) ≤ 1 := by
          have hsubR : R_set ts.1 ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.univ) := fun _ _ _ _ ↦ trivial
          exact (measure_mono hsubR).trans (by rw [volume_pi_pi]; simp [hd0])
        calc volume (L_set ts.2) * (volume (M_set ts.2 ts.1) * volume (R_set ts.1))
            ≤ ENNReal.ofReal (ts.1 ^ p / (p.factorial : ℝ) *
                (C_S * (y_hi + 1) * ((L : ℝ) + 2) / (p : ℝ))) *
              (ENNReal.ofReal (((r : ℝ) + 1) ^ q / (q.factorial : ℝ)) * 1) :=
              mul_le_mul' hL_vol (mul_le_mul' hM_vol hR_le1)
          _ = ENNReal.ofReal (ts.1 ^ p / (p.factorial : ℝ) *
                (C_S * (y_hi + 1) * ((L : ℝ) + 2) / (p : ℝ)) *
                (((r : ℝ) + 1) ^ q / (q.factorial : ℝ))) := by
              rw [mul_one, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal B_const := by
              dsimp only [B_const]; simp only [hjk, ↓reduceIte]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ ht0.le htv.le p) (by positivity)) (by positivity))
                (by positivity))
      · have hd1 : 1 ≤ d := by dsimp only [d]; omega
        have hR_vol : volume (R_set ts.1) ≤ ENNReal.ofReal
            ((v - ts.1) ^ d / (d.factorial : ℝ) *
              (3 * C_S * ((v : ℝ) - (k : ℝ) + y_hi + 3) / (d : ℝ))) := by
          rw [volume_rescaled_smirnov_right d htv]
          apply ENNReal.ofReal_le_ofReal
          have hd_eq : (d : ℝ) = (k : ℝ) - (j.1 + 1 : ℝ) := by
            have : d + (j.1 + 1) = k := by dsimp only [d]; omega
            have h' : (d : ℝ) + ((j.1 + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast this
            push_cast at h'; linarith
          have hwR_pos : 0 < 2 + ((v : ℝ) - ts.1) - (d : ℝ) := by
            dsimp only [y_hi, y_lo] at ht_hi hny; linarith
          have hQ_ub : smirnovProb d 2 ((v : ℝ) - ts.1) ≤
              3 * C_S * ((v : ℝ) - (k : ℝ) + y_hi + 3) / (d : ℝ) :=
            (hsmir hd1 (by norm_num) (sub_pos.mpr htv) hwR_pos).trans
              (div_le_div_of_nonneg_right (by nlinarith [hCS]) (by positivity))
          exact mul_le_mul_of_nonneg_left hQ_ub (by positivity)
        have htd := pow_mul_sub_pow_le (by omega : 1 ≤ p) hd1 ht0.le htv.le
        calc volume (L_set ts.2) * (volume (M_set ts.2 ts.1) * volume (R_set ts.1))
            ≤ ENNReal.ofReal (ts.1 ^ p / (p.factorial : ℝ) *
                (C_S * (y_hi + 1) * ((L : ℝ) + 2) / (p : ℝ))) *
              (ENNReal.ofReal (((r : ℝ) + 1) ^ q / (q.factorial : ℝ)) *
                ENNReal.ofReal (((v : ℝ) - ts.1) ^ d / (d.factorial : ℝ) *
                  (3 * C_S * ((v : ℝ) - (k : ℝ) + y_hi + 3) / (d : ℝ)))) :=
              mul_le_mul' hL_vol (mul_le_mul' hM_vol hR_vol)
          _ = ENNReal.ofReal ((ts.1 ^ p * ((v : ℝ) - ts.1) ^ d) /
                ((p.factorial : ℝ) * (d.factorial : ℝ)) *
                (C_S * (y_hi + 1) * ((L : ℝ) + 2) / (p : ℝ)) *
                (3 * C_S * ((v : ℝ) - (k : ℝ) + y_hi + 3) / (d : ℝ)) *
                (((r : ℝ) + 1) ^ q / (q.factorial : ℝ))) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal B_const := by
              dsimp only [B_const]; simp only [hjk, ↓reduceIte]
              have hvk_pos : 0 < (v : ℝ) - (k : ℝ) + y_hi + 3 := by linarith
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right htd (by positivity))
                  (by positivity)) (by positivity)) (by positivity))
    · rw [indicator_of_notMem hts]
      have hfib_eq : Prod.mk ts ⁻¹' T_prod = ∅ := by ext w; simp [T_prod, hts]
      rw [hfib_eq, measure_empty]
  have hvol_vE : volume ((v : ℝ) • E) ≤ ENNReal.ofReal (B_const * ((r : ℝ) + 1)) := by
    calc volume ((v : ℝ) • E)
        ≤ volume ((blockSplitEquiv hmj) ⁻¹' T_prod) := measure_mono hsub
      _ = volume T_prod :=
          (measurePreserving_blockSplitEquiv hmj).measure_preimage hT_meas.nullMeasurableSet
      _ = ∫⁻ ts : ℝ × ℝ, volume (Prod.mk ts ⁻¹' T_prod) := Measure.prod_apply hT_meas
      _ ≤ ∫⁻ ts : ℝ × ℝ, S_ts.indicator (fun _ ↦ ENNReal.ofReal B_const) ts :=
          lintegral_mono hfiber
      _ = ENNReal.ofReal B_const * volume S_ts := lintegral_indicator_const hS_meas _
      _ ≤ ENNReal.ofReal B_const * ENNReal.ofReal ((r : ℝ) + 1) := mul_le_mul_right hvol_Sts _
      _ = ENNReal.ofReal (B_const * ((r : ℝ) + 1)) := (ENNReal.ofReal_mul hB_nn).symm
  rw [Measure.addHaar_smul, Module.finrank_pi, Fintype.card_fin,
    abs_of_pos (pow_pos hv_pos k)] at hvol_vE
  have hE_fin : volume E ≠ ⊤ :=
    ((measure_mono (show E ⊆ upperSimplexRegion k from fun _ h ↦ h.1)).trans_lt
      ((volume_upperSimplexRegion_le_one k).trans_lt ENNReal.one_lt_top)).ne
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_vE
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hto
  rw [le_div_iff₀ (pow_pos hv_pos k)]
  linarith

end Papers.arxiv_2603_19212
