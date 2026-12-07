module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "Asymptotic Signal Subspace
   Recovery in Softmax Attention Models", arXiv:2606.22406 (v2),
   https://arxiv.org/abs/2606.22406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22406.ReducedObjectiveMonotonicity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2606_22406.ErrataLemma4Helpers
import Papers.arxiv_2606_22406.Landscape
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Asymptotic Counterexample to Lemma 4 and Equilibrium Characterization (`arXiv:2606.22406v2`)

Formalizes an asymptotic counterexample under standard Lean axioms showing that Lemma 4
(`AttentionLearningv6.tex:238-240`) and the two-point equilibrium claim
`Λ = {ξ_d, -ξ_d}` (`AttentionLearningv6.tex:471`) fail even as `R_m → ∞` and `N_m → ∞` with
bounded parameters `β = 2`, `θ_d = 2` in every dimension `d ≥ 1` (and every `d ≥ 2` for
spurious equilibria on `S^{d-1}`).

## Main declarations

* `Papers.arxiv_2606_22406.balancedPartition`: canonical balanced binary partition indicator on
  `2 * (m + 1)` tokens with `R_m = N_m = m + 1`.
* `Papers.arxiv_2606_22406.counterexample_lemma4_asymptotic_reduced_deriv_neg`: for every
  `d ≥ 1`, `deriv (reducedObjective1D (2 * (m + 1)) d 2 (balancedPartition m) 2) (-1) < 0` for
  all sufficiently large `m`.
* `Papers.arxiv_2606_22406.counterexample_lemma4_asymptotic_any_reduced_profile`: for every
  `d ≥ 2`, uniformly over all genuine probability spaces, isotropic Gaussian noise, unit signals,
  and smooth 1D reduced profiles `Ψ` on `[-1, 1]`, for all sufficiently large `m` we have
  `derivWithin Ψ (Icc (-1) 1) (-1) < 0`, a negative interior slope `ρ₁ ∈ (-1, 0)`, and a
  critical point `ρ₀ ∈ (-1, 0)` with `deriv Ψ ρ₀ = 0`.
* `Papers.arxiv_2606_22406.counterexample_equilibriumSet_ne_pair`: for every `d ≥ 2`, for all
  sufficiently large `m`, the equilibrium set `Λ = asymptoticEquilibriumSet` contains a point
  `q₀ ∉ {ξ, -ξ}`.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Lemma 4 (lines 238–240) and equilibrium characterization (line 471),
    refuted asymptotically by `counterexample_lemma4_asymptotic_reduced_deriv_neg`,
    `counterexample_lemma4_asymptotic_any_reduced_profile`, and
    `counterexample_equilibriumSet_ne_pair`.

## Formalization Notes

See `README.md#formalization-notes`. Because of the omitted signal–noise cross-term (whose
derivative contributes `2 β θ 𝔼[α] + 2 β² θ² ρ 𝔼[α (1 - α)]`), at `β = 2`, `θ = 2`, and
`R_m = N_m = m + 1 → ∞` the reduced objective derivative at `ρ = -1` converges to
`8 α_* (1 - 4 (1 - α_*)²) < 0` (`α_* = e⁻⁴ / (1 + e⁻⁴)`), creating an interior stationary point
`ρ₀ ∈ (-1, 0)` and spurious equilibria on `S^{d-1}` away from `{ξ, -ξ}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Balanced Canonical Partition Sequence -/

section BalancedPartition

/-- Balanced binary token partition indicator on `2 * (m + 1)` tokens assigning `1` to the
first `m + 1` indices and `0` to the remaining `m + 1` indices. -/
noncomputable def balancedPartition (m : ℕ) : Fin (2 * (m + 1)) → ℝ :=
  fun i ↦ if i.1 < m + 1 then 1 else 0

lemma balancedPartition_def (m : ℕ) :
    balancedPartition m = fun i ↦ if i.1 < m + 1 then 1 else 0 := by rfl

@[simp]
lemma balancedPartition_apply (m : ℕ) (i : Fin (2 * (m + 1))) :
    balancedPartition m i = if i.1 < m + 1 then 1 else 0 := by rfl

lemma isPartitionIndicator_balancedPartition (m : ℕ) :
    IsPartitionIndicator (balancedPartition m) := by
  rw [isPartitionIndicator_iff]
  intro i
  rw [balancedPartition_apply]
  split_ifs <;> simp

lemma card_informativeSet_balancedPartition (m : ℕ) :
    (informativeSet (balancedPartition m)).card = m + 1 := by
  let f : Fin (m + 1) → Fin (2 * (m + 1)) := fun k ↦ ⟨k.1, by omega⟩
  have hf : Function.Injective f := fun a b h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
  have heq : informativeSet (balancedPartition m) = Finset.image f Finset.univ := by
    ext i
    simp only [mem_informativeSet_iff, balancedPartition_apply, Finset.mem_image,
      Finset.mem_univ, true_and, f]
    constructor
    · intro hi
      split_ifs at hi with hlt
      · exact ⟨⟨i.1, hlt⟩, Fin.ext rfl⟩
      · norm_num at hi
    · rintro ⟨k, rfl⟩
      simp [k.isLt]
  rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

lemma card_noiseSet_balancedPartition (m : ℕ) :
    (noiseSet (balancedPartition m)).card = m + 1 := by
  have hsum := card_informative_add_noise (isPartitionIndicator_balancedPartition m)
  rw [card_informativeSet_balancedPartition] at hsum
  omega

end BalancedPartition

/-! ### 2. Asymptotic Negative Reduced Derivative at `ρ = -1` -/

section AsymptoticReducedDerivNeg

private lemma exp_neg_four_lt : Real.exp (-4) < 1 / 39 := by
  have h1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (625 / 16 : ℝ) < Real.exp 4 := by
    have hpow : (5 / 2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hexp : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith [show (5 / 2 : ℝ) ^ 4 = 625 / 16 by norm_num]
  rw [Real.exp_neg]
  have hinv : (Real.exp 4)⁻¹ < (625 / 16 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos 4) (by norm_num)).mpr h4
  linarith

private lemma prob_stdGaussianPi_exp_sum_tail_le {L : ℕ} (s : Finset (Fin L)) (hs : s.Nonempty) :
    (stdGaussianPi L).real {g : Fin L → ℝ |
        (1 / 4 : ℝ) * ((s.card : ℝ) * Real.exp 2) ≤
          |∑ i ∈ s, Real.exp (2 * g i) - (s.card : ℝ) * Real.exp 2|} ≤
      16 * Real.exp 4 / (s.card : ℝ) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  let φ : ℝ → ℝ := fun x ↦ Real.exp (2 * x)
  have hφ_meas : Measurable φ := Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have hφ_mem : MemLp φ 2 (gaussianReal 0 1) := by
    have heq : φ = fun x : ℝ ↦ x ^ 0 * Real.exp (2 * x) := by ext x; simp [φ]
    rw [heq]
    exact memLp_two_pow_mul_exp_gaussianReal 0 2
  have hmean : (∫ x, φ x ∂(gaussianReal 0 1)) = Real.exp 2 := by
    simpa [φ, show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using
      TauCeti.Probability.gaussian_exp_integral 2
  have hvar : variance φ (gaussianReal 0 1) ≤ Real.exp 8 := by
    rw [variance_eq_sub hφ_mem]
    have hsq_int : (∫ x, (φ ^ 2) x ∂(gaussianReal 0 1)) = Real.exp 8 := by
      have hsq : (φ ^ 2 : ℝ → ℝ) = fun x ↦ Real.exp (4 * x) := by
        ext x
        simp only [Pi.pow_apply, φ, sq, ← Real.exp_add]
        congr 1
        ring
      rw [hsq]
      simpa [show (4 : ℝ) ^ 2 / 2 = 8 by norm_num] using
        TauCeti.Probability.gaussian_exp_integral 4
    have hsq_nn : 0 ≤ (∫ x, φ x ∂(gaussianReal 0 1)) ^ 2 := sq_nonneg _
    linarith [hsq_int]
  have hR_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hε_pos : (0 : ℝ) < (1 / 4 : ℝ) * ((s.card : ℝ) * Real.exp 2) := by positivity
  have hcheb := probReal_chebyshev_sum_sub_gt_le (P := stdGaussianPi L)
    (Z := fun g i ↦ g i) (hasLaw_coord_stdGaussianPi L) (iIndepFun_coord_stdGaussianPi L)
    (Z_m := fun i g ↦ g i) (fun _ ↦ Filter.EventuallyEq.rfl) s 1 hφ_meas hφ_mem hε_pos
  simp only [one_pow, one_mul, hmean] at hcheb
  refine hcheb.trans ?_
  have hsq_exp : Real.exp 2 ^ 2 = Real.exp 4 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have h84 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by
    rw [← Real.exp_add]
    norm_num
  calc ((s.card : ℝ) * variance φ (gaussianReal 0 1)) /
        ((1 / 4 : ℝ) * ((s.card : ℝ) * Real.exp 2)) ^ 2
      ≤ ((s.card : ℝ) * Real.exp 8) /
          ((1 / 4 : ℝ) * ((s.card : ℝ) * Real.exp 2)) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar hR_pos.le) (sq_nonneg _)
    _ = 16 * Real.exp 4 / (s.card : ℝ) := by
        rw [mul_pow, mul_pow, hsq_exp, h84]
        field_simp [hR_pos.ne', (Real.exp_pos 4).ne']
        ring

private lemma mainIntegrand_negOne_good_le (m : ℕ) {g : Fin (2 * (m + 1)) → ℝ}
    (hA : |infExpSum 2 (balancedPartition m) g - ((m + 1 : ℕ) : ℝ) * Real.exp 2| <
      (1 / 4 : ℝ) * (((m + 1 : ℕ) : ℝ) * Real.exp 2))
    (hB : |noiseExpSum 2 (balancedPartition m) g - ((m + 1 : ℕ) : ℝ) * Real.exp 2| <
      (1 / 4 : ℝ) * (((m + 1 : ℕ) : ℝ) * Real.exp 2)) :
    let α := informativeMass1D (2 * (m + 1)) 2 (balancedPartition m) 2 (-1) g
    α * (1 + 2 ^ 2 * α * (1 - α) + 2 * 2 * (-1) * (1 - α)) ≤ -(2 * Real.exp (-4) / 3) := by
  intro α
  let R : ℝ := ((m + 1 : ℕ) : ℝ)
  let μ₁ : ℝ := Real.exp 2
  have hRμ_pos : 0 < R * μ₁ := by positivity
  have hA_lo : (3 / 4 : ℝ) * (R * μ₁) ≤ infExpSum 2 (balancedPartition m) g := by
    linarith [(abs_lt.mp hA).1]
  have hA_hi : infExpSum 2 (balancedPartition m) g ≤ (5 / 4 : ℝ) * (R * μ₁) := by
    linarith [(abs_lt.mp hA).2]
  have hB_lo : (3 / 4 : ℝ) * (R * μ₁) ≤ noiseExpSum 2 (balancedPartition m) g := by
    linarith [(abs_lt.mp hB).1]
  have hB_hi : noiseExpSum 2 (balancedPartition m) g ≤ (5 / 4 : ℝ) * (R * μ₁) := by
    linarith [(abs_lt.mp hB).2]
  have hA_ub : infExpSum 2 (balancedPartition m) g ≤
      (5 / 3 : ℝ) * noiseExpSum 2 (balancedPartition m) g := by linarith
  have hA_lb : (3 / 5 : ℝ) * noiseExpSum 2 (balancedPartition m) g ≤
      infExpSum 2 (balancedPartition m) g := by linarith
  have hA_pos : 0 < infExpSum 2 (balancedPartition m) g := lt_of_lt_of_le (by positivity) hA_lo
  have hB_pos : 0 < noiseExpSum 2 (balancedPartition m) g := lt_of_lt_of_le (by positivity) hB_lo
  have hα_eq : α = Real.exp (-4) * infExpSum 2 (balancedPartition m) g /
      (Real.exp (-4) * infExpSum 2 (balancedPartition m) g +
        noiseExpSum 2 (balancedPartition m) g) := by
    have h := informativeMass1D_eq_exp_ratio 2 (isPartitionIndicator_balancedPartition m) 2 (-1) g
    simpa only [show (2 : ℝ) * 2 * (-1) = -4 by norm_num] using h
  have he_pos : 0 < Real.exp (-4) := Real.exp_pos (-4)
  have he_lt : Real.exp (-4) < 1 / 39 := exp_neg_four_lt
  have hden_pos : 0 < Real.exp (-4) * infExpSum 2 (balancedPartition m) g +
      noiseExpSum 2 (balancedPartition m) g := by positivity
  have hα_ub : α ≤ 1 / 20 := by
    have h1 : α ≤ Real.exp (-4) * infExpSum 2 (balancedPartition m) g /
        noiseExpSum 2 (balancedPartition m) g := by
      rw [hα_eq]
      exact div_le_div_of_nonneg_left (by positivity) hB_pos (by linarith [mul_pos he_pos hA_pos])
    have h2 : Real.exp (-4) * infExpSum 2 (balancedPartition m) g /
        noiseExpSum 2 (balancedPartition m) g ≤ (5 / 3 : ℝ) * Real.exp (-4) := by
      rw [div_le_iff₀ hB_pos]
      nlinarith
    linarith
  have hα_lb : Real.exp (-4) / 3 ≤ α := by
    have hlin : Real.exp (-4) * infExpSum 2 (balancedPartition m) g +
        noiseExpSum 2 (balancedPartition m) g ≤ 3 * infExpSum 2 (balancedPartition m) g := by
      nlinarith
    rw [hα_eq, div_le_div_iff₀ (by norm_num) hden_pos]
    calc Real.exp (-4) * (Real.exp (-4) * infExpSum 2 (balancedPartition m) g +
            noiseExpSum 2 (balancedPartition m) g)
        ≤ Real.exp (-4) * (3 * infExpSum 2 (balancedPartition m) g) :=
          mul_le_mul_of_nonneg_left hlin he_pos.le
      _ = Real.exp (-4) * infExpSum 2 (balancedPartition m) g * 3 := by ring
  have hfac_le : 1 + 2 ^ 2 * α * (1 - α) + 2 * 2 * (-1) * (1 - α) ≤ -2 := by
    have hid : 1 + 2 ^ 2 * α * (1 - α) + 2 * 2 * (-1) * (1 - α) = 1 - 4 * (1 - α) ^ 2 := by
      ring
    rw [hid]
    nlinarith
  nlinarith

private lemma mainIntegrand_negOne_le_one (m : ℕ) (g : Fin (2 * (m + 1)) → ℝ) :
    let α := informativeMass1D (2 * (m + 1)) 2 (balancedPartition m) 2 (-1) g
    α * (1 + 2 ^ 2 * α * (1 - α) + 2 * 2 * (-1) * (1 - α)) ≤ 1 ∧
      |α * (1 + 2 ^ 2 * α * (1 - α) + 2 * 2 * (-1) * (1 - α))| ≤ 3 := by
  intro α
  have hv := isPartitionIndicator_balancedPartition m
  have hα0 : 0 ≤ α := informativeMass1D_nonneg 2
    (fun i ↦ by rcases hv i with h | h <;> linarith) 2 (-1) g
  have hα1 : α ≤ 1 := informativeMass1D_le_one 2
    (fun i ↦ by rcases hv i with h | h <;> linarith) 2 (-1) g
  have hid : 1 + 2 ^ 2 * α * (1 - α) + 2 * 2 * (-1) * (1 - α) = 1 - 4 * (1 - α) ^ 2 := by ring
  rw [hid]
  have hsq0 : 0 ≤ (1 - α) ^ 2 := sq_nonneg _
  have hsq1 : (1 - α) ^ 2 ≤ 1 := by nlinarith
  refine ⟨by nlinarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- Asymptotic failure of uniform monotonicity along the canonical balanced partition
`balancedPartition`: for every dimension `d ≥ 1`, the derivative of
`reducedObjective1D (2 * (m + 1)) d 2 (balancedPartition m) 2` at `ρ = -1` is strictly negative
for all sufficiently large `m`. -/
theorem counterexample_lemma4_asymptotic_reduced_deriv_neg {d : ℕ} (hd : 1 ≤ d) :
    ∃ M : ℕ, ∀ m ≥ M,
      deriv (reducedObjective1D (2 * (m + 1)) d 2 (balancedPartition m) 2) (-1) < 0 := by
  let e : ℝ := Real.exp (-4)
  have he_pos : 0 < e := Real.exp_pos (-4)
  have he_lt : e < 1 / 39 := exp_neg_four_lt
  let K : ℝ := 6 * |(2 : ℝ)| * |(2 : ℝ)| + 32 * 2 ^ 2 * 2 ^ 2 +
    4 * ((d : ℝ) + 2 ^ 2) * |(2 : ℝ)| * |(2 : ℝ)| + 84 * |(2 : ℝ)| ^ 3 * |(2 : ℝ)|
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK_pos : 0 < K := by
    dsimp [K]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2]
    linarith
  let C_rem : ℝ := 8 * Real.exp (2 * 2 + 2 * 2 ^ 2) +
    (4 * Real.exp (2 ^ 2) + Real.exp (4 * 2 ^ 2)) +
    Real.exp (2 * 2 + 3 * 2 ^ 2 / 2) *
      Real.sqrt (4 * Real.exp (2 ^ 2) + Real.exp (4 * 2 ^ 2))
  have hC_pos : 0 < C_rem := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt
    (max (192 * Real.exp 4 / e) ((3 * K * (2 * C_rem) / (8 * e)) ^ 2))
  refine ⟨M, fun m hm ↦ ?_⟩
  let L : ℕ := 2 * (m + 1)
  let v : Fin L → ℝ := balancedPartition m
  have : NeZero L := ⟨by omega⟩
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  have hv : IsPartitionIndicator v := isPartitionIndicator_balancedPartition m
  have hR_card : (informativeSet v).card = m + 1 := card_informativeSet_balancedPartition m
  have hN_card : (noiseSet v).card = m + 1 := card_noiseSet_balancedPartition m
  have hR_ne : (informativeSet v).Nonempty := Finset.card_pos.mp (by rw [hR_card]; omega)
  have hN_ne : (noiseSet v).Nonempty := Finset.card_pos.mp (by rw [hN_card]; omega)
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hm_gt1 : 192 * Real.exp 4 / e < (m + 1 : ℝ) := by
    have hM1 : 192 * Real.exp 4 / e < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
    have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_gt2 : (3 * K * (2 * C_rem) / (8 * e)) ^ 2 < (m + 1 : ℝ) := by
    have hM2 : (3 * K * (2 * C_rem) / (8 * e)) ^ 2 < (M : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hM
    have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let R : ℝ := ((m + 1 : ℕ) : ℝ)
  let μ₁ : ℝ := Real.exp 2
  let E₁ : Set (Fin L → ℝ) := {g | (1 / 4 : ℝ) * (R * μ₁) ≤ |infExpSum 2 v g - R * μ₁|}
  let E₂ : Set (Fin L → ℝ) := {g | (1 / 4 : ℝ) * (R * μ₁) ≤ |noiseExpSum 2 v g - R * μ₁|}
  let E_bad : Set (Fin L → ℝ) := E₁ ∪ E₂
  let G : Set (Fin L → ℝ) := E_badᶜ
  have hE₁_meas : MeasurableSet E₁ := measurableSet_le measurable_const
    ((continuous_infExpSum 2 v).sub continuous_const).abs.measurable
  have hE₂_meas : MeasurableSet E₂ := measurableSet_le measurable_const
    ((continuous_noiseExpSum 2 v).sub continuous_const).abs.measurable
  have hEb_meas : MeasurableSet E_bad := hE₁_meas.union hE₂_meas
  have hG_meas : MeasurableSet G := hEb_meas.compl
  have hE₁_prob : (stdGaussianPi L).real E₁ ≤ 16 * Real.exp 4 / R := by
    have h1 := prob_stdGaussianPi_exp_sum_tail_le (informativeSet v) hR_ne
    simpa only [E₁, R, μ₁, hR_card, infExpSum_def] using h1
  have hE₂_prob : (stdGaussianPi L).real E₂ ≤ 16 * Real.exp 4 / R := by
    have h2 := prob_stdGaussianPi_exp_sum_tail_le (noiseSet v) hN_ne
    simpa only [E₂, R, μ₁, hN_card, noiseExpSum_def] using h2
  have hEb_prob : (stdGaussianPi L).real E_bad ≤ 32 * Real.exp 4 / R :=
    calc (stdGaussianPi L).real E_bad
        ≤ (stdGaussianPi L).real E₁ + (stdGaussianPi L).real E₂ := measureReal_union_le E₁ E₂
      _ ≤ 16 * Real.exp 4 / R + 16 * Real.exp 4 / R := add_le_add hE₁_prob hE₂_prob
      _ = 32 * Real.exp 4 / R := by ring
  have hG_prob : (stdGaussianPi L).real G = 1 - (stdGaussianPi L).real E_bad := by
    have hcompl := measureReal_compl (μ := stdGaussianPi L) hEb_meas
    rw [show (stdGaussianPi L).real Set.univ = 1 from by simp [Measure.real]] at hcompl
    dsimp [G]
    linarith
  let F : (Fin L → ℝ) → ℝ := fun g ↦
    informativeMass1D L 2 v 2 (-1) g *
      (1 + 2 ^ 2 * informativeMass1D L 2 v 2 (-1) g * (1 - informativeMass1D L 2 v 2 (-1) g) +
        2 * 2 * (-1) * (1 - informativeMass1D L 2 v 2 (-1) g))
  have hF_cont : Continuous F := by
    have ha := continuous_informativeMass1D (L := L) 2 v 2 (-1)
    have h1a : Continuous (fun g ↦ 1 - informativeMass1D L 2 v 2 (-1) g) := continuous_const.sub ha
    exact ha.mul (((continuous_const.add
      ((continuous_const.mul ha).mul h1a))).add (continuous_const.mul h1a))
  have hF_int : Integrable F (stdGaussianPi L) :=
    Integrable.of_bound hF_cont.aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs]; exact (mainIntegrand_negOne_le_one m g).2)
  have hG_int : ∫ g in G, F g ∂(stdGaussianPi L) ≤
      (stdGaussianPi L).real G * (-(2 * e / 3)) := by
    calc ∫ g in G, F g ∂(stdGaussianPi L)
        ≤ ∫ _g in G, (-(2 * e / 3)) ∂(stdGaussianPi L) := by
          refine setIntegral_mono_on hF_int.integrableOn (integrable_const _).integrableOn
            hG_meas fun g hg ↦ ?_
          simp only [G, E_bad, E₁, E₂, Set.mem_compl_iff, Set.mem_union,
            Set.mem_ofPred_eq, not_or, not_le] at hg
          exact mainIntegrand_negOne_good_le m hg.1 hg.2
      _ = (stdGaussianPi L).real G * (-(2 * e / 3)) := by rw [setIntegral_const, smul_eq_mul]
  have hGc_int : ∫ g in Gᶜ, F g ∂(stdGaussianPi L) ≤ (stdGaussianPi L).real E_bad * 1 := by
    rw [show Gᶜ = E_bad from compl_compl E_bad]
    calc ∫ g in E_bad, F g ∂(stdGaussianPi L)
        ≤ ∫ _g in E_bad, (1 : ℝ) ∂(stdGaussianPi L) :=
          setIntegral_mono_on hF_int.integrableOn (integrable_const _).integrableOn hEb_meas
            fun g _ ↦ (mainIntegrand_negOne_le_one m g).1
      _ = (stdGaussianPi L).real E_bad * 1 := by rw [setIntegral_const, smul_eq_mul]
  have hF_mean : ∫ g, F g ∂(stdGaussianPi L) ≤ -(e / 3) := by
    rw [← integral_add_compl hG_meas hF_int]
    have hsplit : (stdGaussianPi L).real G * (-(2 * e / 3)) + (stdGaussianPi L).real E_bad * 1 =
        -(2 * e / 3) + (1 + 2 * e / 3) * (stdGaussianPi L).real E_bad := by
      rw [hG_prob]; ring
    have hprod_le : (1 + 2 * e / 3) * (stdGaussianPi L).real E_bad ≤
        2 * (32 * Real.exp 4 / R) := by
      refine mul_le_mul (by linarith) hEb_prob measureReal_nonneg (by norm_num)
    have h64 : 2 * (32 * Real.exp 4 / R) = 64 * Real.exp 4 / (m + 1 : ℝ) := by
      dsimp [R]; push_cast; ring
    have hlt : 2 * (32 * Real.exp 4 / R) < e / 3 := by
      rw [h64, div_lt_iff₀ hm_pos]
      have hmul := (div_lt_iff₀ he_pos).mp hm_gt1
      linarith
    linarith
  have hbound := deriv_reducedObjective1D_partition_bound (d := d) 2 hv hR_ne hN_ne 2
    (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  have hrem := integral_informativeMass1D_mul_subNormSq_le 2 hv hR_ne hN_ne (θ := 2)
    (by norm_num) (by norm_num) (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  have hrem_simp : C_rem * (1 / Real.sqrt ((informativeSet v).card : ℝ) +
        1 / Real.sqrt ((noiseSet v).card : ℝ)) *
      min 1 (((informativeSet v).card : ℝ) / ((noiseSet v).card : ℝ)) =
      2 * C_rem / Real.sqrt (m + 1 : ℝ) := by
    rw [hR_card, hN_card]; push_cast; rw [div_self hm_pos.ne', min_self]; ring
  rw [hrem_simp] at hrem
  have hsqrt_gt : 3 * K * (2 * C_rem) / (8 * e) < Real.sqrt (m + 1 : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * K * (2 * C_rem) / (8 * e))]
    exact Real.sqrt_lt_sqrt (by positivity) hm_gt2
  have hrem_lt : K * (2 * C_rem / Real.sqrt (m + 1 : ℝ)) < 8 * e / 3 := by
    have hsqrt_pos : 0 < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos.mpr hm_pos
    rw [show K * (2 * C_rem / Real.sqrt (m + 1 : ℝ)) =
      (K * (2 * C_rem)) / Real.sqrt (m + 1 : ℝ) by ring, div_lt_iff₀ hsqrt_pos]
    have hmul := (div_lt_iff₀ (by positivity : 0 < 8 * e)).mp hsqrt_gt
    nlinarith
  have hmain_eq : 2 * (2 : ℝ) * 2 * ∫ g, informativeMass1D L 2 v 2 (-1) g *
      (1 + 2 ^ 2 * informativeMass1D L 2 v 2 (-1) g * (1 - informativeMass1D L 2 v 2 (-1) g) +
        2 * 2 * (-1) * (1 - informativeMass1D L 2 v 2 (-1) g)) ∂(stdGaussianPi L) =
      8 * ∫ g, F g ∂(stdGaussianPi L) := by
    dsimp [F]; ring
  rw [hmain_eq] at hbound
  have hderiv_le : deriv (reducedObjective1D L d 2 v 2) (-1) ≤
      8 * ∫ g, F g ∂(stdGaussianPi L) +
        K * ∫ g, informativeMass1D L 2 v 2 (-1) g *
          (infSubNormSq1D 2 v g + noiseSubNormSq1D 2 v g) ∂(stdGaussianPi L) :=
    sub_le_iff_le_add'.mp (abs_le.mp hbound).2
  have hK_rem : K * ∫ g, informativeMass1D L 2 v 2 (-1) g *
        (infSubNormSq1D 2 v g + noiseSubNormSq1D 2 v g) ∂(stdGaussianPi L) ≤
      K * (2 * C_rem / Real.sqrt (m + 1 : ℝ)) :=
    mul_le_mul_of_nonneg_left hrem hK_pos.le
  linarith

end AsymptoticReducedDerivNeg

/-! ### 3. Arbitrary Reduced Profile Derivative Sign Change and Spurious Equilibria -/

section ReducedProfileAndEquilibria

private lemma exists_unit_orthogonal_of_two_le {d : ℕ} (hd : 2 ≤ d)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1) :
    ∃ η : EuclideanSpace ℝ (Fin d), ‖η‖ = 1 ∧ inner ℝ η ξ = 0 := by
  have hfin : Module.finrank ℝ (ℝ ∙ ξ) + Module.finrank ℝ (ℝ ∙ ξ)ᗮ =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ)
  have hfin_amb : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
    finrank_euclideanSpace_fin
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hξ
    norm_num at hξ
  have hfin_span : Module.finrank ℝ (ℝ ∙ ξ) = 1 := finrank_span_singleton hξ_ne
  have horth_ne_bot : (ℝ ∙ ξ)ᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot, add_zero, hfin_amb, hfin_span] at hfin
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  refine ⟨(‖w‖)⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  · rw [inner_smul_left, starRingEnd_apply, star_trivial,
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hw_mem, mul_zero]

private lemma sphere_point_with_inner {d : ℕ} {ξ η : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hηξ : inner ℝ η ξ = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    let q := ρ • ξ + Real.sqrt (1 - ρ ^ 2) • η
    q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ inner ℝ q ξ = ρ := by
  intro q
  have hρ_sq : 0 ≤ 1 - ρ ^ 2 := by
    have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
    rw [hfac]
    exact mul_nonneg (by linarith [hρ.2]) (by linarith [hρ.1])
  refine ⟨?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    have hsq : ‖q‖ ^ 2 = 1 := by
      simp only [q, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hξ, hη, mul_one,
        sq_abs, Real.sq_sqrt hρ_sq, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial]
      rw [inner_eq_zero_symm.mp hηξ]
      ring
    nlinarith [norm_nonneg q]
  · simp only [q, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hξ, hηξ]
    ring

private lemma driftField_eq_zero_of_reduced_deriv_zero {d L : ℕ} (hd : 1 ≤ d) [NeZero L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hderiv : deriv (reducedObjective1D L d β v θ) (inner ℝ q ξ) = 0) :
    driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q = 0 := by
  let J : EuclideanSpace ℝ (Fin d) → ℝ :=
    populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω))
  let Φ : ℝ → ℝ := reducedObjective1D L d β v θ
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  have hJ_diff : Differentiable ℝ J :=
    (contDiff_populationObjective β v θ ξ hz).differentiable (by simp)
  have hΦ_diff : Differentiable ℝ Φ :=
    (contDiff_reducedObjective1D L d β v θ).differentiable (by simp)
  have horth : ∀ w : EuclideanSpace ℝ (Fin d), inner ℝ q w = 0 →
      inner ℝ (gradient J q) w = 0 := by
    intro w hqw
    by_cases hw : w = 0
    · subst hw
      simp
    · let u : EuclideanSpace ℝ (Fin d) := (‖w‖)⁻¹ • w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      have hqu : inner ℝ q u = 0 := by rw [inner_smul_right, hqw, mul_zero]
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Real.cos t • q + Real.sin t • u
      have hγ_sph : ∀ t : ℝ, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun t ↦ by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖γ t‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            hq_norm, hu_norm, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left,
            inner_smul_right, starRingEnd_apply, star_trivial, hqu]
          nlinarith [Real.sin_sq_add_cos_sq t]
        nlinarith [norm_nonneg (γ t)]
      have hγ_deriv : HasDerivAt γ u 0 := by
        have h1 : HasDerivAt (fun t ↦ Real.cos t • q) ((-Real.sin 0) • q) 0 :=
          (Real.hasDerivAt_cos 0).smul_const q
        have h2 : HasDerivAt (fun t ↦ Real.sin t • u) ((Real.cos 0) • u) 0 :=
          (Real.hasDerivAt_sin 0).smul_const u
        convert h1.add h2 using 1
        simp
      have hJ_deriv : HasDerivAt (fun t ↦ J (γ t)) (inner ℝ (gradient J q) u) 0 := by
        have hγ0 : γ 0 = q := by simp [γ]
        have hgrad : HasGradientAt J (gradient J q) (γ 0) := by
          rw [hγ0]
          exact (hJ_diff q).hasGradientAt
        have hcomp := hgrad.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
        change HasDerivAt (fun t ↦ J (γ t))
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient J q) u) 0 at hcomp
        simpa [InnerProductSpace.toDual_apply_apply] using hcomp
      have hφ_deriv : HasDerivAt (fun t ↦ inner ℝ (γ t) ξ) (inner ℝ u ξ) 0 := by
        have heq : (fun t ↦ inner ℝ (γ t) ξ) =
            fun t ↦ Real.cos t * inner ℝ q ξ + Real.sin t * inner ℝ u ξ := by
          ext t
          simp [γ, inner_add_left, inner_smul_left]
        rw [heq]
        convert ((Real.hasDerivAt_cos 0).mul_const (inner ℝ q ξ)).add
          ((Real.hasDerivAt_sin 0).mul_const (inner ℝ u ξ)) using 1
        simp
      have hΦ0 : HasDerivAt Φ 0 (inner ℝ (γ 0) ξ) := by
        have h0 : inner ℝ (γ 0) ξ = inner ℝ q ξ := by simp [γ]
        rw [h0, ← hderiv]
        exact (hΦ_diff (inner ℝ q ξ)).hasDerivAt
      have hcomp_Φ : HasDerivAt (fun t ↦ Φ (inner ℝ (γ t) ξ)) 0 0 := by
        have hcomp := hΦ0.comp 0 hφ_deriv
        rw [zero_mul] at hcomp
        exact hcomp
      have heq_fn : (fun t ↦ J (γ t)) = fun t ↦ Φ (inner ℝ (γ t) ξ) := funext fun t ↦
        populationObjective_eq_reducedObjective1D hd β v θ hξ hz (hγ_sph t)
      rw [heq_fn] at hJ_deriv
      have hu_zero : inner ℝ (gradient J q) u = 0 := hJ_deriv.unique hcomp_Φ
      have hw_eq : w = ‖w‖ • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
      rw [hw_eq, inner_smul_right, hu_zero, mul_zero]
  have hsq_tp : ‖tangentProj q (gradient J q)‖ ^ 2 = 0 := by
    rw [← inner_tangentProj_self hq_norm (gradient J q)]
    exact horth _ (inner_self_tangentProj hq_norm _)
  rw [driftField_def]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_tp)

/-- Refutation of uniform monotonicity along `balancedPartition` for any smooth 1D reduced
profile `Ψ` on `[-1, 1]` representing `J_d`: for every `d ≥ 2`, there exists `M` independent of
`(Ω, P, ξ, z, Ψ)` such that for all `m ≥ M`, `derivWithin Ψ (Icc (-1) 1) (-1) < 0`, `deriv Ψ`
takes a strictly negative value in `(-1, 0)`, and `deriv Ψ` has an interior root in `(-1, 0)`. -/
theorem counterexample_lemma4_asymptotic_any_reduced_profile {d : ℕ} (hd : 2 ≤ d) :
    ∃ M : ℕ, ∀ m ≥ M,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ (z : Ω → Fin (2 * (m + 1)) → EuclideanSpace ℝ (Fin d)), IsTokenNoise P z →
          ∀ {Ψ : ℝ → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) Ψ (Set.Icc (-1) 1) →
            (∀ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              populationObjective P 2
                (fun ω ↦ tokenMatrix (balancedPartition m) 2 ξ (z ω)) q =
                Ψ (inner ℝ q ξ)) →
            derivWithin Ψ (Set.Icc (-1) 1) (-1) < 0 ∧
              (∃ ρ₁ ∈ Set.Ioo (-1 : ℝ) 0, deriv Ψ ρ₁ < 0) ∧
              (∃ ρ₀ ∈ Set.Ioo (-1 : ℝ) 0, deriv Ψ ρ₀ = 0) := by
  obtain ⟨M₁, hM₁⟩ := counterexample_lemma4_asymptotic_reduced_deriv_neg (by omega : 1 ≤ d)
  have hR_lim : Tendsto (fun m ↦ (informativeSet (balancedPartition m)).card) atTop atTop :=
    (tendsto_add_atTop_nat 1).congr fun m ↦ (card_informativeSet_balancedPartition m).symm
  have hN_lim : Tendsto (fun m ↦ (noiseSet (balancedPartition m)).card) atTop atTop :=
    (tendsto_add_atTop_nat 1).congr fun m ↦ (card_noiseSet_balancedPartition m).symm
  have hev_pos := eventually_deriv_reducedObjective1D_pos_nonneg d (β := 2) (θ := 2)
    (by norm_num) (by norm_num) (L := fun m ↦ 2 * (m + 1)) (v := balancedPartition)
    isPartitionIndicator_balancedPartition hR_lim hN_lim
  rw [eventually_atTop] at hev_pos
  obtain ⟨M₂, hM₂⟩ := hev_pos
  refine ⟨max M₁ M₂, fun m hm Ω _ P _ ξ hξ z hz Ψ _ hJΨ ↦ ?_⟩
  have hL_ne : NeZero (2 * (m + 1)) := ⟨by omega⟩
  let Φ : ℝ → ℝ := reducedObjective1D (2 * (m + 1)) d 2 (balancedPartition m) 2
  have hΦ_neg : deriv Φ (-1) < 0 := hM₁ m (le_trans (le_max_left _ _) hm)
  have hΦ_pos : 0 < deriv Φ 0 :=
    hM₂ m (le_trans (le_max_right _ _) hm) 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨η, hη, hηξ⟩ := exists_unit_orthogonal_of_two_le hd hξ
  have hEqOn : Set.EqOn Ψ Φ (Set.Icc (-1) 1) := by
    intro ρ hρ
    obtain ⟨hq_sph, hq_in⟩ := sphere_point_with_inner hξ hη hηξ hρ
    calc Ψ ρ = Ψ (inner ℝ _ ξ) := by rw [hq_in]
      _ = populationObjective P 2
            (fun ω ↦ tokenMatrix (balancedPartition m) 2 ξ (z ω)) _ := (hJΨ _ hq_sph).symm
      _ = Φ (inner ℝ _ ξ) :=
          populationObjective_eq_reducedObjective1D (by omega : 1 ≤ d) 2
            (balancedPartition m) 2 hξ hz hq_sph
      _ = Φ ρ := by rw [hq_in]
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    contDiff_reducedObjective1D (2 * (m + 1)) d 2 (balancedPartition m) 2
  have hderiv_cont : Continuous (deriv Φ) := hΦ_cd.continuous_deriv (by simp)
  have hderiv_eq : ∀ ρ ∈ Set.Ioo (-1 : ℝ) 1, deriv Ψ ρ = deriv Φ ρ := fun ρ hρ ↦ by
    have hev : Ψ =ᶠ[𝓝 ρ] Φ := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo (-1 : ℝ) 1, Ioo_mem_nhds hρ.1 hρ.2, fun r hr ↦ hEqOn ⟨hr.1.le, hr.2.le⟩⟩
    exact hev.deriv_eq
  refine ⟨?_, ?_, ?_⟩
  · have hΦ_diff : HasDerivAt Φ (deriv Φ (-1)) (-1) :=
      (hΦ_cd.differentiable (by simp) (-1)).hasDerivAt
    have hΨ_within : HasDerivWithinAt Ψ (deriv Φ (-1)) (Set.Icc (-1) 1) (-1) :=
      hΦ_diff.hasDerivWithinAt.congr hEqOn (hEqOn ⟨le_rfl, by norm_num⟩)
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 1) (-1) :=
      uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) (-1) (Set.left_mem_Icc.mpr (by norm_num))
    rw [hΨ_within.derivWithin huniq]
    exact hΦ_neg
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hderiv_cont.continuousAt (-(deriv Φ (-1)))
      (by linarith)
    let ρ₁ : ℝ := -1 + min (1 / 2) (δ / 2)
    have hρ₁_mem : ρ₁ ∈ Set.Ioo (-1 : ℝ) 0 := by
      have hmin_pos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
      have hmin_half : min (1 / 2 : ℝ) (δ / 2) ≤ 1 / 2 := min_le_left _ _
      exact ⟨by dsimp [ρ₁]; linarith, by dsimp [ρ₁]; linarith⟩
    have hdist : dist ρ₁ (-1) < δ := by
      rw [Real.dist_eq, show ρ₁ - (-1) = min (1 / 2) (δ / 2) by dsimp [ρ₁]; ring,
        abs_of_pos (lt_min (by norm_num) (half_pos hδ_pos))]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    have hΦ_ρ₁ : deriv Φ ρ₁ < 0 := by
      have hlt := hδ hdist
      rw [Real.dist_eq] at hlt
      linarith [(abs_lt.mp hlt).2]
    refine ⟨ρ₁, hρ₁_mem, ?_⟩
    rw [hderiv_eq ρ₁ ⟨hρ₁_mem.1, hρ₁_mem.2.trans (by norm_num)⟩]
    exact hΦ_ρ₁
  · have hivt := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
      (hderiv_cont.continuousOn (s := Set.Icc (-1 : ℝ) 0))
    obtain ⟨ρ₀, hρ₀_icc, hρ₀_eq⟩ := hivt ⟨hΦ_neg.le, hΦ_pos.le⟩
    have hρ₀_ne1 : ρ₀ ≠ -1 := by
      intro h
      rw [h] at hρ₀_eq
      linarith
    have hρ₀_ne0 : ρ₀ ≠ 0 := by
      intro h
      rw [h] at hρ₀_eq
      linarith
    have hρ₀_ioo : ρ₀ ∈ Set.Ioo (-1 : ℝ) 0 :=
      ⟨lt_of_le_of_ne hρ₀_icc.1 hρ₀_ne1.symm, lt_of_le_of_ne hρ₀_icc.2 hρ₀_ne0⟩
    refine ⟨ρ₀, hρ₀_ioo, ?_⟩
    rw [hderiv_eq ρ₀ ⟨hρ₀_ioo.1, hρ₀_ioo.2.trans (by norm_num)⟩]
    exact hρ₀_eq

/-- Asymptotic existence of spurious spherical equilibria outside `{ξ, -ξ}` along
`balancedPartition`: for every dimension `d ≥ 2`, there exists `M` such that for all `m ≥ M`
and every probability space carrying isotropic Gaussian token noise and unit signal `ξ`, the
equilibrium set `Λ = asymptoticEquilibriumSet` contains a point `q₀ ∉ {ξ, -ξ}`. -/
theorem counterexample_equilibriumSet_ne_pair {d : ℕ} (hd : 2 ≤ d) :
    ∃ M : ℕ, ∀ m ≥ M,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
        ∀ (z : Ω → Fin (2 * (m + 1)) → EuclideanSpace ℝ (Fin d)), IsTokenNoise P z →
          ∃ q₀ ∈ asymptoticEquilibriumSet P 2
            (fun ω ↦ tokenMatrix (balancedPartition m) 2 ξ (z ω)),
            q₀ ≠ ξ ∧ q₀ ≠ -ξ := by
  obtain ⟨M, hM⟩ := counterexample_lemma4_asymptotic_any_reduced_profile hd
  refine ⟨M, fun m hm Ω _ P _ ξ hξ z hz ↦ ?_⟩
  have hL_ne : NeZero (2 * (m + 1)) := ⟨by omega⟩
  let Φ : ℝ → ℝ := reducedObjective1D (2 * (m + 1)) d 2 (balancedPartition m) 2
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Icc (-1) 1) :=
    (contDiff_reducedObjective1D (2 * (m + 1)) d 2 (balancedPartition m) 2).contDiffOn
  have hJΦ : ∀ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      populationObjective P 2 (fun ω ↦ tokenMatrix (balancedPartition m) 2 ξ (z ω)) q =
        Φ (inner ℝ q ξ) := fun q hq ↦
    populationObjective_eq_reducedObjective1D (by omega : 1 ≤ d) 2
      (balancedPartition m) 2 hξ hz hq
  obtain ⟨ρ₀, hρ₀_ioo, hderiv_zero⟩ := (hM m hm P hξ z hz hΦ_cd hJΦ).2.2
  obtain ⟨η, hη, hηξ⟩ := exists_unit_orthogonal_of_two_le hd hξ
  obtain ⟨hq₀_sph, hq₀_in⟩ :=
    sphere_point_with_inner hξ hη hηξ ⟨hρ₀_ioo.1.le, hρ₀_ioo.2.le.trans zero_le_one⟩
  have hdrift : driftField P 2 (fun ω ↦ tokenMatrix (balancedPartition m) 2 ξ (z ω))
      (ρ₀ • ξ + Real.sqrt (1 - ρ₀ ^ 2) • η) = 0 :=
    driftField_eq_zero_of_reduced_deriv_zero (by omega : 1 ≤ d) 2 (balancedPartition m) 2
      hξ hz hq₀_sph (by rwa [hq₀_in])
  refine ⟨ρ₀ • ξ + Real.sqrt (1 - ρ₀ ^ 2) • η, ?_, ?_, ?_⟩
  · rw [asymptoticEquilibriumSet_def]
    exact ⟨hq₀_sph, hdrift⟩
  · intro h
    rw [h, real_inner_self_eq_norm_sq, hξ] at hq₀_in
    linarith [hρ₀_ioo.2]
  · intro h
    rw [h, inner_neg_left, real_inner_self_eq_norm_sq, hξ] at hq₀_in
    linarith [hρ₀_ioo.1]

end ReducedProfileAndEquilibria

end Papers.arxiv_2606_22406
