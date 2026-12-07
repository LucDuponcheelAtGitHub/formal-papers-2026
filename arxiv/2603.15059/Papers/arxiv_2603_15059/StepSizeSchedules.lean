module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Muon Converges under
   Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization", arXiv:2603.15059
   (v2), https://arxiv.org/abs/2603.15059. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Polynomial Step-Size and Geometric Batch-Size Schedules (`arXiv:2603.15059v2`)

Formalizes the step-size and batch-size schedule estimates from Section 1.3.3 (`L159`) and
Appendix A (`\label{app:conditions}`, `L1346–1415`) of Hideaki Iiduka's *"Muon Converges under
Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization"* (`arXiv:2603.15059v2`)
under standard Lean axioms:

- **Polynomial step sizes (`\label{app:conditions}`, `L1348–1371`, and Section 1.3.3, `L159`)**:
  integral lower bounds on `∑_{t=0}^{T-1} η / (t + 1)^a` for `a ∈ [0, 1)` and `a = 1`, explicit
  `Θ(T^{1 - a})` two-sided bounds for `a ∈ (0, 1)` and `T ≥ 1`, divergence `¬ Summable η_t` for
  `a ≤ 1`, and upper bounds on `∑_{t=0}^{T-1} (η / (t + 1)^a)^{1 + ν}` across all three regimes
  (`(1 + ν) a < 1`, `(1 + ν) a = 1`, and `1 < (1 + ν) a`).
- **Geometric batch sizes (`\label{app:conditions}`, `L1372–1388`)**: sharp repaired geometric
  upper bounds restoring the numerator factors `δ^{p - 1}` and `δ^{(p - 1) / p}`, together with
  summability for `\eqref{sgd_condition}` and `\eqref{muon_without_condition}`.
- **Momentum step-size and double-sum series (`\label{app:conditions}`, `L1390–1415`)**: geometric
  bound on `∑_{t=0}^{T-1} η_t β^t`, sharp repaired double-sum bound
  `(β / (1 - β)) * ((1 + ν) a η^{1 + ν} / ((1 + ν) a - 1))` on
  `∑_{t=0}^{T-1} η_t ∑_{i=1}^t β^i η_{t - i}^ν` under `1 < (1 + ν) a`, double-sum batch bound on
  `∑_{t=0}^{T-1} η_t ∑_{i=0}^t β^i / b_{t - i}^{(p - 1) / p}`, and joint verification of the
  series conditions `\eqref{sgd_condition}`, `\eqref{muon_without_condition}`, and
  `\eqref{muon_condition}`.

## Main declarations

- `appendix_sum_eta_ge`, `appendix_sum_eta_ge_log`, `appendix_sum_eta_ge_rpow_theta`,
  `appendix_sum_eta_le_rpow_add`, `appendix_not_summable_eta`
- `appendix_sum_eta_rpow_le_of_lt_one`, `appendix_sum_eta_rpow_le_of_eq_one`,
  `appendix_sum_eta_rpow_le_of_one_lt`, `appendix_sum_eta_rpow_le`, `appendix_summable_eta_rpow`
- `appendix_sum_eta_rpow_div_batch_le`, `appendix_summable_eta_rpow_div_batch`,
  `appendix_sum_eta_div_batch_rpow_le`, `appendix_summable_eta_div_batch_rpow`,
  `appendix_sgd_series_conditions`, `appendix_muon_without_series_conditions`
- `appendix_sum_eta_mul_beta_le`, `appendix_summable_eta_mul_beta`,
  `appendix_double_sum_eta_beta_le`, `appendix_summable_double_sum_eta_beta`,
  `appendix_double_sum_eta_beta_batch_le`, `appendix_summable_double_sum_eta_beta_batch`,
  `appendix_muon_series_conditions`

## Source correspondence

- Section 1.3.3 (`L159`), `\eqref{sgd_condition}`, `\eqref{muon_without_condition}`,
  `\eqref{muon_condition}`, and `\label{app:conditions}` (`L1346–1415`) in
  `iiduka2026_v1.tex` (`arXiv:2603.15059v2`).

## Formalization Notes

- Repairs the omitted numerator factors `δ^{p - 1}` and `δ^{(p - 1) / p}` (and step-size exponent
  `η_t`) in `\label{app:conditions}` (`L1378`, `L1382–1387`), the double-sum bound on
  `∑_{t=0}^{T-1} η_t ∑_{i=1}^t β^i η_{t - i}^ν` (`L1399–1406`), and the omitted `- 1` in the lower
  sum-integral bound of Section 1.3.3 (`L159`); counterexamples are proved in
  `Papers/arxiv_2603_15059/Counterexamples.lean` and documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15059

open Set

/-! ### Polynomial step-size and geometric batch-size bounds -/

section AppendixA1

private lemma antitoneOn_rpow_neg {c : ℝ} (hc : 0 ≤ c) {A B : ℝ} (hA : 0 < A) :
    AntitoneOn (fun x : ℝ ↦ x ^ (-c)) (Set.Icc A B) := by
  intro x hx y _ hxy
  have hx_pos : 0 < x := lt_of_lt_of_le hA hx.1
  dsimp only
  rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (hx_pos.trans_le hxy).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos c) (Real.rpow_le_rpow hx_pos.le hxy hc)

private lemma sum_geometric_inv_le {R : ℝ} (hR : 1 < R) (T : ℕ) :
    ∑ t ∈ Finset.range T, (R ^ t)⁻¹ ≤ R / (R - 1) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hr_nonneg : 0 ≤ R⁻¹ := inv_nonneg.mpr hR_pos.le
  have hr_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  calc ∑ t ∈ Finset.range T, (R ^ t)⁻¹
      = ∑ t ∈ Finset.range T, (R⁻¹) ^ t :=
          Finset.sum_congr rfl fun t _ ↦ (inv_pow R t).symm
    _ ≤ ∑' t : ℕ, (R⁻¹) ^ t :=
          (summable_geometric_of_lt_one hr_nonneg hr_lt).sum_le_tsum (Finset.range T)
            fun _ _ ↦ pow_nonneg hr_nonneg _
    _ = (1 - R⁻¹)⁻¹ := tsum_geometric_of_lt_one hr_nonneg hr_lt
    _ = R / (R - 1) := by
          have hsub : R - 1 ≠ 0 := sub_ne_zero.mpr hR.ne'
          field_simp [hR_pos.ne', hsub]

private lemma sum_eta_rpow_le_integral_aux {η a ν : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ (1 + ν) * a)
    (_h1ν : 0 ≤ 1 + ν) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) ≤
      η ^ (1 + ν) * (1 + ∫ x in (1 : ℝ)..(T : ℝ), x ^ (-((1 + ν) * a))) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hT
  have hrew : ∑ t ∈ Finset.range (K + 1), (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) =
      η ^ (1 + ν) * ∑ t ∈ Finset.range (K + 1), (t + 1 : ℝ) ^ (-((1 + ν) * a)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht_pos : 0 < (t + 1 : ℝ) := by positivity
    rw [div_eq_mul_inv, Real.mul_rpow hη (inv_nonneg.mpr (Real.rpow_nonneg ht_pos.le a)),
      Real.inv_rpow (Real.rpow_nonneg ht_pos.le a), ← Real.rpow_mul ht_pos.le,
      ← Real.rpow_neg ht_pos.le]
    ring_nf
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hη _)
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-((1 + ν) * a))) (Set.Icc (1 : ℝ) (1 + (K : ℝ))) :=
    antitoneOn_rpow_neg hc zero_lt_one
  have hint := hanti.sum_le_integral
  have hsum : ∑ i ∈ Finset.range K, (↑(i + 1) + (1 : ℝ)) ^ (-((1 + ν) * a)) =
      ∑ i ∈ Finset.range K, ((1 : ℝ) + ↑(i + 1)) ^ (-((1 + ν) * a)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]
  have htop : (1 : ℝ) + (K : ℝ) = ((K + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [htop] at hint
  linarith [hsum ▸ hint]

/-- Integral lower bound on the partial sums of `η_t = η / (t + 1)^a` for `0 ≤ η` and `a ∈ [0, 1)`:
`((η / (1 - a)) * ((T + 1) ^ (1 - a) - 1)) ≤ ∑_{t=0}^{T-1} η / (t + 1)^a`. -/
theorem appendix_sum_eta_ge {η a : ℝ} (hη : 0 ≤ η) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (T : ℕ) :
    (η / (1 - a)) * ((T + 1 : ℝ) ^ (1 - a) - 1) ≤
      ∑ t ∈ Finset.range T, η / (t + 1 : ℝ) ^ a := by
  have hint := (antitoneOn_rpow_neg ha₀ zero_lt_one (B := 1 + (T : ℝ))).integral_le_sum
  have heval : ∫ x in (1 : ℝ)..(1 + (T : ℝ)), x ^ (-a) =
      ((T + 1 : ℝ) ^ (1 - a) - 1) / (1 - a) := by
    rw [integral_rpow (Or.inl (by linarith)), add_comm (1 : ℝ) (T : ℝ),
      show -a + 1 = 1 - a by ring, Real.one_rpow]
  have hsum : ∑ i ∈ Finset.range T, ((1 : ℝ) + (i : ℝ)) ^ (-a) =
      ∑ t ∈ Finset.range T, ((t + 1 : ℝ) ^ a)⁻¹ :=
    Finset.sum_congr rfl fun t _ ↦ by rw [add_comm (1 : ℝ) (t : ℝ), Real.rpow_neg (by positivity)]
  rw [heval, hsum] at hint
  calc (η / (1 - a)) * ((T + 1 : ℝ) ^ (1 - a) - 1)
      = η * (((T + 1 : ℝ) ^ (1 - a) - 1) / (1 - a)) := by ring
    _ ≤ η * ∑ t ∈ Finset.range T, ((t + 1 : ℝ) ^ a)⁻¹ := mul_le_mul_of_nonneg_left hint hη
    _ = ∑ t ∈ Finset.range T, η / (t + 1 : ℝ) ^ a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (div_eq_mul_inv η _).symm

/-- Explicit `Ω(T^{1 - a})` lower bound on `∑_{t=0}^{T-1} η / (t + 1)^a` for `0 ≤ η`,
`a ∈ [0, 1)`, and `1 ≤ T`:
`((η * (1 - 2 ^ (a - 1))) / (1 - a)) * T ^ (1 - a) ≤ ∑_{t=0}^{T-1} η / (t + 1)^a`. -/
theorem appendix_sum_eta_ge_rpow_theta {η a : ℝ} (hη : 0 ≤ η) (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    {T : ℕ} (hT : 1 ≤ T) :
    (η * (1 - (2 : ℝ) ^ (a - 1)) / (1 - a)) * (T : ℝ) ^ (1 - a) ≤
      ∑ t ∈ Finset.range T, η / (t + 1 : ℝ) ^ a := by
  have hbase := appendix_sum_eta_ge hη ha₀ ha₁ T
  have h1a : 0 < 1 - a := sub_pos.mpr ha₁
  have hcore : (1 - (2 : ℝ) ^ (a - 1)) * (T : ℝ) ^ (1 - a) ≤ (T + 1 : ℝ) ^ (1 - a) - 1 := by
    by_cases hT1 : T = 1
    · subst hT1
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      rw [show (1 : ℝ) + 1 = 2 by norm_num]
      have h2le : (2 : ℝ) ^ (a - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
      have h2ge : 1 ≤ (2 : ℝ) ^ (1 - a) := Real.one_le_rpow one_le_two h1a.le
      have hprod : (2 : ℝ) ^ (1 - a) * (2 : ℝ) ^ (a - 1) = 1 := by
        rw [← Real.rpow_add zero_lt_two, show (1 - a) + (a - 1) = (0 : ℝ) by ring, Real.rpow_zero]
      nlinarith
    · have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 2 ≤ T by omega)
      have hdiv : 1 ≤ ((T : ℝ) / 2) ^ (1 - a) :=
        Real.one_le_rpow (by linarith) h1a.le
      have hrew : ((T : ℝ) / 2) ^ (1 - a) = (T : ℝ) ^ (1 - a) * (2 : ℝ) ^ (a - 1) := by
        rw [Real.div_rpow (by linarith) zero_le_two, div_eq_mul_inv,
          ← Real.rpow_neg zero_le_two, show -(1 - a) = a - 1 by ring]
      have hmon : (T : ℝ) ^ (1 - a) ≤ (T + 1 : ℝ) ^ (1 - a) :=
        Real.rpow_le_rpow (by linarith) (by linarith) h1a.le
      linarith [hrew ▸ hdiv]
  calc (η * (1 - (2 : ℝ) ^ (a - 1)) / (1 - a)) * (T : ℝ) ^ (1 - a)
      = (η / (1 - a)) * ((1 - (2 : ℝ) ^ (a - 1)) * (T : ℝ) ^ (1 - a)) := by ring
    _ ≤ (η / (1 - a)) * ((T + 1 : ℝ) ^ (1 - a) - 1) :=
          mul_le_mul_of_nonneg_left hcore (div_nonneg hη h1a.le)
    _ ≤ ∑ t ∈ Finset.range T, η / (t + 1 : ℝ) ^ a := hbase

/-- Logarithmic integral lower bound on the partial sums of `η_t = η / (t + 1)` (`a = 1`):
`η * log (T + 1) ≤ ∑_{t=0}^{T-1} η / (t + 1)`. -/
theorem appendix_sum_eta_ge_log {η : ℝ} (hη : 0 ≤ η) (T : ℕ) :
    η * Real.log (T + 1 : ℝ) ≤ ∑ t ∈ Finset.range T, η / (t + 1 : ℝ) := by
  have hint := (antitoneOn_rpow_neg zero_le_one zero_lt_one (B := 1 + (T : ℝ))).integral_le_sum
  have heval : ∫ x in (1 : ℝ)..(1 + (T : ℝ)), x ^ (-1 : ℝ) = Real.log (T + 1 : ℝ) := by
    rw [intervalIntegral.integral_congr fun x _ ↦ Real.rpow_neg_one x,
      integral_inv_of_pos zero_lt_one (by positivity), div_one, add_comm]
  have hsum : ∑ i ∈ Finset.range T, ((1 : ℝ) + (i : ℝ)) ^ (-1 : ℝ) =
      ∑ t ∈ Finset.range T, (t + 1 : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun t _ ↦ by rw [add_comm, Real.rpow_neg_one]
  rw [heval, hsum] at hint
  simpa only [Finset.mul_sum, div_eq_mul_inv] using mul_le_mul_of_nonneg_left hint hη

/-- For `0 < η` and `a ≤ 1`, the polynomial step-size sequence `t ↦ η / (t + 1)^a` is not
summable (`∑_{t=0}^∞ η_t = +∞`). -/
theorem appendix_not_summable_eta {η a : ℝ} (hη : 0 < η) (ha : a ≤ 1) :
    ¬ Summable (fun t : ℕ ↦ η / (t + 1 : ℝ) ^ a) := by
  intro hsum
  have hinv : Summable (fun t : ℕ ↦ ((t + 1 : ℝ) ^ a)⁻¹) :=
    (hsum.const_smul η⁻¹).congr fun t ↦ by simp [smul_eq_mul, div_eq_mul_inv, hη.ne']
  have hshift : Summable (fun t : ℕ ↦ ((t : ℝ) ^ a)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.cast_add, Nat.cast_one] using hinv
  exact (not_lt_of_ge ha) (Real.summable_nat_rpow_inv.mp hshift)

/-- Upper bound on `∑_{t=0}^{T-1} (η / (t + 1)^a)^{1 + ν}` in the subcritical regime
`0 ≤ (1 + ν) * a < 1` for `1 ≤ T`. -/
theorem appendix_sum_eta_rpow_le_of_lt_one {η a ν : ℝ} (hη : 0 ≤ η) (h1ν : 0 ≤ 1 + ν)
    (hc₀ : 0 ≤ (1 + ν) * a) (hc₁ : (1 + ν) * a < 1) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) ≤
      (η ^ (1 + ν) / (1 - (1 + ν) * a)) * (T : ℝ) ^ (1 - (1 + ν) * a) := by
  have hbase := sum_eta_rpow_le_integral_aux hη hc₀ h1ν hT
  have heval : ∫ x in (1 : ℝ)..(T : ℝ), x ^ (-((1 + ν) * a)) =
      ((T : ℝ) ^ (1 - (1 + ν) * a) - 1) / (1 - (1 + ν) * a) := by
    rw [integral_rpow (Or.inl (by linarith)), show -((1 + ν) * a) + 1 = 1 - (1 + ν) * a by ring,
      Real.one_rpow]
  rw [heval] at hbase
  have hpos : 0 < 1 - (1 + ν) * a := by linarith
  have hstep : 1 + ((T : ℝ) ^ (1 - (1 + ν) * a) - 1) / (1 - (1 + ν) * a) ≤
      (T : ℝ) ^ (1 - (1 + ν) * a) / (1 - (1 + ν) * a) := by
    rw [one_add_div hpos.ne', div_le_div_iff_of_pos_right hpos]; linarith
  calc ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) ^ (1 + ν)
      ≤ η ^ (1 + ν) * (1 + ((T : ℝ) ^ (1 - (1 + ν) * a) - 1) / (1 - (1 + ν) * a)) := hbase
    _ ≤ η ^ (1 + ν) * ((T : ℝ) ^ (1 - (1 + ν) * a) / (1 - (1 + ν) * a)) :=
          mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hη _)
    _ = (η ^ (1 + ν) / (1 - (1 + ν) * a)) * (T : ℝ) ^ (1 - (1 + ν) * a) := by ring

/-- Upper bound `∑_{t=0}^{T-1} η / (t + 1)^a ≤ η * (T ^ (1 - a) / (1 - a) + 1)` from Section 1.3.3
(`L159`) for `0 ≤ η`, `a ∈ [0, 1)`, and `1 ≤ T`. -/
theorem appendix_sum_eta_le_rpow_add {η a : ℝ} (hη : 0 ≤ η) (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, η / (t + 1 : ℝ) ^ a ≤
      η * ((T : ℝ) ^ (1 - a) / (1 - a) + 1) := by
  have h := appendix_sum_eta_rpow_le_of_lt_one (ν := 0) hη (by norm_num)
    (by simpa using ha₀) (by simpa using ha₁) hT
  simp only [add_zero, Real.rpow_one, one_mul] at h
  calc ∑ t ∈ Finset.range T, η / (t + 1 : ℝ) ^ a
      ≤ (η / (1 - a)) * (T : ℝ) ^ (1 - a) := h
    _ = η * ((T : ℝ) ^ (1 - a) / (1 - a)) := by ring
    _ ≤ η * ((T : ℝ) ^ (1 - a) / (1 - a) + 1) := by nlinarith

/-- Upper bound on `∑_{t=0}^{T-1} (η / (t + 1)^a)^{1 + ν}` in the critical regime
`(1 + ν) * a = 1` for `1 ≤ T`. -/
theorem appendix_sum_eta_rpow_le_of_eq_one {η a ν : ℝ} (hη : 0 ≤ η) (h1ν : 0 ≤ 1 + ν)
    (hc : (1 + ν) * a = 1) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) ≤
      η ^ (1 + ν) * (1 + Real.log (T : ℝ)) := by
  have hbase := sum_eta_rpow_le_integral_aux hη (by linarith) h1ν hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have heval : ∫ x in (1 : ℝ)..(T : ℝ), x ^ (-((1 + ν) * a)) = Real.log (T : ℝ) := by
    rw [hc, intervalIntegral.integral_congr fun x _ ↦ Real.rpow_neg_one x,
      integral_inv_of_pos zero_lt_one hT_pos, div_one]
  rwa [heval] at hbase

/-- Uniform upper bound on `∑_{t=0}^{T-1} (η / (t + 1)^a)^{1 + ν}` in the supercritical regime
`1 < (1 + ν) * a` for all `T : ℕ`. -/
theorem appendix_sum_eta_rpow_le_of_one_lt {η a ν : ℝ} (hη : 0 ≤ η) (h1ν : 0 ≤ 1 + ν)
    (hc : 1 < (1 + ν) * a) (T : ℕ) :
    ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) ≤
      ((1 + ν) * a * η ^ (1 + ν)) / ((1 + ν) * a - 1) := by
  cases T with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hη _)) (by linarith)
  | succ K =>
    have hbase := sum_eta_rpow_le_integral_aux hη (by linarith) h1ν (Nat.succ_pos K)
    have hT_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have heval : ∫ x in (1 : ℝ)..((K + 1 : ℕ) : ℝ), x ^ (-((1 + ν) * a)) =
        (((K + 1 : ℕ) : ℝ) ^ (1 - (1 + ν) * a) - 1) / (1 - (1 + ν) * a) := by
      rw [integral_rpow (Or.inr ⟨by linarith, notMem_uIcc_of_lt zero_lt_one hT_pos⟩),
        show -((1 + ν) * a) + 1 = 1 - (1 + ν) * a by ring, Real.one_rpow]
    rw [heval] at hbase
    have hpos : 0 < (1 + ν) * a - 1 := by linarith
    have hstep : 1 + (((K + 1 : ℕ) : ℝ) ^ (1 - (1 + ν) * a) - 1) / (1 - (1 + ν) * a) ≤
        ((1 + ν) * a) / ((1 + ν) * a - 1) := by
      have hrew : 1 + (((K + 1 : ℕ) : ℝ) ^ (1 - (1 + ν) * a) - 1) / (1 - (1 + ν) * a) =
          ((1 + ν) * a - ((K + 1 : ℕ) : ℝ) ^ (1 - (1 + ν) * a)) / ((1 + ν) * a - 1) := by
        have hne1 : 1 - (1 + ν) * a ≠ 0 := by linarith
        field_simp [hne1, hpos.ne']; ring
      rw [hrew, div_le_div_iff_of_pos_right hpos]
      linarith [Real.rpow_nonneg hT_pos.le (1 - (1 + ν) * a)]
    calc ∑ t ∈ Finset.range (K + 1), (η / (t + 1 : ℝ) ^ a) ^ (1 + ν)
        ≤ η ^ (1 + ν) *
            (1 + (((K + 1 : ℕ) : ℝ) ^ (1 - (1 + ν) * a) - 1) / (1 - (1 + ν) * a)) := hbase
      _ ≤ η ^ (1 + ν) * (((1 + ν) * a) / ((1 + ν) * a - 1)) :=
            mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hη _)
      _ = ((1 + ν) * a * η ^ (1 + ν)) / ((1 + ν) * a - 1) := by ring

/-- Combined three-regime upper bound on `∑_{t=0}^{T-1} (η / (t + 1)^a)^{1 + ν}` for `1 ≤ T`
across `(1 + ν) * a < 1`, `(1 + ν) * a = 1`, and `1 < (1 + ν) * a`. -/
theorem appendix_sum_eta_rpow_le {η a ν : ℝ} (hη : 0 ≤ η) (h1ν : 0 ≤ 1 + ν)
    (hc₀ : 0 ≤ (1 + ν) * a) {T : ℕ} (hT : 1 ≤ T) [Decidable ((1 + ν) * a < 1)]
    [Decidable ((1 + ν) * a = 1)] :
    ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) ≤
      if (1 + ν) * a < 1 then
        (η ^ (1 + ν) / (1 - (1 + ν) * a)) * (T : ℝ) ^ (1 - (1 + ν) * a)
      else if (1 + ν) * a = 1 then
        η ^ (1 + ν) * (1 + Real.log (T : ℝ))
      else
        ((1 + ν) * a * η ^ (1 + ν)) / ((1 + ν) * a - 1) := by
  split_ifs with hlt heq
  · exact appendix_sum_eta_rpow_le_of_lt_one hη h1ν hc₀ hlt hT
  · exact appendix_sum_eta_rpow_le_of_eq_one hη h1ν heq hT
  · exact appendix_sum_eta_rpow_le_of_one_lt hη h1ν
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)) T

/-- Summability of `t ↦ (η / (t + 1)^a)^{1 + ν}` when `0 ≤ η`, `0 ≤ 1 + ν`, and
`1 < (1 + ν) * a`. -/
theorem appendix_summable_eta_rpow {η a ν : ℝ} (hη : 0 ≤ η) (h1ν : 0 ≤ 1 + ν)
    (hc : 1 < (1 + ν) * a) :
    Summable (fun t : ℕ ↦ (η / (t + 1 : ℝ) ^ a) ^ (1 + ν)) :=
  summable_of_sum_range_le
    (fun t ↦ Real.rpow_nonneg (div_nonneg hη (Real.rpow_nonneg (by positivity) a)) (1 + ν))
    (appendix_sum_eta_rpow_le_of_one_lt hη h1ν hc)

private lemma batch_rpow_split {b : ℕ} {δ r : ℝ} (hb : 0 ≤ (b : ℝ)) (hδ : 0 ≤ δ) (t : ℕ) :
    ((b : ℝ) * δ ^ t) ^ r = (b : ℝ) ^ r * (δ ^ r) ^ t := by
  rw [Real.mul_rpow hb (pow_nonneg hδ t), ← Real.rpow_natCast δ t, ← Real.rpow_mul hδ,
    mul_comm (t : ℝ) r, Real.rpow_mul hδ, Real.rpow_natCast]

/-- Repaired geometric batch-size upper bound for mini-batch SGD: for `0 ≤ η`, `0 ≤ a`,
`0 ≤ 1 + ν`, `1 < p`, `1 ≤ b`, and `1 < δ`,
`∑_{t=0}^{T-1} (η / (t + 1)^a)^{1 + ν} / (b δ^t)^{p - 1} ≤
  η^{1 + ν} δ^{p - 1} / (b^{p - 1} (δ^{p - 1} - 1))`. -/
theorem appendix_sum_eta_rpow_div_batch_le {η a ν p δ : ℝ} {b : ℕ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (h1ν : 0 ≤ 1 + ν) (hp : 1 < p) (hb : 1 ≤ b) (hδ : 1 < δ)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) / ((b : ℝ) * δ ^ t) ^ (p - 1) ≤
      η ^ (1 + ν) * δ ^ (p - 1) / ((b : ℝ) ^ (p - 1) * (δ ^ (p - 1) - 1)) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ
  have hR : 1 < δ ^ (p - 1) := Real.one_lt_rpow hδ (sub_pos.mpr hp)
  have hterm : ∀ t : ℕ,
      (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) / ((b : ℝ) * δ ^ t) ^ (p - 1) ≤
        (η ^ (1 + ν) / (b : ℝ) ^ (p - 1)) * ((δ ^ (p - 1)) ^ t)⁻¹ := fun t ↦ by
    have h1le : (1 : ℝ) ≤ (t : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg t)
    have hnum : (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) ≤ η ^ (1 + ν) :=
      Real.rpow_le_rpow (div_nonneg hη (by positivity))
        (div_le_self hη (Real.one_le_rpow h1le ha)) h1ν
    rw [batch_rpow_split hb_pos.le hδ_pos.le t, div_mul_eq_div_mul_one_div, one_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hb_pos.le _))
      (inv_nonneg.mpr (pow_nonneg (Real.rpow_nonneg hδ_pos.le _) t))
  calc ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) / ((b : ℝ) * δ ^ t) ^ (p - 1)
      ≤ ∑ t ∈ Finset.range T, (η ^ (1 + ν) / (b : ℝ) ^ (p - 1)) * ((δ ^ (p - 1)) ^ t)⁻¹ :=
          Finset.sum_le_sum fun t _ ↦ hterm t
    _ = (η ^ (1 + ν) / (b : ℝ) ^ (p - 1)) * ∑ t ∈ Finset.range T, ((δ ^ (p - 1)) ^ t)⁻¹ := by
          rw [← Finset.mul_sum]
    _ ≤ (η ^ (1 + ν) / (b : ℝ) ^ (p - 1)) * (δ ^ (p - 1) / (δ ^ (p - 1) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_geometric_inv_le hR T)
            (div_nonneg (Real.rpow_nonneg hη _) (Real.rpow_nonneg hb_pos.le _))
    _ = η ^ (1 + ν) * δ ^ (p - 1) / ((b : ℝ) ^ (p - 1) * (δ ^ (p - 1) - 1)) :=
          (mul_div_mul_comm _ _ _ _).symm

/-- Summability of `t ↦ (η / (t + 1)^a)^{1 + ν} / (b δ^t)^{p - 1}` for geometric batch sizes. -/
theorem appendix_summable_eta_rpow_div_batch {η a ν p δ : ℝ} {b : ℕ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (h1ν : 0 ≤ 1 + ν) (hp : 1 < p) (hb : 1 ≤ b) (hδ : 1 < δ) :
    Summable (fun t : ℕ ↦ (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) / ((b : ℝ) * δ ^ t) ^ (p - 1)) :=
  summable_of_sum_range_le
    (fun t ↦ div_nonneg (Real.rpow_nonneg (div_nonneg hη (by positivity)) _)
      (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg b) (pow_nonneg (zero_lt_one.trans hδ).le t))
        _))
    (appendix_sum_eta_rpow_div_batch_le hη ha h1ν hp hb hδ)

/-- Repaired geometric batch-size upper bound for Muon without momentum: for `0 ≤ η`, `0 ≤ a`,
`1 < p`, `1 ≤ b`, and `1 < δ`,
`∑_{t=0}^{T-1} (η / (t + 1)^a) / (b δ^t)^{(p - 1) / p} ≤
  η δ^{(p - 1) / p} / (b^{(p - 1) / p} (δ^{(p - 1) / p} - 1))`. -/
theorem appendix_sum_eta_div_batch_rpow_le {η a p δ : ℝ} {b : ℕ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hp : 1 < p) (hb : 1 ≤ b) (hδ : 1 < δ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) / ((b : ℝ) * δ ^ t) ^ ((p - 1) / p) ≤
      η * δ ^ ((p - 1) / p) / ((b : ℝ) ^ ((p - 1) / p) * (δ ^ ((p - 1) / p) - 1)) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ
  have hR : 1 < δ ^ ((p - 1) / p) :=
    Real.one_lt_rpow hδ (div_pos (sub_pos.mpr hp) (zero_lt_one.trans hp))
  have hterm : ∀ t : ℕ,
      (η / (t + 1 : ℝ) ^ a) / ((b : ℝ) * δ ^ t) ^ ((p - 1) / p) ≤
        (η / (b : ℝ) ^ ((p - 1) / p)) * ((δ ^ ((p - 1) / p)) ^ t)⁻¹ := fun t ↦ by
    have h1le : (1 : ℝ) ≤ (t : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg t)
    have heta_le : η / (t + 1 : ℝ) ^ a ≤ η :=
      div_le_self hη (Real.one_le_rpow h1le ha)
    rw [batch_rpow_split hb_pos.le hδ_pos.le t, div_mul_eq_div_mul_one_div, one_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right heta_le (Real.rpow_nonneg hb_pos.le _))
      (inv_nonneg.mpr (pow_nonneg (Real.rpow_nonneg hδ_pos.le _) t))
  calc ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) / ((b : ℝ) * δ ^ t) ^ ((p - 1) / p)
      ≤ ∑ t ∈ Finset.range T, (η / (b : ℝ) ^ ((p - 1) / p)) * ((δ ^ ((p - 1) / p)) ^ t)⁻¹ :=
          Finset.sum_le_sum fun t _ ↦ hterm t
    _ = (η / (b : ℝ) ^ ((p - 1) / p)) * ∑ t ∈ Finset.range T, ((δ ^ ((p - 1) / p)) ^ t)⁻¹ := by
          rw [← Finset.mul_sum]
    _ ≤ (η / (b : ℝ) ^ ((p - 1) / p)) * (δ ^ ((p - 1) / p) / (δ ^ ((p - 1) / p) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_geometric_inv_le hR T)
            (div_nonneg hη (Real.rpow_nonneg hb_pos.le _))
    _ = η * δ ^ ((p - 1) / p) / ((b : ℝ) ^ ((p - 1) / p) * (δ ^ ((p - 1) / p) - 1)) :=
          (mul_div_mul_comm _ _ _ _).symm

/-- Summability of `t ↦ (η / (t + 1)^a) / (b δ^t)^{(p - 1) / p}` for geometric batch sizes. -/
theorem appendix_summable_eta_div_batch_rpow {η a p δ : ℝ} {b : ℕ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hp : 1 < p) (hb : 1 ≤ b) (hδ : 1 < δ) :
    Summable (fun t : ℕ ↦ (η / (t + 1 : ℝ) ^ a) / ((b : ℝ) * δ ^ t) ^ ((p - 1) / p)) :=
  summable_of_sum_range_le
    (fun t ↦ div_nonneg (div_nonneg hη (by positivity))
      (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg b) (pow_nonneg (zero_lt_one.trans hδ).le t))
        _))
    (appendix_sum_eta_div_batch_rpow_le hη ha hp hb hδ)

/-- Joint verification of all three series conditions in `\eqref{sgd_condition}` for polynomial
step sizes `η_t = η / (t + 1)^a` (`a ≤ 1`, `1 < (1 + ν) * a`) and geometric batch sizes
`b_t = b * δ^t` (`b ≥ 1`, `δ > 1`). -/
theorem appendix_sgd_series_conditions {η a ν p δ : ℝ} {b : ℕ}
    (hη : 0 < η) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hν : 0 ≤ ν) (hc : 1 < (1 + ν) * a)
    (hp : 1 < p) (hb : 1 ≤ b) (hδ : 1 < δ) :
    ¬ Summable (fun t : ℕ ↦ η / (t + 1 : ℝ) ^ a) ∧
    Summable (fun t : ℕ ↦ (η / (t + 1 : ℝ) ^ a) ^ (1 + ν)) ∧
    Summable (fun t : ℕ ↦ (η / (t + 1 : ℝ) ^ a) ^ (1 + ν) / ((b : ℝ) * δ ^ t) ^ (p - 1)) :=
  ⟨appendix_not_summable_eta hη ha₁,
    appendix_summable_eta_rpow hη.le (by linarith) hc,
    appendix_summable_eta_rpow_div_batch hη.le ha₀ (by linarith) hp hb hδ⟩

/-- Joint verification of all three series conditions in `\eqref{muon_without_condition}` for
polynomial step sizes `η_t = η / (t + 1)^a` (`a ≤ 1`, `1 < (1 + ν) * a`) and geometric batch sizes
`b_t = b * δ^t` (`b ≥ 1`, `δ > 1`). -/
theorem appendix_muon_without_series_conditions {η a ν p δ : ℝ} {b : ℕ}
    (hη : 0 < η) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hν : 0 ≤ ν) (hc : 1 < (1 + ν) * a)
    (hp : 1 < p) (hb : 1 ≤ b) (hδ : 1 < δ) :
    ¬ Summable (fun t : ℕ ↦ η / (t + 1 : ℝ) ^ a) ∧
    Summable (fun t : ℕ ↦ (η / (t + 1 : ℝ) ^ a) ^ (1 + ν)) ∧
    Summable (fun t : ℕ ↦ (η / (t + 1 : ℝ) ^ a) / ((b : ℝ) * δ ^ t) ^ ((p - 1) / p)) :=
  ⟨appendix_not_summable_eta hη ha₁,
    appendix_summable_eta_rpow hη.le (by linarith) hc,
    appendix_summable_eta_div_batch_rpow hη.le ha₀ hp hb hδ⟩

end AppendixA1

/-! ### Momentum step-size and double-sum series bounds -/

section AppendixA2

private lemma convolution_sum_range_le {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ u, 0 ≤ g u)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range (t + 1), f i * g (t - i) ≤
      (∑ i ∈ Finset.range T, f i) * (∑ u ∈ Finset.range T, g u) := by
  classical
  have h1 : ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range (t + 1), f i * g (t - i) =
      ∑ p ∈ (Finset.range T).sigma (fun t ↦ Finset.range (t + 1)), f p.2 * g (p.1 - p.2) :=
    (Finset.sum_sigma (Finset.range T) (fun t ↦ Finset.range (t + 1))
      (fun p ↦ f p.2 * g (p.1 - p.2))).symm
  have h2 : (∑ i ∈ Finset.range T, f i) * (∑ u ∈ Finset.range T, g u) =
      ∑ q ∈ Finset.range T ×ˢ Finset.range T, f q.1 * g q.2 := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
  rw [h1, h2]
  let φ : Sigma (fun _ : ℕ ↦ ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 - p.2)
  have hmap : ∑ p ∈ (Finset.range T).sigma (fun t ↦ Finset.range (t + 1)), f p.2 * g (p.1 - p.2) =
      ∑ q ∈ ((Finset.range T).sigma (fun t ↦ Finset.range (t + 1))).image φ, f q.1 * g q.2 := by
    refine (Finset.sum_image (f := fun q : ℕ × ℕ ↦ f q.1 * g q.2) (g := φ)
      fun p₁ hp₁ p₂ hp₂ heq ↦ ?_).symm
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    cases p₁ with
    | mk t₁ i₁ =>
      cases p₂ with
      | mk t₂ i₂ =>
        dsimp only at hp₁ hp₂
        dsimp only [φ] at heq
        have h2eq : i₁ = i₂ := congrArg Prod.fst heq
        have h1eq : t₁ - i₁ = t₂ - i₂ := congrArg Prod.snd heq
        have ht : t₁ = t₂ := by omega
        subst ht h2eq; rfl
  rw [hmap]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) fun _ _ _ ↦ mul_nonneg (hf _) (hg _)
  rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
  simp only [Finset.mem_sigma, Finset.mem_range] at hp
  simp only [Finset.mem_product, Finset.mem_range, φ]; omega

/-- Geometric upper bound `∑_{t=0}^{T-1} (η / (t + 1)^a) β^t ≤ η / (1 - β)` for `0 ≤ η`, `0 ≤ a`,
and `β ∈ [0, 1)`. -/
theorem appendix_sum_eta_mul_beta_le {η a β : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) * β ^ t ≤ η / (1 - β) := by
  calc ∑ t ∈ Finset.range T, (η / (t + 1 : ℝ) ^ a) * β ^ t
      ≤ ∑ t ∈ Finset.range T, η * β ^ t := Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_right
            (div_le_self hη (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg t)) ha))
            (pow_nonneg hβ₀ t)
    _ = η * ∑ t ∈ Finset.range T, β ^ t := (Finset.mul_sum _ _ _).symm
    _ ≤ η * (1 - β)⁻¹ := mul_le_mul_of_nonneg_left
          (by rw [← tsum_geometric_of_lt_one hβ₀ hβ₁]
              exact (summable_geometric_of_lt_one hβ₀ hβ₁).sum_le_tsum (Finset.range T)
                fun _ _ ↦ pow_nonneg hβ₀ _) hη
    _ = η / (1 - β) := (div_eq_mul_inv η (1 - β)).symm

/-- Summability of `t ↦ (η / (t + 1)^a) * β^t` for `0 ≤ η`, `0 ≤ a`, and `β ∈ [0, 1)`. -/
theorem appendix_summable_eta_mul_beta {η a β : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Summable (fun t : ℕ ↦ (η / (t + 1 : ℝ) ^ a) * β ^ t) :=
  summable_of_sum_range_le
    (fun t ↦ mul_nonneg (div_nonneg hη (by positivity)) (pow_nonneg hβ₀ t))
    (appendix_sum_eta_mul_beta_le hη ha hβ₀ hβ₁)

/-- Repaired double-sum upper bound for Muon with momentum: when `0 ≤ η`, `0 ≤ a`, `0 ≤ ν`,
`1 < (1 + ν) * a`, and `β ∈ [0, 1)`,
`∑_{t=0}^{T-1} (η / (t + 1)^a) ∑_{i=1}^t β^i (η / (t - i + 1)^a)^ν ≤
  (β / (1 - β)) * ((1 + ν) * a * η^{1 + ν} / ((1 + ν) * a - 1))`. -/
theorem appendix_double_sum_eta_beta_le {η a ν β : ℝ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hν : 0 ≤ ν) (hc : 1 < (1 + ν) * a)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (η / (t + 1 : ℝ) ^ a) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η / ((t - i : ℕ) + 1 : ℝ) ^ a) ^ ν) ≤
      (β / (1 - β)) * ((1 + ν) * a * η ^ (1 + ν) / ((1 + ν) * a - 1)) := by
  let f : ℕ → ℝ := fun i ↦ if i = 0 then 0 else β ^ i
  let g : ℕ → ℝ := fun u ↦ (η / (u + 1 : ℝ) ^ a) ^ (1 + ν)
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i ↦ by
    dsimp [f]
    split_ifs
    · exact le_rfl
    · exact pow_nonneg hβ₀ i
  have hg_nonneg : ∀ u, 0 ≤ g u := fun u ↦
    Real.rpow_nonneg (div_nonneg hη (by positivity)) (1 + ν)
  have hstep : ∀ t : ℕ,
      (η / (t + 1 : ℝ) ^ a) *
        (∑ i ∈ Finset.Icc 1 t, β ^ i * (η / ((t - i : ℕ) + 1 : ℝ) ^ a) ^ ν) ≤
        ∑ i ∈ Finset.range (t + 1), f i * g (t - i) := fun t ↦ by
    rw [Finset.mul_sum]
    have hIcc : ∑ i ∈ Finset.range (t + 1), f i * g (t - i) =
        ∑ i ∈ Finset.Icc 1 t, β ^ i * g (t - i) := by
      rw [Finset.sum_range_succ']
      simp only [f, ↓reduceIte, zero_mul, add_zero]
      have hbij : Finset.Icc 1 t = (Finset.range t).image (· + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ by omega⟩
      rw [hbij, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hIcc]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmono : η / (t + 1 : ℝ) ^ a ≤ η / ((t - i : ℕ) + 1 : ℝ) ^ a :=
      div_le_div_of_nonneg_left hη (by positivity)
        (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le t i) 1) ha)
    have hprod : (η / ((t - i : ℕ) + 1 : ℝ) ^ a) * (η / ((t - i : ℕ) + 1 : ℝ) ^ a) ^ ν =
        g (t - i) := by
      dsimp only [g]
      by_cases hη0 : η = 0
      · simp [hη0, Real.zero_rpow (show (1 : ℝ) + ν ≠ 0 by linarith)]
      · rw [Real.rpow_add (div_pos (lt_of_le_of_ne hη (Ne.symm hη0)) (by positivity)),
          Real.rpow_one]
    calc (η / (t + 1 : ℝ) ^ a) * (β ^ i * (η / ((t - i : ℕ) + 1 : ℝ) ^ a) ^ ν)
        = β ^ i * ((η / (t + 1 : ℝ) ^ a) * (η / ((t - i : ℕ) + 1 : ℝ) ^ a) ^ ν) := by ring
      _ ≤ β ^ i * ((η / ((t - i : ℕ) + 1 : ℝ) ^ a) * (η / ((t - i : ℕ) + 1 : ℝ) ^ a) ^ ν) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hmono
                (Real.rpow_nonneg (div_nonneg hη (by positivity)) ν))
              (pow_nonneg hβ₀ i)
      _ = β ^ i * g (t - i) := by rw [hprod]
  have hf_sum : ∑ i ∈ Finset.range T, f i ≤ β / (1 - β) := by
    cases T with
    | zero => simpa using div_nonneg hβ₀ (sub_pos.mpr hβ₁).le
    | succ K =>
      rw [Finset.sum_range_succ']
      simp only [f, ↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have hpull : ∑ k ∈ Finset.range K, β ^ (k + 1) = β * ∑ k ∈ Finset.range K, β ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_succ' β k
      rw [hpull, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hβ₀
      rw [← tsum_geometric_of_lt_one hβ₀ hβ₁]
      exact (summable_geometric_of_lt_one hβ₀ hβ₁).sum_le_tsum (Finset.range K)
        fun _ _ ↦ pow_nonneg hβ₀ _
  calc ∑ t ∈ Finset.range T,
        (η / (t + 1 : ℝ) ^ a) *
          (∑ i ∈ Finset.Icc 1 t, β ^ i * (η / ((t - i : ℕ) + 1 : ℝ) ^ a) ^ ν)
      ≤ ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range (t + 1), f i * g (t - i) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
    _ ≤ (∑ i ∈ Finset.range T, f i) * (∑ u ∈ Finset.range T, g u) :=
          convolution_sum_range_le hf_nonneg hg_nonneg T
    _ ≤ (β / (1 - β)) * (((1 + ν) * a * η ^ (1 + ν)) / ((1 + ν) * a - 1)) :=
          mul_le_mul hf_sum (appendix_sum_eta_rpow_le_of_one_lt hη (by linarith) hc T)
            (Finset.sum_nonneg fun u _ ↦ hg_nonneg u) (div_nonneg hβ₀ (sub_pos.mpr hβ₁).le)

/-- Summability of the momentum double-sum step-size term
`t ↦ (η / (t + 1)^a) ∑_{i=1}^t β^i (η / (t - i + 1)^a)^ν` when `1 < (1 + ν) * a` and
`β ∈ [0, 1)`. -/
theorem appendix_summable_double_sum_eta_beta {η a ν β : ℝ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hν : 0 ≤ ν) (hc : 1 < (1 + ν) * a)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Summable (fun t : ℕ ↦
      (η / (t + 1 : ℝ) ^ a) *
        (∑ i ∈ Finset.Icc 1 t, β ^ i * (η / ((t - i : ℕ) + 1 : ℝ) ^ a) ^ ν)) :=
  summable_of_sum_range_le
    (fun t ↦ mul_nonneg (div_nonneg hη (by positivity))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hβ₀ i)
        (Real.rpow_nonneg (div_nonneg hη (by positivity)) ν)))
    (appendix_double_sum_eta_beta_le hη ha hν hc hβ₀ hβ₁)

/-- Double-sum geometric batch-size upper bound for Muon with momentum: for `0 ≤ η`, `0 ≤ a`,
`1 < p`, `1 ≤ b`, `1 < δ`, and `β ∈ [0, 1)`,
`∑_{t=0}^{T-1} (η / (t + 1)^a) ∑_{i=0}^t β^i / (b δ^{t - i})^{(p - 1) / p} ≤
  η δ^{(p - 1) / p} / (b^{(p - 1) / p} (1 - β) (δ^{(p - 1) / p} - 1))`. -/
theorem appendix_double_sum_eta_beta_batch_le {η a p δ β : ℝ} {b : ℕ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hp : 1 < p) (hb : 1 ≤ b) (hδ : 1 < δ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (η / (t + 1 : ℝ) ^ a) *
          (∑ i ∈ Finset.range (t + 1), β ^ i / ((b : ℝ) * δ ^ (t - i)) ^ ((p - 1) / p)) ≤
      η * δ ^ ((p - 1) / p) /
        ((b : ℝ) ^ ((p - 1) / p) * (1 - β) * (δ ^ ((p - 1) / p) - 1)) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ
  have hR : 1 < δ ^ ((p - 1) / p) :=
    Real.one_lt_rpow hδ (div_pos (sub_pos.mpr hp) (zero_lt_one.trans hp))
  let f : ℕ → ℝ := fun i ↦ β ^ i
  let g : ℕ → ℝ := fun u ↦ ((δ ^ ((p - 1) / p)) ^ u)⁻¹
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i ↦ pow_nonneg hβ₀ i
  have hg_nonneg : ∀ u, 0 ≤ g u := fun u ↦
    inv_nonneg.mpr (pow_nonneg (Real.rpow_nonneg hδ_pos.le _) u)
  have hterm : ∀ t : ℕ,
      (η / (t + 1 : ℝ) ^ a) *
        (∑ i ∈ Finset.range (t + 1), β ^ i / ((b : ℝ) * δ ^ (t - i)) ^ ((p - 1) / p)) ≤
        (η / (b : ℝ) ^ ((p - 1) / p)) * ∑ i ∈ Finset.range (t + 1), f i * g (t - i) := fun t ↦ by
    have heta_le : η / (t + 1 : ℝ) ^ a ≤ η :=
      div_le_self hη (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg t)) ha)
    have hsum_eq :
        ∑ i ∈ Finset.range (t + 1), β ^ i / ((b : ℝ) * δ ^ (t - i)) ^ ((p - 1) / p) =
          ((b : ℝ) ^ ((p - 1) / p))⁻¹ * ∑ i ∈ Finset.range (t + 1), f i * g (t - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f, g]
      rw [batch_rpow_split hb_pos.le hδ_pos.le (t - i), div_eq_mul_inv, mul_inv]; ring
    rw [hsum_eq, ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right heta_le (Real.rpow_nonneg hb_pos.le _))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hf_nonneg i) (hg_nonneg (t - i)))
  have hf_sum : ∑ i ∈ Finset.range T, f i ≤ (1 - β)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hβ₀ hβ₁]
    exact (summable_geometric_of_lt_one hβ₀ hβ₁).sum_le_tsum (Finset.range T)
      fun _ _ ↦ pow_nonneg hβ₀ _
  calc ∑ t ∈ Finset.range T,
        (η / (t + 1 : ℝ) ^ a) *
          (∑ i ∈ Finset.range (t + 1), β ^ i / ((b : ℝ) * δ ^ (t - i)) ^ ((p - 1) / p))
      ≤ ∑ t ∈ Finset.range T,
          (η / (b : ℝ) ^ ((p - 1) / p)) * ∑ i ∈ Finset.range (t + 1), f i * g (t - i) :=
          Finset.sum_le_sum fun t _ ↦ hterm t
    _ = (η / (b : ℝ) ^ ((p - 1) / p)) *
          ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range (t + 1), f i * g (t - i) := by
          rw [← Finset.mul_sum]
    _ ≤ (η / (b : ℝ) ^ ((p - 1) / p)) *
          ((∑ i ∈ Finset.range T, f i) * (∑ u ∈ Finset.range T, g u)) :=
          mul_le_mul_of_nonneg_left (convolution_sum_range_le hf_nonneg hg_nonneg T)
            (div_nonneg hη (Real.rpow_nonneg hb_pos.le _))
    _ ≤ (η / (b : ℝ) ^ ((p - 1) / p)) *
          ((1 - β)⁻¹ * (δ ^ ((p - 1) / p) / (δ ^ ((p - 1) / p) - 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hf_sum (sum_geometric_inv_le hR T)
              (Finset.sum_nonneg fun u _ ↦ hg_nonneg u) (inv_nonneg.mpr (sub_pos.mpr hβ₁).le))
            (div_nonneg hη (Real.rpow_nonneg hb_pos.le _))
    _ = η * δ ^ ((p - 1) / p) /
          ((b : ℝ) ^ ((p - 1) / p) * (1 - β) * (δ ^ ((p - 1) / p) - 1)) := by
          rw [← one_div, ← mul_div_mul_comm, one_mul, ← mul_div_mul_comm, ← mul_assoc]

/-- Summability of the momentum double-sum batch-size term
`t ↦ (η / (t + 1)^a) ∑_{i=0}^t β^i / (b δ^{t - i})^{(p - 1) / p}`. -/
theorem appendix_summable_double_sum_eta_beta_batch {η a p δ β : ℝ} {b : ℕ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hp : 1 < p) (hb : 1 ≤ b) (hδ : 1 < δ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Summable (fun t : ℕ ↦
      (η / (t + 1 : ℝ) ^ a) *
        (∑ i ∈ Finset.range (t + 1), β ^ i / ((b : ℝ) * δ ^ (t - i)) ^ ((p - 1) / p))) :=
  summable_of_sum_range_le
    (fun t ↦ mul_nonneg (div_nonneg hη (by positivity))
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg hβ₀ i)
        (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg b)
          (pow_nonneg (zero_lt_one.trans hδ).le (t - i))) _)))
    (appendix_double_sum_eta_beta_batch_le hη ha hp hb hδ hβ₀ hβ₁)

/-- Joint verification of all five series conditions in `\eqref{muon_condition}` for polynomial
step sizes `η_t = η / (t + 1)^a` (`a ∈ (0, 1]`, `1 < (1 + ν) * a`) and geometric batch sizes
`b_t = b * δ^t` (`b ≥ 1`, `δ > 1`), with `β ∈ [0, 1)`. -/
theorem appendix_muon_series_conditions {η a ν p δ β : ℝ} {b : ℕ}
    (hη : 0 < η) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hν : 0 ≤ ν) (hc : 1 < (1 + ν) * a)
    (hp : 1 < p) (hb : 1 ≤ b) (hδ : 1 < δ) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ¬ Summable (fun t : ℕ ↦ η / (t + 1 : ℝ) ^ a) ∧
    Summable (fun t : ℕ ↦ (η / (t + 1 : ℝ) ^ a) ^ (1 + ν)) ∧
    Summable (fun t : ℕ ↦ (η / (t + 1 : ℝ) ^ a) * β ^ t) ∧
    Summable (fun t : ℕ ↦
      (η / (t + 1 : ℝ) ^ a) *
        (∑ i ∈ Finset.Icc 1 t, β ^ i * (η / ((t - i : ℕ) + 1 : ℝ) ^ a) ^ ν)) ∧
    Summable (fun t : ℕ ↦
      (η / (t + 1 : ℝ) ^ a) *
        (∑ i ∈ Finset.range (t + 1), β ^ i / ((b : ℝ) * δ ^ (t - i)) ^ ((p - 1) / p))) :=
  ⟨appendix_not_summable_eta hη ha₁,
    appendix_summable_eta_rpow hη.le (by linarith) hc,
    appendix_summable_eta_mul_beta hη.le ha₀ hβ₀ hβ₁,
    appendix_summable_double_sum_eta_beta hη.le ha₀ hν hc hβ₀ hβ₁,
    appendix_summable_double_sum_eta_beta_batch hη.le ha₀ hp hb hδ hβ₀ hβ₁⟩

end AppendixA2

end Papers.arxiv_2603_15059

end
