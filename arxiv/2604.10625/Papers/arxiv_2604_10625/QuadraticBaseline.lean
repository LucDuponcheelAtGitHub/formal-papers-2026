module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "Symplectic Constraints in
   Quantum Reaction Dynamics: Squeezed-State Suppression and Candidate Width Scales",
   arXiv:2604.10625 (v1), https://arxiv.org/abs/2604.10625. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2604_10625.SqueezedCovariance

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Quadratic Separable Saddle--Center Baseline and Squeezed Transmission Suppression

This module formalizes Sections 4.1 and 5 (quadratic baseline) of Stephen Wiggins,
"Symplectic Constraints in Quantum Reaction Dynamics: Squeezed-State Suppression and Candidate
Width Scales" (`arXiv:2604.10625v2`).

## Main declarations

* `Papers.arxiv_2604_10625.bathEnergyLevel`: harmonic bath eigenvalues `ħ * ω₂ * (n + 1 / 2)`.
* `Papers.arxiv_2604_10625.kembleFactor`: one-dimensional inverted-oscillator Kemble
  transmission factor `(1 + exp (-(2π / (ħ * λ)) * ΔE))⁻¹`, with positivity, strict
  monotonicity, and exponential tail bounds.
* `Papers.arxiv_2604_10625.squeezedNumberProb`: squeezed-vacuum photon-number distribution
  `P_{2m}(s)` (vanishing on odd modes), proved to sum to `1` and to have exact mean bath energy
  `ω₂ * expectedBathAction ħ s`.
* `Papers.arxiv_2604_10625.quadTransmission`: exact separable quadratic transmission baseline
  `T_quad(E, s) = ∑' n, P_n(s) * T_K(E - E_n)`, proved to lie in `(0, 1)`, strictly decrease in
  `|s|`, and converge to `0` as `s → ∞`.
* `Papers.arxiv_2604_10625.relSuppression`,
  `Papers.arxiv_2604_10625.relSuppressionQuad`: relative squeeze suppression metric
  `S(E, s) = T(E, s) / T(E, 0)` and its quadratic specialization.

## Source correspondence

Compiled source: `QM_symplectic_camel_Arxiv_resubmission.tex`
(`arXiv:2604.10625v2`):
* Sec. 4.1 (L410--L422): `bathEnergyLevel`, `kembleFactor`.
* `\label{eq:squeezed_number_distribution}` (L426--L432): `squeezedNumberProb`,
  `squeezedNumberProb_even`, `squeezedNumberProb_odd`, `hasSum_squeezedNumberProb`,
  `hasSum_bathEnergyLevel_mul_squeezedNumberProb`.
* `\label{eq:T_quad}` (L434--L444): `quadTransmission`, `quadTransmission_pos`,
  `quadTransmission_lt_one`, `quadTransmission_strictAntiOn`, `tendsto_quadTransmission_atTop`.
* `\label{eq:S_metric}` (L571--L583): `relSuppression`, `relSuppressionQuad`,
  `relSuppressionQuad_strictAntiOn`, `tendsto_relSuppressionQuad_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped Nat

namespace Papers.arxiv_2604_10625

/-! ### 1. Bath Energy Levels and Kemble Transmission Factor -/

section KembleAndLevels

/-- Harmonic bath energy eigenvalue `E_n = ħ * ω₂ * (n + 1 / 2)`. -/
def bathEnergyLevel (ħ ω₂ : ℝ) (n : ℕ) : ℝ := ħ * ω₂ * ((n : ℝ) + 1 / 2)

theorem bathEnergyLevel_def (ħ ω₂ : ℝ) (n : ℕ) :
    bathEnergyLevel ħ ω₂ n = ħ * ω₂ * ((n : ℝ) + 1 / 2) := by
  rw [bathEnergyLevel]

theorem bathEnergyLevel_strictMono {ħ ω₂ : ℝ} (hħ : 0 < ħ) (hω : 0 < ω₂) :
    StrictMono (bathEnergyLevel ħ ω₂) := by
  intro m n hmn
  rw [bathEnergyLevel_def, bathEnergyLevel_def]
  gcongr

/-- One-dimensional inverted-oscillator Kemble transmission factor
`(1 + exp (-(2π / (ħ * λ)) * ΔE))⁻¹`. -/
def kembleFactor (ħ lam ΔE : ℝ) : ℝ :=
  (1 + Real.exp (-(2 * Real.pi / (ħ * lam)) * ΔE))⁻¹

theorem kembleFactor_def (ħ lam ΔE : ℝ) :
    kembleFactor ħ lam ΔE = (1 + Real.exp (-(2 * Real.pi / (ħ * lam)) * ΔE))⁻¹ := by
  rw [kembleFactor]

theorem kembleFactor_pos (ħ lam ΔE : ℝ) : 0 < kembleFactor ħ lam ΔE := by
  rw [kembleFactor_def]
  positivity

theorem kembleFactor_lt_one (ħ lam ΔE : ℝ) : kembleFactor ħ lam ΔE < 1 := by
  rw [kembleFactor_def]
  have hexp : 0 < Real.exp (-(2 * Real.pi / (ħ * lam)) * ΔE) := Real.exp_pos _
  exact inv_lt_one_of_one_lt₀ (by linarith)

theorem kembleFactor_strictMono {ħ lam : ℝ} (hħ : 0 < ħ) (hlam : 0 < lam) :
    StrictMono (kembleFactor ħ lam) := by
  intro x y hxy
  rw [kembleFactor_def, kembleFactor_def]
  have hslope : 0 < 2 * Real.pi / (ħ * lam) := by positivity
  have hlt : -(2 * Real.pi / (ħ * lam)) * y < -(2 * Real.pi / (ħ * lam)) * x := by
    nlinarith
  exact inv_strictAnti₀ (by positivity) (add_lt_add_right (Real.exp_lt_exp.mpr hlt) 1)

/-- Exponential upper bound `kembleFactor ħ lam ΔE ≤ exp ((2π / (ħ * λ)) * ΔE)`. -/
theorem kembleFactor_le_exp (ħ lam ΔE : ℝ) :
    kembleFactor ħ lam ΔE ≤ Real.exp ((2 * Real.pi / (ħ * lam)) * ΔE) := by
  rw [kembleFactor_def]
  have h1 : Real.exp (-(2 * Real.pi / (ħ * lam)) * ΔE) ≤
      1 + Real.exp (-(2 * Real.pi / (ħ * lam)) * ΔE) := by linarith
  have hinv := inv_anti₀ (Real.exp_pos _) h1
  rwa [← Real.exp_neg, neg_mul_eq_neg_mul, neg_neg] at hinv

/-- As the reactive energy `ΔE → -∞`, `kembleFactor ħ lam ΔE → 0` whenever `0 < ħ` and
`0 < lam`. -/
theorem tendsto_kembleFactor_atBot {ħ lam : ℝ} (hħ : 0 < ħ) (hlam : 0 < lam) :
    Tendsto (kembleFactor ħ lam) atBot (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun ΔE ↦ (kembleFactor_pos ħ lam ΔE).le) (kembleFactor_le_exp ħ lam)
  have hc : 0 < 2 * Real.pi / (ħ * lam) := by positivity
  have hmul : Tendsto (fun ΔE : ℝ ↦ (2 * Real.pi / (ħ * lam)) * ΔE) atBot atBot :=
    Tendsto.const_mul_atBot hc tendsto_id
  exact Real.tendsto_exp_atBot.comp hmul

end KembleAndLevels

/-! ### 2. Squeezed Vacuum Number Distribution -/

section SqueezedNumberDistribution

/-- Squeezed-vacuum Fock-number distribution: supported on even occupation numbers `n = 2m`,
where `P_{2m}(s) = (tanh s)^{2m} / cosh s * ((2m)! / (2^{2m} (m!)²))`. -/
def squeezedNumberProb (s : ℝ) (n : ℕ) : ℝ :=
  if Even n then (Real.tanh s) ^ n / Real.cosh s * Real.centralBinomHalf (n / 2) else 0

theorem squeezedNumberProb_def (s : ℝ) (n : ℕ) :
    squeezedNumberProb s n =
      if Even n then (Real.tanh s) ^ n / Real.cosh s * Real.centralBinomHalf (n / 2)
      else 0 := by
  rw [squeezedNumberProb]

private lemma centralBinomHalf_eq_factorial_div (m : ℕ) :
    Real.centralBinomHalf m = ((2 * m)! : ℝ) / (2 ^ (2 * m) * (m ! : ℝ) ^ 2) := by
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
  have hchoose : ((2 * m).choose m * m ! * m ! : ℕ) = (2 * m)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rwa [show 2 * m - m = m by omega] at h
  have hcast : ((2 * m).choose m : ℝ) * (m ! : ℝ) ^ 2 = ((2 * m)! : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hchoose
    push_cast at this
    nlinarith
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
  rw [h4, ← hcast]
  field_simp [hm_ne]

/-- Exact factorial form of `squeezedNumberProb s (2 * m)` on even occupation numbers. -/
theorem squeezedNumberProb_even (s : ℝ) (m : ℕ) :
    squeezedNumberProb s (2 * m) =
      (Real.tanh s) ^ (2 * m) / Real.cosh s *
        (((2 * m)! : ℝ) / (2 ^ (2 * m) * (m ! : ℝ) ^ 2)) := by
  rw [squeezedNumberProb_def, ite_eq_left_iff.mpr (fun h ↦ (h (even_two_mul m)).elim),
    Nat.mul_div_right m two_pos, centralBinomHalf_eq_factorial_div]

private lemma squeezedNumberProb_even_centralBinom (s : ℝ) (m : ℕ) :
    squeezedNumberProb s (2 * m) =
      (Real.tanh s) ^ (2 * m) / Real.cosh s * Real.centralBinomHalf m := by
  rw [squeezedNumberProb_def, ite_eq_left_iff.mpr (fun h ↦ (h (even_two_mul m)).elim),
    Nat.mul_div_right m two_pos]

/-- Odd occupation probabilities vanish identically for the squeezed vacuum. -/
@[simp]
theorem squeezedNumberProb_odd (s : ℝ) (m : ℕ) : squeezedNumberProb s (2 * m + 1) = 0 := by
  rw [squeezedNumberProb_def,
    ite_eq_right_iff.mpr (fun h ↦ (Nat.not_even_two_mul_add_one m h).elim)]

theorem squeezedNumberProb_neg (s : ℝ) (n : ℕ) :
    squeezedNumberProb (-s) n = squeezedNumberProb s n := by
  rw [squeezedNumberProb_def, squeezedNumberProb_def]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [Real.tanh_neg, Real.cosh_neg, ← two_mul, pow_mul, neg_sq, ← pow_mul]
  · rfl

@[simp]
theorem squeezedNumberProb_zero (n : ℕ) :
    squeezedNumberProb 0 n = if n = 0 then 1 else 0 := by
  rw [squeezedNumberProb_def]
  cases n with
  | zero => simp
  | succ k =>
    by_cases hk : Even (k + 1)
    · simp [hk, Real.tanh_zero, zero_pow (Nat.succ_ne_zero k)]
    · simp [hk]

theorem squeezedNumberProb_nonneg (s : ℝ) (n : ℕ) : 0 ≤ squeezedNumberProb s n := by
  rw [squeezedNumberProb_def]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    have hpow : 0 ≤ (Real.tanh s) ^ (m + m) := by
      rw [← two_mul, pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    have hcosh : 0 < Real.cosh s := Real.cosh_pos s
    have hcb := (Real.centralBinomHalf_pos ((m + m) / 2)).le
    exact mul_nonneg (div_nonneg hpow hcosh.le) hcb
  · exact le_rfl

theorem squeezedNumberProb_even_pos {s : ℝ} (hs : s ≠ 0) (m : ℕ) :
    0 < squeezedNumberProb s (2 * m) := by
  rw [squeezedNumberProb_even_centralBinom]
  have ht : Real.tanh s ≠ 0 := by
    intro h
    have h0 : Real.tanh 0 = 0 := Real.tanh_zero
    exact hs (Real.tanh_strictMono.injective (h.trans h0.symm))
  have hpow : 0 < (Real.tanh s) ^ (2 * m) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero ht) m
  have hcosh : 0 < Real.cosh s := Real.cosh_pos s
  have hcb := Real.centralBinomHalf_pos m
  positivity

private lemma one_sub_tanh_sq (s : ℝ) : 1 - (Real.tanh s) ^ 2 = (Real.cosh s)⁻¹ ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (by positivity : Real.cosh s ^ 2 ≠ 0),
    Real.cosh_sq_sub_sinh_sq, inv_pow, one_div]

private lemma one_sub_tanh_sq_rpow_neg_half (s : ℝ) :
    (1 - (Real.tanh s) ^ 2) ^ (-1 / 2 : ℝ) = Real.cosh s := by
  rw [one_sub_tanh_sq, inv_pow, ← Real.rpow_natCast (Real.cosh s),
    ← Real.rpow_neg (Real.cosh_pos s).le, ← Real.rpow_mul (Real.cosh_pos s).le]
  norm_num

private lemma hasSum_squeezedNumberProb_even (s : ℝ) :
    HasSum (fun m : ℕ ↦ squeezedNumberProb s (2 * m)) 1 := by
  have hr : |(Real.tanh s) ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _), sq_lt_one_iff_abs_lt_one]
    exact Real.abs_tanh_lt_one s
  have hsum := (Real.hasSum_centralBinomHalf_mul_pow hr).div_const (Real.cosh s)
  rw [one_sub_tanh_sq_rpow_neg_half, div_self (Real.cosh_pos s).ne'] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [squeezedNumberProb_even_centralBinom, pow_mul]
  ring

/-- Probability normalization: the squeezed-vacuum Fock distribution sums to `1`. -/
theorem hasSum_squeezedNumberProb (s : ℝ) : HasSum (squeezedNumberProb s) 1 := by
  have hodd : HasSum (fun m : ℕ ↦ squeezedNumberProb s (2 * m + 1)) 0 := by
    simp [squeezedNumberProb_odd]
  simpa using (hasSum_squeezedNumberProb_even s).even_add_odd hodd

theorem summable_squeezedNumberProb (s : ℝ) : Summable (squeezedNumberProb s) :=
  (hasSum_squeezedNumberProb s).summable

theorem tsum_squeezedNumberProb (s : ℝ) : ∑' n : ℕ, squeezedNumberProb s n = 1 :=
  (hasSum_squeezedNumberProb s).tsum_eq

private lemma hasSum_nat_mul_centralBinomHalf_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun m : ℕ ↦ (m : ℝ) * Real.centralBinomHalf m * r ^ m)
      (r / (2 * (1 - r)) * (1 - r) ^ (-1 / 2 : ℝ)) := by
  have hnorm : Summable (fun m : ℕ ↦ (m : ℝ) ^ 1 * |r| ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa [Real.norm_eq_abs, abs_abs] using hr)
  have hsum_D : Summable (fun m : ℕ ↦ (m : ℝ) * Real.centralBinomHalf m * r ^ m) := by
    refine hnorm.of_norm_bounded fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast,
      Real.abs_centralBinomHalf, pow_one]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg m) (Real.centralBinomHalf_le_one m))
      (pow_nonneg (abs_nonneg r) m)
  set D := ∑' m : ℕ, (m : ℝ) * Real.centralBinomHalf m * r ^ m
  have hD : HasSum (fun m : ℕ ↦ (m : ℝ) * Real.centralBinomHalf m * r ^ m) D :=
    hsum_D.hasSum
  have hD_shift :
      HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.centralBinomHalf (m + 1) * r ^ (m + 1))
        D := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hD
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at h0
    exact h0.congr_fun fun m ↦ by rw [add_comm m 1]
  have hS := Real.hasSum_centralBinomHalf_mul_pow hr
  set S := (1 - r) ^ (-1 / 2 : ℝ)
  have h_id : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℝ) * Real.centralBinomHalf (m + 1) * r ^ (m + 1) =
        r * ((m : ℝ) * Real.centralBinomHalf m * r ^ m) +
          (r / 2) * (Real.centralBinomHalf m * r ^ m) := fun m ↦ by
    have hrec := Real.two_mul_succ_mul_centralBinomHalf_succ m
    have hrec' : ((m + 1 : ℕ) : ℝ) * Real.centralBinomHalf (m + 1) =
        (m : ℝ) * Real.centralBinomHalf m + Real.centralBinomHalf m / 2 := by
      push_cast at hrec ⊢
      linarith
    rw [pow_succ', hrec']
    ring
  have h_rhs0 :
      HasSum (fun m : ℕ ↦
        r * ((m : ℝ) * Real.centralBinomHalf m * r ^ m) +
          (r / 2) * (Real.centralBinomHalf m * r ^ m)) (r * D + (r / 2) * S) :=
    (hD.mul_left r).add (hS.mul_left (r / 2))
  have hD_rhs :
      HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.centralBinomHalf (m + 1) * r ^ (m + 1))
        (r * D + (r / 2) * S) :=
    h_rhs0.congr_fun fun m ↦ h_id m
  have h_eq : D = r * D + (r / 2) * S := hD_shift.unique hD_rhs
  have h1r : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  have h21 : 2 * (1 - r) ≠ 0 := mul_ne_zero two_ne_zero h1r
  have hD_val : D = r / (2 * (1 - r)) * S := by
    have hmul : (1 - r) * D = (r / 2) * S := by linarith
    calc
      D = ((1 - r) * D) / (1 - r) := by field_simp [h1r]
      _ = (r / 2 * S) / (1 - r) := by rw [hmul]
      _ = r / (2 * (1 - r)) * S := by field_simp [h1r, h21]
  rw [← hD_val]
  exact hD

/-- Exact expected bath energy consistency: the Fock-basis expectation `∑' n, E_n * P_n(s)`
matches the Wigner phase-space expectation
`ω₂ * expectedBathAction ħ s = (ħ * ω₂ / 2) * cosh (2s)`. -/
theorem hasSum_bathEnergyLevel_mul_squeezedNumberProb {ħ : ℝ} (hħ : 0 ≤ ħ) (ω₂ s : ℝ) :
    HasSum (fun n : ℕ ↦ bathEnergyLevel ħ ω₂ n * squeezedNumberProb s n)
      (ω₂ * expectedBathAction ħ s) := by
  have hr : |(Real.tanh s) ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _), sq_lt_one_iff_abs_lt_one]
    exact Real.abs_tanh_lt_one s
  have h_m := (hasSum_nat_mul_centralBinomHalf_mul_pow hr).div_const (Real.cosh s)
  rw [one_sub_tanh_sq_rpow_neg_half, one_sub_tanh_sq] at h_m
  have hcosh_ne : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have h_m_val :
      (Real.tanh s) ^ 2 / (2 * (Real.cosh s)⁻¹ ^ 2) * Real.cosh s / Real.cosh s =
        Real.sinh s ^ 2 / 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh_ne]
  rw [h_m_val] at h_m
  have h_even :
      HasSum (fun m : ℕ ↦ bathEnergyLevel ħ ω₂ (2 * m) * squeezedNumberProb s (2 * m))
        (ω₂ * expectedBathAction ħ s) := by
    have h2m := (h_m.mul_left 2).add ((hasSum_squeezedNumberProb_even s).mul_left (1 / 2 : ℝ))
    have hcomb := h2m.mul_left (ħ * ω₂)
    have hrhs : ħ * ω₂ * (2 * (Real.sinh s ^ 2 / 2) + 1 / 2 * 1) =
        ω₂ * expectedBathAction ħ s := by
      rw [expectedBathAction_eq hħ s]
      have hcosh2 : Real.cosh (2 * s) = 2 * Real.sinh s ^ 2 + 1 := by
        have h1 := Real.cosh_two_mul s
        have h2 := Real.cosh_sq_sub_sinh_sq s
        linarith
      rw [hcosh2]
      ring
    rw [hrhs] at hcomb
    refine hcomb.congr_fun fun m ↦ ?_
    rw [bathEnergyLevel_def, squeezedNumberProb_even_centralBinom, pow_mul]
    push_cast
    ring
  have h_odd :
      HasSum (fun m : ℕ ↦ bathEnergyLevel ħ ω₂ (2 * m + 1) * squeezedNumberProb s (2 * m + 1))
        0 := by
    simp only [squeezedNumberProb_odd, mul_zero, hasSum_zero]
  rw [← add_zero (ω₂ * expectedBathAction ħ s)]
  exact HasSum.even_add_odd
    (f := fun n : ℕ ↦ bathEnergyLevel ħ ω₂ n * squeezedNumberProb s n) h_even h_odd

theorem tsum_bathEnergyLevel_mul_squeezedNumberProb {ħ : ℝ} (hħ : 0 ≤ ħ) (ω₂ s : ℝ) :
    ∑' n : ℕ, bathEnergyLevel ħ ω₂ n * squeezedNumberProb s n =
      ω₂ * expectedBathAction ħ s :=
  (hasSum_bathEnergyLevel_mul_squeezedNumberProb hħ ω₂ s).tsum_eq

end SqueezedNumberDistribution

/-! ### 3. Quadratic Separable Transmission Baseline and Suppression -/

section QuadraticBaselineTransmission

/-- Quadratic separable transmission baseline
`T_quad(E, s) = ∑' n, P_n(s) * T_K(E - E_n)`. -/
def quadTransmission (E ħ lam ω₂ s : ℝ) : ℝ :=
  ∑' n : ℕ, squeezedNumberProb s n * kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ n)

theorem quadTransmission_def (E ħ lam ω₂ s : ℝ) :
    quadTransmission E ħ lam ω₂ s =
      ∑' n : ℕ, squeezedNumberProb s n * kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ n) := by
  rw [quadTransmission]

theorem summable_quadTransmission (E ħ lam ω₂ s : ℝ) :
    Summable (fun n : ℕ ↦
      squeezedNumberProb s n * kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ n)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (summable_squeezedNumberProb s)
  · exact mul_nonneg (squeezedNumberProb_nonneg s n) (kembleFactor_pos _ _ _).le
  · exact mul_le_of_le_one_right (squeezedNumberProb_nonneg s n)
      (kembleFactor_lt_one _ _ _).le

theorem quadTransmission_pos (E ħ lam ω₂ s : ℝ) : 0 < quadTransmission E ħ lam ω₂ s := by
  rw [quadTransmission_def]
  have hp : 0 < squeezedNumberProb s 0 := by
    rw [show (0 : ℕ) = 2 * 0 by rfl, squeezedNumberProb_even_centralBinom, Nat.mul_zero,
      pow_zero, Real.centralBinomHalf_zero, mul_one, one_div]
    exact inv_pos.mpr (Real.cosh_pos s)
  have h0 : 0 < squeezedNumberProb s 0 * kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ 0) :=
    mul_pos hp (kembleFactor_pos _ _ _)
  have hg := summable_quadTransmission E ħ lam ω₂ s
  have hlt := hg.tsum_lt_tsum_of_nonneg (i := 0) (f := fun _ ↦ 0)
    (fun _ ↦ le_rfl)
    (fun n ↦ mul_nonneg (squeezedNumberProb_nonneg s n)
      (kembleFactor_pos ħ lam (E - bathEnergyLevel ħ ω₂ n)).le)
    h0
  rwa [tsum_zero] at hlt

theorem quadTransmission_lt_one (E ħ lam ω₂ s : ℝ) : quadTransmission E ħ lam ω₂ s < 1 := by
  rw [quadTransmission_def, ← tsum_squeezedNumberProb s]
  have hp0 : 0 < squeezedNumberProb s 0 := by
    rw [show (0 : ℕ) = 2 * 0 by rfl, squeezedNumberProb_even_centralBinom, Nat.mul_zero,
      pow_zero, Real.centralBinomHalf_zero, mul_one, one_div]
    exact inv_pos.mpr (Real.cosh_pos s)
  have hlt0 : squeezedNumberProb s 0 * kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ 0) <
      squeezedNumberProb s 0 :=
    mul_lt_of_lt_one_right hp0 (kembleFactor_lt_one _ _ _)
  exact (summable_squeezedNumberProb s).tsum_lt_tsum_of_nonneg
    (fun n ↦ mul_nonneg (squeezedNumberProb_nonneg s n) (kembleFactor_pos _ _ _).le)
    (fun n ↦ mul_le_of_le_one_right (squeezedNumberProb_nonneg s n) (kembleFactor_lt_one _ _ _).le)
    hlt0

theorem quadTransmission_neg (E ħ lam ω₂ s : ℝ) :
    quadTransmission E ħ lam ω₂ (-s) = quadTransmission E ħ lam ω₂ s := by
  simp only [quadTransmission_def, squeezedNumberProb_neg]

@[simp]
theorem quadTransmission_zero (E ħ lam ω₂ : ℝ) :
    quadTransmission E ħ lam ω₂ 0 = kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ 0) := by
  rw [quadTransmission_def, tsum_eq_single 0]
  · simp [squeezedNumberProb_zero]
  · intro n hn
    simp [squeezedNumberProb_zero, hn]

private lemma hasSum_quadTransmission_even (E ħ lam ω₂ s : ℝ) :
    HasSum (fun m : ℕ ↦
      squeezedNumberProb s (2 * m) * kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * m)))
      (quadTransmission E ħ lam ω₂ s) := by
  have hfull := (summable_quadTransmission E ħ lam ω₂ s).hasSum
  have heven : Summable (fun m : ℕ ↦
      squeezedNumberProb s (2 * m) * kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * m))) :=
    (summable_quadTransmission E ħ lam ω₂ s).comp_injective (fun a b h ↦ by omega)
  have hodd : HasSum (fun m : ℕ ↦
      squeezedNumberProb s (2 * m + 1) *
        kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * m + 1))) 0 := by
    simp [squeezedNumberProb_odd]
  have heq : ∑' m : ℕ, squeezedNumberProb s (2 * m) *
      kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * m)) =
      quadTransmission E ħ lam ω₂ s := by
    have huniq := (heven.hasSum.even_add_odd hodd).unique hfull
    rw [add_zero] at huniq
    rw [quadTransmission_def]
    exact huniq
  rw [← heq]
  exact heven.hasSum

/-- **Strict squeezed-state suppression in the quadratic baseline**: for `0 < ħ`, `0 < lam`,
`0 < ω₂`, `T_quad(E, s)` is strictly decreasing on `[0, ∞)`. -/
theorem quadTransmission_strictAntiOn {E ħ lam ω₂ : ℝ} (hħ : 0 < ħ) (hlam : 0 < lam)
    (hω : 0 < ω₂) :
    StrictAntiOn (fun s ↦ quadTransmission E ħ lam ω₂ s) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  dsimp only
  set f : ℕ → ℝ := fun m ↦ kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * m))
  have hf_anti : StrictAnti f := fun m n hmn ↦
    kembleFactor_strictMono hħ hlam
      (sub_lt_sub_left (bathEnergyLevel_strictMono hħ hω (Nat.mul_lt_mul_of_pos_left hmn two_pos))
        E)
  have hf_nonneg : ∀ m, 0 ≤ f m := fun m ↦ (kembleFactor_pos _ _ _).le
  have hs₂_pos : s₂ ≠ 0 := by linarith [Set.mem_Ici.mp hs₁]
  by_cases hs₁0 : s₁ = 0
  · subst hs₁0
    rw [quadTransmission_zero]
    have hsum1 := (hasSum_squeezedNumberProb_even s₂).mul_right (f 0)
    rw [one_mul] at hsum1
    have hsum2 := hasSum_quadTransmission_even E ħ lam ω₂ s₂
    change _ < f 0
    rw [← hsum2.tsum_eq, ← hsum1.tsum_eq]
    exact hsum1.summable.tsum_lt_tsum_of_nonneg (i := 1)
      (fun m ↦ mul_nonneg (squeezedNumberProb_nonneg s₂ (2 * m)) (hf_nonneg m))
      (fun m ↦ mul_le_mul_of_nonneg_left (hf_anti.antitone (Nat.zero_le m))
        (squeezedNumberProb_nonneg s₂ (2 * m)))
      (mul_lt_mul_of_pos_left (hf_anti Nat.zero_lt_one) (squeezedNumberProb_even_pos hs₂_pos 1))
  · have hs₁_pos : 0 < s₁ := lt_of_le_of_ne (Set.mem_Ici.mp hs₁) (Ne.symm hs₁0)
    set r₁ := Real.tanh s₁ ^ 2
    set r₂ := Real.tanh s₂ ^ 2
    have hr₁_pos : 0 < r₁ := sq_pos_of_ne_zero (by
      intro h
      exact hs₁_pos.ne' (Real.tanh_strictMono.injective (h.trans Real.tanh_zero.symm)))
    have hr₁_lt : r₁ < r₂ := by
      have ht1_pos : 0 < Real.tanh s₁ := Real.tanh_zero ▸ Real.tanh_strictMono hs₁_pos
      have ht_lt : Real.tanh s₁ < Real.tanh s₂ := Real.tanh_strictMono hlt
      exact sq_lt_sq' (by linarith) ht_lt
    set q := r₂ / r₁
    have hq : 1 < q := (one_lt_div hr₁_pos).mpr hr₁_lt
    set c := Real.cosh s₁ / Real.cosh s₂
    have hc_pos : 0 < c := div_pos (Real.cosh_pos s₁) (Real.cosh_pos s₂)
    have hc_lt : c < 1 := (div_lt_one (Real.cosh_pos s₂)).mpr
      (Real.cosh_strictMonoOn hs₁ hs₂ hlt)
    have hratio : ∀ m : ℕ, squeezedNumberProb s₂ (2 * m) =
        c * q ^ m * squeezedNumberProb s₁ (2 * m) := fun m ↦ by
      rw [squeezedNumberProb_even_centralBinom, squeezedNumberProb_even_centralBinom,
        pow_mul, pow_mul]
      change (r₂ ^ m / Real.cosh s₂) * Real.centralBinomHalf m =
        (Real.cosh s₁ / Real.cosh s₂) * (r₂ / r₁) ^ m *
          ((r₁ ^ m / Real.cosh s₁) * Real.centralBinomHalf m)
      rw [div_pow]
      have hcosh1 : Real.cosh s₁ ≠ 0 := (Real.cosh_pos s₁).ne'
      have hcosh2 : Real.cosh s₂ ≠ 0 := (Real.cosh_pos s₂).ne'
      have hr1_pow : r₁ ^ m ≠ 0 := (pow_pos hr₁_pos m).ne'
      field_simp [hcosh1, hcosh2, hr1_pow]
    have hex : ∃ m : ℕ, 1 < c * q ^ m := by
      have htend : Tendsto (fun m : ℕ ↦ c * q ^ m) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop hc_pos
      obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp htend 2).exists
      exact ⟨m, by linarith⟩
    classical
    let M := Nat.find hex
    have hM_gt : 1 < c * q ^ M := Nat.find_spec hex
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
      rw [hM0, pow_zero, mul_one] at hM_gt
      linarith
    have hp1_pos : ∀ m, 0 < squeezedNumberProb s₁ (2 * m) :=
      fun m ↦ squeezedNumberProb_even_pos hs₁0 m
    let g : ℕ → ℝ := fun m ↦
      (squeezedNumberProb s₂ (2 * m) - squeezedNumberProb s₁ (2 * m)) * (f M - f m)
    have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m ↦ by
      rcases lt_or_ge m M with hm | hm
      · have hle1 : c * q ^ m ≤ 1 := not_lt.mp (Nat.find_min hex hm)
        have hple : squeezedNumberProb s₂ (2 * m) ≤ squeezedNumberProb s₁ (2 * m) := by
          rw [hratio]
          exact mul_le_of_le_one_left (hp1_pos m).le hle1
        have hfle : f M ≤ f m := (hf_anti hm).le
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hple) (sub_nonpos.mpr hfle)
      · have hqle : q ^ M ≤ q ^ m := pow_le_pow_right₀ hq.le hm
        have hge1 : 1 ≤ c * q ^ m := hM_gt.le.trans (mul_le_mul_of_nonneg_left hqle hc_pos.le)
        have hpge : squeezedNumberProb s₁ (2 * m) ≤ squeezedNumberProb s₂ (2 * m) := by
          rw [hratio]
          exact le_mul_of_one_le_left (hp1_pos m).le hge1
        have hfge : f m ≤ f M := hf_anti.antitone hm
        exact mul_nonneg (sub_nonneg.mpr hpge) (sub_nonneg.mpr hfge)
    have hg_zero : 0 < g 0 := by
      have hp0 : squeezedNumberProb s₂ (2 * 0) < squeezedNumberProb s₁ (2 * 0) := by
        rw [hratio 0, pow_zero, mul_one]
        exact mul_lt_of_lt_one_left (hp1_pos 0) hc_lt
      have hf0 : f M < f 0 := hf_anti hM_pos
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hp0) (sub_neg.mpr hf0)
    have hsp1 := (hasSum_squeezedNumberProb_even s₁).summable
    have hsp2 := (hasSum_squeezedNumberProb_even s₂).summable
    have hsf1 := (hasSum_quadTransmission_even E ħ lam ω₂ s₁).summable
    have hsf2 := (hasSum_quadTransmission_even E ħ lam ω₂ s₂).summable
    have hg_eq : g = fun m ↦
        (squeezedNumberProb s₂ (2 * m) * f M - squeezedNumberProb s₁ (2 * m) * f M) -
          (squeezedNumberProb s₂ (2 * m) * f m - squeezedNumberProb s₁ (2 * m) * f m) := by
      ext m; simp only [g]; ring
    have hsg : Summable g := by
      rw [hg_eq]
      exact ((hsp2.mul_right (f M)).sub (hsp1.mul_right (f M))).sub (hsf2.sub hsf1)
    have hpos_sum : 0 < ∑' m : ℕ, g m := by
      have hlt_tsum := hsg.tsum_lt_tsum_of_nonneg (fun _ ↦ le_rfl) (fun m ↦ hg_nonneg m) hg_zero
      rwa [tsum_zero] at hlt_tsum
    have hsum_g : ∑' m : ℕ, g m =
        (1 * f M - 1 * f M) -
          (quadTransmission E ħ lam ω₂ s₂ - quadTransmission E ħ lam ω₂ s₁) := by
      rw [hg_eq, Summable.tsum_sub ((hsp2.mul_right _).sub (hsp1.mul_right _)) (hsf2.sub hsf1),
        Summable.tsum_sub (hsp2.mul_right _) (hsp1.mul_right _),
        Summable.tsum_sub hsf2 hsf1, hsp2.tsum_mul_right, hsp1.tsum_mul_right,
        (hasSum_squeezedNumberProb_even s₂).tsum_eq,
        (hasSum_squeezedNumberProb_even s₁).tsum_eq,
        (hasSum_quadTransmission_even E ħ lam ω₂ s₂).tsum_eq,
        (hasSum_quadTransmission_even E ħ lam ω₂ s₁).tsum_eq]
    linarith

/-- As squeezing grows (`s → ∞`), the quadratic baseline transmission tends to `0`. -/
theorem tendsto_quadTransmission_atTop {E ħ lam ω₂ : ℝ} (hħ : 0 < ħ) (hlam : 0 < lam)
    (hω : 0 < ω₂) :
    Tendsto (fun s ↦ quadTransmission E ħ lam ω₂ s) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend_k : Tendsto (fun m : ℕ ↦ kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * m)))
      atTop (𝓝 0) := by
    have h_lvl : Tendsto (fun m : ℕ ↦ E - bathEnergyLevel ħ ω₂ (2 * m)) atTop atBot := by
      have h1 : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) + 1 / 2) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).congr
          (fun m ↦ by push_cast; ring)).atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun m : ℕ ↦ bathEnergyLevel ħ ω₂ (2 * m)) atTop atTop := by
        simpa [bathEnergyLevel_def] using h1.const_mul_atTop (mul_pos hħ hω)
      rw [Filter.tendsto_atTop_atBot]
      intro b
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp h2 (E - b)
      exact ⟨N, fun m hm ↦ by linarith [hN m hm]⟩
    exact (tendsto_kembleFactor_atBot hħ hlam).comp h_lvl
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend_k (ε / 2) (half_pos hε)
  have hM_lt : kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * M)) < ε / 2 := by
    have := hM M le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_pos (kembleFactor_pos _ _ _)] at this
  let C : ℝ := ∑ m ∈ Finset.range M, Real.centralBinomHalf m
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun m _ ↦ (Real.centralBinomHalf_pos m).le
  have htend_inv_cosh : Tendsto (fun s : ℝ ↦ C / Real.cosh s) atTop (𝓝 0) := by
    have hinv : Tendsto (fun s : ℝ ↦ (Real.cosh s)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atTop
    simpa [div_eq_mul_inv] using hinv.const_mul C
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp htend_inv_cosh (ε / 2) (half_pos hε)
  refine ⟨S, fun s hs ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (quadTransmission_pos _ _ _ _ _)]
  have hsum := hasSum_quadTransmission_even E ħ lam ω₂ s
  have htail_add := (hasSum_nat_add_iff' (f := fun m : ℕ ↦
    squeezedNumberProb s (2 * m) * kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * m))) M).mpr
    hsum
  have hsplit : quadTransmission E ħ lam ω₂ s =
      (∑ m ∈ Finset.range M, squeezedNumberProb s (2 * m) *
        kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * m))) +
      ∑' k : ℕ, squeezedNumberProb s (2 * (M + k)) *
        kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * (M + k))) := by
    have heq := htail_add.tsum_eq
    simp_rw [add_comm _ M] at heq
    linarith
  have hhead_le : ∑ m ∈ Finset.range M, squeezedNumberProb s (2 * m) *
      kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * m)) ≤ C / Real.cosh s := by
    calc
      ∑ m ∈ Finset.range M, squeezedNumberProb s (2 * m) *
          kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * m)) ≤
          ∑ m ∈ Finset.range M, squeezedNumberProb s (2 * m) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        exact mul_le_of_le_one_right (squeezedNumberProb_nonneg s _) (kembleFactor_lt_one _ _ _).le
      _ ≤ ∑ m ∈ Finset.range M, Real.centralBinomHalf m / Real.cosh s := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [squeezedNumberProb_even_centralBinom, div_mul_eq_mul_div, mul_comm, pow_mul]
        gcongr
        exact mul_le_of_le_one_right (Real.centralBinomHalf_pos m).le
          (pow_le_one₀ (sq_nonneg _)
            ((sq_le_one_iff_abs_le_one _).mpr (Real.abs_tanh_lt_one s).le))
      _ = C / Real.cosh s := by rw [← Finset.sum_div]
  have htail_le : ∑' k : ℕ, squeezedNumberProb s (2 * (M + k)) *
      kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * (M + k))) ≤ ε / 2 := by
    have hsp_tail : Summable (fun k : ℕ ↦ squeezedNumberProb s (2 * (M + k))) := by
      have h := (summable_nat_add_iff M).mpr (hasSum_squeezedNumberProb_even s).summable
      simp_rw [add_comm _ M] at h
      exact h
    have hterm_le : ∀ k : ℕ, squeezedNumberProb s (2 * (M + k)) *
        kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * (M + k))) ≤
        squeezedNumberProb s (2 * (M + k)) * (ε / 2) := fun k ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (squeezedNumberProb_nonneg s _)
      have hmono : kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * (M + k))) ≤
          kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * M)) := by
        refine (kembleFactor_strictMono hħ hlam).monotone ?_
        gcongr
        exact (bathEnergyLevel_strictMono hħ hω).monotone (by omega)
      exact hmono.trans hM_lt.le
    have hsum_even := (hasSum_quadTransmission_even E ħ lam ω₂ s).summable
    have hsum_k : Summable (fun k : ℕ ↦ squeezedNumberProb s (2 * (M + k)) *
        kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * (M + k)))) := by
      have h := (summable_nat_add_iff M).mpr hsum_even
      simp_rw [add_comm _ M] at h
      exact h
    calc
      ∑' k : ℕ, squeezedNumberProb s (2 * (M + k)) *
          kembleFactor ħ lam (E - bathEnergyLevel ħ ω₂ (2 * (M + k))) ≤
          ∑' k : ℕ, squeezedNumberProb s (2 * (M + k)) * (ε / 2) :=
        Summable.tsum_le_tsum hterm_le hsum_k (hsp_tail.mul_right (ε / 2))
      _ = (∑' k : ℕ, squeezedNumberProb s (2 * (M + k))) * (ε / 2) :=
        hsp_tail.tsum_mul_right (ε / 2)
      _ ≤ 1 * (ε / 2) := by
        gcongr
        calc
          ∑' k : ℕ, squeezedNumberProb s (2 * (M + k)) ≤
              ∑' m : ℕ, squeezedNumberProb s (2 * m) := by
            have := ((hasSum_nat_add_iff' (f := fun m : ℕ ↦ squeezedNumberProb s (2 * m)) M).mpr
              (hasSum_squeezedNumberProb_even s)).tsum_eq
            have h0le : 0 ≤ ∑ m ∈ Finset.range M, squeezedNumberProb s (2 * m) :=
              Finset.sum_nonneg fun m _ ↦ squeezedNumberProb_nonneg s _
            simp_rw [add_comm _ M] at this
            linarith [(hasSum_squeezedNumberProb_even s).tsum_eq]
          _ = 1 := (hasSum_squeezedNumberProb_even s).tsum_eq
      _ = ε / 2 := one_mul _
  have hS_lt : C / Real.cosh s < ε / 2 := by
    have := hS s hs
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC_nonneg (Real.cosh_pos s).le)] at this
  linarith

/-- General relative squeeze suppression metric `S(E, s) = T(E, s) / T(E, 0)`. -/
def relSuppression (T : ℝ → ℝ → ℝ) (E s : ℝ) : ℝ := T E s / T E 0

theorem relSuppression_def (T : ℝ → ℝ → ℝ) (E s : ℝ) :
    relSuppression T E s = T E s / T E 0 := by
  rw [relSuppression]

@[simp]
theorem relSuppression_zero (T : ℝ → ℝ → ℝ) {E : ℝ} (hT : T E 0 ≠ 0) :
    relSuppression T E 0 = 1 := by
  rw [relSuppression_def, div_self hT]

/-- Relative squeeze suppression metric for the separable quadratic model. -/
def relSuppressionQuad (E ħ lam ω₂ s : ℝ) : ℝ :=
  relSuppression (fun E' s' ↦ quadTransmission E' ħ lam ω₂ s') E s

theorem relSuppressionQuad_def (E ħ lam ω₂ s : ℝ) :
    relSuppressionQuad E ħ lam ω₂ s =
      quadTransmission E ħ lam ω₂ s / quadTransmission E ħ lam ω₂ 0 := by
  rw [relSuppressionQuad, relSuppression_def]

@[simp]
theorem relSuppressionQuad_zero (E ħ lam ω₂ : ℝ) :
    relSuppressionQuad E ħ lam ω₂ 0 = 1 := by
  rw [relSuppressionQuad_def, div_self (quadTransmission_pos _ _ _ _ _).ne']

theorem relSuppressionQuad_pos (E ħ lam ω₂ s : ℝ) :
    0 < relSuppressionQuad E ħ lam ω₂ s := by
  rw [relSuppressionQuad_def]
  exact div_pos (quadTransmission_pos _ _ _ _ _) (quadTransmission_pos _ _ _ _ _)

theorem relSuppressionQuad_neg (E ħ lam ω₂ s : ℝ) :
    relSuppressionQuad E ħ lam ω₂ (-s) = relSuppressionQuad E ħ lam ω₂ s := by
  rw [relSuppressionQuad_def, relSuppressionQuad_def, quadTransmission_neg]

theorem relSuppressionQuad_strictAntiOn {E ħ lam ω₂ : ℝ} (hħ : 0 < ħ) (hlam : 0 < lam)
    (hω : 0 < ω₂) :
    StrictAntiOn (fun s ↦ relSuppressionQuad E ħ lam ω₂ s) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  dsimp only
  rw [relSuppressionQuad_def, relSuppressionQuad_def]
  exact div_lt_div_of_pos_right (quadTransmission_strictAntiOn hħ hlam hω hs₁ hs₂ hlt)
    (quadTransmission_pos _ _ _ _ _)

theorem relSuppressionQuad_lt_one_of_ne_zero {E ħ lam ω₂ s : ℝ} (hħ : 0 < ħ) (hlam : 0 < lam)
    (hω : 0 < ω₂) (hs : s ≠ 0) :
    relSuppressionQuad E ħ lam ω₂ s < 1 := by
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · rw [← relSuppressionQuad_neg]
    calc
      relSuppressionQuad E ħ lam ω₂ (-s) < relSuppressionQuad E ħ lam ω₂ 0 :=
        relSuppressionQuad_strictAntiOn hħ hlam hω (Set.mem_Ici.mpr le_rfl)
          (Set.mem_Ici.mpr (by linarith)) (by linarith)
      _ = 1 := relSuppressionQuad_zero _ _ _ _
  · calc
      relSuppressionQuad E ħ lam ω₂ s < relSuppressionQuad E ħ lam ω₂ 0 :=
        relSuppressionQuad_strictAntiOn hħ hlam hω (Set.mem_Ici.mpr le_rfl)
          (Set.mem_Ici.mpr hgt.le) hgt
      _ = 1 := relSuppressionQuad_zero _ _ _ _

theorem tendsto_relSuppressionQuad_atTop {E ħ lam ω₂ : ℝ} (hħ : 0 < ħ) (hlam : 0 < lam)
    (hω : 0 < ω₂) :
    Tendsto (fun s ↦ relSuppressionQuad E ħ lam ω₂ s) atTop (𝓝 0) := by
  simp_rw [relSuppressionQuad_def]
  simpa using (tendsto_quadTransmission_atTop (E := E) hħ hlam hω).div_const
    (quadTransmission E ħ lam ω₂ 0)

end QuadraticBaselineTransmission

end Papers.arxiv_2604_10625
