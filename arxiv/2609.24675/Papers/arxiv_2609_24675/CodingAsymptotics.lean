module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_24675.ChannelModel
public import Papers.arxiv_2609_24675.SecondOrderConverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_24675.FourierKernel
import Papers.arxiv_2609_24675.HighFreqAndTheorem1
import Papers.arxiv_2609_24675.Proposition6Achievability
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Pulse Selection and Exact Second-Order Covert Coding Asymptotics

This module formalizes the pulse-count selection under the variational distance constraint, the
matching second-order covert achievability and secret-key scaling bounds (including keyless covert
communication when $D_Q < D_P$), and the exact second-order characterization of the optimal message
set size $\log M_{\mathbb{V}}^*(n, \epsilon, \delta)$ over binary-input discrete memoryless
channels under standard Lean axioms.

## Main declarations

* `ppmPulseCount`, `ppmPulseCount_def`: pulse count
  $\ell_n = \lfloor (2\Gamma / \sqrt{\chi_2(Q_1 \Vert Q_0)})\sqrt{n} - c_5 \rfloor$ with
  $\Gamma = Q^{-1}((1 - \delta) / 2)$.
* `ppm_pulse_selection_tv_le`: existence of $c_5 > 0$ and $n_0 \ge 2$ such that for all
  $n \ge n_0$, Euclidean block decomposition $m_n = \lfloor n / \ell_n \rfloor$ satisfies
  $\mathbb{V}(P_{Z,\mathrm{PPM}}^{n,\ell_n}, Q_0^{\otimes n}) \le \delta - n^{-1/2}$ together with
  $\Theta(\sqrt{n})$ sandwich and $O(1)$ offset bounds on $\ell_n$.
* `exists_covertCodeV_secondOrder`, `exists_covertCodeV_secondOrder_keyRate_tendsto`,
  `exists_keyless_covertCodeV_secondOrder`: deterministic
  $(M_n, K_n, n, \epsilon, \delta)_{\mathbb{V}}$ PPM covert codes achieving optimal second-order
  message rate with $O(n^{3/8}) = o(n^{1/2})$ secret-key overhead, and keyless $K_n = 1$ codes
  whenever $D_Q < D_P$.
* `maxMsgSizeV_lower_bound`, `theorem2_maxMsgSizeV_secondOrder`: matching second-order lower bound
  and exact $O(\log n)$ second-order asymptotics for $\log M_{\mathbb{V}}^*(n, \epsilon, \delta)$.
* `exists_bsc_theorem2_witness`: concrete joint non-vacuity instantiation on asymmetric binary
  symmetric channels $\mathrm{BSC}(1/10)$ and $\mathrm{BSC}(3/10)$ with $D_Q < D_P$.

## Source correspondence

`latex_0920.tex` (`arXiv:2609.24675v2`):
* Section II.D: `theorem2_maxMsgSizeV_secondOrder` (Theorem 2, Equation (1)) and
  `exists_covertCodeV_secondOrder`, `exists_covertCodeV_secondOrder_keyRate_tendsto`,
  `exists_keyless_covertCodeV_secondOrder` (Remark 2).
* Section IV.B: `ppmPulseCount`, `ppm_pulse_selection_tv_le`, `maxMsgSizeV_lower_bound`, and the
  combined achievability-converse proof of Theorem 2.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2609_24675

/-! ### 1. Pulse-count selection under variational distance -/

section PulseSelection

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- Pulse count $\ell_n = \lfloor (2 \Gamma / \sqrt{\chi_2(Q_1 \Vert Q_0)}) \sqrt{n} - c_5 \rfloor$
for pulse-position modulation under variational-distance covertness level $\delta$, where
$\Gamma = Q^{-1}((1 - \delta) / 2)$. -/
noncomputable def ppmPulseCount (C : BinaryCovertDMC Y Z) (δ c₅ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((2 * gaussianQInv ((1 - δ) / 2) / Real.sqrt C.chiSqWarden) * Real.sqrt (n : ℝ) - c₅)

/-- Definitional unfolding of `ppmPulseCount`. -/
theorem ppmPulseCount_def (C : BinaryCovertDMC Y Z) (δ c₅ : ℝ) (n : ℕ) :
    ppmPulseCount C δ c₅ n =
      Nat.floor
        ((2 * gaussianQInv ((1 - δ) / 2) / Real.sqrt C.chiSqWarden) * Real.sqrt (n : ℝ) - c₅) := by
  rfl

private lemma gaussianQ_sub_ge_at_right {Γ u : ℝ} (hu0 : 0 ≤ u) (huΓ : u < Γ) :
    gaussianPDFReal 0 1 Γ * (Γ - u) ≤ gaussianQ u - gaussianQ Γ := by
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope gaussianQ (fun x ↦ -gaussianPDFReal 0 1 x) huΓ
      continuous_gaussianQ.continuousOn (fun x _ ↦ hasDerivAt_gaussianQ x)
  have hdiff_pos : 0 < Γ - u := sub_pos.mpr huΓ
  have heq : gaussianQ u - gaussianQ Γ = gaussianPDFReal 0 1 ξ * (Γ - u) := by
    have h1 : gaussianQ Γ - gaussianQ u = -gaussianPDFReal 0 1 ξ * (Γ - u) := by
      rw [hslope, div_mul_cancel₀ _ hdiff_pos.ne']
    linarith
  have hφ_ge : gaussianPDFReal 0 1 Γ ≤ gaussianPDFReal 0 1 ξ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hξ_nn : 0 ≤ ξ := hu0.trans hξ.1.le
    nlinarith [hξ.2, hξ_nn]
  rw [heq]
  exact mul_le_mul_of_nonneg_right hφ_ge hdiff_pos.le

private lemma pulse_floor_geometry {α c₅ : ℝ} {n : ℕ}
    (hα : 0 < α) (hc₅ : 0 < c₅)
    (hsqn_c5 : 2 * (c₅ + 1) / α ≤ Real.sqrt (n : ℝ))
    (hsqn_m : 2 * α ≤ Real.sqrt (n : ℝ)) :
    let l_n := Nat.floor (α * Real.sqrt (n : ℝ) - c₅)
    let m_n := n / l_n
    0 < l_n ∧ 0 < m_n ∧ n - m_n * l_n < l_n ∧
      (α / 2) * Real.sqrt (n : ℝ) ≤ (l_n : ℝ) ∧
      (l_n : ℝ) ≤ α * Real.sqrt (n : ℝ) - c₅ ∧
      |(l_n : ℝ) - α * Real.sqrt (n : ℝ)| ≤ c₅ + 1 ∧
      (α ^ 2 / 4) ≤ (l_n : ℝ) / (m_n : ℝ) ∧
      (l_n : ℝ) / (m_n : ℝ) ≤ 4 * α ^ 2 := by
  intro l_n m_n
  have hmul_c5 : 2 * (c₅ + 1) ≤ α * Real.sqrt (n : ℝ) := by
    linarith [(div_le_iff₀ hα).mp hsqn_c5]
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := lt_of_lt_of_le (by positivity) hsqn_m
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    simp [hn0] at hsqn_pos
  have harg_ge : c₅ + 2 ≤ α * Real.sqrt (n : ℝ) - c₅ := by linarith
  have harg_nn : 0 ≤ α * Real.sqrt (n : ℝ) - c₅ := by linarith
  have hl_hi_c5 : (l_n : ℝ) ≤ α * Real.sqrt (n : ℝ) - c₅ := Nat.floor_le harg_nn
  have hl_gt_arg : α * Real.sqrt (n : ℝ) - c₅ - 1 < (l_n : ℝ) := by
    linarith [Nat.lt_floor_add_one (α * Real.sqrt (n : ℝ) - c₅)]
  have hl_lo : (α / 2) * Real.sqrt (n : ℝ) ≤ (l_n : ℝ) := by
    have hhalf : c₅ + 1 ≤ (α / 2) * Real.sqrt (n : ℝ) := by linarith
    linarith
  have hl_pos_real : (0 : ℝ) < (l_n : ℝ) := lt_of_lt_of_le (by positivity) hl_lo
  have hl_pos : 0 < l_n := Nat.cast_pos.mp hl_pos_real
  have hl_abs : |(l_n : ℝ) - α * Real.sqrt (n : ℝ)| ≤ c₅ + 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hrem : n - m_n * l_n < l_n := by
    have hdiv := Nat.div_add_mod' n l_n
    have hmod := Nat.mod_lt n hl_pos
    dsimp only [m_n]
    omega
  have hm_mul_le : (m_n : ℝ) * (l_n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n l_n
  have hn_lt_succ : (n : ℝ) < ((m_n : ℝ) + 1) * (l_n : ℝ) := by
    have hnat : n < (m_n + 1) * l_n := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact_mod_cast hnat
  have hm_hi : (m_n : ℝ) ≤ (2 / α) * Real.sqrt (n : ℝ) := by
    have h1 : (m_n : ℝ) ≤ (n : ℝ) / (l_n : ℝ) := (le_div_iff₀ hl_pos_real).mpr hm_mul_le
    have h2 : (n : ℝ) / (l_n : ℝ) ≤ (n : ℝ) / ((α / 2) * Real.sqrt (n : ℝ)) :=
      div_le_div_of_nonneg_left hn_pos_real.le (by positivity) hl_lo
    have h3 : (n : ℝ) / ((α / 2) * Real.sqrt (n : ℝ)) = (2 / α) * Real.sqrt (n : ℝ) := by
      rw [div_eq_iff (by positivity)]
      exact (calc
        (2 / α) * Real.sqrt (n : ℝ) * ((α / 2) * Real.sqrt (n : ℝ))
            = ((2 / α) * (α / 2)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 1 * (n : ℝ) := by
            rw [show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'],
              Real.mul_self_sqrt hn_pos_real.le]
        _ = (n : ℝ) := one_mul _).symm
    exact h1.trans (h2.trans_eq h3)
  have hm_lo : (1 / (2 * α)) * Real.sqrt (n : ℝ) ≤ (m_n : ℝ) := by
    have hl_hi : (l_n : ℝ) ≤ α * Real.sqrt (n : ℝ) := by linarith
    have h1 : (n : ℝ) < ((m_n : ℝ) + 1) * (α * Real.sqrt (n : ℝ)) :=
      hn_lt_succ.trans_le (mul_le_mul_of_nonneg_left hl_hi (by positivity))
    have h2 : Real.sqrt (n : ℝ) / α < (m_n : ℝ) + 1 := by
      rw [div_lt_iff₀ hα]
      have hmul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) <
          ((m_n : ℝ) + 1) * (α * Real.sqrt (n : ℝ)) := by
        rwa [Real.mul_self_sqrt hn_pos_real.le]
      exact lt_of_mul_lt_mul_right (by linarith) hsqn_pos.le
    have hquot_ge2 : 2 ≤ Real.sqrt (n : ℝ) / α := (le_div_iff₀ hα).mpr hsqn_m
    have hhalf_eq : (1 / (2 * α)) * Real.sqrt (n : ℝ) = (Real.sqrt (n : ℝ) / α) / 2 := by ring
    linarith
  have hm_pos_real : (0 : ℝ) < (m_n : ℝ) := lt_of_lt_of_le (by positivity) hm_lo
  have hm_pos : 0 < m_n := Nat.cast_pos.mp hm_pos_real
  have hratio_lo : α ^ 2 / 4 ≤ (l_n : ℝ) / (m_n : ℝ) := by
    calc
      α ^ 2 / 4 = ((α / 2) * Real.sqrt (n : ℝ)) / ((2 / α) * Real.sqrt (n : ℝ)) := by
        field_simp [hα.ne', hsqn_pos.ne']
        ring
      _ ≤ (l_n : ℝ) / (m_n : ℝ) := div_le_div₀ hl_pos_real.le hl_lo hm_pos_real hm_hi
  have hratio_hi : (l_n : ℝ) / (m_n : ℝ) ≤ 4 * α ^ 2 := by
    have hl_hi : (l_n : ℝ) ≤ α * Real.sqrt (n : ℝ) := by linarith
    have h2le4 : 2 * α ^ 2 ≤ 4 * α ^ 2 := by nlinarith
    refine (div_le_div₀ (by positivity) hl_hi (by positivity) hm_lo).trans ?_
    have heq : (α * Real.sqrt (n : ℝ)) / ((1 / (2 * α)) * Real.sqrt (n : ℝ)) = 2 * α ^ 2 := by
      field_simp [hα.ne', hsqn_pos.ne']
    linarith
  exact ⟨hl_pos, hm_pos, hrem, hl_lo, hl_hi_c5, hl_abs, hratio_lo, hratio_hi⟩

/-- Pulse selection under the variational distance constraint: for any binary-input covert DMC `C`
and `0 < δ < 1`, there exist `c₅ > 0` and `n₀ ≥ 2` such that for all `n ≥ n₀`, the pulse count
`l_n = ppmPulseCount C δ c₅ n` and block length `m_n = n / l_n` satisfy `0 < l_n`, `0 < m_n`,
`n - m_n * l_n < l_n`, the `Θ(√n)` sandwich and `c₅ + 1` offset bounds on `l_n`, and
`tvPMF (ppmWardenDist C n m_n l_n hm_n (Nat.div_mul_le_self n l_n)) (constProdPMF C.Q₀ n) ≤
δ - 1 / √n`. -/
theorem ppm_pulse_selection_tv_le (C : BinaryCovertDMC Y Z) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (c₅ : ℝ) (n₀ : ℕ), 0 < c₅ ∧ 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        let l_n := ppmPulseCount C δ c₅ n
        let m_n := n / l_n
        0 < l_n ∧ ∃ hm_n : 0 < m_n,
          n - m_n * l_n < l_n ∧
          (gaussianQInv ((1 - δ) / 2) / Real.sqrt C.chiSqWarden) * Real.sqrt (n : ℝ) ≤
            (l_n : ℝ) ∧
          (l_n : ℝ) ≤
            (2 * gaussianQInv ((1 - δ) / 2) / Real.sqrt C.chiSqWarden) * Real.sqrt (n : ℝ) ∧
          |(l_n : ℝ) -
              (2 * gaussianQInv ((1 - δ) / 2) / Real.sqrt C.chiSqWarden) * Real.sqrt (n : ℝ)| ≤
            c₅ + 1 ∧
          tvPMF (ppmWardenDist C n m_n l_n hm_n (Nat.div_mul_le_self n l_n))
              (constProdPMF C.Q₀ n) ≤
            δ - 1 / Real.sqrt (n : ℝ) := by
  let Γ : ℝ := gaussianQInv ((1 - δ) / 2)
  have hΓ_pos : 0 < Γ := gaussianQInv_pos_half_one_sub hδ0 hδ1
  have hΓ_mem : (1 - δ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hQ_Γ : 1 - 2 * gaussianQ Γ = δ := by
    rw [gaussianQ_gaussianQInv hΓ_mem]
    ring
  have hχ_pos : 0 < C.chiSqWarden := C.chiSqWarden_pos
  have hsqχ_pos : 0 < Real.sqrt C.chiSqWarden := Real.sqrt_pos.mpr hχ_pos
  let c₀ : ℝ := Γ ^ 2 / C.chiSqWarden
  let c₁ : ℝ := 16 * Γ ^ 2 / C.chiSqWarden
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀₁ : c₀ ≤ c₁ := by
    dsimp only [c₀, c₁]
    exact div_le_div_of_nonneg_right (by nlinarith) hχ_pos.le
  obtain ⟨c₄, hc₄_nn, hTV⟩ := theorem1_ppm_tv_approx_div C hc₀_pos hc₀₁
  let φ_Γ : ℝ := gaussianPDFReal 0 1 Γ
  have hφ_pos : 0 < φ_Γ := gaussianPDFReal_pos 0 1 Γ one_ne_zero
  let c₅ : ℝ := (c₄ + 2) / (Real.sqrt C.chiSqWarden * φ_Γ)
  have hc₅_pos : 0 < c₅ := by positivity
  let α : ℝ := 2 * Γ / Real.sqrt C.chiSqWarden
  have hα_pos : 0 < α := by positivity
  let R_min : ℝ := max (2 * (c₅ + 1) / α) (2 * α)
  let n₀ : ℕ := max 2 (Nat.ceil (R_min ^ 2))
  refine ⟨c₅, n₀, hc₅_pos, le_max_left 2 _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) ((le_max_left 2 _).trans hn))
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqn_ge : R_min ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn))
  have hsqn_c5 : 2 * (c₅ + 1) / α ≤ Real.sqrt (n : ℝ) := (le_max_left _ _).trans hsqn_ge
  have hsqn_m : 2 * α ≤ Real.sqrt (n : ℝ) := (le_max_right _ _).trans hsqn_ge
  obtain ⟨hl_pos, hm_pos, hrem, hl_lo_half, hl_hi_c5, hl_abs, hratio_lo, hratio_hi⟩ :=
    pulse_floor_geometry hα_pos hc₅_pos hsqn_c5 hsqn_m
  have hl_eq : ppmPulseCount C δ c₅ n = Nat.floor (α * Real.sqrt (n : ℝ) - c₅) :=
    ppmPulseCount_def C δ c₅ n
  rw [← hl_eq] at hl_pos hm_pos hrem hl_lo_half hl_hi_c5 hl_abs hratio_lo hratio_hi
  set l_n : ℕ := ppmPulseCount C δ c₅ n
  set m_n : ℕ := n / l_n
  have hl_lo : (Γ / Real.sqrt C.chiSqWarden) * Real.sqrt (n : ℝ) ≤ (l_n : ℝ) := by
    have hhalf : α / 2 = Γ / Real.sqrt C.chiSqWarden := by dsimp only [α]; ring
    rwa [← hhalf]
  have hl_hi : (l_n : ℝ) ≤ α * Real.sqrt (n : ℝ) := by linarith
  have hc₀_eq : α ^ 2 / 4 = c₀ := by
    dsimp only [α, c₀]
    rw [div_pow, mul_pow, Real.sq_sqrt hχ_pos.le]
    ring
  have hc₁_eq : 4 * α ^ 2 = c₁ := by
    dsimp only [α, c₁]
    rw [div_pow, mul_pow, Real.sq_sqrt hχ_pos.le]
    ring
  have htv_approx :=
    hTV n l_n hm_pos (hc₀_eq ▸ hratio_lo) (hc₁_eq ▸ hratio_hi)
  set u_n : ℝ := ((l_n : ℝ) / 2) * Real.sqrt (C.chiSqWarden / (n : ℝ))
  have hu_nn : 0 ≤ u_n := by dsimp only [u_n]; positivity
  have hΓ_sub_u : c₅ * Real.sqrt C.chiSqWarden / (2 * Real.sqrt (n : ℝ)) ≤ Γ - u_n := by
    have hu_le : u_n ≤ ((α * Real.sqrt (n : ℝ) - c₅) / 2) *
        (Real.sqrt C.chiSqWarden / Real.sqrt (n : ℝ)) := by
      dsimp only [u_n]
      rw [Real.sqrt_div hχ_pos.le (n : ℝ)]
      exact mul_le_mul_of_nonneg_right (by linarith [hl_hi_c5]) (by positivity)
    have hident : ((α * Real.sqrt (n : ℝ) - c₅) / 2) *
        (Real.sqrt C.chiSqWarden / Real.sqrt (n : ℝ)) =
        Γ - c₅ * Real.sqrt C.chiSqWarden / (2 * Real.sqrt (n : ℝ)) := by
      dsimp only [α]
      field_simp [hsqχ_pos.ne', hsqn_pos.ne']
    linarith
  have hu_lt_Γ : u_n < Γ := by
    have hpos : 0 < c₅ * Real.sqrt C.chiSqWarden / (2 * Real.sqrt (n : ℝ)) := by positivity
    linarith
  have hQ_shift : (c₄ + 2) / Real.sqrt (n : ℝ) ≤ 2 * (gaussianQ u_n - gaussianQ Γ) := by
    have hmvt : φ_Γ * (Γ - u_n) ≤ gaussianQ u_n - gaussianQ Γ :=
      gaussianQ_sub_ge_at_right hu_nn hu_lt_Γ
    have hmul := mul_le_mul_of_nonneg_left hΓ_sub_u hφ_pos.le
    have hc₅_eval : φ_Γ * (c₅ * Real.sqrt C.chiSqWarden / (2 * Real.sqrt (n : ℝ))) =
        (c₄ + 2) / (2 * Real.sqrt (n : ℝ)) := by
      dsimp only [c₅]
      field_simp [hsqχ_pos.ne', hφ_pos.ne', hsqn_pos.ne']
    have hdouble : (c₄ + 2) / Real.sqrt (n : ℝ) = 2 * ((c₄ + 2) / (2 * Real.sqrt (n : ℝ))) := by
      ring
    linarith
  have htv_le : tvPMF (ppmWardenDist C n m_n l_n hm_pos (Nat.div_mul_le_self n l_n))
      (constProdPMF C.Q₀ n) ≤ δ - 1 / Real.sqrt (n : ℝ) := by
    have h1 := (abs_le.mp htv_approx).2
    have h2 : 1 - 2 * gaussianQ u_n = δ - 2 * (gaussianQ u_n - gaussianQ Γ) := by linarith [hQ_Γ]
    have h3 : (c₄ + 2) / Real.sqrt (n : ℝ) - c₄ / Real.sqrt (n : ℝ) =
        2 / Real.sqrt (n : ℝ) := by ring
    have h4 : 1 / Real.sqrt (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hsqn_pos.le
    linarith
  exact ⟨hl_pos, hm_pos, hrem, hl_lo, hl_hi, hl_abs, htv_le⟩

end PulseSelection

/-! ### 2. Second-order covert achievability, key-rate asymptotics, and Theorem 2 -/

section SecondOrderAsymptotics

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

private lemma pulse_rate_substitution {α D_P V_P l B : ℝ} {n : ℕ} (q_ε : ℝ)
    (hα : 0 < α) (hDP : 0 < D_P) (hVP : 0 < V_P) (hB : 0 ≤ B) (hn2 : 2 ≤ n)
    (hl_nn : 0 ≤ l) (hl_diff : |l - α * Real.sqrt (n : ℝ)| ≤ B) :
    |(l * D_P - Real.sqrt (l * V_P) * q_ε) -
        ((α * D_P) * Real.sqrt (n : ℝ) -
          Real.sqrt (α * V_P) * q_ε * (n : ℝ) ^ (1 / 4 : ℝ))| ≤
      (((B * D_P + (B * V_P / Real.sqrt (α * V_P)) * |q_ε|) / Real.log 2)) * Real.log (n : ℝ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_ge1
  have h1 : |l * D_P - (α * D_P) * Real.sqrt (n : ℝ)| ≤ B * D_P := by
    rw [show l * D_P - (α * D_P) * Real.sqrt (n : ℝ) = (l - α * Real.sqrt (n : ℝ)) * D_P by ring,
      abs_mul, abs_of_pos hDP]
    exact mul_le_mul_of_nonneg_right hl_diff hDP.le
  set A : ℝ := l * V_P
  set A₀ : ℝ := (α * Real.sqrt (n : ℝ)) * V_P
  have hA_nn : 0 ≤ A := mul_nonneg hl_nn hVP.le
  have hA₀_ge : α * V_P ≤ A₀ := by
    dsimp only [A₀]
    nlinarith [mul_pos hα hVP]
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le (mul_pos hα hVP) hA₀_ge
  have hsum_sqrt_ge : Real.sqrt (α * V_P) ≤ Real.sqrt A + Real.sqrt A₀ :=
    (Real.sqrt_le_sqrt hA₀_ge).trans (le_add_of_nonneg_left (Real.sqrt_nonneg A))
  have hsum_sqrt_pos : 0 < Real.sqrt A + Real.sqrt A₀ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hα hVP)) hsum_sqrt_ge
  have hsq_diff : |Real.sqrt A - Real.sqrt A₀| ≤ B * V_P / Real.sqrt (α * V_P) := by
    have hprod : |Real.sqrt A - Real.sqrt A₀| * (Real.sqrt A + Real.sqrt A₀) = |A - A₀| := by
      have hid : (Real.sqrt A - Real.sqrt A₀) * (Real.sqrt A + Real.sqrt A₀) = A - A₀ := by
        calc
          (Real.sqrt A - Real.sqrt A₀) * (Real.sqrt A + Real.sqrt A₀)
              = Real.sqrt A ^ 2 - Real.sqrt A₀ ^ 2 := by ring
          _ = A - A₀ := by rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hA₀_pos.le]
      have habs := congrArg abs hid
      rwa [abs_mul, abs_of_pos hsum_sqrt_pos] at habs
    have hA_diff : |A - A₀| ≤ B * V_P := by
      rw [show A - A₀ = (l - α * Real.sqrt (n : ℝ)) * V_P by dsimp only [A, A₀]; ring,
        abs_mul, abs_of_pos hVP]
      exact mul_le_mul_of_nonneg_right hl_diff hVP.le
    rw [← hprod] at hA_diff
    exact ((le_div_iff₀ hsum_sqrt_pos).mpr hA_diff).trans
      (div_le_div_of_nonneg_left (mul_nonneg hB hVP.le)
        (Real.sqrt_pos.mpr (mul_pos hα hVP)) hsum_sqrt_ge)
  have hA₀_sqrt_eq : Real.sqrt A₀ = Real.sqrt (α * V_P) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [A₀]
    rw [show α * Real.sqrt (n : ℝ) * V_P = (α * V_P) * Real.sqrt (n : ℝ) by ring,
      Real.sqrt_mul (mul_pos hα hVP).le, Real.sqrt_eq_rpow (Real.sqrt (n : ℝ)),
      Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_mul hn_pos.le]
    norm_num
  have h2 : |Real.sqrt (l * V_P) * q_ε - Real.sqrt (α * V_P) * q_ε * (n : ℝ) ^ (1 / 4 : ℝ)| ≤
      (B * V_P / Real.sqrt (α * V_P)) * |q_ε| := by
    rw [show Real.sqrt (l * V_P) * q_ε - Real.sqrt (α * V_P) * q_ε * (n : ℝ) ^ (1 / 4 : ℝ) =
        (Real.sqrt A - Real.sqrt A₀) * q_ε by rw [hA₀_sqrt_eq]; dsimp only [A]; ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right hsq_diff (abs_nonneg q_ε)
  have hcomb : |(l * D_P - Real.sqrt (l * V_P) * q_ε) -
      ((α * D_P) * Real.sqrt (n : ℝ) - Real.sqrt (α * V_P) * q_ε * (n : ℝ) ^ (1 / 4 : ℝ))| ≤
      B * D_P + (B * V_P / Real.sqrt (α * V_P)) * |q_ε| := by
    rw [show (l * D_P - Real.sqrt (l * V_P) * q_ε) -
        ((α * D_P) * Real.sqrt (n : ℝ) - Real.sqrt (α * V_P) * q_ε * (n : ℝ) ^ (1 / 4 : ℝ)) =
        (l * D_P - (α * D_P) * Real.sqrt (n : ℝ)) -
          (Real.sqrt (l * V_P) * q_ε - Real.sqrt (α * V_P) * q_ε * (n : ℝ) ^ (1 / 4 : ℝ)) by ring]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  refine hcomb.trans ?_
  calc
    B * D_P + (B * V_P / Real.sqrt (α * V_P)) * |q_ε|
        = ((B * D_P + (B * V_P / Real.sqrt (α * V_P)) * |q_ε|) / Real.log 2) * Real.log 2 := by
          field_simp [hlog2_pos.ne']
    _ ≤ ((B * D_P + (B * V_P / Real.sqrt (α * V_P)) * |q_ε|) / Real.log 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)

/-- Second-order covert achievability under variational distance with `O(n^{3/8})` secret-key
overhead: for `0 < ε < 1` and `0 < δ < 1`, there exist `C_ach ≥ 0`, `C_key ≥ 0`, and `n₀ ≥ 2` such
that for every `n ≥ n₀`, there exists a deterministic `(M_n, K_n, n, ε, δ)_V` code achieving the
second-order message expansion up to `C_ach * log n` and key size
`log K_n = (2 Γ / √χ₂(Q₁ ‖ Q₀)) * max (D_Q - D_P) 0 * √n + O(n^{3/8})`. -/
theorem exists_covertCodeV_secondOrder (C : BinaryCovertDMC Y Z) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C_ach C_key : ℝ) (n₀ : ℕ), 0 ≤ C_ach ∧ 0 ≤ C_key ∧ 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        ∃ (M_n K_n : ℕ) (code : CovertCode Y Z M_n K_n n),
          IsCovertCodeV C code ε δ ∧
          |Real.log (M_n : ℝ) -
            ((2 * gaussianQInv ((1 - δ) / 2) * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
              √(2 * gaussianQInv ((1 - δ) / 2) * C.V_P / √C.chiSqWarden) *
                gaussianQInv ε * (n : ℝ) ^ (1 / 4 : ℝ))| ≤
            C_ach * Real.log (n : ℝ) ∧
          |Real.log (K_n : ℝ) -
            (2 * gaussianQInv ((1 - δ) / 2) / √C.chiSqWarden) *
              max (C.D_Q - C.D_P) 0 * √(n : ℝ)| ≤
            C_key * (n : ℝ) ^ (3 / 8 : ℝ) := by
  let Γ : ℝ := gaussianQInv ((1 - δ) / 2)
  have hΓ_pos : 0 < Γ := gaussianQInv_pos_half_one_sub hδ0 hδ1
  have hχ_pos : 0 < C.chiSqWarden := C.chiSqWarden_pos
  have hDP_pos : 0 < C.D_P := C.D_P_pos
  have hVP_pos : 0 < C.V_P := C.V_P_pos
  let c_l0 : ℝ := Γ / √C.chiSqWarden
  let c_l1 : ℝ := 2 * Γ / √C.chiSqWarden
  have hcl0_pos : 0 < c_l0 := by positivity
  have hcl01 : c_l0 ≤ c_l1 :=
    div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hcl1_pos : 0 < c_l1 := hcl0_pos.trans_le hcl01
  obtain ⟨c₅, n₀_p, hc₅_pos, hn₀_p2, hpulse⟩ := ppm_pulse_selection_tv_le C hδ0 hδ1
  obtain ⟨C_M, C_K, n₀_c, hCM_nn, hCK_nn, hn₀_c2, hcode_ex⟩ :=
    exists_covertCodeV_of_ppm_tv_le C hε0 hε1 hcl0_pos hcl01
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := c₅ + 1
  let K_sub : ℝ :=
    (B * C.D_P + (B * C.V_P / √(c_l1 * C.V_P)) * |gaussianQInv ε|) / Real.log 2
  have hK_sub_nn : 0 ≤ K_sub := by positivity
  have hmax_nn : 0 ≤ max (C.D_Q - C.D_P) 0 := le_max_right _ _
  let C_ach : ℝ := C_M + K_sub
  let C_key : ℝ := C_K + B * max (C.D_Q - C.D_P) 0
  let n₀ : ℕ := max n₀_p n₀_c
  refine ⟨C_ach, C_key, n₀, by positivity, by positivity, hn₀_p2.trans (le_max_left _ _),
    fun n hn ↦ ?_⟩
  have hn_p : n₀_p ≤ n := (le_max_left _ _).trans hn
  have hn_c : n₀_c ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hn₀_p2.trans hn_p
  obtain ⟨_, hm_pos, hrem, hl_lo, hl_hi, hl_abs, htv⟩ := hpulse n hn_p
  set l_n : ℕ := ppmPulseCount C δ c₅ n
  set m_n : ℕ := n / l_n
  obtain ⟨M_n, K_n, code, _, hcov, hM_rate, hK_rate⟩ :=
    hcode_ex hm_pos (Nat.div_mul_le_self n l_n) hn_c hrem hl_lo hl_hi htv
  refine ⟨M_n, K_n, code, hcov, ?_, ?_⟩
  · have hl_abs' : |(l_n : ℝ) - c_l1 * √(n : ℝ)| ≤ B := hl_abs
    have hsub := pulse_rate_substitution (gaussianQInv ε) hcl1_pos hDP_pos hVP_pos
      (by positivity) hn2 (Nat.cast_nonneg l_n) hl_abs'
    have hsub' :
        |((l_n : ℝ) * C.D_P - √((l_n : ℝ) * C.V_P) * gaussianQInv ε) -
            ((2 * Γ * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
              √(2 * Γ * C.V_P / √C.chiSqWarden) * gaussianQInv ε * (n : ℝ) ^ (1 / 4 : ℝ))| ≤
          K_sub * Real.log (n : ℝ) := by
      have hcoeff1 : c_l1 * C.D_P = 2 * Γ * C.D_P / √C.chiSqWarden := by dsimp only [c_l1]; ring
      have hcoeff2 : c_l1 * C.V_P = 2 * Γ * C.V_P / √C.chiSqWarden := by dsimp only [c_l1]; ring
      change _ ≤ K_sub * Real.log (n : ℝ) at hsub
      rwa [hcoeff1, hcoeff2] at hsub
    have htri := abs_sub_le (Real.log (M_n : ℝ))
      ((l_n : ℝ) * C.D_P - √((l_n : ℝ) * C.V_P) * gaussianQInv ε)
      ((2 * Γ * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
        √(2 * Γ * C.V_P / √C.chiSqWarden) * gaussianQInv ε * (n : ℝ) ^ (1 / 4 : ℝ))
    have hsum_ach : C_M * Real.log (n : ℝ) + K_sub * Real.log (n : ℝ) =
        C_ach * Real.log (n : ℝ) := by dsimp only [C_ach]; ring
    dsimp only [Γ] at htri hsub' ⊢
    linarith
  · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hrpow_ge1 : 1 ≤ (n : ℝ) ^ (3 / 8 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hl_abs' : |(l_n : ℝ) - c_l1 * √(n : ℝ)| ≤ B := hl_abs
    have hk_sub : |(l_n : ℝ) * max (C.D_Q - C.D_P) 0 -
        c_l1 * max (C.D_Q - C.D_P) 0 * √(n : ℝ)| ≤
        (B * max (C.D_Q - C.D_P) 0) * (n : ℝ) ^ (3 / 8 : ℝ) := by
      rw [show (l_n : ℝ) * max (C.D_Q - C.D_P) 0 - c_l1 * max (C.D_Q - C.D_P) 0 * √(n : ℝ) =
          ((l_n : ℝ) - c_l1 * √(n : ℝ)) * max (C.D_Q - C.D_P) 0 by ring,
        abs_mul, abs_of_nonneg hmax_nn]
      exact (mul_le_mul_of_nonneg_right hl_abs' hmax_nn).trans
        (le_mul_of_one_le_right (by positivity) hrpow_ge1)
    have htri := abs_sub_le (Real.log (K_n : ℝ))
      ((l_n : ℝ) * max (C.D_Q - C.D_P) 0)
      (c_l1 * max (C.D_Q - C.D_P) 0 * √(n : ℝ))
    have hsum_key : C_K * (n : ℝ) ^ (3 / 8 : ℝ) +
        (B * max (C.D_Q - C.D_P) 0) * (n : ℝ) ^ (3 / 8 : ℝ) =
        C_key * (n : ℝ) ^ (3 / 8 : ℝ) := by dsimp only [C_key]; ring
    dsimp only [c_l1, Γ] at htri hk_sub ⊢
    linarith

/-- Asymptotic `o(n^{1/2})` secret-key scaling corollary of `exists_covertCodeV_secondOrder`:
there exist sequences `M_seq, K_seq : ℕ → ℕ` achieving the second-order covert message rate for all
`n ≥ n₀` whose normalized key-size residual
`(log K_seq(n) - (2 Γ / √χ₂(Q₁ ‖ Q₀)) * max (D_Q - D_P) 0 * √n) / √n` converges to `0` as
`n → ∞`. -/
theorem exists_covertCodeV_secondOrder_keyRate_tendsto (C : BinaryCovertDMC Y Z) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C_ach : ℝ) (n₀ : ℕ) (M_seq K_seq : ℕ → ℕ),
      0 ≤ C_ach ∧ 2 ≤ n₀ ∧
      (∀ n : ℕ, n₀ ≤ n →
        ∃ code : CovertCode Y Z (M_seq n) (K_seq n) n,
          IsCovertCodeV C code ε δ ∧
          |Real.log (M_seq n : ℝ) -
            ((2 * gaussianQInv ((1 - δ) / 2) * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
              √(2 * gaussianQInv ((1 - δ) / 2) * C.V_P / √C.chiSqWarden) *
                gaussianQInv ε * (n : ℝ) ^ (1 / 4 : ℝ))| ≤
            C_ach * Real.log (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦
          (Real.log (K_seq n : ℝ) -
            (2 * gaussianQInv ((1 - δ) / 2) / √C.chiSqWarden) *
              max (C.D_Q - C.D_P) 0 * √(n : ℝ)) / √(n : ℝ))
        atTop (𝓝 0) := by
  classical
  obtain ⟨C_ach, C_key, n₀, hC_ach, hC_key, hn₀, hex⟩ :=
    exists_covertCodeV_secondOrder C hε0 hε1 hδ0 hδ1
  let M_seq : ℕ → ℕ := fun n ↦ if h : n₀ ≤ n then Classical.choose (hex n h) else 1
  let K_seq : ℕ → ℕ := fun n ↦
    if h : n₀ ≤ n then Classical.choose (Classical.choose_spec (hex n h)) else 1
  refine ⟨C_ach, n₀, M_seq, K_seq, hC_ach, hn₀, fun n hn ↦ ?_, ?_⟩
  · have hM_eq : M_seq n = Classical.choose (hex n hn) := dite_eq_left hn
    have hK_eq : K_seq n = Classical.choose (Classical.choose_spec (hex n hn)) := dite_eq_left hn
    rw [hM_eq, hK_eq]
    obtain ⟨code, hcov, hM, _⟩ := Classical.choose_spec (Classical.choose_spec (hex n hn))
    exact ⟨code, hcov, hM⟩
  · have htend0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
    have htend_rpow : Tendsto (fun n : ℕ ↦ C_key * (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using htend0.const_mul C_key
    refine squeeze_zero_norm' ?_ htend_rpow
    rw [eventually_atTop]
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hn)
    have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    obtain ⟨_, _, _, hK⟩ := Classical.choose_spec (Classical.choose_spec (hex n hn))
    have hK_eq : K_seq n = Classical.choose (Classical.choose_spec (hex n hn)) := dite_eq_left hn
    rw [Real.norm_eq_abs, hK_eq, abs_div, abs_of_pos hsqn_pos]
    calc
      |Real.log ((Classical.choose (Classical.choose_spec (hex n hn)) : ℕ) : ℝ) -
          2 * gaussianQInv ((1 - δ) / 2) / √C.chiSqWarden * max (C.D_Q - C.D_P) 0 * √(n : ℝ)| /
          √(n : ℝ)
          ≤ (C_key * (n : ℝ) ^ (3 / 8 : ℝ)) / √(n : ℝ) :=
            div_le_div_of_nonneg_right hK hsqn_pos.le
      _ = C_key * ((n : ℝ) ^ (3 / 8 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow]
            ring
      _ = C_key * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
            rw [← Real.rpow_sub hn_pos]
            norm_num

/-- Keyless (`K_n = 1`) second-order covert achievability under variational distance when
`C.D_Q < C.D_P`: whenever the warden's channel has strictly smaller single-letter KL divergence
than the legitimate receiver's channel, no shared secret key (`K_n = 1`) is needed to achieve the
optimal second-order message rate. -/
theorem exists_keyless_covertCodeV_secondOrder (C : BinaryCovertDMC Y Z) (hDQP : C.D_Q < C.D_P)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C_ach : ℝ) (n₀ : ℕ), 0 ≤ C_ach ∧ 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        ∃ (M_n : ℕ) (code : CovertCode Y Z M_n 1 n),
          IsCovertCodeV C code ε δ ∧
          |Real.log (M_n : ℝ) -
            ((2 * gaussianQInv ((1 - δ) / 2) * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
              √(2 * gaussianQInv ((1 - δ) / 2) * C.V_P / √C.chiSqWarden) *
                gaussianQInv ε * (n : ℝ) ^ (1 / 4 : ℝ))| ≤
            C_ach * Real.log (n : ℝ) := by
  let Γ : ℝ := gaussianQInv ((1 - δ) / 2)
  have hΓ_pos : 0 < Γ := gaussianQInv_pos_half_one_sub hδ0 hδ1
  have hχ_pos : 0 < C.chiSqWarden := C.chiSqWarden_pos
  have hDP_pos : 0 < C.D_P := C.D_P_pos
  have hVP_pos : 0 < C.V_P := C.V_P_pos
  let c_l0 : ℝ := Γ / √C.chiSqWarden
  let c_l1 : ℝ := 2 * Γ / √C.chiSqWarden
  have hcl0_pos : 0 < c_l0 := by positivity
  have hcl01 : c_l0 ≤ c_l1 :=
    div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hcl1_pos : 0 < c_l1 := hcl0_pos.trans_le hcl01
  obtain ⟨c₅, n₀_p, hc₅_pos, hn₀_p2, hpulse⟩ := ppm_pulse_selection_tv_le C hδ0 hδ1
  obtain ⟨C_M, n₀_c, hCM_nn, hn₀_c2, hcode_ex⟩ :=
    exists_keyless_covertCodeV_of_ppm_tv_le C hDQP hε0 hε1 hcl0_pos hcl01
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := c₅ + 1
  let K_sub : ℝ :=
    (B * C.D_P + (B * C.V_P / √(c_l1 * C.V_P)) * |gaussianQInv ε|) / Real.log 2
  have hK_sub_nn : 0 ≤ K_sub := by positivity
  let C_ach : ℝ := C_M + K_sub
  let n₀ : ℕ := max n₀_p n₀_c
  refine ⟨C_ach, n₀, by positivity, hn₀_p2.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_p : n₀_p ≤ n := (le_max_left _ _).trans hn
  have hn_c : n₀_c ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hn₀_p2.trans hn_p
  obtain ⟨_, hm_pos, hrem, hl_lo, hl_hi, hl_abs, htv⟩ := hpulse n hn_p
  set l_n : ℕ := ppmPulseCount C δ c₅ n
  set m_n : ℕ := n / l_n
  obtain ⟨M_n, code, _, hcov, hM_rate⟩ :=
    hcode_ex hm_pos (Nat.div_mul_le_self n l_n) hn_c hrem hl_lo hl_hi htv
  refine ⟨M_n, code, hcov, ?_⟩
  have hl_abs' : |(l_n : ℝ) - c_l1 * √(n : ℝ)| ≤ B := hl_abs
  have hsub := pulse_rate_substitution (gaussianQInv ε) hcl1_pos hDP_pos hVP_pos
    (by positivity) hn2 (Nat.cast_nonneg l_n) hl_abs'
  have hsub' :
      |((l_n : ℝ) * C.D_P - √((l_n : ℝ) * C.V_P) * gaussianQInv ε) -
          ((2 * Γ * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
            √(2 * Γ * C.V_P / √C.chiSqWarden) * gaussianQInv ε * (n : ℝ) ^ (1 / 4 : ℝ))| ≤
        K_sub * Real.log (n : ℝ) := by
    have hcoeff1 : c_l1 * C.D_P = 2 * Γ * C.D_P / √C.chiSqWarden := by dsimp only [c_l1]; ring
    have hcoeff2 : c_l1 * C.V_P = 2 * Γ * C.V_P / √C.chiSqWarden := by dsimp only [c_l1]; ring
    change _ ≤ K_sub * Real.log (n : ℝ) at hsub
    rwa [hcoeff1, hcoeff2] at hsub
  have htri := abs_sub_le (Real.log (M_n : ℝ))
    ((l_n : ℝ) * C.D_P - √((l_n : ℝ) * C.V_P) * gaussianQInv ε)
    ((2 * Γ * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
      √(2 * Γ * C.V_P / √C.chiSqWarden) * gaussianQInv ε * (n : ℝ) ^ (1 / 4 : ℝ))
  have hsum_ach : C_M * Real.log (n : ℝ) + K_sub * Real.log (n : ℝ) =
      C_ach * Real.log (n : ℝ) := by dsimp only [C_ach]; ring
  dsimp only [Γ] at htri hsub' ⊢
  linarith

/-- Second-order achievability lower bound on the optimal message set size `maxMsgSizeV C n ε δ`
under variational distance. -/
theorem maxMsgSizeV_lower_bound (C : BinaryCovertDMC Y Z) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C_lb : ℝ) (n₀ : ℕ), 0 ≤ C_lb ∧ 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        0 < maxMsgSizeV C n ε δ ∧
        (2 * gaussianQInv ((1 - δ) / 2) * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
          √(2 * gaussianQInv ((1 - δ) / 2) * C.V_P / √C.chiSqWarden) *
            gaussianQInv ε * (n : ℝ) ^ (1 / 4 : ℝ) -
          C_lb * Real.log (n : ℝ) ≤
          Real.log (maxMsgSizeV C n ε δ : ℝ) := by
  obtain ⟨C_ach, _, n₀, hC_ach, _, hn₀, hex⟩ :=
    exists_covertCodeV_secondOrder C hε0 hε1 hδ0 hδ1
  refine ⟨C_ach, n₀, hC_ach, hn₀, fun n hn ↦ ?_⟩
  obtain ⟨M_n, K_n, code, hcov, hM_rate, _⟩ := hex n hn
  have hM_le : M_n ≤ maxMsgSizeV C n ε δ :=
    le_csSup (msgSizeSetV_bddAbove C n hε1 δ) ⟨K_n, code, hcov⟩
  have hmax_pos : 0 < maxMsgSizeV C n ε δ := code.M_pos.trans_le hM_le
  have hlog_le : Real.log (M_n : ℝ) ≤ Real.log (maxMsgSizeV C n ε δ : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr code.M_pos) (Nat.cast_le.mpr hM_le)
  exact ⟨hmax_pos, by linarith [(abs_le.mp hM_rate).1]⟩

/-- Exact second-order asymptotics of the optimal covert message set size `maxMsgSizeV C n ε δ`
under variational distance: for every `0 < ε < 1` and `0 < δ < 1`,
`log M_V^*(n, ε, δ) = (2 Γ D_P / √χ₂(Q₁ ‖ Q₀)) √n - √(2 Γ V_P / √χ₂(Q₁ ‖ Q₀)) Q⁻¹(ε) n^{1/4} +
O(log n)` where `Γ = Q⁻¹((1 - δ) / 2)`. -/
theorem theorem2_maxMsgSizeV_secondOrder (C : BinaryCovertDMC Y Z) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C₂ : ℝ) (n₀ : ℕ), 0 ≤ C₂ ∧ 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        0 < maxMsgSizeV C n ε δ ∧
        |Real.log (maxMsgSizeV C n ε δ : ℝ) -
          ((2 * gaussianQInv ((1 - δ) / 2) * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
            √(2 * gaussianQInv ((1 - δ) / 2) * C.V_P / √C.chiSqWarden) *
              gaussianQInv ε * (n : ℝ) ^ (1 / 4 : ℝ))| ≤
          C₂ * Real.log (n : ℝ) := by
  obtain ⟨C_lb, n₁, hC_lb, hn₁, hlb⟩ := maxMsgSizeV_lower_bound C hε0 hε1 hδ0 hδ1
  obtain ⟨C_conv, n₂, _, hub⟩ := maxMsgSizeV_upper_bound C hε0 hε1 hδ0 hδ1
  let C₂ : ℝ := max C_lb (max C_conv 0)
  have hC₂_nn : 0 ≤ C₂ := (le_max_right C_conv 0).trans (le_max_right C_lb _)
  let n₀ : ℕ := max n₁ n₂
  refine ⟨C₂, n₀, hC₂_nn, hn₁.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn₁_le : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂_le : n₂ ≤ n := (le_max_right _ _).trans hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  obtain ⟨hpos, hlo⟩ := hlb n hn₁_le
  have hhi := hub n hn₂_le
  have hC_lb_le : C_lb * Real.log (n : ℝ) ≤ C₂ * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn
  have hC_conv_le : C_conv * Real.log (n : ℝ) ≤ C₂ * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right ((le_max_left C_conv 0).trans (le_max_right C_lb _)) hlog_nn
  exact ⟨hpos, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end SecondOrderAsymptotics

/-! ### 3. Joint non-vacuity instantiation on asymmetric binary symmetric channels -/

section NonVacuityWitness

private lemma klPMF_bscChannel_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp_pos : 0 < p) (hp_lt1 : p < 1) :
    klPMF (bscChannel p hp0 hp1 true) (bscChannel p hp0 hp1 false) =
      (1 - 2 * p) * Real.log ((1 - p) / p) := by
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  rw [klPMF_def, Fintype.sum_bool]
  simp only [toReal_bscChannel_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  have hinv : p / (1 - p) = ((1 - p) / p)⁻¹ := by
    field_simp [hp_pos.ne', h1mp_pos.ne']
  rw [hinv, Real.log_inv]
  ring

/-- Concrete joint non-vacuity instantiation on `mainChannel = BSC(1 / 10)` and
`wardenChannel = BSC(3 / 10)` at reliability `ε = 1 / 10` and variational-distance covertness
`δ = 1 / 10`: the warden's channel satisfies `C.D_Q < C.D_P`, the optimal message size satisfies the
exact second-order expansion, and keyless (`K_n = 1`) covert codes achieve the same second-order
scaling. -/
theorem exists_bsc_theorem2_witness :
    ∃ (C : BinaryCovertDMC Bool Bool) (C₂ : ℝ) (n₀ : ℕ),
      C.mainChannel = bscChannel (1 / 10) (by norm_num) (by norm_num) ∧
      C.wardenChannel = bscChannel (3 / 10) (by norm_num) (by norm_num) ∧
      C.D_Q < C.D_P ∧
      0 ≤ C₂ ∧ 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        0 < maxMsgSizeV C n (1 / 10) (1 / 10) ∧
        |Real.log (maxMsgSizeV C n (1 / 10) (1 / 10) : ℝ) -
          ((2 * gaussianQInv ((1 - (1 / 10 : ℝ)) / 2) * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
            √(2 * gaussianQInv ((1 - (1 / 10 : ℝ)) / 2) * C.V_P / √C.chiSqWarden) *
              gaussianQInv (1 / 10) * (n : ℝ) ^ (1 / 4 : ℝ))| ≤
          C₂ * Real.log (n : ℝ) ∧
        ∃ (M_n : ℕ) (code : CovertCode Bool Bool M_n 1 n),
          IsCovertCodeV C code (1 / 10) (1 / 10) ∧
          |Real.log (M_n : ℝ) -
            ((2 * gaussianQInv ((1 - (1 / 10 : ℝ)) / 2) * C.D_P / √C.chiSqWarden) * √(n : ℝ) -
              √(2 * gaussianQInv ((1 - (1 / 10 : ℝ)) / 2) * C.V_P / √C.chiSqWarden) *
                gaussianQInv (1 / 10) * (n : ℝ) ^ (1 / 4 : ℝ))| ≤
            C₂ * Real.log (n : ℝ) := by
  obtain ⟨C, hmain, hward⟩ := exists_binaryCovertDMC_bsc
  have hDQ : C.D_Q = (2 / 5 : ℝ) * Real.log (7 / 3) := by
    rw [BinaryCovertDMC.D_Q_def, BinaryCovertDMC.Q₁_def, BinaryCovertDMC.Q₀_def, hward,
      klPMF_bscChannel_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hDP : C.D_P = (4 / 5 : ℝ) * Real.log 9 := by
    rw [BinaryCovertDMC.D_P_def, BinaryCovertDMC.P₁_def, BinaryCovertDMC.P₀_def, hmain,
      klPMF_bscChannel_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hDQ_lt_DP : C.D_Q < C.D_P := by
    rw [hDQ, hDP]
    have hlog_lt : Real.log (7 / 3 : ℝ) < Real.log 9 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have hlog9_pos : 0 < Real.log (9 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have h10_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have h10_lt1 : (1 / 10 : ℝ) < 1 := by norm_num
  obtain ⟨C_opt, n₁, hC_opt, hn₁, hopt⟩ :=
    theorem2_maxMsgSizeV_secondOrder C h10_pos h10_lt1 h10_pos h10_lt1
  obtain ⟨C_kl, n₂, hC_kl, hn₂, hkl⟩ :=
    exists_keyless_covertCodeV_secondOrder C hDQ_lt_DP h10_pos h10_lt1 h10_pos h10_lt1
  let C₂ : ℝ := max C_opt C_kl
  let n₀ : ℕ := max n₁ n₂
  refine ⟨C, C₂, n₀, hmain, hward, hDQ_lt_DP, le_trans hC_opt (le_max_left _ _),
    hn₁.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by
      have : 2 ≤ n := (hn₁.trans (le_max_left _ _)).trans hn; omega))
  obtain ⟨hpos, hopt_n⟩ := hopt n ((le_max_left _ _).trans hn)
  obtain ⟨M_n, code, hcov, hkl_n⟩ := hkl n ((le_max_right _ _).trans hn)
  refine ⟨hpos, hopt_n.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn),
    M_n, code, hcov, hkl_n.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn)⟩

end NonVacuityWitness

end Papers.arxiv_2609_24675

end
