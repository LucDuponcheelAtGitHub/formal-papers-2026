module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicoleta Dumitru, Laurentiu Leustean,
   "Quantitative asymptotic regularity and $T$-asymptotic regularity for the inexact generalized
   Halpern iteration", arXiv:2603.17105v2, https://arxiv.org/abs/2603.17105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRates.ProductDecay
public import Papers.arxiv_2603_17105.NormBounds

import Papers.arxiv_2603_17105.Prerequisites.Analysis.QuantitativeRates.SeriesModuli
import PaperLib.Analysis.QuantitativeRates.XuLemma
import Mathlib.Tactic.Positivity

/-!
# Main Quantitative and Qualitative Regularity Theorems

This module formalizes the core Section 4 results of Dumitru and Leu\c{s}tean
(`arXiv:2603.17105v2`, updated `2026-07-15`) for the inexact generalized Halpern iteration
$$x_{n+1} = \delta_n f(x_n) + \alpha_n x_n + \beta_n T x_n + r_n:$$

* Rate constructors `halpernChi`, `halpernPhi`, `halpernPsi`, `halpernPhiStar`, `halpernPsiStar`.
* Theorem 4.1: explicit rates `\Phi` and `\Psi` under `(Q1 \delta_n)`.
* Theorem 4.2: explicit rates `\Phi^*` and `\Psi^*` under `(Q1^* \delta_n)`.
* Theorem 4.3: qualitative asymptotic and `T`-asymptotic regularity derived directly from the
  quantitative theorems.

## Main declarations

* `Papers.arxiv_2603_17105.halpernChi`, `Papers.arxiv_2603_17105.halpernPhi`,
  `Papers.arxiv_2603_17105.halpernPsi`, `Papers.arxiv_2603_17105.halpernPhiStar`,
  `Papers.arxiv_2603_17105.halpernPsiStar`, `Papers.arxiv_2603_17105.halpernPhi_pos`,
  `Papers.arxiv_2603_17105.halpernPhi_zero_eq`,
  `Papers.arxiv_2603_17105.halpernPhiStar_pos`.
* `Papers.arxiv_2603_17105.tAsymptoticRegularity_of_rate`.
* `Papers.arxiv_2603_17105.inexactGenHalpern_asymptoticRegularity_rate_Q1_of_bound`,
  `Papers.arxiv_2603_17105.inexactGenHalpern_asymptoticRegularity_rate_Q1`,
  `Papers.arxiv_2603_17105.inexactGenHalpern_tAsymptoticRegularity_rate_Q1_of_bound`,
  `Papers.arxiv_2603_17105.inexactGenHalpern_tAsymptoticRegularity_rate_Q1`.
* `Papers.arxiv_2603_17105.inexactGenHalpern_asymptoticRegularity_rate_Q1s_of_bound`,
  `Papers.arxiv_2603_17105.inexactGenHalpern_asymptoticRegularity_rate_Q1s`,
  `Papers.arxiv_2603_17105.inexactGenHalpern_tAsymptoticRegularity_rate_Q1s_of_bound`,
  `Papers.arxiv_2603_17105.inexactGenHalpern_tAsymptoticRegularity_rate_Q1s`.
* `Papers.arxiv_2603_17105.inexactGenHalpern_qualitative`.

## Source correspondence

Corresponds to `Dumitru+Leustean-main.tex`, Section 4 (`arXiv:2603.17105v2`, updated
`2026-07-15`): Theorems 4.1, 4.2, and 4.3.
-/

public section

namespace Papers.arxiv_2603_17105

open scoped BigOperators Topology

/-! ### 1. Rate Constructors and Basic API -/

section RateDefinitions

/-- Combined series Cauchy modulus `χ(k)` (`\eqref{thm-t-as-reg-quant-def-chi}`) for the
perturbation term in the consecutive-step inequality of `inexactGenHalpern`. -/
@[expose]
def halpernChi (Kp : ℕ) (σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (σ₂ (6 * Kp * (k + 1) - 1))
    (max (θ₁ (6 * Kp * (k + 1) - 1))
      (max (γ₁ (6 * Kp * (k + 1) - 1)) (lam₁ (2 * k + 1))))

/-- Definitional expansion of `halpernChi`. -/
theorem halpernChi_def (Kp : ℕ) (σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ) (k : ℕ) :
    halpernChi Kp σ₂ θ₁ γ₁ lam₁ k =
      max (σ₂ (6 * Kp * (k + 1) - 1))
        (max (θ₁ (6 * Kp * (k + 1) - 1))
          (max (γ₁ (6 * Kp * (k + 1) - 1)) (lam₁ (2 * k + 1)))) :=
  rfl

/-- Evaluation formula for `halpernChi`. -/
@[simp, grind =]
theorem halpernChi_apply (Kp : ℕ) (σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ) (k : ℕ) :
    halpernChi Kp σ₂ θ₁ γ₁ lam₁ k =
      max (σ₂ (6 * Kp * (k + 1) - 1))
        (max (θ₁ (6 * Kp * (k + 1) - 1))
          (max (γ₁ (6 * Kp * (k + 1) - 1)) (lam₁ (2 * k + 1)))) :=
  rfl

/-- Quantitative rate of asymptotic regularity `Φ(k)` (`\label{thm-t-as-reg-quant-Q1}`(i))
under a divergence rate `σ₁` of `∑ δ_n`. -/
@[expose]
noncomputable def halpernPhi (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ) (k : ℕ) : ℕ :=
  maxPrefix σ₁
    (Nat.ceil (((halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) : ℝ) + 1 +
      (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1)

/-- Definitional expansion of `halpernPhi`. -/
theorem halpernPhi_def (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ) (k : ℕ) :
    halpernPhi ρ Kp σ₁ σ₂ θ₁ γ₁ lam₁ k =
      maxPrefix σ₁
        (Nat.ceil (((halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1) :=
  rfl

/-- Evaluation formula for `halpernPhi`. -/
@[simp, grind =]
theorem halpernPhi_apply (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ) (k : ℕ) :
    halpernPhi ρ Kp σ₁ σ₂ θ₁ γ₁ lam₁ k =
      maxPrefix σ₁
        (Nat.ceil (((halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1) :=
  rfl

/-- Strict positivity `1 ≤ halpernPhi ρ Kp σ₁ σ₂ θ₁ γ₁ lam₁ k` whenever `(α, β, δ)` is admissible,
`σ₁` is a divergence rate of `∑ δ_n`, and `ρ < 1`. -/
theorem halpernPhi_pos {α β δ : ℕ → ℝ} {ρ : ℝ} {Kp : ℕ} {σ₁ σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ}
    (hparam : IsHalpernParam α β δ) (hδ : IsRateOfDivergence δ σ₁) (hρ₁ : ρ < 1) (k : ℕ) :
    1 ≤ halpernPhi ρ Kp σ₁ σ₂ θ₁ γ₁ lam₁ k := by
  rw [halpernPhi_def]
  set m := Nat.ceil (((halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) : ℝ) + 1 +
    (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1
  have hnum_pos :
      0 < (halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) : ℝ) + 1 +
        (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ) := by
    positivity
  have hden_pos : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hceil_pos :
      1 ≤ Nat.ceil (((halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) : ℝ) + 1 +
        (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) :=
    Nat.ceil_pos.mpr (div_pos hnum_pos hden_pos)
  have hm_ge_two : 2 ≤ m := by omega
  have hle := le_divergenceRate_add_one hparam hδ m
  have hσ₁ : 1 ≤ σ₁ m := by omega
  exact hσ₁.trans (self_le_maxPrefix σ₁ m)

/-- At `ρ = 0`, `halpernPhi` simplifies to an integer-argument evaluation of `maxPrefix σ₁`. -/
theorem halpernPhi_zero_eq (Kp : ℕ) (σ₁ σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ) (k : ℕ) :
    halpernPhi 0 Kp σ₁ σ₂ θ₁ γ₁ lam₁ k =
      maxPrefix σ₁ (halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) +
        Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) + 2) := by
  rw [halpernPhi_def, sub_zero, div_one]
  have hcast :
      (halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ) =
        ((halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) +
          Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast, Nat.ceil_natCast, Nat.add_assoc]

/-- Quantitative rate of `T`-asymptotic regularity `Ψ(k)` (`\label{thm-t-as-reg-quant-Q1}`(ii))
under a divergence rate `σ₁` of `∑ δ_n`. -/
@[expose]
noncomputable def halpernPsi (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (halpernPhi ρ Kp σ₁ σ₂ θ₁ γ₁ lam₁ (3 * k + 2))
    (max (γ₂ (6 * Kp * (k + 1) - 1)) (lam₂ (3 * k + 2) + 1))

/-- Definitional expansion of `halpernPsi`. -/
theorem halpernPsi_def (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ) (k : ℕ) :
    halpernPsi ρ Kp σ₁ σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ k =
      max (halpernPhi ρ Kp σ₁ σ₂ θ₁ γ₁ lam₁ (3 * k + 2))
        (max (γ₂ (6 * Kp * (k + 1) - 1)) (lam₂ (3 * k + 2) + 1)) :=
  rfl

/-- Evaluation formula for `halpernPsi`. -/
@[simp, grind =]
theorem halpernPsi_apply (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ) (k : ℕ) :
    halpernPsi ρ Kp σ₁ σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ k =
      max (halpernPhi ρ Kp σ₁ σ₂ θ₁ γ₁ lam₁ (3 * k + 2))
        (max (γ₂ (6 * Kp * (k + 1) - 1)) (lam₂ (3 * k + 2) + 1)) :=
  rfl

/-- Quantitative rate of asymptotic regularity `Φ^*(k)` (`\label{thm-t-as-reg-quant-Q1s}`(i))
under a product-decay modulus `σ₁Star` for `(1 - ρ) * δ (n + 1)`. -/
@[expose]
def halpernPhiStar (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ) (k : ℕ) : ℕ :=
  σ₁Star (halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) + 1) (4 * Kp * (k + 1) - 1) + 1

/-- Definitional expansion of `halpernPhiStar`. -/
theorem halpernPhiStar_def (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ) (k : ℕ) :
    halpernPhiStar Kp σ₁Star σ₂ θ₁ γ₁ lam₁ k =
      σ₁Star (halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) + 1) (4 * Kp * (k + 1) - 1) + 1 :=
  rfl

/-- Evaluation formula for `halpernPhiStar`. -/
@[simp, grind =]
theorem halpernPhiStar_apply (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ) (k : ℕ) :
    halpernPhiStar Kp σ₁Star σ₂ θ₁ γ₁ lam₁ k =
      σ₁Star (halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) + 1) (4 * Kp * (k + 1) - 1) + 1 :=
  rfl

/-- Strict positivity `1 ≤ halpernPhiStar Kp σ₁Star σ₂ θ₁ γ₁ lam₁ k`. -/
theorem halpernPhiStar_pos (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ) (k : ℕ) :
    1 ≤ halpernPhiStar Kp σ₁Star σ₂ θ₁ γ₁ lam₁ k := by
  rw [halpernPhiStar_def]
  exact Nat.le_add_left 1 _

/-- Quantitative rate of `T`-asymptotic regularity `Ψ^*(k)` (`\label{thm-t-as-reg-quant-Q1s}`(ii))
under a product-decay modulus `σ₁Star` for `(1 - ρ) * δ (n + 1)`. -/
@[expose]
def halpernPsiStar (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ)
    (k : ℕ) : ℕ :=
  max (halpernPhiStar Kp σ₁Star σ₂ θ₁ γ₁ lam₁ (3 * k + 2))
    (max (γ₂ (6 * Kp * (k + 1) - 1)) (lam₂ (3 * k + 2) + 1))

/-- Definitional expansion of `halpernPsiStar`. -/
theorem halpernPsiStar_def (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ)
    (k : ℕ) :
    halpernPsiStar Kp σ₁Star σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ k =
      max (halpernPhiStar Kp σ₁Star σ₂ θ₁ γ₁ lam₁ (3 * k + 2))
        (max (γ₂ (6 * Kp * (k + 1) - 1)) (lam₂ (3 * k + 2) + 1)) :=
  rfl

/-- Evaluation formula for `halpernPsiStar`. -/
@[simp, grind =]
theorem halpernPsiStar_apply (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ)
    (k : ℕ) :
    halpernPsiStar Kp σ₁Star σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ k =
      max (halpernPhiStar Kp σ₁Star σ₂ θ₁ γ₁ lam₁ (3 * k + 2))
        (max (γ₂ (6 * Kp * (k + 1) - 1)) (lam₂ (3 * k + 2) + 1)) :=
  rfl

end RateDefinitions

/-! ### 2. Perturbation Modulus and Generic `T`-Regularity Derivation -/

section PerturbationAndBridge

private lemma halpern_perturbation_isSeriesCauchyModulus {X : Type*} [NormedAddCommGroup X]
    {α β δ : ℕ → ℝ} {r : ℕ → X} {Kp : ℕ} {σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ} (hKp : 0 < Kp)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁) :
    IsSeriesCauchyModulus
      (fun n ↦ (Kp : ℝ) * (|α (n + 1) - α n| + |β (n + 1) - β n| + |δ (n + 1) - δ n|) +
        ‖r (n + 1) - r n‖)
      (halpernChi Kp σ₂ θ₁ γ₁ lam₁) := by
  have hα' : IsSeriesCauchyModulus (fun n ↦ |α (n + 1) - α n|) θ₁ := by
    simpa only [abs_sub_comm] using hQ1α
  have hβ' : IsSeriesCauchyModulus (fun n ↦ |β (n + 1) - β n|) γ₁ := by
    simpa only [abs_sub_comm] using hQ1β
  have hδ' : IsSeriesCauchyModulus (fun n ↦ |δ (n + 1) - δ n|) σ₂ := by
    simpa only [abs_sub_comm] using hQ2δ
  have hr' : IsSeriesCauchyModulus (fun n ↦ ‖r (n + 1) - r n‖) lam₁ := by
    simpa only [norm_sub_rev] using hQ1r
  have hd := QuantitativeRates.isSeriesCauchyModulus_add_three hα' hβ' hδ'
  have hcomb := isSeriesCauchyModulus_linearComb (q := (Kp : ℝ)) (r := 1)
    (by exact_mod_cast hKp) zero_lt_one hd hr'
  have hrew :
      (fun n ↦ (Kp : ℝ) * (|α (n + 1) - α n| + |β (n + 1) - β n| + |δ (n + 1) - δ n|) +
        1 * ‖r (n + 1) - r n‖) =
      (fun n ↦ (Kp : ℝ) * (|α (n + 1) - α n| + |β (n + 1) - β n| + |δ (n + 1) - δ n|) +
        ‖r (n + 1) - r n‖) := by
    ext n
    rw [one_mul]
  rw [hrew] at hcomb
  refine QuantitativeRates.isSeriesCauchyModulus_mono hcomb fun k ↦ ?_
  rw [halpernChi_apply]
  have hq_cast : 2 * (Kp : ℝ) * ((k : ℝ) + 1) = ((2 * Kp * (k + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  have hr_cast : 2 * (1 : ℝ) * ((k : ℝ) + 1) = ((2 * k + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hq_cast, hr_cast, Nat.ceil_natCast, Nat.ceil_natCast]
  set M : ℕ := 2 * Kp * (k + 1)
  have h6 : 6 * Kp * (k + 1) = 3 * M := by ring
  have h1 : 1 ≤ M := Nat.mul_pos (Nat.mul_pos (by omega) hKp) (Nat.succ_pos k)
  have hidx1 : 3 * (M - 1) + 2 = 3 * M - 1 := by omega
  have hidx2 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
  rw [h6, hidx1, hidx2]
  exact max_le
    (max_le (le_max_of_le_right (le_max_left _ _))
      (max_le (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
        (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

private lemma one_sub_mul_delta_mem {α β δ : ℕ → ℝ} {ρ : ℝ}
    (hparam : IsHalpernParam α β δ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (n : ℕ) :
    (1 - ρ) * δ (n + 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr hρ₁.le) (hparam.delta_nonneg (n + 1)),
    by nlinarith [hρ₀, hparam.delta_nonneg (n + 1), hparam.delta_le_one (n + 1)]⟩

/-- Generic derivation of a quantitative convergence rate of `‖x n - T (x n)‖` to `0` from
any rate of asymptotic regularity `Φ` together with `(Q2 β_n)` and `(Q2 r_n)`. -/
theorem tAsymptoticRegularity_of_rate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X} {x₀ p : X} {Mabd Mr : ℕ}
    {Φ γ₂ lam₂ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ))
    (hΦ : IsRateOfAsymptoticRegularity (inexactGenHalpern T f α β δ r x₀) Φ)
    (hQ2β : IsRateOfConvergence β 1 γ₂)
    (hQ2r : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) lam₂) :
    IsRateOfConvergence
      (fun n ↦ ‖inexactGenHalpern T f α β δ r x₀ n -
        T (inexactGenHalpern T f α β δ r x₀ n)‖) 0
      (fun k ↦ max (Φ (3 * k + 2))
        (max (γ₂ (6 * halpernConst f ρ x₀ p Mabd Mr * (k + 1) - 1)) (lam₂ (3 * k + 2) + 1))) := by
  set Kp := halpernConst f ρ x₀ p Mabd Mr
  have hΦ' := isRateOfAsymptoticRegularity_iff_norm_sub.mp hΦ
  have hr_rate := QuantitativeRates.isRateOfConvergence_zero_of_isSeriesCauchyModulus
    (fun n ↦ norm_nonneg (r n)) hQ2r
  intro k n hn
  dsimp only at hn
  have hn1 : Φ (3 * k + 2) ≤ n := (le_max_left _ _).trans hn
  have hn2 : γ₂ (6 * Kp * (k + 1) - 1) ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : lam₂ (3 * k + 2) + 1 ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hstep1 := hΦ' (3 * k + 2) n hn1
  have hstep2 := hQ2β (6 * Kp * (k + 1) - 1) n hn2
  have hstep3 := hr_rate (3 * k + 2) n hn3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hstep1 hstep3
  rw [Real.dist_eq] at hstep2
  have h3k_cast : ((3 * k + 2 : ℕ) : ℝ) + 1 = 3 * ((k : ℝ) + 1) := by push_cast; ring
  rw [h3k_cast] at hstep1 hstep3
  have h6k_pos : 1 ≤ 6 * Kp * (k + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (halpernConst_pos f ρ x₀ p Mabd Mr)) (Nat.succ_pos k)
  have h6k_cast : ((6 * Kp * (k + 1) - 1 : ℕ) : ℝ) + 1 = 6 * (Kp : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast (Nat.sub_add_cancel h6k_pos)
  rw [h6k_cast] at hstep2
  have h1β : 1 - β n ≤ 1 / (6 * (Kp : ℝ) * ((k : ℝ) + 1)) := by
    have hle : 1 - β n ≤ |β n - 1| := by
      rw [← abs_neg, neg_sub]
      exact le_abs_self _
    exact hle.trans hstep2
  have h2Kpβ : 2 * (Kp : ℝ) * (1 - β n) ≤ 1 / (3 * ((k : ℝ) + 1)) := by
    refine (mul_le_mul_of_nonneg_left h1β (by positivity)).trans_eq ?_
    have hKp_ne : (Kp : ℝ) ≠ 0 := by exact_mod_cast (halpernConst_pos f ρ x₀ p Mabd Mr).ne'
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hres := norm_inexactGenHalpern_sub_apply_le_const hT hρ₀ hρ₁ hf hparam hp
    hsum_abd hMabd hsum_r hMr x₀ n
  have hthird :
      1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) =
        1 / ((k : ℝ) + 1) := by
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

end PerturbationAndBridge

/-! ### 3. Main Quantitative Theorems (`\label{thm-t-as-reg-quant-Q1}` &
`\label{thm-t-as-reg-quant-Q1s}`) -/

section MainQuantitative

/-- Quantitative rate of asymptotic regularity `halpernPhi` for an arbitrary residual upper bound
`Mr` (`\label{thm-t-as-reg-quant-Q1}`(i)). -/
theorem inexactGenHalpern_asymptoticRegularity_rate_Q1_of_bound {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd Mr : ℕ} {σ₁ σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1δ : IsRateOfDivergence δ σ₁)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) :
    IsRateOfAsymptoticRegularity (inexactGenHalpern T f α β δ r x₀)
      (halpernPhi ρ (halpernConst f ρ x₀ p Mabd Mr) σ₁ σ₂ θ₁ γ₁ lam₁) := by
  set Kp := halpernConst f ρ x₀ p Mabd Mr
  have hKp_pos : 0 < Kp := halpernConst_pos f ρ x₀ p Mabd Mr
  have hχ := halpern_perturbation_isSeriesCauchyModulus hKp_pos hQ2δ hQ1α hQ1β hQ1r
  have hθ := isRateOfDivergence_one_sub_mul_delta_shift hparam hρ₁ hQ1δ
  have hxu := isRateOfConvergence_xu_add (L := 2 * Kp) (by omega)
    (one_sub_mul_delta_mem hparam hρ₀ hρ₁)
    (fun _ ↦ by positivity)
    (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        norm_inexactGenHalpern_succ_sub_le_two_mul_halpernConst
          hT hρ₀ hρ₁ hf hparam hp hsum_abd hMabd hsum_r hMr x₀ n)
    hθ hχ
    (fun n ↦ by
      simpa only [Nat.add_assoc, add_assoc] using
        norm_inexactGenHalpern_succ_succ_sub_le_const
          hT hρ₀ hρ₁ hf hparam hp hsum_abd hMabd hsum_r hMr x₀ n)
  refine isRateOfAsymptoticRegularity_iff_norm_sub.mpr
    (QuantitativeRates.isRateOfConvergence_mono hxu fun k ↦ ?_)
  have hL_cast :
      2 * ((2 * Kp : ℕ) : ℝ) * ((k : ℝ) + 1) = 4 * (Kp : ℝ) * ((k : ℝ) + 1) := by
    push_cast
    ring
  have hnat_cast :
      ((halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) + 1 +
          Nat.ceil (Real.log (2 * ((2 * Kp : ℕ) : ℝ) * ((k : ℝ) + 1))) : ℕ) : ℝ) =
        (halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ) := by
    rw [hL_cast]
    push_cast
    ring
  rw [hnat_cast]
  have hpos := halpernPhi_pos (Kp := Kp) (σ₂ := σ₂) (θ₁ := θ₁) (γ₁ := γ₁) (lam₁ := lam₁)
    hparam hQ1δ hρ₁ k
  rw [halpernPhi_def] at hpos ⊢
  omega

/-- Theorem `\label{thm-t-as-reg-quant-Q1}` item `\eqref{thm-t-as-reg-quant-Q1-1}`: quantitative
rate of asymptotic regularity `halpernPhi` computed from `(Q0)`--`(Q2 r_n)` with
`M_r = halpernErrBound r lam₂`. -/
theorem inexactGenHalpern_asymptoticRegularity_rate_Q1 {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd : ℕ} {σ₁ σ₂ θ₁ γ₁ lam₁ lam₂ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1δ : IsRateOfDivergence δ σ₁)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hQ2r : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) lam₂) :
    IsRateOfAsymptoticRegularity (inexactGenHalpern T f α β δ r x₀)
      (halpernPhi ρ (halpernConst f ρ x₀ p Mabd (halpernErrBound r lam₂)) σ₁ σ₂ θ₁ γ₁ lam₁) :=
  inexactGenHalpern_asymptoticRegularity_rate_Q1_of_bound x₀ hT hp hρ₀ hρ₁ hf hparam
    hsum_abd hMabd hQ1δ hQ2δ hQ1α hQ1β hQ1r
    (halpernErrBound_spec hQ2r).2.1 (halpernErrBound_spec hQ2r).2.2

/-- Quantitative rate of `T`-asymptotic regularity `halpernPsi` for an arbitrary residual upper
bound `Mr` (`\label{thm-t-as-reg-quant-Q1}`(ii)). -/
theorem inexactGenHalpern_tAsymptoticRegularity_rate_Q1_of_bound {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd Mr : ℕ} {σ₁ σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1δ : IsRateOfDivergence δ σ₁)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ))
    (hQ2β : IsRateOfConvergence β 1 γ₂)
    (hQ2r : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) lam₂) :
    IsRateOfConvergence
      (fun n ↦ ‖inexactGenHalpern T f α β δ r x₀ n -
        T (inexactGenHalpern T f α β δ r x₀ n)‖) 0
      (halpernPsi ρ (halpernConst f ρ x₀ p Mabd Mr) σ₁ σ₂ θ₁ γ₁ lam₁ γ₂ lam₂) := by
  have hΦ := inexactGenHalpern_asymptoticRegularity_rate_Q1_of_bound x₀ hT hp hρ₀ hρ₁ hf hparam
    hsum_abd hMabd hQ1δ hQ2δ hQ1α hQ1β hQ1r hsum_r hMr
  exact QuantitativeRates.isRateOfConvergence_mono
    (tAsymptoticRegularity_of_rate hT hp hρ₀ hρ₁ hf hparam hsum_abd hMabd hsum_r hMr hΦ
      hQ2β hQ2r)
    fun k ↦ (halpernPsi_apply ρ (halpernConst f ρ x₀ p Mabd Mr)
      σ₁ σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ k).symm.le

/-- Theorem `\label{thm-t-as-reg-quant-Q1}` item `\eqref{thm-t-as-reg-quant-Q1-2}`: quantitative
rate of `T`-asymptotic regularity `halpernPsi` computed from `(Q0)`--`(Q2 β_n)` and `(Q2 r_n)` with
`M_r = halpernErrBound r lam₂`. -/
theorem inexactGenHalpern_tAsymptoticRegularity_rate_Q1 {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd : ℕ} {σ₁ σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1δ : IsRateOfDivergence δ σ₁)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hQ2β : IsRateOfConvergence β 1 γ₂)
    (hQ2r : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) lam₂) :
    IsRateOfConvergence
      (fun n ↦ ‖inexactGenHalpern T f α β δ r x₀ n -
        T (inexactGenHalpern T f α β δ r x₀ n)‖) 0
      (halpernPsi ρ (halpernConst f ρ x₀ p Mabd (halpernErrBound r lam₂))
        σ₁ σ₂ θ₁ γ₁ lam₁ γ₂ lam₂) :=
  inexactGenHalpern_tAsymptoticRegularity_rate_Q1_of_bound x₀ hT hp hρ₀ hρ₁ hf hparam
    hsum_abd hMabd hQ1δ hQ2δ hQ1α hQ1β hQ1r
    (halpernErrBound_spec hQ2r).2.1 (halpernErrBound_spec hQ2r).2.2 hQ2β hQ2r

/-- Quantitative rate of asymptotic regularity `halpernPhiStar` for an arbitrary residual upper
bound `Mr` (`\label{thm-t-as-reg-quant-Q1s}`(i)). -/
theorem inexactGenHalpern_asymptoticRegularity_rate_Q1s_of_bound {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd Mr : ℕ} {σ₁Star : ℕ → ℕ → ℕ} {σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - ρ) * δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) :
    IsRateOfAsymptoticRegularity (inexactGenHalpern T f α β δ r x₀)
      (halpernPhiStar (halpernConst f ρ x₀ p Mabd Mr) σ₁Star σ₂ θ₁ γ₁ lam₁) := by
  set Kp := halpernConst f ρ x₀ p Mabd Mr
  have hKp_pos : 0 < Kp := halpernConst_pos f ρ x₀ p Mabd Mr
  have hχ := halpern_perturbation_isSeriesCauchyModulus hKp_pos hQ2δ hQ1α hQ1β hQ1r
  have hxu := QuantitativeRates.isRateOfConvergence_xu_prod (L := 2 * Kp) (by omega)
    (one_sub_mul_delta_mem hparam hρ₀ hρ₁)
    (fun _ ↦ by positivity)
    (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        norm_inexactGenHalpern_succ_sub_le_two_mul_halpernConst
          hT hρ₀ hρ₁ hf hparam hp hsum_abd hMabd hsum_r hMr x₀ n)
    (fun n ↦ by
      simpa only [Nat.add_assoc, add_assoc] using
        norm_inexactGenHalpern_succ_succ_sub_le_const
          hT hρ₀ hρ₁ hf hparam hp hsum_abd hMabd hsum_r hMr x₀ n)
    hχ hQ1sδ
  refine isRateOfAsymptoticRegularity_iff_norm_sub.mpr
    (QuantitativeRates.isRateOfConvergence_mono hxu fun k ↦ ?_)
  rw [halpernPhiStar_apply]
  have hidx : 2 * (2 * Kp) * (k + 1) - 1 = 4 * Kp * (k + 1) - 1 := by ring_nf
  rw [hidx]

/-- Theorem `\label{thm-t-as-reg-quant-Q1s}` item `\eqref{thm-t-as-reg-quant-Q1s-1}`:
quantitative rate of asymptotic regularity `halpernPhiStar` with
`M_r = halpernErrBound r lam₂`. -/
theorem inexactGenHalpern_asymptoticRegularity_rate_Q1s {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd : ℕ} {σ₁Star : ℕ → ℕ → ℕ} {σ₂ θ₁ γ₁ lam₁ lam₂ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - ρ) * δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hQ2r : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) lam₂) :
    IsRateOfAsymptoticRegularity (inexactGenHalpern T f α β δ r x₀)
      (halpernPhiStar (halpernConst f ρ x₀ p Mabd (halpernErrBound r lam₂))
        σ₁Star σ₂ θ₁ γ₁ lam₁) :=
  inexactGenHalpern_asymptoticRegularity_rate_Q1s_of_bound x₀ hT hp hρ₀ hρ₁ hf hparam
    hsum_abd hMabd hQ1sδ hQ2δ hQ1α hQ1β hQ1r
    (halpernErrBound_spec hQ2r).2.1 (halpernErrBound_spec hQ2r).2.2

/-- Quantitative rate of `T`-asymptotic regularity `halpernPsiStar` for an arbitrary residual upper
bound `Mr` (`\label{thm-t-as-reg-quant-Q1s}`(ii)). -/
theorem inexactGenHalpern_tAsymptoticRegularity_rate_Q1s_of_bound {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd Mr : ℕ} {σ₁Star : ℕ → ℕ → ℕ} {σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - ρ) * δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ))
    (hQ2β : IsRateOfConvergence β 1 γ₂)
    (hQ2r : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) lam₂) :
    IsRateOfConvergence
      (fun n ↦ ‖inexactGenHalpern T f α β δ r x₀ n -
        T (inexactGenHalpern T f α β δ r x₀ n)‖) 0
      (halpernPsiStar (halpernConst f ρ x₀ p Mabd Mr) σ₁Star σ₂ θ₁ γ₁ lam₁ γ₂ lam₂) := by
  have hΦ := inexactGenHalpern_asymptoticRegularity_rate_Q1s_of_bound x₀ hT hp hρ₀ hρ₁ hf hparam
    hsum_abd hMabd hQ1sδ hQ2δ hQ1α hQ1β hQ1r hsum_r hMr
  exact QuantitativeRates.isRateOfConvergence_mono
    (tAsymptoticRegularity_of_rate hT hp hρ₀ hρ₁ hf hparam hsum_abd hMabd hsum_r hMr hΦ
      hQ2β hQ2r)
    fun k ↦ (halpernPsiStar_apply (halpernConst f ρ x₀ p Mabd Mr)
      σ₁Star σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ k).symm.le

/-- Theorem `\label{thm-t-as-reg-quant-Q1s}` item `\eqref{thm-t-as-reg-quant-Q1s-2}`:
quantitative rate of `T`-asymptotic regularity `halpernPsiStar` with
`M_r = halpernErrBound r lam₂`. -/
theorem inexactGenHalpern_tAsymptoticRegularity_rate_Q1s {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd : ℕ} {σ₁Star : ℕ → ℕ → ℕ} {σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - ρ) * δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hQ2β : IsRateOfConvergence β 1 γ₂)
    (hQ2r : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) lam₂) :
    IsRateOfConvergence
      (fun n ↦ ‖inexactGenHalpern T f α β δ r x₀ n -
        T (inexactGenHalpern T f α β δ r x₀ n)‖) 0
      (halpernPsiStar (halpernConst f ρ x₀ p Mabd (halpernErrBound r lam₂))
        σ₁Star σ₂ θ₁ γ₁ lam₁ γ₂ lam₂) :=
  inexactGenHalpern_tAsymptoticRegularity_rate_Q1s_of_bound x₀ hT hp hρ₀ hρ₁ hf hparam
    hsum_abd hMabd hQ1sδ hQ2δ hQ1α hQ1β hQ1r
    (halpernErrBound_spec hQ2r).2.1 (halpernErrBound_spec hQ2r).2.2 hQ2β hQ2r

end MainQuantitative

/-! ### 4. Qualitative Theorem (`\label{main-thm-t-as-reg-qualitative}`) -/

section MainQualitative

/-- Theorem `\label{main-thm-t-as-reg-qualitative}`: qualitative asymptotic regularity and
`T`-asymptotic regularity of the inexact generalized Halpern iteration derived from
`inexactGenHalpern_asymptoticRegularity_rate_Q1` / `..._Q1s`. -/
theorem inexactGenHalpern_qualitative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X)
    (hT : LipschitzWith 1 T) (hfix : (Function.fixedPoints T).Nonempty)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hsum_dδ : Summable (fun n ↦ |δ n - δ (n + 1)|))
    (hsum_dα : Summable (fun n ↦ |α n - α (n + 1)|))
    (hsum_dβ : Summable (fun n ↦ |β n - β (n + 1)|))
    (hsum_r : Summable (fun n ↦ ‖r n‖))
    (hsum_dr : Summable (fun n ↦ ‖r n - r (n + 1)‖))
    (hβ : Filter.Tendsto β Filter.atTop (𝓝 1))
    (hδ : ¬ Summable δ ∨
      ∀ m : ℕ, Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m N, (1 - (1 - ρ) * δ (i + 1)))
        Filter.atTop (𝓝 0)) :
    IsAsymptoticallyRegular (inexactGenHalpern T f α β δ r x₀) ∧
      IsTAsymptoticallyRegular T (inexactGenHalpern T f α β δ r x₀) := by
  obtain ⟨p, hp⟩ := hfix
  set Mabd : ℕ := Nat.ceil (∑' n : ℕ, (1 - α n - β n - δ n))
  have hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ) := Nat.le_ceil _
  obtain ⟨σ₂, hQ2δ⟩ := QuantitativeRates.exists_isSeriesCauchyModulus_of_summable hsum_dδ
  obtain ⟨θ₁, hQ1α⟩ := QuantitativeRates.exists_isSeriesCauchyModulus_of_summable hsum_dα
  obtain ⟨γ₁, hQ1β⟩ := QuantitativeRates.exists_isSeriesCauchyModulus_of_summable hsum_dβ
  obtain ⟨lam₁, hQ1r⟩ := QuantitativeRates.exists_isSeriesCauchyModulus_of_summable hsum_dr
  obtain ⟨lam₂, hQ2r⟩ := QuantitativeRates.exists_isSeriesCauchyModulus_of_summable hsum_r
  obtain ⟨γ₂, hQ2β⟩ := QuantitativeRates.exists_isRateOfConvergence_of_tendsto hβ
  rcases hδ with hns | hprod
  · obtain ⟨σ₁, hQ1δ⟩ :=
      QuantitativeRates.exists_isRateOfDivergence_of_not_summable hparam.delta_nonneg hns
    exact ⟨isAsymptoticallyRegular_of_isRateOfAsymptoticRegularity
        (inexactGenHalpern_asymptoticRegularity_rate_Q1 x₀ hT hp hρ₀ hρ₁ hf hparam
          hsum_abd hMabd hQ1δ hQ2δ hQ1α hQ1β hQ1r hQ2r),
      isTAsymptoticallyRegular_of_isRateOfConvergence
        (inexactGenHalpern_tAsymptoticRegularity_rate_Q1 x₀ hT hp hρ₀ hρ₁ hf hparam
          hsum_abd hMabd hQ1δ hQ2δ hQ1α hQ1β hQ1r hQ2β hQ2r)⟩
  · obtain ⟨σ₁Star, hQ1sδ⟩ := QuantitativeRates.isProductDecayModulus_of_tendsto_prod_zero
      (one_sub_mul_delta_mem hparam hρ₀ hρ₁) hprod
    exact ⟨isAsymptoticallyRegular_of_isRateOfAsymptoticRegularity
        (inexactGenHalpern_asymptoticRegularity_rate_Q1s x₀ hT hp hρ₀ hρ₁ hf hparam
          hsum_abd hMabd hQ1sδ hQ2δ hQ1α hQ1β hQ1r hQ2r),
      isTAsymptoticallyRegular_of_isRateOfConvergence
        (inexactGenHalpern_tAsymptoticRegularity_rate_Q1s x₀ hT hp hρ₀ hρ₁ hf hparam
          hsum_abd hMabd hQ1sδ hQ2δ hQ1α hQ1β hQ1r hQ2β hQ2r)⟩

end MainQualitative

end Papers.arxiv_2603_17105
