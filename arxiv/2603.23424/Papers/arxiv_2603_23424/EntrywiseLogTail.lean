module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.SpikeAndLogKernel

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Entrywise Gram Series, Cutoff, and Uniform Tail Bound

This module establishes the series expansion and uniform tail error estimate needed for
Lemma `\ref{lem:entrywise-log}` (`appendices/app-rankone.tex`) in Oleg Alekseev, *Spectral
Structure of the Mixed Hessian of the Dispersionless Toda $\tau$-Function* (`arXiv:2603.23424v2`):

* `gtildeEntry` (`\widetilde G^{(q)}_{j_1j_2}(\zeta)`), `gramTerm`, `mainLogTerm`, and cutoff
  `logCutoff = max (2 * p_{j₂}) (p_{j₂} ^ 2)` (repairing `\eqref{eq:Sm-error}` via
  `raneyCoeff_uniform_expansion_repaired`).
* Subcritical summability `summable_gramTerm`, exact series formulas `gtildeEntry_eq_tsum` and
  `mainLogTerm_hasSum`.
* Elementary harmonic/telescoping/exponential bounds and the uniform tail estimate
  `tailPart_summable_and_bound`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2603_23424

noncomputable section

/-! ### Entrywise Gram series, leading log terms, and cutoff -/

/-- Renormalized Gram matrix entry
`\widetilde G^{(q)}_{j_1 j_2}(\zeta) = G^{(q)}_{j_1 j_2}(\zeta) / (w_{j_1} w_{j_2})`. -/
def gtildeEntry (s q : ℕ) (β ζ : ℝ) (j₁ j₂ : ℕ) : ℝ :=
  unweightedGramEntry s q ζ j₁ j₂ / (blockWeight s q β j₁ * blockWeight s q β j₂)

theorem gtildeEntry_def (s q : ℕ) (β ζ : ℝ) (j₁ j₂ : ℕ) :
    gtildeEntry s q β ζ j₁ j₂ =
      unweightedGramEntry s q ζ j₁ j₂ / (blockWeight s q β j₁ * blockWeight s q β j₂) :=
  rfl

theorem gtildeEntry_symm (s q : ℕ) (β ζ : ℝ) (j₁ j₂ : ℕ) :
    gtildeEntry s q β ζ j₁ j₂ = gtildeEntry s q β ζ j₂ j₁ := by
  simp only [gtildeEntry_def, unweightedGramEntry_def]
  rw [mul_comm (blockWeight s q β j₁) (blockWeight s q β j₂)]
  congr 1
  exact tsum_congr fun k ↦ mul_comm _ _

/-- The `m`-th series summand `U_m(j_1, j_2; \zeta)` of `\widetilde G^{(q)}_{j_1 j_2}(\zeta)`
for `j_1 ≤ j_2` (`appendices/app-rankone.tex`). -/
def gramTerm (s q : ℕ) (β ζ : ℝ) (j₁ j₂ m : ℕ) : ℝ :=
  ((blockIndex s q j₂ + s * m : ℕ) : ℝ) ^ 2 /
    (Real.sqrt ((blockIndex s q j₁ : ℝ) * (blockIndex s q j₂ : ℝ)) *
      blockWeight s q β j₁ * blockWeight s q β j₂) *
    (raneyCoeff s (blockIndex s q j₁ : ℤ) (m + (j₂ - j₁)) : ℝ) *
    (raneyCoeff s (blockIndex s q j₂ : ℤ) m : ℝ) * ζ ^ (2 * m + (j₂ - j₁))

theorem gramTerm_def (s q : ℕ) (β ζ : ℝ) (j₁ j₂ m : ℕ) :
    gramTerm s q β ζ j₁ j₂ m =
      ((blockIndex s q j₂ + s * m : ℕ) : ℝ) ^ 2 /
        (Real.sqrt ((blockIndex s q j₁ : ℝ) * (blockIndex s q j₂ : ℝ)) *
          blockWeight s q β j₁ * blockWeight s q β j₂) *
        (raneyCoeff s (blockIndex s q j₁ : ℤ) (m + (j₂ - j₁)) : ℝ) *
        (raneyCoeff s (blockIndex s q j₂ : ℤ) m : ℝ) * ζ ^ (2 * m + (j₂ - j₁)) :=
  rfl

theorem gramTerm_nonneg {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (j₁ j₂ m : ℕ) : 0 ≤ gramTerm s q β ζ j₁ j₂ m := by
  rw [gramTerm_def]
  have hw1 := (blockWeight_pos hs hq β j₁).le
  have hw2 := (blockWeight_pos hs hq β j₂).le
  have hr1 : (0 : ℝ) ≤ raneyCoeff s (blockIndex s q j₁ : ℤ) (m + (j₂ - j₁)) := by
    exact_mod_cast raneyCoeff_natCast_nonneg s (blockIndex s q j₁) (m + (j₂ - j₁))
  have hr2 : (0 : ℝ) ≤ raneyCoeff s (blockIndex s q j₂ : ℤ) m := by
    exact_mod_cast raneyCoeff_natCast_nonneg s (blockIndex s q j₂) m
  positivity

/-- Leading logarithmic-series summand
`\widetilde d^{(q)}_{j_1} \widetilde d^{(q)}_{j_2} \eta^\Delta \eta^{2m} / (m + 1)`. -/
def mainLogTerm (s q : ℕ) (β ζ : ℝ) (j₁ j₂ m : ℕ) : ℝ :=
  weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
    (ζ / zetaC s) ^ (j₂ - j₁) * ((ζ / zetaC s) ^ 2) ^ m / ((m + 1 : ℕ) : ℝ)

theorem mainLogTerm_def (s q : ℕ) (β ζ : ℝ) (j₁ j₂ m : ℕ) :
    mainLogTerm s q β ζ j₁ j₂ m =
      weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
        (ζ / zetaC s) ^ (j₂ - j₁) * ((ζ / zetaC s) ^ 2) ^ m / ((m + 1 : ℕ) : ℝ) :=
  rfl

/-- Cutoff index `N_0 = \max(2 p_{j_2}, p_{j_2}^2)` separating the middle log-envelope from the
uniform tail. -/
def logCutoff (s q j₂ : ℕ) : ℕ :=
  max (2 * blockIndex s q j₂) (blockIndex s q j₂ ^ 2)

theorem logCutoff_def (s q j₂ : ℕ) :
    logCutoff s q j₂ = max (2 * blockIndex s q j₂) (blockIndex s q j₂ ^ 2) :=
  rfl

theorem two_le_logCutoff {s q : ℕ} (hq : 1 ≤ q) (j₂ : ℕ) : 2 ≤ logCutoff s q j₂ := by
  have hp : 1 ≤ blockIndex s q j₂ := blockIndex_pos s hq j₂
  rw [logCutoff_def]
  exact le_trans (by omega) (le_max_left _ _)

theorem two_mul_le_logCutoff (s q j₂ : ℕ) : 2 * blockIndex s q j₂ ≤ logCutoff s q j₂ := by
  rw [logCutoff_def]
  exact le_max_left _ _

theorem sq_le_logCutoff (s q j₂ : ℕ) : blockIndex s q j₂ ^ 2 ≤ logCutoff s q j₂ := by
  rw [logCutoff_def]
  exact le_max_right _ _

theorem eta_nonneg_le_one {s : ℕ} (hs : 2 ≤ s) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ zetaC s) :
    0 ≤ ζ / zetaC s ∧ ζ / zetaC s ≤ 1 :=
  ⟨div_nonneg hζ0 (zetaC_pos hs).le, (div_le_one (zetaC_pos hs)).mpr hζ⟩

theorem inv_zetaC_mul_zeta_pow (s : ℕ) (ζ : ℝ) (m Δ : ℕ) :
    (zetaC s)⁻¹ ^ (m + Δ) * (zetaC s)⁻¹ ^ m * ζ ^ (2 * m + Δ) =
      (ζ / zetaC s) ^ Δ * ((ζ / zetaC s) ^ 2) ^ m := by
  calc
    (zetaC s)⁻¹ ^ (m + Δ) * (zetaC s)⁻¹ ^ m * ζ ^ (2 * m + Δ)
      = (zetaC s)⁻¹ ^ (2 * m + Δ) * ζ ^ (2 * m + Δ) := by
        rw [← pow_add, show m + Δ + m = 2 * m + Δ by omega]
    _ = ((zetaC s)⁻¹ * ζ) ^ (2 * m + Δ) := (mul_pow _ _ _).symm
    _ = (ζ / zetaC s) ^ (2 * m + Δ) := by rw [mul_comm, div_eq_mul_inv]
    _ = (ζ / zetaC s) ^ Δ * ((ζ / zetaC s) ^ 2) ^ m := by
        rw [pow_add, pow_mul, mul_comm]

private lemma gramTerm_subcritical_bound {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ C : ℝ}
    (hC : 0 ≤ C) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ zetaC s)
    (hbd : ∀ p m : ℕ, 1 ≤ p → (raneyCoeff s (p : ℤ) m : ℝ) ≤
      C * p * MVal s ^ p * (zetaC s)⁻¹ ^ m * ((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2))
    (j₁ j₂ m : ℕ) :
    gramTerm s q β ζ j₁ j₂ m ≤
      (((blockIndex s q j₂ + s : ℕ) : ℝ) ^ 2 * C ^ 2 * (blockIndex s q j₁ : ℝ) *
        (blockIndex s q j₂ : ℝ) * MVal s ^ blockIndex s q j₁ * MVal s ^ blockIndex s q j₂ /
        (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
          blockWeight s q β j₁ * blockWeight s q β j₂)) *
        ((m + 1 : ℕ) : ℝ) ^ 2 * ((ζ / zetaC s) ^ 2) ^ m := by
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hp1 : 1 ≤ blockIndex s q j₁ := blockIndex_pos s hq j₁
  have hp2 : 1 ≤ blockIndex s q j₂ := blockIndex_pos s hq j₂
  have ⟨hη0, hη1⟩ := eta_nonneg_le_one hs hζ0 hζ
  have hw1 : 0 < blockWeight s q β j₁ := blockWeight_pos hs hq β j₁
  have hw2 : 0 < blockWeight s q β j₂ := blockWeight_pos hs hq β j₂
  have hr1 := hbd (blockIndex s q j₁) (m + (j₂ - j₁)) hp1
  have hr2 := hbd (blockIndex s q j₂) m hp2
  have hr1_nn : (0 : ℝ) ≤ raneyCoeff s (blockIndex s q j₁ : ℤ) (m + (j₂ - j₁)) := by
    exact_mod_cast raneyCoeff_natCast_nonneg s (blockIndex s q j₁) (m + (j₂ - j₁))
  have hr2_nn : (0 : ℝ) ≤ raneyCoeff s (blockIndex s q j₂ : ℤ) m := by
    exact_mod_cast raneyCoeff_natCast_nonneg s (blockIndex s q j₂) m
  have hp2m : ((blockIndex s q j₂ + s * m : ℕ) : ℝ) ≤
      ((blockIndex s q j₂ + s : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    push_cast; nlinarith
  have hrpow_le_one : ∀ k : ℕ, ((1 + k : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤ 1 := fun k ↦ by
    have hge : (1 : ℝ) ≤ ((1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + k)
    rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hge (by norm_num))
  have h1 : ((blockIndex s q j₂ + s * m : ℕ) : ℝ) ^ 2 ≤
      ((blockIndex s q j₂ + s : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hp2m 2
  have hηΔ : (ζ / zetaC s) ^ (j₂ - j₁) ≤ 1 := pow_le_one₀ hη0 hη1
  have hp1r : (0 : ℝ) ≤ blockIndex s q j₁ := Nat.cast_nonneg _
  have hp2r : (0 : ℝ) ≤ blockIndex s q j₂ := Nat.cast_nonneg _
  have hMr : 0 ≤ MVal s := (MVal_pos hs).le
  have hinvzc : 0 ≤ (zetaC s)⁻¹ := (inv_pos.mpr hzc).le
  have hK0 : 0 ≤ ((blockIndex s q j₂ + s : ℕ) : ℝ) ^ 2 * C ^ 2 * (blockIndex s q j₁ : ℝ) *
      (blockIndex s q j₂ : ℝ) * MVal s ^ blockIndex s q j₁ * MVal s ^ blockIndex s q j₂ /
      (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
        blockWeight s q β j₁ * blockWeight s q β j₂) := by
    have hden : 0 < Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
        blockWeight s q β j₁ * blockWeight s q β j₂ := by
      have : 0 < (blockIndex s q j₁ : ℝ) := Nat.cast_pos.mpr hp1
      have : 0 < (blockIndex s q j₂ : ℝ) := Nat.cast_pos.mpr hp2
      positivity
    positivity
  rw [gramTerm_def]
  calc
    ((blockIndex s q j₂ + s * m : ℕ) : ℝ) ^ 2 /
        (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
          blockWeight s q β j₁ * blockWeight s q β j₂) *
        (raneyCoeff s (blockIndex s q j₁ : ℤ) (m + (j₂ - j₁)) : ℝ) *
        (raneyCoeff s (blockIndex s q j₂ : ℤ) m : ℝ) * ζ ^ (2 * m + (j₂ - j₁))
      ≤ (((blockIndex s q j₂ + s : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) /
          (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
            blockWeight s q β j₁ * blockWeight s q β j₂) *
          (C * blockIndex s q j₁ * MVal s ^ blockIndex s q j₁ *
            (zetaC s)⁻¹ ^ (m + (j₂ - j₁)) * 1) *
          (C * blockIndex s q j₂ * MVal s ^ blockIndex s q j₂ * (zetaC s)⁻¹ ^ m * 1) *
          ζ ^ (2 * m + (j₂ - j₁)) := by
          have hpow_nn : 0 ≤ ζ ^ (2 * m + (j₂ - j₁)) := pow_nonneg hζ0 _
          have hb1 : (raneyCoeff s (blockIndex s q j₁ : ℤ) (m + (j₂ - j₁)) : ℝ) ≤
              C * blockIndex s q j₁ * MVal s ^ blockIndex s q j₁ *
                (zetaC s)⁻¹ ^ (m + (j₂ - j₁)) * 1 :=
            hr1.trans (mul_le_mul_of_nonneg_left (hrpow_le_one _) (by positivity))
          have hb2 : (raneyCoeff s (blockIndex s q j₂ : ℤ) m : ℝ) ≤
              C * blockIndex s q j₂ * MVal s ^ blockIndex s q j₂ * (zetaC s)⁻¹ ^ m * 1 :=
            hr2.trans (mul_le_mul_of_nonneg_left (hrpow_le_one _) (by positivity))
          gcongr
    _ = (((blockIndex s q j₂ + s : ℕ) : ℝ) ^ 2 * C ^ 2 * (blockIndex s q j₁ : ℝ) *
          (blockIndex s q j₂ : ℝ) * MVal s ^ blockIndex s q j₁ * MVal s ^ blockIndex s q j₂ /
          (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
            blockWeight s q β j₁ * blockWeight s q β j₂)) * ((m + 1 : ℕ) : ℝ) ^ 2 *
          ((zetaC s)⁻¹ ^ (m + (j₂ - j₁)) * (zetaC s)⁻¹ ^ m * ζ ^ (2 * m + (j₂ - j₁))) := by
          ring
    _ = (((blockIndex s q j₂ + s : ℕ) : ℝ) ^ 2 * C ^ 2 * (blockIndex s q j₁ : ℝ) *
          (blockIndex s q j₂ : ℝ) * MVal s ^ blockIndex s q j₁ * MVal s ^ blockIndex s q j₂ /
          (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
            blockWeight s q β j₁ * blockWeight s q β j₂)) * ((m + 1 : ℕ) : ℝ) ^ 2 *
          ((ζ / zetaC s) ^ (j₂ - j₁) * ((ζ / zetaC s) ^ 2) ^ m) := by
          rw [inv_zetaC_mul_zeta_pow]
    _ = ((((blockIndex s q j₂ + s : ℕ) : ℝ) ^ 2 * C ^ 2 * (blockIndex s q j₁ : ℝ) *
          (blockIndex s q j₂ : ℝ) * MVal s ^ blockIndex s q j₁ * MVal s ^ blockIndex s q j₂ /
          (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
            blockWeight s q β j₁ * blockWeight s q β j₂)) * ((m + 1 : ℕ) : ℝ) ^ 2 *
          ((ζ / zetaC s) ^ 2) ^ m) * (ζ / zetaC s) ^ (j₂ - j₁) := by ring
    _ ≤ ((((blockIndex s q j₂ + s : ℕ) : ℝ) ^ 2 * C ^ 2 * (blockIndex s q j₁ : ℝ) *
          (blockIndex s q j₂ : ℝ) * MVal s ^ blockIndex s q j₁ * MVal s ^ blockIndex s q j₂ /
          (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
            blockWeight s q β j₁ * blockWeight s q β j₂)) * ((m + 1 : ℕ) : ℝ) ^ 2 *
          ((ζ / zetaC s) ^ 2) ^ m) * 1 := by
          have : 0 ≤ (((blockIndex s q j₂ + s : ℕ) : ℝ) ^ 2 * C ^ 2 * (blockIndex s q j₁ : ℝ) *
              (blockIndex s q j₂ : ℝ) * MVal s ^ blockIndex s q j₁ * MVal s ^ blockIndex s q j₂ /
              (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
                blockWeight s q β j₁ * blockWeight s q β j₂)) * ((m + 1 : ℕ) : ℝ) ^ 2 *
              ((ζ / zetaC s) ^ 2) ^ m := by positivity
          gcongr
    _ = _ := mul_one _

theorem summable_gramTerm {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) (j₁ j₂ : ℕ) :
    Summable (gramTerm s q β ζ j₁ j₂) := by
  obtain ⟨C, hC, _, hbd⟩ := raneyCoeff_uniform_bound hs
  let K : ℝ := ((blockIndex s q j₂ + s : ℕ) : ℝ) ^ 2 * C ^ 2 * (blockIndex s q j₁ : ℝ) *
    (blockIndex s q j₂ : ℝ) * MVal s ^ blockIndex s q j₁ * MVal s ^ blockIndex s q j₂ /
    (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
      blockWeight s q β j₁ * blockWeight s q β j₂)
  have hK : 0 ≤ K := by
    have hp1 : 0 ≤ (blockIndex s q j₁ : ℝ) := Nat.cast_nonneg _
    have hp2 : 0 ≤ (blockIndex s q j₂ : ℝ) := Nat.cast_nonneg _
    have hM := (MVal_pos hs).le
    have hw1 := (blockWeight_pos hs hq β j₁).le
    have hw2 := (blockWeight_pos hs hq β j₂).le
    dsimp only [K]; positivity
  let r : ℝ := (ζ / zetaC s) ^ 2
  have hη0 : 0 ≤ ζ / zetaC s := div_nonneg hζ0 (zetaC_pos hs).le
  have hη1 : ζ / zetaC s < 1 := (div_lt_one (zetaC_pos hs)).mpr hζ
  have hr_lt : r < 1 := pow_lt_one₀ hη0 hη1 two_ne_zero
  have hnorm_lt : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hs0 : Summable fun m : ℕ ↦ r ^ m := summable_geometric_of_lt_one (sq_nonneg _) hr_lt
  have hs2 : Summable fun m : ℕ ↦ (m : ℝ) ^ 2 * r ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm_lt
  have hmaj : Summable fun m : ℕ ↦ K * (2 * ((m : ℝ) ^ 2 * r ^ m) + 2 * r ^ m) :=
    ((hs2.mul_left 2).add (hs0.mul_left 2)).mul_left K
  refine hmaj.of_nonneg_of_le (gramTerm_nonneg hs hq hζ0 j₁ j₂) fun m ↦ ?_
  have hbd' := gramTerm_subcritical_bound hs hq hC.le hζ0 hζ.le hbd j₁ j₂ m (β := β)
  have hm_sq : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 + 2 := by
    push_cast; nlinarith [sq_nonneg ((m : ℝ) - 1)]
  calc
    gramTerm s q β ζ j₁ j₂ m ≤ K * ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m := hbd'
    _ ≤ K * (2 * (m : ℝ) ^ 2 + 2) * r ^ m := by
      have : 0 ≤ r ^ m := pow_nonneg (sq_nonneg _) m
      gcongr
    _ = K * (2 * ((m : ℝ) ^ 2 * r ^ m) + 2 * r ^ m) := by ring

theorem gtildeEntry_eq_tsum {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (j₁ j₂ : ℕ) (h12 : j₁ ≤ j₂) :
    gtildeEntry s q β ζ j₁ j₂ = ∑' m : ℕ, gramTerm s q β ζ j₁ j₂ m := by
  rw [gtildeEntry_def, unweightedGramEntry_eq_tsum (by omega) hq ζ h12, ← tsum_div_const]
  refine tsum_congr fun m ↦ ?_
  rw [gramTerm_def]
  ring

theorem mainLogTerm_hasSum {s q : ℕ} (hs : 2 ≤ s) {β ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) :
    Summable (mainLogTerm s q β ζ j₁ j₂) ∧
      ∑' m : ℕ, mainLogTerm s q β ζ j₁ j₂ m =
        (logSpike s ζ + logGapRem s ζ) * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂ := by
  have hη0 : 0 ≤ ζ / zetaC s := div_nonneg hζ0 (zetaC_pos hs).le
  have hη1 : ζ / zetaC s < 1 := (div_lt_one (zetaC_pos hs)).mpr hζ
  have hsq_lt : (ζ / zetaC s) ^ 2 < 1 := pow_lt_one₀ hη0 hη1 two_ne_zero
  have hsum_base : Summable fun m : ℕ ↦ ((ζ / zetaC s) ^ 2) ^ m / ((m + 1 : ℕ) : ℝ) := by
    refine (summable_geometric_of_lt_one (sq_nonneg _) hsq_lt).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    exact div_le_self (pow_nonneg (sq_nonneg _) m) hm
  let c : ℝ := weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
    (ζ / zetaC s) ^ (j₂ - j₁)
  have hsum_m : Summable (mainLogTerm s q β ζ j₁ j₂) := by
    refine (hsum_base.mul_left c).congr fun m ↦ ?_
    rw [mainLogTerm_def, mul_div_assoc']
  refine ⟨hsum_m, ?_⟩
  have hts : ∑' m : ℕ, mainLogTerm s q β ζ j₁ j₂ m =
      c * ∑' m : ℕ, ((ζ / zetaC s) ^ 2) ^ m / ((m + 1 : ℕ) : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [mainLogTerm_def, mul_div_assoc']
  have hΔ : Int.natAbs ((j₁ : ℤ) - j₂) = j₂ - j₁ := by omega
  rw [hts, tsum_inv_mul_logSpike_eq_add hs hζ0 hζ, toeplitzKernel_def, hΔ]
  dsimp only [c]
  ring

/-! ### Elementary summation/analytic helpers and uniform tail bound -/

theorem telescoping_inv_mul_tail {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)))
      (1 / (N : ℝ)) := by
  have htel : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (1 : ℝ) / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)) =
        1 / (N : ℝ) - 1 / ((N + M : ℕ) : ℝ) := fun M ↦ by
    have hsplit : ∀ k : ℕ,
        (1 : ℝ) / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)) =
          1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ) := fun k ↦ by
      have hk1 : ((N + k : ℕ) : ℝ) ≠ 0 := by positivity
      have hk2 : ((N + (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.add_assoc N k 1]
      field_simp [hk1, hk2]
      push_cast; ring
    simp_rw [hsplit]
    rw [Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((N + k : ℕ) : ℝ)) M, add_zero]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  simp_rw [htel]
  have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((N + M : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦ (one_div (n : ℝ)).symm
    exact ((tendsto_add_atTop_iff_nat N).mpr h1).congr fun M ↦ by simp [add_comm]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / (N : ℝ)))).sub hinv

theorem inv_nat_sq_tail_summable_and_tsum {N₀ : ℕ} (hN : 2 ≤ N₀) :
    Summable (fun m : ℕ ↦ (1 : ℝ) / ((N₀ + m : ℕ) : ℝ) ^ 2) ∧
      ∑' m : ℕ, (1 : ℝ) / ((N₀ + m : ℕ) : ℝ) ^ 2 ≤ 1 / ((N₀ - 1 : ℕ) : ℝ) := by
  have hsum2_base := (telescoping_inv_mul_tail (by omega : 1 ≤ N₀ - 1)).summable
  have hpt : ∀ m : ℕ, (1 : ℝ) / ((N₀ + m : ℕ) : ℝ) ^ 2 ≤
      (1 : ℝ) / (((N₀ - 1 + m : ℕ) : ℝ) * ((N₀ - 1 + m + 1 : ℕ) : ℝ)) := fun m ↦ by
    have hpos1 : (0 : ℝ) < ((N₀ - 1 + m : ℕ) : ℝ) * ((N₀ - 1 + m + 1 : ℕ) : ℝ) := by
      have : 1 ≤ N₀ - 1 + m := by omega
      positivity
    have hle1 : ((N₀ - 1 + m : ℕ) : ℝ) ≤ ((N₀ + m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N₀ - 1 + m ≤ N₀ + m)
    have hle : ((N₀ - 1 + m : ℕ) : ℝ) * ((N₀ - 1 + m + 1 : ℕ) : ℝ) ≤
        ((N₀ + m : ℕ) : ℝ) ^ 2 := by
      have h1 : N₀ - 1 + m + 1 = N₀ + m := by omega
      rw [h1, sq]
      exact mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_left zero_le_one hpos1 hle
  have hsum2 : Summable fun m : ℕ ↦ (1 : ℝ) / ((N₀ + m : ℕ) : ℝ) ^ 2 :=
    hsum2_base.of_nonneg_of_le (fun _ ↦ by positivity) hpt
  refine ⟨hsum2, ?_⟩
  calc
    ∑' m : ℕ, (1 : ℝ) / ((N₀ + m : ℕ) : ℝ) ^ 2
      ≤ ∑' m : ℕ, (1 : ℝ) / (((N₀ - 1 + m : ℕ) : ℝ) * ((N₀ - 1 + m + 1 : ℕ) : ℝ)) :=
        hsum2.tsum_le_tsum hpt hsum2_base
    _ = 1 / ((N₀ - 1 : ℕ) : ℝ) := (telescoping_inv_mul_tail (by omega : 1 ≤ N₀ - 1)).tsum_eq

theorem harmonic_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range N, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < k + 1 := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have heq : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      rw [heq] at hlog
      push_cast at hlog ⊢
      linarith
    calc
      (∑ m ∈ Finset.range k, (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) + 1 / ((k + 1 : ℕ) : ℝ)
        ≤ (1 + Real.log (k : ℝ)) + (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by gcongr
      _ = 1 + Real.log ((k + 1 : ℕ) : ℝ) := by ring

theorem sq_mul_exp_neg_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-c * x) ≤ 2 / c ^ 2 := by
  have hsq : (c * x) ^ 2 / 2 ≤ Real.exp (c * x) := by
    have h := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hx) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    have : 0 ≤ 1 + c * x := by positivity
    linarith
  have hexp_pos : 0 < Real.exp (c * x) := Real.exp_pos _
  rw [neg_mul, Real.exp_neg]
  have heq : x ^ 2 * (Real.exp (c * x))⁻¹ = (x ^ 2) / Real.exp (c * x) := by ring
  rw [heq, div_le_iff₀ hexp_pos]
  calc
    x ^ 2 = (2 / c ^ 2) * ((c * x) ^ 2 / 2) := by field_simp [hc.ne']
    _ ≤ (2 / c ^ 2) * Real.exp (c * x) := by gcongr

theorem mul_inv_MVal_pow_le {s : ℕ} (hs : 2 ≤ s) (p : ℕ) :
    (p : ℝ) / MVal s ^ p ≤ 1 / Real.log (MVal s) := by
  have hM1 : 1 < MVal s := one_lt_MVal hs
  have hlogM : 0 < Real.log (MVal s) := Real.log_pos hM1
  have hM_pos : 0 < MVal s := MVal_pos hs
  have hexp : MVal s ^ p = Real.exp ((p : ℝ) * Real.log (MVal s)) := by
    rw [Real.exp_nat_mul, Real.exp_log hM_pos]
  have hlin : (p : ℝ) * Real.log (MVal s) + 1 ≤ Real.exp ((p : ℝ) * Real.log (MVal s)) :=
    Real.add_one_le_exp _
  rw [hexp, div_le_div_iff₀ (Real.exp_pos _) hlogM]
  nlinarith

private lemma prod_four_sub_one_bound {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ C₂ C₃ C₄ r : ℝ}
    (ha₁ : |a₁ - 1| ≤ b₁ * r) (ha₂ : |a₂ - 1| ≤ b₂ * r)
    (ha₃ : |a₃ - 1| ≤ b₃ * r) (ha₄ : |a₄ - 1| ≤ b₄ * r)
    (hc₂ : |a₂| ≤ C₂) (hc₃ : |a₃| ≤ C₃) (hc₄ : |a₄| ≤ C₄)
    (hr : 0 ≤ r) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) :
    |a₁ * a₂ * a₃ * a₄ - 1| ≤ (b₁ * C₂ * C₃ * C₄ + b₂ * C₃ * C₄ + b₃ * C₄ + b₄) * r := by
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans hc₂
  have hC₃ : 0 ≤ C₃ := (abs_nonneg _).trans hc₃
  have hC₄ : 0 ≤ C₄ := (abs_nonneg _).trans hc₄
  have hb₁r : 0 ≤ b₁ * r := (abs_nonneg _).trans ha₁
  have id4 : a₁ * a₂ * a₃ * a₄ - 1 =
      (a₁ - 1) * (a₂ * a₃ * a₄) + (a₂ - 1) * (a₃ * a₄) + (a₃ - 1) * a₄ + (a₄ - 1) := by ring
  rw [id4]
  have htri :
      |(a₁ - 1) * (a₂ * a₃ * a₄) + (a₂ - 1) * (a₃ * a₄) + (a₃ - 1) * a₄ + (a₄ - 1)| ≤
        |(a₁ - 1) * (a₂ * a₃ * a₄)| + |(a₂ - 1) * (a₃ * a₄)| + |(a₃ - 1) * a₄| + |a₄ - 1| := by
    have t1 := abs_add_le ((a₁ - 1) * (a₂ * a₃ * a₄) + (a₂ - 1) * (a₃ * a₄) + (a₃ - 1) * a₄)
      (a₄ - 1)
    have t2 := abs_add_le ((a₁ - 1) * (a₂ * a₃ * a₄) + (a₂ - 1) * (a₃ * a₄)) ((a₃ - 1) * a₄)
    have t3 := abs_add_le ((a₁ - 1) * (a₂ * a₃ * a₄)) ((a₂ - 1) * (a₃ * a₄))
    linarith
  have p1 : |(a₁ - 1) * (a₂ * a₃ * a₄)| ≤ b₁ * C₂ * C₃ * C₄ * r := by
    rw [abs_mul, abs_mul, abs_mul]
    calc
      |a₁ - 1| * (|a₂| * |a₃| * |a₄|) ≤ (b₁ * r) * (C₂ * C₃ * C₄) := by
        have hC23 : 0 ≤ C₂ * C₃ := mul_nonneg hC₂ hC₃
        gcongr
      _ = b₁ * C₂ * C₃ * C₄ * r := by ring
  have p2 : |(a₂ - 1) * (a₃ * a₄)| ≤ b₂ * C₃ * C₄ * r := by
    rw [abs_mul, abs_mul]
    calc
      |a₂ - 1| * (|a₃| * |a₄|) ≤ (b₂ * r) * (C₃ * C₄) := by gcongr
      _ = b₂ * C₃ * C₄ * r := by ring
  have p3 : |(a₃ - 1) * a₄| ≤ b₃ * C₄ * r := by
    rw [abs_mul]
    calc
      |a₃ - 1| * |a₄| ≤ (b₃ * r) * C₄ := by gcongr
      _ = b₃ * C₄ * r := by ring
  linarith

theorem tail_diff_bound {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} :
    ∃ K_tail > 0, ∀ {ζ : ℝ}, 0 ≤ ζ → ζ ≤ zetaC s →
      ∀ {j₁ j₂ m : ℕ}, j₁ ≤ j₂ → logCutoff s q j₂ ≤ m →
        |gramTerm s q β ζ j₁ j₂ m - mainLogTerm s q β ζ j₁ j₂ m| ≤
          weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
            (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) +
              K_tail * (blockIndex s q j₂ : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
  obtain ⟨CR, hCR, hCR_bd⟩ := raneyCoeff_uniform_expansion_repaired hs
  let K_tail : ℝ := 3 * (1 + CR) ^ 3 + 2 * (1 + CR) ^ 2 + CR * (1 + CR) + CR
  refine ⟨K_tail, by positivity, fun {ζ} hζ0 hζ {j₁ j₂ m} h12 hmN ↦ ?_⟩
  let p₁ := blockIndex s q j₁
  let p₂ := blockIndex s q j₂
  let Δ := j₂ - j₁
  let η := ζ / zetaC s
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hp1 : 1 ≤ p₁ := blockIndex_pos s hq j₁
  have hp2 : 1 ≤ p₂ := blockIndex_pos s hq j₂
  have hp1_le_p2 : p₁ ≤ p₂ := by
    dsimp only [p₁, p₂]
    rw [blockIndex_def, blockIndex_def]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right s h12) q
  have hΔ_le_p2 : Δ ≤ p₂ := by
    dsimp only [p₂, Δ]
    rw [blockIndex_def]
    have hs1 : 1 ≤ s := by omega
    have : j₂ - j₁ ≤ j₂ := Nat.sub_le j₂ j₁
    have : j₂ ≤ j₂ * s := Nat.le_mul_of_pos_right j₂ hs1
    omega
  have hm_ge_2p2 : 2 * p₂ ≤ m := (two_mul_le_logCutoff s q j₂).trans hmN
  have hm_ge_sq : p₂ ^ 2 ≤ m := (sq_le_logCutoff s q j₂).trans hmN
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hmΔ_pos : (0 : ℝ) < ((m + Δ : ℕ) : ℝ) := by positivity
  have hp2_pos : (0 : ℝ) < p₂ := Nat.cast_pos.mpr hp2
  have hs_pos : (0 : ℝ) < s := by positivity
  have ⟨hη0, hη1⟩ := eta_nonneg_le_one hs hζ0 hζ
  have hd1 := weightedSpikeVecCoeff_pos hs hq β j₁
  have hd2 := weightedSpikeVecCoeff_pos hs hq β j₂
  let d12 : ℝ := weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂
  have hd12_eq : d12 = (s : ℝ) ^ 2 * raneyAmp s p₁ * raneyAmp s p₂ /
      (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂) := by
    dsimp only [d12, p₁, p₂]
    rw [weightedSpikeVecCoeff_def, weightedSpikeVecCoeff_def, spikeAmp_def, spikeAmp_def,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    ring
  let a₁ : ℝ := (1 + (p₂ : ℝ) / ((s : ℝ) * m)) ^ 2
  let a₂ : ℝ := ((m : ℝ) / ((m + Δ : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)
  let b1 : ℝ := raneyAmp s p₁ * (zetaC s)⁻¹ ^ (m + Δ) * ((m + Δ : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)
  let b2 : ℝ := raneyAmp s p₂ * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2)
  let a₃ : ℝ := (raneyCoeff s (p₁ : ℤ) (m + Δ) : ℝ) / b1
  let a₄ : ℝ := (raneyCoeff s (p₂ : ℤ) m : ℝ) / b2
  have hA1_pos := raneyAmp_pos hs hp1
  have hA2_pos := raneyAmp_pos hs hp2
  have hb1_ne : b1 ≠ 0 := by have := (inv_pos.mpr hzc).ne'; dsimp only [b1]; positivity
  have hb2_ne : b2 ≠ 0 := by have := (inv_pos.mpr hzc).ne'; dsimp only [b2]; positivity
  have hgram_eq : gramTerm s q β ζ j₁ j₂ m =
      d12 * η ^ Δ * (η ^ 2) ^ m / (m : ℝ) * (a₁ * a₂ * a₃ * a₄) := by
    have hr1 : (raneyCoeff s (p₁ : ℤ) (m + Δ) : ℝ) = a₃ * b1 := by
      dsimp only [a₃]; field_simp [hb1_ne]
    have hr2 : (raneyCoeff s (p₂ : ℤ) m : ℝ) = a₄ * b2 := by
      dsimp only [a₄]; field_simp [hb2_ne]
    have hp2_fac : ((p₂ + s * m : ℕ) : ℝ) ^ 2 = (s : ℝ) ^ 2 * (m : ℝ) ^ 2 * a₁ := by
      dsimp only [a₁]; push_cast; field_simp [hs_pos.ne', hm_pos.ne']; ring
    have hrpow_fac : (m : ℝ) ^ 2 * ((m + Δ : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) *
        (m : ℝ) ^ (-(3 : ℝ) / 2) = (1 / (m : ℝ)) * a₂ := by
      dsimp only [a₂]
      rw [Real.div_rpow hm_pos.le hmΔ_pos.le,
        show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring,
        Real.rpow_neg hmΔ_pos.le, Real.rpow_neg hm_pos.le]
      have hmr : (m : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ^ ((3 : ℝ) / 2) = (m : ℝ) ^ (3 : ℝ) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have hm_pow3 : (m : ℝ) ^ (3 : ℝ) = (m : ℝ) ^ (3 : ℕ) := Real.rpow_natCast m 3
      have hden1 : ((m + Δ : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
      have hden2 : (m : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
      calc
        (m : ℝ) ^ 2 * (((m + Δ : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ((m : ℝ) ^ ((3 : ℝ) / 2))⁻¹
          = (m : ℝ) ^ 2 * ((m : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
              (((m + Δ : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by ring
        _ = ((m : ℝ) ^ 2 * (m : ℝ) ^ ((3 : ℝ) / 2)) /
              (((m : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ^ ((3 : ℝ) / 2)) *
                ((m + Δ : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by field_simp [hden1, hden2]
        _ = (m : ℝ) ^ 2 * (m : ℝ) ^ ((3 : ℝ) / 2) /
              ((m : ℝ) ^ (3 : ℕ) * ((m + Δ : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by rw [hmr, hm_pow3]
        _ = (1 / (m : ℝ)) * ((m : ℝ) ^ ((3 : ℝ) / 2) / ((m + Δ : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
              field_simp [hm_pos.ne', hden1]
    rw [gramTerm_def]
    dsimp only [p₁, p₂, Δ] at hr1 hr2 hp2_fac
    calc
      ((blockIndex s q j₂ + s * m : ℕ) : ℝ) ^ 2 /
          (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
            blockWeight s q β j₁ * blockWeight s q β j₂) *
          (raneyCoeff s (blockIndex s q j₁ : ℤ) (m + (j₂ - j₁)) : ℝ) *
          (raneyCoeff s (blockIndex s q j₂ : ℤ) m : ℝ) * ζ ^ (2 * m + (j₂ - j₁))
        = ((s : ℝ) ^ 2 * (m : ℝ) ^ 2 * a₁) /
            (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂) *
            (a₃ * b1) * (a₄ * b2) * ζ ^ (2 * m + Δ) := by
          rw [hr1, hr2, hp2_fac]
      _ = ((s : ℝ) ^ 2 * raneyAmp s p₁ * raneyAmp s p₂ /
              (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂)) *
            ((zetaC s)⁻¹ ^ (m + Δ) * (zetaC s)⁻¹ ^ m * ζ ^ (2 * m + Δ)) *
            ((m : ℝ) ^ 2 * ((m + Δ : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) *
              (m : ℝ) ^ (-(3 : ℝ) / 2)) * (a₁ * a₃ * a₄) := by
            dsimp only [b1, b2]; ring
      _ = d12 * (η ^ Δ * (η ^ 2) ^ m) * ((1 / (m : ℝ)) * a₂) * (a₁ * a₃ * a₄) := by
            rw [← hd12_eq, inv_zetaC_mul_zeta_pow s ζ m Δ, hrpow_fac]
      _ = d12 * η ^ Δ * (η ^ 2) ^ m / (m : ℝ) * (a₁ * a₂ * a₃ * a₄) := by ring
  let r : ℝ := (p₂ : ℝ) ^ 2 / (m : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_le1 : r ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hm_ge_sq)
  have hp2_r : (1 : ℝ) ≤ p₂ := by exact_mod_cast hp2
  have hp2_le_sq : (p₂ : ℝ) ≤ (p₂ : ℝ) ^ 2 := by nlinarith
  have hp2m_le : (p₂ : ℝ) / (m : ℝ) ≤ r := div_le_div_of_nonneg_right hp2_le_sq hm_pos.le
  have hq_le : (p₂ : ℝ) / ((s : ℝ) * m) ≤ 1 / 4 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    have : 2 * (p₂ : ℝ) ≤ m := by exact_mod_cast hm_ge_2p2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ha₁_sub : |a₁ - 1| ≤ 3 * r := by
    let t : ℝ := (p₂ : ℝ) / ((s : ℝ) * m)
    have ht_eq : a₁ - 1 = 2 * t + t ^ 2 := by dsimp only [a₁, t]; ring
    have ht_nn : 0 ≤ t := by positivity
    rw [ht_eq, abs_of_nonneg (by positivity)]
    have ht_le_p2m : t ≤ (p₂ : ℝ) / (m : ℝ) := by
      dsimp only [t]
      refine div_le_div_of_nonneg_left hp2_pos.le hm_pos ?_
      exact le_mul_of_one_le_left hm_pos.le (by exact_mod_cast (by omega : 1 ≤ s))
    calc
      2 * t + t ^ 2 ≤ 3 * t := by nlinarith
      _ ≤ 3 * ((p₂ : ℝ) / (m : ℝ)) := by gcongr
      _ ≤ 3 * r := by gcongr
  let y : ℝ := (m : ℝ) / ((m + Δ : ℕ) : ℝ)
  have hy_pos : 0 < y := by positivity
  have hy_le1 : y ≤ 1 := (div_le_one hmΔ_pos).mpr (by exact_mod_cast Nat.le_add_right m Δ)
  have ha₂_bd : |a₂| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
    exact Real.rpow_le_one hy_pos.le hy_le1 (by norm_num)
  have ha₂_sub : |a₂ - 1| ≤ 2 * r := by
    have hy_rpow_le1 : a₂ ≤ 1 := Real.rpow_le_one hy_pos.le hy_le1 (by norm_num)
    have hy2_le : y ^ 2 ≤ a₂ := by
      dsimp only [a₂]
      rw [← Real.rpow_natCast y 2]
      exact Real.rpow_le_rpow_of_exponent_ge hy_pos hy_le1 (by norm_num)
    have h1y : 1 - y ≤ (p₂ : ℝ) / (m : ℝ) := by
      dsimp only [y]
      have hne : ((m + Δ : ℕ) : ℝ) ≠ 0 := hmΔ_pos.ne'
      have heq : 1 - (m : ℝ) / ((m + Δ : ℕ) : ℝ) = (Δ : ℝ) / ((m + Δ : ℕ) : ℝ) := by
        field_simp [hne]; push_cast; ring
      rw [heq]
      exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hΔ_le_p2) hm_pos
        (by exact_mod_cast Nat.le_add_right m Δ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy_rpow_le1)]
    calc
      1 - a₂ ≤ 1 - y ^ 2 := by linarith
      _ = (1 + y) * (1 - y) := by ring
      _ ≤ 2 * (1 - y) := by nlinarith
      _ ≤ 2 * ((p₂ : ℝ) / (m : ℝ)) := by gcongr
      _ ≤ 2 * r := by gcongr
  have ha₃_sub : |a₃ - 1| ≤ CR * r := by
    have h := hCR_bd p₁ (m + Δ) hp1 (by omega)
    have h1 : (p₁ : ℝ) ^ 2 / ((m + Δ : ℕ) : ℝ) ≤ r := by
      dsimp only [r]
      exact div_le_div₀ (by positivity)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp1_le_p2) 2)
        hm_pos (by exact_mod_cast Nat.le_add_right m Δ)
    calc
      |a₃ - 1| ≤ CR * (p₁ : ℝ) ^ 2 / ((m + Δ : ℕ) : ℝ) := h
      _ = CR * ((p₁ : ℝ) ^ 2 / ((m + Δ : ℕ) : ℝ)) := mul_div_assoc _ _ _
      _ ≤ CR * r := mul_le_mul_of_nonneg_left h1 hCR.le
  have ha₄_sub : |a₄ - 1| ≤ CR * r := by
    dsimp only [a₄, b2, r]
    rw [← mul_div_assoc]
    exact hCR_bd p₂ m hp2 hm1
  have ha₃_bd : |a₃| ≤ 1 + CR := by
    have h1 := ha₃_sub.trans (mul_le_of_le_one_right hCR.le hr_le1)
    have htri := abs_sub_abs_le_abs_sub a₃ 1
    rw [abs_one] at htri
    linarith
  have ha₄_bd : |a₄| ≤ 1 + CR := by
    have h1 := ha₄_sub.trans (mul_le_of_le_one_right hCR.le hr_le1)
    have htri := abs_sub_abs_le_abs_sub a₄ 1
    rw [abs_one] at htri
    linarith
  have hcorr := prod_four_sub_one_bound ha₁_sub ha₂_sub ha₃_sub ha₄_sub
    (ha₂_bd.trans (le_add_of_nonneg_right hCR.le)) ha₃_bd ha₄_bd hr_nn (by norm_num) hCR.le
  have hcorr' : |a₁ * a₂ * a₃ * a₄ - 1| ≤ K_tail * r := by
    refine hcorr.trans_eq ?_
    dsimp only [K_tail]; ring
  have hmain_eq : gramTerm s q β ζ j₁ j₂ m - mainLogTerm s q β ζ j₁ j₂ m =
      d12 * η ^ Δ * (η ^ 2) ^ m *
        (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) + (a₁ * a₂ * a₃ * a₄ - 1) / (m : ℝ)) := by
    rw [hgram_eq, mainLogTerm_def]
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [d12, η, Δ]
    field_simp [hm_pos.ne', hm1_ne]
    push_cast; ring
  have hη_fac : 0 ≤ d12 * η ^ Δ * (η ^ 2) ^ m := by
    have : 0 ≤ d12 := mul_nonneg hd1.le hd2.le; positivity
  have hη_le1 : d12 * η ^ Δ * (η ^ 2) ^ m ≤ d12 := by
    have h1 : η ^ Δ ≤ 1 := pow_le_one₀ hη0 hη1
    have h2 : (η ^ 2) ^ m ≤ 1 := pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hη0 hη1)
    have : 0 ≤ d12 := mul_nonneg hd1.le hd2.le
    calc
      d12 * η ^ Δ * (η ^ 2) ^ m ≤ d12 * 1 * 1 := by gcongr
      _ = d12 := by ring
  rw [hmain_eq, abs_mul, abs_of_nonneg hη_fac]
  calc
    (d12 * η ^ Δ * (η ^ 2) ^ m) *
        |1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) + (a₁ * a₂ * a₃ * a₄ - 1) / (m : ℝ)|
      ≤ d12 * (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) + |a₁ * a₂ * a₃ * a₄ - 1| / (m : ℝ)) := by
          refine mul_le_mul hη_le1 ?_ (abs_nonneg _) (mul_nonneg hd1.le hd2.le)
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))),
            abs_div, abs_of_pos hm_pos]
    _ ≤ d12 * (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) + (K_tail * r) / (m : ℝ)) := by gcongr
    _ = d12 * (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) + K_tail * (p₂ : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
          dsimp only [r]; ring

theorem tailPart_summable_and_bound {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} :
    ∃ C_tail > 0, ∀ {ζ : ℝ}, 0 ≤ ζ → ζ ≤ zetaC s →
      ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ →
        Summable (fun m : ℕ ↦ gramTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m) -
          mainLogTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m)) ∧
        |∑' m : ℕ, (gramTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m) -
          mainLogTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m))| ≤
          C_tail * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by
  obtain ⟨K_tail, hK_tail, hbd⟩ := tail_diff_bound hs hq (s := s) (q := q) (β := β)
  let C_tail : ℝ := 1 + 2 * K_tail
  refine ⟨C_tail, by positivity, fun {ζ} hζ0 hζ {j₁ j₂} h12 ↦ ?_⟩
  let N₀ := logCutoff s q j₂
  let p₂ := blockIndex s q j₂
  have hN_ge2 : 2 ≤ N₀ := two_le_logCutoff hq j₂
  have hN_ge_sq : p₂ ^ 2 ≤ N₀ := sq_le_logCutoff s q j₂
  have hd1 := weightedSpikeVecCoeff_pos hs hq β j₁
  have hd2 := weightedSpikeVecCoeff_pos hs hq β j₂
  let d12 : ℝ := weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂
  have hsum1 := (telescoping_inv_mul_tail (by omega : 1 ≤ N₀)).summable
  obtain ⟨hsum2, hts2⟩ := inv_nat_sq_tail_summable_and_tsum hN_ge2
  have hsum2_scaled : Summable fun m : ℕ ↦ K_tail * (p₂ : ℝ) ^ 2 / ((N₀ + m : ℕ) : ℝ) ^ 2 :=
    (hsum2.mul_left (K_tail * (p₂ : ℝ) ^ 2)).congr fun m ↦ by ring
  let dom : ℕ → ℝ := fun m ↦ d12 * (1 / (((N₀ + m : ℕ) : ℝ) * ((N₀ + m + 1 : ℕ) : ℝ)) +
    K_tail * (p₂ : ℝ) ^ 2 / ((N₀ + m : ℕ) : ℝ) ^ 2)
  have hdom_sum : Summable dom := (hsum1.add hsum2_scaled).mul_left d12
  have hpt : ∀ m : ℕ, ‖gramTerm s q β ζ j₁ j₂ (N₀ + m) -
      mainLogTerm s q β ζ j₁ j₂ (N₀ + m)‖ ≤ dom m := fun m ↦ by
    rw [Real.norm_eq_abs]
    have hb := hbd hζ0 hζ h12 (Nat.le_add_right N₀ m)
    simpa only [dom, d12, p₂, N₀, Nat.cast_add, Nat.add_assoc] using hb
  have hsum_diff : Summable fun m : ℕ ↦
      gramTerm s q β ζ j₁ j₂ (N₀ + m) - mainLogTerm s q β ζ j₁ j₂ (N₀ + m) :=
    Summable.of_norm_bounded hdom_sum hpt
  refine ⟨hsum_diff, ?_⟩
  have hts1 : ∑' m : ℕ, (1 : ℝ) / (((N₀ + m : ℕ) : ℝ) * ((N₀ + m + 1 : ℕ) : ℝ)) = 1 / (N₀ : ℝ) :=
    (telescoping_inv_mul_tail (by omega : 1 ≤ N₀)).tsum_eq
  have h1N : (1 : ℝ) / (N₀ : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ N₀)
  have h2N : (p₂ : ℝ) ^ 2 / ((N₀ - 1 : ℕ) : ℝ) ≤ 2 := by
    have hN1_pos : (0 : ℝ) < ((N₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hN1_pos]
    have h1 : (p₂ : ℝ) ^ 2 ≤ N₀ := by exact_mod_cast hN_ge_sq
    have h2 : (N₀ : ℝ) ≤ 2 * ((N₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ 2 * (N₀ - 1))
    linarith
  have hsum2' : ∑' m : ℕ, K_tail * (p₂ : ℝ) ^ 2 / ((N₀ + m : ℕ) : ℝ) ^ 2 ≤ 2 * K_tail := by
    have heq : (∑' m : ℕ, K_tail * (p₂ : ℝ) ^ 2 / ((N₀ + m : ℕ) : ℝ) ^ 2) =
        K_tail * (p₂ : ℝ) ^ 2 * ∑' m : ℕ, (1 : ℝ) / ((N₀ + m : ℕ) : ℝ) ^ 2 := by
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_; ring
    rw [heq]
    calc
      K_tail * (p₂ : ℝ) ^ 2 * ∑' m : ℕ, (1 : ℝ) / ((N₀ + m : ℕ) : ℝ) ^ 2
        ≤ K_tail * (p₂ : ℝ) ^ 2 * (1 / ((N₀ - 1 : ℕ) : ℝ)) := by gcongr
      _ = K_tail * ((p₂ : ℝ) ^ 2 / ((N₀ - 1 : ℕ) : ℝ)) := by ring
      _ ≤ K_tail * 2 := by gcongr
      _ = 2 * K_tail := by ring
  have hnorm_tsum : |∑' m : ℕ, (gramTerm s q β ζ j₁ j₂ (N₀ + m) -
      mainLogTerm s q β ζ j₁ j₂ (N₀ + m))| ≤
      ∑' m : ℕ, ‖gramTerm s q β ζ j₁ j₂ (N₀ + m) - mainLogTerm s q β ζ j₁ j₂ (N₀ + m)‖ := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_diff.norm
  have htsum_dom : ∑' m : ℕ, ‖gramTerm s q β ζ j₁ j₂ (N₀ + m) -
      mainLogTerm s q β ζ j₁ j₂ (N₀ + m)‖ ≤ ∑' m : ℕ, dom m :=
    hsum_diff.norm.tsum_le_tsum hpt hdom_sum
  calc
    |∑' m : ℕ, (gramTerm s q β ζ j₁ j₂ (N₀ + m) - mainLogTerm s q β ζ j₁ j₂ (N₀ + m))|
      ≤ ∑' m : ℕ, dom m := hnorm_tsum.trans htsum_dom
    _ = d12 * ((∑' m : ℕ, (1 : ℝ) / (((N₀ + m : ℕ) : ℝ) * ((N₀ + m + 1 : ℕ) : ℝ))) +
          ∑' m : ℕ, K_tail * (p₂ : ℝ) ^ 2 / ((N₀ + m : ℕ) : ℝ) ^ 2) := by
        dsimp only [dom]; rw [tsum_mul_left, hsum1.tsum_add hsum2_scaled]
    _ ≤ d12 * (1 + 2 * K_tail) := by
        rw [hts1]
        have hd12 : 0 ≤ d12 := mul_nonneg hd1.le hd2.le
        gcongr
    _ = C_tail * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by
        dsimp only [C_tail, d12]; ring

end

end Papers.arxiv_2603_23424
