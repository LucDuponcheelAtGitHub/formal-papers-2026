module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2607_02511.PowerSeriesWeights
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Prabhakar Four-Parameter Series, Convergence Domain, and Quotient Sign Rules

This module formalizes the four-parameter Prabhakar series $E_{\alpha,\beta}^{\gamma,q}(z)$
on its full convergence domain $0 \le q \le 1 + \alpha$ (Subsection 3.3, of `arXiv:2607.02511`)
in Lean with standard axioms: reduction at
$q = 1$ to `Real.prabhakar`, convergence on $\mathbb{R}$ for $q < 1 + \alpha$ and on
$|z| < \alpha^\alpha / (1 + \alpha)^{1 + \alpha}$ at $q = 1 + \alpha$, mixed derivative signs in
$(z, \gamma)$ and $(z, \beta)$, and one-kernel quotient monotonicity in $\gamma$ and $\beta$.

## Main declarations

* `Papers.arxiv_2607_02511.prabhakarDomain`: open positive convergence domain in $z$.
* `Papers.arxiv_2607_02511.prabhakarFourCoeff`, `Papers.arxiv_2607_02511.prabhakarFour`,
  `Papers.arxiv_2607_02511.prabhakarFour_eq_prabhakar_of_one`,
  `Papers.arxiv_2607_02511.summable_prabhakarFour_term`,
  `Papers.arxiv_2607_02511.prabhakarFour_pos`: four-parameter Prabhakar series, $q = 1$
  reduction, summability for $0 \le q \le 1 + \alpha$, and positivity.
* `Papers.arxiv_2607_02511.deriv_deriv_log_prabhakarFour_gamma_nonneg`,
  `Papers.arxiv_2607_02511.deriv_deriv_log_prabhakarFour_beta_nonpos`,
  `Papers.arxiv_2607_02511.sgn_mul_deriv_div_prabhakarFour_gamma_nonneg`,
  `Papers.arxiv_2607_02511.sgn_mul_deriv_div_prabhakarFour_beta_nonneg`: mixed derivative signs
  and one-kernel quotient monotonicity in $\gamma$ and $\beta$ across $0 < q \le 1 + \alpha$.

## Source correspondence

* Subsection 3.3: Prabhakar mixed and quotient inequalities
  for $0 < q \le 1 + \alpha$ in the convergence domain.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Nat Topology

namespace Papers.arxiv_2607_02511

/-! ### 1. Four-Parameter Prabhakar Function and Convergence Domain -/

/-- Open positive real convergence domain of the four-parameter Prabhakar series
$E_{\alpha,\beta}^{\gamma,q}(z)$: $(0, \infty)$ when $q < 1 + \alpha$, and
$(0, \alpha^\alpha / (1 + \alpha)^{1 + \alpha})$ at the critical boundary $q = 1 + \alpha$. -/
@[nolint defsWithUnderscore]
noncomputable def prabhakarDomain (α q : ℝ) : Set ℝ :=
  if q < 1 + α then Set.Ioi 0
  else if q = 1 + α then Set.Ioo 0 (α ^ α / (1 + α) ^ (1 + α))
  else ∅

/-- Unfolding identity for `prabhakarDomain`. -/
theorem prabhakarDomain_def (α q : ℝ) :
    prabhakarDomain α q =
      if q < 1 + α then Set.Ioi 0
      else if q = 1 + α then Set.Ioo 0 (α ^ α / (1 + α) ^ (1 + α))
      else ∅ := by
  unfold prabhakarDomain; rfl

/-- Evaluation simp lemma for `prabhakarDomain`. -/
@[simp, grind =]
theorem prabhakarDomain_apply (α q : ℝ) :
    prabhakarDomain α q =
      if q < 1 + α then Set.Ioi 0
      else if q = 1 + α then Set.Ioo 0 (α ^ α / (1 + α) ^ (1 + α))
      else ∅ :=
  prabhakarDomain_def α q

private theorem isOpen_prabhakarDomain (α q : ℝ) : IsOpen (prabhakarDomain α q) := by
  dsimp only [prabhakarDomain]
  split_ifs <;> [exact isOpen_Ioi; exact isOpen_Ioo; exact isOpen_empty]

private theorem prabhakarDomain_subset_Ioi (α q : ℝ) : prabhakarDomain α q ⊆ Set.Ioi 0 := by
  dsimp only [prabhakarDomain]; split_ifs
  · exact Subset.rfl
  · exact fun _ h ↦ h.1
  · exact Set.empty_subset _

private theorem mem_prabhakarDomain_iff {α q z : ℝ} (hq : q ≤ 1 + α) :
    z ∈ prabhakarDomain α q ↔ 0 < z ∧ (q < 1 + α ∨ z < α ^ α / (1 + α) ^ (1 + α)) := by
  dsimp only [prabhakarDomain]
  rcases hq.lt_or_eq with hlt | rfl
  · simp [hlt]
  · simp

private theorem exists_gt_mem_prabhakarDomain {α q b : ℝ} (hb : b ∈ prabhakarDomain α q) :
    ∃ r ∈ prabhakarDomain α q, b < r := by
  dsimp only [prabhakarDomain] at hb ⊢
  split_ifs at hb ⊢
  · exact ⟨b + 1, by change 0 < b + 1; linarith [show 0 < b from hb], by linarith⟩
  · exact ⟨(b + α ^ α / (1 + α) ^ (1 + α)) / 2,
      ⟨by linarith [hb.1, hb.2], by linarith [hb.2]⟩, by linarith [hb.2]⟩
  · exact False.elim hb

/-- Four-parameter Prabhakar series coefficient
$a_k = \frac{(\gamma)_{qk}}{k!\,\Gamma(\alpha k + \beta)}
     = \frac{\Gamma(\gamma + q k)}{\Gamma(\gamma)\,k!\,\Gamma(\alpha k + \beta)}$. -/
@[nolint defsWithUnderscore]
noncomputable def prabhakarFourCoeff (α β γ q : ℝ) (k : ℕ) : ℝ :=
  (Real.Gamma (γ + q * k) / Real.Gamma γ) / ((k.factorial : ℝ) * Real.Gamma (α * k + β))

/-- Unfolding identity for `prabhakarFourCoeff`. -/
theorem prabhakarFourCoeff_def (α β γ q : ℝ) (k : ℕ) :
    prabhakarFourCoeff α β γ q k =
      (Real.Gamma (γ + q * k) / Real.Gamma γ) / ((k.factorial : ℝ) * Real.Gamma (α * k + β)) := by
  unfold prabhakarFourCoeff; rfl

/-- Evaluation simp lemma for `prabhakarFourCoeff`. -/
@[simp, grind =]
theorem prabhakarFourCoeff_apply (α β γ q : ℝ) (k : ℕ) :
    prabhakarFourCoeff α β γ q k =
      (Real.Gamma (γ + q * k) / Real.Gamma γ) / ((k.factorial : ℝ) * Real.Gamma (α * k + β)) :=
  prabhakarFourCoeff_def α β γ q k

/-- Four-parameter Prabhakar function $E_{\alpha,\beta}^{\gamma,q}(z) = \sum_{k \ge 0} a_k z^k$. -/
@[nolint defsWithUnderscore]
noncomputable def prabhakarFour (α β γ q z : ℝ) : ℝ :=
  ∑' k : ℕ, prabhakarFourCoeff α β γ q k * z ^ k

/-- Unfolding identity for `prabhakarFour`. -/
theorem prabhakarFour_def (α β γ q z : ℝ) :
    prabhakarFour α β γ q z = ∑' k : ℕ, prabhakarFourCoeff α β γ q k * z ^ k := by
  unfold prabhakarFour; rfl

/-- Strict positivity of `prabhakarFourCoeff` for $\alpha, \beta, \gamma > 0$ and $q \ge 0$. -/
theorem prabhakarFourCoeff_pos {α β γ q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hq : 0 ≤ q) (k : ℕ) : 0 < prabhakarFourCoeff α β γ q k := by
  have h1 : 0 < γ + q * k := by positivity
  have h2 : 0 < α * k + β := by positivity
  rw [prabhakarFourCoeff_apply]
  exact div_pos (div_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos hγ))
    (mul_pos (Nat.cast_pos.mpr k.factorial_pos) (Real.Gamma_pos_of_pos h2))

private lemma ascPochhammer_eval_eq_prod (γ : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval γ = ∏ i ∈ Finset.range n, (γ + i) := by
  induction n with
  | zero => simp [ascPochhammer_zero]
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Finset.prod_range_succ, ih]

/-- At $q = 1$, the four-parameter Prabhakar function reduces to `Real.prabhakar`. -/
theorem prabhakarFour_eq_prabhakar_of_one {α β γ z : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    prabhakarFour α β γ 1 z = Real.prabhakar α β γ z := by
  rw [prabhakarFour_def, ← (Real.hasSum_prabhakar hα β γ z).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [prabhakarFourCoeff_apply, one_mul, Real.Gamma_add_nat_div hγ k, ascPochhammer_eval_eq_prod]

private lemma exists_nat_add_one_add_unit_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    ∃ (n : ℕ) (s : ℝ), n + 1 = ⌊x⌋₊ ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧ x = (n : ℝ) + 1 + s := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hm_ge : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  refine ⟨⌊x⌋₊ - 1, x - ((⌊x⌋₊ - 1 : ℕ) + 1 : ℝ), Nat.sub_add_cancel hm_ge, ⟨?_, ?_⟩, by ring⟩
  · have h := Nat.floor_le hx0
    rw [← Nat.sub_add_cancel hm_ge, Nat.cast_add, Nat.cast_one] at h; linarith
  · have h := Nat.lt_floor_add_one x
    rw [← Nat.sub_add_cancel hm_ge, Nat.cast_add, Nat.cast_one] at h; linarith

private lemma gamma_le_floor_factorial {x : ℝ} (hx : 1 ≤ x) :
    Real.Gamma x ≤ (⌊x⌋₊.factorial : ℝ) := by
  obtain ⟨n, s, hn_succ, hs_mem, hx_eq⟩ := exists_nat_add_one_add_unit_of_one_le hx
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  have hwendel := Real.Gamma_add_div_Gamma_le_rpow hn1_pos hs_mem
  rw [← hx_eq, Real.Gamma_nat_eq_factorial n, div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos)]
    at hwendel
  have hrpow_le : ((n : ℝ) + 1) ^ s ≤ (n : ℝ) + 1 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs_mem.2).trans_eq
      (Real.rpow_one _)
  calc Real.Gamma x ≤ ((n : ℝ) + 1) ^ s * (n.factorial : ℝ) := hwendel
    _ ≤ ((n : ℝ) + 1) * (n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hrpow_le (Nat.cast_nonneg _)
    _ = ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    _ = (⌊x⌋₊.factorial : ℝ) := by rw [hn_succ]

private lemma half_floor_sub_one_factorial_le_gamma {y : ℝ} (hy : 1 ≤ y) :
    (1 / 2 : ℝ) * ((⌊y⌋₊ - 1).factorial : ℝ) ≤ Real.Gamma y := by
  obtain ⟨n, s, hn_succ, hs_mem, hy_eq⟩ := exists_nat_add_one_add_unit_of_one_le hy
  have hn1_pos : 0 < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hwendel := Real.mul_rpow_le_Gamma_add_div_Gamma hn1_pos hs_mem
  rw [← hy_eq, Real.Gamma_nat_eq_factorial n, le_div_iff₀ (Nat.cast_pos.mpr n.factorial_pos)]
    at hwendel
  have hy_le : y ≤ (n : ℝ) + 2 := by linarith [hs_mem.2]
  have hrpow_ge : ((n : ℝ) + 2)⁻¹ ≤ y ^ (s - 1) :=
    (inv_anti₀ hy_pos hy_le).trans <| (Real.rpow_neg_one y).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [hs_mem.1]))
  have hhalf : (1 / 2 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsub : ⌊y⌋₊ - 1 = n := by omega
  rw [hsub]
  calc (1 / 2 : ℝ) * (n.factorial : ℝ)
      ≤ (((n : ℝ) + 1) * ((n : ℝ) + 2)⁻¹) * (n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)
    _ ≤ (((n : ℝ) + 1) * y ^ (s - 1)) * (n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow_ge hn1_pos.le) (Nat.cast_nonneg _)
    _ ≤ Real.Gamma y := hwendel

private lemma pow_mul_factorial_le_factorial_add (s j : ℕ) :
    s ^ j * s.factorial ≤ (s + j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, Nat.add_succ, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma pow_le_factorial_of_two_mul_le {s m : ℕ} (hsm : 2 * s ≤ m) :
    s ^ s ≤ m.factorial := by
  calc s ^ s ≤ s ^ s * s.factorial := Nat.le_mul_of_pos_right _ s.factorial_pos
    _ ≤ (s + s).factorial := pow_mul_factorial_le_factorial_add s s
    _ ≤ m.factorial := Nat.factorial_le (by omega)

private noncomputable def majorantSeq (α β₁ γ₁ γ₂ cγ q : ℝ) (β₀ : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ α * k + β₁ then
    (max 1 (1 / γ₁) / cγ) * (⌊max 1 (γ₂ + q * k)⌋₊.factorial : ℝ) /
      ((k.factorial : ℝ) * ((1 / 2 : ℝ) * ((⌊α * k + β₁⌋₊ - 1).factorial : ℝ)))
  else
    (max 1 (1 / γ₁) / cγ) * (⌊max 1 (γ₂ + q * k)⌋₊.factorial : ℝ) * max 2 (Real.Gamma β₀)⁻¹

private lemma majorantSeq_nonneg {α β₁ γ₁ γ₂ cγ q β₀ : ℝ} (hcγ : 0 < cγ) (k : ℕ) :
    0 ≤ majorantSeq α β₁ γ₁ γ₂ cγ q β₀ k := by
  dsimp only [majorantSeq]; split_ifs <;> positivity

private lemma prabhakarFourCoeff_le_majorantSeq {α β₁ β₂ γ₁ γ₂ cγ q β₀ : ℝ}
    (hα : 0 < α) (hβ₁ : 0 < β₁) (hγ₁ : 0 < γ₁) (hq0 : 0 ≤ q) (hcγ : 0 < cγ)
    (hγ₀_min : ∀ γ ∈ Set.Icc γ₁ γ₂, cγ ≤ Real.Gamma γ) (k : ℕ)
    {β γ : ℝ} (hβ : β ∈ Set.Icc β₁ β₂) (hγ : γ ∈ Set.Icc γ₁ γ₂) :
    prabhakarFourCoeff α β γ q k ≤ majorantSeq α β₁ γ₁ γ₂ cγ q β₀ k := by
  have hγ_pos : 0 < γ := hγ₁.trans_le hγ.1
  have hβ_pos : 0 < β := hβ₁.trans_le hβ.1
  have hnum_le : Real.Gamma (γ + q * k) ≤
      max 1 (1 / γ₁) * (⌊max 1 (γ₂ + q * k)⌋₊.factorial : ℝ) := by
    by_cases h1 : 1 ≤ γ + q * k
    · have hγ_le_max : γ + q * k ≤ max 1 (γ₂ + q * k) :=
        le_trans (by linarith [hγ.2]) (le_max_right _ _)
      calc Real.Gamma (γ + q * k)
          ≤ (⌊γ + q * k⌋₊.factorial : ℝ) := gamma_le_floor_factorial h1
        _ ≤ (⌊max 1 (γ₂ + q * k)⌋₊.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.floor_mono hγ_le_max)
        _ ≤ max 1 (1 / γ₁) * (⌊max 1 (γ₂ + q * k)⌋₊.factorial : ℝ) :=
            le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)
    · push Not at h1
      have hx_pos : 0 < γ + q * k := by positivity
      have hrec := Real.Gamma_add_one hx_pos.ne'
      have hg1 : Real.Gamma (γ + q * k + 1) ≤ 1 := by
        have hle := gamma_le_floor_factorial (by linarith : 1 ≤ γ + q * k + 1)
        have hlt2 : γ + q * k + 1 < ((1 + 1 : ℕ) : ℝ) := by norm_num; linarith
        have hfl : ⌊γ + q * k + 1⌋₊ ≤ 1 :=
          Nat.lt_succ_iff.mp ((Nat.floor_lt (by linarith)).mpr hlt2)
        have hfac1 : (⌊γ + q * k + 1⌋₊.factorial : ℝ) ≤ 1 := by
          exact_mod_cast Nat.factorial_le hfl
        exact hle.trans hfac1
      have hg_div : Real.Gamma (γ + q * k) ≤ 1 / γ₁ := by
        have hqk : 0 ≤ q * (k : ℝ) := mul_nonneg hq0 (Nat.cast_nonneg k)
        calc Real.Gamma (γ + q * k) = Real.Gamma (γ + q * k + 1) / (γ + q * k) :=
              (eq_div_iff hx_pos.ne').mpr ((mul_comm _ _).trans hrec.symm)
          _ ≤ 1 / γ₁ := div_le_div₀ zero_le_one hg1 hγ₁ (by linarith [hγ.1])
      calc Real.Gamma (γ + q * k) ≤ 1 / γ₁ := hg_div
        _ ≤ max 1 (1 / γ₁) := le_max_right _ _
        _ ≤ max 1 (1 / γ₁) * (⌊max 1 (γ₂ + q * k)⌋₊.factorial : ℝ) :=
            le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _))
  have hinv_γ : (Real.Gamma γ)⁻¹ ≤ cγ⁻¹ := inv_anti₀ hcγ (hγ₀_min γ hγ)
  rw [prabhakarFourCoeff_apply, div_eq_mul_inv (Real.Gamma (γ + q * k))]
  dsimp only [majorantSeq]
  split_ifs with hαk
  · have hden_ge : (1 / 2 : ℝ) * ((⌊α * k + β₁⌋₊ - 1).factorial : ℝ) ≤ Real.Gamma (α * k + β) := by
      have hfl_mono : ⌊α * k + β₁⌋₊ - 1 ≤ ⌊α * k + β⌋₊ - 1 :=
        Nat.sub_le_sub_right (Nat.floor_mono (by linarith [hβ.1])) 1
      calc (1 / 2 : ℝ) * ((⌊α * k + β₁⌋₊ - 1).factorial : ℝ)
          ≤ (1 / 2 : ℝ) * ((⌊α * k + β⌋₊ - 1).factorial : ℝ) := by gcongr
        _ ≤ Real.Gamma (α * k + β) :=
            half_floor_sub_one_factorial_le_gamma (hαk.trans (by linarith [hβ.1]))
    have hnum_prod : Real.Gamma (γ + q * k) * (Real.Gamma γ)⁻¹ ≤
        max 1 (1 / γ₁) / cγ * (⌊max 1 (γ₂ + q * k)⌋₊.factorial : ℝ) := by
      rw [div_eq_mul_inv, mul_right_comm]
      exact mul_le_mul hnum_le hinv_γ (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ_pos).le)
        (by positivity)
    exact div_le_div₀ (by positivity) hnum_prod (by positivity)
      (mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg _))
  · have hinv_β : (Real.Gamma (α * k + β))⁻¹ ≤ max 2 (Real.Gamma β₀)⁻¹ := by
      by_cases hβk1 : 1 ≤ α * k + β
      · have hhalf_le : (1 / 2 : ℝ) ≤ Real.Gamma (α * k + β) := by
          have h1 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (((⌊α * k + β⌋₊ - 1).factorial : ℕ) : ℝ) := by
            have hf1 : (1 : ℝ) ≤ (((⌊α * k + β⌋₊ - 1).factorial : ℕ) : ℝ) :=
              Nat.one_le_cast.mpr (Nat.factorial_pos _)
            linarith
          exact h1.trans (half_floor_sub_one_factorial_le_gamma hβk1)
        have hinv2 : (Real.Gamma (α * k + β))⁻¹ ≤ 2 := by
          have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf_le
          norm_num at h; exact h
        exact hinv2.trans (le_max_left _ _)
      · push Not at hβk1
        have hanti : AntitoneOn Real.Gamma (Set.Ioc (0 : ℝ) 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
            (fun x hx ↦ (Real.differentiableAt_Gamma fun m _ ↦ by
              have hx0 : 0 < x := hx.1
              linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt)
            (fun x hx ↦ by
              rw [interior_Ioc] at hx
              exact (Real.differentiableAt_Gamma fun m _ ↦ by
                have hx0 : 0 < x := hx.1
                linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt)
            fun x hx ↦ ?_
          rw [interior_Ioc] at hx
          have hx0 : 0 < x := hx.1
          have hx1 : x < 1 := hx.2
          have hdig := (Real.hasDerivAt_log_Gamma fun m _ ↦ by
            linarith [Nat.cast_nonneg (α := ℝ) m]).deriv
          have hdig_le : Real.digamma x ≤ 0 :=
            (Real.digamma_le_log_le hx0).1.trans (Real.log_nonpos hx0.le hx1.le)
          have hd_eq : deriv Real.Gamma x = Real.digamma x * Real.Gamma x := by
            have hcomp : deriv (Real.log ∘ Real.Gamma) x = deriv Real.Gamma x / Real.Gamma x :=
              deriv.log (Real.differentiableAt_Gamma fun m _ ↦ by
                linarith [Nat.cast_nonneg (α := ℝ) m]) (Real.Gamma_pos_of_pos hx0).ne'
            rw [hdig, eq_div_iff (Real.Gamma_pos_of_pos hx0).ne'] at hcomp
            exact hcomp.symm
          rw [hd_eq]
          exact mul_nonpos_of_nonpos_of_nonneg hdig_le (Real.Gamma_pos_of_pos hx0).le
        have h1_le : (1 : ℝ) ≤ Real.Gamma (α * k + β) := by
          have hle := hanti ⟨by positivity, hβk1.le⟩ ⟨zero_lt_one, le_rfl⟩ hβk1.le
          rwa [Real.Gamma_one] at hle
        have hinv1 : (Real.Gamma (α * k + β))⁻¹ ≤ 1 := by
          have h := inv_anti₀ zero_lt_one h1_le
          rwa [inv_one] at h
        exact hinv1.trans ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
    have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr k.factorial_pos
    calc Real.Gamma (γ + q * k) * (Real.Gamma γ)⁻¹ /
          ((k.factorial : ℝ) * Real.Gamma (α * k + β))
        ≤ Real.Gamma (γ + q * k) * (Real.Gamma γ)⁻¹ / (1 * Real.Gamma (α * k + β)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hfac1 (Real.Gamma_pos_of_pos (by positivity)).le)
      _ = (Real.Gamma (γ + q * k) * (Real.Gamma γ)⁻¹) * (Real.Gamma (α * k + β))⁻¹ := by
          rw [one_mul, div_eq_mul_inv]
      _ ≤ (max 1 (1 / γ₁) / cγ * (⌊max 1 (γ₂ + q * k)⌋₊.factorial : ℝ)) *
            max 2 (Real.Gamma β₀)⁻¹ := by
          refine mul_le_mul ?_ hinv_β
            (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le) (by positivity)
          rw [div_eq_mul_inv, mul_right_comm]
          exact mul_le_mul hnum_le hinv_γ (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ_pos).le)
            (by positivity)

private lemma summable_k_add_one_pow_mul_geom {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * t ^ k) := by
  have hnorm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht1
  have hs_pow := summable_pow_mul_geometric_of_norm_lt_one m hnorm
  have hs_zero := summable_pow_mul_geometric_of_norm_lt_one 0 hnorm
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (pow_nonneg ht0 k))
    (fun k ↦ ?_) ((hs_pow.add hs_zero).mul_left ((2 : ℝ) ^ m))
  have hk_pow : ((k : ℝ) + 1) ^ m ≤ (2 : ℝ) ^ m * ((k : ℝ) ^ m + 1) := by
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_pow]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
      have h2 : (1 : ℝ) ≤ (0 : ℝ) ^ m + 1 := by
        linarith [pow_nonneg (le_refl (0 : ℝ)) m]
      nlinarith
    | succ j =>
      have hk1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      calc (((j + 1 : ℕ) : ℝ) + 1) ^ m ≤ (2 * ((j + 1 : ℕ) : ℝ)) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = (2 : ℝ) ^ m * ((j + 1 : ℕ) : ℝ) ^ m := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ m * (((j + 1 : ℕ) : ℝ) ^ m + 1) := by gcongr; linarith
  calc ((k : ℝ) + 1) ^ m * t ^ k
      ≤ ((2 : ℝ) ^ m * ((k : ℝ) ^ m + 1)) * t ^ k :=
        mul_le_mul_of_nonneg_right hk_pow (pow_nonneg ht0 k)
    _ = (2 : ℝ) ^ m * (((k : ℝ) ^ m * t ^ k) + ((k : ℝ) ^ 0 * t ^ k)) := by simp [pow_zero]; ring

private lemma summable_majorantSeq_poly_mul_pow {α β₁ γ₁ γ₂ cγ q β₀ : ℝ} (hα : 0 < α)
    (hβ₁ : 0 < β₁) (hq0 : 0 ≤ q) (hq : q < 1 + α) (hcγ : 0 < cγ) {R : ℝ} (hR : 0 ≤ R)
    (m : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * majorantSeq α β₁ γ₁ γ₂ cγ q β₀ k * R ^ k) := by
  set C₀ : ℝ := max 1 (1 / γ₁) / cγ
  have hC₀_pos : 0 < C₀ := by positivity
  set δ : ℝ := (1 + α - q) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨D_raw, hD_raw⟩ := exists_nat_gt (1 / δ)
  set D : ℕ := max D_raw 1
  have hD_δ : 1 ≤ (D : ℝ) * δ := by
    have h1 : 1 / δ < (D : ℝ) := hD_raw.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    exact ((div_lt_iff₀ hδ_pos).mp h1).le
  set M : ℕ := ⌈1 + α + β₁⌉₊ + 1
  set B_base : ℕ := ⌈(2 : ℝ) ^ M * (R + 1) * 2⌉₊ + 1
  set W : ℕ := B_base ^ (3 * D)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((max 0 γ₂ - β₁ + 3 * (W : ℝ) + 5) / δ)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt ((1 - β₁) / α)
  set K₀ : ℕ := max (max K₁ K₂) 1
  have hev : ∀ᶠ k : ℕ in atTop,
      majorantSeq α β₁ γ₁ γ₂ cγ q β₀ k * R ^ k ≤ (2 * C₀) * (1 / 2 : ℝ) ^ k := by
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hk1 : (K₁ : ℝ) ≤ k :=
      Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_left _ _).trans hk))
    have hk2 : (K₂ : ℝ) ≤ k :=
      Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
    have hαk : 1 ≤ α * k + β₁ := by linarith [(div_lt_iff₀ hα).mp (hK₂.trans_le hk2)]
    have hBk : majorantSeq α β₁ γ₁ γ₂ cγ q β₀ k =
        C₀ * (⌊max 1 (γ₂ + q * k)⌋₊.factorial : ℝ) /
          ((k.factorial : ℝ) * ((1 / 2 : ℝ) * ((⌊α * k + β₁⌋₊ - 1).factorial : ℝ))) := by
      dsimp only [majorantSeq, C₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hαk h)]
    set N : ℕ := ⌊max 1 (γ₂ + q * k)⌋₊
    set L : ℕ := ⌊α * k + β₁⌋₊ - 1
    have hN_le : (N : ℝ) ≤ 1 + max 0 γ₂ + q * k := by
      have hfl : (N : ℝ) ≤ max 1 (γ₂ + q * k) := Nat.floor_le (by positivity)
      have hqk : 0 ≤ q * (k : ℝ) := mul_nonneg hq0 (Nat.cast_nonneg k)
      exact hfl.trans (max_le (by linarith [le_max_left (0 : ℝ) γ₂])
        (by linarith [le_max_right (0 : ℝ) γ₂]))
    have hL_ge : α * k + β₁ - 2 ≤ (L : ℝ) := by
      have hfl := Nat.lt_floor_add_one (α * k + β₁)
      have hm1 : 1 ≤ ⌊α * k + β₁⌋₊ := Nat.le_floor (by exact_mod_cast hαk)
      rw [← Nat.sub_add_cancel hm1, Nat.cast_add, Nat.cast_one] at hfl; linarith
    have hδk : max 0 γ₂ - β₁ + 3 * (W : ℝ) + 5 < δ * k :=
      by linarith [(div_lt_iff₀ hδ_pos).mp (hK₁.trans_le hk1)]
    have h2δk : max 0 γ₂ - β₁ + 3 * (W : ℝ) + 5 < (k : ℝ) + α * k - q * k := by
      have h2eq : 2 * (δ * (k : ℝ)) = (k : ℝ) + α * k - q * k := by dsimp [δ]; ring
      linarith [mul_nonneg hδ_pos.le (Nat.cast_nonneg (α := ℝ) k)]
    have hNL : N ≤ k + L := by
      have hreal : (N : ℝ) < (k : ℝ) + (L : ℝ) + 1 := by
        linarith only [hN_le, hL_ge, h2δk, show (0 : ℝ) ≤ W by positivity]
      exact Nat.lt_succ_iff.mp
        (by exact_mod_cast (show (N : ℝ) < ((k + L + 1 : ℕ) : ℝ) by push_cast; exact hreal))
    set m' : ℕ := k + L - N
    have hm_cast : (m' : ℝ) = (k : ℝ) + (L : ℝ) - (N : ℝ) := by
      rw [Nat.cast_sub hNL]; push_cast; ring
    have hm_ge : 3 * W + 2 ≤ m' := by
      have hreal : (3 * (W : ℝ) + 2) ≤ (m' : ℝ) := by
        rw [hm_cast]; linarith only [hN_le, hL_ge, h2δk]
      exact_mod_cast (show ((3 * W + 2 : ℕ) : ℝ) ≤ (m' : ℝ) by push_cast; exact hreal)
    have hm_δk : δ * k ≤ (m' : ℝ) := by
      have h2eq : 2 * (δ * (k : ℝ)) = (k : ℝ) + α * k - q * k := by dsimp [δ]; ring
      rw [hm_cast]; linarith only [hN_le, hL_ge, hδk, h2eq, show (0 : ℝ) ≤ W by positivity]
    set s : ℕ := m' / 2
    have hs_ge_W : W ≤ s := by omega
    have h2s_le_m : 2 * s ≤ m' := Nat.mul_div_le m' 2
    have hk_le_3Ds : k ≤ 3 * D * s := by
      have h1 : (k : ℝ) ≤ (D : ℝ) * (m' : ℝ) := by
        calc (k : ℝ) = 1 * (k : ℝ) := (one_mul _).symm
          _ ≤ ((D : ℝ) * δ) * (k : ℝ) := mul_le_mul_of_nonneg_right hD_δ (Nat.cast_nonneg k)
          _ = (D : ℝ) * (δ * (k : ℝ)) := mul_assoc _ _ _
          _ ≤ (D : ℝ) * (m' : ℝ) := mul_le_mul_of_nonneg_left hm_δk (Nat.cast_nonneg D)
      have hm_le_3s : m' ≤ 3 * s := by omega
      have h2 : (m' : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast hm_le_3s
      have h3 : (k : ℝ) ≤ (3 * (D : ℝ)) * (s : ℝ) := by
        calc (k : ℝ) ≤ (D : ℝ) * (m' : ℝ) := h1
          _ ≤ (D : ℝ) * (3 * (s : ℝ)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg D)
          _ = (3 * (D : ℝ)) * (s : ℝ) := by ring
      exact_mod_cast (show (k : ℝ) ≤ ((3 * D * s : ℕ) : ℝ) by push_cast; exact h3)
    have hBbase_pow_le_mfac : (B_base : ℝ) ^ k ≤ (m'.factorial : ℝ) := by
      have hnat : B_base ^ k ≤ m'.factorial := by
        calc B_base ^ k ≤ B_base ^ (3 * D * s) := Nat.pow_le_pow_right (Nat.succ_pos _) hk_le_3Ds
          _ = W ^ s := by rw [pow_mul]
          _ ≤ s ^ s := Nat.pow_le_pow_left hs_ge_W s
          _ ≤ m'.factorial := pow_le_factorial_of_two_mul_le h2s_le_m
      exact_mod_cast hnat
    have hfac_le : (N.factorial : ℝ) * (m'.factorial : ℝ) ≤
        (2 : ℝ) ^ (k + L) * ((k.factorial : ℝ) * (L.factorial : ℝ)) := by
      have h1 : N.factorial * m'.factorial ≤ (k + L).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial hNL
        rw [show k + L - N = m' from rfl, mul_assoc] at hch
        calc N.factorial * m'.factorial
            ≤ (k + L).choose N * (N.factorial * m'.factorial) :=
              Nat.le_mul_of_pos_left _ (Nat.choose_pos hNL)
          _ = (k + L).factorial := hch
      have h2 : (k + L).factorial ≤ 2 ^ (k + L) * (k.factorial * L.factorial) := by
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k L)
        rw [Nat.add_sub_cancel_left, mul_assoc] at hch
        calc (k + L).factorial
            = (k + L).choose k * (k.factorial * L.factorial) := hch.symm
          _ ≤ 2 ^ (k + L) * (k.factorial * L.factorial) :=
              Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (k + L) k)
      exact_mod_cast h1.trans h2
    have hkL_le : k + L ≤ M * k := by
      have hL_le : (L : ℝ) ≤ α * k + β₁ :=
        (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (zero_le_one.trans hαk))
      have hM_ge : 1 + α + β₁ ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
      have hbeta_le : β₁ ≤ β₁ * (k : ℝ) := le_mul_of_one_le_right hβ₁.le hk_ge1
      have hreal : (k : ℝ) + (L : ℝ) ≤ (M : ℝ) * (k : ℝ) := by
        calc (k : ℝ) + (L : ℝ) ≤ (k : ℝ) + (α * k + β₁) := add_le_add_right hL_le _
          _ ≤ 1 * (k : ℝ) + α * (k : ℝ) + β₁ * (k : ℝ) := by linarith only [hk_ge1, hbeta_le]
          _ = (1 + α + β₁) * (k : ℝ) := by ring
          _ ≤ (M : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hM_ge (Nat.cast_nonneg k)
      exact_mod_cast (show ((k + L : ℕ) : ℝ) ≤ ((M * k : ℕ) : ℝ) by push_cast; exact hreal)
    have hpow2 : (2 : ℝ) ^ (k + L) ≤ ((2 : ℝ) ^ M) ^ k := by
      rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two hkL_le
    have hBbase_ge : (2 : ℝ) ^ M * (R + 1) * 2 ≤ (B_base : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have hden_pos : 0 < (k.factorial : ℝ) * ((1 / 2 : ℝ) * (L.factorial : ℝ)) := by positivity
    have hmfac_pos : 0 < (m'.factorial : ℝ) := Nat.cast_pos.mpr m'.factorial_pos
    have hBk_le : majorantSeq α β₁ γ₁ γ₂ cγ q β₀ k ≤
        ((2 * C₀) * ((2 : ℝ) ^ M) ^ k) / (m'.factorial : ℝ) := by
      rw [hBk, div_le_div_iff₀ hden_pos hmfac_pos]
      calc C₀ * (N.factorial : ℝ) * (m'.factorial : ℝ)
          = C₀ * ((N.factorial : ℝ) * (m'.factorial : ℝ)) := mul_assoc _ _ _
        _ ≤ C₀ * ((2 : ℝ) ^ (k + L) * ((k.factorial : ℝ) * (L.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hfac_le hC₀_pos.le
        _ ≤ C₀ * (((2 : ℝ) ^ M) ^ k * ((k.factorial : ℝ) * (L.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow2 (by positivity)) hC₀_pos.le
        _ = ((2 * C₀) * ((2 : ℝ) ^ M) ^ k) *
              ((k.factorial : ℝ) * ((1 / 2 : ℝ) * (L.factorial : ℝ))) := by ring
    have hnum_nonneg : 0 ≤ (2 * C₀) * ((2 : ℝ) ^ M) ^ k := by positivity
    have hBbase_pow_pos : 0 < (B_base : ℝ) ^ k := by positivity
    have hdiv_le : ((2 * C₀) * ((2 : ℝ) ^ M) ^ k) / (m'.factorial : ℝ) ≤
        ((2 * C₀) * ((2 : ℝ) ^ M) ^ k) / (B_base : ℝ) ^ k :=
      div_le_div_of_nonneg_left hnum_nonneg hBbase_pow_pos hBbase_pow_le_mfac
    calc majorantSeq α β₁ γ₁ γ₂ cγ q β₀ k * R ^ k
        ≤ (((2 * C₀) * ((2 : ℝ) ^ M) ^ k) / (m'.factorial : ℝ)) * R ^ k :=
          mul_le_mul_of_nonneg_right hBk_le (pow_nonneg hR k)
      _ ≤ (((2 * C₀) * ((2 : ℝ) ^ M) ^ k) / (B_base : ℝ) ^ k) * R ^ k :=
          mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hR k)
      _ = (2 * C₀) * (((2 : ℝ) ^ M * R) / (B_base : ℝ)) ^ k := by rw [div_pow, mul_pow]; ring
      _ ≤ (2 * C₀) * (1 / 2 : ℝ) ^ k := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          have h2M : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
          linarith only [hBbase_ge, h2M]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N₀]
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (mul_nonneg (by positivity) (majorantSeq_nonneg hcγ _)) (pow_nonneg hR _))
    (fun k ↦ ?_)
    (((summable_k_add_one_pow_mul_geom (t := 1 / 2) (by norm_num) (by norm_num) m).mul_left
      (2 * C₀)).comp_injective (add_left_injective N₀))
  have hle := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  calc (((k + N₀ : ℕ) : ℝ) + 1) ^ m * majorantSeq α β₁ γ₁ γ₂ cγ q β₀ (k + N₀) * R ^ (k + N₀)
      = (((k + N₀ : ℕ) : ℝ) + 1) ^ m * (majorantSeq α β₁ γ₁ γ₂ cγ q β₀ (k + N₀) * R ^ (k + N₀)) :=
        by ring
    _ ≤ (((k + N₀ : ℕ) : ℝ) + 1) ^ m * ((2 * C₀) * (1 / 2 : ℝ) ^ (k + N₀)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * C₀ * ((((k + N₀ : ℕ) : ℝ) + 1) ^ m * (1 / 2 : ℝ) ^ (k + N₀)) := by ring

private lemma stirling_log_gamma_error_le {x : ℝ} (hx : 1 ≤ x) :
    |Real.log (Real.Gamma x) -
        ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2)| ≤ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  set s : ℂ := (x : ℂ)
  have hs0 : s ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have harg : s.arg = 0 := Complex.arg_ofReal_of_nonneg hx0.le
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s) (δ := Real.pi / 2)
    Real.pi_div_two_pos (by linarith [Real.pi_pos])
    (by rw [harg, abs_zero]; linarith [Real.pi_pos]) hs0
  have hGnorm : ‖Complex.Gamma s‖ = Real.Gamma x := by
    rw [show Complex.Gamma s = (Real.Gamma x : ℂ) from Complex.Gamma_ofReal x,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hx0)]
  have hsnorm : ‖s‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  rw [hGnorm, hsnorm, hcos, sub_zero, one_pow, one_mul] at hst
  simpa [s, zero_mul, sub_zero] using hst.trans (div_le_self zero_le_two hx)

private lemma gamma_critical_tail_bound {α β₁ γ₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁)
    (hγ₂ : 0 < γ₂) :
    ∃ (C : ℝ) (M K₀ : ℕ), 0 < C ∧ 2 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      (1 ≤ (k : ℝ) ∧ 1 ≤ α * k ∧ 2 ≤ α * k + β₁) ∧
      Real.Gamma (γ₂ + (1 + α) * k) / ((k.factorial : ℝ) * Real.Gamma (α * k + β₁)) ≤
        C * ((k : ℝ) + 1) ^ M * ((1 + α) ^ (1 + α) / α ^ α) ^ k := by
  set K₀ : ℕ := max 2 (max (Nat.ceil (1 / α)) (Nat.ceil ((2 - β₁) / α)))
  set C₁ : ℝ := γ₂ + |γ₂ - 1 / 2| * γ₂ / (1 + α)
  set M : ℕ := Nat.ceil (max 0 (γ₂ - β₁ - 1 / 2))
  set C : ℝ := Real.exp (C₁ + (γ₂ - 1 / 2) * Real.log (1 + α) - (β₁ - 1 / 2) * Real.log α +
    (1 + β₁ - γ₂) - Real.log (2 * Real.pi) / 2 + 6)
  refine ⟨C, M, K₀, Real.exp_pos _, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hαk1 : 1 ≤ α * k := by
    have hceil : (1 / α) ≤ k :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans hk)))
    exact (div_le_iff₀' hα).mp hceil
  have hαkβ : 2 ≤ α * k + β₁ := by
    have hceil : (2 - β₁) / α ≤ k :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_right _ _).trans ((le_max_right _ _).trans hk)))
    linarith [(div_le_iff₀ hα).mp hceil]
  refine ⟨⟨hk1, hαk1, hαkβ⟩, ?_⟩
  set u : ℝ := γ₂ + (1 + α) * k
  set v : ℝ := (k : ℝ) + 1
  set w : ℝ := α * k + β₁
  have hu1 : 1 ≤ u := by dsimp [u]; nlinarith
  have hv1 : 1 ≤ v := by dsimp [v]; linarith
  have hw1 : 1 ≤ w := by dsimp [w]; linarith
  have hst_u := (abs_le.mp (stirling_log_gamma_error_le hu1)).2
  have hst_v := (abs_le.mp (stirling_log_gamma_error_le hv1)).1
  have hst_w := (abs_le.mp (stirling_log_gamma_error_le hw1)).1
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hw_pos : 0 < w := by linarith
  have h1α_pos : 0 < 1 + α := by linarith
  have h_log_u : (u - 1 / 2) * Real.log u ≤
      ((1 + α) * k + γ₂ - 1 / 2) * (Real.log (1 + α) + Real.log k) + C₁ := by
    have hr_pos : 0 < u / ((1 + α) * k) := by positivity
    have hlog_div : Real.log u - (Real.log (1 + α) + Real.log k) ≤ γ₂ / ((1 + α) * k) := by
      have heq : Real.log (u / ((1 + α) * k)) =
          Real.log u - (Real.log (1 + α) + Real.log k) := by
        rw [Real.log_div hu_pos.ne' (by positivity), Real.log_mul h1α_pos.ne' hk_pos.ne']
      rw [← heq]
      refine (Real.log_le_sub_one_of_pos hr_pos).trans_eq ?_
      dsimp [u]; field_simp [h1α_pos.ne', hk_pos.ne']; ring
    have hmul1 : (u - 1 / 2) * Real.log u ≤
        (u - 1 / 2) * (Real.log (1 + α) + Real.log k) + (u - 1 / 2) * (γ₂ / ((1 + α) * k)) := by
      calc (u - 1 / 2) * Real.log u
          ≤ (u - 1 / 2) * ((Real.log (1 + α) + Real.log k) + γ₂ / ((1 + α) * k)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = (u - 1 / 2) * (Real.log (1 + α) + Real.log k) +
            (u - 1 / 2) * (γ₂ / ((1 + α) * k)) := by ring
    have hmul2 : (u - 1 / 2) * (γ₂ / ((1 + α) * k)) ≤ C₁ := by
      have hub : u - 1 / 2 ≤ ((1 + α) + |γ₂ - 1 / 2|) * k := by
        have hle : γ₂ - 1 / 2 ≤ |γ₂ - 1 / 2| := le_abs_self _
        have hk_abs : |γ₂ - 1 / 2| ≤ |γ₂ - 1 / 2| * k := le_mul_of_one_le_right (abs_nonneg _) hk1
        dsimp [u]; linarith
      calc (u - 1 / 2) * (γ₂ / ((1 + α) * k))
          ≤ (((1 + α) + |γ₂ - 1 / 2|) * k) * (γ₂ / ((1 + α) * k)) :=
            mul_le_mul_of_nonneg_right hub (by positivity)
        _ = C₁ := by dsimp [C₁]; field_simp [h1α_pos.ne', hk_pos.ne']
    calc (u - 1 / 2) * Real.log u
        ≤ (u - 1 / 2) * (Real.log (1 + α) + Real.log k) + C₁ := by linarith
      _ = ((1 + α) * k + γ₂ - 1 / 2) * (Real.log (1 + α) + Real.log k) + C₁ := by
          dsimp [u]; ring_nf
  have h_log_v : -((v - 1 / 2) * Real.log v) ≤ -(k + 1 / 2) * Real.log k := by
    have h1 : Real.log k ≤ Real.log v := Real.log_le_log hk_pos (by dsimp [v]; linarith)
    have h2 : (k + 1 / 2) * Real.log k ≤ (v - 1 / 2) * Real.log v := by
      rw [show v - 1 / 2 = k + 1 / 2 by dsimp [v]; ring]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have h_log_w :
      -((w - 1 / 2) * Real.log w) ≤ -(α * k + β₁ - 1 / 2) * (Real.log α + Real.log k) := by
    have h1 : Real.log α + Real.log k ≤ Real.log w := by
      rw [← Real.log_mul hα.ne' hk_pos.ne']
      exact Real.log_le_log (by positivity) (by dsimp [w]; linarith)
    have h2 : (α * k + β₁ - 1 / 2) * (Real.log α + Real.log k) ≤ (w - 1 / 2) * Real.log w := by
      rw [show w - 1 / 2 = α * k + β₁ - 1 / 2 by dsimp [w]]
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
  have hM_bound : (γ₂ - β₁ - 1 / 2) * Real.log (k : ℝ) ≤ (M : ℝ) * Real.log ((k : ℝ) + 1) := by
    have h1 : γ₂ - β₁ - 1 / 2 ≤ (M : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
    have h2 : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hk_pos (by linarith)
    calc (γ₂ - β₁ - 1 / 2) * Real.log (k : ℝ)
        ≤ (M : ℝ) * Real.log (k : ℝ) := mul_le_mul_of_nonneg_right h1 hlogk_nn
      _ ≤ (M : ℝ) * Real.log ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)
  have hfac_eq : (k.factorial : ℝ) = Real.Gamma v := by
    rw [show v = (k : ℝ) + 1 from rfl, Real.Gamma_nat_eq_factorial]
  have hnum_pos : 0 < Real.Gamma u / ((k.factorial : ℝ) * Real.Gamma w) :=
    div_pos (Real.Gamma_pos_of_pos hu_pos)
      (mul_pos (Nat.cast_pos.mpr k.factorial_pos) (Real.Gamma_pos_of_pos hw_pos))
  have hrhs_pos : 0 < C * ((k : ℝ) + 1) ^ M * ((1 + α) ^ (1 + α) / α ^ α) ^ k := by positivity
  rw [← Real.log_le_log_iff hnum_pos hrhs_pos, hfac_eq,
    Real.log_div (Real.Gamma_pos_of_pos hu_pos).ne'
      (mul_pos (Real.Gamma_pos_of_pos hv_pos) (Real.Gamma_pos_of_pos hw_pos)).ne',
    Real.log_mul (Real.Gamma_pos_of_pos hv_pos).ne' (Real.Gamma_pos_of_pos hw_pos).ne']
  have hlog_lhs : Real.log (Real.Gamma u) - (Real.log (Real.Gamma v) + Real.log (Real.Gamma w)) ≤
      k * ((1 + α) * Real.log (1 + α) - α * Real.log α) + (γ₂ - β₁ - 1 / 2) * Real.log k +
        (C₁ + (γ₂ - 1 / 2) * Real.log (1 + α) - (β₁ - 1 / 2) * Real.log α +
          (1 + β₁ - γ₂) - Real.log (2 * Real.pi) / 2 + 6) := by
    have huvw : -u + v + w = 1 + β₁ - γ₂ := by dsimp [u, v, w]; ring
    linarith [hst_u, hst_v, hst_w, h_log_u, h_log_v, h_log_w]
  have hlog_rhs : Real.log (C * ((k : ℝ) + 1) ^ M * ((1 + α) ^ (1 + α) / α ^ α) ^ k) =
      (C₁ + (γ₂ - 1 / 2) * Real.log (1 + α) - (β₁ - 1 / 2) * Real.log α +
        (1 + β₁ - γ₂) - Real.log (2 * Real.pi) / 2 + 6) +
        (M : ℝ) * Real.log ((k : ℝ) + 1) +
        (k : ℝ) * ((1 + α) * Real.log (1 + α) - α * Real.log α) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne'
      (by positivity), Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_div (Real.rpow_pos_of_pos h1α_pos _).ne' (Real.rpow_pos_of_pos hα _).ne',
      Real.log_rpow h1α_pos, Real.log_rpow hα]
  linarith

private lemma exists_prabhakarFourCoeff_majorant {α q : ℝ} (hα : 0 < α) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 + α) {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂)
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    ∃ B : ℕ → ℝ, (∀ k : ℕ, 0 ≤ B k) ∧
      (∀ r : ℝ, 0 ≤ r → (q < 1 + α ∨ r < α ^ α / (1 + α) ^ (1 + α)) → ∀ m : ℕ,
        Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * B k * r ^ k)) ∧
      ∀ k : ℕ, ∀ β ∈ Set.Icc β₁ β₂, ∀ γ ∈ Set.Icc γ₁ γ₂,
        prabhakarFourCoeff α β γ q k ≤ B k := by
  have hcont_gamma : ContinuousOn Real.Gamma (Set.Icc γ₁ γ₂) := fun γ hγ ↦
    (Real.differentiableAt_Gamma fun m _ ↦ by
      have : 0 < γ := hγ₁.trans_le hγ.1
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  obtain ⟨γ₀, hγ₀_mem, hγ₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hγ₁₂) hcont_gamma
  set cγ : ℝ := Real.Gamma γ₀
  have hcγ_pos : 0 < cγ := Real.Gamma_pos_of_pos (hγ₁.trans_le hγ₀_mem.1)
  have hcont_inv_gamma : ContinuousOn (fun β : ℝ ↦ (Real.Gamma β)⁻¹) (Set.Icc β₁ β₂) :=
    ContinuousOn.inv₀ (fun β hβ ↦ (Real.differentiableAt_Gamma fun m _ ↦ by
      have : 0 < β := hβ₁.trans_le hβ.1
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt)
      fun β hβ ↦ (Real.Gamma_pos_of_pos (hβ₁.trans_le hβ.1)).ne'
  obtain ⟨β₀, _, _⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hβ₁₂) hcont_inv_gamma
  rcases hq.lt_or_eq with hlt | rfl
  · exact ⟨majorantSeq α β₁ γ₁ γ₂ cγ q β₀, majorantSeq_nonneg hcγ_pos,
      fun r hr _ m ↦ summable_majorantSeq_poly_mul_pow hα hβ₁ hq0 hlt hcγ_pos hr m,
      fun k β hβ γ hγ ↦ prabhakarFourCoeff_le_majorantSeq hα hβ₁ hγ₁ hq0 hcγ_pos
        (fun γ' hγ' ↦ hγ₀_min hγ') k hβ hγ⟩
  · have hγ₂_pos : 0 < γ₂ := hγ₁.trans_le hγ₁₂
    obtain ⟨C_tail, M, K₀, hC_tail, _, htail⟩ := gamma_critical_tail_bound hα hβ₁ hγ₂_pos
    obtain ⟨K_γ, hK_γ⟩ := exists_nat_gt ((2 - γ₁) / (1 + α))
    set K_st : ℕ := max K₀ K_γ
    set ρ : ℝ := α ^ α / (1 + α) ^ (1 + α)
    have hρ_pos : 0 < ρ := by positivity
    set base : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ M * ρ⁻¹ ^ k
    have hbase_pos : ∀ k : ℕ, 0 < base k := fun k ↦ by positivity
    set C_all : ℝ := max (cγ⁻¹ * C_tail)
      (∑ j ∈ Finset.range K_st, majorantSeq α β₁ γ₁ γ₂ cγ (1 + α) β₀ j / base j)
    have hC_all : 0 < C_all := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨fun k ↦ C_all * base k, fun k ↦ by positivity, fun r hr hconv m ↦ ?_,
      fun k β hβ γ hγ ↦ ?_⟩
    · have hr_lt : r < ρ := hconv.resolve_left (lt_irrefl _)
      have ht0 : 0 ≤ r / ρ := div_nonneg hr hρ_pos.le
      have ht1 : r / ρ < 1 := (div_lt_one hρ_pos).mpr hr_lt
      refine ((summable_k_add_one_pow_mul_geom ht0 ht1 (m + M)).mul_left C_all).congr fun k ↦ ?_
      dsimp only [base]
      rw [pow_add, inv_pow, ← inv_pow, div_pow]
      ring
    · by_cases hk : K_st ≤ k
      · obtain ⟨⟨_, _, hαkβ⟩, hgam_le⟩ := htail k ((le_max_left _ _).trans hk)
        have hk_γ : (K_γ : ℝ) ≤ k :=
          Nat.cast_le.mpr ((le_max_right _ _).trans hk)
        have hγk : 2 ≤ γ₁ + (1 + α) * k := by
          linarith [(div_lt_iff₀ (by linarith : 0 < 1 + α)).mp (hK_γ.trans_le hk_γ)]
        have hG_num : Real.Gamma (γ + (1 + α) * k) ≤ Real.Gamma (γ₂ + (1 + α) * k) :=
          Real.Gamma_strictMonoOn_Ici.monotoneOn
            (show 2 ≤ γ + (1 + α) * k by linarith [hγ.1])
            (show 2 ≤ γ₂ + (1 + α) * k by linarith [hγ.1, hγ.2])
            (by linarith [hγ.2])
        have hG_den : Real.Gamma (α * k + β₁) ≤ Real.Gamma (α * k + β) :=
          Real.Gamma_strictMonoOn_Ici.monotoneOn hαkβ (hαkβ.trans (by linarith [hβ.1]))
            (by linarith [hβ.1])
        have hγ_inv : (Real.Gamma γ)⁻¹ ≤ cγ⁻¹ := inv_anti₀ hcγ_pos (hγ₀_min hγ)
        have hbase_eq : ((1 + α) ^ (1 + α) / α ^ α) ^ k = ρ⁻¹ ^ k := by
          dsimp only [ρ]; rw [inv_div]
        rw [prabhakarFourCoeff_apply, div_eq_mul_inv (Real.Gamma (γ + (1 + α) * k))]
        calc Real.Gamma (γ + (1 + α) * k) * (Real.Gamma γ)⁻¹ /
              ((k.factorial : ℝ) * Real.Gamma (α * k + β))
            ≤ Real.Gamma (γ₂ + (1 + α) * k) * cγ⁻¹ /
                ((k.factorial : ℝ) * Real.Gamma (α * k + β₁)) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul hG_num hγ_inv (inv_nonneg.mpr (Real.Gamma_pos_of_pos
                  (hγ₁.trans_le hγ.1)).le) (by positivity))
                (mul_pos (Nat.cast_pos.mpr k.factorial_pos)
                  (Real.Gamma_pos_of_pos (by linarith)))
                (mul_le_mul_of_nonneg_left hG_den (Nat.cast_nonneg _))
          _ = cγ⁻¹ * (Real.Gamma (γ₂ + (1 + α) * k) /
                ((k.factorial : ℝ) * Real.Gamma (α * k + β₁))) := by ring
          _ ≤ cγ⁻¹ * (C_tail * ((k : ℝ) + 1) ^ M * ((1 + α) ^ (1 + α) / α ^ α) ^ k) :=
              mul_le_mul_of_nonneg_left hgam_le (by positivity)
          _ = (cγ⁻¹ * C_tail) * base k := by rw [hbase_eq]; dsimp only [base]; ring
          _ ≤ C_all * base k := mul_le_mul_of_nonneg_right (le_max_left _ _) (hbase_pos k).le
      · push Not at hk
        have hmaj := prabhakarFourCoeff_le_majorantSeq (β₀ := β₀) hα hβ₁ hγ₁ hq0 hcγ_pos
          (fun γ' hγ' ↦ hγ₀_min hγ') k hβ hγ
        have hsingle : majorantSeq α β₁ γ₁ γ₂ cγ (1 + α) β₀ k / base k ≤ C_all := by
          refine (Finset.single_le_sum (fun j _ ↦
            div_nonneg (majorantSeq_nonneg hcγ_pos j) (hbase_pos j).le)
            (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
        calc prabhakarFourCoeff α β γ (1 + α) k
            ≤ majorantSeq α β₁ γ₁ γ₂ cγ (1 + α) β₀ k := hmaj
          _ = (majorantSeq α β₁ γ₁ γ₂ cγ (1 + α) β₀ k / base k) * base k :=
              (div_mul_cancel₀ _ (hbase_pos k).ne').symm
          _ ≤ C_all * base k := mul_le_mul_of_nonneg_right hsingle (hbase_pos k).le

/-- Summability of the four-parameter Prabhakar series for $\alpha, \beta, \gamma > 0$ and
$0 \le q \le 1 + \alpha$ inside the convergence domain (all $z \in \mathbb{R}$ for
$q < 1 + \alpha$, and $|z| < \alpha^\alpha / (1 + \alpha)^{1 + \alpha}$ at $q = 1 + \alpha$). -/
theorem summable_prabhakarFour_term {α β γ q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 + α) {z : ℝ}
    (hz : q < 1 + α ∨ |z| < α ^ α / (1 + α) ^ (1 + α)) :
    Summable (fun k : ℕ ↦ prabhakarFourCoeff α β γ q k * z ^ k) := by
  obtain ⟨B, _, hB_sum, hB_le⟩ :=
    exists_prabhakarFourCoeff_majorant hα hq0 hq hβ le_rfl hγ le_rfl
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ B k * |z| ^ k)
    ((hB_sum |z| (abs_nonneg z) hz 0).congr fun k ↦ by simp [pow_zero]) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (prabhakarFourCoeff_pos hα hβ hγ hq0 k)]
  exact mul_le_mul_of_nonneg_right (hB_le k β ⟨le_rfl, le_rfl⟩ γ ⟨le_rfl, le_rfl⟩)
    (pow_nonneg (abs_nonneg z) k)

/-- Strict positivity of `prabhakarFour` on the nonnegative convergence domain for
$\alpha, \beta, \gamma > 0$ and $0 \le q \le 1 + \alpha$. -/
theorem prabhakarFour_pos {α β γ q z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 + α) (hz0 : 0 ≤ z)
    (hz : q < 1 + α ∨ z < α ^ α / (1 + α) ^ (1 + α)) :
    0 < prabhakarFour α β γ q z := by
  rw [prabhakarFour_def]
  have hz_abs : q < 1 + α ∨ |z| < α ^ α / (1 + α) ^ (1 + α) := by
    rwa [abs_of_nonneg hz0]
  refine (summable_prabhakarFour_term hα hβ hγ hq0 hq hz_abs).tsum_pos (fun k ↦ ?_) 0 ?_
  · exact mul_nonneg (prabhakarFourCoeff_pos hα hβ hγ hq0 k).le (pow_nonneg hz0 k)
  · simp only [pow_zero, mul_one]
    exact prabhakarFourCoeff_pos hα hβ hγ hq0 0

/-! ### 2. Two-Kernel Mixed Derivatives and One-Kernel Quotient Monotonicity -/

private lemma contDiffOn_log_Gamma_Ioi :
    ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.log (Real.Gamma x)) (Set.Ioi 0) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x (hx : 0 < x) ↦ (Real.hasDerivAt_log_Gamma fun m _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have hderiv : EqOn (deriv (fun x : ℝ ↦ Real.log (Real.Gamma x))) Real.digamma (Set.Ioi 0) :=
    fun x (hx : 0 < x) ↦
      (Real.hasDerivAt_log_Gamma fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).deriv
  have hdig : ContDiffOn ℝ 1 Real.digamma (Set.Ioi 0) := by
    simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).of_le (by simp)
  exact hdig.congr hderiv

private lemma hasDerivAt_log_prabhakarFourCoeff_gamma {α β γ q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hq0 : 0 ≤ q) (k : ℕ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (prabhakarFourCoeff α β s q k))
      (Real.digamma (γ + q * k) - Real.digamma γ) γ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma (s + q * k)))
      (Real.digamma (γ + q * k)) γ := by
    have hcomp := (Real.hasDerivAt_log_Gamma fun m _ ↦ by
      have : 0 < γ + q * k := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp γ ((hasDerivAt_id' γ).add_const (q * k))
    simpa only [Function.comp_def, mul_one] using hcomp
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma s)) (Real.digamma γ) γ :=
    Real.hasDerivAt_log_Gamma fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ((h1.sub h2).sub_const
    (Real.log ((k.factorial : ℝ) * Real.Gamma (α * k + β)))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hγ] with s (hs : 0 < s)
  have hs1 : 0 < s + q * k := by positivity
  have hs2 : 0 < (k.factorial : ℝ) * Real.Gamma (α * k + β) := by positivity
  dsimp only [Pi.sub_apply]
  rw [prabhakarFourCoeff_apply,
    Real.log_div (div_pos (Real.Gamma_pos_of_pos hs1) (Real.Gamma_pos_of_pos hs)).ne' hs2.ne',
    Real.log_div (Real.Gamma_pos_of_pos hs1).ne' (Real.Gamma_pos_of_pos hs).ne']

private lemma hasDerivAt_log_prabhakarFourCoeff_beta {α β γ q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hq0 : 0 ≤ q) (k : ℕ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (prabhakarFourCoeff α s γ q k))
      (-Real.digamma (α * k + β)) β := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma (α * k + s)))
      (Real.digamma (α * k + β)) β := by
    have hcomp := (Real.hasDerivAt_log_Gamma fun m _ ↦ by
      have : 0 < α * k + β := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp β ((hasDerivAt_id' β).const_add (α * k))
    simpa only [Function.comp_def, mul_one] using hcomp
  have hd_sub := ((hasDerivAt_const β (Real.log (Real.Gamma (γ + q * k) / Real.Gamma γ))).sub_const
    (Real.log (k.factorial : ℝ))).sub h1
  simp only [zero_sub] at hd_sub
  refine hd_sub.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hβ] with s (hs : 0 < s)
  have hs1 : 0 < Real.Gamma (γ + q * k) / Real.Gamma γ :=
    div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hγ)
  have hs2 : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hs3 : 0 < Real.Gamma (α * k + s) := Real.Gamma_pos_of_pos (by positivity)
  dsimp only [Pi.sub_apply]
  rw [prabhakarFourCoeff_apply, Real.log_div hs1.ne' (mul_pos hs2 hs3).ne',
    Real.log_mul hs2.ne' hs3.ne']
  ring

private lemma abs_digamma_le_of_mem_Icc {c₁ c₂ s : ℝ} (hc₁ : 0 < c₁) (hs : 0 ≤ s)
    {c : ℝ} (hc : c ∈ Set.Icc c₁ c₂) (k : ℕ) :
    |Real.digamma (c + s * k)| ≤ (|Real.log c₁| + c₂ + s + 1 / c₁) * ((k : ℝ) + 1) := by
  set x : ℝ := c + s * k
  have hx : c₁ ≤ x := by dsimp [x]; linarith [hc.1, mul_nonneg hs (Nat.cast_nonneg (α := ℝ) k)]
  have hx_pos : 0 < x := hc₁.trans_le hx
  have hc2_pos : 0 < c₂ := hc₁.trans_le (hc.1.trans hc.2)
  have hdiff := Real.abs_digamma_sub_log_le hx_pos
  have hlog_le : |Real.log x| ≤ |Real.log c₁| + (c₂ + s) * ((k : ℝ) + 1) := by
    by_cases hx1 : x ≤ 1
    · rw [abs_of_nonpos (Real.log_nonpos hx_pos.le hx1),
        abs_of_nonpos (Real.log_nonpos hc₁.le (hx.trans hx1))]
      have hmono := Real.log_le_log hc₁ hx
      have hnonneg : 0 ≤ (c₂ + s) * ((k : ℝ) + 1) := by positivity
      linarith
    · push Not at hx1
      rw [abs_of_pos (Real.log_pos hx1)]
      have h1 := Real.log_le_sub_one_of_pos hx_pos
      have hx_ub : x ≤ (c₂ + s) * ((k : ℝ) + 1) := by
        dsimp [x]; nlinarith [hc.2, hc2_pos, hs, Nat.cast_nonneg (α := ℝ) k]
      linarith [abs_nonneg (Real.log c₁)]
  have hinv_le : 1 / x ≤ 1 / c₁ := one_div_le_one_div_of_le hc₁ hx
  have hdig_abs : |Real.digamma x| ≤ |Real.log x| + 1 / x := by
    have htri := abs_add_le (Real.digamma x - Real.log x) (Real.log x)
    rw [sub_add_cancel] at htri; linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc |Real.digamma x| ≤ |Real.log x| + 1 / x := hdig_abs
    _ ≤ (|Real.log c₁| + (c₂ + s) * ((k : ℝ) + 1)) + 1 / c₁ := add_le_add hlog_le hinv_le
    _ ≤ (|Real.log c₁| + 1 / c₁) * ((k : ℝ) + 1) + (c₂ + s) * ((k : ℝ) + 1) := by
        nlinarith [abs_nonneg (Real.log c₁), show 0 ≤ 1 / c₁ by positivity]
    _ = (|Real.log c₁| + c₂ + s + 1 / c₁) * ((k : ℝ) + 1) := by ring

private lemma hasMixedRegularity_prabhakarFour_gamma {α β q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 + α) :
    HasMixedRegularity Measure.count Set.univ (prabhakarDomain α q) (Set.Ioi 0)
      (powerSeriesWeight fun γ' k ↦ prabhakarFourCoeff α β γ' q k) := by
  refine hasMixedRegularity_powerSeries
    (isOpen_prabhakarDomain α q) (prabhakarDomain_subset_Ioi α q) isOpen_Ioi
    (fun γ' hγ' k ↦ prabhakarFourCoeff_pos hα hβ hγ' hq0 k)
    (fun k ↦ ?_)
    (fun z hz γ' hγ' ↦ by
      obtain ⟨hz0, hz_conv⟩ := (mem_prabhakarDomain_iff hq).mp hz
      rw [← abs_of_pos hz0] at hz_conv
      exact summable_prabhakarFour_term hα hβ hγ' hq0 hq hz_conv)
    (fun b hb ↦ exists_gt_mem_prabhakarDomain hb)
    (fun γ₁ γ₂ hγ₁₂ hsub r hr ↦ ?_)
  · have heq : EqOn (fun γ' : ℝ ↦ Real.log (prabhakarFourCoeff α β γ' q k))
        (fun γ' : ℝ ↦ Real.log (Real.Gamma (γ' + q * k)) - Real.log (Real.Gamma γ') -
          Real.log ((k.factorial : ℝ) * Real.Gamma (α * k + β))) (Set.Ioi 0) := by
      intro γ' (hγ' : 0 < γ')
      have h1 : 0 < γ' + q * k := by positivity
      have h2 : 0 < (k.factorial : ℝ) * Real.Gamma (α * k + β) := by positivity
      dsimp only
      rw [prabhakarFourCoeff_apply,
        Real.log_div (div_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos hγ')).ne' h2.ne',
        Real.log_div (Real.Gamma_pos_of_pos h1).ne' (Real.Gamma_pos_of_pos hγ').ne']
    have hshift : ContDiffOn ℝ 2 (fun γ' : ℝ ↦ Real.log (Real.Gamma (γ' + q * k))) (Set.Ioi 0) :=
      contDiffOn_log_Gamma_Ioi.comp (contDiffOn_id.add contDiffOn_const) fun γ' (hγ' : 0 < γ') ↦ by
        change 0 < γ' + q * k; positivity
    exact ((hshift.sub contDiffOn_log_Gamma_Ioi).sub contDiffOn_const).congr heq
  · have hγ₁ : 0 < γ₁ := hsub ⟨le_rfl, hγ₁₂⟩
    have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ₁₂
    obtain ⟨hr0, hr_conv⟩ := (mem_prabhakarDomain_iff hq).mp hr
    obtain ⟨B, _, hB_sum, hB_le⟩ :=
      exists_prabhakarFourCoeff_majorant hα hq0 hq hβ le_rfl hγ₁ hγ₁₂
    set C_γ : ℝ := (|Real.log γ₁| + γ₂ + q + 1 / γ₁) + (|Real.log γ₁| + γ₂ + 0 + 1 / γ₁)
    have hCγ_nonneg : 0 ≤ C_γ := by dsimp only [C_γ]; positivity
    refine ⟨B, fun k ↦ C_γ * ((k : ℝ) + 1) * B k,
      (hB_sum r hr0.le hr_conv 0).congr (fun k ↦ by simp [pow_zero]),
      ((hB_sum r hr0.le hr_conv 1).mul_left C_γ).congr (fun k ↦ by simp [pow_one]; ring),
      fun k γ' hγ' ↦ ⟨hB_le k β ⟨le_rfl, le_rfl⟩ γ' hγ', ?_⟩⟩
    have hγ'_pos : 0 < γ' := hγ₁.trans_le hγ'.1
    have hc_pos := prabhakarFourCoeff_pos hα hβ hγ'_pos hq0 k
    have hc_deriv : deriv (fun s : ℝ ↦ prabhakarFourCoeff α β s q k) γ' =
        (Real.digamma (γ' + q * k) - Real.digamma γ') * prabhakarFourCoeff α β γ' q k := by
      have hd := ((hasDerivAt_log_prabhakarFourCoeff_gamma hα hβ hγ'_pos hq0 k).exp
        ).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioi.mem_nhds hγ'_pos] with s (hs : 0 < s)
          exact (Real.exp_log (prabhakarFourCoeff_pos hα hβ hs hq0 k)).symm)
      have hderiv := hd.deriv
      rw [Real.exp_log hc_pos, mul_comm] at hderiv; exact hderiv
    rw [hc_deriv, abs_mul, abs_of_pos hc_pos]
    have hbd1 := abs_digamma_le_of_mem_Icc hγ₁ hq0 hγ' k
    have hbd2 : |Real.digamma γ'| ≤ (|Real.log γ₁| + γ₂ + 0 + 1 / γ₁) * ((k : ℝ) + 1) := by
      simpa using abs_digamma_le_of_mem_Icc hγ₁ le_rfl hγ' k
    have hdiff_abs : |Real.digamma (γ' + q * k) - Real.digamma γ'| ≤ C_γ * ((k : ℝ) + 1) := by
      calc |Real.digamma (γ' + q * k) - Real.digamma γ'|
          ≤ |Real.digamma (γ' + q * k)| + |Real.digamma γ'| := abs_sub _ _
        _ ≤ C_γ * ((k : ℝ) + 1) := by
            have := add_le_add hbd1 hbd2; dsimp only [C_γ]; linarith
    exact mul_le_mul hdiff_abs (hB_le k β ⟨le_rfl, le_rfl⟩ γ' hγ') hc_pos.le
      (mul_nonneg hCγ_nonneg (by positivity))

private lemma hasMixedRegularity_prabhakarFour_beta {α γ q : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 + α) :
    HasMixedRegularity Measure.count Set.univ (prabhakarDomain α q) (Set.Ioi 0)
      (powerSeriesWeight fun β' k ↦ prabhakarFourCoeff α β' γ q k) := by
  refine hasMixedRegularity_powerSeries
    (isOpen_prabhakarDomain α q) (prabhakarDomain_subset_Ioi α q) isOpen_Ioi
    (fun β' hβ' k ↦ prabhakarFourCoeff_pos hα hβ' hγ hq0 k)
    (fun k ↦ ?_)
    (fun z hz β' hβ' ↦ by
      obtain ⟨hz0, hz_conv⟩ := (mem_prabhakarDomain_iff hq).mp hz
      rw [← abs_of_pos hz0] at hz_conv
      exact summable_prabhakarFour_term hα hβ' hγ hq0 hq hz_conv)
    (fun b hb ↦ exists_gt_mem_prabhakarDomain hb)
    (fun β₁ β₂ hβ₁₂ hsub r hr ↦ ?_)
  · have heq : EqOn (fun β' : ℝ ↦ Real.log (prabhakarFourCoeff α β' γ q k))
        (fun β' : ℝ ↦ Real.log (Real.Gamma (γ + q * k) / Real.Gamma γ) -
          Real.log (k.factorial : ℝ) - Real.log (Real.Gamma (α * k + β'))) (Set.Ioi 0) := by
      intro β' (hβ' : 0 < β')
      have h1 : 0 < Real.Gamma (γ + q * k) / Real.Gamma γ :=
        div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hγ)
      have h2 : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
      have h3 : 0 < Real.Gamma (α * k + β') := Real.Gamma_pos_of_pos (by positivity)
      dsimp only
      rw [prabhakarFourCoeff_apply, Real.log_div h1.ne' (mul_pos h2 h3).ne',
        Real.log_mul h2.ne' h3.ne']
      ring
    have hshift : ContDiffOn ℝ 2 (fun β' : ℝ ↦ Real.log (Real.Gamma (α * k + β'))) (Set.Ioi 0) :=
      contDiffOn_log_Gamma_Ioi.comp (contDiffOn_const.add contDiffOn_id) fun β' (hβ' : 0 < β') ↦ by
        change 0 < α * k + β'; positivity
    exact ((contDiffOn_const.sub contDiffOn_const).sub hshift).congr heq
  · have hβ₁ : 0 < β₁ := hsub ⟨le_rfl, hβ₁₂⟩
    have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ₁₂
    obtain ⟨hr0, hr_conv⟩ := (mem_prabhakarDomain_iff hq).mp hr
    obtain ⟨B, _, hB_sum, hB_le⟩ :=
      exists_prabhakarFourCoeff_majorant hα hq0 hq hβ₁ hβ₁₂ hγ le_rfl
    set C_β : ℝ := |Real.log β₁| + β₂ + α + 1 / β₁
    have hCβ_nonneg : 0 ≤ C_β := by dsimp only [C_β]; positivity
    refine ⟨B, fun k ↦ C_β * ((k : ℝ) + 1) * B k,
      (hB_sum r hr0.le hr_conv 0).congr (fun k ↦ by simp [pow_zero]),
      ((hB_sum r hr0.le hr_conv 1).mul_left C_β).congr (fun k ↦ by simp [pow_one]; ring),
      fun k β' hβ' ↦ ⟨hB_le k β' hβ' γ ⟨le_rfl, le_rfl⟩, ?_⟩⟩
    have hβ'_pos : 0 < β' := hβ₁.trans_le hβ'.1
    have hc_pos := prabhakarFourCoeff_pos hα hβ'_pos hγ hq0 k
    have hc_deriv : deriv (fun s : ℝ ↦ prabhakarFourCoeff α s γ q k) β' =
        (-Real.digamma (α * k + β')) * prabhakarFourCoeff α β' γ q k := by
      have hd := ((hasDerivAt_log_prabhakarFourCoeff_beta hα hβ'_pos hγ hq0 k).exp
        ).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioi.mem_nhds hβ'_pos] with s (hs : 0 < s)
          exact (Real.exp_log (prabhakarFourCoeff_pos hα hs hγ hq0 k)).symm)
      have hderiv := hd.deriv
      rw [Real.exp_log hc_pos, mul_comm] at hderiv; exact hderiv
    rw [hc_deriv, abs_mul, abs_neg, abs_of_pos hc_pos]
    have hbd : |Real.digamma (β' + α * k)| ≤ C_β * ((k : ℝ) + 1) :=
      abs_digamma_le_of_mem_Icc hβ₁ hα.le hβ' k
    rw [add_comm β' (α * k)] at hbd
    exact mul_le_mul hbd (hB_le k β' hβ' γ ⟨le_rfl, le_rfl⟩) hc_pos.le
      (mul_nonneg hCβ_nonneg (by positivity))

private lemma thetaKernel_powerSeries_eq_deriv_log {c : ℝ → ℕ → ℝ} {z θ : ℝ} {k : ℕ}
    (hc : ∀ᶠ s in 𝓝 θ, 0 < c s k) (hz : 0 < z) :
    thetaKernel (powerSeriesWeight c) z θ k = deriv (fun s : ℝ ↦ Real.log (c s k)) θ := by
  rw [thetaKernel_def]
  have hev : (fun s : ℝ ↦ Real.log (powerSeriesWeight c z s k)) =ᶠ[𝓝 θ]
      fun s : ℝ ↦ Real.log (c s k) + Real.log (z ^ k) := by
    filter_upwards [hc] with s hs
    rw [powerSeriesWeight_apply, Real.log_mul hs.ne' (pow_pos hz k).ne']
  rw [hev.deriv_eq, deriv_add_const]

/-- Two-kernel mixed derivative inequality in $(z, \gamma)$ for the four-parameter Prabhakar
function across $0 < q \le 1 + \alpha$ in the convergence domain:
$\partial_z \partial_\gamma \log E_{\alpha,\beta}^{\gamma,q}(z) \ge 0$. -/
theorem deriv_deriv_log_prabhakarFour_gamma_nonneg {α β γ q z : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hq : 0 < q) (hq_ub : q ≤ 1 + α) (hz : 0 < z)
    (hz_conv : q < 1 + α ∨ z < α ^ α / (1 + α) ^ (1 + α)) :
    0 ≤ deriv (fun z' ↦ deriv (fun γ' ↦ Real.log (prabhakarFour α β γ' q z')) γ) z := by
  let c : ℝ → ℕ → ℝ := fun γ' k ↦ prabhakarFourCoeff α β γ' q k
  have hw := hasMixedRegularity_prabhakarFour_gamma hα hβ hq.le hq_ub
  have hθ_eq : thetaKernel (powerSeriesWeight c) z γ =
      fun k : ℕ ↦ Real.digamma (γ + q * k) - Real.digamma γ := by
    ext k
    have hev : ∀ᶠ s in 𝓝 γ, 0 < c s k := by
      filter_upwards [isOpen_Ioi.mem_nhds hγ] with s hs
      exact prabhakarFourCoeff_pos hα hβ hs hq.le k
    rw [thetaKernel_powerSeries_eq_deriv_log hev hz]
    exact (hasDerivAt_log_prabhakarFourCoeff_gamma hα hβ hγ hq.le k).deriv
  have hθ_strict : StrictMono (thetaKernel (powerSeriesWeight c) z γ) := by
    rw [hθ_eq]
    intro k₁ k₂ hk
    have hlt : γ + q * (k₁ : ℝ) < γ + q * (k₂ : ℝ) := by
      have : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk; nlinarith
    have hdig := Real.strictMonoOn_digamma_Ioi (by positivity : 0 < γ + q * (k₁ : ℝ))
      (by positivity : 0 < γ + q * (k₂ : ℝ)) hlt
    linarith
  have hsign : monotonicitySign (thetaKernel (powerSeriesWeight c) z γ) = 1 :=
    monotonicitySignOn_of_strictMonoOn ⟨0, trivial, 1, trivial, Nat.zero_ne_one⟩
      (hθ_strict.strictMonoOn _)
  have hz_mem : z ∈ prabhakarDomain α q := (mem_prabhakarDomain_iff hq_ub).mpr ⟨hz, hz_conv⟩
  have hres := powerSeries_mixed_sign_rule_symm (isOpen_prabhakarDomain α q)
    (prabhakarDomain_subset_Ioi α q) isOpen_Ioi hw hz_mem hγ (Or.inl hθ_strict.monotone)
  rw [hsign, one_mul] at hres
  exact hres

/-- Two-kernel mixed derivative inequality in $(z, \beta)$ for the four-parameter Prabhakar
function across $0 < q \le 1 + \alpha$ in the convergence domain:
$\partial_z \partial_\beta \log E_{\alpha,\beta}^{\gamma,q}(z) \le 0$. -/
theorem deriv_deriv_log_prabhakarFour_beta_nonpos {α β γ q z : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hq : 0 < q) (hq_ub : q ≤ 1 + α) (hz : 0 < z)
    (hz_conv : q < 1 + α ∨ z < α ^ α / (1 + α) ^ (1 + α)) :
    deriv (fun z' ↦ deriv (fun β' ↦ Real.log (prabhakarFour α β' γ q z')) β) z ≤ 0 := by
  let c : ℝ → ℕ → ℝ := fun β' k ↦ prabhakarFourCoeff α β' γ q k
  have hw := hasMixedRegularity_prabhakarFour_beta hα hγ hq.le hq_ub
  have hθ_eq : thetaKernel (powerSeriesWeight c) z β =
      fun k : ℕ ↦ -Real.digamma (α * k + β) := by
    ext k
    have hev : ∀ᶠ s in 𝓝 β, 0 < c s k := by
      filter_upwards [isOpen_Ioi.mem_nhds hβ] with s hs
      exact prabhakarFourCoeff_pos hα hs hγ hq.le k
    rw [thetaKernel_powerSeries_eq_deriv_log hev hz]
    exact (hasDerivAt_log_prabhakarFourCoeff_beta hα hβ hγ hq.le k).deriv
  have hθ_strict : StrictAnti (thetaKernel (powerSeriesWeight c) z β) := by
    rw [hθ_eq]
    intro k₁ k₂ hk
    have hlt : α * (k₁ : ℝ) + β < α * (k₂ : ℝ) + β := by
      have : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk; nlinarith
    have hdig := Real.strictMonoOn_digamma_Ioi (by positivity : 0 < α * (k₁ : ℝ) + β)
      (by positivity : 0 < α * (k₂ : ℝ) + β) hlt
    linarith
  have hsign : monotonicitySign (thetaKernel (powerSeriesWeight c) z β) = -1 :=
    monotonicitySignOn_of_strictAntiOn ⟨0, trivial, 1, trivial, Nat.zero_ne_one⟩
      (hθ_strict.strictAntiOn _)
  have hz_mem : z ∈ prabhakarDomain α q := (mem_prabhakarDomain_iff hq_ub).mpr ⟨hz, hz_conv⟩
  have hres := powerSeries_mixed_sign_rule_symm (isOpen_prabhakarDomain α q)
    (prabhakarDomain_subset_Ioi α q) isOpen_Ioi hw hz_mem hβ (Or.inr hθ_strict.antitone)
  rw [hsign] at hres
  have hres' :
      0 ≤ -1 * deriv (fun z' ↦ deriv (fun β' ↦ Real.log (prabhakarFour α β' γ q z')) β) z :=
    hres
  linarith

private lemma strictMonoOn_Gamma_add_div_Gamma {d : ℝ} (hd : 0 < d) :
    StrictMonoOn (fun x : ℝ ↦ Real.Gamma (x + d) / Real.Gamma x) (Set.Ioi 0) := by
  have hlog_mono : StrictMonoOn (fun x : ℝ ↦ Real.log (Real.Gamma (x + d) / Real.Gamma x))
      (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have heq : EqOn (fun y : ℝ ↦ Real.log (Real.Gamma (y + d) / Real.Gamma y))
          (fun y : ℝ ↦ Real.log (Real.Gamma (y + d)) - Real.log (Real.Gamma y)) (Set.Ioi 0) := by
        intro y hy
        dsimp only
        rw [Real.log_div (Real.Gamma_pos_of_pos (by linarith [show 0 < y from hy])).ne'
          (Real.Gamma_pos_of_pos hy).ne']
      exact (((contDiffOn_log_Gamma_Ioi.comp (contDiffOn_id.add contDiffOn_const)
        fun y hy ↦ by change 0 < y + d; linarith [show 0 < y from hy]).sub
        contDiffOn_log_Gamma_Ioi).continuousOn.congr heq) x hx
    · rw [interior_Ioi] at hx
      have hx0 : 0 < x := hx
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.Gamma (y + d)))
          (Real.digamma (x + d)) x := by
        have hcomp := (Real.hasDerivAt_log_Gamma fun m hm ↦ by
          have : 0 < x + d := by linarith
          linarith [Nat.cast_nonneg (α := ℝ) m]).comp x ((hasDerivAt_id' x).add_const d)
        simpa only [Function.comp_def, mul_one] using hcomp
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.Gamma y)) (Real.digamma x) x :=
        Real.hasDerivAt_log_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd_sub := h1.sub h2
      have hev : (fun y : ℝ ↦ Real.log (Real.Gamma (y + d) / Real.Gamma y)) =ᶠ[𝓝 x]
          (fun y : ℝ ↦ Real.log (Real.Gamma (y + d))) - fun y : ℝ ↦ Real.log (Real.Gamma y) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx0] with y hy
        exact Real.log_div (Real.Gamma_pos_of_pos (by linarith [show 0 < y from hy])).ne'
          (Real.Gamma_pos_of_pos hy).ne'
      rw [(hd_sub.congr_of_eventuallyEq hev).deriv]
      have hdig := Real.strictMonoOn_digamma_Ioi hx0 (show 0 < x + d by linarith) (by linarith)
      linarith
  intro x hx y hy hxy
  have hpos_x : 0 < Real.Gamma (x + d) / Real.Gamma x :=
    div_pos (Real.Gamma_pos_of_pos (by linarith [show 0 < x from hx])) (Real.Gamma_pos_of_pos hx)
  have hpos_y : 0 < Real.Gamma (y + d) / Real.Gamma y :=
    div_pos (Real.Gamma_pos_of_pos (by linarith [show 0 < y from hy])) (Real.Gamma_pos_of_pos hy)
  exact (Real.log_lt_log_iff hpos_x hpos_y).mp (hlog_mono hx hy hxy)

private lemma prabhakarFourCoeff_div_gamma {α β γ₁ γ₂ q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hq : 0 ≤ q) (k : ℕ) :
    prabhakarFourCoeff α β γ₁ q k / prabhakarFourCoeff α β γ₂ q k =
      (Real.Gamma γ₂ / Real.Gamma γ₁) *
        (Real.Gamma (γ₁ + q * k) / Real.Gamma (γ₂ + q * k)) := by
  rw [prabhakarFourCoeff_apply, prabhakarFourCoeff_apply]
  have hden_ne : (k.factorial : ℝ) * Real.Gamma (α * k + β) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr k.factorial_pos) (Real.Gamma_pos_of_pos (by positivity))).ne'
  rw [div_div_div_cancel_right₀ hden_ne]
  field_simp [(Real.Gamma_pos_of_pos hγ₁).ne', (Real.Gamma_pos_of_pos hγ₂).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < γ₂ + q * k)).ne']

private lemma prabhakarFourCoeff_div_beta {α β₁ β₂ γ q : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hq : 0 ≤ q) (k : ℕ) :
    prabhakarFourCoeff α β₁ γ q k / prabhakarFourCoeff α β₂ γ q k =
      Real.Gamma (α * k + β₂) / Real.Gamma (α * k + β₁) := by
  rw [prabhakarFourCoeff_apply, prabhakarFourCoeff_apply]
  have hnum_ne : Real.Gamma (γ + q * k) / Real.Gamma γ ≠ 0 :=
    (div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hγ)).ne'
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hg1_ne : Real.Gamma (α * k + β₁) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2_ne : Real.Gamma (α * k + β₂) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hnum_ne, hfac_ne, hg1_ne, hg2_ne]

private lemma prabhakarFour_quotient_sign_nonneg {c : ℝ → ℕ → ℝ} {α q θ₁ θ₂ z : ℝ} (s : ℝ)
    (hc_pos : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ, 0 < c θ k)
    (hc_sum : ∀ θ : ℝ, 0 < θ → ∀ z' ∈ prabhakarDomain α q, Summable (fun k : ℕ ↦ c θ k * z' ^ k))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hz : z ∈ prabhakarDomain α q)
    (hcase : (s = 1 ∧ StrictMono (fun k : ℕ ↦ c θ₁ k / c θ₂ k)) ∨
      (s = -1 ∧ StrictAnti (fun k : ℕ ↦ c θ₁ k / c θ₂ k))) :
    0 ≤ s * deriv (fun z' ↦ powerSeriesSum c z' θ₁ / powerSeriesSum c z' θ₂) z := by
  rcases hcase with ⟨rfl, hmono⟩ | ⟨rfl, hanti⟩
  · have hsign : monotonicitySign (fun k : ℕ ↦ c θ₁ k / c θ₂ k) = 1 :=
      monotonicitySignOn_of_strictMonoOn ⟨0, trivial, 1, trivial, Nat.zero_ne_one⟩
        (hmono.strictMonoOn _)
    have hres := powerSeries_quotient_sign_rule (c := c) (isOpen_prabhakarDomain α q)
      (prabhakarDomain_subset_Ioi α q) (hc_pos θ₁ hθ₁) (hc_pos θ₂ hθ₂) (hc_sum θ₁ hθ₁)
      (hc_sum θ₂ hθ₂) (fun b hb ↦ exists_gt_mem_prabhakarDomain hb) hz (Or.inl hmono.monotone)
    rwa [hsign] at hres
  · have hsign : monotonicitySign (fun k : ℕ ↦ c θ₁ k / c θ₂ k) = -1 :=
      monotonicitySignOn_of_strictAntiOn ⟨0, trivial, 1, trivial, Nat.zero_ne_one⟩
        (hanti.strictAntiOn _)
    have hres := powerSeries_quotient_sign_rule (c := c) (isOpen_prabhakarDomain α q)
      (prabhakarDomain_subset_Ioi α q) (hc_pos θ₁ hθ₁) (hc_pos θ₂ hθ₂) (hc_sum θ₁ hθ₁)
      (hc_sum θ₂ hθ₂) (fun b hb ↦ exists_gt_mem_prabhakarDomain hb) hz (Or.inr hanti.antitone)
    rwa [hsign] at hres

/-- One-kernel quotient monotonicity in $\gamma$ for the four-parameter Prabhakar function across
$0 < q \le 1 + \alpha$ in the convergence domain:
$\mathrm{sgn}(\gamma_1 - \gamma_2)\,\partial_z
\bigl(E_{\alpha,\beta}^{\gamma_1,q}(z) / E_{\alpha,\beta}^{\gamma_2,q}(z)\bigr) \ge 0$. -/
theorem sgn_mul_deriv_div_prabhakarFour_gamma_nonneg {α β γ₁ γ₂ q z : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hq : 0 < q) (hq_ub : q ≤ 1 + α) (hz : 0 < z)
    (hz_conv : q < 1 + α ∨ z < α ^ α / (1 + α) ^ (1 + α)) :
    0 ≤ sgn (γ₁ - γ₂) *
      deriv (fun z' ↦ prabhakarFour α β γ₁ q z' / prabhakarFour α β γ₂ q z') z := by
  let c : ℝ → ℕ → ℝ := fun γ' k ↦ prabhakarFourCoeff α β γ' q k
  have hc_pos : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ, 0 < c θ k :=
    fun θ hθ k ↦ prabhakarFourCoeff_pos hα hβ hθ hq.le k
  have hc_sum : ∀ θ : ℝ, 0 < θ → ∀ z' ∈ prabhakarDomain α q,
      Summable (fun k : ℕ ↦ c θ k * z' ^ k) := by
    intro θ hθ z' hz'
    obtain ⟨hz'0, hz'c⟩ := (mem_prabhakarDomain_iff hq_ub).mp hz'
    rw [← abs_of_pos hz'0] at hz'c
    exact summable_prabhakarFour_term hα hβ hθ hq.le hq_ub hz'c
  have hz_mem : z ∈ prabhakarDomain α q := (mem_prabhakarDomain_iff hq_ub).mpr ⟨hz, hz_conv⟩
  have hf_eq : (fun z' ↦ prabhakarFour α β γ₁ q z' / prabhakarFour α β γ₂ q z') =
      fun z' ↦ powerSeriesSum c z' γ₁ / powerSeriesSum c z' γ₂ :=
    funext fun z' ↦ by simp only [prabhakarFour_def, powerSeriesSum_def, c]
  rw [hf_eq]
  rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
  · have hsm := strictMonoOn_Gamma_add_div_Gamma (sub_pos.mpr hlt)
    have hrat_anti : StrictAnti (fun k : ℕ ↦ c γ₁ k / c γ₂ k) := by
      intro k₁ k₂ hk
      have hinv := hsm (by positivity : 0 < γ₁ + q * (k₁ : ℝ))
        (by positivity : 0 < γ₁ + q * (k₂ : ℝ))
        (by have : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk; nlinarith)
      dsimp only at hinv
      rw [show γ₁ + q * (k₁ : ℝ) + (γ₂ - γ₁) = γ₂ + q * (k₁ : ℝ) by ring,
        show γ₁ + q * (k₂ : ℝ) + (γ₂ - γ₁) = γ₂ + q * (k₂ : ℝ) by ring] at hinv
      have hrec : Real.Gamma (γ₁ + q * k₂) / Real.Gamma (γ₂ + q * k₂) <
          Real.Gamma (γ₁ + q * k₁) / Real.Gamma (γ₂ + q * k₁) := by
        rw [← inv_div (Real.Gamma (γ₂ + q * k₂)), ← inv_div (Real.Gamma (γ₂ + q * k₁))]
        exact inv_strictAnti₀ (div_pos (Real.Gamma_pos_of_pos (by positivity))
          (Real.Gamma_pos_of_pos (by positivity))) hinv
      dsimp only [c]
      rw [prabhakarFourCoeff_div_gamma hα hβ hγ₁ hγ₂ hq.le k₁,
        prabhakarFourCoeff_div_gamma hα hβ hγ₁ hγ₂ hq.le k₂]
      exact mul_lt_mul_of_pos_left hrec
        (div_pos (Real.Gamma_pos_of_pos hγ₂) (Real.Gamma_pos_of_pos hγ₁))
    rw [sgn_of_neg (sub_neg.mpr hlt)]
    exact prabhakarFour_quotient_sign_nonneg (-1) hc_pos hc_sum hγ₁ hγ₂ hz_mem
      (Or.inr ⟨rfl, hrat_anti⟩)
  · simp [sgn_zero]
  · have hsm := strictMonoOn_Gamma_add_div_Gamma (sub_pos.mpr hgt)
    have hrat_mono : StrictMono (fun k : ℕ ↦ c γ₁ k / c γ₂ k) := by
      intro k₁ k₂ hk
      have hinc := hsm (by positivity : 0 < γ₂ + q * (k₁ : ℝ))
        (by positivity : 0 < γ₂ + q * (k₂ : ℝ))
        (by have : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk; nlinarith)
      dsimp only at hinc
      rw [show γ₂ + q * (k₁ : ℝ) + (γ₁ - γ₂) = γ₁ + q * (k₁ : ℝ) by ring,
        show γ₂ + q * (k₂ : ℝ) + (γ₁ - γ₂) = γ₁ + q * (k₂ : ℝ) by ring] at hinc
      dsimp only [c]
      rw [prabhakarFourCoeff_div_gamma hα hβ hγ₁ hγ₂ hq.le k₁,
        prabhakarFourCoeff_div_gamma hα hβ hγ₁ hγ₂ hq.le k₂]
      exact mul_lt_mul_of_pos_left hinc
        (div_pos (Real.Gamma_pos_of_pos hγ₂) (Real.Gamma_pos_of_pos hγ₁))
    rw [sgn_of_pos (sub_pos.mpr hgt)]
    exact prabhakarFour_quotient_sign_nonneg 1 hc_pos hc_sum hγ₁ hγ₂ hz_mem
      (Or.inl ⟨rfl, hrat_mono⟩)

/-- One-kernel quotient monotonicity in $\beta$ for the four-parameter Prabhakar function across
$0 < q \le 1 + \alpha$ in the convergence domain:
$\mathrm{sgn}(\beta_2 - \beta_1)\,\partial_z
\bigl(E_{\alpha,\beta_1}^{\gamma,q}(z) / E_{\alpha,\beta_2}^{\gamma,q}(z)\bigr) \ge 0$. -/
theorem sgn_mul_deriv_div_prabhakarFour_beta_nonneg {α β₁ β₂ γ q z : ℝ} (hα : 0 < α)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hq : 0 < q) (hq_ub : q ≤ 1 + α) (hz : 0 < z)
    (hz_conv : q < 1 + α ∨ z < α ^ α / (1 + α) ^ (1 + α)) :
    0 ≤ sgn (β₂ - β₁) *
      deriv (fun z' ↦ prabhakarFour α β₁ γ q z' / prabhakarFour α β₂ γ q z') z := by
  let c : ℝ → ℕ → ℝ := fun β' k ↦ prabhakarFourCoeff α β' γ q k
  have hc_pos : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ, 0 < c θ k :=
    fun θ hθ k ↦ prabhakarFourCoeff_pos hα hθ hγ hq.le k
  have hc_sum : ∀ θ : ℝ, 0 < θ → ∀ z' ∈ prabhakarDomain α q,
      Summable (fun k : ℕ ↦ c θ k * z' ^ k) := by
    intro θ hθ z' hz'
    obtain ⟨hz'0, hz'c⟩ := (mem_prabhakarDomain_iff hq_ub).mp hz'
    rw [← abs_of_pos hz'0] at hz'c
    exact summable_prabhakarFour_term hα hθ hγ hq.le hq_ub hz'c
  have hz_mem : z ∈ prabhakarDomain α q := (mem_prabhakarDomain_iff hq_ub).mpr ⟨hz, hz_conv⟩
  have hf_eq : (fun z' ↦ prabhakarFour α β₁ γ q z' / prabhakarFour α β₂ γ q z') =
      fun z' ↦ powerSeriesSum c z' β₁ / powerSeriesSum c z' β₂ :=
    funext fun z' ↦ by simp only [prabhakarFour_def, powerSeriesSum_def, c]
  rw [hf_eq]
  rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
  · have hsm := strictMonoOn_Gamma_add_div_Gamma (sub_pos.mpr hlt)
    have hrat_mono : StrictMono (fun k : ℕ ↦ c β₁ k / c β₂ k) := by
      intro k₁ k₂ hk
      have hinc := hsm (by positivity : 0 < α * (k₁ : ℝ) + β₁)
        (by positivity : 0 < α * (k₂ : ℝ) + β₁)
        (by have : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk; nlinarith)
      dsimp only at hinc
      rw [show α * (k₁ : ℝ) + β₁ + (β₂ - β₁) = α * (k₁ : ℝ) + β₂ by ring,
        show α * (k₂ : ℝ) + β₁ + (β₂ - β₁) = α * (k₂ : ℝ) + β₂ by ring] at hinc
      dsimp only [c]
      rw [prabhakarFourCoeff_div_beta hα hβ₁ hβ₂ hγ hq.le k₁,
        prabhakarFourCoeff_div_beta hα hβ₁ hβ₂ hγ hq.le k₂]
      exact hinc
    rw [sgn_of_pos (sub_pos.mpr hlt)]
    exact prabhakarFour_quotient_sign_nonneg 1 hc_pos hc_sum hβ₁ hβ₂ hz_mem
      (Or.inl ⟨rfl, hrat_mono⟩)
  · simp [sgn_zero]
  · have hsm := strictMonoOn_Gamma_add_div_Gamma (sub_pos.mpr hgt)
    have hrat_anti : StrictAnti (fun k : ℕ ↦ c β₁ k / c β₂ k) := by
      intro k₁ k₂ hk
      have hinc := hsm (by positivity : 0 < α * (k₁ : ℝ) + β₂)
        (by positivity : 0 < α * (k₂ : ℝ) + β₂)
        (by have : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk; nlinarith)
      dsimp only at hinc
      rw [show α * (k₁ : ℝ) + β₂ + (β₁ - β₂) = α * (k₁ : ℝ) + β₁ by ring,
        show α * (k₂ : ℝ) + β₂ + (β₁ - β₂) = α * (k₂ : ℝ) + β₁ by ring] at hinc
      dsimp only [c]
      rw [prabhakarFourCoeff_div_beta hα hβ₁ hβ₂ hγ hq.le k₁,
        prabhakarFourCoeff_div_beta hα hβ₁ hβ₂ hγ hq.le k₂]
      rw [← inv_div (Real.Gamma (α * k₁ + β₁)), ← inv_div (Real.Gamma (α * k₂ + β₁))]
      exact inv_strictAnti₀ (div_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.Gamma_pos_of_pos (by positivity))) hinc
    rw [sgn_of_neg (sub_neg.mpr hgt)]
    exact prabhakarFour_quotient_sign_nonneg (-1) hc_pos hc_sum hβ₁ hβ₂ hz_mem
      (Or.inr ⟨rfl, hrat_anti⟩)

end Papers.arxiv_2607_02511
