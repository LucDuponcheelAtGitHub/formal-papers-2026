module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2605_09569.AdaptiveConstituents
public import Papers.arxiv_2605_09569.Model
public import Papers.arxiv_2605_09569.UpperBoundTests

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Adaptive Bonferroni-Corrected Truncated $\chi^2$ Test (Lemma 17)

Formalizes Appendix B.6.3 (`\label{lem_ub_ada_max}`, Lemma 17) of `arXiv:2605.09569v2` under
standard Lean axioms (the genuine-carrier counterexample to the literal additive shape condition
is proved in `AdaptiveCounterexamples.lean`, and Proposition 2 is proved in `AdaptiveTests.lean`).

## Main declarations

* Adaptive Bonferroni truncated $\chi^2$ thresholds, cutoffs, and tests:
  `tauAdaMax₁`, `tauAdaMax₂`, `uAdaMax₁`, `uAdaMax₂`, `adaMaxOmegaGrid`,
  `adaMaxTruncChiSqTest₁`, `adaMaxTruncChiSqTest₂`, `prob_adaMaxTruncChiSqTest₁_null_le`.
* Sharp repair of Lemma 17: `lem_ub_ada_max`, `lem_ub_ada_max_of_log_le`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Section 3.1 (eq. 432) and
Appendix B.6.3 (lines 2190–2314).

## Formalization Notes

In Appendix B.6.3 (`\label{lem_ub_ada_max}`, line 2207 of `arXiv:2605.09569v2`), the shape
hypothesis is written additively in $s_2^*$ as $s_2^* + \log \log d_1 \ge C' \log \log d_2$, and
line 2224 lower-bounds $\frac{1}{2} s_1^* s_2^- \mu^2$ using $C_\mu \frac{s_2^-}{2} \log(1 + c)
\ge C'_\mu s_2^*$. When $s_2^* \to \infty$ with $d_2 / (s_2^*)^2$ bounded (e.g., $d_1 = 9$,
$s_1^* = 3$, $d_2 = 4 \cdot 2^{2K}$, $s_2^* = 2^K$), the signal rate in Lemma 17 stays $O(1)$
while $\tau(p_1, p_2)^2 \asymp \log \log d_2 \to \infty$ across all candidate grid pairs, causing
the test risk to exceed $\alpha$ for every fixed $C_\mu > 0$
(`lem_ub_ada_max_shape_counterexample`). Replacing the shape hypothesis by
$C' \log \log d_2 \le \log d_1 + \log(1 + d_2 / (s_2^*)^2)$ recovers Lemma 17 (`lem_ub_ada_max`).
-/

public section

namespace Papers.arxiv_2605_09569

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal

/-! ### 1. Adaptive Bonferroni Truncated $\chi^2$ Thresholds, Cutoffs, and Null Bound -/
section AdaMaxDefs

/-- Adjusted Bonferroni truncation threshold $\tau_{\mathrm{max-trunc}-\chi^2, 1}(s_1, s_2)$ from
equations (432) and (2193). -/
noncomputable def tauAdaMax₁ (C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  √(C * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
    Real.log ((d₁.choose s₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂)))

lemma tauAdaMax₁_def (C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : tauAdaMax₁ C s₁ s₂ d₁ d₂ =
    √(C * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
      Real.log ((d₁.choose s₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂))) := (rfl)

/-- Transpose-dual adjusted Bonferroni truncation threshold
$\tau_{\mathrm{max-trunc}-\chi^2, 2}(s_1, s_2)$. -/
noncomputable def tauAdaMax₂ (C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  tauAdaMax₁ C s₂ s₁ d₂ d₁

lemma tauAdaMax₂_def (C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) :
    tauAdaMax₂ C s₁ s₂ d₁ d₂ = tauAdaMax₁ C s₂ s₁ d₂ d₁ := (rfl)

/-- Critical value $u(s_1, s_2)$ for the adaptive Bonferroni-corrected truncated $\chi^2$ test from
equation (2197). -/
noncomputable def uAdaMax₁ (α C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  let w := Real.log (2 / α * (d₁.choose s₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂)
  9 * (√((d₂ : ℝ) * Real.exp (-(tauAdaMax₁ C s₁ s₂ d₁ d₂) ^ 2 / 2) * w) + w)

lemma uAdaMax₁_def (α C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : uAdaMax₁ α C s₁ s₂ d₁ d₂ =
    9 * (√((d₂ : ℝ) * Real.exp (-(tauAdaMax₁ C s₁ s₂ d₁ d₂) ^ 2 / 2) *
      Real.log (2 / α * (d₁.choose s₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂)) +
      Real.log (2 / α * (d₁.choose s₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂)) := (rfl)

/-- Transpose-dual critical value $u_2(s_1, s_2)$. -/
noncomputable def uAdaMax₂ (α C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  uAdaMax₁ α C s₂ s₁ d₂ d₁

lemma uAdaMax₂_def (α C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) :
    uAdaMax₂ α C s₁ s₂ d₁ d₂ = uAdaMax₁ α C s₂ s₁ d₂ d₁ := (rfl)

/-- Dyadic candidate set $\bar{\Omega} = \{(s_1, s_2) \in \Omega(d_1) \times \Omega(d_2) :
c \le \frac{d_2}{s_2^2} \log \binom{d_1}{s_1}\}$ from equation (2203). -/
noncomputable def adaMaxOmegaGrid (c : ℝ) (d₁ d₂ : ℕ) : Finset (ℕ × ℕ) := by
  classical exact (dyadicGrid d₁ ×ˢ dyadicGrid d₂).filter fun p ↦
    c ≤ (d₂ : ℝ) / (p.2 : ℝ) ^ 2 * Real.log (d₁.choose p.1 : ℝ)

lemma adaMaxOmegaGrid_def (c : ℝ) (d₁ d₂ : ℕ) : adaMaxOmegaGrid c d₁ d₂ =
    by classical exact (dyadicGrid d₁ ×ˢ dyadicGrid d₂).filter fun p ↦
      c ≤ (d₂ : ℝ) / (p.2 : ℝ) ^ 2 * Real.log (d₁.choose p.1 : ℝ) := (rfl)

@[simp, grind =] lemma mem_adaMaxOmegaGrid_iff {c : ℝ} {d₁ d₂ : ℕ} {p : ℕ × ℕ} :
    p ∈ adaMaxOmegaGrid c d₁ d₂ ↔ p.1 ∈ dyadicGrid d₁ ∧ p.2 ∈ dyadicGrid d₂ ∧
      c ≤ (d₂ : ℝ) / (p.2 : ℝ) ^ 2 * Real.log (d₁.choose p.1 : ℝ) := by
  classical simp only [adaMaxOmegaGrid_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Adaptive Bonferroni-corrected truncated $\chi^2$ test
$\Delta^{\mathrm{ada}}_{\mathrm{max-trunc}-\chi^2}$ from Lemma 17 (`arXiv:2605.09569v2`
lines 2208–2209). -/
noncomputable def adaMaxTruncChiSqTest₁ (α c : ℝ) (d₁ d₂ : ℕ) :
    Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  let C := max (Real.log (1 + c))⁻¹ 2
  finsetMaxTest (adaMaxOmegaGrid c d₁ d₂) fun p ↦
    maxTruncChiSqTest₁Ge p.1 (tauAdaMax₁ C p.1 p.2 d₁ d₂) (uAdaMax₁ α C p.1 p.2 d₁ d₂)

lemma adaMaxTruncChiSqTest₁_def (α c : ℝ) (d₁ d₂ : ℕ) :
    adaMaxTruncChiSqTest₁ α c d₁ d₂ =
      finsetMaxTest (adaMaxOmegaGrid c d₁ d₂) fun p ↦
        maxTruncChiSqTest₁Ge p.1 (tauAdaMax₁ (max (Real.log (1 + c))⁻¹ 2) p.1 p.2 d₁ d₂)
          (uAdaMax₁ α (max (Real.log (1 + c))⁻¹ 2) p.1 p.2 d₁ d₂) := (rfl)

lemma isBinaryTest_adaMaxTruncChiSqTest₁ (α c : ℝ) (d₁ d₂ : ℕ) :
    IsBinaryTest (adaMaxTruncChiSqTest₁ α c d₁ d₂) :=
  isBinaryTest_finsetMaxTest _ _ fun _ _ ↦ isBinaryTest_maxTruncChiSqTest₁Ge _ _ _

@[fun_prop] lemma measurable_adaMaxTruncChiSqTest₁ (α c : ℝ) (d₁ d₂ : ℕ) :
    Measurable (adaMaxTruncChiSqTest₁ α c d₁ d₂) :=
  (isBinaryTest_adaMaxTruncChiSqTest₁ α c d₁ d₂).measurable

/-- Transpose-dual adaptive Bonferroni-corrected truncated $\chi^2$ test. -/
noncomputable def adaMaxTruncChiSqTest₂ (α c : ℝ) (d₁ d₂ : ℕ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  adaMaxTruncChiSqTest₁ α c d₂ d₁ Yᵀ

lemma adaMaxTruncChiSqTest₂_def (α c : ℝ) (d₁ d₂ : ℕ) :
    adaMaxTruncChiSqTest₂ α c d₁ d₂ = fun Y ↦ adaMaxTruncChiSqTest₁ α c d₂ d₁ Yᵀ := (rfl)

lemma isBinaryTest_adaMaxTruncChiSqTest₂ (α c : ℝ) (d₁ d₂ : ℕ) :
    IsBinaryTest (adaMaxTruncChiSqTest₂ α c d₁ d₂) :=
  isBinaryTest_comp_transpose (isBinaryTest_adaMaxTruncChiSqTest₁ α c d₂ d₁)

@[fun_prop] lemma measurable_adaMaxTruncChiSqTest₂ (α c : ℝ) (d₁ d₂ : ℕ) :
    Measurable (adaMaxTruncChiSqTest₂ α c d₁ d₂) :=
  (isBinaryTest_adaMaxTruncChiSqTest₂ α c d₁ d₂).measurable

lemma testRisk_adaMaxTruncChiSqTest₂ {s₁ s₂ d₁ d₂ : ℕ} {μ α c : ℝ} :
    testRisk s₁ s₂ d₁ d₂ μ (adaMaxTruncChiSqTest₂ α c d₁ d₂) =
      testRisk s₂ s₁ d₂ d₁ μ (adaMaxTruncChiSqTest₁ α c d₂ d₁) :=
  adaMaxTruncChiSqTest₂_def α c d₁ d₂ ▸
    testRisk_comp_transpose _ (measurable_adaMaxTruncChiSqTest₁ α c d₂ d₁)

lemma three_le_logb_two_of_eight_le {d : ℕ} (hd : 8 ≤ d) : 3 ≤ Real.logb 2 (d : ℝ) := by
  have hd8 : ((2 : ℝ) ^ (3 : ℕ)) ≤ d := by norm_num; exact_mod_cast hd
  simpa [Real.logb_pow] using Real.logb_le_logb_of_le one_lt_two (by positivity) hd8

private lemma nat_log_two_le_logb_local {d : ℕ} (hd : 1 ≤ d) :
    (Nat.log 2 d : ℝ) ≤ Real.logb 2 (d : ℝ) := by
  have hpow : ((2 : ℝ) ^ Nat.log 2 d) ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  simpa [Real.logb_pow] using Real.logb_le_logb_of_le one_lt_two (by positivity) hpow

lemma logb_two_le_self_ada (d : ℕ) : Real.logb 2 (d : ℝ) ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hlt : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast d.lt_two_pow_self.le
  simpa [Real.logb_pow] using Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hd) hlt

lemma two_mul_log_two_gt_one_ada : 1 < 2 * Real.log 2 := by
  have h : Real.exp 1 < (4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) h
  rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
  push_cast at hlog; linarith

lemma one_le_tauAdaMax₁ {C c : ℝ} {s₁ s₂ d₁ d₂ : ℕ} (hc : 0 < c) (hsd : s₁ ≤ d₁)
    (hd₁ : 8 ≤ d₁) (hd₂ : 8 ≤ d₂)
    (hcd : c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ))
    (hC : (Real.log (1 + c))⁻¹ ≤ C) : 1 ≤ tauAdaMax₁ C s₁ s₂ d₁ d₂ := by
  have hlb1 : 3 ≤ Real.logb 2 (d₁ : ℝ) := three_le_logb_two_of_eight_le hd₁
  have hlb2 : 3 ≤ Real.logb 2 (d₂ : ℝ) := three_le_logb_two_of_eight_le hd₂
  have hch_pos : (0 : ℝ) < d₁.choose s₁ := by exact_mod_cast Nat.choose_pos hsd
  have hlog_le : Real.log (d₁.choose s₁ : ℝ) ≤
      Real.log ((d₁.choose s₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂) := by
    refine Real.log_le_log hch_pos ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_right hch_pos.le (by nlinarith only [hlb1, hlb2])
  have hcr : c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
      Real.log ((d₁.choose s₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂) :=
    hcd.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  have hlog_c : 0 < Real.log (1 + c) := Real.log_pos (by linarith only [hc])
  rw [tauAdaMax₁_def, Real.le_sqrt' zero_lt_one, one_pow]
  calc (1 : ℝ) = (Real.log (1 + c))⁻¹ * Real.log (1 + c) := (inv_mul_cancel₀ hlog_c.ne').symm
    _ ≤ C * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
          Real.log ((d₁.choose s₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂)) :=
      mul_le_mul hC (Real.log_le_log (by linarith only [hc]) (by linarith only [hcr]))
        hlog_c.le ((inv_pos.mpr hlog_c).le.trans hC)

lemma exp_neg_half_sq_tauAdaMax₁_le {C : ℝ} (hC : 2 ≤ C) {s₁ s₂ d₁ d₂ : ℕ} (hsd : s₁ ≤ d₁)
    (hd₁ : 8 ≤ d₁) (hd₂ : 8 ≤ d₂) :
    Real.exp (-(tauAdaMax₁ C s₁ s₂ d₁ d₂) ^ 2 / 2) ≤
      (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
        Real.log ((d₁.choose s₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂))⁻¹ := by
  have hlb1 : 3 ≤ Real.logb 2 (d₁ : ℝ) := three_le_logb_two_of_eight_le hd₁
  have hlb2 : 3 ≤ Real.logb 2 (d₂ : ℝ) := three_le_logb_two_of_eight_le hd₂
  have hch1 : (1 : ℝ) ≤ d₁.choose s₁ := by exact_mod_cast Nat.choose_pos hsd
  have hprod1 : 1 ≤ (d₁.choose s₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂ :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hch1 (by linarith only [hlb1])) (by linarith only [hlb2])
  let R := 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
    Real.log ((d₁.choose s₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂)
  have hr_nn : 1 ≤ R := le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_nonneg hprod1))
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hr_nn
  change Real.exp (-(tauAdaMax₁ C s₁ s₂ d₁ d₂) ^ 2 / 2) ≤ R⁻¹
  rw [tauAdaMax₁_def]
  change Real.exp (-√(C * Real.log R) ^ 2 / 2) ≤ R⁻¹
  rw [Real.sq_sqrt (mul_nonneg (by linarith only [hC]) hlog_nn)]
  conv_rhs => rw [← Real.exp_log (zero_lt_one.trans_le hr_nn), ← Real.exp_neg]
  rw [Real.exp_le_exp]
  nlinarith only [hC, hlog_nn]

private lemma card_dyadicGrid_erase_self_le {d : ℕ} (_hd : 1 ≤ d) :
    ((dyadicGrid d).erase d).card ≤ Nat.log 2 d := by
  have hsub : (dyadicGrid d).erase d ⊆
      (Finset.Icc 1 (Nat.log 2 d)).image (fun m ↦ d / 2 ^ m) := by
    intro s hs
    obtain ⟨hs_ne, hs_mem⟩ := Finset.mem_erase.mp hs
    obtain ⟨m, hm, rfl⟩ := mem_dyadicGrid_iff.mp hs_mem
    refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, hm⟩, rfl⟩
    by_contra hm0; push Not at hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, pow_zero, Nat.div_one] at hs_ne
    exact hs_ne rfl
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Null Type I error bound for `adaMaxTruncChiSqTest₁ α c d₁ d₂`: because every candidate
$(p_1, p_2) \in \bar{\Omega}$ satisfies $p_1 < d_1$ (at most $\log_2 d_1$ values) and
$|\Omega(d_2)| \le \lfloor \log_2 d_2 \rfloor + 1 \le \frac{4}{3} \log_2 d_2$ for $d_2 \ge 8$,
the total Type I error is at most $\frac{2}{3} \alpha$. -/
theorem prob_adaMaxTruncChiSqTest₁_null_le {α c : ℝ} {d₁ d₂ : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 2)
    (hc : 0 < c) (hd₁ : 8 ≤ d₁) (hd₂ : 8 ≤ d₂) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {Y | adaMaxTruncChiSqTest₁ α c d₁ d₂ Y = 1} ≤ (2 / 3 : ℝ) * α := by
  have hlb1 : 3 ≤ Real.logb 2 (d₁ : ℝ) := three_le_logb_two_of_eight_le hd₁
  have hlb2 : 3 ≤ Real.logb 2 (d₂ : ℝ) := three_le_logb_two_of_eight_le hd₂
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, C = max (Real.log (1 + c))⁻¹ 2 := ⟨_, rfl⟩
  have hC_inv : (Real.log (1 + c))⁻¹ ≤ C := hC_eq ▸ le_max_left _ _
  rw [adaMaxTruncChiSqTest₁_def, ← hC_eq]
  refine (prob_finsetMaxTest_null_le _ _ fun _ _ ↦ isBinaryTest_maxTruncChiSqTest₁Ge _ _ _).trans ?_
  have hterm : ∀ p ∈ adaMaxOmegaGrid c d₁ d₂,
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | maxTruncChiSqTest₁Ge p.1 (tauAdaMax₁ C p.1 p.2 d₁ d₂)
          (uAdaMax₁ α C p.1 p.2 d₁ d₂) Y = 1} ≤
        α / (2 * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ)) := by
    intro p hp
    obtain ⟨hp1_mem, hp2_mem, hcp⟩ := mem_adaMaxOmegaGrid_iff.mp hp
    have hp1_1 : 1 ≤ p.1 := pos_of_mem_dyadicGrid (by omega) hp1_mem
    have hp1_d : p.1 ≤ d₁ := le_of_mem_dyadicGrid hp1_mem
    have hτ1 : 1 ≤ tauAdaMax₁ C p.1 p.2 d₁ d₂ :=
      one_le_tauAdaMax₁ hc hp1_d hd₁ hd₂ hcp hC_inv
    have hch1 : (1 : ℝ) ≤ d₁.choose p.1 := by exact_mod_cast Nat.choose_pos hp1_d
    have hch_pos : (0 : ℝ) < d₁.choose p.1 := by linarith only [hch1]
    have h2α1 : 1 ≤ 2 / α := (one_le_div hα0).mpr hα1
    let A := 2 / α * (d₁.choose p.1 : ℝ) * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ)
    have hA1 : 1 ≤ A :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2α1 hch1)
          (by linarith only [hlb1])) (by linarith only [hlb2])
    have hw_nn : 0 ≤ Real.log A := Real.log_nonneg hA1
    refine (prob_maxTruncChiSqTest₁_ge_null_le hp1_1 hp1_d hτ1 hw_nn
      (by rw [uAdaMax₁_def])).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hA1)]
    dsimp [A]
    field_simp [hα0.ne', hch_pos.ne', (by linarith only [hlb1] : Real.logb 2 (d₁ : ℝ) ≠ 0),
      (by linarith only [hlb2] : Real.logb 2 (d₂ : ℝ) ≠ 0)]
  have hsub_grid : adaMaxOmegaGrid c d₁ d₂ ⊆ ((dyadicGrid d₁).erase d₁) ×ˢ dyadicGrid d₂ := by
    intro p hp
    obtain ⟨hp1_mem, hp2_mem, hcp⟩ := mem_adaMaxOmegaGrid_iff.mp hp
    refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, hp1_mem⟩, hp2_mem⟩
    rintro hp1_eq
    rw [hp1_eq, Nat.choose_self, Nat.cast_one, Real.log_one, mul_zero] at hcp
    linarith only [hc, hcp]
  have hcard1 : (((dyadicGrid d₁).erase d₁).card : ℝ) ≤ Real.logb 2 (d₁ : ℝ) :=
    (Nat.cast_le.mpr (card_dyadicGrid_erase_self_le (by omega))).trans
      (nat_log_two_le_logb_local (by omega))
  have hcard2 : ((dyadicGrid d₂).card : ℝ) ≤ (4 / 3 : ℝ) * Real.logb 2 (d₂ : ℝ) := by
    have hc2 : ((dyadicGrid d₂).card : ℝ) ≤ (Nat.log 2 d₂ : ℝ) + 1 := by
      exact_mod_cast card_dyadicGrid_le d₂
    have hn2 := nat_log_two_le_logb_local (by omega : 1 ≤ d₂)
    linarith only [hc2, hn2, hlb2]
  have hcard_prod : ((adaMaxOmegaGrid c d₁ d₂).card : ℝ) ≤
      (4 / 3 : ℝ) * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ) := by
    have hc_le : ((adaMaxOmegaGrid c d₁ d₂).card : ℝ) ≤
        (((dyadicGrid d₁).erase d₁).card : ℝ) * ((dyadicGrid d₂).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_grid).trans_eq (Finset.card_product _ _)
    calc ((adaMaxOmegaGrid c d₁ d₂).card : ℝ)
        ≤ (((dyadicGrid d₁).erase d₁).card : ℝ) * ((dyadicGrid d₂).card : ℝ) := hc_le
      _ ≤ Real.logb 2 (d₁ : ℝ) * ((4 / 3 : ℝ) * Real.logb 2 (d₂ : ℝ)) :=
          mul_le_mul hcard1 hcard2 (Nat.cast_nonneg _) (by linarith only [hlb1])
      _ = (4 / 3 : ℝ) * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ) := by ring
  calc ∑ p ∈ adaMaxOmegaGrid c d₁ d₂,
        (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
          {Y | maxTruncChiSqTest₁Ge p.1 (tauAdaMax₁ C p.1 p.2 d₁ d₂)
            (uAdaMax₁ α C p.1 p.2 d₁ d₂) Y = 1}
      ≤ ∑ _p ∈ adaMaxOmegaGrid c d₁ d₂,
          α / (2 * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ)) := Finset.sum_le_sum hterm
    _ = ((adaMaxOmegaGrid c d₁ d₂).card : ℝ) *
          (α / (2 * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((4 / 3 : ℝ) * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ)) *
          (α / (2 * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_prod
          (div_nonneg hα0.le (by nlinarith only [hlb1, hlb2]))
    _ = (2 / 3 : ℝ) * α := by
        field_simp [(by linarith only [hlb1] : Real.logb 2 (d₁ : ℝ) ≠ 0),
          (by linarith only [hlb2] : Real.logb 2 (d₂ : ℝ) ≠ 0)]
        ring

end AdaMaxDefs

/-! ### 2. Sharp Repair of Lemma 17 (`\ref{lem_ub_ada_max}`) -/
section Lemma17Repair

lemma log_logb_two_le_add_one {d : ℕ} (hd : 8 ≤ d) :
    Real.log (Real.logb 2 (d : ℝ)) ≤ Real.log (Real.log (d : ℝ)) + 1 := by
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [two_mul_log_two_gt_one_ada]
  have hlb_eq : Real.logb 2 (d : ℝ) = Real.log (d : ℝ) / Real.log 2 := Real.log_div_log.symm
  have hle : Real.logb 2 (d : ℝ) ≤ 2 * Real.log (d : ℝ) := by
    rw [hlb_eq, div_le_iff₀ hlog2_pos]
    nlinarith only [hlogd_pos, hlog2_gt_half]
  have hlb_pos : 0 < Real.logb 2 (d : ℝ) := by
    linarith [three_le_logb_two_of_eight_le hd]
  have hlog_le := Real.log_le_log hlb_pos hle
  rw [Real.log_mul two_ne_zero hlogd_pos.ne'] at hlog_le
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos two_pos; linarith
  linarith only [hlog_le, hlog2_le1]

/-- **Adaptive Bonferroni Truncated $\chi^2$ Test Risk Bound** (`\ref{lem_ub_ada_max}`, sharp
repair of Lemma 17). Under the repaired shape hypothesis
$C' \log \log d_2 \le \log d_1 + \log(1 + d_2 / s_2^2)$, the adaptive test
`adaMaxTruncChiSqTest₁ α c d₁ d₂` achieves worst-case risk at most $\alpha$. -/
theorem lem_ub_ada_max {α c C' : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hC' : 0 < C') :
    ∃ C_μ > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      8 ≤ d₁ → 8 ≤ d₂ → 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      Real.exp 1 ≤ (d₁ : ℝ) / s₁ → Real.exp 1 ≤ (d₂ : ℝ) / s₂ →
      c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ) →
      C' * Real.log (Real.log d₂) ≤ Real.log d₁ + Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) →
      C_μ * ((s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ)) +
        ((s₂ : ℝ) * s₁)⁻¹ * Real.log (d₁.choose s₁ : ℝ)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ (adaMaxTruncChiSqTest₁ α c d₁ d₂) ≤ α := by
  obtain ⟨K, hK, hK_eq⟩ : ∃ K > 0, K = Real.log (1 + c) :=
    ⟨Real.log (1 + c), Real.log_pos (by linarith only [hc]), rfl⟩
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, C = max (Real.log (1 + c))⁻¹ 2 := ⟨_, rfl⟩
  have hC2 : 2 ≤ C := hC_eq ▸ le_max_right _ _
  have hC_inv : (Real.log (1 + c))⁻¹ ≤ C := hC_eq ▸ le_max_left _ _
  have hCp : 0 < C := by linarith only [hC2]
  have hlog2α : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  obtain ⟨K₁, hK₁_1, hK₁_A, hK₁_B⟩ : ∃ K₁ : ℝ, 1 ≤ K₁ ∧
      4 * (8 + C'⁻¹) ≤ K₁ ∧ 4 * C'⁻¹ ≤ K₁ ^ 2 :=
    let k0 := max 1 (max (4 * (8 + C'⁻¹)) (√(4 * C'⁻¹) + 1))
    ⟨k0, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), by
      have hsub : √(4 * C'⁻¹) + 1 ≤ k0 := (le_max_right _ _).trans (le_max_right _ _)
      have hsq : (√(4 * C'⁻¹)) ^ 2 ≤ k0 ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
      rwa [Real.sq_sqrt (by positivity)] at hsq⟩
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le hK₁_1
  obtain ⟨C_u, hCu_pos, hCu_m, hCu_b⟩ : ∃ C_u > 0,
      9 * √(1 + Real.log (2 / α)) / K + 9 * C'⁻¹ ≤ C_u ∧
      9 * Real.log (2 / α) + 9 * (8 + C'⁻¹) ≤ C_u :=
    let cu := max (9 * √(1 + Real.log (2 / α)) / K + 9 * C'⁻¹)
      (9 * Real.log (2 / α) + 9 * (8 + C'⁻¹))
    ⟨cu, lt_of_lt_of_le (by positivity) (le_max_right _ _), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C_μ, hCμ_1, hCμ_τ, hCμ_u, hCμ_t1, hCμ_t2⟩ :
      ∃ C_μ : ℝ, 1 ≤ C_μ ∧ 36 * K₁ * C ≤ C_μ ∧ 8 * C_u ≤ C_μ ∧
        6912 / (α * K) ≤ C_μ ∧ 16 * K₁ ^ 2 * (3456 * (C * √C)) / (α * √K) ≤ C_μ :=
    ⟨max (max 1 (max (36 * K₁ * C) (8 * C_u)))
        (max (6912 / (α * K)) (16 * K₁ ^ 2 * (3456 * (C * √C)) / (α * √K))),
      (le_max_left _ _).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hCμ_pos : 0 < C_μ := zero_lt_one.trans_le hCμ_1
  refine ⟨C_μ, hCμ_pos,
    fun {s₁ s₂ d₁ d₂ μ} hd₁ hd₂ hs₁ hs₁d hs₂ hs₂d hμ hd₁_e _hd₂_e hcd hshape hcond ↦
      testRisk_le_of_sum_le hs₁d hs₂d fun X hX ↦ ?_⟩
  have hnull : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {Y | adaMaxTruncChiSqTest₁ α c d₁ d₂ Y = 1} ≤ (2 / 3 : ℝ) * α :=
    prob_adaMaxTruncChiSqTest₁_null_le hα0 (by linarith only [hα1]) hc hd₁ hd₂
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have h2e : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h2s₁ : 2 * s₁ ≤ d₁ := by
    have h1 : 2 * (s₁ : ℝ) < d₁ := by
      have hm := (le_div_iff₀ hs₁p).mp hd₁_e
      nlinarith only [hm, h2e, hs₁p]
    exact_mod_cast h1.le
  obtain ⟨p₁, hp₁_dyad, hs₁_le_p₁, h2p₁, hp₁_le_2s₁, hch_mono⟩ :=
    exists_mem_dyadicGrid_ge_of_two_mul_le hs₁ h2s₁
  obtain ⟨p₂, hp₂_dyad, hp₂_1, hp₂_le_s₂, hs₂_le_2p₂⟩ := exists_mem_dyadicGrid_le hs₂ hs₂d
  have hp₁_d : p₁ ≤ d₁ := by omega
  have hp₁p : (0 : ℝ) < p₁ := Nat.cast_pos.mpr (hs₁.trans hs₁_le_p₁)
  have hp₂p : (0 : ℝ) < p₂ := Nat.cast_pos.mpr hp₂_1
  have hch_s1_ge_d1 : d₁ ≤ d₁.choose s₁ := le_choose_of_lt hs₁ (by omega)
  obtain ⟨B_star, hB_eq⟩ : ∃ B_star : ℝ, B_star = Real.log (d₁.choose s₁ : ℝ) := ⟨_, rfl⟩
  have hlog_d1_le_B : Real.log (d₁ : ℝ) ≤ B_star := by
    rw [hB_eq]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hch_s1_ge_d1)
  have hB_ge1 : 1 ≤ B_star := by
    have he8 : Real.exp 1 ≤ (d₁ : ℝ) := by
      have : Real.exp 1 < (8 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
      exact this.le.trans (by exact_mod_cast hd₁)
    exact (by simpa using Real.log_le_log (Real.exp_pos 1) he8 : 1 ≤ Real.log (d₁ : ℝ)).trans
      hlog_d1_le_B
  obtain ⟨r_B, hrB_eq⟩ :
      ∃ r_B : ℝ, r_B = (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * B_star := ⟨_, rfl⟩
  have hcrB : c ≤ r_B := by rw [hrB_eq, hB_eq]; exact hcd
  have hrB_pos : 0 < r_B := hc.trans_le hcrB
  obtain ⟨M_star, hM_eq⟩ : ∃ M_star : ℝ, M_star = Real.log (1 + r_B) := ⟨_, rfl⟩
  have hKM : K ≤ M_star := by
    rw [hK_eq, hM_eq]; exact Real.log_le_log (by linarith only [hc]) (by linarith only [hcrB])
  have hM_pos : 0 < M_star := hK.trans_le hKM
  have hM_le_rB : M_star ≤ r_B := by
    rw [hM_eq]; linarith [Real.log_le_sub_one_of_pos (by linarith only [hrB_pos] : 0 < 1 + r_B)]
  have hd₂s₂_le_rB : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ r_B := by
    rw [hrB_eq]; exact le_mul_of_one_le_right (by positivity) hB_ge1
  have hlog1_le_M : Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤ M_star := by
    rw [hM_eq]; exact Real.log_le_log (by positivity) (by linarith only [hd₂s₂_le_rB])
  have hp_omega : (p₁, p₂) ∈ adaMaxOmegaGrid c d₁ d₂ := by
    refine mem_adaMaxOmegaGrid_iff.mpr ⟨hp₁_dyad, hp₂_dyad, hcd.trans ?_⟩
    have hch_le : Real.log (d₁.choose s₁ : ℝ) ≤ Real.log (d₁.choose p₁ : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos hs₁d)) (Nat.cast_le.mpr hch_mono)
    have hdiv_le : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ (d₂ : ℝ) / (p₂ : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg d₂) (sq_pos_of_pos hp₂p)
        (pow_le_pow_left₀ hp₂p.le (Nat.cast_le.mpr hp₂_le_s₂) 2)
    exact mul_le_mul hdiv_le hch_le (by linarith only [hB_ge1, hB_eq]) (by positivity)
  have hlb1 : 3 ≤ Real.logb 2 (d₁ : ℝ) := three_le_logb_two_of_eight_le hd₁
  have hlb2 : 3 ≤ Real.logb 2 (d₂ : ℝ) := three_le_logb_two_of_eight_le hd₂
  obtain ⟨L_grid, hL_eq⟩ : ∃ L_grid : ℝ,
      L_grid = Real.log ((d₁.choose p₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂) := ⟨_, rfl⟩
  have hL_ge1 : 1 ≤ L_grid := by
    have hch_p1 : (1 : ℝ) ≤ d₁.choose p₁ := by exact_mod_cast Nat.choose_pos hp₁_d
    have h9 : 9 ≤ Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ) := by nlinarith only [hlb1, hlb2]
    have hprod : Real.exp 1 ≤ (d₁.choose p₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂ := by
      have he9 : Real.exp 1 ≤ 9 := (Real.exp_one_lt_d9.trans (by norm_num)).le
      rw [mul_assoc]
      nlinarith only [hch_p1, h9, he9]
    rw [hL_eq]; simpa using Real.log_le_log (Real.exp_pos 1) hprod
  have hL_ub : L_grid ≤ (8 + C'⁻¹) * B_star + C'⁻¹ * M_star := by
    have hlog_ch_p1 : Real.log (d₁.choose p₁ : ℝ) ≤ 6 * B_star := by
      have hlog_d1s1 : 1 ≤ Real.log ((d₁ : ℝ) / s₁) := by
        simpa using Real.log_le_log (Real.exp_pos 1) hd₁_e
      have hup := log_choose_le_mul_log_exp_mul_div hp₁_d
      have hdiv_le : Real.exp 1 * d₁ / p₁ ≤ Real.exp 1 * ((d₁ : ℝ) / s₁) := by
        rw [mul_div_assoc]; gcongr
      have hlog_up : Real.log (Real.exp 1 * d₁ / p₁) ≤ 1 + Real.log ((d₁ : ℝ) / s₁) := by
        refine (Real.log_le_log (by positivity) hdiv_le).trans_eq ?_
        rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have hp1_cast : (p₁ : ℝ) ≤ 2 * s₁ := by exact_mod_cast hp₁_le_2s₁
      calc Real.log (d₁.choose p₁ : ℝ)
          ≤ (p₁ : ℝ) * (1 + Real.log ((d₁ : ℝ) / s₁)) :=
            hup.trans (mul_le_mul_of_nonneg_left hlog_up hp₁p.le)
        _ ≤ (2 * (s₁ : ℝ)) * (3 * Real.log ((d₁ : ℝ) / s₁)) :=
            mul_le_mul hp1_cast (by linarith only [hlog_d1s1]) (by linarith only [hlog_d1s1])
              (by positivity)
        _ = 6 * ((s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁)) := by ring
        _ ≤ 6 * B_star := by
            rw [hB_eq]
            exact mul_le_mul_of_nonneg_left (mul_log_div_le_log_choose hs₁ hs₁d) (by norm_num)
    have hlog_lb1 : Real.log (Real.logb 2 (d₁ : ℝ)) ≤ B_star :=
      (Real.log_le_log (by linarith only [hlb1]) (logb_two_le_self_ada d₁)).trans hlog_d1_le_B
    have hlog_lb2 : Real.log (Real.logb 2 (d₂ : ℝ)) ≤ B_star + C'⁻¹ * (B_star + M_star) := by
      have hll : Real.log (Real.log (d₂ : ℝ)) ≤ C'⁻¹ * (B_star + M_star) := by
        have hm := mul_le_mul_of_nonneg_left
          (hshape.trans (add_le_add hlog_d1_le_B hlog1_le_M)) (inv_nonneg.mpr hC'.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hC'.ne', one_mul] at hm
      linarith only [log_logb_two_le_add_one hd₂, hll, hB_ge1]
    have hch_p1_pos : (0 : ℝ) < d₁.choose p₁ := by exact_mod_cast Nat.choose_pos hp₁_d
    rw [hL_eq, Real.log_mul (by nlinarith only [hch_p1_pos, hlb1]) (by linarith only [hlb2]),
      Real.log_mul hch_p1_pos.ne' (by linarith only [hlb1])]
    linarith only [hlog_ch_p1, hlog_lb1, hlog_lb2]
  obtain ⟨r_grid, hrg_eq⟩ : ∃ r_grid : ℝ, r_grid = (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * L_grid := ⟨_, rfl⟩
  have hrg_pos : 0 < r_grid := by
    rw [hrg_eq]; exact mul_pos (div_pos (by positivity) (sq_pos_of_pos hp₂p))
      (zero_lt_one.trans_le hL_ge1)
  obtain ⟨M_grid, hMg_eq⟩ : ∃ M_grid : ℝ, M_grid = Real.log (1 + r_grid) := ⟨_, rfl⟩
  have hMg_ub : M_grid ≤ 2 * K₁ * M_star := by
    have hd2_p2 : (d₂ : ℝ) / (p₂ : ℝ) ^ 2 ≤ 4 * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by
      have hs2_sq : (s₂ : ℝ) ^ 2 ≤ 4 * (p₂ : ℝ) ^ 2 := by
        have hs2_2p2 : (s₂ : ℝ) ≤ 2 * p₂ := by exact_mod_cast hs₂_le_2p₂
        nlinarith only [hs2_2p2, hp₂p]
      rw [show 4 * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) = (d₂ : ℝ) / ((s₂ : ℝ) ^ 2 / 4) by field_simp]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg d₂) (by positivity)
        (by linarith only [hs2_sq])
    have hrg_le : r_grid ≤ 4 * (8 + C'⁻¹) * r_B + 4 * C'⁻¹ * r_B ^ 2 := by
      calc r_grid = (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * L_grid := hrg_eq
        _ ≤ 4 * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) * ((8 + C'⁻¹) * B_star + C'⁻¹ * M_star) :=
            mul_le_mul hd2_p2 hL_ub (zero_le_one.trans hL_ge1) (by positivity)
        _ = 4 * (8 + C'⁻¹) * r_B + 4 * C'⁻¹ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * M_star) := by
            rw [hrB_eq]; ring
        _ ≤ 4 * (8 + C'⁻¹) * r_B + 4 * C'⁻¹ * (r_B * r_B) := by
            gcongr
        _ = 4 * (8 + C'⁻¹) * r_B + 4 * C'⁻¹ * r_B ^ 2 := by ring
    have h1_rg : 1 + r_grid ≤ (1 + K₁ * r_B) ^ 2 := by
      have h1 : 4 * (8 + C'⁻¹) * r_B ≤ 2 * K₁ * r_B :=
        mul_le_mul_of_nonneg_right (by linarith only [hK₁_A, hK₁_1]) hrB_pos.le
      have h2 : 4 * C'⁻¹ * r_B ^ 2 ≤ K₁ ^ 2 * r_B ^ 2 :=
        mul_le_mul_of_nonneg_right hK₁_B (sq_nonneg r_B)
      nlinarith only [hrg_le, h1, h2]
    have hlog_sq := Real.log_le_log (by linarith only [hrg_pos]) h1_rg
    rw [Real.log_pow, Nat.cast_ofNat] at hlog_sq
    rw [hMg_eq, hM_eq]
    exact hlog_sq.trans ((mul_le_mul_of_nonneg_left
      (log_one_add_mul_le_mul_log_one_add hrB_pos.le hK₁_1) zero_le_two).trans_eq (by ring))
  have hKM_grid : K ≤ M_grid := by
    have hcrg : c ≤ r_grid := by
      have hp_c := (mem_adaMaxOmegaGrid_iff.mp hp_omega).2.2
      have hch_p1 : (0 : ℝ) < d₁.choose p₁ := by exact_mod_cast Nat.choose_pos hp₁_d
      have h9 : 9 ≤ Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ) := by nlinarith only [hlb1, hlb2]
      have hl_le : Real.log (d₁.choose p₁ : ℝ) ≤ L_grid := by
        rw [hL_eq]; refine Real.log_le_log hch_p1 ?_
        rw [mul_assoc]; exact le_mul_of_one_le_right hch_p1.le (by linarith only [h9])
      exact hp_c.trans ((mul_le_mul_of_nonneg_left hl_le (by positivity)).trans_eq hrg_eq.symm)
    rw [hK_eq, hMg_eq]
    exact Real.log_le_log (by linarith only [hc]) (by linarith only [hcrg])
  have hMg_pos : 0 < M_grid := hK.trans_le hKM_grid
  obtain ⟨τ, hτ_eq⟩ : ∃ τ : ℝ, τ = tauAdaMax₁ C p₁ p₂ d₁ d₂ := ⟨_, rfl⟩
  have hτ1 : 1 ≤ τ :=
    hτ_eq ▸ one_le_tauAdaMax₁ hc hp₁_d hd₁ hd₂ (mem_adaMaxOmegaGrid_iff.mp hp_omega).2.2 hC_inv
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1
  have hτ_sq : τ ^ 2 = C * M_grid := by
    rw [hτ_eq, tauAdaMax₁_def, ← hL_eq, ← hrg_eq, ← hMg_eq,
      Real.sq_sqrt (mul_nonneg hCp.le hMg_pos.le)]
  have hexp_τ : Real.exp (-τ ^ 2 / 2) ≤ (1 + r_grid)⁻¹ := by
    have hexp0 := exp_neg_half_sq_tauAdaMax₁_le hC2 (s₂ := p₂) hp₁_d hd₁ hd₂
    rwa [← hτ_eq, ← hL_eq, ← hrg_eq] at hexp0
  obtain ⟨u, hu_eq⟩ : ∃ u : ℝ, u = uAdaMax₁ α C p₁ p₂ d₁ d₂ := ⟨_, rfl⟩
  have hu_ub : u ≤ C_u * ((s₂ : ℝ) * M_star + B_star) := by
    let w := Real.log (2 / α * (d₁.choose p₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂)
    have hch_p1_pos : (0 : ℝ) < d₁.choose p₁ := by exact_mod_cast Nat.choose_pos hp₁_d
    have hw_eq : w = Real.log (2 / α) + L_grid := by
      dsimp [w]; rw [hL_eq, mul_assoc (2 / α), mul_assoc (2 / α),
        Real.log_mul (by positivity)
          (mul_ne_zero (mul_ne_zero hch_p1_pos.ne' (by linarith only [hlb1]))
            (by linarith only [hlb2]))]
    have hw_le_mul : w ≤ (1 + Real.log (2 / α)) * L_grid := by
      rw [hw_eq]; nlinarith only [hL_ge1, hlog2α]
    have hd_exp_w : (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w ≤
        (√(1 + Real.log (2 / α)) * (s₂ : ℝ)) ^ 2 := by
      have hp2_s2 : (p₂ : ℝ) ≤ s₂ := by exact_mod_cast hp₂_le_s₂
      calc (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w
          ≤ (d₂ : ℝ) * (1 + r_grid)⁻¹ * ((1 + Real.log (2 / α)) * L_grid) := by
            gcongr; linarith only [hw_eq, hlog2α, hL_ge1]
        _ = (1 + Real.log (2 / α)) * (p₂ : ℝ) ^ 2 * (r_grid / (1 + r_grid)) := by
            rw [hrg_eq]; field_simp [hp₂p.ne']
        _ ≤ (1 + Real.log (2 / α)) * (s₂ : ℝ) ^ 2 * 1 := by
            gcongr
            exact (div_le_one (by linarith only [hrg_pos])).mpr (by linarith only [hrg_pos])
        _ = (√(1 + Real.log (2 / α)) * (s₂ : ℝ)) ^ 2 := by
            rw [mul_one, mul_pow, Real.sq_sqrt (by linarith only [hlog2α])]
    have hsqrt_bd : √((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w) ≤
        √(1 + Real.log (2 / α)) / K * ((s₂ : ℝ) * M_star) := by
      have h1 : √((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w) ≤ √(1 + Real.log (2 / α)) * s₂ :=
        (Real.sqrt_le_sqrt hd_exp_w).trans_eq (Real.sqrt_sq (by positivity))
      have h1K : 1 ≤ M_star / K := (one_le_div hK).mpr hKM
      calc √((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w)
          ≤ (√(1 + Real.log (2 / α)) * s₂) * 1 := h1.trans_eq (mul_one _).symm
        _ ≤ (√(1 + Real.log (2 / α)) * s₂) * (M_star / K) :=
            mul_le_mul_of_nonneg_left h1K (by positivity)
        _ = √(1 + Real.log (2 / α)) / K * ((s₂ : ℝ) * M_star) := by ring
    have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
    have hM_le_s2M : M_star ≤ (s₂ : ℝ) * M_star := le_mul_of_one_le_left hM_pos.le hs₂1
    have hw_bd : w ≤ (Real.log (2 / α) + (8 + C'⁻¹)) * B_star + C'⁻¹ * ((s₂ : ℝ) * M_star) := by
      rw [hw_eq]
      have h2a_B : Real.log (2 / α) ≤ Real.log (2 / α) * B_star :=
        le_mul_of_one_le_right hlog2α.le hB_ge1
      have hcm : C'⁻¹ * M_star ≤ C'⁻¹ * ((s₂ : ℝ) * M_star) :=
        mul_le_mul_of_nonneg_left hM_le_s2M (inv_nonneg.mpr hC'.le)
      linarith only [hL_ub, h2a_B, hcm]
    have hu_rew : u = 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w) + w) := by
      rw [hu_eq, uAdaMax₁_def, ← hτ_eq]
    calc u = 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w) + w) := hu_rew
      _ ≤ 9 * (√(1 + Real.log (2 / α)) / K * ((s₂ : ℝ) * M_star) +
            ((Real.log (2 / α) + (8 + C'⁻¹)) * B_star + C'⁻¹ * ((s₂ : ℝ) * M_star))) :=
          mul_le_mul_of_nonneg_left (add_le_add hsqrt_bd hw_bd) (by norm_num)
      _ = (9 * √(1 + Real.log (2 / α)) / K + 9 * C'⁻¹) * ((s₂ : ℝ) * M_star) +
            (9 * Real.log (2 / α) + 9 * (8 + C'⁻¹)) * B_star := by ring
      _ ≤ C_u * ((s₂ : ℝ) * M_star) + C_u * B_star :=
          add_le_add (mul_le_mul_of_nonneg_right hCu_m (mul_nonneg hs₂p.le hM_pos.le))
            (mul_le_mul_of_nonneg_right hCu_b (by linarith only [hB_ge1]))
      _ = C_u * ((s₂ : ℝ) * M_star + B_star) := by ring
  obtain ⟨q, hq_eq⟩ : ∃ q : ℝ, q = μ * ((s₁ : ℝ) / √(p₁ : ℝ)) := ⟨_, rfl⟩
  have hq_nn : 0 ≤ q := by rw [hq_eq]; positivity
  have hs₁_mu_sq : C_μ * (M_star + (s₂ : ℝ)⁻¹ * B_star) ≤ (s₁ : ℝ) * μ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hcond hs₁p.le
    rw [← hB_eq, ← hrB_eq, ← hM_eq] at hm
    have hlhs : (s₁ : ℝ) * (C_μ * ((s₁ : ℝ)⁻¹ * M_star + ((s₂ : ℝ) * s₁)⁻¹ * B_star)) =
        C_μ * (M_star + (s₂ : ℝ)⁻¹ * B_star) := by
      field_simp [hs₁p.ne', hs₂p.ne']
    linarith only [hm, hlhs]
  have hq_sq_ge : (1 / 2 : ℝ) * ((s₁ : ℝ) * μ ^ 2) ≤ q ^ 2 := by
    have hp1_cast : (p₁ : ℝ) ≤ 2 * s₁ := by exact_mod_cast hp₁_le_2s₁
    have hrat : (1 / 2 : ℝ) ≤ (s₁ : ℝ) / p₁ := by
      rw [div_le_div_iff₀ two_pos hp₁p]; linarith only [hp1_cast]
    have hq2 : q ^ 2 = ((s₁ : ℝ) * μ ^ 2) * ((s₁ : ℝ) / p₁) := by
      rw [hq_eq, mul_pow, div_pow, Real.sq_sqrt hp₁p.le]; ring
    rw [hq2, mul_comm ((s₁ : ℝ) * μ ^ 2)]
    exact mul_le_mul_of_nonneg_right hrat (mul_nonneg hs₁p.le (sq_nonneg μ))
  have hq_sq_Mstar : C_μ / 2 * M_star ≤ q ^ 2 := by
    have hbn : 0 ≤ (s₂ : ℝ)⁻¹ * B_star := mul_nonneg (inv_nonneg.mpr hs₂p.le) (by linarith)
    have h1 : C_μ * M_star ≤ (s₁ : ℝ) * μ ^ 2 := by nlinarith only [hs₁_mu_sq, hbn, hCμ_pos]
    linarith only [h1, hq_sq_ge]
  have hq_sq_Mgrid : C_μ / (4 * K₁) * M_grid ≤ q ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hMg_ub (div_nonneg hCμ_pos.le (by positivity : 0 ≤ 4 * K₁))
    have h2 : C_μ / (4 * K₁) * (2 * K₁ * M_star) = C_μ / 2 * M_star := by
      field_simp [hK₁_pos.ne']; ring
    linarith only [h1, h2, hq_sq_Mstar]
  have hm_τ : 3 * τ ≤ q := by
    have h1 : (3 * τ) ^ 2 ≤ q ^ 2 := by
      rw [mul_pow, hτ_sq]
      have hcoef : 9 * C ≤ C_μ / (4 * K₁) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hCμ_τ]
      have hm := mul_le_mul_of_nonneg_right hcoef hMg_pos.le
      linarith only [hm, hq_sq_Mgrid]
    nlinarith only [h1, hτ0, hq_nn]
  have hs₂_q_sq : C_μ / 2 * ((s₂ : ℝ) * M_star + B_star) ≤ (s₂ : ℝ) * q ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hs₁_mu_sq hs₂p.le
    have hlhs : (s₂ : ℝ) * (C_μ * (M_star + (s₂ : ℝ)⁻¹ * B_star)) =
        C_μ * ((s₂ : ℝ) * M_star + B_star) := by
      field_simp [hs₂p.ne']
    have hrhs := mul_le_mul_of_nonneg_left hq_sq_ge hs₂p.le
    linarith only [hm, hlhs, hrhs]
  have hh_alt : 2 * u ≤ (s₂ : ℝ) * q ^ 2 / 2 := by
    have hsum_nn : 0 ≤ (s₂ : ℝ) * M_star + B_star :=
      add_nonneg (mul_nonneg hs₂p.le hM_pos.le) (by linarith only [hB_ge1])
    have hm := mul_le_mul_of_nonneg_right hCμ_u hsum_nn
    linarith only [hu_ub, hs₂_q_sq, hm]
  have hterm1 : 576 / ((s₂ : ℝ) * q ^ 2) ≤ α / 6 := by
    have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
    have hden : C_μ / 2 * K ≤ (s₂ : ℝ) * q ^ 2 := by
      have h1 : K ≤ (s₂ : ℝ) * M_star + B_star :=
        hKM.trans ((le_mul_of_one_le_left hM_pos.le hs₂1).trans
          (le_add_of_nonneg_right (by linarith only [hB_ge1])))
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hs₂_q_sq
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm := mul_le_mul_of_nonneg_left hCμ_t1 (mul_pos hα0 hK).le
    rw [mul_div_cancel₀ _ (mul_pos hα0 hK).ne'] at hm
    linarith only [hm]
  have hterm2 : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / ((s₂ : ℝ) * q ^ 2) ^ 2 ≤
      α / 6 := by
    have hτ3 : τ ^ 3 = (C * √C) * (M_grid * √M_grid) := by
      rw [pow_succ, hτ_sq, hτ_eq, tauAdaMax₁_def, ← hL_eq, ← hrg_eq, ← hMg_eq,
        Real.sqrt_mul hCp.le]
      ring
    have hd₂_le : (d₂ : ℝ) ≤ r_grid * (s₂ : ℝ) ^ 2 := by
      have hd_eq : (d₂ : ℝ) = (r_grid / L_grid) * (p₂ : ℝ) ^ 2 := by
        rw [hrg_eq]; field_simp [hp₂p.ne', (zero_lt_one.trans_le hL_ge1).ne']
      have hrl : r_grid / L_grid ≤ r_grid := div_le_self hrg_pos.le hL_ge1
      have hp2_sq : (p₂ : ℝ) ^ 2 ≤ (s₂ : ℝ) ^ 2 :=
        pow_le_pow_left₀ hp₂p.le (Nat.cast_le.mpr hp₂_le_s₂) 2
      rw [hd_eq]
      exact mul_le_mul hrl hp2_sq (sq_nonneg _) hrg_pos.le
    have hnum : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) ≤
        576 * (C * √C) * (M_grid * √M_grid) * (s₂ : ℝ) ^ 2 := by
      calc 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ)
          ≤ 576 * ((C * √C) * (M_grid * √M_grid)) * (1 + r_grid)⁻¹ *
              (r_grid * (s₂ : ℝ) ^ 2) := by rw [hτ3]; gcongr
        _ = 576 * (C * √C) * (M_grid * √M_grid) * (s₂ : ℝ) ^ 2 *
              (r_grid / (1 + r_grid)) := by ring
        _ ≤ 576 * (C * √C) * (M_grid * √M_grid) * (s₂ : ℝ) ^ 2 * 1 := by
            gcongr
            exact (div_le_one (by linarith only [hrg_pos])).mpr (by linarith only [hrg_pos])
        _ = _ := mul_one _
    have hden_lo : (C_μ / (4 * K₁) * (s₂ : ℝ) * M_grid) ^ 2 ≤ ((s₂ : ℝ) * q ^ 2) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 := mul_le_mul_of_nonneg_left hq_sq_Mgrid hs₂p.le
      linarith only [h1]
    have hsqMg : √M_grid ≠ 0 := (Real.sqrt_pos.mpr hMg_pos).ne'
    have hstep1 : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / ((s₂ : ℝ) * q ^ 2) ^ 2 ≤
        16 * K₁ ^ 2 * (576 * (C * √C)) / (C_μ ^ 2 * √M_grid) := by
      refine (div_le_div₀ (by positivity) hnum (by positivity) hden_lo).trans_eq ?_
      field_simp [hs₂p.ne', hCμ_pos.ne', hK₁_pos.ne', hMg_pos.ne', hsqMg]
      rw [Real.sq_sqrt hMg_pos.le]; ring
    have hden2 : C_μ * √K ≤ C_μ ^ 2 * √M_grid :=
      mul_le_mul (le_self_pow₀ hCμ_1 (by norm_num)) (Real.sqrt_le_sqrt hKM_grid)
        (Real.sqrt_nonneg _) (by positivity)
    refine hstep1.trans
      ((div_le_div_of_nonneg_left (by positivity) (mul_pos hCμ_pos (Real.sqrt_pos.mpr hK))
        hden2).trans ?_)
    have hαK : 0 < α * √K := mul_pos hα0 (Real.sqrt_pos.mpr hK)
    rw [div_le_div_iff₀ (mul_pos hCμ_pos (Real.sqrt_pos.mpr hK)) (by norm_num)]
    have hm := mul_le_mul_of_nonneg_left hCμ_t2 hαK.le
    rw [mul_div_cancel₀ _ hαK.ne'] at hm
    linarith only [hm]
  have halt : (obsLaw X).real {Y | adaMaxTruncChiSqTest₁ α c d₁ d₂ Y = 0} ≤ α / 3 := by
    rw [adaMaxTruncChiSqTest₁_def]
    refine (prob_finsetMaxTest_alt_le (fun _ _ ↦ isBinaryTest_maxTruncChiSqTest₁Ge _ _ _)
      hp_omega X).trans ?_
    rw [← hC_eq, ← hτ_eq, ← hu_eq]
    have h1 := prob_maxTruncChiSqTest₁_ge_alt_le_of_superset hs₁ hs₁_le_p₁ hp₁_d hs₂ hs₂d hμ hτ1
      hX (by rwa [← hq_eq]) (by rwa [← hq_eq])
    rw [← hq_eq] at h1
    linarith only [h1, hterm1, hterm2]
  linarith only [hnull, halt]

/-- Corollary of `lem_ub_ada_max` under the sparsity-independent dimension condition
$C' \log \log d_2 \le \log d_1$. -/
theorem lem_ub_ada_max_of_log_le {α c C' : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hC' : 0 < C') :
    ∃ C_μ > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      8 ≤ d₁ → 8 ≤ d₂ → 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      Real.exp 1 ≤ (d₁ : ℝ) / s₁ → Real.exp 1 ≤ (d₂ : ℝ) / s₂ →
      c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ) →
      C' * Real.log (Real.log d₂) ≤ Real.log d₁ →
      C_μ * ((s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ)) +
        ((s₂ : ℝ) * s₁)⁻¹ * Real.log (d₁.choose s₁ : ℝ)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ (adaMaxTruncChiSqTest₁ α c d₁ d₂) ≤ α := by
  obtain ⟨C_μ, hCμ, hmain⟩ := lem_ub_ada_max hα0 hα1 hc hC'
  refine ⟨C_μ, hCμ, fun {s₁ s₂ d₁ d₂ μ} hd₁ hd₂ hs₁ hs₁d hs₂ hs₂d hμ he1 he2 hcd hlog hcond ↦ ?_⟩
  have hnn : 0 ≤ Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  exact hmain hd₁ hd₂ hs₁ hs₁d hs₂ hs₂d hμ he1 he2 hcd (by linarith only [hlog, hnn]) hcond

end Lemma17Repair


end Papers.arxiv_2605_09569
