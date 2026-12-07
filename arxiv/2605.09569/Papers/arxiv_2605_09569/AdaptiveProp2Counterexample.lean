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
public import Papers.arxiv_2605_09569.AdaptiveProp2Events
public import Papers.arxiv_2605_09569.AdaptiveProp2Helpers
public import Papers.arxiv_2605_09569.AdaptiveTests
public import Papers.arxiv_2605_09569.Model

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2605_09569.AdaptiveConstituents
import Papers.arxiv_2605_09569.AdaptiveMaxTrunc
import Papers.arxiv_2605_09569.LowerBoundCore
import Papers.arxiv_2605_09569.TruncatedChiSq
import Papers.arxiv_2605_09569.UpperBoundTests

/-!
# Genuine-Carrier Counterexample to Literal Proposition 2

Proves that Proposition 2 (`\label{prop_ada_ub}`, lines 450–455 of `arXiv:2605.09569v2`) does
not hold under its literal additive shape hypothesis $s_i^* + \log \log d_j \ge C' \log \log d_i$
($i \neq j$), using the paper's canonical matrix-normal model (`obsLaw`, `submatrixClass`,
`testRisk`, `deltaStarAda`).

## Mathematical overview

Given arbitrary positive constants $C', C, C_{h_1}, C_{h_1'}, C_{h_2}, C_{h_3}, C_{h_3'}, C_{h_4},
C_{h_4'} > 0$, take sufficiently large integers $j \ge 20$ and $m_0 \ge 100$ and set
$$k = 2^j, \quad d_1 = 2^k, \quad r_0 = 2^{4j}, \quad s_1 = 3, \quad B = 2^{m_0}, \quad
s_2 = B^4, \quad d_2 = r_0 s_2^2, \quad \mu = \sqrt{C \cdot R(s_1, s_2, d_1, d_2) + 1}.$$
Then $8 \le d_1, d_2$, $3 \le s_i \le d_i$, both literal additive shape inequalities
$C' \log \log d_i \le s_i + \log \log d_j$ ($i \neq j$) hold, and
$\mu^2 \ge C \cdot \mathrm{mainRate}$.
Decomposing $\{Y : \Delta^{*,\mathrm{ada}}(Y) = 1\}$ into column-mean projection tests
(`colMeanMat`), row-mean projection tests (`rowMeanMat`), row-sparse adaptive truncated $\chi^2$
tests (`cTrEvent`), and column-sparse adaptive truncated $\chi^2$ tests (`dTrEvent`), the uniform
planted-submatrix mixture `priorMixture 3 s₂ d₁ d₂ μ` satisfies
$$\mathbf{P}_\pi(\Delta^{*,\mathrm{ada}} = 1) \le 2 \mathbb{P}_0(\Delta^{*,\mathrm{ada}} = 1) +
\frac{1}{5},$$
so $\mathcal{R}(\Delta^{*,\mathrm{ada}}, \mu) \ge \frac{2}{5} > \frac{1}{10}$.

## Main declarations

* `prop_ada_ub_shape_counterexample`: exhibits $(s_1, s_2, d_1, d_2, \mu)$ refuting literal
  Proposition 2 on `deltaStarAda` for arbitrary positive $(C', C, C_{h_1}, \dots, C_{h_4'})$.
* `not_prop_ada_ub_literal_at`, `not_prop_ada_ub_literal`,
  `not_prop_ada_ub_literal_exists_shape`: direct negations of the literal quantified statement of
  Proposition 2.

## Source correspondence

* Section 3.1, Proposition 2 (`\label{prop_ada_ub}`, lines 450–455 of `arXiv:2605.09569v2`).

## Formalization Notes

Accompanies the sharp repair `prop_ada_ub` in `AdaptiveTests.lean`. See
`Papers/arxiv_2605_09569/README.md`.
-/

public section

namespace Papers.arxiv_2605_09569

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

section Prop2Counterexample

/-! ### 1. Column-Sparse Event `dTrEvent` Under Planted $3 \times s_2$ Signals -/

private lemma prob_dTrEvent_aux {j m₀ k d₁ r₀ s₂ d₂ : ℕ} {C_h₃' μ : ℝ}
    (hj : 20 ≤ j) (h4j : 4 * j ≤ m₀) (hm₀132 : 132 * μ ^ 2 ≤ (m₀ : ℝ))
    (hr₀_μ : 528 * μ ^ 2 ≤ (r₀ : ℝ)) (hCh₃' : 0 < C_h₃')
    (hL₀_ch' : 100 * |Real.log (2 / C_h₃')| ≤ Real.log (4 * (m₀ : ℝ)))
    (hL₀_num : 500 ≤ Real.log (4 * (m₀ : ℝ)))
    (hk_eq : k = 2 ^ j) (hd₁_eq : d₁ = 2 ^ k) (hr₀_eq : r₀ = 2 ^ (4 * j))
    (hs₂_eq : s₂ = 2 ^ (4 * m₀)) (hd₂_eq : d₂ = r₀ * s₂ ^ 2)
    (S₁ : Finset (Fin d₁)) (hS₁ : S₁.card = 3)
    (S₂ : Finset (Fin d₂)) (hS₂ : S₂.card = s₂) :
    (obsLaw (constSubmatrix S₁ S₂ μ)).real (dTrEvent d₁ d₂ C_h₃') ≤ 1 / 20 := by
  classical
  let X := constSubmatrix S₁ S₂ μ
  let P₀ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)
  let C_τ : ℝ := max (Real.log (1 + 1 / 2 : ℝ))⁻¹ 2
  obtain ⟨hCτ2, _⟩ := c_tau_bounds_p2
  have hm₀_pos : 0 < m₀ := by omega
  have hd₁_ge8 : 8 ≤ d₁ := by
    have h4 : 4 ≤ k := by
      rw [hk_eq]
      exact (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hd₁_eq]; exact (by norm_num : 8 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) h4)
  have hs₂_pos_nat : 1 ≤ s₂ := by rw [hs₂_eq]; exact Nat.one_le_pow _ 2 zero_lt_two
  have hr₀_1 : 1 ≤ r₀ := by rw [hr₀_eq]; exact Nat.one_le_pow _ 2 zero_lt_two
  have hr₀_ge8 : 8 ≤ r₀ := by
    rw [hr₀_eq]
    exact (by norm_num : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hd₂_ge8 : 8 ≤ d₂ := by rw [hd₂_eq]; nlinarith
  have hd₂_pow : d₂ = 2 ^ (4 * j + 8 * m₀) := by
    rw [hd₂_eq, hr₀_eq, hs₂_eq, ← pow_mul, ← pow_add]; congr 1; omega
  have hlb1 : 3 ≤ Real.logb 2 (d₁ : ℝ) := three_le_logb_two_of_eight_le hd₁_ge8
  have hlb2 : 3 ≤ Real.logb 2 (d₂ : ℝ) := three_le_logb_two_of_eight_le hd₂_ge8
  have hlb2_ge : (4 * (m₀ : ℝ)) ≤ Real.logb 2 (d₂ : ℝ) := by
    rw [hd₂_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one]
    push_cast; linarith
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [two_mul_log_two_gt_one_ada]
  have hpair_bd : ∀ p ∈ dTrGrid d₁ d₂,
      P₀.real {E | ∃ J₂ ∈ (Finset.univ : Finset (Fin d₂)).powersetCard p.2,
        uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ <
          ∑ i : Fin d₁, truncSqTerm (tauAdaMax₁ C_τ p.2 p.1 d₂ d₁)
            (submatrixColMean J₂ i (E + X)ᵀ)} ≤
        (Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ * (13 / 1048576) := by
    intro p hp
    obtain ⟨hp_prod, hp_br⟩ := mem_dTrGrid_iff.mp hp
    obtain ⟨hp1_dyad, hp2_dyad⟩ := Finset.mem_product.mp hp_prod
    rw [isDTrBranch_def] at hp_br
    obtain ⟨h1, h2, h3, hr⟩ := hp_br
    have hp2_1 : 1 ≤ p.2 := pos_of_mem_dyadicGrid (by omega) hp2_dyad
    have hp2_d : p.2 ≤ d₂ := le_of_mem_dyadicGrid hp2_dyad
    have hp2_lt : p.2 < d₂ := by
      have hub := ubRate_eq_of_ne p.1 p.2 d₁ d₂ h1 h2 h3
      exact lt_of_le_of_ne hp2_d fun heq ↦
        h2 (hub.trans (by rw [heq]; exact psi_self_add_beta_eq_phi_p2 (by omega)))
    have hp2p : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp2_1
    have hs₂p : (0 : ℝ) < s₂ := by exact_mod_cast hs₂_pos_nat
    have hch_pos : (0 : ℝ) < d₂.choose p.2 := by exact_mod_cast Nat.choose_pos hp2_d
    have hch1 : (1 : ℝ) ≤ d₂.choose p.2 := by exact_mod_cast Nat.choose_pos hp2_d
    let τ' := tauAdaMax₁ C_τ p.2 p.1 d₂ d₁
    let L' := Real.log ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))
    let w' :=
      Real.log (2 / C_h₃' * (d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))
    let A' := (d₁ : ℝ) * Real.exp (-τ' ^ 2 / 2)
    let g' := (317 / 100 : ℝ) * w'
    have h4m₀_pos : (0 : ℝ) < 4 * (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < 4 * m₀)
    have hlb1_pos : 0 < Real.logb 2 (d₁ : ℝ) := by linarith only [hlb1]
    have hlb2_pos : 0 < Real.logb 2 (d₂ : ℝ) := by linarith only [hlb2]
    have hL'_ge_base : Real.log (4 * (m₀ : ℝ)) ≤ L' := by
      have hprod : 4 * (m₀ : ℝ) ≤
          (d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ) := by
        have h3' : (1 : ℝ) ≤ (d₂.choose p.2 : ℝ) * Real.logb 2 (d₁ : ℝ) := by
          nlinarith only [hch1, hlb1]
        calc 4 * (m₀ : ℝ) = (4 * (m₀ : ℝ)) * 1 := (mul_one _).symm
          _ ≤ Real.logb 2 (d₂ : ℝ) * ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₁ : ℝ)) :=
              mul_le_mul hlb2_ge h3' zero_le_one (by positivity)
          _ = (d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ) := by ring
      exact Real.log_le_log h4m₀_pos hprod
    have hL'_500 : 500 ≤ L' := hL₀_num.trans hL'_ge_base
    have hL'_abs : 100 * |Real.log (2 / C_h₃')| ≤ L' := hL₀_ch'.trans hL'_ge_base
    have hw'_eq : w' = Real.log (2 / C_h₃') + L' := by
      have h2C_pos : (0 : ℝ) < 2 / C_h₃' := div_pos two_pos hCh₃'
      have hprod_pos : 0 < (d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ) :=
        mul_pos (mul_pos hch_pos hlb2_pos) hlb1_pos
      dsimp [w', L']
      rw [mul_assoc (2 / C_h₃'), mul_assoc (2 / C_h₃'),
        Real.log_mul h2C_pos.ne' hprod_pos.ne']
    have hw'_ge : (99 / 100 : ℝ) * L' ≤ w' := by
      have hsub := neg_abs_le (Real.log (2 / C_h₃'))
      linarith only [hw'_eq, hL'_abs, hsub]
    have hw'_pos : 0 < w' := by linarith only [hw'_ge, hL'_500]
    have hg'_pos : 0 < g' := by dsimp [g']; positivity
    have hτ'1 : 1 ≤ τ' :=
      one_le_tauAdaMax₁ (by norm_num : (0 : ℝ) < 1 / 2) hp2_d hd₂_ge8 hd₁_ge8
        (half_le_div_mul_log_choose_of_lt_p2 hd₂_ge8 hp2_1 hp2_lt hr) (le_max_left _ _)
    have hsub : {E : Matrix (Fin d₁) (Fin d₂) ℝ |
        ∃ J₂ ∈ (Finset.univ : Finset (Fin d₂)).powersetCard p.2,
          uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ <
            ∑ i : Fin d₁, truncSqTerm τ' (submatrixColMean J₂ i (E + X)ᵀ)} ⊆
        ⋃ J₂ ∈ (Finset.univ : Finset (Fin d₂)).powersetCard p.2,
          ({E | uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ - g' ≤
              ∑ i : Fin d₁, truncSqTerm τ' (submatrixColMean J₂ i Eᵀ)} ∪
            {E | g' ≤ (∑ i ∈ S₁, truncSqTerm τ' (submatrixRowMean i J₂ (E + X))) -
              ∑ i ∈ S₁, truncSqTerm τ' (submatrixRowMean i J₂ E)}) := by
      intro E ⟨J₂, hJ₂, hgt⟩
      refine Set.mem_biUnion hJ₂ ?_
      have hdecomp := sum_truncSqTerm_add_constSubmatrix_row_p2 S₁ S₂ J₂ μ τ' E
      by_cases hshift : g' ≤ (∑ i ∈ S₁, truncSqTerm τ' (submatrixRowMean i J₂ (E + X))) -
          ∑ i ∈ S₁, truncSqTerm τ' (submatrixRowMean i J₂ E)
      · exact Or.inr hshift
      · left; push Not at hshift; dsimp only [Set.mem_ofPred_eq]
        linarith only [hgt, hdecomp, hshift]
    let u₀ : ℝ := (106 / 100 : ℝ) * w'
    have hu₀_nn : 0 ≤ u₀ := by dsimp [u₀]; positivity
    have hv₀_cond :
        2 * (2 + (1 / 2 : ℝ) * (((11 / 2 - 2 : ℝ) / (2 * (11 / 2))) ^ 3)⁻¹) ≤ 36 := by
      norm_num
    have hu_null_bd : √(2 * 36 * (d₁ : ℝ) * Real.exp (-τ' ^ 2 / 2) * u₀) + (11 / 2 : ℝ) * u₀ ≤
        uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ - g' := by
      have hu_rew : uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ - g' =
          9 * √(A' * w') + (9 - 317 / 100 : ℝ) * w' := by
        dsimp [g', A', τ', w']; rw [uAdaMax₁_def]; ring
      have hsq_coef : 2 * 36 * (106 / 100 : ℝ) ≤ 9 ^ 2 := by norm_num
      have hA'_nn : 0 ≤ A' := by dsimp [A']; positivity
      have hsqrt_le : √(2 * 36 * (d₁ : ℝ) * Real.exp (-τ' ^ 2 / 2) * u₀) ≤ 9 * √(A' * w') := by
        rw [show 2 * 36 * (d₁ : ℝ) * Real.exp (-τ' ^ 2 / 2) * u₀ =
            (2 * 36 * (106 / 100 : ℝ)) * (A' * w') by dsimp [u₀, A']; ring]
        calc √((2 * 36 * (106 / 100 : ℝ)) * (A' * w'))
            ≤ √((9 : ℝ) ^ 2 * (A' * w')) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hsq_coef (by positivity))
          _ = √((9 : ℝ) ^ 2) * √(A' * w') := Real.sqrt_mul (by positivity) _
          _ = 9 * √(A' * w') := by rw [Real.sqrt_sq (by norm_num)]
      have hlin_le : (11 / 2 : ℝ) * u₀ ≤ (9 - 317 / 100 : ℝ) * w' := by
        dsimp [u₀]; linarith only [hw'_pos]
      rw [hu_rew]; linarith only [hsqrt_le, hlin_le]
    have hu₀_exp : u₀ ≥ L' + (1 / 25 : ℝ) * L' := by dsimp [u₀]; linarith only [hw'_ge, hL'_500]
    have hexp_u₀ : Real.exp (-u₀) ≤
        ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))⁻¹ *
          (1 / 1048576) := by
      have hexp1 : Real.exp (-u₀) ≤ Real.exp (-L') * Real.exp (-20) := by
        rw [← Real.exp_add, Real.exp_le_exp]; linarith only [hu₀_exp, hL'_500]
      have hexpL' : Real.exp (-L') =
          ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))⁻¹ := by
        dsimp [L']; rw [Real.exp_neg, Real.exp_log (mul_pos (mul_pos hch_pos hlb2_pos) hlb1_pos)]
      exact hexp1.trans
        (mul_le_mul hexpL'.le exp_neg_twenty_le_p2 (Real.exp_nonneg _) (by positivity))
    let w₀ : ℝ := (317 / 600 : ℝ) * w'
    have hg'_eq : 6 * w₀ = g' := by dsimp [w₀, g']; ring
    have hw₀_ge_L' : (1 / 8 : ℝ) * L' ≤ w₀ / 4 := by dsimp [w₀]; linarith only [hw'_ge, hL'_500]
    have hexp_2w₀ : 12 * Real.exp (-2 * w₀) ≤
        ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))⁻¹ *
          (12 / 1048576) := by
      have h2w₀_exp : 2 * w₀ ≥ L' + (1 / 25 : ℝ) * L' := by
        dsimp [w₀]; linarith only [hw'_ge, hL'_500]
      have hexp1 : Real.exp (-2 * w₀) ≤ Real.exp (-L') * Real.exp (-20) := by
        rw [← Real.exp_add, Real.exp_le_exp]; linarith only [h2w₀_exp, hL'_500]
      have hexpL' : Real.exp (-L') =
          ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))⁻¹ := by
        dsimp [L']; rw [Real.exp_neg, Real.exp_log (mul_pos (mul_pos hch_pos hlb2_pos) hlb1_pos)]
      have h1 : Real.exp (-2 * w₀) ≤
          ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))⁻¹ *
            (1 / 1048576) :=
        hexp1.trans (mul_le_mul hexpL'.le exp_neg_twenty_le_p2 (Real.exp_nonneg _) (by positivity))
      linarith only [h1]
    have hlog_ch2 : Real.log (d₂.choose p.2 : ℝ) ≤ L' := by
      have h9 : 9 ≤ Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ) := by nlinarith only [hlb1, hlb2]
      have hm : (d₂.choose p.2 : ℝ) ≤
          (d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ) := by
        rw [mul_assoc]; exact le_mul_of_one_le_right hch_pos.le (by linarith only [h9])
      exact Real.log_le_log hch_pos hm
    have hp2_two_le : 2 * p.2 ≤ d₂ := by
      obtain ⟨t, _ht, hpt⟩ := mem_dyadicGrid_iff.mp hp2_dyad
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · rw [pow_zero, Nat.div_one] at hpt; exact absurd hpt hp2_lt.ne.symm
      · have hdiv : d₂ / 2 ^ t ≤ d₂ / 2 :=
          Nat.div_le_div_left (by simpa using Nat.pow_le_pow_right zero_lt_two ht_pos) zero_lt_two
        omega
    have hlog_s2_ge : 2 * (m₀ : ℝ) ≤ Real.log (s₂ : ℝ) := by
      rw [hs₂_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast; nlinarith only [hlog2_gt_half]
    have hm_sup : ∀ J₂ ∈ (Finset.univ : Finset (Fin d₂)).powersetCard p.2,
        11 * ∑ i ∈ S₁, (submatrixRowMean i J₂ X) ^ 2 + 6 ≤ w₀ / 2 := by
      intro J₂ hJ₂
      have hcardJ : J₂.card = p.2 := (Finset.mem_powersetCard.mp hJ₂).2
      have hcard_inter_le_p2 : ((J₂ ∩ S₂).card : ℝ) ≤ p.2 := by
        exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq hcardJ
      have hcard_inter_le_s2 : ((J₂ ∩ S₂).card : ℝ) ≤ s₂ := by
        exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq hS₂
      have hsum_row : ∑ i ∈ S₁, (submatrixRowMean i J₂ X) ^ 2 =
          3 * (((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2 * μ ^ 2) := by
        have hterm (i : Fin d₁) (hi : i ∈ S₁) :
            (submatrixRowMean i J₂ X) ^ 2 = ((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2 * μ ^ 2 := by
          have hrow_i : submatrixRowMean i J₂ X = ((J₂ ∩ S₂).card : ℝ) / √(p.2 : ℝ) * μ := by
            simp only [X, submatrixRowMean_apply, constSubmatrix_apply, hcardJ, hi, true_and,
              Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
            ring
          rw [hrow_i, mul_pow, div_pow, Real.sq_sqrt hp2p.le]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS₁, nsmul_eq_mul]; norm_cast
      have hch_lb := mul_log_div_le_log_choose hp2_1 hp2_d
      have h264 : 264 * (((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2 * μ ^ 2) ≤
          Real.log (d₂.choose p.2 : ℝ) := by
        rcases le_or_gt p.2 (r₀ * s₂) with hle_rs | hgt_rs
        · have hs2_div : (s₂ : ℝ) ≤ (d₂ : ℝ) / p.2 := by
            rw [le_div_iff₀ hp2p]
            have h1' : s₂ * p.2 ≤ s₂ * (r₀ * s₂) := Nat.mul_le_mul_left s₂ hle_rs
            have h2' : s₂ * (r₀ * s₂) = d₂ := by rw [hd₂_eq]; ring
            exact_mod_cast h1'.trans_eq h2'
          have hlog_div : 2 * (m₀ : ℝ) ≤ Real.log ((d₂ : ℝ) / p.2) :=
            hlog_s2_ge.trans (Real.log_le_log hs₂p hs2_div)
          rcases le_or_gt p.2 s₂ with hp_s2 | hs2_p
          · have hrat : ((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2 ≤ p.2 := by
              have hsq : ((J₂ ∩ S₂).card : ℝ) ^ 2 ≤ (p.2 : ℝ) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_inter_le_p2 2
              calc ((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2
                  ≤ (p.2 : ℝ) ^ 2 / p.2 := div_le_div_of_nonneg_right hsq hp2p.le
                _ = p.2 := by field_simp [hp2p.ne']
            calc 264 * (((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2 * μ ^ 2)
                ≤ 264 * ((p.2 : ℝ) * μ ^ 2) := by gcongr
              _ = (p.2 : ℝ) * (2 * (132 * μ ^ 2)) := by ring
              _ ≤ (p.2 : ℝ) * (2 * (m₀ : ℝ)) := by gcongr
              _ ≤ (p.2 : ℝ) * Real.log ((d₂ : ℝ) / p.2) := by gcongr
              _ ≤ Real.log (d₂.choose p.2 : ℝ) := hch_lb
          · have hp_s2_r : (s₂ : ℝ) ≤ p.2 := by exact_mod_cast hs2_p.le
            have hrat : ((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2 ≤ s₂ := by
              have hsq : ((J₂ ∩ S₂).card : ℝ) ^ 2 ≤ (s₂ : ℝ) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_inter_le_s2 2
              calc ((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2
                  ≤ (s₂ : ℝ) ^ 2 / p.2 := div_le_div_of_nonneg_right hsq hp2p.le
                _ ≤ (s₂ : ℝ) ^ 2 / s₂ := div_le_div_of_nonneg_left (sq_nonneg _) hs₂p hp_s2_r
                _ = s₂ := by field_simp [hs₂p.ne']
            calc 264 * (((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2 * μ ^ 2)
                ≤ 264 * ((s₂ : ℝ) * μ ^ 2) := by gcongr
              _ = (s₂ : ℝ) * (2 * (132 * μ ^ 2)) := by ring
              _ ≤ (p.2 : ℝ) * (2 * (m₀ : ℝ)) := by gcongr
              _ ≤ (p.2 : ℝ) * Real.log ((d₂ : ℝ) / p.2) := by gcongr
              _ ≤ Real.log (d₂.choose p.2 : ℝ) := hch_lb
        · have hp_s2_r : (s₂ : ℝ) ≤ p.2 := by exact_mod_cast (show s₂ ≤ p.2 by nlinarith)
          have hrat : ((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2 ≤ s₂ := by
            have hsq : ((J₂ ∩ S₂).card : ℝ) ^ 2 ≤ (s₂ : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_inter_le_s2 2
            calc ((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2
                ≤ (s₂ : ℝ) ^ 2 / p.2 := div_le_div_of_nonneg_right hsq hp2p.le
              _ ≤ (s₂ : ℝ) ^ 2 / s₂ := div_le_div_of_nonneg_left (sq_nonneg _) hs₂p hp_s2_r
              _ = s₂ := by field_simp [hs₂p.ne']
          have h2_div : (2 : ℝ) ≤ (d₂ : ℝ) / p.2 :=
            (le_div_iff₀ hp2p).mpr (by exact_mod_cast hp2_two_le)
          have hlog_div : (1 / 2 : ℝ) ≤ Real.log ((d₂ : ℝ) / p.2) :=
            hlog2_gt_half.le.trans (Real.log_le_log two_pos h2_div)
          have hrs_p : (r₀ : ℝ) * s₂ ≤ p.2 := by exact_mod_cast hgt_rs.le
          calc 264 * (((J₂ ∩ S₂).card : ℝ) ^ 2 / p.2 * μ ^ 2)
              ≤ 264 * ((s₂ : ℝ) * μ ^ 2) := by gcongr
            _ = (s₂ : ℝ) * (528 * μ ^ 2) * (1 / 2 : ℝ) := by ring
            _ ≤ (s₂ : ℝ) * (r₀ : ℝ) * (1 / 2 : ℝ) := by gcongr
            _ = ((r₀ : ℝ) * (s₂ : ℝ)) * (1 / 2 : ℝ) := by ring
            _ ≤ (p.2 : ℝ) * Real.log ((d₂ : ℝ) / p.2) := by gcongr
            _ ≤ Real.log (d₂.choose p.2 : ℝ) := hch_lb
      rw [hsum_row]
      linarith only [h264, hlog_ch2, hw₀_ge_L', hL'_500]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    have hterm_J2 : ∀ J₂ ∈ (Finset.univ : Finset (Fin d₂)).powersetCard p.2,
        P₀.real ({E | uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ - g' ≤
              ∑ i : Fin d₁, truncSqTerm τ' (submatrixColMean J₂ i Eᵀ)} ∪
            {E | g' ≤ (∑ i ∈ S₁, truncSqTerm τ' (submatrixRowMean i J₂ (E + X))) -
              ∑ i ∈ S₁, truncSqTerm τ' (submatrixRowMean i J₂ E)}) ≤
          ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))⁻¹ *
            (13 / 1048576) := by
      intro J₂ hJ₂
      have hJ₂_ne : J₂.Nonempty :=
        Finset.card_pos.mp ((Finset.mem_powersetCard.mp hJ₂).2 ▸ hp2_1)
      have hnull1 : P₀.real {E | uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ - g' ≤
            ∑ i : Fin d₁, truncSqTerm τ' (submatrixColMean J₂ i Eᵀ)} ≤
          ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))⁻¹ *
            (1 / 1048576) := by
        have htr : P₀.real {E : Matrix (Fin d₁) (Fin d₂) ℝ |
              uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ - g' ≤
                ∑ i : Fin d₁, truncSqTerm τ' (submatrixColMean J₂ i Eᵀ)} =
            (obsLaw (0 : Matrix (Fin d₂) (Fin d₁) ℝ)).real
              {E' | uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ - g' ≤
                ∑ i : Fin d₁, truncSqTerm τ' (submatrixColMean J₂ i E')} := by
          have hm_tr : Measurable (Matrix.transpose :
              Matrix (Fin d₁) (Fin d₂) ℝ → Matrix (Fin d₂) (Fin d₁) ℝ) := by fun_prop
          have hS : MeasurableSet {E' : Matrix (Fin d₂) (Fin d₁) ℝ |
              uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ - g' ≤
                ∑ i : Fin d₁, truncSqTerm τ' (submatrixColMean J₂ i E')} :=
            measurableSet_le measurable_const
              (Finset.measurable_sum _ fun i _ ↦
                (measurable_truncSqTerm τ').comp (measurable_submatrixColMean J₂ i))
          have hpre : {E : Matrix (Fin d₁) (Fin d₂) ℝ |
                uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ - g' ≤
                  ∑ i : Fin d₁, truncSqTerm τ' (submatrixColMean J₂ i Eᵀ)} =
              Matrix.transpose ⁻¹' {E' : Matrix (Fin d₂) (Fin d₁) ℝ |
                uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ - g' ≤
                  ∑ i : Fin d₁, truncSqTerm τ' (submatrixColMean J₂ i E')} := rfl
          rw [hpre, show P₀ = obsLaw 0 from rfl, ← map_measureReal_apply hm_tr hS,
            map_transpose_obsLaw, Matrix.transpose_zero]
        rw [htr]
        have hnull1' : (obsLaw (0 : Matrix (Fin d₂) (Fin d₁) ℝ)).real
            {E' | uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ - g' ≤
              ∑ i : Fin d₁, truncSqTerm τ' (submatrixColMean J₂ i E')} ≤ Real.exp (-u₀) := by
          refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
            (prob_sum_truncSqTerm_null_le_of_bounds hJ₂_ne hτ'1 (by norm_num) hv₀_cond hu₀_nn)
          intro E' hE'
          exact hu_null_bd.trans hE'
        exact hnull1'.trans hexp_u₀
      have hshift1 := (prob_sub_sum_truncSqTerm_row_chernoff_le S₁ hS₁ S₂ hJ₂_ne hτ'1
        (hm_sup J₂ hJ₂) hg'_eq.le).trans hexp_2w₀
      refine (measureReal_union_le _ _).trans ((add_le_add hnull1 hshift1).trans_eq ?_)
      ring
    have hcard_J : (((Finset.univ : Finset (Fin d₂)).powersetCard p.2).card : ℝ) =
        d₂.choose p.2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc ∑ J₂ ∈ (Finset.univ : Finset (Fin d₂)).powersetCard p.2, P₀.real _
        ≤ ∑ _J₂ ∈ (Finset.univ : Finset (Fin d₂)).powersetCard p.2,
            (((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))⁻¹ *
              (13 / 1048576)) := Finset.sum_le_sum hterm_J2
      _ = (d₂.choose p.2 : ℝ) *
            (((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))⁻¹ *
              (13 / 1048576)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_J]
      _ = (Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ * (13 / 1048576) := by
            rw [← mul_assoc (d₂.choose p.2 : ℝ)]; congr 1
            refine mul_left_cancel₀ (mul_ne_zero hlb1_pos.ne' hlb2_pos.ne') ?_
            calc (Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ)) * ((d₂.choose p.2 : ℝ) *
                  ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))⁻¹)
                = ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ)) *
                    ((d₂.choose p.2 : ℝ) * Real.logb 2 (d₂ : ℝ) * Real.logb 2 (d₁ : ℝ))⁻¹ := by
                  ring
              _ = 1 := mul_inv_cancel₀
                    (mul_ne_zero (mul_ne_zero hch_pos.ne' hlb2_pos.ne') hlb1_pos.ne')
              _ = (Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ)) *
                    (Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ :=
                  (mul_inv_cancel₀ (mul_ne_zero hlb1_pos.ne' hlb2_pos.ne')).symm
  have hcard_grid : ((dTrGrid d₁ d₂).card : ℝ) ≤
      4 * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ) := by
    have hsub_g : dTrGrid d₁ d₂ ⊆ dyadicGrid d₁ ×ˢ dyadicGrid d₂ := by
      intro p hp; exact (mem_dTrGrid_iff.mp hp).1
    have hc1 := card_dyadicGrid_le_two_mul_logb_p2 hd₁_ge8
    have hc2 := card_dyadicGrid_le_two_mul_logb_p2 hd₂_ge8
    have hprod : ((dTrGrid d₁ d₂).card : ℝ) ≤
        ((dyadicGrid d₁).card : ℝ) * ((dyadicGrid d₂).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_g).trans_eq (Finset.card_product _ _)
    calc ((dTrGrid d₁ d₂).card : ℝ)
        ≤ ((dyadicGrid d₁).card : ℝ) * ((dyadicGrid d₂).card : ℝ) := hprod
      _ ≤ (2 * Real.logb 2 (d₁ : ℝ)) * (2 * Real.logb 2 (d₂ : ℝ)) :=
          mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
      _ = 4 * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ) := by ring
  rw [obsLaw_real_eq_zero_add_p2 X (measurableSet_dTrEvent d₁ d₂ C_h₃')]
  have hinc : {E : Matrix (Fin d₁) (Fin d₂) ℝ | E + X ∈ dTrEvent d₁ d₂ C_h₃'} ⊆
      ⋃ p ∈ dTrGrid d₁ d₂,
        {E | ∃ J₂ ∈ (Finset.univ : Finset (Fin d₂)).powersetCard p.2,
          uAdaMax₁ C_h₃' C_τ p.2 p.1 d₂ d₁ <
            ∑ i : Fin d₁, truncSqTerm (tauAdaMax₁ C_τ p.2 p.1 d₂ d₁)
              (submatrixColMean J₂ i (E + X)ᵀ)} := by
    intro E hE
    rw [Set.mem_ofPred_eq, dTrEvent_def] at hE
    obtain ⟨p, hp_mem, hp1⟩ := Set.mem_iUnion₂.mp hE
    refine Set.mem_biUnion hp_mem ?_
    have hp2_d : p.2 ≤ d₂ :=
      le_of_mem_dyadicGrid (Finset.mem_product.mp (mem_dTrGrid_iff.mp hp_mem).1).2
    dsimp only [Set.mem_ofPred_eq] at hp1 ⊢
    rwa [maxTruncChiSqTest₁_eq_one_iff, lt_maxTruncChiSqStat₁_iff hp2_d] at hp1
  refine (measureReal_mono hinc (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hlb1_ne : Real.logb 2 (d₁ : ℝ) ≠ 0 := by linarith only [hlb1]
  have hlb2_ne : Real.logb 2 (d₂ : ℝ) ≠ 0 := by linarith only [hlb2]
  calc ∑ p ∈ dTrGrid d₁ d₂, P₀.real _
      ≤ ∑ p ∈ dTrGrid d₁ d₂,
          ((Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ * (13 / 1048576)) :=
          Finset.sum_le_sum hpair_bd
    _ = ((dTrGrid d₁ d₂).card : ℝ) *
          ((Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ * (13 / 1048576)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ)) *
          ((Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ))⁻¹ * (13 / 1048576)) :=
          mul_le_mul_of_nonneg_right hcard_grid (by positivity)
    _ = 52 / 1048576 := by field_simp [hlb1_ne, hlb2_ne]; norm_num
    _ ≤ 1 / 20 := by norm_num

private lemma prob_dTrEvent_le {j m₀ : ℕ} {C_h₃' μ : ℝ}
    (hj : 20 ≤ j) (h4j : 4 * j ≤ m₀) (hm₀132 : 132 * μ ^ 2 ≤ (m₀ : ℝ))
    (hr₀_μ : 528 * μ ^ 2 ≤ (2 ^ (4 * j) : ℝ)) (hCh₃' : 0 < C_h₃')
    (hL₀_ch' : 100 * |Real.log (2 / C_h₃')| ≤ Real.log (4 * (m₀ : ℝ)))
    (hL₀_num : 500 ≤ Real.log (4 * (m₀ : ℝ)))
    (S₁ : Finset (Fin (2 ^ 2 ^ j))) (hS₁ : S₁.card = 3)
    (S₂ : Finset (Fin (2 ^ (4 * j) * (2 ^ (4 * m₀)) ^ 2))) (hS₂ : S₂.card = 2 ^ (4 * m₀)) :
    (obsLaw (constSubmatrix S₁ S₂ μ)).real
      (dTrEvent (2 ^ 2 ^ j) (2 ^ (4 * j) * (2 ^ (4 * m₀)) ^ 2) C_h₃') ≤ 1 / 20 :=
  prob_dTrEvent_aux hj h4j hm₀132 (by push_cast; exact hr₀_μ) hCh₃' hL₀_ch' hL₀_num
    rfl rfl rfl rfl rfl S₁ hS₁ S₂ hS₂

/-! ### 2. Main Proposition 2 Counterexample and Literal Refutations -/

/-- **Genuine-carrier counterexample to literal Proposition 2**:
for every $C', C, C_{h_1}, C_{h_1'}, C_{h_2}, C_{h_3}, C_{h_3'}, C_{h_4}, C_{h_4'} > 0$, there
exist dimensions $d_1, d_2 \ge 8$, sparsities $3 \le s_1 \le d_1$, $3 \le s_2 \le d_2$, and signal
strength $\mu > 0$ satisfying both literal additive shape hypotheses
$C' \log \log d_2 \le s_2 + \log \log d_1$ and $C' \log \log d_1 \le s_1 + \log \log d_2$ and
$C \cdot \mathrm{mainRate}\;s_1\;s_2\;d_1\;d_2 \le \mu^2$, yet
`testRisk s₁ s₂ d₁ d₂ μ (deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') ≥`
`2 / 5 > 1 / 10`.
-/
theorem prop_ada_ub_shape_counterexample
    (C' C C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ)
    (hC' : 0 < C') (hC : 0 < C) (_hCh₁ : 0 < C_h₁) (_hCh₁' : 0 < C_h₁')
    (_hCh₂ : 0 < C_h₂) (hCh₃ : 0 < C_h₃) (hCh₃' : 0 < C_h₃')
    (_hCh₄ : 0 < C_h₄) (_hCh₄' : 0 < C_h₄') :
    ∃ (s₁ s₂ d₁ d₂ : ℕ) (μ : ℝ),
      8 ≤ d₁ ∧ 8 ≤ d₂ ∧ 3 ≤ s₁ ∧ s₁ ≤ d₁ ∧ 3 ≤ s₂ ∧ s₂ ≤ d₂ ∧ 0 < μ ∧
      C' * Real.log (Real.log d₂) ≤ (s₂ : ℝ) + Real.log (Real.log d₁) ∧
      C' * Real.log (Real.log d₁) ≤ (s₁ : ℝ) + Real.log (Real.log d₂) ∧
      C * mainRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 ∧
      (2 / 5 : ℝ) ≤ testRisk s₁ s₂ d₁ d₂ μ
        (deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') := by
  let j : ℕ := max 20 (Nat.ceil (100000 * C + 50000))
  have hj20 : 20 ≤ j := le_max_left _ _
  have hj_ub : 100000 * C + 50000 ≤ (j : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 20 _)
  let k : ℕ := 2 ^ j
  let d₁ : ℕ := 2 ^ k
  let r₀ : ℕ := 2 ^ (4 * j)
  let M_sq : ℝ := C * (2 * (j : ℝ) + 2) + 1
  have hM_sq_pos : 0 < M_sq := by dsimp [M_sq]; positivity
  have hjk_bd : 4608 * M_sq ≤ (k : ℝ) := by
    have hj_r : (4 : ℝ) ≤ j := by exact_mod_cast (by omega : 4 ≤ j)
    have hj_sq : (j : ℝ) ^ 2 ≤ (k : ℝ) := by
      exact_mod_cast sq_le_two_pow_of_four_le_p2 (by omega)
    have h1' : 4608 * M_sq ≤ (j : ℝ) ^ 2 := by dsimp [M_sq]; nlinarith only [hj_ub, hj_r, hC]
    exact h1'.trans hj_sq
  let L₀ : ℝ := max 500 (max (2 * (d₁ : ℝ) ^ 2)
    (max (C' * (k : ℝ)) (max (50 * |Real.log (2 / C_h₃)|) (100 * |Real.log (2 / C_h₃')|))))
  let m₀ : ℕ := max 100 (max (4 * j) (max (10 * d₁)
    (max (Nat.ceil (132 * M_sq)) (max (Nat.ceil (9 * C') + 10) (Nat.ceil (Real.exp L₀))))))
  have hm₀100 : 100 ≤ m₀ := le_max_left _ _
  have h4j : 4 * j ≤ m₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hm₀_d1 : 10 * d₁ ≤ m₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hm₀132 : 132 * M_sq ≤ (m₀ : ℝ) := by
    have h1' : 132 * M_sq ≤ (Nat.ceil (132 * M_sq) : ℝ) := Nat.le_ceil _
    have h2' : Nat.ceil (132 * M_sq) ≤ m₀ :=
      (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact h1'.trans (by exact_mod_cast h2')
  have hm₀_9C' : 9 * C' ≤ (m₀ : ℝ) := by
    have h1' : 9 * C' ≤ (Nat.ceil (9 * C') : ℝ) := Nat.le_ceil _
    have h2' : Nat.ceil (9 * C') ≤ m₀ :=
      (Nat.le_add_right _ 10).trans
        ((le_max_left _ _).trans
          ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    exact h1'.trans (by exact_mod_cast h2')
  have hm₀_expL₀ : Real.exp L₀ ≤ 4 * (m₀ : ℝ) := by
    have h1' : Real.exp L₀ ≤ (Nat.ceil (Real.exp L₀) : ℝ) := Nat.le_ceil _
    have h2' : (Nat.ceil (Real.exp L₀) : ℝ) ≤ m₀ := by
      exact_mod_cast (le_max_right _ _).trans
        ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have h3' : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
    linarith only [h1', h2', h3']
  have hL₀_le_log : L₀ ≤ Real.log (4 * (m₀ : ℝ)) := by
    simpa using Real.log_le_log (Real.exp_pos L₀) hm₀_expL₀
  let s₁ : ℕ := 3
  let s₂ : ℕ := 2 ^ (4 * m₀)
  let d₂ : ℕ := r₀ * s₂ ^ 2
  have hd₁m : d₁ ≤ 2 ^ m₀ := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hmr_le : mainRate s₁ s₂ d₁ d₂ ≤ 2 * (j : ℝ) + 2 := mainRate_le_of_params hj20 h4j hd₁m
  let μ : ℝ := √(C * mainRate s₁ s₂ d₁ d₂ + 1)
  have hmr_nn : 0 ≤ mainRate s₁ s₂ d₁ d₂ := mainRate_nonneg _ _ _ _
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hμ_sq : C * mainRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 := by
    dsimp [μ]; rw [Real.sq_sqrt (by positivity)]; linarith
  have hμ_le_M : μ ^ 2 ≤ M_sq := by
    dsimp [μ, M_sq]; rw [Real.sq_sqrt (by positivity)]
    exact add_le_add (mul_le_mul_of_nonneg_left hmr_le hC.le) le_rfl
  have hd₁_ge8 : 8 ≤ d₁ := by
    have h4 : 4 ≤ k := by
      dsimp [k]
      exact (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    dsimp [d₁]; exact (by norm_num : 8 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) h4)
  have hs₂_ge3 : 3 ≤ s₂ :=
    (by norm_num : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hr₀_ge8 : 8 ≤ r₀ := by
    dsimp [r₀]
    exact (by norm_num : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hs₂_le_d₂ : s₂ ≤ d₂ := by
    have hr1 : 1 ≤ r₀ := Nat.one_le_pow _ 2 zero_lt_two
    have hs21 : 1 ≤ s₂ := Nat.one_le_pow _ 2 zero_lt_two
    dsimp [d₂]; nlinarith
  have hd₂_ge8 : 8 ≤ d₂ := by
    have hs21 : 1 ≤ s₂ := Nat.one_le_pow _ 2 zero_lt_two
    dsimp [d₂]; nlinarith
  have hs₁_le_d₁ : s₁ ≤ d₁ := by dsimp [s₁]; omega
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [two_mul_log_two_gt_one_ada]
  have hd₂_eq_pow : d₂ = 2 ^ (4 * j + 8 * m₀) := by
    dsimp [d₂, r₀, s₂]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hlog_d₁_ge1 : 1 ≤ Real.log (d₁ : ℝ) := by
    have he8 : Real.exp 1 ≤ (d₁ : ℝ) :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 8)).le.trans
        (by exact_mod_cast hd₁_ge8)
    simpa using Real.log_le_log (Real.exp_pos 1) he8
  have hlog_d₂_ge_4m : 4 * (m₀ : ℝ) ≤ Real.log (d₂ : ℝ) := by
    rw [hd₂_eq_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    have hm₀_nn : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith only [hlog2_gt_half, hm₀_nn, hj_nn]
  have hm₀_1r : (1 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : 1 ≤ m₀)
  have hlog_d₂_pos : 0 < Real.log (d₂ : ℝ) := by linarith only [hlog_d₂_ge_4m, hm₀_1r]
  have h4m₀_pos : (0 : ℝ) < 4 * (m₀ : ℝ) := by linarith only [hm₀_1r]
  have hshape12 : C' * Real.log (Real.log (d₂ : ℝ)) ≤ (s₂ : ℝ) + Real.log (Real.log (d₁ : ℝ)) := by
    have hlog_d₂_ub : Real.log (d₂ : ℝ) ≤ 9 * (m₀ : ℝ) := by
      rw [hd₂_eq_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast
      have h4jm : (4 * j : ℝ) ≤ m₀ := by exact_mod_cast h4j
      nlinarith only [hlog2_le1, h4jm]
    have hll_d₂ : Real.log (Real.log (d₂ : ℝ)) ≤ 9 * (m₀ : ℝ) :=
      (Real.log_le_sub_one_of_pos hlog_d₂_pos).trans (by linarith only [hlog_d₂_ub])
    have hs2_ge_m2 : (m₀ : ℝ) ^ 2 ≤ s₂ := by exact_mod_cast sq_le_pow_four_mul_p2 m₀
    have hll_d₁_nn : 0 ≤ Real.log (Real.log (d₁ : ℝ)) := Real.log_nonneg hlog_d₁_ge1
    have h1' : C' * Real.log (Real.log (d₂ : ℝ)) ≤ 9 * C' * (m₀ : ℝ) := by
      nlinarith only [hll_d₂, hC']
    have h2' : 9 * C' * (m₀ : ℝ) ≤ (m₀ : ℝ) ^ 2 := by
      nlinarith only [hm₀_9C', hm₀_1r]
    linarith only [h1', h2', hs2_ge_m2, hll_d₁_nn]
  have hshape21 : C' * Real.log (Real.log (d₁ : ℝ)) ≤ (s₁ : ℝ) + Real.log (Real.log (d₂ : ℝ)) := by
    have hlog_d₁_ub : Real.log (d₁ : ℝ) ≤ (k : ℝ) := by
      dsimp [d₁]; push_cast; rw [Real.log_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k) hlog2_le1
    have hll_d₁ : Real.log (Real.log (d₁ : ℝ)) ≤ (k : ℝ) :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hlog_d₁_ge1)).trans
        (by linarith only [hlog_d₁_ub])
    have hCk_L₀ : C' * (k : ℝ) ≤ L₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hll_d₂ : L₀ ≤ Real.log (Real.log (d₂ : ℝ)) :=
      hL₀_le_log.trans (Real.log_le_log h4m₀_pos hlog_d₂_ge_4m)
    have h1' : C' * Real.log (Real.log (d₁ : ℝ)) ≤ C' * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hll_d₁ hC'.le
    have hs1_nn : (0 : ℝ) ≤ (s₁ : ℝ) := Nat.cast_nonneg _
    linarith only [h1', hCk_L₀, hll_d₂, hs1_nn]
  let Δ := deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄'
  have hk_ge20 : 20 ≤ k := hj20.trans (Nat.lt_two_pow_self.le)
  have hr₀_ge_k : (k : ℝ) ≤ r₀ := by
    have : k ≤ r₀ := by dsimp [k, r₀]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hcol_bd : (priorMixture s₁ s₂ d₁ d₂ μ).real
      {Y | onColTest d₁ d₂ C_h₁ C_h₂ C_h₄' (colMeanMat Y) = 1} ≤
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} + 1 / 20 := by
    let S_col : Set (Matrix (Fin 1) (Fin d₂) ℝ) :=
      {Z | onColTest d₁ d₂ C_h₁ C_h₂ C_h₄' Z = 1}
    have hS_col : MeasurableSet S_col :=
      (isBinaryTest_onColTest d₁ d₂ C_h₁ C_h₂ C_h₄').measurable (measurableSet_singleton 1)
    let a : ℝ := (s₁ : ℝ) / √(d₁ : ℝ) * μ
    have ha_sq : a ^ 2 = 9 * μ ^ 2 / d₁ := by
      have hd1p : (0 : ℝ) < d₁ := by positivity
      dsimp [a, s₁]; rw [mul_pow, div_pow, Real.sq_sqrt hd1p.le]; ring
    have hd1_2000 : 2000 * (k : ℝ) ≤ d₁ := by
      exact_mod_cast mul_two_thousand_le_two_pow_p2 hk_ge20
    have h_small1 : 18 * μ ^ 2 / d₁ ≤ 1 / 200 := by
      have hnum : 18 * μ ^ 2 ≤ (k : ℝ) / 128 := by
        have h1' : 2304 * μ ^ 2 ≤ (k : ℝ) := by linarith only [hμ_le_M, hjk_bd]
        linarith only [h1']
      have hd1_pos : (0 : ℝ) < d₁ := by positivity
      rw [div_le_iff₀ hd1_pos]
      have hk_pos : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith only [hnum, hd1_2000, hk_pos]
    have ha2 : a ^ 2 ≤ 1 / 2 := by
      have hhalf : (9 * μ ^ 2 / d₁ : ℝ) = (18 * μ ^ 2 / d₁) / 2 := by ring
      rw [ha_sq, hhalf]; linarith only [h_small1]
    have hsmall_a : 2 * (s₂ : ℝ) ^ 2 * a ^ 2 / d₂ ≤ 1 / 200 := by
      have hs2_d2 : (s₂ : ℝ) ^ 2 / d₂ = (r₀ : ℝ)⁻¹ := by
        have hs2p : (0 : ℝ) < s₂ := by positivity
        dsimp [d₂]; push_cast; field_simp [hs2p.ne']
      have hr0_1 : (1 : ℝ) ≤ r₀ := by exact_mod_cast Nat.one_le_pow _ 2 zero_lt_two
      have hinv1 : (r₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr0_1
      calc 2 * (s₂ : ℝ) ^ 2 * a ^ 2 / d₂ = (r₀ : ℝ)⁻¹ * (18 * μ ^ 2 / d₁) := by
            rw [ha_sq, show 2 * (s₂ : ℝ) ^ 2 * (9 * μ ^ 2 / d₁) / d₂ =
              ((s₂ : ℝ) ^ 2 / d₂) * (18 * μ ^ 2 / d₁) by ring, hs2_d2]
        _ ≤ 1 * (1 / 200) := mul_le_mul hinv1 h_small1 (by positivity) zero_le_one
        _ = 1 / 200 := one_mul _
    have hmap_mix : (priorMixture 1 s₂ 1 d₂ a).real S_col =
        (priorMixture s₁ s₂ d₁ d₂ μ).real
          {Y | onColTest d₁ d₂ C_h₁ C_h₂ C_h₄' (colMeanMat Y) = 1} := by
      rw [← map_colMeanMat_priorMixture (by omega : 1 ≤ d₁) hs₁_le_d₁ μ,
        map_measureReal_apply (measurable_colMeanMat d₁ d₂) hS_col]
      rfl
    have hmap_null : (obsLaw (0 : Matrix (Fin 1) (Fin d₂) ℝ)).real S_col =
        (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
          {Y | onColTest d₁ d₂ C_h₁ C_h₂ C_h₄' (colMeanMat Y) = 1} := by
      rw [← map_colMeanMat_obsLaw_zero (by omega : 1 ≤ d₁),
        map_measureReal_apply (measurable_colMeanMat d₁ d₂) hS_col]
      rfl
    have hnull_le : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
          {Y | onColTest d₁ d₂ C_h₁ C_h₂ C_h₄' (colMeanMat Y) = 1} ≤
        (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} :=
      measureReal_mono fun Y ↦ onColTest_colMeanMat_imp C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' Y
    have htv := priorMixture_one_row_real_le_obsLaw (by omega : 1 ≤ s₂) hs₂_le_d₂ ha2
      hsmall_a hS_col
    rw [hmap_mix, hmap_null] at htv
    linarith only [htv, hnull_le]
  have hrow_bd : (priorMixture s₁ s₂ d₁ d₂ μ).real
      {Y | onRowTest d₁ d₂ C_h₁' C_h₂ C_h₄ (rowMeanMat Y) = 1} ≤
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} + 1 / 20 := by
    let S_row : Set (Matrix (Fin 1) (Fin d₁) ℝ) :=
      {Z | onRowTest d₁ d₂ C_h₁' C_h₂ C_h₄ Z = 1}
    have hS_row : MeasurableSet S_row :=
      (isBinaryTest_onRowTest d₁ d₂ C_h₁' C_h₂ C_h₄).measurable (measurableSet_singleton 1)
    let b : ℝ := (s₂ : ℝ) / √(d₂ : ℝ) * μ
    have hb_sq : b ^ 2 = μ ^ 2 / r₀ := by
      have hd2p : (0 : ℝ) < d₂ := by positivity
      have hs2p : (0 : ℝ) < s₂ := by positivity
      dsimp [b]; rw [mul_pow, div_pow, Real.sq_sqrt hd2p.le]
      dsimp [d₂]; push_cast; field_simp [hs2p.ne']
    have hr0_528 : 528 * μ ^ 2 ≤ (r₀ : ℝ) := by linarith only [hμ_le_M, hjk_bd, hr₀_ge_k]
    have hb_le : b ^ 2 ≤ 1 / 528 := by
      have hr0_pos : (0 : ℝ) < r₀ := by positivity
      rw [hb_sq, div_le_iff₀ hr0_pos]; linarith only [hr0_528]
    have hb2 : b ^ 2 ≤ 1 / 2 := by linarith only [hb_le]
    have hsmall_b : 2 * (s₁ : ℝ) ^ 2 * b ^ 2 / d₁ ≤ 1 / 200 := by
      have hd1_8 : (8 : ℝ) ≤ d₁ := by exact_mod_cast hd₁_ge8
      have h1' : 18 * b ^ 2 ≤ 18 / 528 := by linarith only [hb_le]
      have h2' : 18 / 528 ≤ (1 / 200 : ℝ) * d₁ := by nlinarith only [hd1_8]
      have hd1_pos : (0 : ℝ) < d₁ := by positivity
      rw [show 2 * (s₁ : ℝ) ^ 2 * b ^ 2 / d₁ = 18 * b ^ 2 / d₁ by dsimp [s₁]; ring,
        div_le_iff₀ hd1_pos]
      linarith only [h1', h2']
    have hmap_mix : (priorMixture 1 s₁ 1 d₁ b).real S_row =
        (priorMixture s₁ s₂ d₁ d₂ μ).real
          {Y | onRowTest d₁ d₂ C_h₁' C_h₂ C_h₄ (rowMeanMat Y) = 1} := by
      rw [← map_rowMeanMat_priorMixture (by omega : 1 ≤ d₂) hs₂_le_d₂ μ,
        map_measureReal_apply (measurable_rowMeanMat d₁ d₂) hS_row]
      rfl
    have hmap_null : (obsLaw (0 : Matrix (Fin 1) (Fin d₁) ℝ)).real S_row =
        (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
          {Y | onRowTest d₁ d₂ C_h₁' C_h₂ C_h₄ (rowMeanMat Y) = 1} := by
      rw [← map_rowMeanMat_obsLaw_zero (by omega : 1 ≤ d₂),
        map_measureReal_apply (measurable_rowMeanMat d₁ d₂) hS_row]
      rfl
    have hnull_le : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
          {Y | onRowTest d₁ d₂ C_h₁' C_h₂ C_h₄ (rowMeanMat Y) = 1} ≤
        (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} :=
      measureReal_mono fun Y ↦ onRowTest_rowMeanMat_imp C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' Y
    have htv := priorMixture_one_row_real_le_obsLaw (by omega : 1 ≤ s₁) hs₁_le_d₁ hb2
      hsmall_b hS_row
    rw [hmap_mix, hmap_null] at htv
    linarith only [htv, hnull_le]
  have hcTr_bd : (priorMixture s₁ s₂ d₁ d₂ μ).real (cTrEvent d₁ d₂ C_h₃) ≤ 1 / 20 := by
    refine priorMixture_real_le_of_forall_mem_p2 hs₁_le_d₁ hs₂_le_d₂ fun S₁ hS₁ S₂ hS₂ ↦ ?_
    exact prob_cTrEvent_le hj20 h4j hm₀_d1 hμ_pos hCh₃
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hL₀_le_log))))
      ((le_max_left _ _).trans hL₀_le_log)
      ((le_max_left _ _).trans ((le_max_right _ _).trans hL₀_le_log))
      (by have hk_r : (k : ℝ) = (2 : ℝ) ^ j := by dsimp [k]; push_cast; rfl
          linarith only [hμ_le_M, hjk_bd, hk_r]) S₁ hS₁ S₂ hS₂
  have hdTr_bd : (priorMixture s₁ s₂ d₁ d₂ μ).real (dTrEvent d₁ d₂ C_h₃') ≤ 1 / 20 := by
    refine priorMixture_real_le_of_forall_mem_p2 hs₁_le_d₁ hs₂_le_d₂ fun S₁ hS₁ S₂ hS₂ ↦ ?_
    exact prob_dTrEvent_le hj20 h4j (by linarith only [hμ_le_M, hm₀132])
      (by have hr_r : (r₀ : ℝ) = (2 : ℝ) ^ (4 * j) := by dsimp [r₀]; push_cast; rfl
          linarith only [hμ_le_M, hjk_bd, hr₀_ge_k, hr_r]) hCh₃'
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hL₀_le_log))))
      ((le_max_left _ _).trans hL₀_le_log) S₁ hS₁ S₂ hS₂
  have hmix_bd : (priorMixture s₁ s₂ d₁ d₂ μ).real {Y | Δ Y = 1} ≤
      2 * (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | Δ Y = 1} + 1 / 5 := by
    let Pπ := priorMixture s₁ s₂ d₁ d₂ μ
    have _ : IsProbabilityMeasure Pπ := isProbabilityMeasure_priorMixture hs₁_le_d₁ hs₂_le_d₂ μ
    let E1 := {Y : Matrix (Fin d₁) (Fin d₂) ℝ |
      onColTest d₁ d₂ C_h₁ C_h₂ C_h₄' (colMeanMat Y) = 1}
    let E2 := {Y : Matrix (Fin d₁) (Fin d₂) ℝ |
      onRowTest d₁ d₂ C_h₁' C_h₂ C_h₄ (rowMeanMat Y) = 1}
    let E3 := cTrEvent d₁ d₂ C_h₃
    let E4 := dTrEvent d₁ d₂ C_h₃'
    have h1 := measureReal_mono (μ := Pπ)
      (deltaStarAda_eq_one_subset C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄')
    have u1 := measureReal_union_le (μ := Pπ) ((E1 ∪ E2) ∪ E3) E4
    have u2 := measureReal_union_le (μ := Pπ) (E1 ∪ E2) E3
    have u3 := measureReal_union_le (μ := Pπ) E1 E2
    linarith only [h1, u1, u2, u3, hcol_bd, hrow_bd, hcTr_bd, hdTr_bd]
  have hrisk := risk_ge_of_priorMixture_le_p2 hs₁_le_d₁ hs₂_le_d₂
    (isBinaryTest_deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') hmix_bd
  exact ⟨s₁, s₂, d₁, d₂, μ, hd₁_ge8, hd₂_ge8, le_rfl, hs₁_le_d₁, hs₂_ge3, hs₂_le_d₂, hμ_pos,
    hshape12, hshape21, hμ_sq, hrisk⟩

/-- For every fixed constant $C' > 0$, literal Proposition 2 with
$s_i^* + \log \log d_j \ge C' \log \log d_i$ fails on `deltaStarAda` at $\eta = 1 / 10$. -/
theorem not_prop_ada_ub_literal_at {C' : ℝ} (hC' : 0 < C') :
    ¬ ∃ C > (0 : ℝ), ∃ C_h₁ > (0 : ℝ), ∃ C_h₁' > (0 : ℝ), ∃ C_h₂ > (0 : ℝ),
      ∃ C_h₃ > (0 : ℝ), ∃ C_h₃' > (0 : ℝ), ∃ C_h₄ > (0 : ℝ), ∃ C_h₄' > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
        8 ≤ d₁ → 8 ≤ d₂ → 3 ≤ s₁ → s₁ ≤ d₁ → 3 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
        C' * Real.log (Real.log d₂) ≤ (s₂ : ℝ) + Real.log (Real.log d₁) →
        C' * Real.log (Real.log d₁) ≤ (s₁ : ℝ) + Real.log (Real.log d₂) →
        C * mainRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 →
        testRisk s₁ s₂ d₁ d₂ μ
          (deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') ≤ 1 / 10 := by
  rintro ⟨C, hC, C_h₁, h1, C_h₁', h1', C_h₂, h2, C_h₃, h3, C_h₃', h3', C_h₄, h4, C_h₄', h4',
    hclaim⟩
  obtain ⟨s₁, s₂, d₁, d₂, μ, hd₁, hd₂, hs₁, hs₁d, hs₂, hs₂d, hμ, hsh12, hsh21, hcond, hrisk⟩ :=
    prop_ada_ub_shape_counterexample C' C C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄'
      hC' hC h1 h1' h2 h3 h3' h4 h4'
  have hle := hclaim hd₁ hd₂ hs₁ hs₁d hs₂ hs₂d hμ hsh12 hsh21 hcond
  linarith only [hrisk, hle]

/-- Direct refutation of the literal quantified statement of Proposition 2 (`\label{prop_ada_ub}`,
lines 450–455 of `arXiv:2605.09569v2`) at $\eta = 1 / 10$ matching the quantifier order of
`prop_ada_ub`. -/
theorem not_prop_ada_ub_literal :
    ¬ (∀ {C' : ℝ}, 0 < C' →
      ∃ C > (0 : ℝ), ∃ C_h₁ > (0 : ℝ), ∃ C_h₁' > (0 : ℝ), ∃ C_h₂ > (0 : ℝ),
        ∃ C_h₃ > (0 : ℝ), ∃ C_h₃' > (0 : ℝ), ∃ C_h₄ > (0 : ℝ), ∃ C_h₄' > (0 : ℝ),
        ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
          8 ≤ d₁ → 8 ≤ d₂ → 3 ≤ s₁ → s₁ ≤ d₁ → 3 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
          C' * Real.log (Real.log d₂) ≤ (s₂ : ℝ) + Real.log (Real.log d₁) →
          C' * Real.log (Real.log d₁) ≤ (s₁ : ℝ) + Real.log (Real.log d₂) →
          C * mainRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 →
          testRisk s₁ s₂ d₁ d₂ μ
            (deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') ≤ 1 / 10) :=
  fun h ↦ not_prop_ada_ub_literal_at zero_lt_one (h zero_lt_one)

/-- Direct refutation of literal Proposition 2 even under existential
quantification of $C' > 0$ inside the shape hypothesis. -/
theorem not_prop_ada_ub_literal_exists_shape :
    ¬ ∃ C > (0 : ℝ), ∃ C_h₁ > (0 : ℝ), ∃ C_h₁' > (0 : ℝ), ∃ C_h₂ > (0 : ℝ),
      ∃ C_h₃ > (0 : ℝ), ∃ C_h₃' > (0 : ℝ), ∃ C_h₄ > (0 : ℝ), ∃ C_h₄' > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
        8 ≤ d₁ → 8 ≤ d₂ → 3 ≤ s₁ → s₁ ≤ d₁ → 3 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
        (∃ C' > (0 : ℝ),
          C' * Real.log (Real.log d₂) ≤ (s₂ : ℝ) + Real.log (Real.log d₁) ∧
          C' * Real.log (Real.log d₁) ≤ (s₁ : ℝ) + Real.log (Real.log d₂)) →
        C * mainRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 →
        testRisk s₁ s₂ d₁ d₂ μ
          (deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') ≤ 1 / 10 := by
  rintro ⟨C, hC, C_h₁, h1, C_h₁', h1', C_h₂, h2, C_h₃, h3, C_h₃', h3', C_h₄, h4, C_h₄', h4',
    hclaim⟩
  exact not_prop_ada_ub_literal_at zero_lt_one
    ⟨C, hC, C_h₁, h1, C_h₁', h1', C_h₂, h2, C_h₃, h3, C_h₃', h3', C_h₄, h4, C_h₄', h4',
      fun hd₁ hd₂ hs₁ hs₁d hs₂ hs₂d hμ hsh12 hsh21 hcond ↦
        hclaim hd₁ hd₂ hs₁ hs₁d hs₂ hs₂d hμ ⟨1, zero_lt_one, hsh12, hsh21⟩ hcond⟩

end Prop2Counterexample

end Papers.arxiv_2605_09569
