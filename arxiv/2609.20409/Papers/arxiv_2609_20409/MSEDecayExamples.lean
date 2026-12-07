module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djamel Rassem Lamouri, Dorian Baudry,
   Nicolas Gast, "The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
   Step-Sizes", arXiv:2609.20409 (v1), https://arxiv.org/abs/2609.20409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20409.MSE
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# MSE Timescale-Separation Corollary, Exponential MSE Sums, and Deterministic Ratio Example

This module formalizes three complements to Theorem 1 (`Papers.arxiv_2609_20409.thm_mse`) from
Djamel Rassem Lamouri, Dorian Baudry, and Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale
Stochastic Approximation under Constant Step-Sizes"* (`arXiv:2609.20409v1`):

- **Timescale-separation MSE corollary (Eq. (6), `Sections/mse.tex:86`)**:
  `Papers.arxiv_2609_20409.mseXInf_le_of_timescale_sep`,
  `Papers.arxiv_2609_20409.mseYInf_le_of_timescale_sep`, and
  `Papers.arxiv_2609_20409.corollary_mse_timescale_sep`, showing that for `0 < β ≤ α^{3/2}` and
  `0 < α < α₀`, the asymptotic `limsup` fast and slow MSEs scale as `O(α)`.
- **Exponential sum cancellation helpers and Lemma 8**:
  `Papers.arxiv_2609_20409.sum_range_succ_exp_neg_le`,
  `Papers.arxiv_2609_20409.one_sub_pow_le_exp_neg_mul`,
  `Papers.arxiv_2609_20409.real_mul_exp_neg_le`,
  `Papers.arxiv_2609_20409.exp_decay_mul_sum_cancel`,
  `Papers.arxiv_2609_20409.exp_decay_mul_linear_sum_cancel`,
  `Papers.arxiv_2609_20409.mseDecayU`, `Papers.arxiv_2609_20409.mseDecayW`,
  `Papers.arxiv_2609_20409.tendsto_mseDecayU`, `Papers.arxiv_2609_20409.tendsto_mseDecayW`,
  `Papers.arxiv_2609_20409.mseDecayU_le_exp`, `Papers.arxiv_2609_20409.mseDecayW_le_exp`, and
  `Papers.arxiv_2609_20409.lemma_exp_sum_mse`.
- **Deterministic `\Omega(\beta^2 / \alpha^2)` illustration (`illustrations.tex:93-112`)**:
  `Papers.arxiv_2609_20409.ratioExampleF`, `Papers.arxiv_2609_20409.ratioExampleG`,
  `Papers.arxiv_2609_20409.ratioExampleX`, `Papers.arxiv_2609_20409.ratioExampleY`,
  `Papers.arxiv_2609_20409.ratioExample_isTTSARecursion`,
  `Papers.arxiv_2609_20409.ratioExample_assumptionA2`,
  `Papers.arxiv_2609_20409.ratioExample_assumptionA3`, and
  `Papers.arxiv_2609_20409.example_mse_ratio_limit`.

## Source correspondence

- Section 4 (`Sections/mse.tex:85-93`, Eq. (6)):
  `mseXInf_le_of_timescale_sep`, `mseYInf_le_of_timescale_sep`, `corollary_mse_timescale_sep`.
- Appendix E (`Sections/Appendix_Sections/lemmas.tex:784-850`):
  `mseDecayU`, `mseDecayW`, `tendsto_mseDecayU`, `tendsto_mseDecayW`, `lemma_exp_sum_mse`.
- Appendix F.2 (`Sections/Appendix_Sections/illustrations.tex:93-112`):
  `ratioExampleF`, `ratioExampleG`, `ratioExampleX`, `ratioExampleY`,
  `ratioExample_isTTSARecursion`, `ratioExample_assumptionA2`, `ratioExample_assumptionA3`,
  `example_mse_ratio_limit`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2609_20409

/-! ### 1. Timescale-Separation Corollary (Eq. (6), `Sections/mse.tex:86`) -/

section TimescaleSepCorollary

private lemma timescale_sep_ratio_bounds {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβα : β ≤ α ^ (3 / 2 : ℝ)) :
    β ≤ α ∧ β ^ 2 / α ^ 2 ≤ α := by
  have hrpow : α ^ (3 / 2 : ℝ) ≤ α := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hsq : β ^ 2 ≤ α ^ 3 := by
    calc β ^ 2
        ≤ (α ^ (3 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hβ0 hβα 2
      _ = (α ^ (3 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = α ^ ((3 / 2 : ℝ) * 2) := (Real.rpow_mul hα0.le (3 / 2) 2).symm
      _ = α ^ (3 : ℝ) := by norm_num
      _ = α ^ (3 : ℕ) := Real.rpow_natCast α 3
  refine ⟨hβα.trans hrpow, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hα0)]
  linarith [hsq, show α * α ^ 2 = α ^ 3 by ring]

private lemma inv_one_sub_le_two_of_lt_half {r : ℝ} (hr : r < 1 / 2) :
    1 / (1 - r) ≤ 2 := by
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Explicit `O(α)` bound on the fast steady-state error `mseXInf` under timescale separation
`0 < α < min (1 / (2 * μ_f)) 1` and `0 ≤ β ≤ α ^ (3 / 2 : ℝ)`. -/
theorem mseXInf_le_of_timescale_sep {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ]
    [DecidableEq Ξ]
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    {L_K L_f μ_f α β : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hμf : 0 < μ_f)
    (hα0 : 0 < α) (hαf : α < 1 / (2 * μ_f)) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβα : β ≤ α ^ (3 / 2 : ℝ)) :
    mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β ≤
      (2 * mseConstB1 f g K 𝒳 𝒴 L_f + mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f +
        mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f + mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f) * α := by
  obtain ⟨hβ_le, hratio⟩ := timescale_sep_ratio_bounds hα0 hα1 hβ0 hβα
  have hαμ : α * μ_f < 1 / 2 := by
    have h1 := (lt_div_iff₀ (mul_pos two_pos hμf)).mp hαf
    linarith
  have hinv : 1 / (1 - α * μ_f) ≤ 2 := inv_one_sub_le_two_of_lt_half hαμ
  have hB1 := mseConstB1_nonneg f g K 𝒳 𝒴 L_f
  have hB3 := mseConstB3_nonneg f g K 𝒳 𝒴 hLK hLf hμf
  have hB4 := mseConstB4_nonneg f g K 𝒳 𝒴 L_K L_f μ_f
  have hterm1 : mseConstB1 f g K 𝒳 𝒴 L_f / (1 - α * μ_f) ≤
      2 * mseConstB1 f g K 𝒳 𝒴 L_f := by
    rw [div_eq_mul_one_div]
    calc mseConstB1 f g K 𝒳 𝒴 L_f * (1 / (1 - α * μ_f))
        ≤ mseConstB1 f g K 𝒳 𝒴 L_f * 2 := mul_le_mul_of_nonneg_left hinv hB1
      _ = 2 * mseConstB1 f g K 𝒳 𝒴 L_f := by ring
  have hterm3 : β * mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f ≤
      mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f * α := by
    calc β * mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f
        ≤ α * mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f := mul_le_mul_of_nonneg_right hβ_le hB3
      _ = mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f * α := by ring
  have hterm4 : (β ^ 2 / α ^ 2) * mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f ≤
      mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f * α := by
    calc (β ^ 2 / α ^ 2) * mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f
        ≤ α * mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f := mul_le_mul_of_nonneg_right hratio hB4
      _ = mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f * α := by ring
  rw [mseXInf_def]
  have h1 : α * (mseConstB1 f g K 𝒳 𝒴 L_f / (1 - α * μ_f) +
      mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f) ≤
      α * (2 * mseConstB1 f g K 𝒳 𝒴 L_f + mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f) :=
    mul_le_mul_of_nonneg_left (add_le_add hterm1 le_rfl) hα0.le
  linarith

/-- Explicit `O(α)` bound on the slow steady-state error `mseYInf` under timescale separation
`0 < α < min (1 / (2 * μ_f)) (min (1 / (2 * μ_g)) 1)` and `0 ≤ β ≤ α ^ (3 / 2 : ℝ)`. -/
theorem mseYInf_le_of_timescale_sep {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ]
    [DecidableEq Ξ]
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    {L_K L_f μ_f L_g μ_g α β : ℝ}
    (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (hμf : 0 < μ_f) (hLg : 0 ≤ L_g) (hμg : 0 < μ_g)
    (hα0 : 0 < α) (hα : α < min (1 / (2 * μ_f)) (min (1 / (2 * μ_g)) 1))
    (hβ0 : 0 ≤ β) (hβα : β ≤ α ^ (3 / 2 : ℝ)) :
    mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β ≤
      (mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g *
          (2 * mseConstB1 f g K 𝒳 𝒴 L_f + mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f +
            mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f + mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f) +
        2 * mseConstD3 f g K 𝒳 𝒴 L_f + mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g +
        mseConstD5 f g K 𝒳 𝒴 L_K L_f L_g μ_g) * α := by
  have hαf : α < 1 / (2 * μ_f) := lt_of_lt_of_le hα (min_le_left _ _)
  have hαg : α < 1 / (2 * μ_g) :=
    lt_of_lt_of_le hα ((min_le_right _ _).trans (min_le_left _ _))
  have hα1 : α < 1 := lt_of_lt_of_le hα ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hβ_le, _⟩ := timescale_sep_ratio_bounds hα0 hα1 hβ0 hβα
  have hβμ : β * μ_g < 1 / 2 := by
    have h1 : α * μ_g < 1 / 2 := by
      have h := (lt_div_iff₀ (mul_pos two_pos hμg)).mp hαg
      linarith
    exact (mul_le_mul_of_nonneg_right hβ_le hμg.le).trans_lt h1
  have hinv : 1 / (1 - β * μ_g) ≤ 2 := inv_one_sub_le_two_of_lt_half hβμ
  have hD2 := mseConstD2_nonneg K 𝒳 𝒴 g L_K L_g μ_g
  have hD3 := mseConstD3_nonneg f g K 𝒳 𝒴 L_f
  have hD4 := mseConstD4_nonneg f g K 𝒳 𝒴 L_f hLK hLg hμg
  have hEx := mseXInf_le_of_timescale_sep f g K 𝒳 𝒴 hLK hLf hμf hα0 hαf hα1 hβ0 hβα
  have hterm1 : mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g * mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β ≤
      mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g *
        ((2 * mseConstB1 f g K 𝒳 𝒴 L_f + mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f +
          mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f + mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f) * α) :=
    mul_le_mul_of_nonneg_left hEx hD2
  have hD3_term : mseConstD3 f g K 𝒳 𝒴 L_f / (1 - β * μ_g) +
      mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g ≤
      2 * mseConstD3 f g K 𝒳 𝒴 L_f + mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g := by
    have h1 : mseConstD3 f g K 𝒳 𝒴 L_f / (1 - β * μ_g) ≤ 2 * mseConstD3 f g K 𝒳 𝒴 L_f := by
      rw [div_eq_mul_one_div]
      calc mseConstD3 f g K 𝒳 𝒴 L_f * (1 / (1 - β * μ_g))
          ≤ mseConstD3 f g K 𝒳 𝒴 L_f * 2 := mul_le_mul_of_nonneg_left hinv hD3
        _ = 2 * mseConstD3 f g K 𝒳 𝒴 L_f := by ring
    linarith
  have hterm2 : β * (mseConstD3 f g K 𝒳 𝒴 L_f / (1 - β * μ_g) +
      mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g) ≤
      α * (2 * mseConstD3 f g K 𝒳 𝒴 L_f + mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g) := by
    calc β * (mseConstD3 f g K 𝒳 𝒴 L_f / (1 - β * μ_g) + mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g)
        ≤ β * (2 * mseConstD3 f g K 𝒳 𝒴 L_f + mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g) :=
          mul_le_mul_of_nonneg_left hD3_term hβ0
      _ ≤ α * (2 * mseConstD3 f g K 𝒳 𝒴 L_f + mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g) :=
          mul_le_mul_of_nonneg_right hβ_le (by positivity)
  rw [mseYInf_def]
  linarith

private lemma limsup_le_of_le_tendsto {u v : ℕ → ℝ} {L : ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (huv : ∀ k, u k ≤ v k) (hv : Tendsto v atTop (nhds L)) :
    Filter.limsup u atTop ≤ L := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop u :=
    Filter.IsCoboundedUnder.of_frequently_ge (a := 0) (Filter.Eventually.of_forall hu_nn).frequently
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall huv) hcob
    hv.isBoundedUnder_le).trans_eq hv.limsup_eq

private lemma tendsto_nat_mul_one_sub_pow_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 - r) ^ k) atTop (nhds 0) := by
  simpa using tendsto_self_mul_const_pow_of_abs_lt_one (r := 1 - r)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)

section CorollaryBody

universe uΩ

/-- **Corollary 1** (Eq. (6), `Sections/mse.tex:86`): under assumptions `A.1`--`A.4`, there exist
universal constants `C > 0` and `α₀ > 0` (depending only on the problem data `f, g, K, 𝒳, 𝒴` and
Lipschitz/monotonicity parameters) such that for all `0 < α < α₀` and `0 < β ≤ α^{3/2}`, both
asymptotic fast and slow MSE `limsup`s are bounded by `C * α`. -/
theorem corollary_mse_timescale_sep
    {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ] [DecidableEq Ξ]
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (hK : ∀ x' y', (K x' y').IsUnichain)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (yStar : EuclideanSpace ℝ ι_y)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f μ_f L_g μ_g : ℝ)
    (hLK : 0 ≤ L_K) (_h𝒳 : IsCompact 𝒳) (_h𝒴 : IsCompact 𝒴)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g) :
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
        (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
        (ξ : ℕ → Ω → Ξ),
        (∀ k, Measurable (x k)) → (∀ k, Measurable (y k)) → (∀ k, Measurable (ξ k)) →
        AssumptionA1 μ 𝒳 𝒴 x y → AssumptionA2 μ x y ξ K L_K →
        ∀ {α β : ℝ}, 0 < α → α < α₀ → 0 < β → β ≤ α ^ (3 / 2 : ℝ) →
          IsTTSARecursion f g α β x y ξ →
          Filter.limsup (fun k ↦ mseX μ h x y k) Filter.atTop ≤ C * α ∧
          Filter.limsup (fun k ↦ mseY μ yStar y k) Filter.atTop ≤ C * α := by
  have hLf : 0 ≤ L_f := hA3.1
  have hμf : 0 < μ_f := hA3.2.1
  have hLg : 0 ≤ L_g := hA4.1
  have hμg : 0 < μ_g := hA4.2.1
  let Cx := 2 * mseConstB1 f g K 𝒳 𝒴 L_f + mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f +
    mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f + mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f
  let Cy := mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g * Cx + 2 * mseConstD3 f g K 𝒳 𝒴 L_f +
    mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g + mseConstD5 f g K 𝒳 𝒴 L_K L_f L_g μ_g
  let C := max 1 (max Cx Cy)
  let α₀ := min (1 / (2 * μ_f)) (min (1 / (2 * μ_g)) 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hα₀ : 0 < α₀ := lt_min (one_div_pos.mpr (mul_pos two_pos hμf))
    (lt_min (one_div_pos.mpr (mul_pos two_pos hμg)) zero_lt_one)
  refine ⟨C, α₀, hC, hα₀, fun {Ω} _ μ _ _ _ x y ξ hx hy hξ hA1 hA2 {α β} hα0 hα hβ0 hβα hRec ↦
    ?_⟩
  have hαf : α < 1 / (2 * μ_f) := lt_of_lt_of_le hα (min_le_left _ _)
  have hαg : α < 1 / (2 * μ_g) :=
    lt_of_lt_of_le hα ((min_le_right _ _).trans (min_le_left _ _))
  have hα1 : α < 1 := lt_of_lt_of_le hα ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hβ_le, _⟩ := timescale_sep_ratio_bounds hα0 hα1 hβ0.le hβα
  have hαμ : α * μ_f < 1 := by
    have h1 := (lt_div_iff₀ (mul_pos two_pos hμf)).mp hαf
    linarith
  have hβμ : β * μ_g < 1 := by
    have h1 : α * μ_g < 1 / 2 := by
      have h := (lt_div_iff₀ (mul_pos two_pos hμg)).mp hαg
      linarith
    exact (mul_le_mul_of_nonneg_right hβ_le hμg.le).trans_lt (by linarith)
  have hCx_le : mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β ≤ C * α := by
    have h1 := mseXInf_le_of_timescale_sep f g K 𝒳 𝒴 hLK hLf hμf hα0 hαf hα1 hβ0.le hβα
    have h2 : Cx ≤ C := (le_max_left Cx Cy).trans (le_max_right 1 _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hα0.le)
  have hCy_le : mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β ≤ C * α := by
    have h1 := mseYInf_le_of_timescale_sep f g K 𝒳 𝒴 hLK hLf hμf hLg hμg hα0 hα hβ0.le hβα
    have h2 : Cy ≤ C := (le_max_right Cx Cy).trans (le_max_right 1 _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hα0.le)
  have hg_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ g a b ξ') fun a b c d ↦ hA4.2.2.1 a b c d ξ'
  refine ⟨?_, ?_⟩
  · have htend_pow : Tendsto (fun k : ℕ ↦ (1 - α * μ_f) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hαμ.le)
        (sub_lt_self 1 (mul_pos hα0 hμf))
    have htend : Tendsto
        (fun k : ℕ ↦ (1 - α * μ_f) ^ k * mseX μ h x y 0 + mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β)
        atTop (nhds (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β)) := by
      simpa using (htend_pow.mul_const (mseX μ h x y 0)).add_const _
    exact (limsup_le_of_le_tendsto (mseX_nonneg μ h x y)
      (fun k ↦ thm_mse_fast hx hy hξ hA1 hA2 hA3 hg_cont hRec hα0 hβ0.le hβ_le hαμ k)
      htend).trans hCx_le
  · have htend_pow : Tendsto (fun k : ℕ ↦ (1 - β * μ_g) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hβμ.le)
        (sub_lt_self 1 (mul_pos hβ0 hμg))
    have hm_pos : 0 < min (α * μ_f) (β * μ_g) := lt_min (mul_pos hα0 hμf) (mul_pos hβ0 hμg)
    have hm_lt : min (α * μ_f) (β * μ_g) < 1 := lt_of_le_of_lt (min_le_left _ _) hαμ
    have htend_lin :
        Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ k) atTop (nhds 0) :=
      tendsto_nat_mul_one_sub_pow_zero hm_pos hm_lt
    let cD := mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g * β
    have htend_cD : Tendsto (fun k : ℕ ↦
        cD * (k : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ k * mseX μ h x y 0) atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ ↦
          (cD * ((k : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ k)) * mseX μ h x y 0)
          atTop (nhds 0) := by
        simpa using (htend_lin.const_mul cD).mul_const (mseX μ h x y 0)
      exact h0.congr fun k ↦ by ring
    have htend : Tendsto
        (fun k : ℕ ↦ (1 - β * μ_g) ^ k * mseY μ yStar y 0 +
          cD * (k : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ k * mseX μ h x y 0 +
          mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β)
        atTop (nhds (mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β)) := by
      simpa using ((htend_pow.mul_const (mseY μ yStar y 0)).add htend_cD).add_const _
    exact (limsup_le_of_le_tendsto (mseY_nonneg μ yStar y)
      (fun k ↦ thm_mse_slow hx hy hξ hA1 hA2 hA3 hA4 hRec hα0 hβ0.le hβ_le hαμ hβμ k)
      htend).trans hCy_le

end CorollaryBody

end TimescaleSepCorollary

/-! ### 2. Exponential Sum Cancellation Helpers and Lemma 8 (`lemmas.tex:784-850`) -/

section ExpSumHelpers

/-- Geometric series bound for exponential decay weights:
`∑_{s=0}^k exp (-u s) ≤ 1 + 1 / u` for `u > 0`. -/
theorem sum_range_succ_exp_neg_le {u : ℝ} (hu : 0 < u) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), Real.exp (-u * (s : ℝ)) ≤ 1 + 1 / u := by
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have h1sub_pos : 0 < 1 - Real.exp (-u) := sub_pos.mpr hexp_lt
  have hgeom : ∑ s ∈ Finset.range (k + 1), Real.exp (-u * (s : ℝ)) =
      (1 - Real.exp (-u) ^ (k + 1)) / (1 - Real.exp (-u)) := by
    have hrew : ∀ s : ℕ, Real.exp (-u * (s : ℝ)) = (Real.exp (-u)) ^ s := fun s ↦ by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hrew]
    rw [geom_sum_eq hexp_lt.ne]
    field_simp [h1sub_pos.ne', sub_ne_zero.mpr hexp_lt.ne]
    ring
  have hle_inv : ∑ s ∈ Finset.range (k + 1), Real.exp (-u * (s : ℝ)) ≤ 1 / (1 - Real.exp (-u)) := by
    rw [hgeom]
    exact div_le_div_of_nonneg_right
      (sub_le_self 1 (pow_nonneg (Real.exp_pos (-u)).le (k + 1))) h1sub_pos.le
  have hinv_le : 1 / (1 - Real.exp (-u)) ≤ 1 + 1 / u := by
    rw [div_le_iff₀ h1sub_pos]
    have hadd := Real.add_one_le_exp u
    have hexp_neg : Real.exp (-u) ≤ 1 / (u + 1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) hadd
    have hsub : u / (u + 1) ≤ 1 - Real.exp (-u) := by
      have h1 : u / (u + 1) = 1 - 1 / (u + 1) := by
        field_simp [(by linarith : u + 1 ≠ 0)]; ring
      linarith
    have hprod : 1 = (1 + 1 / u) * (u / (u + 1)) := by
      field_simp [hu.ne', (by linarith : u + 1 ≠ 0)]
    conv_lhs => rw [hprod]
    exact mul_le_mul_of_nonneg_left hsub (by positivity)
  exact hle_inv.trans hinv_le

/-- Elementary exponential bound `(1 - r) ^ s ≤ exp (-r * s)` for `0 ≤ r ≤ 1`. -/
theorem one_sub_pow_le_exp_neg_mul {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℕ) :
    (1 - r) ^ s ≤ Real.exp (-r * (s : ℝ)) := by
  have h1 : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
  calc (1 - r) ^ s
      ≤ (Real.exp (-r)) ^ s := pow_le_pow_left₀ (sub_nonneg.mpr hr1) h1 s
    _ = Real.exp (-r * (s : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Uniform peak bound `t * exp (-κ * t) ≤ (κ * exp 1)⁻¹` for `κ > 0` and `t ≥ 0`. -/
theorem real_mul_exp_neg_le {κ t : ℝ} (hκ : 0 < κ) (_ht : 0 ≤ t) :
    t * Real.exp (-κ * t) ≤ (κ * Real.exp 1)⁻¹ := by
  have hadd : κ * t ≤ Real.exp (κ * t - 1) := by linarith [Real.add_one_le_exp (κ * t - 1)]
  have hexp : Real.exp (κ * t - 1) = Real.exp (κ * t) * (Real.exp 1)⁻¹ := by
    rw [Real.exp_sub, div_eq_mul_inv]
  have hmul : κ * (t * Real.exp (-κ * t)) ≤ (Real.exp 1)⁻¹ := by
    calc κ * (t * Real.exp (-κ * t))
        = (κ * t) * Real.exp (-κ * t) := by ring
      _ ≤ (Real.exp (κ * t) * (Real.exp 1)⁻¹) * Real.exp (-κ * t) :=
          mul_le_mul_of_nonneg_right (hexp ▸ hadd) (Real.exp_pos _).le
      _ = (Real.exp (κ * t) * Real.exp (-κ * t)) * (Real.exp 1)⁻¹ := by ring
      _ = (Real.exp 1)⁻¹ := by
          rw [← Real.exp_add, show κ * t + -κ * t = 0 by ring, Real.exp_zero, one_mul]
  calc t * Real.exp (-κ * t)
      ≤ (Real.exp 1)⁻¹ / κ := (le_div_iff₀' hκ).mpr hmul
    _ = (κ * Real.exp 1)⁻¹ := by rw [div_eq_mul_inv, mul_comm, mul_inv]

private lemma exp_decay_sum_exp_cancel {a c δ : ℝ} (ha : 0 < a)
    (hδa : 2 * δ ≤ a) (hδc : δ ≤ c) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1),
        Real.exp (-a * ((k - s : ℕ) : ℝ)) * Real.exp (-c * (s : ℝ)) ≤
      (1 + 2 / a) * Real.exp (-δ * (k : ℝ)) := by
  have hterm : ∀ s ∈ Finset.range (k + 1),
      Real.exp (-a * ((k - s : ℕ) : ℝ)) * Real.exp (-c * (s : ℝ)) ≤
        Real.exp (-δ * (k : ℝ)) * Real.exp (-(a / 2) * ((k - s : ℕ) : ℝ)) := by
    intro s hs
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h1 : -a * ((k - s : ℕ) : ℝ) ≤ -(a / 2) * ((k - s : ℕ) : ℝ) + -δ * ((k - s : ℕ) : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ ((k - s : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : -c * (s : ℝ) ≤ -δ * (s : ℝ) := by
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hexp_a : Real.exp (-a * ((k - s : ℕ) : ℝ)) ≤
        Real.exp (-(a / 2) * ((k - s : ℕ) : ℝ)) * Real.exp (-δ * ((k - s : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h1
    have hexp_c : Real.exp (-c * (s : ℝ)) ≤ Real.exp (-δ * (s : ℝ)) :=
      Real.exp_le_exp.mpr h2
    have hcomb : Real.exp (-δ * ((k - s : ℕ) : ℝ)) * Real.exp (-δ * (s : ℝ)) =
        Real.exp (-δ * (k : ℝ)) := by
      rw [← Real.exp_add, Nat.cast_sub hsk]; congr 1; ring
    calc Real.exp (-a * ((k - s : ℕ) : ℝ)) * Real.exp (-c * (s : ℝ))
        ≤ (Real.exp (-(a / 2) * ((k - s : ℕ) : ℝ)) * Real.exp (-δ * ((k - s : ℕ) : ℝ))) *
            Real.exp (-δ * (s : ℝ)) :=
          mul_le_mul hexp_a hexp_c (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
            (Real.exp_pos _).le)
      _ = Real.exp (-δ * (k : ℝ)) * Real.exp (-(a / 2) * ((k - s : ℕ) : ℝ)) := by
          rw [mul_assoc, hcomb, mul_comm]
  calc ∑ s ∈ Finset.range (k + 1),
          Real.exp (-a * ((k - s : ℕ) : ℝ)) * Real.exp (-c * (s : ℝ))
      ≤ ∑ s ∈ Finset.range (k + 1),
          Real.exp (-δ * (k : ℝ)) * Real.exp (-(a / 2) * ((k - s : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-δ * (k : ℝ)) *
          ∑ s ∈ Finset.range (k + 1), Real.exp (-(a / 2) * ((k - s : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = Real.exp (-δ * (k : ℝ)) *
          ∑ s ∈ Finset.range (k + 1), Real.exp (-(a / 2) * (s : ℝ)) := by
        congr 1; exact Finset.sum_range_reflect (fun s ↦ Real.exp (-(a / 2) * (s : ℝ))) (k + 1)
    _ ≤ Real.exp (-δ * (k : ℝ)) * (1 + 1 / (a / 2)) :=
        mul_le_mul_of_nonneg_left (sum_range_succ_exp_neg_le (half_pos ha) k) (Real.exp_pos _).le
    _ = (1 + 2 / a) * Real.exp (-δ * (k : ℝ)) := by ring

/-- Convolution cancellation for geometric decay against exponential weights:
`∑_{s=0}^k exp (-a (k - s)) (1 - b)^s ≤ (1 + 2 / a) exp (-δ k)` whenever `2 δ ≤ a, b`. -/
theorem exp_decay_mul_sum_cancel {a b δ : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (_hδ0 : 0 ≤ δ) (hδa : 2 * δ ≤ a) (hδb : 2 * δ ≤ b) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), Real.exp (-a * ((k - s : ℕ) : ℝ)) * (1 - b) ^ s ≤
      (1 + 2 / a) * Real.exp (-δ * (k : ℝ)) := by
  calc ∑ s ∈ Finset.range (k + 1), Real.exp (-a * ((k - s : ℕ) : ℝ)) * (1 - b) ^ s
      ≤ ∑ s ∈ Finset.range (k + 1),
          Real.exp (-a * ((k - s : ℕ) : ℝ)) * Real.exp (-b * (s : ℝ)) :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (one_sub_pow_le_exp_neg_mul hb0.le hb1 s) (Real.exp_pos _).le
    _ ≤ (1 + 2 / a) * Real.exp (-δ * (k : ℝ)) :=
        exp_decay_sum_exp_cancel ha hδa (by linarith) k

/-- Convolution cancellation for linear-geometric decay against exponential weights:
`∑_{s=0}^k exp (-a (k - s)) s (1 - b)^s ≤ (2 δ e)⁻¹ (1 + 2 / a) exp (-δ k)` whenever
`2 δ ≤ a` and `4 δ ≤ b`. -/
theorem exp_decay_mul_linear_sum_cancel {a b δ : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hδ0 : 0 < δ) (hδa : 2 * δ ≤ a) (hδb : 4 * δ ≤ b) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1),
        Real.exp (-a * ((k - s : ℕ) : ℝ)) * ((s : ℝ) * (1 - b) ^ s) ≤
      (2 * δ * Real.exp 1)⁻¹ * (1 + 2 / a) * Real.exp (-δ * (k : ℝ)) := by
  let M := (2 * δ * Real.exp 1)⁻¹
  have hterm : ∀ s ∈ Finset.range (k + 1),
      Real.exp (-a * ((k - s : ℕ) : ℝ)) * ((s : ℝ) * (1 - b) ^ s) ≤
        M * (Real.exp (-a * ((k - s : ℕ) : ℝ)) * Real.exp (-(2 * δ) * (s : ℝ))) := by
    intro s _
    have hpow : (1 - b) ^ s ≤ Real.exp (-b * (s : ℝ)) := one_sub_pow_le_exp_neg_mul hb0.le hb1 s
    have hsplit : Real.exp (-b * (s : ℝ)) ≤
        Real.exp (-(2 * δ) * (s : ℝ)) * Real.exp (-(2 * δ) * (s : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s; nlinarith)
    have hpeak : (s : ℝ) * Real.exp (-(2 * δ) * (s : ℝ)) ≤ M :=
      real_mul_exp_neg_le (mul_pos two_pos hδ0) (Nat.cast_nonneg s)
    have hlin : (s : ℝ) * (1 - b) ^ s ≤ M * Real.exp (-(2 * δ) * (s : ℝ)) := by
      calc (s : ℝ) * (1 - b) ^ s
          ≤ (s : ℝ) * (Real.exp (-(2 * δ) * (s : ℝ)) * Real.exp (-(2 * δ) * (s : ℝ))) :=
            mul_le_mul_of_nonneg_left (hpow.trans hsplit) (Nat.cast_nonneg s)
        _ = ((s : ℝ) * Real.exp (-(2 * δ) * (s : ℝ))) * Real.exp (-(2 * δ) * (s : ℝ)) := by ring
        _ ≤ M * Real.exp (-(2 * δ) * (s : ℝ)) :=
            mul_le_mul_of_nonneg_right hpeak (Real.exp_pos _).le
    calc Real.exp (-a * ((k - s : ℕ) : ℝ)) * ((s : ℝ) * (1 - b) ^ s)
        ≤ Real.exp (-a * ((k - s : ℕ) : ℝ)) * (M * Real.exp (-(2 * δ) * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
      _ = M * (Real.exp (-a * ((k - s : ℕ) : ℝ)) * Real.exp (-(2 * δ) * (s : ℝ))) := by ring
  calc ∑ s ∈ Finset.range (k + 1),
          Real.exp (-a * ((k - s : ℕ) : ℝ)) * ((s : ℝ) * (1 - b) ^ s)
      ≤ ∑ s ∈ Finset.range (k + 1),
          M * (Real.exp (-a * ((k - s : ℕ) : ℝ)) * Real.exp (-(2 * δ) * (s : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = M * ∑ s ∈ Finset.range (k + 1),
          Real.exp (-a * ((k - s : ℕ) : ℝ)) * Real.exp (-(2 * δ) * (s : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ M * ((1 + 2 / a) * Real.exp (-δ * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (exp_decay_sum_exp_cancel ha hδa (by linarith) k)
          (by dsimp only [M]; positivity)
    _ = (2 * δ * Real.exp 1)⁻¹ * (1 + 2 / a) * Real.exp (-δ * (k : ℝ)) := by ring

end ExpSumHelpers

section LemmaExpSumMSE

/-- Transient fast-MSE decay sequence `u_k^{q, γ}` from Lemma 8. -/
def mseDecayU {ι_x ι_y Ω : Type*} [Fintype ι_x] [MeasurableSpace Ω]
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (μ : Measure Ω)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (α μ_f q γ : ℝ) (k : ℕ) : ℝ :=
  mseX μ h x y 0 * Real.exp (-(k : ℝ) * q * γ) *
    ∑ s ∈ Finset.range (k + 1), (Real.exp (q * γ) * (1 - α * μ_f)) ^ s

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseDecayU`. -/
theorem mseDecayU_def {ι_x ι_y Ω : Type*} [Fintype ι_x] [MeasurableSpace Ω]
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (μ : Measure Ω)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (α μ_f q γ : ℝ) (k : ℕ) :
    mseDecayU h μ x y α μ_f q γ k =
      mseX μ h x y 0 * Real.exp (-(k : ℝ) * q * γ) *
        ∑ s ∈ Finset.range (k + 1), (Real.exp (q * γ) * (1 - α * μ_f)) ^ s := by rfl

/-- Convolution-sum form of `mseDecayU`. -/
theorem mseDecayU_eq_sum {ι_x ι_y Ω : Type*} [Fintype ι_x] [MeasurableSpace Ω]
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (μ : Measure Ω)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (α μ_f q γ : ℝ) (k : ℕ) :
    mseDecayU h μ x y α μ_f q γ k =
      mseX μ h x y 0 * ∑ s ∈ Finset.range (k + 1),
        Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * (1 - α * μ_f) ^ s := by
  rw [mseDecayU_def, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add, Nat.cast_sub hsk,
    show -(k : ℝ) * q * γ + (s : ℝ) * (q * γ) = -q * γ * ((k : ℝ) - (s : ℝ)) by ring]

/-- `mseDecayU` is nonnegative whenever `α * μ_f ≤ 1`. -/
theorem mseDecayU_nonneg {ι_x ι_y Ω : Type*} [Fintype ι_x] [MeasurableSpace Ω]
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (μ : Measure Ω)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    {α μ_f : ℝ} (hαμ1 : α * μ_f ≤ 1) (q γ : ℝ) (k : ℕ) :
    0 ≤ mseDecayU h μ x y α μ_f q γ k := by
  rw [mseDecayU_eq_sum]
  exact mul_nonneg (mseX_nonneg μ h x y 0)
    (Finset.sum_nonneg fun s _ ↦ mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (sub_nonneg.mpr hαμ1) s))

/-- Transient slow-MSE decay sequence `w_k^{q, γ}` from Lemma 8. -/
def mseDecayW {ι_x ι_y Ω : Type*} [Fintype ι_x] [Fintype ι_y] [MeasurableSpace Ω]
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (μ : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (D_1 α μ_f β μ_g q γ : ℝ) (k : ℕ) : ℝ :=
  (∑ s ∈ Finset.range (k + 1),
      Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * (1 - β * μ_g) ^ s) *
    mseY μ yStar y 0 +
  (∑ s ∈ Finset.range (k + 1),
      Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) *
        (D_1 * β * (s : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ s)) *
    mseX μ h x y 0

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseDecayW`. -/
theorem mseDecayW_def {ι_x ι_y Ω : Type*} [Fintype ι_x] [Fintype ι_y] [MeasurableSpace Ω]
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (μ : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (D_1 α μ_f β μ_g q γ : ℝ) (k : ℕ) :
    mseDecayW h yStar μ x y D_1 α μ_f β μ_g q γ k =
      (∑ s ∈ Finset.range (k + 1),
          Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * (1 - β * μ_g) ^ s) *
        mseY μ yStar y 0 +
      (∑ s ∈ Finset.range (k + 1),
          Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) *
            (D_1 * β * (s : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ s)) *
        mseX μ h x y 0 := by rfl

/-- `mseDecayW` is nonnegative whenever `0 ≤ D_1`, `0 ≤ β`, `α * μ_f ≤ 1`, and `β * μ_g ≤ 1`. -/
theorem mseDecayW_nonneg {ι_x ι_y Ω : Type*} [Fintype ι_x] [Fintype ι_y] [MeasurableSpace Ω]
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (μ : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    {D_1 α μ_f β μ_g : ℝ} (hD1 : 0 ≤ D_1) (hβ : 0 ≤ β)
    (hαμ1 : α * μ_f ≤ 1) (hβμ1 : β * μ_g ≤ 1) (q γ : ℝ) (k : ℕ) :
    0 ≤ mseDecayW h yStar μ x y D_1 α μ_f β μ_g q γ k := by
  rw [mseDecayW_def]
  have hm1 : 0 ≤ 1 - min (α * μ_f) (β * μ_g) := sub_nonneg.mpr ((min_le_left _ _).trans hαμ1)
  refine add_nonneg (mul_nonneg ?_ (mseY_nonneg μ yStar y 0))
    (mul_nonneg ?_ (mseX_nonneg μ h x y 0))
  · exact Finset.sum_nonneg fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (sub_nonneg.mpr hβμ1) s)
  · exact Finset.sum_nonneg fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg hD1 hβ)
        (Nat.cast_nonneg s)) (pow_nonneg hm1 s))

/-- Explicit exponential upper bound on `mseDecayU` for any decay rate `δ` satisfying
`0 ≤ δ`, `2 * δ ≤ q * γ`, and `2 * δ ≤ α * μ_f`. -/
theorem mseDecayU_le_exp {ι_x ι_y Ω : Type*} [Fintype ι_x] [MeasurableSpace Ω]
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (μ : Measure Ω)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    {α μ_f q γ δ : ℝ} (hαμ0 : 0 < α * μ_f) (hαμ1 : α * μ_f ≤ 1)
    (hq : 0 < q) (hγ : 0 < γ) (hδ0 : 0 ≤ δ) (hδ1 : 2 * δ ≤ q * γ) (hδ2 : 2 * δ ≤ α * μ_f)
    (k : ℕ) :
    mseDecayU h μ x y α μ_f q γ k ≤
      (1 + 2 / (q * γ)) * Real.exp (-δ * (k : ℝ)) * mseX μ h x y 0 := by
  rw [mseDecayU_eq_sum]
  have hsum := exp_decay_mul_sum_cancel (mul_pos hq hγ) hαμ0 hαμ1 hδ0 hδ1 hδ2 k
  calc mseX μ h x y 0 * ∑ s ∈ Finset.range (k + 1),
          Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * (1 - α * μ_f) ^ s
      = (∑ s ∈ Finset.range (k + 1),
          Real.exp (-(q * γ) * ((k - s : ℕ) : ℝ)) * (1 - α * μ_f) ^ s) * mseX μ h x y 0 := by
        rw [mul_comm]; congr 1
        exact Finset.sum_congr rfl fun s _ ↦ by
          rw [show -q * γ * ((k - s : ℕ) : ℝ) = -(q * γ) * ((k - s : ℕ) : ℝ) by ring]
    _ ≤ ((1 + 2 / (q * γ)) * Real.exp (-δ * (k : ℝ))) * mseX μ h x y 0 :=
        mul_le_mul_of_nonneg_right hsum (mseX_nonneg μ h x y 0)

/-- Explicit exponential upper bound on `mseDecayW` for any decay rate `δ > 0` satisfying
`2 * δ ≤ q * γ` and `4 * δ ≤ min (α * μ_f) (β * μ_g)`. -/
theorem mseDecayW_le_exp {ι_x ι_y Ω : Type*} [Fintype ι_x] [Fintype ι_y] [MeasurableSpace Ω]
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (μ : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    {D_1 α μ_f β μ_g q γ δ : ℝ} (hD1 : 0 ≤ D_1) (hβ : 0 ≤ β)
    (hαμ0 : 0 < α * μ_f) (hαμ1 : α * μ_f ≤ 1) (hβμ0 : 0 < β * μ_g) (hβμ1 : β * μ_g ≤ 1)
    (hq : 0 < q) (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : 2 * δ ≤ q * γ)
    (hδ2 : 4 * δ ≤ min (α * μ_f) (β * μ_g)) (k : ℕ) :
    mseDecayW h yStar μ x y D_1 α μ_f β μ_g q γ k ≤
      (1 + 2 / (q * γ)) * Real.exp (-δ * (k : ℝ)) *
        (mseY μ yStar y 0 + D_1 * β * (2 * δ * Real.exp 1)⁻¹ * mseX μ h x y 0) := by
  rw [mseDecayW_def]
  have hδβ : 2 * δ ≤ β * μ_g := by linarith [hδ2.trans (min_le_right _ _)]
  have hsum1 := exp_decay_mul_sum_cancel (mul_pos hq hγ) hβμ0 hβμ1 hδ0.le hδ1 hδβ k
  have hm0 : 0 < min (α * μ_f) (β * μ_g) := lt_min hαμ0 hβμ0
  have hm1 : min (α * μ_f) (β * μ_g) ≤ 1 := (min_le_left _ _).trans hαμ1
  have hsum2 := exp_decay_mul_linear_sum_cancel (mul_pos hq hγ) hm0 hm1 hδ0 hδ1 hδ2 k
  have hterm1 : (∑ s ∈ Finset.range (k + 1),
        Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * (1 - β * μ_g) ^ s) * mseY μ yStar y 0 ≤
      (1 + 2 / (q * γ)) * Real.exp (-δ * (k : ℝ)) * mseY μ yStar y 0 := by
    have hsum1' : ∑ s ∈ Finset.range (k + 1),
          Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * (1 - β * μ_g) ^ s ≤
        (1 + 2 / (q * γ)) * Real.exp (-δ * (k : ℝ)) := by
      simpa only [neg_mul] using hsum1
    exact mul_le_mul_of_nonneg_right hsum1' (mseY_nonneg μ yStar y 0)
  have hterm2 : (∑ s ∈ Finset.range (k + 1),
        Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) *
          (D_1 * β * (s : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ s)) * mseX μ h x y 0 ≤
      (1 + 2 / (q * γ)) * Real.exp (-δ * (k : ℝ)) *
        (D_1 * β * (2 * δ * Real.exp 1)⁻¹ * mseX μ h x y 0) := by
    have hfac : ∑ s ∈ Finset.range (k + 1),
          Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) *
            (D_1 * β * (s : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ s) =
        D_1 * β * ∑ s ∈ Finset.range (k + 1),
          Real.exp (-(q * γ) * ((k - s : ℕ) : ℝ)) *
            ((s : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show -q * γ * ((k - s : ℕ) : ℝ) = -(q * γ) * ((k - s : ℕ) : ℝ) by ring]
      ring
    rw [hfac]
    have hmul : D_1 * β * ∑ s ∈ Finset.range (k + 1),
          Real.exp (-(q * γ) * ((k - s : ℕ) : ℝ)) *
            ((s : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ s) ≤
        D_1 * β * ((2 * δ * Real.exp 1)⁻¹ * (1 + 2 / (q * γ)) * Real.exp (-δ * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hD1 hβ)
    calc (D_1 * β * ∑ s ∈ Finset.range (k + 1),
            Real.exp (-(q * γ) * ((k - s : ℕ) : ℝ)) *
              ((s : ℝ) * (1 - min (α * μ_f) (β * μ_g)) ^ s)) * mseX μ h x y 0
        ≤ D_1 * β * ((2 * δ * Real.exp 1)⁻¹ * (1 + 2 / (q * γ)) * Real.exp (-δ * (k : ℝ))) *
            mseX μ h x y 0 := mul_le_mul_of_nonneg_right hmul (mseX_nonneg μ h x y 0)
      _ = (1 + 2 / (q * γ)) * Real.exp (-δ * (k : ℝ)) *
            (D_1 * β * (2 * δ * Real.exp 1)⁻¹ * mseX μ h x y 0) := by ring
  linarith

/-- Vanishing limit `u_k^{q, γ} → 0` as `k → ∞` (Lemma 8). -/
theorem tendsto_mseDecayU {ι_x ι_y Ω : Type*} [Fintype ι_x] [MeasurableSpace Ω]
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (μ : Measure Ω)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    {α μ_f q γ : ℝ} (hαμ0 : 0 < α * μ_f) (hαμ1 : α * μ_f < 1) (hq : 0 < q) (hγ : 0 < γ) :
    Tendsto (mseDecayU h μ x y α μ_f q γ) atTop (nhds 0) := by
  let δ := min (q * γ / 2) (α * μ_f / 2)
  have hδ : 0 < δ := lt_min (half_pos (mul_pos hq hγ)) (half_pos hαμ0)
  have hexp : Tendsto (fun k : ℕ ↦
      ((1 + 2 / (q * γ)) * mseX μ h x y 0) * Real.exp (-δ * (k : ℝ))) atTop (nhds 0) := by
    have ht : Tendsto (fun k : ℕ ↦ Real.exp (-δ * (k : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)))
    simpa using ht.const_mul ((1 + 2 / (q * γ)) * mseX μ h x y 0)
  refine squeeze_zero (fun k ↦ mseDecayU_nonneg h μ x y hαμ1.le q γ k) (fun k ↦ ?_) hexp
  have hle := mseDecayU_le_exp h μ x y hαμ0 hαμ1.le hq hγ hδ.le
    (by linarith [min_le_left (q * γ / 2) (α * μ_f / 2)])
    (by linarith [min_le_right (q * γ / 2) (α * μ_f / 2)]) k
  linarith [hle]

/-- Vanishing limit `w_k^{q, γ} → 0` as `k → ∞` (Lemma 8). -/
theorem tendsto_mseDecayW {ι_x ι_y Ω : Type*} [Fintype ι_x] [Fintype ι_y] [MeasurableSpace Ω]
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (μ : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    {D_1 α μ_f β μ_g q γ : ℝ} (hD1 : 0 ≤ D_1) (hβ : 0 ≤ β)
    (hαμ0 : 0 < α * μ_f) (hαμ1 : α * μ_f < 1) (hβμ0 : 0 < β * μ_g) (hβμ1 : β * μ_g < 1)
    (hq : 0 < q) (hγ : 0 < γ) :
    Tendsto (mseDecayW h yStar μ x y D_1 α μ_f β μ_g q γ) atTop (nhds 0) := by
  let δ := min (q * γ / 2) (min (α * μ_f) (β * μ_g) / 4)
  have hδ : 0 < δ := lt_min (half_pos (mul_pos hq hγ)) (div_pos (lt_min hαμ0 hβμ0) (by norm_num))
  let A := (1 + 2 / (q * γ)) *
    (mseY μ yStar y 0 + D_1 * β * (2 * δ * Real.exp 1)⁻¹ * mseX μ h x y 0)
  have hexp : Tendsto (fun k : ℕ ↦ A * Real.exp (-δ * (k : ℝ))) atTop (nhds 0) := by
    have ht : Tendsto (fun k : ℕ ↦ Real.exp (-δ * (k : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)))
    simpa using ht.const_mul A
  refine squeeze_zero (fun k ↦ mseDecayW_nonneg h yStar μ x y hD1 hβ hαμ1.le hβμ1.le q γ k)
    (fun k ↦ ?_) hexp
  have hle := mseDecayW_le_exp h yStar μ x y hD1 hβ hαμ0 hαμ1.le hβμ0 hβμ1.le hq hγ hδ
    (by linarith [min_le_left (q * γ / 2) (min (α * μ_f) (β * μ_g) / 4)])
    (by linarith [min_le_right (q * γ / 2) (min (α * μ_f) (β * μ_g) / 4)]) k
  dsimp only [A]; linarith

/-- **Lemma 8**: exponentially weighted sum of the fast
and slow MSEs bounded by `(1 + 1 / (q * γ)) (mseXInf + mseYInf) + u_k^{q, γ} + w_k^{q, γ}`. -/
theorem lemma_exp_sum_mse {ι_x ι_y Ξ Ω : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ]
    [DecidableEq Ξ] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {yStar : EuclideanSpace ℝ ι_y}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {L_K L_f μ_f L_g μ_g α β q γ : ℝ}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hRec : IsTTSARecursion f g α β x y ξ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β ≤ α) (hαμ : α * μ_f < 1) (hβμ : β * μ_g < 1)
    (hq : 0 < q) (hγ : 0 < γ) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1),
        Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * (mseY μ yStar y s + mseX μ h x y s) ≤
      (1 + 1 / (q * γ)) *
          (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β + mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) +
        mseDecayU h μ x y α μ_f q γ k +
        mseDecayW h yStar μ x y (mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g) α μ_f β μ_g q γ k := by
  have hEx_nn := mseXInf_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 hA3.2.1 hα.le hβ hαμ
  have hEy_nn := mseYInf_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 hA3.2.1 hA4.1 hA4.2.1 hα.le hβ hαμ hβμ
  have hg_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun a b ↦ g a b ξ') fun a b c d ↦ hA4.2.2.1 a b c d ξ'
  have hsum_exp : ∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) ≤
      1 + 1 / (q * γ) := by
    have h1 : ∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) =
        ∑ s ∈ Finset.range (k + 1), Real.exp (-(q * γ) * ((k - s : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [show -q * γ * ((k - s : ℕ) : ℝ) = -(q * γ) * ((k - s : ℕ) : ℝ) by ring]
    have h2 : ∑ s ∈ Finset.range (k + 1), Real.exp (-(q * γ) * ((k - s : ℕ) : ℝ)) =
        ∑ s ∈ Finset.range (k + 1), Real.exp (-(q * γ) * (s : ℝ)) :=
      Finset.sum_range_reflect (fun s ↦ Real.exp (-(q * γ) * (s : ℝ))) (k + 1)
    rw [h1, h2]
    exact sum_range_succ_exp_neg_le (mul_pos hq hγ) k
  have hfast : ∑ s ∈ Finset.range (k + 1),
      Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * mseX μ h x y s ≤
      (1 + 1 / (q * γ)) * mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β + mseDecayU h μ x y α μ_f q γ k := by
    have hpt : ∑ s ∈ Finset.range (k + 1),
          Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * mseX μ h x y s ≤
        ∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) *
          ((1 - α * μ_f) ^ s * mseX μ h x y 0 + mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β) :=
      Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (thm_mse_fast hx hy hξ hA1 hA2 hA3 hg_cont hRec hα hβ hβα hαμ s) (Real.exp_pos _).le
    have hexpand : ∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) *
          ((1 - α * μ_f) ^ s * mseX μ h x y 0 + mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β) =
        mseDecayU h μ x y α μ_f q γ k +
          (∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ))) *
            mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β := by
      rw [mseDecayU_eq_sum]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hss : (∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ))) *
          mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β ≤
        (1 + 1 / (q * γ)) * mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β :=
      mul_le_mul_of_nonneg_right hsum_exp hEx_nn
    linarith
  have hslow : ∑ s ∈ Finset.range (k + 1),
      Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * mseY μ yStar y s ≤
      (1 + 1 / (q * γ)) * mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β +
        mseDecayW h yStar μ x y (mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g) α μ_f β μ_g q γ k := by
    have hpt : ∑ s ∈ Finset.range (k + 1),
          Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * mseY μ yStar y s ≤
        ∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) *
          ((1 - β * μ_g) ^ s * mseY μ yStar y 0 +
            mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g * β * (s : ℝ) *
              (1 - min (α * μ_f) (β * μ_g)) ^ s * mseX μ h x y 0 +
            mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) :=
      Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (thm_mse_slow hx hy hξ hA1 hA2 hA3 hA4 hRec hα hβ hβα hαμ hβμ s) (Real.exp_pos _).le
    have hexpand : ∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) *
          ((1 - β * μ_g) ^ s * mseY μ yStar y 0 +
            mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g * β * (s : ℝ) *
              (1 - min (α * μ_f) (β * μ_g)) ^ s * mseX μ h x y 0 +
            mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) =
        mseDecayW h yStar μ x y (mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g) α μ_f β μ_g q γ k +
          (∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ))) *
            mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β := by
      rw [mseDecayW_def]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : ∑ s ∈ Finset.range (k + 1),
            Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * ((1 - β * μ_g) ^ s * mseY μ yStar y 0) =
          (∑ s ∈ Finset.range (k + 1),
            Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * (1 - β * μ_g) ^ s) * mseY μ yStar y 0 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      have h2 : ∑ s ∈ Finset.range (k + 1),
            Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) *
              (mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g * β * (s : ℝ) *
                (1 - min (α * μ_f) (β * μ_g)) ^ s * mseX μ h x y 0) =
          (∑ s ∈ Finset.range (k + 1),
            Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) *
              (mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g * β * (s : ℝ) *
                (1 - min (α * μ_f) (β * μ_g)) ^ s)) * mseX μ h x y 0 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [h1, h2]
    have hss : (∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ))) *
          mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β ≤
        (1 + 1 / (q * γ)) * mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β :=
      mul_le_mul_of_nonneg_right hsum_exp hEy_nn
    linarith
  have hsum_split : ∑ s ∈ Finset.range (k + 1),
        Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * (mseY μ yStar y s + mseX μ h x y s) =
      ∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * mseY μ yStar y s +
      ∑ s ∈ Finset.range (k + 1), Real.exp (-q * γ * ((k - s : ℕ) : ℝ)) * mseX μ h x y s := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  linarith

end LemmaExpSumMSE

/-! ### 3. Deterministic `\Omega(\beta^2 / \alpha^2)` Example (Appendix F.2,
`Sections/Appendix_Sections/illustrations.tex:95`) -/

section RatioExample

/-- Trivial one-state transition kernel for the Appendix F.2 deterministic example
(`Sections/Appendix_Sections/illustrations.tex:95`). -/
def ratioExampleK : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix Unit Unit ℝ :=
  fun _ _ ↦ 1

/-- The one-state transition kernel `ratioExampleK` is unichain everywhere. -/
theorem ratioExampleK_isUnichain (x y : EuclideanSpace ℝ (Fin 1)) :
    (ratioExampleK x y).IsUnichain := by
  have hstoch : ProbabilityTheory.IsStochasticMatrix (ratioExampleK x y) := by
    refine ⟨fun _ _ ↦ by simp [ratioExampleK], fun _ ↦ by simp [ratioExampleK]⟩
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hstoch]
  exact ⟨(), fun _ ↦ ⟨1, by simp [ratioExampleK]⟩⟩

/-- Fast vector field `f(x, y, ()) = x - y` for the Appendix F.2 deterministic example
(`Sections/Appendix_Sections/illustrations.tex:95`). -/
def ratioExampleF (x y : EuclideanSpace ℝ (Fin 1)) (_ : Unit) : EuclideanSpace ℝ (Fin 1) :=
  x - y

/-- Definitional expansion of `Papers.arxiv_2609_20409.ratioExampleF`. -/
theorem ratioExampleF_def (x y : EuclideanSpace ℝ (Fin 1)) (ξ : Unit) :
    ratioExampleF x y ξ = x - y := by rfl

/-- Slow vector field `g(x, y, ()) = ‖x - y‖^{-γ} (x - y)` for the Appendix F.2 deterministic
example (`Sections/Appendix_Sections/illustrations.tex:95`). -/
def ratioExampleG (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) (_ : Unit) :
    EuclideanSpace ℝ (Fin 1) :=
  (1 / ‖x - y‖ ^ γ) • (x - y)

/-- Definitional expansion of `Papers.arxiv_2609_20409.ratioExampleG`. -/
theorem ratioExampleG_def (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) (ξ : Unit) :
    ratioExampleG γ x y ξ = (1 / ‖x - y‖ ^ γ) • (x - y) := by rfl

private def ratioExamplePair (α β γ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  | 0 => (0, EuclideanSpace.single 0 1)
  | k + 1 =>
    let p := ratioExamplePair α β γ k
    (p.1 - α • ratioExampleF p.1 p.2 (), p.2 - β • ratioExampleG γ p.1 p.2 ())

/-- Fast iterate sequence `(x_k)` for the Appendix F.2 deterministic example initialized at
`x_0 = 0`. -/
def ratioExampleX (α β γ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  (ratioExamplePair α β γ k).1

/-- Slow iterate sequence `(y_k)` for the Appendix F.2 deterministic example initialized at
`y_0 = 1`. -/
def ratioExampleY (α β γ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  (ratioExamplePair α β γ k).2

/-- Initial fast iterate `ratioExampleX α β γ 0 = 0`. -/
@[simp]
theorem ratioExampleX_zero (α β γ : ℝ) : ratioExampleX α β γ 0 = 0 := by rfl

/-- Initial slow iterate `ratioExampleY α β γ 0 = EuclideanSpace.single 0 1`. -/
@[simp]
theorem ratioExampleY_zero (α β γ : ℝ) :
    ratioExampleY α β γ 0 = EuclideanSpace.single 0 1 := by rfl

/-- Recursive fast update for `ratioExampleX`. -/
@[simp]
theorem ratioExampleX_succ (α β γ : ℝ) (k : ℕ) :
    ratioExampleX α β γ (k + 1) =
      ratioExampleX α β γ k -
        α • ratioExampleF (ratioExampleX α β γ k) (ratioExampleY α β γ k) () := by rfl

/-- Recursive slow update for `ratioExampleY`. -/
@[simp]
theorem ratioExampleY_succ (α β γ : ℝ) (k : ℕ) :
    ratioExampleY α β γ (k + 1) =
      ratioExampleY α β γ k -
        β • ratioExampleG γ (ratioExampleX α β γ k) (ratioExampleY α β γ k) () := by rfl

/-- The deterministic iterates `(ratioExampleX, ratioExampleY)` form a TTSA recursion. -/
theorem ratioExample_isTTSARecursion (α β γ : ℝ) :
    IsTTSARecursion ratioExampleF (ratioExampleG γ) α β
      (fun k (_ : Unit) ↦ ratioExampleX α β γ k)
      (fun k (_ : Unit) ↦ ratioExampleY α β γ k)
      (fun _ _ ↦ ()) :=
  fun k _ ↦ ⟨ratioExampleX_succ α β γ k, ratioExampleY_succ α β γ k⟩

/-- The deterministic one-state noise process satisfies Assumption `A.2` with `L_K = 0`. -/
theorem ratioExample_assumptionA2 (α β γ : ℝ) :
    AssumptionA2 (Measure.dirac ())
      (fun k (_ : Unit) ↦ ratioExampleX α β γ k)
      (fun k (_ : Unit) ↦ ratioExampleY α β γ k)
      (fun _ _ ↦ ()) ratioExampleK 0 := by
  refine ⟨le_rfl, ratioExampleK_isUnichain, fun _ _ _ _ _ _ ↦ by simp [ratioExampleK], ?_⟩
  intro k _ ξ'
  have hind : Set.indicator {ω : Unit | () = ξ'} (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext ω; cases ξ'; simp
  rw [hind]
  have hle : stepSigmaAlgebra (fun k (_ : Unit) ↦ ratioExampleX α β γ k)
      (fun k (_ : Unit) ↦ ratioExampleY α β γ k) (fun _ _ ↦ ()) k ≤
      (inferInstance : MeasurableSpace Unit) :=
    stepSigmaAlgebra_le (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
      (fun _ ↦ measurable_const) k
  rw [MeasureTheory.condExp_const hle (1 : ℝ)]
  exact Filter.Eventually.of_forall fun _ ↦ by cases ξ'; simp [ratioExampleK]

/-- The deterministic fast dynamics satisfy Assumption `A.3` with `h = id`, `L_f = 1`, `μ_f = 1`
on `𝒳 = 𝒴 = Set.univ`. -/
theorem ratioExample_assumptionA3 :
    AssumptionA3 ratioExampleF
      (avgFastField ratioExampleF ratioExampleK ratioExampleK_isUnichain)
      Set.univ Set.univ id 1 1 := by
  have havg : ∀ x y : EuclideanSpace ℝ (Fin 1),
      avgFastField ratioExampleF ratioExampleK ratioExampleK_isUnichain x y = x - y := by
    intro x y
    rw [avgFastField_def, Fintype.sum_unique, ratioExampleF_def]
    have hstat := (ratioExampleK_isUnichain x y).isProbDist_stationary.sum_eq_one
    rw [Fintype.sum_unique] at hstat
    rw [hstat, one_smul]
  refine ⟨zero_le_one, zero_lt_one, ?_, ?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ ξ
    rw [ratioExampleF_def, ratioExampleF_def, one_mul,
      show (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) - (y₁ - y₂) by abel]
    exact norm_sub_le _ _
  · intro x₁ _ x₂ _ y _
    rw [havg, havg, one_mul, show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel,
      real_inner_self_eq_norm_sq]
  · intro y _
    exact ⟨Set.mem_univ _, by rw [havg, id_eq, sub_self]⟩

private lemma vec1_norm_eq_abs' (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]

private lemma ratioExample_gap_pos_and_step {α β γ : ℝ} (hα1 : α < 1) (hβ0 : 0 < β) (k : ℕ) :
    let δ := (ratioExampleY α β γ k) 0 - (ratioExampleX α β γ k) 0
    0 < δ ∧
      (ratioExampleY α β γ (k + 1)) 0 - (ratioExampleX α β γ (k + 1)) 0 =
        (1 - α) * δ + β * δ ^ (1 - γ) := by
  induction k with
  | zero =>
    have h0 : (ratioExampleY α β γ 0) 0 - (ratioExampleX α β γ 0) 0 = 1 := by simp
    refine ⟨by linarith, ?_⟩
    rw [h0, Real.one_rpow, mul_one, mul_one]
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 1)) - EuclideanSpace.single 0 1‖ = 1 := by
      rw [zero_sub, norm_neg, vec1_norm_eq_abs']; simp
    rw [ratioExampleY_succ, ratioExampleX_succ, ratioExampleX_zero, ratioExampleY_zero,
      ratioExampleF_def, ratioExampleG_def]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hnorm, Real.one_rpow, div_one]
    simp only [PiLp.zero_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte]
    ring
  | succ k ih =>
    rcases ih with ⟨hk_pos, hk_eq⟩
    set d := (ratioExampleY α β γ k) 0 - (ratioExampleX α β γ k) 0
    set d1 := (ratioExampleY α β γ (k + 1)) 0 - (ratioExampleX α β γ (k + 1)) 0
    have hd1_pos : 0 < d1 := by
      rw [hk_eq]
      exact add_pos (mul_pos (sub_pos.mpr hα1) hk_pos)
        (mul_pos hβ0 (Real.rpow_pos_of_pos hk_pos (1 - γ)))
    refine ⟨hd1_pos, ?_⟩
    have hx : (ratioExampleX α β γ (k + 2)) 0 =
        (ratioExampleX α β γ (k + 1)) 0 + α * d1 := by
      rw [ratioExampleX_succ, ratioExampleF_def]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [d1]
      ring
    have hnorm : ‖ratioExampleX α β γ (k + 1) - ratioExampleY α β γ (k + 1)‖ = d1 := by
      rw [vec1_norm_eq_abs', PiLp.sub_apply, abs_sub_comm, abs_of_pos hd1_pos]
    have hy : (ratioExampleY α β γ (k + 2)) 0 =
        (ratioExampleY α β γ (k + 1)) 0 + β * d1 ^ (1 - γ) := by
      rw [ratioExampleY_succ, ratioExampleG_def]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hnorm]
      have hdiv : d1 / d1 ^ γ = d1 ^ (1 - γ) := by
        rw [Real.rpow_sub hd1_pos 1 γ, Real.rpow_one]
      have hsub : (ratioExampleX α β γ (k + 1)) 0 - (ratioExampleY α β γ (k + 1)) 0 = -d1 := by
        dsimp only [d1]; ring
      rw [hsub, one_div, mul_neg, ← div_eq_inv_mul, hdiv]
      ring
    rw [hy, hx]; ring

/-- **Appendix F.2 Deterministic Ratio Example**
(`Sections/Appendix_Sections/illustrations.tex:95`): for all
`0 < α < 1`, `0 < β`, and `0 < γ < 1`, the fast tracking MSE converges to `(β / α) ^ (2 / γ)`. -/
theorem example_mse_ratio_limit {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun k ↦ mseX (Measure.dirac ()) id
        (fun k _ ↦ ratioExampleX α β γ k) (fun k _ ↦ ratioExampleY α β γ k) k)
      atTop (nhds ((β / α) ^ (2 / γ))) := by
  let δ : ℕ → ℝ := fun k ↦ (ratioExampleY α β γ k) 0 - (ratioExampleX α β γ k) 0
  let T : ℝ → ℝ := fun t ↦ (1 - α) * t + β * t ^ (1 - γ)
  let δStar : ℝ := (β / α) ^ (1 / γ)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ (ratioExample_gap_pos_and_step hα1 hβ0 k).1
  have hδ_step : ∀ k, δ (k + 1) = T (δ k) :=
    fun k ↦ (ratioExample_gap_pos_and_step hα1 hβ0 k).2
  have hδ0_eq : δ 0 = 1 := by simp [δ]
  have hδStar_pos : 0 < δStar := Real.rpow_pos_of_pos (div_pos hβ0 hα0) (1 / γ)
  have hT_fix : T δStar = δStar := by
    have hpowγ : δStar ^ γ = β / α := by
      dsimp only [δStar]
      rw [← Real.rpow_mul (div_pos hβ0 hα0).le, one_div_mul_cancel hγ0.ne', Real.rpow_one]
    have hsub : δStar ^ (1 - γ) = δStar / (β / α) := by
      rw [Real.rpow_sub hδStar_pos 1 γ, Real.rpow_one, hpowγ]
    dsimp only [T]
    rw [hsub]
    field_simp [hα0.ne', hβ0.ne']
    ring
  have hT_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → T s ≤ T t := fun hs hst ↦
    add_le_add (mul_le_mul_of_nonneg_left hst (sub_pos.mpr hα1).le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst (sub_pos.mpr hγ1).le) hβ0.le)
  have hlim_δ : ∃ L : ℝ, 0 < L ∧ Tendsto δ atTop (nhds L) := by
    rcases le_total 1 δStar with hstar | hstar
    · have hratio : 1 ≤ β / α := by
        have h1 := Real.rpow_le_rpow zero_le_one hstar hγ0.le
        rwa [Real.one_rpow, ← Real.rpow_mul (div_pos hβ0 hα0).le,
          one_div_mul_cancel hγ0.ne', Real.rpow_one] at h1
      have hαβ : α ≤ β := (one_le_div hα0).mp hratio
      have hmono_le : ∀ k, δ k ≤ δ (k + 1) ∧ δ k ≤ δStar := by
        intro k
        induction k with
        | zero =>
          refine ⟨?_, by linarith⟩
          rw [hδ_step 0, hδ0_eq]
          dsimp only [T]
          rw [mul_one, Real.one_rpow, mul_one]
          linarith
        | succ k ih =>
          refine ⟨?_, ?_⟩
          · calc δ (k + 1)
                = T (δ k) := hδ_step k
              _ ≤ T (δ (k + 1)) := hT_mono (hδ_pos k).le ih.1
              _ = δ (k + 2) := (hδ_step (k + 1)).symm
          · rw [hδ_step k, ← hT_fix]
            exact hT_mono (hδ_pos k).le ih.2
      have hmono : Monotone δ := monotone_nat_of_le_succ fun k ↦ (hmono_le k).1
      have hbdd : BddAbove (Set.range δ) := ⟨δStar, Set.forall_mem_range.mpr fun k ↦ (hmono_le k).2⟩
      refine ⟨⨆ k, δ k, ?_, tendsto_atTop_ciSup hmono hbdd⟩
      exact lt_of_lt_of_le (hδ_pos 0) (le_ciSup hbdd 0)
    · have hratio : β / α ≤ 1 := by
        have h1 := Real.rpow_le_rpow hδStar_pos.le hstar hγ0.le
        rwa [Real.one_rpow, ← Real.rpow_mul (div_pos hβ0 hα0).le,
          one_div_mul_cancel hγ0.ne', Real.rpow_one] at h1
      have hβα : β ≤ α := (div_le_one hα0).mp hratio
      have hanti_ge : ∀ k, δ (k + 1) ≤ δ k ∧ δStar ≤ δ k := by
        intro k
        induction k with
        | zero =>
          refine ⟨?_, by linarith⟩
          rw [hδ_step 0, hδ0_eq]
          dsimp only [T]
          rw [mul_one, Real.one_rpow, mul_one]
          linarith
        | succ k ih =>
          refine ⟨?_, ?_⟩
          · calc δ (k + 2)
                = T (δ (k + 1)) := hδ_step (k + 1)
              _ ≤ T (δ k) := hT_mono (hδ_pos (k + 1)).le ih.1
              _ = δ (k + 1) := (hδ_step k).symm
          · rw [hδ_step k, ← hT_fix]
            exact hT_mono hδStar_pos.le ih.2
      have hanti : Antitone δ := antitone_nat_of_succ_le fun k ↦ (hanti_ge k).1
      have hbdd : BddBelow (Set.range δ) := ⟨δStar, Set.forall_mem_range.mpr fun k ↦ (hanti_ge k).2⟩
      refine ⟨⨅ k, δ k, ?_, tendsto_atTop_ciInf hanti hbdd⟩
      exact lt_of_lt_of_le hδStar_pos (le_ciInf fun k ↦ (hanti_ge k).2)
  rcases hlim_δ with ⟨L, hL_pos, hL_tend⟩
  have hT_cont : ContinuousAt T L :=
    (continuousAt_const.mul continuousAt_id).add
      (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hL_pos.ne')))
  have hL_fix : L = T L :=
    tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hL_tend)
      ((hT_cont.tendsto.comp hL_tend).congr fun k ↦ (hδ_step k).symm)
  have hL_eq : L = δStar := by
    have h1 : α * L = β * L ^ (1 - γ) := by
      dsimp only [T] at hL_fix; linarith
    have h2 : α * L * L ^ γ = β * L := by
      calc α * L * L ^ γ
          = (β * L ^ (1 - γ)) * L ^ γ := by rw [h1]
        _ = β * (L ^ (1 - γ) * L ^ γ) := by ring
        _ = β * L ^ ((1 - γ) + γ) := by rw [← Real.rpow_add hL_pos]
        _ = β * L := by rw [sub_add_cancel, Real.rpow_one]
    have hpowγ : L ^ γ = β / α := by
      have h3 : (α * L) * L ^ γ = (α * L) * (β / α) := by
        rw [h2]; field_simp [hα0.ne']
      exact mul_left_cancel₀ (mul_ne_zero hα0.ne' hL_pos.ne') h3
    dsimp only [δStar]
    rw [← hpowγ, ← Real.rpow_mul hL_pos.le, mul_one_div_cancel hγ0.ne', Real.rpow_one]
  have hmse_eq : ∀ k, mseX (Measure.dirac ()) id
      (fun k _ ↦ ratioExampleX α β γ k) (fun k _ ↦ ratioExampleY α β γ k) k = (δ k) ^ 2 := by
    intro k
    rw [mseX_def, integral_dirac]
    simp only [id_eq, vec1_norm_eq_abs', PiLp.sub_apply, sq_abs]
    dsimp only [δ]
    ring
  have hsq_eq : δStar ^ 2 = (β / α) ^ (2 / γ) := by
    dsimp only [δStar]
    calc ((β / α) ^ (1 / γ)) ^ 2
        = ((β / α) ^ (1 / γ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (β / α) ^ ((1 / γ) * 2) := (Real.rpow_mul (div_pos hβ0 hα0).le (1 / γ) 2).symm
      _ = (β / α) ^ (2 / γ) := by ring_nf
  simp_rw [hmse_eq, ← hsq_eq]
  rw [hL_eq] at hL_tend
  exact hL_tend.pow 2

end RatioExample

end Papers.arxiv_2609_20409
