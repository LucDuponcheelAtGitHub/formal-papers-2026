module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.CDF
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2606_30118.Defs

/-!
# Multistage Effective-Horizon Comparison and Layer-Cake Survival Integral Bridge

This module formalizes the effective-horizon comparison principle for expected maxima and the
layer-cake CDF survival-integral representations connecting i.i.d. reward sequences on a
probability space to their cumulative distribution function integrals in `arXiv:2606.30118v2`:

1. **Effective-horizon comparison for expected maxima**:
   - Step weight vectors `stepWeightVec`, geometric convex-combination weights `geomDecompWeight`,
     and the comparison functionals `g1Functional` and `g2Functional`.
   - Convex decomposition of the cumulative decay vector into step vectors, equality of
     `g1Functional` and `g2Functional` on step vectors, concavity of `g1Functional` via weighted
     AM-GM, convexity bound for `g2Functional` via telescoping products and summation by parts,
     and the resulting general and canonical effective-horizon comparison theorems
     `decayedMaxIntegral_le_effectiveHorizonMaxIntegral` and
     `canonical_decayedMaxIntegral_le_effectiveHorizonMaxIntegral` (together with their concrete
     specializations to `ProbabilityTheory.cdf μ`).
2. **Layer-cake CDF bridge for tail moments and prophet maxima**:
   - Layer-cake representation `integral_max_sub_eq_setIntegral_one_sub_cdf` and integrability
     `integrableOn_one_sub_cdf_Ioi` for $\mathbb{E}[\max(Y_0 - \alpha_1, 0)] =
     \int_{\alpha_1}^\infty (1 - F(z))\,dz$.
   - Layer-cake and mutual-independence representation
     `expectedProphetMax_decayedReward_eq_decayedMaxIntegral_cdf` for the expected offline prophet
     maximum $\mathbb{E}[\max_{i < n} X_i]$ of a decayed i.i.d. sequence, and automatic survival
     power integrability `integrableOn_one_sub_cdf_rpow_of_iid`.

## Main declarations

- `Papers.arxiv_2606_30118.stepWeightVec`,
  `Papers.arxiv_2606_30118.geomDecompWeight`,
  `Papers.arxiv_2606_30118.g1Functional`,
  `Papers.arxiv_2606_30118.g2Functional`.
- `Papers.arxiv_2606_30118.decayedMaxIntegral_le_effectiveHorizonMaxIntegral`,
  `Papers.arxiv_2606_30118.canonical_decayedMaxIntegral_le_effectiveHorizonMaxIntegral`,
  `Papers.arxiv_2606_30118.decayedMaxIntegral_cdf_le_effectiveHorizonMaxIntegral`,
  `Papers.arxiv_2606_30118.canonical_decayedMaxIntegral_cdf_le_effectiveHorizonMaxIntegral`.
- `Papers.arxiv_2606_30118.integrableOn_one_sub_cdf_Ioi`,
  `Papers.arxiv_2606_30118.integral_max_sub_eq_setIntegral_one_sub_cdf`,
  `Papers.arxiv_2606_30118.expectedProphetMax_decayedReward_eq_decayedMaxIntegral_cdf`,
  `Papers.arxiv_2606_30118.integrableOn_one_sub_cdf_rpow_of_iid`.

## Source correspondence

- `proof_dis.tex` (Appendix B.1, Lemma 14, Steps 1–5) and `upper_bound_common_decay.tex`
  (Section 4.1, Lemma 3): `stepWeightVec`, `geomDecompWeight`, `g1Functional`, `g2Functional`,
  `sum_geomDecompWeight`, `sum_geomDecompWeight_mul_stepWeightVec`,
  `sum_geomDecompWeight_mul_cumPhaseLen`, `g1Functional_stepWeightVec_eq_g2Functional`,
  `sum_geomDecompWeight_mul_g1Functional_le`, `decayedMaxIntegral_le_sum_geomDecompWeight_mul`,
  `decayedMaxIntegral_le_effectiveHorizonMaxIntegral`,
  `canonical_decayedMaxIntegral_le_effectiveHorizonMaxIntegral`,
  `decayedMaxIntegral_cdf_le_effectiveHorizonMaxIntegral`,
  `canonical_decayedMaxIntegral_cdf_le_effectiveHorizonMaxIntegral`.
- `upper_bound_common_decay.tex` (Eq. (38)), `proof_dis.tex` (Eq. (20)), `proof_lower.tex`
  (Appendix B.2, Eqs. (68)–(77)), and `proof_lower_gen.tex` (Appendix B.6, Eqs. (157)–(166)):
  `integral_max_sub_eq_setIntegral_one_sub_cdf`, `integrableOn_one_sub_cdf_Ioi`,
  `expectedProphetMax_decayedReward_eq_decayedMaxIntegral_cdf`,
  `integrableOn_one_sub_cdf_rpow_of_iid`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2606_30118

/-! ### Step weight vectors and geometric convex-combination weights -/

/-- Step weight vector $e^{(k)}$ whose first $k$ coordinates equal $1$ and remaining coordinates
equal $0$. -/
def stepWeightVec (k : ℕ) (s : ℕ) : ℝ :=
  if s < k then 1 else 0

theorem stepWeightVec_def (k s : ℕ) : stepWeightVec k s = if s < k then 1 else 0 := rfl

@[simp]
theorem stepWeightVec_of_lt {k s : ℕ} (h : s < k) : stepWeightVec k s = 1 := by
  simp [stepWeightVec, h]

@[simp]
theorem stepWeightVec_of_le {k s : ℕ} (h : k ≤ s) : stepWeightVec k s = 0 := by
  simp [stepWeightVec, Nat.not_lt.mpr h]

/-- Nonnegativity of every coordinate of a step weight vector. -/
theorem stepWeightVec_nonneg (k s : ℕ) : 0 ≤ stepWeightVec k s := by
  rw [stepWeightVec]; split_ifs <;> norm_num

/-- Upper bound $e^{(k)}_s \le 1$ on every coordinate of a step weight vector. -/
theorem stepWeightVec_le_one (k s : ℕ) : stepWeightVec k s ≤ 1 := by
  rw [stepWeightVec]; split_ifs <;> norm_num

/-- Convex-combination weight $p_k$ decomposing the cumulative decay vector
$(\Gamma_0, \dots, \Gamma_{S-1})$ into step weight vectors: $p_k = (1 - \gamma_k)\Gamma_k$ for
$k + 1 < S$ and $p_{S-1} = \Gamma_{S-1}$ (0-indexed). -/
def geomDecompWeight (γ : ℕ → ℝ) (S k : ℕ) : ℝ :=
  if k + 1 < S then (1 - γ k) * cumDecay γ k
  else if k + 1 = S then cumDecay γ k
  else 0

theorem geomDecompWeight_def (γ : ℕ → ℝ) (S k : ℕ) :
    geomDecompWeight γ S k =
      if k + 1 < S then (1 - γ k) * cumDecay γ k
      else if k + 1 = S then cumDecay γ k
      else 0 :=
  rfl

/-- For $k + 1 < S$, the decomposition weight equals $\Gamma_k - \Gamma_{k+1}$. -/
theorem geomDecompWeight_of_lt {γ : ℕ → ℝ} {S k : ℕ} (hk : k + 1 < S) :
    geomDecompWeight γ S k = cumDecay γ k - cumDecay γ (k + 1) := by
  simp [geomDecompWeight, hk, cumDecay_succ]
  ring

/-- For the final phase index $k = S - 1$ (i.e., $k + 1 = S$), the decomposition weight equals
$\Gamma_k$. -/
theorem geomDecompWeight_of_eq {γ : ℕ → ℝ} {S k : ℕ} (hk : k + 1 = S) :
    geomDecompWeight γ S k = cumDecay γ k := by
  simp [geomDecompWeight, hk]

/-- When all decay factors lie in $[0, 1]$, every geometric decomposition weight is nonnegative. -/
theorem geomDecompWeight_nonneg {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (S k : ℕ) :
    0 ≤ geomDecompWeight γ S k := by
  rw [geomDecompWeight]
  split_ifs
  · exact mul_nonneg (sub_nonneg.mpr (hγ1 k)) (cumDecay_nonneg hγ0 k)
  · exact cumDecay_nonneg hγ0 k
  · exact le_rfl

/-- Tail sum identity $\sum_{k=s}^{S-1} p_k = \Gamma_s$ for every phase $s < S$. -/
theorem sum_Ico_geomDecompWeight (γ : ℕ → ℝ) {S s : ℕ} (hs : s < S) :
    ∑ k ∈ Finset.Ico s S, geomDecompWeight γ S k = cumDecay γ s := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hs)) with ⟨S', rfl⟩
  have hs' : s ≤ S' := Nat.le_of_lt_succ hs
  rw [Finset.sum_Ico_succ_top hs', geomDecompWeight_of_eq rfl]
  have hcongr :
      ∑ k ∈ Finset.Ico s S', geomDecompWeight γ (S' + 1) k =
        ∑ k ∈ Finset.Ico s S', (cumDecay γ k - cumDecay γ (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    exact geomDecompWeight_of_lt (Nat.add_lt_add_right hk.2 1)
  rw [hcongr, Finset.sum_Ico_eq_sum_range]
  simp_rw [Nat.add_assoc]
  rw [Finset.sum_range_sub' (fun i ↦ cumDecay γ (s + i)) (S' - s),
    Nat.add_zero, Nat.add_sub_of_le hs']
  ring

/-- For $S \ge 1$, the geometric decomposition weights $p_0, \dots, p_{S-1}$ sum to $1$. -/
theorem sum_geomDecompWeight (γ : ℕ → ℝ) {S : ℕ} (hS : 0 < S) :
    ∑ k ∈ Finset.range S, geomDecompWeight γ S k = 1 := by
  rw [Finset.range_eq_Ico, sum_Ico_geomDecompWeight γ hS, cumDecay_zero]

/-- Convex decomposition of the cumulative decay vector into step weight vectors:
$\sum_{k=0}^{S-1} p_k e^{(k+1)}_s = \Gamma_s$ for all $s < S$. -/
theorem sum_geomDecompWeight_mul_stepWeightVec (γ : ℕ → ℝ) {S s : ℕ} (hs : s < S) :
    ∑ k ∈ Finset.range S, geomDecompWeight γ S k * stepWeightVec (k + 1) s = cumDecay γ s := by
  rw [← sum_Ico_geomDecompWeight γ hs,
    ← Finset.sum_range_add_sum_Ico
      (fun k ↦ geomDecompWeight γ S k * stepWeightVec (k + 1) s) (le_of_lt hs)]
  have h1 : ∑ k ∈ Finset.range s, geomDecompWeight γ S k * stepWeightVec (k + 1) s = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [stepWeightVec_of_le (Nat.succ_le_of_lt hk), mul_zero]
  have h2 :
      ∑ k ∈ Finset.Ico s S, geomDecompWeight γ S k * stepWeightVec (k + 1) s =
        ∑ k ∈ Finset.Ico s S, geomDecompWeight γ S k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [stepWeightVec_of_lt (Nat.lt_succ_of_le hk.1), mul_one]
  rw [h1, h2, zero_add]

/-- Summation-by-parts identity relating geometric decomposition weights and cumulative decay
weights for any phase sequence $f : \mathbb{N} \to \mathbb{R}$. -/
theorem sum_geomDecompWeight_mul_sum_range (γ : ℕ → ℝ) (f : ℕ → ℝ) (S : ℕ) :
    ∑ k ∈ Finset.range S, geomDecompWeight γ S k * (∑ s ∈ Finset.range (k + 1), f s) =
      ∑ s ∈ Finset.range S, cumDecay γ s * f s := by
  have hinner : ∀ k ∈ Finset.range S,
      ∑ s ∈ Finset.range (k + 1), f s =
        ∑ s ∈ Finset.range S, stepWeightVec (k + 1) s * f s := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_range_add_sum_Ico (fun s ↦ stepWeightVec (k + 1) s * f s) hk]
    have hleft :
        ∑ s ∈ Finset.range (k + 1), stepWeightVec (k + 1) s * f s =
          ∑ s ∈ Finset.range (k + 1), f s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [stepWeightVec_of_lt (Finset.mem_range.mp hs), one_mul]
    have hright : ∑ s ∈ Finset.Ico (k + 1) S, stepWeightVec (k + 1) s * f s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [stepWeightVec_of_le (Finset.mem_Ico.mp hs).1, zero_mul]
    rw [hleft, hright, add_zero]
  calc
    ∑ k ∈ Finset.range S, geomDecompWeight γ S k * (∑ s ∈ Finset.range (k + 1), f s)
      = ∑ k ∈ Finset.range S,
          geomDecompWeight γ S k * (∑ s ∈ Finset.range S, stepWeightVec (k + 1) s * f s) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hinner k hk]
    _ = ∑ k ∈ Finset.range S, ∑ s ∈ Finset.range S,
          (geomDecompWeight γ S k * stepWeightVec (k + 1) s) * f s := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ s ∈ Finset.range S,
          (∑ k ∈ Finset.range S, geomDecompWeight γ S k * stepWeightVec (k + 1) s) * f s := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ s ∈ Finset.range S, cumDecay γ s * f s := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [sum_geomDecompWeight_mul_stepWeightVec γ (Finset.mem_range.mp hs)]

/-- The weighted average of the cumulative phase lengths $N_{k+1}$ under the geometric
decomposition weights equals the general effective horizon $B_G$. -/
theorem sum_geomDecompWeight_mul_cumPhaseLen (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) :
    ∑ k ∈ Finset.range S, geomDecompWeight γ S k * (cumPhaseLen n_s (k + 1) : ℝ) =
      genEffectiveHorizon γ n_s S := by
  simp_rw [cumPhaseLen_def, Nat.cast_sum, genEffectiveHorizon_def]
  exact sum_geomDecompWeight_mul_sum_range γ (fun s ↦ (n_s s : ℝ)) S

/-! ### Effective-horizon comparison functionals and Jensen sandwich -/

/-- Concave survival-integral functional
$G_1(w) = \int_0^\infty \bigl(1 - F(z)^{\sum_{s=0}^{S-1} n_s w_s}\bigr)\,dz$. -/
noncomputable def g1Functional (F : ℝ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), (1 - F z ^ (∑ s ∈ Finset.range S, (n_s s : ℝ) * w s))

theorem g1Functional_def (F : ℝ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) (w : ℕ → ℝ) :
    g1Functional F n_s S w =
      ∫ z in Ioi (0 : ℝ), (1 - F z ^ (∑ s ∈ Finset.range S, (n_s s : ℝ) * w s)) :=
  rfl

/-- Convex rescaled-product survival-integral functional
$G_2(w) = \int_0^\infty \bigl(1 - \prod_{s=0}^{S-1} F(z / w_s)^{n_s}\bigr)\,dz$. -/
noncomputable def g2Functional (F : ℝ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), (1 - ∏ s ∈ Finset.range S, scaledCdf F (w s) z ^ (n_s s))

theorem g2Functional_def (F : ℝ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) (w : ℕ → ℝ) :
    g2Functional F n_s S w =
      ∫ z in Ioi (0 : ℝ), (1 - ∏ s ∈ Finset.range S, scaledCdf F (w s) z ^ (n_s s)) :=
  rfl

/-- Evaluating $G_1$ at the cumulative decay weight vector yields the effective-horizon survival
integral `effectiveHorizonMaxIntegral F (genEffectiveHorizon γ n_s S)`. -/
theorem g1Functional_cumDecay (F : ℝ → ℝ) (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) :
    g1Functional F n_s S (cumDecay γ) =
      effectiveHorizonMaxIntegral F (genEffectiveHorizon γ n_s S) := by
  rw [g1Functional, effectiveHorizonMaxIntegral_def, genEffectiveHorizon_def]
  congr 2; ext z; congr 2
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Evaluating $G_2$ at the cumulative decay weight vector yields the decayed multistage survival
integral `decayedMaxIntegral F γ n_s S`. -/
theorem g2Functional_cumDecay (F : ℝ → ℝ) (γ : ℕ → ℝ) (n_s : ℕ → ℕ) (S : ℕ) :
    g2Functional F n_s S (cumDecay γ) = decayedMaxIntegral F γ n_s S :=
  rfl

/-- Weighted phase length sum for a step weight vector $e^{(k+1)}$ with $k < S$. -/
theorem sum_mul_stepWeightVec (n_s : ℕ → ℕ) {S k : ℕ} (hk : k < S) :
    ∑ s ∈ Finset.range S, (n_s s : ℝ) * stepWeightVec (k + 1) s =
      (cumPhaseLen n_s (k + 1) : ℝ) := by
  rw [← Finset.sum_range_add_sum_Ico (fun s ↦ (n_s s : ℝ) * stepWeightVec (k + 1) s) hk]
  have h1 :
      ∑ s ∈ Finset.range (k + 1), (n_s s : ℝ) * stepWeightVec (k + 1) s =
        (cumPhaseLen n_s (k + 1) : ℝ) := by
    rw [cumPhaseLen_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [stepWeightVec_of_lt (Finset.mem_range.mp hs), mul_one]
  have h2 : ∑ s ∈ Finset.Ico (k + 1) S, (n_s s : ℝ) * stepWeightVec (k + 1) s = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [stepWeightVec_of_le (Finset.mem_Ico.mp hs).1, mul_zero]
  rw [h1, h2, add_zero]

/-- Product of rescaled CDF powers evaluated at a step weight vector $e^{(k+1)}$ with $k < S$. -/
theorem prod_scaledCdf_stepWeightVec (F : ℝ → ℝ) (n_s : ℕ → ℕ) {S k : ℕ} (hk : k < S) (z : ℝ) :
    ∏ s ∈ Finset.range S, scaledCdf F (stepWeightVec (k + 1) s) z ^ (n_s s) =
      F z ^ (cumPhaseLen n_s (k + 1) : ℝ) := by
  rw [← Finset.prod_range_mul_prod_Ico
    (fun s ↦ scaledCdf F (stepWeightVec (k + 1) s) z ^ (n_s s)) hk]
  have h1 :
      ∏ s ∈ Finset.range (k + 1), scaledCdf F (stepWeightVec (k + 1) s) z ^ (n_s s) =
        F z ^ (cumPhaseLen n_s (k + 1)) := by
    rw [cumPhaseLen_def, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    rw [stepWeightVec_of_lt (Finset.mem_range.mp hs), scaledCdf_one]
  have h2 :
      ∏ s ∈ Finset.Ico (k + 1) S, scaledCdf F (stepWeightVec (k + 1) s) z ^ (n_s s) = 1 := by
    refine Finset.prod_eq_one fun s hs ↦ ?_
    rw [stepWeightVec_of_le (Finset.mem_Ico.mp hs).1, scaledCdf_zero, one_pow]
  rw [h1, h2, mul_one, Real.rpow_natCast]

/-- On the step vector $e^{(k+1)}$ ($k < S$), the functional $G_1$ equals the effective-horizon
survival integral at horizon $N_{k+1}$. -/
theorem g1Functional_stepWeightVec (F : ℝ → ℝ) (n_s : ℕ → ℕ) {S k : ℕ} (hk : k < S) :
    g1Functional F n_s S (stepWeightVec (k + 1)) =
      effectiveHorizonMaxIntegral F (cumPhaseLen n_s (k + 1) : ℝ) := by
  simp [g1Functional, effectiveHorizonMaxIntegral_def, sum_mul_stepWeightVec n_s hk]

/-- On the step vector $e^{(k+1)}$ ($k < S$), the functional $G_2$ equals the effective-horizon
survival integral at horizon $N_{k+1}$. -/
theorem g2Functional_stepWeightVec (F : ℝ → ℝ) (n_s : ℕ → ℕ) {S k : ℕ} (hk : k < S) :
    g2Functional F n_s S (stepWeightVec (k + 1)) =
      effectiveHorizonMaxIntegral F (cumPhaseLen n_s (k + 1) : ℝ) := by
  simp [g2Functional, effectiveHorizonMaxIntegral_def, prod_scaledCdf_stepWeightVec F n_s hk]

/-- The functionals $G_1$ and $G_2$ coincide on every step weight vector $e^{(k+1)}$ for
$k < S$. -/
theorem g1Functional_stepWeightVec_eq_g2Functional (F : ℝ → ℝ) (n_s : ℕ → ℕ) {S k : ℕ}
    (hk : k < S) :
    g1Functional F n_s S (stepWeightVec (k + 1)) =
      g2Functional F n_s S (stepWeightVec (k + 1)) := by
  rw [g1Functional_stepWeightVec F n_s hk, g2Functional_stepWeightVec F n_s hk]

/-- Pointwise concavity inequality for $u \mapsto 1 - a^u$ along the geometric decomposition of the
effective horizon $B_G = \sum_{k=0}^{S-1} p_k N_{k+1}$. -/
theorem sum_geomDecompWeight_mul_one_sub_rpow_le {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S : ℕ} (hS : 0 < S)
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) {a : ℝ} (ha0 : 0 ≤ a) :
    ∑ k ∈ Finset.range S, geomDecompWeight γ S k * (1 - a ^ (cumPhaseLen n_s (k + 1) : ℝ)) ≤
      1 - a ^ (genEffectiveHorizon γ n_s S) := by
  have hsum_w : ∑ k ∈ Finset.range S, geomDecompWeight γ S k = 1 := sum_geomDecompWeight γ hS
  have hw_nonneg : ∀ k ∈ Finset.range S, 0 ≤ geomDecompWeight γ S k :=
    fun k _ ↦ geomDecompWeight_nonneg hγ0 hγ1 S k
  have hrewrite :
      ∑ k ∈ Finset.range S, geomDecompWeight γ S k * (1 - a ^ (cumPhaseLen n_s (k + 1) : ℝ)) =
        1 - ∑ k ∈ Finset.range S, geomDecompWeight γ S k * a ^ (cumPhaseLen n_s (k + 1) : ℝ) := by
    have h1 :
        ∑ k ∈ Finset.range S, geomDecompWeight γ S k * (1 - a ^ (cumPhaseLen n_s (k + 1) : ℝ)) =
          (∑ k ∈ Finset.range S, geomDecompWeight γ S k) -
            ∑ k ∈ Finset.range S,
              geomDecompWeight γ S k * a ^ (cumPhaseLen n_s (k + 1) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, hsum_w]
  rw [hrewrite]
  refine sub_le_sub_left ?_ 1
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · by_cases hBG : genEffectiveHorizon γ n_s S = 0
    · rw [hBG, Real.rpow_zero]
      have hall :
          ∑ k ∈ Finset.range S,
            geomDecompWeight γ S k * (0 : ℝ) ^ (cumPhaseLen n_s (k + 1) : ℝ) =
              ∑ k ∈ Finset.range S, geomDecompWeight γ S k := by
        have hsum_zero :
            ∑ k ∈ Finset.range S, geomDecompWeight γ S k * (cumPhaseLen n_s (k + 1) : ℝ) = 0 := by
          rw [sum_geomDecompWeight_mul_cumPhaseLen, hBG]
        have hterm_zero : ∀ k ∈ Finset.range S,
            geomDecompWeight γ S k * (cumPhaseLen n_s (k + 1) : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
            mul_nonneg (hw_nonneg k hk) (Nat.cast_nonneg _)).mp hsum_zero
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases mul_eq_zero.mp (hterm_zero k hk) with hwk | hlen
        · simp [hwk]
        · rw [hlen, Real.rpow_zero, mul_one]
      rw [hall, hsum_w]
    · rw [Real.zero_rpow hBG]
      exact Finset.sum_nonneg fun k hk ↦
        mul_nonneg (hw_nonneg k hk) (Real.rpow_nonneg le_rfl _)
  · have hamgm :=
      Real.geom_mean_le_arith_mean_weighted (Finset.range S) (geomDecompWeight γ S)
        (fun k ↦ a ^ (cumPhaseLen n_s (k + 1) : ℝ)) hw_nonneg hsum_w
        (fun k _ ↦ Real.rpow_nonneg (le_of_lt hapos) _)
    have hprod :
        ∏ k ∈ Finset.range S,
          (a ^ (cumPhaseLen n_s (k + 1) : ℝ)) ^ (geomDecompWeight γ S k) =
            a ^ (genEffectiveHorizon γ n_s S) := by
      calc
        ∏ k ∈ Finset.range S,
            (a ^ (cumPhaseLen n_s (k + 1) : ℝ)) ^ (geomDecompWeight γ S k)
          = ∏ k ∈ Finset.range S,
              a ^ (geomDecompWeight γ S k * (cumPhaseLen n_s (k + 1) : ℝ)) := by
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            rw [← Real.rpow_mul (le_of_lt hapos), mul_comm]
        _ = a ^ (∑ k ∈ Finset.range S,
              geomDecompWeight γ S k * (cumPhaseLen n_s (k + 1) : ℝ)) := by
            rw [← Real.rpow_sum_of_pos hapos]
        _ = a ^ (genEffectiveHorizon γ n_s S) := by
            rw [sum_geomDecompWeight_mul_cumPhaseLen]
    rwa [hprod] at hamgm

/-- For $0 \le a \le 1$ and $0 \le b \le B$, we have $0 \le 1 - a^b \le 1 - a^B$. -/
theorem one_sub_rpow_le_one_sub_rpow {a b B : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hbB : b ≤ B) :
    1 - a ^ b ≤ 1 - a ^ B := by
  refine sub_le_sub_left ?_ 1
  rcases eq_or_lt_of_le hb0 with rfl | hbpos
  · rw [Real.rpow_zero]
    exact Real.rpow_le_one ha0 ha1 (le_trans le_rfl hbB)
  · rcases eq_or_lt_of_le ha0 with rfl | hapos
    · have hBpos : 0 < B := lt_of_lt_of_le hbpos hbB
      rw [Real.zero_rpow (ne_of_gt hBpos), Real.zero_rpow (ne_of_gt hbpos)]
    · exact Real.rpow_le_rpow_of_exponent_ge hapos ha1 hbB

/-- If $F$ is monotone on $(0, \infty)$ with values in $[0, 1]$ and $1 - F(z)^B$ is integrable on
$(0, \infty)$, then $1 - F(z)^b$ is integrable on $(0, \infty)$ for every $0 \le b \le B$. -/
theorem integrableOn_one_sub_rpow_of_le {F : ℝ → ℝ} {b B : ℝ}
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ))) (hb0 : 0 ≤ b) (hbB : b ≤ B)
    (hInt : IntegrableOn (fun z ↦ 1 - F z ^ B) (Ioi (0 : ℝ))) :
    IntegrableOn (fun z ↦ 1 - F z ^ b) (Ioi (0 : ℝ)) := by
  have hanti : AntitoneOn (fun z ↦ 1 - F z ^ b) (Ioi (0 : ℝ)) := fun x hx y hy hxy ↦
    sub_le_sub_left (Real.rpow_le_rpow (hF0 x hx) (hFmono hx hy hxy) hb0) 1
  have haesm : AEStronglyMeasurable (fun z ↦ 1 - F z ^ b) (volume.restrict (Ioi (0 : ℝ))) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hanti).aestronglyMeasurable
  refine hInt.mono' haesm ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall ?_))
  intro z hz
  have hnonneg : 0 ≤ 1 - F z ^ b :=
    sub_nonneg.mpr (Real.rpow_le_one (hF0 z hz) (hF1 z hz) hb0)
  rw [Real.norm_of_nonneg hnonneg]
  exact one_sub_rpow_le_one_sub_rpow (hF0 z hz) (hF1 z hz) hb0 hbB

/-- For decay factors in $[0, 1]$, the general effective horizon satisfies
$0 \le B_G \le N_S$. -/
theorem genEffectiveHorizon_nonneg_and_le {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (n_s : ℕ → ℕ) (S : ℕ) :
    0 ≤ genEffectiveHorizon γ n_s S ∧ genEffectiveHorizon γ n_s S ≤ (cumPhaseLen n_s S : ℝ) := by
  refine ⟨Finset.sum_nonneg fun s _ ↦ mul_nonneg (cumDecay_nonneg hγ0 s) (Nat.cast_nonneg _), ?_⟩
  rw [genEffectiveHorizon_def, cumPhaseLen_def, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  simpa using mul_le_mul_of_nonneg_right (cumDecay_le_one hγ0 hγ1 s) (Nat.cast_nonneg (n_s s))

/-- Step 1 of the effective-horizon comparison proof: concavity of $G_1$ along the geometric
decomposition of the cumulative decay vector. -/
theorem sum_geomDecompWeight_mul_g1Functional_le {F : ℝ → ℝ} {γ : ℕ → ℝ} {n_s : ℕ → ℕ} {S : ℕ}
    (hS : 0 < S) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ)))
    (hInt : IntegrableOn (fun z ↦ 1 - F z ^ (cumPhaseLen n_s S : ℝ)) (Ioi (0 : ℝ))) :
    ∑ k ∈ Finset.range S, geomDecompWeight γ S k * g1Functional F n_s S (stepWeightVec (k + 1)) ≤
      effectiveHorizonMaxIntegral F (genEffectiveHorizon γ n_s S) := by
  have hInt_k : ∀ k ∈ Finset.range S,
      IntegrableOn
        (fun z ↦ geomDecompWeight γ S k * (1 - F z ^ (cumPhaseLen n_s (k + 1) : ℝ)))
        (Ioi (0 : ℝ)) := by
    intro k hk
    have hle : (cumPhaseLen n_s (k + 1) : ℝ) ≤ (cumPhaseLen n_s S : ℝ) :=
      Nat.cast_le.mpr (cumPhaseLen_mono n_s (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    exact (integrableOn_one_sub_rpow_of_le hF0 hF1 hFmono (Nat.cast_nonneg _) hle hInt).const_mul _
  have hBG := genEffectiveHorizon_nonneg_and_le hγ0 hγ1 n_s S
  have hInt_BG : IntegrableOn (fun z ↦ 1 - F z ^ (genEffectiveHorizon γ n_s S)) (Ioi (0 : ℝ)) :=
    integrableOn_one_sub_rpow_of_le hF0 hF1 hFmono hBG.1 hBG.2 hInt
  have hrew :
      ∑ k ∈ Finset.range S,
        geomDecompWeight γ S k * g1Functional F n_s S (stepWeightVec (k + 1)) =
          ∫ z in Ioi (0 : ℝ),
            ∑ k ∈ Finset.range S,
              geomDecompWeight γ S k * (1 - F z ^ (cumPhaseLen n_s (k + 1) : ℝ)) := by
    rw [integral_finsetSum (Finset.range S) hInt_k]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [g1Functional_stepWeightVec F n_s (Finset.mem_range.mp hk),
      effectiveHorizonMaxIntegral_def, integral_const_mul]
  rw [hrew, effectiveHorizonMaxIntegral_def]
  refine setIntegral_mono_on (integrable_finsetSum (Finset.range S) hInt_k) hInt_BG
    measurableSet_Ioi fun z hz ↦ ?_
  exact sum_geomDecompWeight_mul_one_sub_rpow_le hS hγ0 hγ1 (hF0 z hz)

/-- Telescoping product expansion $1 - \prod_{s=0}^{S-1} A_s = \sum_{s=0}^{S-1} (\prod_{t < s} A_t)
(1 - A_s)$. -/
theorem one_sub_prod_eq_sum (A : ℕ → ℝ) (S : ℕ) :
    1 - ∏ s ∈ Finset.range S, A s =
      ∑ s ∈ Finset.range S, (∏ t ∈ Finset.range s, A t) * (1 - A s) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← ih]
    ring

/-- If $F$ takes values in $[0, 1]$ on $(0, \infty)$, then `scaledCdf F w z` also lies in $[0, 1]$
for all $w \ge 0$ and $z > 0$. -/
theorem scaledCdf_bounds {F : ℝ → ℝ} (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z)
    (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1) {w z : ℝ} (hw : 0 ≤ w) (hz : z ∈ Ioi (0 : ℝ)) :
    0 ≤ scaledCdf F w z ∧ scaledCdf F w z ≤ 1 := by
  rw [scaledCdf_def]
  split_ifs with hw0
  · exact ⟨zero_le_one, le_rfl⟩
  · have hdiv : z / w ∈ Ioi (0 : ℝ) := div_pos hz (lt_of_le_of_ne hw (Ne.symm hw0))
    exact ⟨hF0 _ hdiv, hF1 _ hdiv⟩

/-- If $F$ is monotone on $(0, \infty)$ with values in $[0, 1]$, then $w \mapsto \mathrm{scaledCdf}
F w z$ is antitone on $[0, \infty)$ for every $z > 0$. -/
theorem scaledCdf_antitone {F : ℝ → ℝ} (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ))) {w₁ w₂ z : ℝ}
    (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) (hz : z ∈ Ioi (0 : ℝ)) :
    scaledCdf F w₂ z ≤ scaledCdf F w₁ z := by
  rw [scaledCdf_def, scaledCdf_def]
  split_ifs with h2 h1 h1'
  · exact le_rfl
  · exact (h1 (le_antisymm (by linarith) hw₁)).elim
  · exact hF1 (z / w₂) (div_pos hz (lt_of_le_of_ne (le_trans hw₁ hw) (Ne.symm h2)))
  · have hw₁' : 0 < w₁ := lt_of_le_of_ne hw₁ (Ne.symm h1')
    have hw₂' : 0 < w₂ := lt_of_lt_of_le hw₁' hw
    exact hFmono (div_pos hz hw₂') (div_pos hz hw₁')
      (div_le_div_of_nonneg_left (le_of_lt hz) hw₁' hw)

/-- Pointwise upper bound on the multistage survival integrand by a sum of phase-wise power
differences. -/
theorem one_sub_prod_scaledCdf_le_sum {F : ℝ → ℝ} {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t)
    (hγ1 : ∀ t, γ t ≤ 1) (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ))) (n_s : ℕ → ℕ) (S : ℕ) {z : ℝ} (hz : z ∈ Ioi (0 : ℝ)) :
    1 - ∏ s ∈ Finset.range S, scaledCdf F (cumDecay γ s) z ^ (n_s s) ≤
      ∑ s ∈ Finset.range S,
        (scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s s) -
          scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s (s + 1))) := by
  rw [one_sub_prod_eq_sum (fun s ↦ scaledCdf F (cumDecay γ s) z ^ (n_s s)) S]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hprod_le :
      ∏ t ∈ Finset.range s, scaledCdf F (cumDecay γ t) z ^ (n_s t) ≤
        scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s s) := by
    calc
      ∏ t ∈ Finset.range s, scaledCdf F (cumDecay γ t) z ^ (n_s t)
        ≤ ∏ t ∈ Finset.range s, scaledCdf F (cumDecay γ s) z ^ (n_s t) := by
          refine Finset.prod_le_prod₀
            (fun t _ ↦ pow_nonneg (scaledCdf_bounds hF0 hF1 (cumDecay_nonneg hγ0 t) hz).1 _)
            (fun t ht ↦ ?_)
          have hle : cumDecay γ s ≤ cumDecay γ t :=
            cumDecay_antitone hγ0 hγ1 (le_of_lt (Finset.mem_range.mp ht))
          exact pow_le_pow_left₀
            (scaledCdf_bounds hF0 hF1 (cumDecay_nonneg hγ0 t) hz).1
            (scaledCdf_antitone hF1 hFmono (cumDecay_nonneg hγ0 s) hle hz) _
      _ = scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s s) := by
          rw [cumPhaseLen_def, Finset.prod_pow_eq_pow_sum]
  have hsub_nonneg : 0 ≤ 1 - scaledCdf F (cumDecay γ s) z ^ (n_s s) :=
    sub_nonneg.mpr (pow_le_one₀ (scaledCdf_bounds hF0 hF1 (cumDecay_nonneg hγ0 s) hz).1
      (scaledCdf_bounds hF0 hF1 (cumDecay_nonneg hγ0 s) hz).2)
  calc
    (∏ t ∈ Finset.range s, scaledCdf F (cumDecay γ t) z ^ (n_s t)) *
        (1 - scaledCdf F (cumDecay γ s) z ^ (n_s s))
      ≤ scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s s) *
          (1 - scaledCdf F (cumDecay γ s) z ^ (n_s s)) :=
        mul_le_mul_of_nonneg_right hprod_le hsub_nonneg
    _ = scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s s) -
          scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s (s + 1)) := by
        rw [cumPhaseLen_succ, pow_add]; ring

/-- Change-of-variables integrability for $z \mapsto 1 - \mathrm{scaledCdf}\ F\ w\ z^N$ on
$(0, \infty)$. -/
theorem integrableOn_one_sub_scaledCdf_pow {F : ℝ → ℝ} {w : ℝ} (hw : 0 ≤ w) {N : ℕ}
    (hInt : IntegrableOn (fun z ↦ 1 - F z ^ (N : ℝ)) (Ioi (0 : ℝ))) :
    IntegrableOn (fun z ↦ 1 - scaledCdf F w z ^ N) (Ioi (0 : ℝ)) := by
  rcases eq_or_lt_of_le hw with rfl | hwpos
  · simp [scaledCdf_zero]
  · have hInt_nat : IntegrableOn (fun z ↦ 1 - F z ^ N) (Ioi (0 : ℝ)) := by
      simpa only [Real.rpow_natCast] using hInt
    have hcomp : IntegrableOn (fun z ↦ 1 - F (w⁻¹ * z) ^ N) (Ioi (0 : ℝ)) := by
      rw [integrableOn_Ioi_comp_mul_left_iff (fun z ↦ 1 - F z ^ N) 0 (inv_pos.mpr hwpos),
        mul_zero]
      exact hInt_nat
    have heq : (fun z ↦ 1 - scaledCdf F w z ^ N) = (fun z ↦ 1 - F (w⁻¹ * z) ^ N) := by
      ext z; rw [scaledCdf_of_ne_zero F (ne_of_gt hwpos), div_eq_inv_mul]
    rwa [heq]

/-- Change-of-variables identity $\int_0^\infty (1 - \mathrm{scaledCdf}\ F\ w\ z^N)\,dz =
w \int_0^\infty (1 - F(z)^N)\,dz$ for $w \ge 0$. -/
theorem setIntegral_one_sub_scaledCdf_pow (F : ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) (N : ℕ) :
    ∫ z in Ioi (0 : ℝ), (1 - scaledCdf F w z ^ N) =
      w * effectiveHorizonMaxIntegral F (N : ℝ) := by
  rcases eq_or_lt_of_le hw with rfl | hwpos
  · simp [scaledCdf_zero]
  · have heq : (fun z ↦ 1 - scaledCdf F w z ^ N) = (fun z ↦ 1 - F (w⁻¹ * z) ^ N) := by
      ext z; rw [scaledCdf_of_ne_zero F (ne_of_gt hwpos), div_eq_inv_mul]
    rw [heq]
    have hchg := integral_comp_mul_left_Ioi (fun z ↦ 1 - F z ^ N) 0 (inv_pos.mpr hwpos)
    rw [mul_zero, inv_inv, smul_eq_mul] at hchg
    rw [hchg, effectiveHorizonMaxIntegral_def]
    simp_rw [Real.rpow_natCast]

/-- Step 2 of the effective-horizon comparison proof: upper bound on `decayedMaxIntegral` by the
geometric convex combination of the step-vector values of $G_2$. -/
theorem decayedMaxIntegral_le_sum_geomDecompWeight_mul {F : ℝ → ℝ} {γ : ℕ → ℝ} {n_s : ℕ → ℕ}
    {S : ℕ} (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ)))
    (hInt : IntegrableOn (fun z ↦ 1 - F z ^ (cumPhaseLen n_s S : ℝ)) (Ioi (0 : ℝ))) :
    decayedMaxIntegral F γ n_s S ≤
      ∑ k ∈ Finset.range S,
        geomDecompWeight γ S k * g2Functional F n_s S (stepWeightVec (k + 1)) := by
  have hInt_s : ∀ s ≤ S,
      IntegrableOn (fun z ↦ 1 - F z ^ (cumPhaseLen n_s s : ℝ)) (Ioi (0 : ℝ)) := fun s hs ↦
    integrableOn_one_sub_rpow_of_le hF0 hF1 hFmono (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (cumPhaseLen_mono n_s hs)) hInt
  have hInt_diff : ∀ s ∈ Finset.range S,
      IntegrableOn
        (fun z ↦
          scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s s) -
            scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s (s + 1)))
        (Ioi (0 : ℝ)) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have h1 := integrableOn_one_sub_scaledCdf_pow (cumDecay_nonneg hγ0 s)
      (hInt_s (s + 1) (Nat.succ_le_of_lt hs))
    have h2 := integrableOn_one_sub_scaledCdf_pow (cumDecay_nonneg hγ0 s)
      (hInt_s s (le_of_lt hs))
    refine (h1.sub h2).congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]; ring
  have hmono :
      decayedMaxIntegral F γ n_s S ≤
        ∫ z in Ioi (0 : ℝ),
          ∑ s ∈ Finset.range S,
            (scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s s) -
              scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s (s + 1))) := by
    rw [decayedMaxIntegral_def]
    refine setIntegral_mono_of_nonneg (fun z hz ↦ ?_)
      (fun z hz ↦ one_sub_prod_scaledCdf_le_sum hγ0 hγ1 hF0 hF1 hFmono n_s S hz)
      (integrable_finsetSum (Finset.range S) hInt_diff)
    exact sub_nonneg.mpr (Finset.prod_le_one₀
      (fun s _ ↦ pow_nonneg (scaledCdf_bounds hF0 hF1 (cumDecay_nonneg hγ0 s) hz).1 _)
      (fun s _ ↦ pow_le_one₀ (scaledCdf_bounds hF0 hF1 (cumDecay_nonneg hγ0 s) hz).1
        (scaledCdf_bounds hF0 hF1 (cumDecay_nonneg hγ0 s) hz).2))
  refine le_trans hmono (le_of_eq ?_)
  rw [integral_finsetSum (Finset.range S) hInt_diff]
  have hterm : ∀ s ∈ Finset.range S,
      (∫ z in Ioi (0 : ℝ),
        (scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s s) -
          scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s (s + 1)))) =
        cumDecay γ s *
          (effectiveHorizonMaxIntegral F (cumPhaseLen n_s (s + 1) : ℝ) -
            effectiveHorizonMaxIntegral F (cumPhaseLen n_s s : ℝ)) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have h1 := integrableOn_one_sub_scaledCdf_pow (cumDecay_nonneg hγ0 s)
      (hInt_s (s + 1) (Nat.succ_le_of_lt hs))
    have h2 := integrableOn_one_sub_scaledCdf_pow (cumDecay_nonneg hγ0 s)
      (hInt_s s (le_of_lt hs))
    have heq :
        (fun z ↦
          scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s s) -
            scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s (s + 1))) =
          (fun z ↦
            (1 - scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s (s + 1))) -
              (1 - scaledCdf F (cumDecay γ s) z ^ (cumPhaseLen n_s s))) := by
      ext z; ring
    rw [heq, integral_sub h1 h2,
      setIntegral_one_sub_scaledCdf_pow F (cumDecay_nonneg hγ0 s) (cumPhaseLen n_s (s + 1)),
      setIntegral_one_sub_scaledCdf_pow F (cumDecay_nonneg hγ0 s) (cumPhaseLen n_s s)]
    ring
  rw [Finset.sum_congr rfl hterm,
    ← sum_geomDecompWeight_mul_sum_range γ
      (fun s ↦
        effectiveHorizonMaxIntegral F (cumPhaseLen n_s (s + 1) : ℝ) -
          effectiveHorizonMaxIntegral F (cumPhaseLen n_s s : ℝ)) S]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [g2Functional_stepWeightVec F n_s (Finset.mem_range.mp hk)]
  congr 1
  rw [Finset.sum_range_sub (fun s ↦ effectiveHorizonMaxIntegral F (cumPhaseLen n_s s : ℝ)) (k + 1)]
  have hzero : effectiveHorizonMaxIntegral F (cumPhaseLen n_s 0 : ℝ) = 0 := by
    simp [effectiveHorizonMaxIntegral_def]
  rw [hzero, sub_zero]

/-- General multistage effective-horizon comparison theorem: for any $S \ge 1$, phase lengths
$n_s$, decay factors $\gamma_t \in [0, 1]$, and cumulative distribution function $F$ on
$(0, \infty)$ with finite horizon-$N_S$ maximum integral, the decayed multistage survival integral
is bounded above by the stationary effective-horizon survival integral at horizon $B_G$. -/
theorem decayedMaxIntegral_le_effectiveHorizonMaxIntegral {F : ℝ → ℝ} {γ : ℕ → ℝ} {n_s : ℕ → ℕ}
    {S : ℕ} (hS : 0 < S) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ)))
    (hInt : IntegrableOn (fun z ↦ 1 - F z ^ (cumPhaseLen n_s S : ℝ)) (Ioi (0 : ℝ))) :
    decayedMaxIntegral F γ n_s S ≤
      effectiveHorizonMaxIntegral F (genEffectiveHorizon γ n_s S) := by
  calc
    decayedMaxIntegral F γ n_s S
      ≤ ∑ k ∈ Finset.range S,
          geomDecompWeight γ S k * g2Functional F n_s S (stepWeightVec (k + 1)) :=
        decayedMaxIntegral_le_sum_geomDecompWeight_mul hγ0 hγ1 hF0 hF1 hFmono hInt
    _ = ∑ k ∈ Finset.range S,
          geomDecompWeight γ S k * g1Functional F n_s S (stepWeightVec (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [g1Functional_stepWeightVec_eq_g2Functional F n_s (Finset.mem_range.mp hk)]
    _ ≤ effectiveHorizonMaxIntegral F (genEffectiveHorizon γ n_s S) :=
        sum_geomDecompWeight_mul_g1Functional_le hS hγ0 hγ1 hF0 hF1 hFmono hInt

/-- Canonical common-decay, equal-length effective-horizon comparison theorem: for $S \ge 1$ phases
of equal length $m$ and common decay factor $g \in [0, 1]$, the decayed survival integral is
bounded above by the effective-horizon survival integral at horizon
$B = \sum_{s=0}^{S-1} g^s m$. -/
theorem canonical_decayedMaxIntegral_le_effectiveHorizonMaxIntegral {F : ℝ → ℝ} {g : ℝ}
    {S m : ℕ} (hS : 0 < S) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hF0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ F z) (hF1 : ∀ z ∈ Ioi (0 : ℝ), F z ≤ 1)
    (hFmono : MonotoneOn F (Ioi (0 : ℝ)))
    (hInt : IntegrableOn (fun z ↦ 1 - F z ^ ((S * m : ℕ) : ℝ)) (Ioi (0 : ℝ))) :
    decayedMaxIntegral F (fun _ ↦ g) (fun _ ↦ m) S ≤
      effectiveHorizonMaxIntegral F (canonicalEffectiveHorizon g S m) := by
  rw [← genEffectiveHorizon_canonical]
  refine decayedMaxIntegral_le_effectiveHorizonMaxIntegral hS (fun _ ↦ hg0) (fun _ ↦ hg1)
    hF0 hF1 hFmono ?_
  simpa [cumPhaseLen_const] using hInt

/-- Concrete general multistage effective-horizon comparison theorem for the cumulative
distribution function `ProbabilityTheory.cdf μ` of a measure $\mu$ on $\mathbb{R}$. -/
theorem decayedMaxIntegral_cdf_le_effectiveHorizonMaxIntegral (μ : Measure ℝ) {γ : ℕ → ℝ}
    {n_s : ℕ → ℕ} {S : ℕ} (hS : 0 < S) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hInt :
      IntegrableOn (fun z ↦ 1 - ProbabilityTheory.cdf μ z ^ (cumPhaseLen n_s S : ℝ))
        (Ioi (0 : ℝ))) :
    decayedMaxIntegral (ProbabilityTheory.cdf μ) γ n_s S ≤
      effectiveHorizonMaxIntegral (ProbabilityTheory.cdf μ) (genEffectiveHorizon γ n_s S) :=
  decayedMaxIntegral_le_effectiveHorizonMaxIntegral hS hγ0 hγ1
    (fun z _ ↦ ProbabilityTheory.cdf_nonneg μ z)
    (fun z _ ↦ ProbabilityTheory.cdf_le_one μ z)
    ((ProbabilityTheory.monotone_cdf μ).monotoneOn (Ioi (0 : ℝ))) hInt

/-- Concrete canonical effective-horizon comparison theorem for the cumulative distribution
function `ProbabilityTheory.cdf μ` of a measure $\mu$ on $\mathbb{R}$. -/
theorem canonical_decayedMaxIntegral_cdf_le_effectiveHorizonMaxIntegral (μ : Measure ℝ) {g : ℝ}
    {S m : ℕ} (hS : 0 < S) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hInt :
      IntegrableOn (fun z ↦ 1 - ProbabilityTheory.cdf μ z ^ ((S * m : ℕ) : ℝ))
        (Ioi (0 : ℝ))) :
    decayedMaxIntegral (ProbabilityTheory.cdf μ) (fun _ ↦ g) (fun _ ↦ m) S ≤
      effectiveHorizonMaxIntegral (ProbabilityTheory.cdf μ) (canonicalEffectiveHorizon g S m) :=
  canonical_decayedMaxIntegral_le_effectiveHorizonMaxIntegral hS hg0 hg1
    (fun z _ ↦ ProbabilityTheory.cdf_nonneg μ z)
    (fun z _ ↦ ProbabilityTheory.cdf_le_one μ z)
    ((ProbabilityTheory.monotone_cdf μ).monotoneOn (Ioi (0 : ℝ))) hInt

/-! ### Layer-cake CDF survival-integral representations for tail moments and prophet maxima -/

/-- For an integrable a.e.-nonnegative random variable $f$ on a finite measure space, the
tail-measure function $t \mapsto \mu_{\mathbb{R}}\{\omega : t < f(\omega)\}$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_measureReal_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_int : Integrable f μ) (hf_nn : 0 ≤ᵐ[μ] f) :
    IntegrableOn (fun t : ℝ ↦ μ.real {ω | t < f ω}) (Ioi (0 : ℝ)) := by
  have hanti : Antitone (fun t : ℝ ↦ μ.real {ω | t < f ω}) := fun t₁ t₂ hle ↦
    measureReal_mono (fun _ h ↦ lt_of_le_of_lt hle h)
  refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
  have hcongr :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (μ.real {ω | t < f ω}) =
        ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < f ω} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    exact ofReal_measureReal
  rw [hcongr, ← lintegral_eq_lintegral_meas_lt μ hf_nn hf_int.aemeasurable]
  exact hf_int.lintegral_lt_top

/-- On a probability space, the tail probability $\mu_{\mathbb{R}}\{\omega : z < Y_0(\omega)\}$ of a
measurable random variable $Y_0$ equals $1 - F_{Y_0}(z)$. -/
theorem measureReal_gt_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y₀ : Ω → ℝ} (hY₀_meas : Measurable Y₀) (z : ℝ) :
    μ.real {ω | z < Y₀ ω} = 1 - ProbabilityTheory.cdf (μ.map Y₀) z := by
  have : IsProbabilityMeasure (μ.map Y₀) :=
    (Measure.isProbabilityMeasure_map_iff hY₀_meas.aemeasurable).mpr inferInstance
  have hcompl : {ω | z < Y₀ ω} = {ω | Y₀ ω ≤ z}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le hY₀_meas measurable_const),
    ProbabilityTheory.cdf_eq_real (μ.map Y₀) z,
    map_measureReal_apply hY₀_meas measurableSet_Iic]
  rfl

/-- If $Y_0 \ge 0$ is measurable and integrable and $\alpha_1 \ge 0$, then
$\omega \mapsto \max(Y_0(\omega) - \alpha_1, 0)$ is integrable. -/
theorem integrable_max_sub_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y₀ : Ω → ℝ} (hY₀_meas : Measurable Y₀) (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω)
    (hY₀_int : Integrable Y₀ μ) {α₁ : ℝ} (hα₁ : 0 ≤ α₁) :
    Integrable (fun ω ↦ max (Y₀ ω - α₁) 0) μ := by
  refine hY₀_int.mono' ((hY₀_meas.sub measurable_const).max measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ hα₁) (hY₀_nn ω)

/-- For a nonnegative integrable random variable $Y_0$ on a probability space and $\alpha_1 \ge 0$,
the survival function $z \mapsto 1 - F_{Y_0}(z)$ is integrable on $(\alpha_1, \infty)$. -/
theorem integrableOn_one_sub_cdf_Ioi {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y₀ : Ω → ℝ} (hY₀_meas : Measurable Y₀)
    (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω) (hY₀_int : Integrable Y₀ μ) {α₁ : ℝ} (hα₁ : 0 ≤ α₁) :
    IntegrableOn (fun z ↦ 1 - ProbabilityTheory.cdf (μ.map Y₀) z) (Ioi α₁) := by
  have hInt0 : IntegrableOn (fun z ↦ 1 - ProbabilityTheory.cdf (μ.map Y₀) z) (Ioi (0 : ℝ)) := by
    refine (integrableOn_measureReal_gt hY₀_int (Eventually.of_forall hY₀_nn)).congr_fun
      (fun z _ ↦ ?_) measurableSet_Ioi
    exact measureReal_gt_eq_one_sub_cdf μ hY₀_meas z
  exact hInt0.mono_set (Ioi_subset_Ioi hα₁)

/-- Layer-cake CDF identity for the truncated tail expectation:
$\mathbb{E}[\max(Y_0 - \alpha_1, 0)] = \int_{\alpha_1}^\infty (1 - F_{Y_0}(z))\,dz$ for a
nonnegative integrable random variable $Y_0$ and threshold $\alpha_1 \ge 0$. -/
theorem integral_max_sub_eq_setIntegral_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y₀ : Ω → ℝ} (hY₀_meas : Measurable Y₀)
    (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω) (hY₀_int : Integrable Y₀ μ) {α₁ : ℝ} (hα₁ : 0 ≤ α₁) :
    (∫ ω, max (Y₀ ω - α₁) 0 ∂μ) =
      ∫ z in Ioi α₁, (1 - ProbabilityTheory.cdf (μ.map Y₀) z) := by
  have hInt_max : Integrable (fun ω ↦ max (Y₀ ω - α₁) 0) μ :=
    integrable_max_sub_of_nonneg hY₀_meas hY₀_nn hY₀_int hα₁
  rw [hInt_max.integral_eq_integral_meas_lt (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  have hshift :
      (∫ t in Ioi (0 : ℝ), μ.real {ω | t < max (Y₀ ω - α₁) 0}) =
        ∫ t in Ioi (0 : ℝ), (1 - ProbabilityTheory.cdf (μ.map Y₀) (t + α₁)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hset : {ω | t < max (Y₀ ω - α₁) 0} = {ω | t + α₁ < Y₀ ω} := by
      ext ω
      simp only [mem_ofPred_eq, lt_max_iff]
      have hnot : ¬ t < 0 := not_lt.mpr (le_of_lt ht)
      simp only [hnot, or_false]
      constructor <;> intro h <;> linarith
    rw [hset, measureReal_gt_eq_one_sub_cdf μ hY₀_meas (t + α₁)]
  rw [hshift, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  let g : ℝ → ℝ := (Ioi α₁).indicator (fun z ↦ 1 - ProbabilityTheory.cdf (μ.map Y₀) z)
  have hcomp :
      (Ioi (0 : ℝ)).indicator (fun t ↦ 1 - ProbabilityTheory.cdf (μ.map Y₀) (t + α₁)) =
        fun t ↦ g (t + α₁) := by
    ext t
    simp only [g, indicator]
    have hiff : (0 : ℝ) < t ↔ α₁ < t + α₁ := by
      constructor <;> intro h <;> linarith
    by_cases ht : (0 : ℝ) < t
    · have ht' : α₁ < t + α₁ := hiff.mp ht
      simp [mem_Ioi, ht, ht']
    · have ht' : ¬ α₁ < t + α₁ := fun h ↦ ht (hiff.mpr h)
      simp [mem_Ioi, ht, ht']
  rw [hcomp]
  exact (measurePreserving_add_right volume α₁).integral_comp
    (MeasurableEquiv.addRight α₁).measurableEmbedding g

/-- If each stage reward $X_i$ ($i < m$) is measurable, then the offline prophet maximum
`prophetMax X m` is measurable. -/
theorem measurable_prophetMax {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {m : ℕ}
    (hX : ∀ i < m, Measurable (X i)) :
    Measurable (prophetMax X m) := by
  induction m with
  | zero =>
    have heq : prophetMax X 0 = fun _ ↦ (0 : ℝ) := by ext ω; exact prophetMax_zero X ω
    rw [heq]; exact measurable_const
  | succ m ih =>
    have heq : prophetMax X (m + 1) = fun ω ↦ max (prophetMax X m ω) (X m ω) := by
      ext ω; exact prophetMax_succ X m ω
    rw [heq]
    exact (ih fun i hi ↦ hX i (Nat.lt_succ_of_lt hi)).max (hX m (Nat.lt_succ_self m))

/-- If each stage reward $X_i$ ($i < m$) is integrable, then the offline prophet maximum
`prophetMax X m` is integrable. -/
theorem integrable_prophetMax {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {m : ℕ} (hX : ∀ i < m, Integrable (X i) μ) :
    Integrable (prophetMax X m) μ := by
  induction m with
  | zero =>
    have heq : prophetMax X 0 = fun _ ↦ (0 : ℝ) := by ext ω; exact prophetMax_zero X ω
    rw [heq]; exact integrable_zero _ _ μ
  | succ m ih =>
    have heq : prophetMax X (m + 1) = fun ω ↦ max (prophetMax X m ω) (X m ω) := by
      ext ω; exact prophetMax_succ X m ω
    rw [heq]
    exact (ih fun i hi ↦ hX i (Nat.lt_succ_of_lt hi)).sup (hX m (Nat.lt_succ_self m))

/-- For $z \ge 0$, the offline prophet maximum over horizon $m$ is at most $z$ if and only if
every stage reward $X_i(\omega)$ ($i < m$) is at most $z$. -/
theorem prophetMax_le_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (ω : Ω) :
    prophetMax X m ω ≤ z ↔ ∀ i ∈ Finset.range m, X i ω ≤ z := by
  induction m with
  | zero =>
    simp [hz]
  | succ m ih =>
    rw [prophetMax_succ, max_le_iff, ih]
    constructor
    · rintro ⟨hle, hm⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hi) with hlt | rfl
      · exact hle i (Finset.mem_range.mpr hlt)
      · exact hm
    · intro hall
      refine ⟨fun i hi ↦ hall i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))),
        hall m (Finset.mem_range.mpr (Nat.lt_succ_self m))⟩

/-- For a stage $i \in \mathcal{T}_s$ ($s < S$) and $z > 0$, the CDF value
$\mu_{\mathbb{R}}\{\omega : \Gamma_s Y_i(\omega) \le z\}$ of the decayed reward equals
`scaledCdf (ProbabilityTheory.cdf (μ.map (Y 0))) (cumDecay γ s) z`. -/
theorem measureReal_decayedReward_le_eq_scaledCdf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t)
    {n_s : ℕ → ℕ} {S s i : ℕ} (hs : s < S) (hi : i ∈ phaseInterval n_s s)
    {z : ℝ} (hz : z ∈ Ioi (0 : ℝ)) :
    μ.real {ω | decayedReward γ n_s S Y i ω ≤ z} =
      scaledCdf (ProbabilityTheory.cdf (μ.map (Y 0))) (cumDecay γ s) z := by
  have : IsProbabilityMeasure (μ.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hY_meas 0).aemeasurable).mpr inferInstance
  have hset_eq :
      {ω | decayedReward γ n_s S Y i ω ≤ z} = {ω | cumDecay γ s * Y i ω ≤ z} := by
    ext ω
    simp only [mem_ofPred_eq, decayedReward_of_mem_phaseInterval γ Y ω hi hs]
  rw [hset_eq, scaledCdf_def]
  split_ifs with hw0
  · have huniv : {ω : Ω | cumDecay γ s * Y i ω ≤ z} = univ := by
      ext ω; simp [hw0, le_of_lt hz]
    rw [huniv, probReal_univ]
  · have hwpos : 0 < cumDecay γ s :=
      lt_of_le_of_ne (cumDecay_nonneg hγ0 s) (Ne.symm hw0)
    have hpre : {ω : Ω | cumDecay γ s * Y i ω ≤ z} = Y i ⁻¹' Iic (z / cumDecay γ s) := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_Iic, le_div_iff₀' hwpos]
    rw [hpre, ProbabilityTheory.cdf_eq_real (μ.map (Y 0)) (z / cumDecay γ s),
      map_measureReal_apply (hY_meas 0) measurableSet_Iic, measureReal_def, measureReal_def,
      (hY_ident i).measure_mem_eq measurableSet_Iic]

/-- On a probability space, for mutually independent identically distributed stage rewards $Y_i$ and
$z > 0$, the exceedance probability $\mu_{\mathbb{R}}\{\omega : z < \max_{i < N_S} X_i(\omega)\}$
equals $1 - \prod_{s=0}^{S-1} F_{Y_0}(z / \Gamma_s)^{n_s}$. -/
theorem measureReal_gt_prophetMax_decayedReward {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t)
    (n_s : ℕ → ℕ) (S : ℕ) {z : ℝ} (hz : z ∈ Ioi (0 : ℝ)) :
    μ.real {ω | z < prophetMax (decayedReward γ n_s S Y) (cumPhaseLen n_s S) ω} =
      1 -
        ∏ s ∈ Finset.range S,
          scaledCdf (ProbabilityTheory.cdf (μ.map (Y 0))) (cumDecay γ s) z ^ (n_s s) := by
  let X := decayedReward γ n_s S Y
  let n := cumPhaseLen n_s S
  have hX_meas : ∀ i < n, Measurable (X i) := fun i _ ↦ (hY_meas i).const_mul _
  have hcompl :
      {ω | z < prophetMax X n ω} = {ω | prophetMax X n ω ≤ z}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl,
    probReal_compl_eq_one_sub (measurableSet_le (measurable_prophetMax hX_meas) measurable_const)]
  congr 1
  have hInter :
      {ω | prophetMax X n ω ≤ z} =
        ⋂ i ∈ Finset.range n, Y i ⁻¹' {y : ℝ | stageDecay γ n_s S i * y ≤ z} := by
    ext ω
    simp only [mem_ofPred_eq, prophetMax_le_iff X n (le_of_lt hz), mem_iInter, mem_preimage, X,
      decayedReward_def]
  have hind :=
    hY_indep.measure_inter_preimage_eq_mul (Finset.range n)
      (sets := fun i ↦ {y : ℝ | stageDecay γ n_s S i * y ≤ z})
      (fun i _ ↦ measurableSet_le (measurable_const.mul measurable_id) measurable_const)
  rw [hInter, measureReal_def, hind, ENNReal.toReal_prod]
  have hprod_eq :
      ∏ i ∈ Finset.range n, (μ (Y i ⁻¹' {y : ℝ | stageDecay γ n_s S i * y ≤ z})).toReal =
        ∏ i ∈ Finset.range n, μ.real {ω | X i ω ≤ z} := rfl
  rw [hprod_eq, ← biUnion_phaseInterval n_s S,
    Finset.prod_biUnion (fun s _ t _ hst ↦ disjoint_phaseInterval n_s hst)]
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  have hinner :
      ∏ i ∈ phaseInterval n_s s, μ.real {ω | X i ω ≤ z} =
        ∏ _i ∈ phaseInterval n_s s,
          scaledCdf (ProbabilityTheory.cdf (μ.map (Y 0))) (cumDecay γ s) z := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact measureReal_decayedReward_le_eq_scaledCdf μ hY_ident hY_meas hγ0
      (Finset.mem_range.mp hs) hi hz
  rw [hinner, Finset.prod_const, card_phaseInterval]

/-- Layer-cake and mutual-independence representation of the expected offline prophet maximum:
for mutually independent, identically distributed, nonnegative, integrable base rewards $Y_i$ and
nonnegative decay factors $\gamma_t \ge 0$,
$\mathbb{E}[\max_{i < N_S} X_i] = \int_0^\infty \bigl(1 - \prod_{s=0}^{S-1}
F_{Y_0}(z / \Gamma_s)^{n_s}\bigr)\,dz$. -/
theorem expectedProphetMax_decayedReward_eq_decayedMaxIntegral_cdf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY0_int : Integrable (Y 0) μ)
    {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) (n_s : ℕ → ℕ) (S : ℕ) :
    expectedProphetMax μ (decayedReward γ n_s S Y) (cumPhaseLen n_s S) =
      decayedMaxIntegral (ProbabilityTheory.cdf (μ.map (Y 0))) γ n_s S := by
  have hX_int : ∀ i < cumPhaseLen n_s S, Integrable (decayedReward γ n_s S Y i) μ := by
    intro i _
    exact ((hY_ident i).symm.integrable_snd hY0_int).const_mul _
  have hmax_int : Integrable (prophetMax (decayedReward γ n_s S Y) (cumPhaseLen n_s S)) μ :=
    integrable_prophetMax hX_int
  rw [expectedProphetMax_def,
    hmax_int.integral_eq_integral_meas_lt (Eventually.of_forall (prophetMax_nonneg _ _)),
    decayedMaxIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  exact measureReal_gt_prophetMax_decayedReward μ hY_indep hY_ident hY_meas hγ0 n_s S hz

/-- For mutually independent, identically distributed, integrable base rewards $Y_i$ on a
probability space, the horizon-$N_S$ stationary survival integrand
$z \mapsto 1 - F_{Y_0}(z)^{N_S}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_one_sub_cdf_rpow_of_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY_indep : ProbabilityTheory.iIndepFun Y μ)
    (hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY0_int : Integrable (Y 0) μ)
    (n_s : ℕ → ℕ) (S : ℕ) :
    IntegrableOn
      (fun z ↦ 1 - ProbabilityTheory.cdf (μ.map (Y 0)) z ^ (cumPhaseLen n_s S : ℝ))
      (Ioi (0 : ℝ)) := by
  let γ1 : ℕ → ℝ := fun _ ↦ 1
  have hX_int : ∀ i < cumPhaseLen n_s S, Integrable (decayedReward γ1 n_s S Y i) μ := by
    intro i _
    exact ((hY_ident i).symm.integrable_snd hY0_int).const_mul _
  have hmax_int : Integrable (prophetMax (decayedReward γ1 n_s S Y) (cumPhaseLen n_s S)) μ :=
    integrable_prophetMax hX_int
  have hInt_meas :=
    integrableOn_measureReal_gt hmax_int (Eventually.of_forall (prophetMax_nonneg _ _))
  refine hInt_meas.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [measureReal_gt_prophetMax_decayedReward μ hY_indep hY_ident hY_meas
    (γ := γ1) (fun _ ↦ zero_le_one) n_s S hz]
  congr 1
  have hprod :
      ∏ s ∈ Finset.range S,
        scaledCdf (ProbabilityTheory.cdf (μ.map (Y 0))) (cumDecay γ1 s) z ^ (n_s s) =
        ProbabilityTheory.cdf (μ.map (Y 0)) z ^ (cumPhaseLen n_s S) := by
    rw [cumPhaseLen_def, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp [γ1, cumDecay_const, scaledCdf_one]
  rw [hprod, Real.rpow_natCast]

end Papers.arxiv_2606_30118
