module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38725.Codes
public import Papers.arxiv_2609_38725.SeparateCoding

import Papers.arxiv_2609_38725.NonasymptoticAchievability
import Papers.arxiv_2609_38725.NonasymptoticConverse
import Papers.arxiv_2609_38725.SemiAsymptoticConverse
import Papers.arxiv_2609_38725.SphericalCap
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Operational Blocklengths, Finite-Blocklength Orderings, and Monotonicity

Non-asymptotic achievable, converse, optimal, normal-approximation, and optimized-SSCC source
blocklengths and rates for Gaussian sources over block erasure channels (`arXiv:2609.38725v2`)
under standard Lean axioms:

1. **Operational blocklengths and rates**: definitions of $k_A(n)$ (`achievableBlocklength`),
   $k_C(n)$ (`converseBlocklength`), $k^\star(n)$ (`optBlocklength`), deterministic
   `optDeterministicBlocklength`, normal approximation $\widetilde{k}(n)$
   (`normalApproxBlocklength`), symmetrized SSCC optimum $k_A^{\mathrm{sep}}(n)$
   (`ssccOptBlocklength`), and their corresponding rates $R = k / n$.
2. **`BddAbove` guards and finite-blocklength ordering**: proofs that every operational blocklength
   set is bounded above for `σ > 0`, `d ∈ (0, σ^2)`, `ε ∈ (0, 1)`, and `p_i ∈ [0, 1]`, yielding
   $k_A(n) \le k_{\mathrm{det}}^\star(n) \le k^\star(n) \le k_C(n)$ and
   $k_A^{\mathrm{sep}}(n) \le k^\star(n)$ (with matching rate inequalities).
3. **Channel-blocklength monotonicity and rate non-monotonicity**: antitonicity of
   `nonasymptoticConverseBound` in `n` for any fixed sequence $p : \mathbb{N} \to [0, 1]$,
   monotonicity of $k_C(n)$ in `n`, and an explicit counterexample showing $R_C(n) = k_C(n)/n$
   need not be nondecreasing.

## Main declarations

- `Papers.arxiv_2609_38725.achievableBlocklength`,
  `Papers.arxiv_2609_38725.converseBlocklength`,
  `Papers.arxiv_2609_38725.optBlocklength`,
  `Papers.arxiv_2609_38725.optDeterministicBlocklength`,
  `Papers.arxiv_2609_38725.normalApproxBlocklength`,
  `Papers.arxiv_2609_38725.ssccOptBlocklength`
- `Papers.arxiv_2609_38725.achievableRate`, `Papers.arxiv_2609_38725.converseRate`,
  `Papers.arxiv_2609_38725.optRate`, `Papers.arxiv_2609_38725.normalApproxRate`,
  `Papers.arxiv_2609_38725.ssccOptRate`
- `Papers.arxiv_2609_38725.achievableBlocklength_le_optDeterministicBlocklength`,
  `Papers.arxiv_2609_38725.optBlocklength_le_converseBlocklength`,
  `Papers.arxiv_2609_38725.ssccOptBlocklength_le_optBlocklength`
- `Papers.arxiv_2609_38725.nonasymptoticConverseBound_succ_le`,
  `Papers.arxiv_2609_38725.converseBlocklength_mono`,
  `Papers.arxiv_2609_38725.converseRate_not_monotone`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section VI, Numerical Evaluation (`\label{sec:numerical-evaluation}`, L1677–1756).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

private lemma nat_sSup_le_sSup_of_subset {S T : Set ℕ} (hT : BddAbove T) (hsub : S ⊆ T) :
    sSup S ≤ sSup T := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [csSup_empty]
  · exact csSup_le_csSup hT hne hsub

private lemma gaussianRateDistortion_pos {σ d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) : 0 < gaussianRateDistortion σ d := by
  rw [gaussianRateDistortion_of_lt hd.1 hd.2]
  have h1 : 1 < σ ^ 2 / d := (one_lt_div hd.1).mpr hd.2
  exact mul_pos (by norm_num) (Real.log_pos h1)

/-! ### 1. Operational blocklengths and rates -/

/-- Largest source blocklength $k_A(n) = \sup\{k \ge 1 : A_n(k) \le \epsilon\}$ certified by the
non-asymptotic achievability bound (`sSup ∅ = 0`). -/
def achievableBlocklength (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ nonasymptoticAchievabilityBound m n k p σ d ≤ ε}

lemma achievableBlocklength_def (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    achievableBlocklength m n p σ d ε =
      sSup {k : ℕ | 1 ≤ k ∧ nonasymptoticAchievabilityBound m n k p σ d ≤ ε} := by
  rw [achievableBlocklength]

/-- Largest source blocklength $k_C(n) = \sup\{k \ge 1 : C_n(k) \le \epsilon\}$ not ruled out by
the non-asymptotic converse (`sSup ∅ = 0`). -/
def converseBlocklength (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ nonasymptoticConverseBound m n k p σ d ≤ ε}

lemma converseBlocklength_def (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    converseBlocklength m n p σ d ε =
      sSup {k : ℕ | 1 ≤ k ∧ nonasymptoticConverseBound m n k p σ d ≤ ε} := by
  rw [converseBlocklength]

/-- Optimal source blocklength
$k^\star(n) = \sup\{k \ge 1 : \text{a } (d, \epsilon, n, k) \text{ code exists}\}$
(`sSup ∅ = 0`). -/
def optBlocklength.{u} (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ ExistsJSCCCode.{u} m n k p σ d ε}

lemma optBlocklength_def.{u} (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    optBlocklength.{u} m n p σ d ε =
      sSup {k : ℕ | 1 ≤ k ∧ ExistsJSCCCode.{u} m n k p σ d ε} := by
  rw [optBlocklength]

/-- Optimal deterministic source blocklength
$\sup\{k \ge 1 : \text{a deterministic } (d, \epsilon, n, k) \text{ code exists}\}$
(`sSup ∅ = 0`). -/
def optDeterministicBlocklength (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ ExistsDeterministicJSCCCode m n k p σ d ε}

lemma optDeterministicBlocklength_def (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    optDeterministicBlocklength m n p σ d ε =
      sSup {k : ℕ | 1 ≤ k ∧ ExistsDeterministicJSCCCode m n k p σ d ε} := by
  rw [optDeterministicBlocklength]

/-- Third-order finite-blocklength normal approximation $\widetilde{k}(n)$ obtained from the
channel-uniform normal bounds after omitting bounded remainder constants (`sSup ∅ = 0`). -/
def normalApproxBlocklength (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧
    √((k : ℝ) / 2 + blecVariance m n p) * stdNormalUpperQuantile ε +
        (1 / 2 : ℝ) * Real.log (k : ℝ) ≤
      blecMean m n p - ((k : ℝ) / 2) * Real.log (σ ^ 2 / d)}

lemma normalApproxBlocklength_def (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    normalApproxBlocklength m n p σ d ε =
      sSup {k : ℕ | 1 ≤ k ∧
        √((k : ℝ) / 2 + blecVariance m n p) * stdNormalUpperQuantile ε +
            (1 / 2 : ℝ) * Real.log (k : ℝ) ≤
          blecMean m n p - ((k : ℝ) / 2) * Real.log (σ ^ 2 / d)} := by
  rw [normalApproxBlocklength]

/-- Largest source blocklength $k_A^{\mathrm{sep}}(n) = \sup\{k \ge 1 : A_n^{\mathrm{sep}}(k) \le
\epsilon\}$ certified by the optimized-`M` symmetrized SSCC bound (`sSup ∅ = 0`). -/
def ssccOptBlocklength (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ ssccOptAchievabilityBound m n k p σ d ≤ ε}

lemma ssccOptBlocklength_def (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    ssccOptBlocklength m n p σ d ε =
      sSup {k : ℕ | 1 ≤ k ∧ ssccOptAchievabilityBound m n k p σ d ≤ ε} := by
  rw [ssccOptBlocklength]

/-- JSCC achievable rate $R_A(n) = k_A(n) / n$ in source samples per channel block. -/
def achievableRate (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℝ :=
  (achievableBlocklength m n p σ d ε : ℝ) / (n : ℝ)

lemma achievableRate_def (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    achievableRate m n p σ d ε = (achievableBlocklength m n p σ d ε : ℝ) / (n : ℝ) := by
  rw [achievableRate]

/-- JSCC converse rate $R_C(n) = k_C(n) / n$ in source samples per channel block. -/
def converseRate (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℝ :=
  (converseBlocklength m n p σ d ε : ℝ) / (n : ℝ)

lemma converseRate_def (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    converseRate m n p σ d ε = (converseBlocklength m n p σ d ε : ℝ) / (n : ℝ) := by
  rw [converseRate]

/-- Optimal JSCC rate $R^\star(n) = k^\star(n) / n$ in source samples per channel block. -/
def optRate.{u} (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℝ :=
  (optBlocklength.{u} m n p σ d ε : ℝ) / (n : ℝ)

lemma optRate_def.{u} (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    optRate.{u} m n p σ d ε = (optBlocklength.{u} m n p σ d ε : ℝ) / (n : ℝ) := by
  rw [optRate]

/-- Optimal deterministic JSCC rate $k_{\mathrm{det}}^\star(n) / n$. -/
def optDeterministicRate (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℝ :=
  (optDeterministicBlocklength m n p σ d ε : ℝ) / (n : ℝ)

lemma optDeterministicRate_def (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    optDeterministicRate m n p σ d ε = (optDeterministicBlocklength m n p σ d ε : ℝ) / (n : ℝ) := by
  rw [optDeterministicRate]

/-- Normal-approximation rate $\widetilde{R}(n) = \widetilde{k}(n) / n$ in source samples per
channel block. -/
def normalApproxRate (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℝ :=
  (normalApproxBlocklength m n p σ d ε : ℝ) / (n : ℝ)

lemma normalApproxRate_def (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    normalApproxRate m n p σ d ε = (normalApproxBlocklength m n p σ d ε : ℝ) / (n : ℝ) := by
  rw [normalApproxRate]

/-- Symmetrized SSCC achievable rate $R_A^{\mathrm{sep}}(n) = k_A^{\mathrm{sep}}(n) / n$ in
source samples per channel block. -/
def ssccOptRate (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) : ℝ :=
  (ssccOptBlocklength m n p σ d ε : ℝ) / (n : ℝ)

lemma ssccOptRate_def (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ) :
    ssccOptRate m n p σ d ε = (ssccOptBlocklength m n p σ d ε : ℝ) / (n : ℝ) := by
  rw [ssccOptRate]

/-! ### 2. Boundedness guards and finite-blocklength orderings -/

private lemma combinedStdDev_le_mul_sqrt {m n k : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    combinedStdDev m n k p ≤ √((1 / 2 : ℝ) + blecVariance m n p) * √(k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hV := blecVariance_nonneg m n hp
  rw [combinedStdDev_def, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / 2 + blecVariance m n p)]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma converse_gt_eps_of_normal {m n k : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {ε D σ d : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hnorm : |sphericalCapConverseBound m n k p σ d - gaussianQ
      ((blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d - (1 / 2 : ℝ) * Real.log (k : ℝ)) /
        combinedStdDev m n k p)| ≤ D / √(k : ℝ))
    (hDlt : D / √(k : ℝ) < (1 - ε) / 2)
    (hbal : blecMean m n p + |stdNormalUpperQuantile ((1 - ε) / 2)| *
        √((1 / 2 : ℝ) + blecVariance m n p) * √(k : ℝ) ≤
      (k : ℝ) * gaussianRateDistortion σ d) :
    ε < nonasymptoticConverseBound m n k p σ d := by
  let η : ℝ := (1 - ε) / 2
  have hη : η ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [η]; linarith [hε.2], by dsimp [η]; linarith [hε.1]⟩
  let B : ℝ := stdNormalUpperQuantile η
  have hQB_neg : gaussianQ (-B) = (1 + ε) / 2 := by
    rw [ProbabilityTheory.gaussianQ_neg B]
    dsimp [B]
    rw [ProbabilityTheory.gaussianQ_stdNormalUpperQuantile hη]
    dsimp [η]; ring
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hlogk : 0 ≤ (1 / 2 : ℝ) * Real.log (k : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg hk_ge1)
  have hS_pos : 0 < combinedStdDev m n k p := combinedStdDev_pos m n hk hp
  have hS_ub : combinedStdDev m n k p ≤ √((1 / 2 : ℝ) + blecVariance m n p) * √(k : ℝ) :=
    combinedStdDev_le_mul_sqrt hk hp
  have hnegB_S : -(|B| * combinedStdDev m n k p) ≤ -B * combinedStdDev m n k p := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self B)) hS_pos.le
  have hnum_le : blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
      (1 / 2 : ℝ) * Real.log (k : ℝ) ≤ -B * combinedStdDev m n k p := by
    have hmul := mul_le_mul_of_nonneg_left hS_ub (abs_nonneg B)
    rw [mul_assoc] at hbal
    dsimp [B, η] at hbal hnegB_S hmul ⊢
    linarith
  have hx_le : (blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
      (1 / 2 : ℝ) * Real.log (k : ℝ)) / combinedStdDev m n k p ≤ -B :=
    (div_le_iff₀ hS_pos).mpr hnum_le
  have hQ_ge : (1 + ε) / 2 ≤ gaussianQ
      ((blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d - (1 / 2 : ℝ) * Real.log (k : ℝ)) /
        combinedStdDev m n k p) :=
    hQB_neg ▸ ProbabilityTheory.strictAnti_gaussianQ.antitone hx_le
  have hcap_gt : ε < sphericalCapConverseBound m n k p σ d := by
    have hlow := (abs_le.mp hnorm).1
    linarith
  exact hcap_gt.trans_le (sphericalCapConverseBound_le_nonasymptoticConverseBound m n k hp σ d)

/-- Boundedness guard for the converse blocklength set $\{k \ge 1 : C_n(k) \le \epsilon\}$
for all `σ > 0`, `d ∈ (0, σ^2)`, `ε ∈ (0, 1)`, and `p : Fin n → [0, 1]`. -/
theorem bddAbove_converseBlocklengthSet (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    BddAbove {k : ℕ | 1 ≤ k ∧ nonasymptoticConverseBound m n k p σ d ≤ ε} := by
  have hδ : d / σ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hd.1 (sq_pos_of_pos hσ), (div_lt_one (sq_pos_of_pos hσ)).mpr hd.2⟩
  obtain ⟨k₂, _, D, hD, hnorm⟩ := abs_sphericalCapConverseBound_sub_normal_le hδ m
  let η : ℝ := (1 - ε) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith [hε.2]
  have hR_pos : 0 < gaussianRateDistortion σ d := gaussianRateDistortion_pos hd
  let A : ℝ := |stdNormalUpperQuantile η| * √((1 / 2 : ℝ) + blecVariance m n p)
  let K : ℕ := max k₂ (max (Nat.ceil ((D / η) ^ 2 + 1))
    (max (Nat.ceil (2 * max 0 (blecMean m n p) / gaussianRateDistortion σ d))
      (Nat.ceil ((2 * A / gaussianRateDistortion σ d) ^ 2))))
  refine ⟨K, fun k hk ↦ ?_⟩
  by_contra hlt
  have hK_lt : K < k := Nat.lt_of_not_le hlt
  have hk_k₂ : k₂ ≤ k := (le_max_left _ _).trans hK_lt.le
  have hk_D : ((D / η) ^ 2 + 1 : ℝ) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans
      ((le_max_right _ _).trans hK_lt.le)))
  have hk_mean : 2 * max 0 (blecMean m n p) / gaussianRateDistortion σ d ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hK_lt.le))))
  have hk_A : (2 * A / gaussianRateDistortion σ d) ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hK_lt.le))))
  have hsqk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk.1)
  have hDlt : D / √(k : ℝ) < η := by
    have hlt_sq : (D / η) ^ 2 < (k : ℝ) := by linarith
    have hlt_sqrt : D / η < √(k : ℝ) := by
      rw [← Real.sqrt_sq (div_pos hD hη_pos).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    rw [div_lt_iff₀ hsqk_pos]
    calc D = η * (D / η) := by field_simp [hη_pos.ne']
      _ < η * √(k : ℝ) := mul_lt_mul_of_pos_left hlt_sqrt hη_pos
  have hmean_le : blecMean m n p ≤ (k : ℝ) * (gaussianRateDistortion σ d / 2) := by
    have h1 := (div_le_iff₀ hR_pos).mp hk_mean
    have h2 : blecMean m n p ≤ max 0 (blecMean m n p) := le_max_right _ _
    linarith
  have hA_le : A * √(k : ℝ) ≤ (k : ℝ) * (gaussianRateDistortion σ d / 2) := by
    have hsqrt : 2 * A / gaussianRateDistortion σ d ≤ √(k : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * A / gaussianRateDistortion σ d)]
      exact Real.sqrt_le_sqrt hk_A
    have hmul : (2 * A / gaussianRateDistortion σ d) * (gaussianRateDistortion σ d / 2) ≤
        √(k : ℝ) * (gaussianRateDistortion σ d / 2) :=
      mul_le_mul_of_nonneg_right hsqrt (by positivity)
    have hrew :
        (2 * A / gaussianRateDistortion σ d) * (gaussianRateDistortion σ d / 2) = A := by
      field_simp [hR_pos.ne']
    rw [hrew] at hmul
    calc A * √(k : ℝ) ≤ √(k : ℝ) * (gaussianRateDistortion σ d / 2) * √(k : ℝ) :=
          mul_le_mul_of_nonneg_right hmul hsqk_pos.le
      _ = (√(k : ℝ) * √(k : ℝ)) * (gaussianRateDistortion σ d / 2) := by ring
      _ = (k : ℝ) * (gaussianRateDistortion σ d / 2) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]
  have hbal : blecMean m n p + A * √(k : ℝ) ≤ (k : ℝ) * gaussianRateDistortion σ d := by linarith
  have hgt := converse_gt_eps_of_normal hk.1 hp hε (hnorm hσ hd rfl n hp hk_k₂) hDlt hbal
  linarith [hk.2]

/-- Boundedness guard for `{k : ℕ | 1 ≤ k ∧ ExistsJSCCCode.{u} m n k p σ d ε}`. -/
theorem bddAbove_optBlocklengthSet.{u} (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    BddAbove {k : ℕ | 1 ≤ k ∧ ExistsJSCCCode.{u} m n k p σ d ε} :=
  (bddAbove_converseBlocklengthSet m n hp hσ hd hε).mono fun _ hk ↦
    show 1 ≤ _ ∧ nonasymptoticConverseBound m n _ p σ d ≤ ε from
      ⟨hk.1, nonasymptotic_converse.{u} hk.1 hp hσ hd.1.le hk.2⟩

/-- Boundedness guard for the deterministic code existence blocklength set. -/
theorem bddAbove_optDeterministicBlocklengthSet (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    BddAbove {k : ℕ | 1 ≤ k ∧ ExistsDeterministicJSCCCode m n k p σ d ε} :=
  (bddAbove_optBlocklengthSet.{0} m n hp hσ hd hε).mono fun _ hk ↦
    show 1 ≤ _ ∧ ExistsJSCCCode.{0} m n _ p σ d ε from ⟨hk.1, hk.2.existsJSCCCode.{0}⟩

/-- Boundedness guard for the achievability blocklength set $\{k \ge 1 : A_n(k) \le \epsilon\}$. -/
theorem bddAbove_achievableBlocklengthSet (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    BddAbove {k : ℕ | 1 ≤ k ∧ nonasymptoticAchievabilityBound m n k p σ d ≤ ε} :=
  (bddAbove_optDeterministicBlocklengthSet m n hp hσ hd hε).mono fun _ hk ↦
    show 1 ≤ _ ∧ ExistsDeterministicJSCCCode m n _ p σ d ε from
      ⟨hk.1, exists_jscc_code_of_nonasymptoticAchievabilityBound hk.1 hσ hd hp hk.2⟩

/-- Boundedness guard for the optimized-`M` symmetrized SSCC blocklength set. -/
theorem bddAbove_ssccOptBlocklengthSet (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    BddAbove {k : ℕ | 1 ≤ k ∧ ssccOptAchievabilityBound m n k p σ d ≤ ε} :=
  (bddAbove_optBlocklengthSet.{0} m n hp hσ hd hε).mono fun _ hk ↦
    show 1 ≤ _ ∧ ExistsJSCCCode.{0} m n _ p σ d ε from
      ⟨hk.1, exists_jscc_code_of_ssccOptAchievabilityBound.{0} hk.1 hp hσ hd hk.2⟩

/-- Boundedness guard for the third-order normal-approximation blocklength set. -/
theorem bddAbove_normalApproxBlocklengthSet (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (_hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) :
    BddAbove {k : ℕ | 1 ≤ k ∧
      √((k : ℝ) / 2 + blecVariance m n p) * stdNormalUpperQuantile ε +
          (1 / 2 : ℝ) * Real.log (k : ℝ) ≤
        blecMean m n p - ((k : ℝ) / 2) * Real.log (σ ^ 2 / d)} := by
  have hR_pos : 0 < gaussianRateDistortion σ d := gaussianRateDistortion_pos hd
  let A : ℝ := |stdNormalUpperQuantile ε| * √((1 / 2 : ℝ) + blecVariance m n p)
  let K : ℕ := max 1 (max (Nat.ceil (2 * max 0 (blecMean m n p) / gaussianRateDistortion σ d))
    (Nat.ceil ((2 * A / gaussianRateDistortion σ d) ^ 2)))
  refine ⟨K, fun k hk ↦ ?_⟩
  by_contra hlt
  have hK_lt : K < k := Nat.lt_of_not_le hlt
  have hk_A : (2 * A / gaussianRateDistortion σ d) ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans
      ((le_max_right _ _).trans hK_lt.le)))
  have hsqk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk.1)
  have hmean_lt : blecMean m n p < (k : ℝ) * (gaussianRateDistortion σ d / 2) := by
    have hV_mean : blecMean m n p ≤ max 0 (blecMean m n p) := le_max_right _ _
    have hk_gt : 2 * max 0 (blecMean m n p) / gaussianRateDistortion σ d < (k : ℝ) := by
      have hk_ceil :
          (Nat.ceil (2 * max 0 (blecMean m n p) / gaussianRateDistortion σ d) : ℝ) < (k : ℝ) := by
        exact_mod_cast ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hK_lt))
      exact (Nat.le_ceil _).trans_lt hk_ceil
    linarith [(div_lt_iff₀ hR_pos).mp hk_gt]
  have hA_le : A * √(k : ℝ) ≤ (k : ℝ) * (gaussianRateDistortion σ d / 2) := by
    have hsqrt : 2 * A / gaussianRateDistortion σ d ≤ √(k : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * A / gaussianRateDistortion σ d)]
      exact Real.sqrt_le_sqrt hk_A
    have hmul : (2 * A / gaussianRateDistortion σ d) * (gaussianRateDistortion σ d / 2) ≤
        √(k : ℝ) * (gaussianRateDistortion σ d / 2) :=
      mul_le_mul_of_nonneg_right hsqrt (by positivity)
    have hrew :
        (2 * A / gaussianRateDistortion σ d) * (gaussianRateDistortion σ d / 2) = A := by
      field_simp [hR_pos.ne']
    rw [hrew] at hmul
    calc A * √(k : ℝ) ≤ √(k : ℝ) * (gaussianRateDistortion σ d / 2) * √(k : ℝ) :=
          mul_le_mul_of_nonneg_right hmul hsqk_pos.le
      _ = (√(k : ℝ) * √(k : ℝ)) * (gaussianRateDistortion σ d / 2) := by ring
      _ = (k : ℝ) * (gaussianRateDistortion σ d / 2) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]
  have hS_ub : combinedStdDev m n k p ≤ √((1 / 2 : ℝ) + blecVariance m n p) * √(k : ℝ) :=
    combinedStdDev_le_mul_sqrt hk.1 hp
  have hS_abs :
      -A * √(k : ℝ) ≤ √((k : ℝ) / 2 + blecVariance m n p) * stdNormalUpperQuantile ε := by
    have h1 : -|stdNormalUpperQuantile ε| * √((k : ℝ) / 2 + blecVariance m n p) ≤
        stdNormalUpperQuantile ε * √((k : ℝ) / 2 + blecVariance m n p) :=
      mul_le_mul_of_nonneg_right (neg_abs_le (stdNormalUpperQuantile ε)) (Real.sqrt_nonneg _)
    have h2 : √((k : ℝ) / 2 + blecVariance m n p) ≤
        √((1 / 2 : ℝ) + blecVariance m n p) * √(k : ℝ) := by
      simpa [combinedStdDev_def] using hS_ub
    have h3 :
        |stdNormalUpperQuantile ε| * √((k : ℝ) / 2 + blecVariance m n p) ≤ A * √(k : ℝ) := by
      dsimp [A]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith
  have hlogk : 0 ≤ (1 / 2 : ℝ) * Real.log (k : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr hk.1))
  have hRd_eq : ((k : ℝ) / 2) * Real.log (σ ^ 2 / d) = (k : ℝ) * gaussianRateDistortion σ d := by
    rw [gaussianRateDistortion_of_lt hd.1 hd.2]; ring
  linarith [hk.2, hRd_eq]

/-- Ordering $k_A(n) \le k_{\mathrm{det}}^\star(n)$ between the achievability-certified blocklength
and the optimal deterministic source blocklength. -/
theorem achievableBlocklength_le_optDeterministicBlocklength (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    achievableBlocklength m n p σ d ε ≤ optDeterministicBlocklength m n p σ d ε := by
  rw [achievableBlocklength_def, optDeterministicBlocklength_def]
  exact nat_sSup_le_sSup_of_subset (bddAbove_optDeterministicBlocklengthSet m n hp hσ hd hε)
    fun _ hk ↦ ⟨hk.1, exists_jscc_code_of_nonasymptoticAchievabilityBound hk.1 hσ hd hp hk.2⟩

/-- Ordering $k_{\mathrm{det}}^\star(n) \le k^\star(n)$ between deterministic and randomized optimal
blocklengths. -/
theorem optDeterministicBlocklength_le_optBlocklength.{u} (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    optDeterministicBlocklength m n p σ d ε ≤ optBlocklength.{u} m n p σ d ε := by
  rw [optDeterministicBlocklength_def, optBlocklength_def.{u}]
  exact nat_sSup_le_sSup_of_subset (bddAbove_optBlocklengthSet.{u} m n hp hσ hd hε)
    fun _ hk ↦ ⟨hk.1, hk.2.existsJSCCCode.{u}⟩

/-- Ordering $k^\star(n) \le k_C(n)$ between the optimal source blocklength and the converse
blocklength. -/
theorem optBlocklength_le_converseBlocklength.{u} (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    optBlocklength.{u} m n p σ d ε ≤ converseBlocklength m n p σ d ε := by
  rw [optBlocklength_def.{u}, converseBlocklength_def]
  exact nat_sSup_le_sSup_of_subset (bddAbove_converseBlocklengthSet m n hp hσ hd hε)
    fun _ hk ↦ ⟨hk.1, nonasymptotic_converse.{u} hk.1 hp hσ hd.1.le hk.2⟩

/-- Ordering $k_A^{\mathrm{sep}}(n) \le k^\star(n)$ between the optimized symmetrized SSCC
blocklength and the optimal JSCC blocklength. -/
theorem ssccOptBlocklength_le_optBlocklength.{u} (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ssccOptBlocklength m n p σ d ε ≤ optBlocklength.{u} m n p σ d ε := by
  rw [ssccOptBlocklength_def, optBlocklength_def.{u}]
  exact nat_sSup_le_sSup_of_subset (bddAbove_optBlocklengthSet.{u} m n hp hσ hd hε)
    fun _ hk ↦ ⟨hk.1, exists_jscc_code_of_ssccOptAchievabilityBound.{u} hk.1 hp hσ hd hk.2⟩

/-- Rate ordering $R_A(n) \le R_{\mathrm{det}}^\star(n)$. -/
theorem achievableRate_le_optDeterministicRate (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    achievableRate m n p σ d ε ≤ optDeterministicRate m n p σ d ε := by
  rw [achievableRate_def, optDeterministicRate_def]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast achievableBlocklength_le_optDeterministicBlocklength m n hp hσ hd hε)
    (Nat.cast_nonneg n)

/-- Rate ordering $R_{\mathrm{det}}^\star(n) \le R^\star(n)$. -/
theorem optDeterministicRate_le_optRate.{u} (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    optDeterministicRate m n p σ d ε ≤ optRate.{u} m n p σ d ε := by
  rw [optDeterministicRate_def, optRate_def.{u}]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast optDeterministicBlocklength_le_optBlocklength.{u} m n hp hσ hd hε)
    (Nat.cast_nonneg n)

/-- Rate ordering $R^\star(n) \le R_C(n)$. -/
theorem optRate_le_converseRate.{u} (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    optRate.{u} m n p σ d ε ≤ converseRate m n p σ d ε := by
  rw [optRate_def.{u}, converseRate_def]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast optBlocklength_le_converseBlocklength.{u} m n hp hσ hd hε)
    (Nat.cast_nonneg n)

/-- Rate ordering $R_A^{\mathrm{sep}}(n) \le R^\star(n)$. -/
theorem ssccOptRate_le_optRate.{u} (m n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ssccOptRate m n p σ d ε ≤ optRate.{u} m n p σ d ε := by
  rw [ssccOptRate_def, optRate_def.{u}]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast ssccOptBlocklength_le_optBlocklength.{u} m n hp hσ hd hε)
    (Nat.cast_nonneg n)

/-! ### 3. Channel-blocklength monotonicity of `C_n(k)` and `k_C(n)`, and rate non-monotonicity -/

/-- For fixed `m`, `k ≥ 1`, `σ > 0`, and `d ≥ 0`, `conditionalConverseTerm m j k σ d` is
nonincreasing in the unerased block count `j`. -/
theorem antitone_conditionalConverseTerm (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {σ d : ℝ}
    (hσ : 0 < σ) (hd : 0 ≤ d) :
    Antitone (fun j : ℕ ↦ conditionalConverseTerm m j k σ d) := by
  intro j₁ j₂ hj
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hp_le : (2 : ℝ) ^ (m * j₁) ≤ (2 : ℝ) ^ (m * j₂) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left m hj)
  have hpdf_int : Integrable (sourceEnergyPDF k) volume := by
    rw [funext (sourceEnergyPDF_def k)]
    exact TauCeti.Probability.integrable_gammaPDFReal (by positivity) (by positivity)
  have hpdf_meas : Measurable (sourceEnergyPDF k) := by
    rw [funext (sourceEnergyPDF_def k)]
    exact ProbabilityTheory.measurable_gammaPDFReal _ _
  have hint_fn : ∀ j, IntegrableOn
      (fun υ ↦ sourceEnergyPDF k υ * max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ))
      (Ioi 0) volume := fun j ↦ by
    have hm : Measurable (fun υ ↦ sourceEnergyPDF k υ *
        max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ)) :=
      hpdf_meas.mul (measurable_const.max
        (measurable_const.sub ((measurable_maximalSourceCap hk σ d).const_mul _)))
    refine hpdf_int.integrableOn.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with υ _
    have hm_le : max 0 (1 - (2 : ℝ) ^ (m * j) * maximalSourceCap k σ d υ) ≤ 1 :=
      max_le zero_le_one (sub_le_self 1
        (mul_nonneg (by positivity) (maximalSourceCap_nonneg k σ d υ)))
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sourceEnergyPDF_nonneg hk υ) (le_max_left _ _))]
    exact mul_le_of_le_one_right (sourceEnergyPDF_nonneg hk υ) hm_le
  have hterm1 :
      (∫ υ in Ioi (0 : ℝ),
          sourceEnergyPDF k υ * max 0 (1 - (2 : ℝ) ^ (m * j₂) * maximalSourceCap k σ d υ)) ≤
        ∫ υ in Ioi (0 : ℝ),
          sourceEnergyPDF k υ * max 0 (1 - (2 : ℝ) ^ (m * j₁) * maximalSourceCap k σ d υ) := by
    refine setIntegral_mono_on (hint_fn j₂) (hint_fn j₁) measurableSet_Ioi fun υ _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (sourceEnergyPDF_nonneg hk υ)
    exact max_le_max_left 0 (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hp_le (maximalSourceCap_nonneg k σ d υ)) 1)
  have hterm2 :
      1 - cdf (TauCeti.Probability.chiSquaredMeasure k)
          ((k : ℝ) * (d / σ ^ 2) * (2 : ℝ) ^ ((2 * (m * j₂) : ℝ) / (k : ℝ))) ≤
        1 - cdf (TauCeti.Probability.chiSquaredMeasure k)
          ((k : ℝ) * (d / σ ^ 2) * (2 : ℝ) ^ ((2 * (m * j₁) : ℝ) / (k : ℝ))) := by
    have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
    have hexp_le : (2 * (m * j₁) : ℝ) / (k : ℝ) ≤ (2 * (m * j₂) : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by
        have : m * j₁ ≤ m * j₂ := Nat.mul_le_mul_left m hj
        exact_mod_cast Nat.mul_le_mul_left 2 this) hk_pos.le
    have hrpow_le : (2 : ℝ) ^ ((2 * (m * j₁) : ℝ) / (k : ℝ)) ≤
        (2 : ℝ) ^ ((2 * (m * j₂) : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    exact sub_le_sub_left (monotone_cdf _ (mul_le_mul_of_nonneg_left hrpow_le (by positivity))) 1
  dsimp only
  rw [conditionalConverseTerm_def, conditionalConverseTerm_def]
  exact max_le_max hterm1 hterm2

private lemma sum_erasureCountPMF_mul_eq_subsets {n : ℕ} (q : Fin n → ℝ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), erasureCountPMF q j * f j) =
      ∑ A : Finset (Fin n), ((∏ i ∈ A, (1 - q i)) * ∏ i ∈ Aᶜ, q i) * f A.card := by
  have huniv : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.range (n + 1)).biUnion
        (fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j) := by
    ext A; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, true_iff]
    exact ⟨A.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A),
      Finset.subset_univ A, rfl⟩
  have hdisj : ((Finset.range (n + 1) : Set ℕ)).PairwiseDisjoint
      (fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [huniv, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [erasureCountPMF_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]

private lemma sum_subsets_succ_split {n : ℕ} (q : Fin (n + 1) → ℝ) (f : ℕ → ℝ) :
    (∑ A : Finset (Fin (n + 1)), ((∏ i ∈ A, (1 - q i)) * ∏ i ∈ Aᶜ, q i) * f A.card) =
      ∑ A' : Finset (Fin n),
        ((∏ i ∈ A', (1 - q i.castSucc)) * ∏ i ∈ A'ᶜ, q i.castSucc) *
          (q (Fin.last n) * f A'.card + (1 - q (Fin.last n)) * f (A'.card + 1)) := by
  let ins (A' : Finset (Fin n)) : Finset (Fin (n + 1)) := A'.map Fin.castSuccEmb
  let insL (A' : Finset (Fin n)) : Finset (Fin (n + 1)) := insert (Fin.last n) (ins A')
  have hlast_notMem (A' : Finset (Fin n)) : Fin.last n ∉ ins A' := by
    simp only [ins, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro j _ h; exact (Fin.castSucc_lt_last j).ne h
  have hcompl_ins (A' : Finset (Fin n)) : (ins A')ᶜ = insL (A'ᶜ) := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · simp [insL, hlast_notMem]
    · intro j; simp [insL, ins, Fin.castSucc_lt_last j |>.ne]
  have hcompl_insL (A' : Finset (Fin n)) : (insL A')ᶜ = ins (A'ᶜ) := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · simp [insL, hlast_notMem]
    · intro j; simp [insL, ins, Fin.castSucc_lt_last j |>.ne]
  have hcast_inj : Function.Injective (Fin.castSucc : Fin n → Fin (n + 1)) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hsum_notMem :
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (n + 1)) ↦ Fin.last n ∉ A),
          ((∏ i ∈ A, (1 - q i)) * ∏ i ∈ Aᶜ, q i) * f A.card) =
        ∑ A' : Finset (Fin n),
          ((∏ i ∈ A', (1 - q i.castSucc)) * ∏ i ∈ A'ᶜ, q i.castSucc) *
            (q (Fin.last n) * f A'.card) := by
    refine (Finset.sum_nbij' ins (fun A ↦ A.preimage Fin.castSucc hcast_inj.injOn)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro A' _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_notMem A'⟩
    · intro _ _; exact Finset.mem_univ _
    · intro A' _; ext j; simp [ins]
    · intro A hA
      ext i; refine Fin.lastCases ?_ ?_ i
      · simp [(Finset.mem_filter.mp hA).2, hlast_notMem]
      · intro j; simp [ins]
    · intro A' _
      have hcard : (ins A').card = A'.card := Finset.card_map _
      have hp1 : ∏ i ∈ ins A', (1 - q i) = ∏ i ∈ A', (1 - q i.castSucc) :=
        Finset.prod_map _ _ _
      have hp2 : ∏ i ∈ (ins A')ᶜ, q i = q (Fin.last n) * ∏ i ∈ A'ᶜ, q i.castSucc := by
        rw [hcompl_ins]; dsimp [insL]
        rw [Finset.prod_insert (hlast_notMem _)]
        congr 1; exact Finset.prod_map _ _ _
      symm
      rw [hcard, hp1, hp2]; ring
  have hsum_mem :
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (n + 1)) ↦ Fin.last n ∈ A),
          ((∏ i ∈ A, (1 - q i)) * ∏ i ∈ Aᶜ, q i) * f A.card) =
        ∑ A' : Finset (Fin n),
          ((∏ i ∈ A', (1 - q i.castSucc)) * ∏ i ∈ A'ᶜ, q i.castSucc) *
            ((1 - q (Fin.last n)) * f (A'.card + 1)) := by
    refine (Finset.sum_nbij' insL
      (fun A ↦ (A.erase (Fin.last n)).preimage Fin.castSucc hcast_inj.injOn)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro A' _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    · intro _ _; exact Finset.mem_univ _
    · intro A' _; ext j; simp [insL, ins]
    · intro A hA
      have hmem : Fin.last n ∈ A := (Finset.mem_filter.mp hA).2
      ext i; refine Fin.lastCases ?_ ?_ i
      · simp [insL, hmem]
      · intro j; simp [insL, ins, (Fin.castSucc_lt_last j).ne]
    · intro A' _
      have hcard : (insL A').card = A'.card + 1 := by
        dsimp [insL]; rw [Finset.card_insert_of_notMem (hlast_notMem A'), Finset.card_map]
      have hp1 : ∏ i ∈ insL A', (1 - q i) =
          (1 - q (Fin.last n)) * ∏ i ∈ A', (1 - q i.castSucc) := by
        dsimp [insL]; rw [Finset.prod_insert (hlast_notMem A')]
        congr 1; exact Finset.prod_map _ _ _
      have hp2 : ∏ i ∈ (insL A')ᶜ, q i = ∏ i ∈ A'ᶜ, q i.castSucc := by
        rw [hcompl_insL]; exact Finset.prod_map _ _ _
      symm
      rw [hcard, hp1, hp2]; ring
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun A : Finset (Fin (n + 1)) ↦ Fin.last n ∈ A),
    hsum_mem, hsum_notMem, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A' _ ↦ by ring

/-- One-step monotonicity of `nonasymptoticConverseBound` in `n` for a fixed erasure-probability
sequence `p : ℕ → ℝ`: $C_{n + 1}(k) \le C_n(k)$. -/
theorem nonasymptoticConverseBound_succ_le (m n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d : ℝ} (hσ : 0 < σ) (hd : 0 ≤ d) :
    nonasymptoticConverseBound m (n + 1) k (fun i ↦ p i.1) σ d ≤
      nonasymptoticConverseBound m n k (fun i ↦ p i.1) σ d := by
  let f : ℕ → ℝ := fun j ↦ conditionalConverseTerm m j k σ d
  have hf_anti : Antitone f := antitone_conditionalConverseTerm m hk hσ hd
  rw [nonasymptoticConverseBound_def, nonasymptoticConverseBound_def,
    sum_erasureCountPMF_mul_eq_subsets, sum_erasureCountPMF_mul_eq_subsets,
    sum_subsets_succ_split (fun i : Fin (n + 1) ↦ p i.1)
      (fun j ↦ conditionalConverseTerm m j k σ d)]
  refine Finset.sum_le_sum fun A' _ ↦ ?_
  have hcast : ∀ i : Fin n, (i.castSucc : Fin (n + 1)).1 = i.1 := fun _ ↦ rfl
  simp only [Fin.val_last, hcast]
  have hconv : p n * f A'.card + (1 - p n) * f (A'.card + 1) ≤ f A'.card := by
    have hle := hf_anti (Nat.le_succ A'.card)
    nlinarith [(hp n).1, (hp n).2]
  exact mul_le_mul_of_nonneg_left hconv
    (mul_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp i.1).2)
      (Finset.prod_nonneg fun i _ ↦ (hp i.1).1))

/-- Monotonicity of `nonasymptoticConverseBound` in the channel blocklength `n` for a fixed
erasure-probability sequence `p : ℕ → [0, 1]`: $n_1 \le n_2 \implies C_{n_2}(k) \le C_{n_1}(k)$. -/
theorem nonasymptoticConverseBound_antitone_in_n (m : ℕ) {n₁ n₂ k : ℕ} (hn : n₁ ≤ n₂)
    (hk : 1 ≤ k) {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d : ℝ} (hσ : 0 < σ)
    (hd : 0 ≤ d) :
    nonasymptoticConverseBound m n₂ k (fun i ↦ p i.1) σ d ≤
      nonasymptoticConverseBound m n₁ k (fun i ↦ p i.1) σ d := by
  induction hn with
  | refl => exact le_rfl
  | step _ ih => exact (nonasymptoticConverseBound_succ_le m _ hk hp hσ hd).trans ih

/-- Monotonicity of the converse blocklength $k_C(n)$ in `n` for any fixed erasure-probability
sequence `p : ℕ → [0, 1]`. -/
theorem converseBlocklength_mono (m : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    converseBlocklength m n₁ (fun i ↦ p i.1) σ d ε ≤
      converseBlocklength m n₂ (fun i ↦ p i.1) σ d ε := by
  rw [converseBlocklength_def, converseBlocklength_def]
  exact nat_sSup_le_sSup_of_subset
    (bddAbove_converseBlocklengthSet m n₂ (fun i ↦ hp i.1) hσ hd hε)
    fun k hk ↦ ⟨hk.1, (nonasymptoticConverseBound_antitone_in_n m hn hk.1 hp hσ hd.1.le).trans
      hk.2⟩

/-- Explicit counterexample showing that the converse rate $R_C(n) = k_C(n) / n$ need not be
nondecreasing in `n`, even though $k_C(n)$ is nondecreasing: for `m = 2`, `σ = 1`, `d = 1/2`,
`ε = 1/2`, and $p_0 = 0, p_i = 1$ ($i \ge 1$), $k_C(1) = k_C(2) \ge 1$, so $R_C(2) < R_C(1)$. -/
theorem converseRate_not_monotone :
    ∃ (m : ℕ) (p : ℕ → ℝ) (σ d ε : ℝ),
      1 ≤ m ∧ (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ 0 < σ ∧ d ∈ Ioo (0 : ℝ) (σ ^ 2) ∧
        ε ∈ Ioo (0 : ℝ) 1 ∧
        converseRate m 2 (fun i ↦ p i.1) σ d ε < converseRate m 1 (fun i ↦ p i.1) σ d ε := by
  let p : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hp : ∀ i, p i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    by_cases h : i = 0 <;> simp [p, h]
  refine ⟨2, p, 1, 1 / 2, 1 / 2, by norm_num, hp, one_pos, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  have hc1 (k : ℕ) :
      nonasymptoticConverseBound 2 1 k (fun i ↦ p i.1) 1 (1 / 2) =
        conditionalConverseTerm 2 1 k 1 (1 / 2) := by
    rw [nonasymptoticConverseBound_def, sum_erasureCountPMF_mul_eq_subsets]
    rw [Fintype.sum_eq_single (Finset.univ : Finset (Fin 1))]
    · have hcard : (Finset.univ : Finset (Fin 1)).card = 1 := by simp
      have hcompl : (Finset.univ : Finset (Fin 1))ᶜ = ∅ := by simp
      have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by
        ext j; simp [Fin.eq_zero j]
      have hp0 : ∏ i ∈ (Finset.univ : Finset (Fin 1)), (1 - p i.1) = 1 := by
        rw [huniv1]; simp [p]
      rw [hp0, hcompl, Finset.prod_empty, hcard, mul_one, one_mul]
    · intro A hA
      have h0n : (0 : Fin 1) ∉ A := fun h0 ↦
        hA (Finset.eq_univ_iff_forall.mpr fun j ↦ (Fin.eq_zero j).symm ▸ h0)
      have h0c : (0 : Fin 1) ∈ Aᶜ := Finset.mem_compl.mpr h0n
      have hprod : ∏ i ∈ Aᶜ, p i.1 = 0 := Finset.prod_eq_zero h0c (by simp [p])
      rw [hprod, mul_zero, zero_mul]
  have hc2 (k : ℕ) :
      nonasymptoticConverseBound 2 2 k (fun i ↦ p i.1) 1 (1 / 2) =
        conditionalConverseTerm 2 1 k 1 (1 / 2) := by
    rw [nonasymptoticConverseBound_def, sum_erasureCountPMF_mul_eq_subsets]
    let A0 : Finset (Fin 2) := {0}
    rw [Fintype.sum_eq_single A0]
    · have hcompl : A0ᶜ = {1} := by ext i; fin_cases i <;> simp [A0]
      have hcard : A0.card = 1 := by simp [A0]
      have hp1 : ∏ i ∈ A0, (1 - p i.1) = 1 := by simp [A0, p]
      have hp2 : ∏ i ∈ A0ᶜ, p i.1 = 1 := by rw [hcompl]; simp [p]
      rw [hp1, hp2, hcard, mul_one, one_mul]
    · intro A hA
      by_cases h0 : (0 : Fin 2) ∈ A
      · have h1 : (1 : Fin 2) ∈ A := by
          by_contra h1n
          apply hA; ext i; fin_cases i
          · simpa [A0] using h0
          · simpa [A0] using h1n
        have hprod1 : ∏ i ∈ A, (1 - p i.1) = 0 :=
          Finset.prod_eq_zero h1 (by simp [p])
        rw [hprod1, zero_mul, zero_mul]
      · have h0c : (0 : Fin 2) ∈ Aᶜ := Finset.mem_compl.mpr h0
        have hprod2 : ∏ i ∈ Aᶜ, p i.1 = 0 :=
          Finset.prod_eq_zero h0c (by simp [p])
        rw [hprod2, mul_zero, zero_mul]
  have hkC_eq :
      converseBlocklength 2 2 (fun i ↦ p i.1) 1 (1 / 2) (1 / 2) =
        converseBlocklength 2 1 (fun i ↦ p i.1) 1 (1 / 2) (1 / 2) := by
    rw [converseBlocklength_def, converseBlocklength_def]
    simp_rw [hc1, hc2]
  have h1_mem : (1 : ℕ) ∈
      {k : ℕ | 1 ≤ k ∧ nonasymptoticConverseBound 2 1 k (fun i ↦ p i.1) 1 (1 / 2) ≤ 1 / 2} := by
    refine ⟨le_rfl, ?_⟩
    rw [hc1 1, conditionalConverseTerm_def]
    refine max_le ?_ ?_
    · have hcap_ge (υ : ℝ) : (1 / 2 : ℝ) ≤ maximalSourceCap 1 1 (1 / 2) υ := by
        rw [maximalSourceCap_def]
        split_ifs with hle
        · norm_num
        · rw [sphericalCapArea_one]
          have hυ_gt : (1 / 2 : ℝ) < υ := by linarith [hle]
          have hυ_pos : 0 < υ := by linarith
          have harg_lt : √(1 - (1 / 2 : ℝ) / 1 ^ 2 / υ) < 1 := by
            have hlt1 : 1 - (1 / 2 : ℝ) / 1 ^ 2 / υ < 1 := by
              have : 0 < (1 / 2 : ℝ) / 1 ^ 2 / υ := by positivity
              linarith
            conv_rhs => rw [← Real.sqrt_one]
            exact Real.sqrt_lt_sqrt (by
              have : (1 / 2 : ℝ) / 1 ^ 2 / υ ≤ 1 := by
                rw [one_pow, div_one, div_le_one hυ_pos]; exact hυ_gt.le
              linarith) hlt1
          have harg_nn : 0 ≤ √(1 - (1 / 2 : ℝ) / 1 ^ 2 / υ) := Real.sqrt_nonneg _
          split_ifs <;> linarith
      have hzero : ∀ υ ∈ Ioi (0 : ℝ),
          sourceEnergyPDF 1 υ * max 0 (1 - (2 : ℝ) ^ (2 * 1) * maximalSourceCap 1 1 (1 / 2) υ) =
            0 := fun υ _ ↦ by
        have hle0 : 1 - (2 : ℝ) ^ (2 * 1) * maximalSourceCap 1 1 (1 / 2) υ ≤ 0 := by
          linarith [hcap_ge υ]
        rw [max_eq_left hle0, mul_zero]
      rw [setIntegral_eq_zero_of_forall_eq_zero hzero]
      norm_num
    · have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
        TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
      refine le_trans (le_of_eq ?_) (show 1 - (cdf (TauCeti.Probability.chiSquaredMeasure 1)) 8 ≤
          1 / 2 by
        rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
        have hsub : Ioi (8 : ℝ) ⊆ Ici (8 : ℝ) := Ioi_subset_Ici_self
        have hmono : (TauCeti.Probability.chiSquaredMeasure 1).real (Ioi 8) ≤
            (TauCeti.Probability.chiSquaredMeasure 1).real (Ici 8) :=
          measureReal_mono hsub
        have hint_id : Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.chiSquaredMeasure 1) := by
          have h1 := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff zero_lt_one 1).mpr
            (by norm_num)
          refine h1.congr (by filter_upwards with x; simp)
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1) hint_id 8
        rw [TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one] at hmarkov
        have h8_le : (8 : ℝ) * (TauCeti.Probability.chiSquaredMeasure 1).real (Ici 8) ≤ 1 := by
          simpa [Ici] using hmarkov
        linarith)
      congr 2 <;> (push_cast; norm_num)
  have hkC_ge1 : 1 ≤ converseBlocklength 2 1 (fun i ↦ p i.1) 1 (1 / 2) (1 / 2) := by
    rw [converseBlocklength_def]
    exact le_csSup (bddAbove_converseBlocklengthSet 2 1 (fun i ↦ hp i.1) one_pos
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩) h1_mem
  have hkC_pos : (0 : ℝ) < (converseBlocklength 2 1 (fun i ↦ p i.1) 1 (1 / 2) (1 / 2) : ℝ) := by
    exact_mod_cast hkC_ge1
  rw [converseRate_def, converseRate_def, hkC_eq]
  linarith

end Papers.arxiv_2609_38725
