module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.WarmStartConcentration
public import Papers.arxiv_2602_12534.PerturbedNLL

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ConditionalProbability

/-!
# Constructive Truncated-Gaussian Sampler

Subset total-variation identity (`tvDist_truncatedNormalMeasure_of_subset`) and constructive
one-dimensional approximate truncated-Gaussian sampler on unions of $k$ closed intervals
(`lem:truncatedGaussianSampler`, Lemma 13 of Daskalakis–Gouleakis–Tzamos 2019) from Section 3.3
and Appendix E of *Linear Regression with Unknown Truncation Beyond Gaussian Features*
(`arXiv:2602.12534v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.12534».tvDist_truncatedNormalMeasure_of_subset`
- `Papers.«arxiv-2602.12534».dgtSamplerSteps`, `Papers.«arxiv-2602.12534».dgtSamplerSteps_le_poly`
- `Papers.«arxiv-2602.12534».dgtTruncatedGaussianMeasure`
- `Papers.«arxiv-2602.12534».dgtRejectionSampler`
- `Papers.«arxiv-2602.12534».hasLaw_dgtRejectionSampler`
- `Papers.«arxiv-2602.12534».dgtTruncatedGaussianSampler_spec`
- `Papers.«arxiv-2602.12534».measurable_dgtTruncatedGaussianMeasure`
- `Papers.«arxiv-2602.12534».dgtTruncatedGaussianKernel`

## Source correspondence

- `lem:truncatedGaussianSampler`: `dgtSamplerSteps`, `dgtSamplerSteps_le_poly`,
  `dgtTruncatedGaussianMeasure`, `dgtRejectionSampler`, `hasLaw_dgtRejectionSampler`,
  `dgtTruncatedGaussianSampler_spec`, `dgtTruncatedGaussianKernel`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

/-! ### Section 1: Subset total-variation identity and Gaussian tail clipping -/

section SubsetTVAndTail

private lemma cond_truncatedNormalMeasure_of_subset (μ : ℝ) {T S : Set ℝ}
    (hT : MeasurableSet T) (hTS : T ⊆ S) (hT_pos : 0 < (gaussianReal μ 1).real T) :
    ProbabilityTheory.cond (truncatedNormalMeasure μ 1 S) T = truncatedNormalMeasure μ 1 T := by
  have hS_pos : 0 < (gaussianReal μ 1).real S :=
    hT_pos.trans_le (measureReal_mono hTS (measure_ne_top _ _))
  have hS_ne : gaussianReal μ 1 S ≠ 0 := gaussianReal_ne_zero_of_real_pos hS_pos
  have hS_top : gaussianReal μ 1 S ≠ ⊤ := measure_ne_top _ _
  ext E hE
  rw [truncatedNormalMeasure_def, truncatedNormalMeasure_def, ProbabilityTheory.cond_apply' hE,
    ProbabilityTheory.cond_apply' hE, ProbabilityTheory.cond_apply' hT,
    ProbabilityTheory.cond_apply' (hT.inter hE), inter_eq_self_of_subset_right hTS, ← inter_assoc,
    inter_eq_self_of_subset_right hTS,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hS_top))
      (Or.inl (ENNReal.inv_ne_top.mpr hS_ne)), inv_inv]
  rw [mul_assoc, mul_left_comm (gaussianReal μ 1 T)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel hS_ne hS_top, one_mul]

/-- Exact total-variation distance between `truncatedNormalMeasure μ 1 T` and
`truncatedNormalMeasure μ 1 S` for measurable $T \subseteq S$ with $\mathcal{N}(T; \mu, 1) > 0$.
Since `MeasureTheory.tvDist` is $2 d_{\mathrm{TV}}$, $\frac{1}{2} \mathrm{tvDist}$ equals
$\mathcal{N}(S \setminus T; \mu, 1) / \mathcal{N}(S; \mu, 1)$. -/
theorem tvDist_truncatedNormalMeasure_of_subset (μ : ℝ) {T S : Set ℝ}
    (hT : MeasurableSet T) (hTS : T ⊆ S) (hT_pos : 0 < (gaussianReal μ 1).real T) :
    tvDist (truncatedNormalMeasure μ 1 T) (truncatedNormalMeasure μ 1 S) =
      2 * ((gaussianReal μ 1).real (S \ T) / (gaussianReal μ 1).real S) := by
  have hS_pos := hT_pos.trans_le (measureReal_mono hTS (measure_ne_top _ _))
  have _ := isProbabilityMeasure_truncatedNormalMeasure_of_pos μ hS_pos
  have hne : truncatedNormalMeasure μ 1 S T ≠ 0 := by
    rw [truncatedNormalMeasure_def, ProbabilityTheory.cond_apply' hT,
      inter_eq_self_of_subset_right hTS]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (gaussianReal_ne_zero_of_real_pos hT_pos)
  rw [← cond_truncatedNormalMeasure_of_subset μ hT hTS hT_pos,
    Measure.tvDist_cond_self (truncatedNormalMeasure μ 1 S) hne,
    truncatedNormalMeasure_def, cond_real_of_subset hT hTS, one_sub_div hS_pos.ne']
  have hadd := measureReal_union_add_inter (μ := gaussianReal μ 1) (s := S \ T) hT
  rw [Set.sdiff_union_of_subset hTS, Set.sdiff_inter_self, measureReal_empty, add_zero] at hadd
  congr 2; linarith

private lemma gaussianReal_tail_outside_Icc_le (μ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal μ 1).real (Set.Icc (μ - R) (μ + R))ᶜ ≤ 2 * Real.exp (-(R ^ 2 / 4)) := by
  have hcond : truncatedNormalMeasure μ 1 Set.univ = gaussianReal μ 1 := by
    simp [truncatedNormalMeasure_def]
  have hmom := integral_exp_sq_div_four_truncatedNormalMeasure_le μ MeasurableSet.univ (by simp)
  have hlint := lintegral_exp_sq_div_four_truncatedNormalMeasure_le μ MeasurableSet.univ (by simp)
  rw [hcond, probReal_univ, div_one] at hmom hlint
  have hint : Integrable (fun z ↦ Real.exp ((z - μ) ^ 2 / 4)) (gaussianReal μ 1) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
      (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hmk : Real.exp (R ^ 2 / 4) * (gaussianReal μ 1).real (Set.Icc (μ - R) (μ + R))ᶜ ≤ 2 := by
    rw [← integral_indicator_one measurableSet_Icc.compl, ← integral_const_mul]
    refine (integral_mono (((integrable_const 1).indicator measurableSet_Icc.compl).const_mul _)
      hint fun z ↦ ?_).trans (hmom.trans ((Real.sqrt_le_sqrt (by norm_num)).trans_eq
        (Real.sqrt_sq zero_le_two)))
    by_cases hz : z ∈ (Set.Icc (μ - R) (μ + R))ᶜ
    · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by norm_num))
      have habs : R < |z - μ| := by
        rw [mem_compl_iff, Set.mem_Icc, not_and_or] at hz
        rcases hz with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact (pow_le_pow_left₀ hR habs.le 2).trans_eq (sq_abs _)
    · rw [Set.indicator_of_notMem hz, mul_zero]; exact Real.exp_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hmk (Real.exp_nonneg (-(R ^ 2 / 4)))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_comm _ 2] at h2
  exact h2

end SubsetTVAndTail

/-! ### Section 2: Constructive DGT19 truncated-Gaussian sampler (`lem:truncatedGaussianSampler`) -/

section DGTSampler

/-- Clipped window half-width $R_0(a, \zeta) = 2 \sqrt{\log(8 / (a \min(\zeta, 1/2)))}$. -/
def dgtWindowRadius (a ζ : ℝ) : ℝ := 2 * Real.sqrt (Real.log (8 / (a * min ζ (1 / 2))))

theorem dgtWindowRadius_def (a ζ : ℝ) :
    dgtWindowRadius a ζ = 2 * Real.sqrt (Real.log (8 / (a * min ζ (1 / 2)))) := rfl

/-- Per-interval subdivision count $N(a, \zeta) = \lceil 2 R_0 (R_0 + 1) \rceil_+ + 1$. -/
def dgtSubdivisions (a ζ : ℝ) : ℕ :=
  ⌈2 * dgtWindowRadius a ζ * (dgtWindowRadius a ζ + 1)⌉₊ + 1

theorem dgtSubdivisions_def (a ζ : ℝ) :
    dgtSubdivisions a ζ = ⌈2 * dgtWindowRadius a ζ * (dgtWindowRadius a ζ + 1)⌉₊ + 1 := rfl

/-- Capped rejection trial count
$L(k, \zeta) = \lceil 3 k \log(2 / \min(\zeta, 1/2)) \rceil_+ + 1$. -/
def dgtTrialCount (k : ℕ) (ζ : ℝ) : ℕ := ⌈3 * (k : ℝ) * Real.log (2 / min ζ (1 / 2))⌉₊ + 1

theorem dgtTrialCount_def (k : ℕ) (ζ : ℝ) :
    dgtTrialCount k ζ = ⌈3 * (k : ℝ) * Real.log (2 / min ζ (1 / 2))⌉₊ + 1 := rfl

/-- Explicit operation count of the constructive DGT19 sampler on $k$ closed intervals. -/
def dgtSamplerSteps (k : ℕ) (a ζ : ℝ) : ℕ :=
  k * dgtSubdivisions a ζ + k * dgtTrialCount k ζ + 1

theorem dgtSamplerSteps_def (k : ℕ) (a ζ : ℝ) :
    dgtSamplerSteps k a ζ = k * dgtSubdivisions a ζ + k * dgtTrialCount k ζ + 1 := rfl

/-- `dgtSamplerSteps k a ζ` is antitone in $a > 0$ for $\zeta > 0$. -/
theorem dgtSamplerSteps_antitone_a (k : ℕ) {a₁ a₂ ζ : ℝ} (ha₁ : 0 < a₁) (hle : a₁ ≤ a₂)
    (hζ : 0 < ζ) : dgtSamplerSteps k a₂ ζ ≤ dgtSamplerSteps k a₁ ζ := by
  have hζ₀ : 0 < min ζ (1 / 2) := lt_min hζ (by norm_num)
  have ha₂ : 0 < a₂ := ha₁.trans_le hle
  have hR : dgtWindowRadius a₂ ζ ≤ dgtWindowRadius a₁ ζ :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos ha₁ hζ₀)
        (mul_le_mul_of_nonneg_right hle hζ₀.le)))) zero_le_two
  have hR_nn : 0 ≤ dgtWindowRadius a₂ ζ := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left k
    (Nat.add_le_add_right (Nat.ceil_mono (by nlinarith)) 1)) _) 1

/-- Explicit polynomial upper bound on `dgtSamplerSteps k a ζ` in terms of $k$, $\log(1/a)$, and
$\max(0, \log(1/\zeta))$, matching $\mathrm{poly}(\log(1/a), \log(1/\zeta), k)$ in
`lem:truncatedGaussianSampler`. -/
theorem dgtSamplerSteps_le_poly (k : ℕ) {a ζ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hζ : 0 < ζ) :
    (dgtSamplerSteps k a ζ : ℝ) ≤
      80 * ((k : ℝ) ^ 2 + 1) * (1 + Real.log (1 / a) + max 0 (Real.log (1 / ζ))) := by
  set ζ₀ := min ζ (1 / 2); have hζ₀_pos : 0 < ζ₀ := lt_min hζ (by norm_num)
  have hζ₀_le : ζ₀ ≤ 1 / 2 := min_le_right _ _
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog_a_nn : 0 ≤ Real.log (1 / a) := Real.log_nonneg ((one_le_div ha0).mpr ha1)
  have hlog_ζ₀_le : Real.log (1 / ζ₀) ≤ 1 + max 0 (Real.log (1 / ζ)) := by
    rcases le_total ζ (1 / 2) with hle | hge
    · rw [show ζ₀ = ζ from min_eq_left hle]; linarith [le_max_right 0 (Real.log (1 / ζ))]
    · rw [show ζ₀ = 1 / 2 from min_eq_right hge, one_div_one_div]
      linarith [le_max_left 0 (Real.log (1 / ζ))]
  have hlog_arg : Real.log (8 / (a * ζ₀)) ≤ 4 + Real.log (1 / a) + max 0 (Real.log (1 / ζ)) := by
    have hlog8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num; linarith
    rw [show 8 / (a * ζ₀) = 8 * (1 / a) * (1 / ζ₀) by ring,
      Real.log_mul (mul_ne_zero (by norm_num) (one_div_pos.mpr ha0).ne')
        (one_div_pos.mpr hζ₀_pos).ne', Real.log_mul (by norm_num) (one_div_pos.mpr ha0).ne']
    linarith
  set L := 1 + Real.log (1 / a) + max 0 (Real.log (1 / ζ))
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [le_max_left 0 (Real.log (1 / ζ))]
  set R₀ := dgtWindowRadius a ζ
  have hR₀_nn : 0 ≤ R₀ := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hR₀_sq : R₀ ^ 2 ≤ 16 * L := by
    dsimp only [R₀, dgtWindowRadius]; rw [mul_pow]
    by_cases hnn : 0 ≤ Real.log (8 / (a * ζ₀))
    · rw [Real.sq_sqrt hnn]; dsimp only [L] at *; linarith
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnn)]; nlinarith
  have hceil1 : (dgtSubdivisions a ζ : ℝ) ≤ 68 * L := by
    rw [dgtSubdivisions_def, Nat.cast_add, Nat.cast_one]
    have hR₀_le : R₀ ≤ R₀ ^ 2 + 1 := by nlinarith [sq_nonneg (R₀ - 1 / 2)]
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * R₀ * (R₀ + 1))).le
    nlinarith
  have hlog2_ζ₀ : Real.log (2 / ζ₀) ≤ 2 * L := by
    rw [show 2 / ζ₀ = 2 * (1 / ζ₀) by ring, Real.log_mul two_ne_zero (one_div_pos.mpr hζ₀_pos).ne']
    dsimp [L]; linarith [le_max_left 0 (Real.log (1 / ζ))]
  have hceil2 : (dgtTrialCount k ζ : ℝ) ≤ (6 * (k : ℝ) + 2) * L := by
    rw [dgtTrialCount_def, Nat.cast_add, Nat.cast_one]
    have hnn : 0 ≤ 3 * (k : ℝ) * Real.log (2 / ζ₀) := mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div hζ₀_pos).mpr (by linarith)))
    have hc := (Nat.ceil_lt_add_one hnn).le
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
  rw [dgtSamplerSteps_def, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_one]
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg ((k : ℝ) - 1 / 2)]
  nlinarith

/-- Left endpoint of the `(i, s)` uniform subdivision of
$[l_i, r_i] \cap [\mu - R_0, \mu + R_0]$. -/
def dgtCellLeft {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) (i : Fin k) (s : Fin N) : ℝ :=
  max (l i) (μ - R₀) + ((s : ℝ) / (N : ℝ)) * max (min (r i) (μ + R₀) - max (l i) (μ - R₀)) 0

/-- Right endpoint of the `(i, s)` uniform subdivision of
$[l_i, r_i] \cap [\mu - R_0, \mu + R_0]$. -/
def dgtCellRight {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) (i : Fin k) (s : Fin N) : ℝ :=
  max (l i) (μ - R₀) +
    (((s : ℝ) + 1) / (N : ℝ)) * max (min (r i) (μ + R₀) - max (l i) (μ - R₀)) 0

/-- Supremum of `gaussianPDFReal μ 1` over the `(i, s)` cell. -/
def dgtCellPeak {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) (i : Fin k) (s : Fin N) : ℝ :=
  gaussianPDFReal μ 1
    (max (dgtCellLeft l r μ R₀ N i s) (min μ (dgtCellRight l r μ R₀ N i s)))

/-- Piecewise-constant upper envelope of $\mathbf{1}_{S_0} \phi_{\mu, 1}$ over the $k \times N$
clipped subintervals. -/
def dgtEnvelope {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ i : Fin k, ∑ s : Fin N,
    (Set.Ioc (dgtCellLeft l r μ R₀ N i s) (dgtCellRight l r μ R₀ N i s)).indicator
      (fun _ ↦ dgtCellPeak l r μ R₀ N i s) z

theorem dgtEnvelope_def {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) (z : ℝ) :
    dgtEnvelope l r μ R₀ N z = ∑ i : Fin k, ∑ s : Fin N,
      (Set.Ioc (dgtCellLeft l r μ R₀ N i s) (dgtCellRight l r μ R₀ N i s)).indicator
        (fun _ ↦ dgtCellPeak l r μ R₀ N i s) z := rfl

/-- Total Lebesgue mass of `dgtEnvelope l r μ R₀ N`. -/
def dgtEnvelopeMass {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) : ℝ :=
  ∑ i : Fin k, ∑ s : Fin N,
    dgtCellPeak l r μ R₀ N i s * (dgtCellRight l r μ R₀ N i s - dgtCellLeft l r μ R₀ N i s)

theorem dgtEnvelopeMass_def {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) :
    dgtEnvelopeMass l r μ R₀ N = ∑ i : Fin k, ∑ s : Fin N,
      dgtCellPeak l r μ R₀ N i s *
        (dgtCellRight l r μ R₀ N i s - dgtCellLeft l r μ R₀ N i s) := rfl

/-- Piecewise-uniform proposal measure on $S \cap [\mu - R_0, \mu + R_0]$ with Lebesgue density
proportional to `dgtEnvelope`. -/
def dgtProposalMeasure {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) : Measure ℝ :=
  volume.withDensity (fun z ↦
    ENNReal.ofReal (dgtEnvelope l r μ R₀ N z / dgtEnvelopeMass l r μ R₀ N))

theorem dgtProposalMeasure_def {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) :
    dgtProposalMeasure l r μ R₀ N = volume.withDensity (fun z ↦
      ENNReal.ofReal (dgtEnvelope l r μ R₀ N z / dgtEnvelopeMass l r μ R₀ N)) := rfl

private lemma dgtCellLeft_le_right {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ)
    (i : Fin k) (s : Fin N) : dgtCellLeft l r μ R₀ N i s ≤ dgtCellRight l r μ R₀ N i s := by
  have hsub : dgtCellRight l r μ R₀ N i s - dgtCellLeft l r μ R₀ N i s =
      max (min (r i) (μ + R₀) - max (l i) (μ - R₀)) 0 / (N : ℝ) := by
    simp only [dgtCellLeft, dgtCellRight]; ring
  linarith [hsub ▸ div_nonneg (le_max_right (min (r i) (μ + R₀) - max (l i) (μ - R₀)) 0)
    (Nat.cast_nonneg N)]

private lemma dgtCell_subset_clipped {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) {N : ℕ} (hN : 0 < N)
    (i : Fin k) (s : Fin N) :
    Set.Ioc (dgtCellLeft l r μ R₀ N i s) (dgtCellRight l r μ R₀ N i s) ⊆
      (⋃ j : Fin k, Set.Icc (l j) (r j)) ∩ Set.Icc (μ - R₀) (μ + R₀) := by
  intro z ⟨hz1, hz2⟩
  set c := max (l i) (μ - R₀); set d := min (r i) (μ + R₀)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdc : c < d := by
    by_contra hle; have h0 : max (d - c) 0 = 0 := max_eq_right (by linarith)
    have : dgtCellLeft l r μ R₀ N i s = dgtCellRight l r μ R₀ N i s := by
      simp [dgtCellLeft, dgtCellRight, c, d, h0]
    linarith
  have hc_le : c ≤ dgtCellLeft l r μ R₀ N i s :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (le_max_right _ _))
  have hr_le : dgtCellRight l r μ R₀ N i s ≤ d := by
    dsimp [dgtCellRight, c, d]; rw [max_eq_left (sub_pos.mpr hdc).le]
    have hs1 : ((s : ℝ) + 1) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast s.isLt)
    nlinarith
  exact ⟨Set.mem_iUnion.mpr ⟨i, (le_max_left _ _).trans (hc_le.trans hz1.le),
      (hz2.trans hr_le).trans (min_le_left _ _)⟩,
    (le_max_right _ _).trans (hc_le.trans hz1.le), (hz2.trans hr_le).trans (min_le_right _ _)⟩

private lemma dgtEnvelope_nonneg {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) (z : ℝ) :
    0 ≤ dgtEnvelope l r μ R₀ N z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg μ 1 _) z

private lemma integrable_dgtEnvelope {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) :
    Integrable (dgtEnvelope l r μ R₀ N) :=
  integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc

private lemma integral_dgtEnvelope_eq_mass {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) :
    ∫ z, dgtEnvelope l r μ R₀ N z = dgtEnvelopeMass l r μ R₀ N := by
  simp_rw [dgtEnvelope_def]
  rw [dgtEnvelopeMass_def, integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (dgtCellLeft_le_right l r μ R₀ N i s)),
    smul_eq_mul, mul_comm]

private lemma ae_indicator_gaussianPDFReal_le_dgtEnvelope {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ)
    {N : ℕ} (hN : 0 < N) :
    let S₀ := (⋃ i : Fin k, Set.Icc (l i) (r i)) ∩ Set.Icc (μ - R₀) (μ + R₀)
    ∀ᵐ z ∂(volume : Measure ℝ),
      S₀.indicator (gaussianPDFReal μ 1) z ≤ dgtEnvelope l r μ R₀ N z := by
  intro S₀
  have hF_null : (volume : Measure ℝ) (⋃ i : Fin k, {max (l i) (μ - R₀)}) = 0 :=
    measure_iUnion_null fun _ ↦ Real.volume_singleton
  filter_upwards [compl_mem_ae_iff.mpr hF_null] with z hzF
  by_cases hzS : z ∈ S₀
  · rw [Set.indicator_of_mem hzS]; rcases hzS with ⟨hzU, hzW⟩
    obtain ⟨i, hli, hri⟩ := Set.mem_iUnion.mp hzU
    set c := max (l i) (μ - R₀); set d := min (r i) (μ + R₀)
    have hcz_lt : c < z := lt_of_le_of_ne (max_le hli hzW.1)
      (fun heq ↦ hzF (Set.mem_iUnion.mpr ⟨i, heq.symm⟩))
    have hzd : z ≤ d := le_min hri hzW.2; have hdc : c < d := hcz_lt.trans_le hzd
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set t := (N : ℝ) * ((z - c) / (d - c))
    have ht_pos : 0 < t := mul_pos hN_pos (div_pos (sub_pos.mpr hcz_lt) (sub_pos.mpr hdc))
    have ht_le : t ≤ N := by
      have : (z - c) / (d - c) ≤ 1 := (div_le_one (sub_pos.mpr hdc)).mpr (by linarith); nlinarith
    have hcp : 1 ≤ ⌈t⌉₊ := Nat.ceil_pos.mpr ht_pos; have hcl : ⌈t⌉₊ ≤ N := Nat.ceil_le.mpr ht_le
    let s : Fin N := ⟨⌈t⌉₊ - 1, by omega⟩
    have hz_mem : z ∈ Set.Ioc (dgtCellLeft l r μ R₀ N i s) (dgtCellRight l r μ R₀ N i s) := by
      have hmax : max (d - c) 0 = d - c := max_eq_left (sub_pos.mpr hdc).le
      have hlt_t : (s : ℝ) < t := Nat.lt_ceil.mp (by dsimp [s]; omega)
      have hle_t : t ≤ (s : ℝ) + 1 := by
        rw [show ((s : ℝ) + 1) = (⌈t⌉₊ : ℝ) by exact_mod_cast (show (s : ℕ) + 1 = ⌈t⌉₊ by
          dsimp [s]; omega)]
        exact Nat.le_ceil t
      have h1 : ((s : ℝ) / (N : ℝ)) * (d - c) < z - c := (lt_div_iff₀ (sub_pos.mpr hdc)).mp
        ((div_lt_iff₀ hN_pos).mpr (by simpa [t, mul_comm] using hlt_t))
      have h2 : z - c ≤ (((s : ℝ) + 1) / (N : ℝ)) * (d - c) := (div_le_iff₀ (sub_pos.mpr hdc)).mp
        ((le_div_iff₀ hN_pos).mpr (by simpa [t, mul_comm] using hle_t))
      exact ⟨by simp only [dgtCellLeft, c, d, hmax]; linarith,
        by simp only [dgtCellRight, c, d, hmax]; linarith⟩
    have hpdf_le : gaussianPDFReal μ 1 z ≤ dgtCellPeak l r μ R₀ N i s := by
      dsimp [dgtCellPeak]; set u := dgtCellLeft l r μ R₀ N i s
      set v := dgtCellRight l r μ R₀ N i s; have huv : u ≤ v := hz_mem.1.le.trans hz_mem.2
      have habs : |max u (min μ v) - μ| ≤ |z - μ| := by
        rcases lt_or_ge μ u with hμu | hμu
        · rw [min_eq_left (hμu.le.trans huv), max_eq_left hμu.le, abs_of_pos (sub_pos.mpr hμu),
            abs_of_pos (by linarith [hz_mem.1])]; linarith [hz_mem.1]
        · rcases le_or_gt μ v with hμv | hμv
          · rw [min_eq_left hμv, max_eq_right hμu, sub_self, abs_zero]; exact abs_nonneg _
          · rw [min_eq_right hμv.le, max_eq_right huv, abs_of_neg (sub_neg.mpr hμv),
              abs_of_neg (by linarith [hz_mem.2])]; linarith [hz_mem.2]
      have hsq : (max u (min μ v) - μ) ^ 2 ≤ (z - μ) ^ 2 := by
        rw [← sq_abs (max u (min μ v) - μ), ← sq_abs (z - μ)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    calc gaussianPDFReal μ 1 z
        ≤ (Set.Ioc (dgtCellLeft l r μ R₀ N i s) (dgtCellRight l r μ R₀ N i s)).indicator
            (fun _ ↦ dgtCellPeak l r μ R₀ N i s) z := by
          rw [Set.indicator_of_mem hz_mem]; exact hpdf_le
      _ ≤ ∑ s' : Fin N, (Set.Ioc (dgtCellLeft l r μ R₀ N i s')
            (dgtCellRight l r μ R₀ N i s')).indicator (fun _ ↦ dgtCellPeak l r μ R₀ N i s') z :=
          Finset.single_le_sum (f := fun s' : Fin N ↦ (Set.Ioc (dgtCellLeft l r μ R₀ N i s')
            (dgtCellRight l r μ R₀ N i s')).indicator (fun _ ↦ dgtCellPeak l r μ R₀ N i s') z)
            (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg μ 1 _) z)
            (Finset.mem_univ s)
      _ ≤ dgtEnvelope l r μ R₀ N z := by
          rw [dgtEnvelope_def]
          exact Finset.single_le_sum (f := fun i' : Fin k ↦ ∑ s' : Fin N,
            (Set.Ioc (dgtCellLeft l r μ R₀ N i' s') (dgtCellRight l r μ R₀ N i' s')).indicator
              (fun _ ↦ dgtCellPeak l r μ R₀ N i' s') z)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg μ 1 _) z) (Finset.mem_univ i)
  · rw [Set.indicator_of_notMem hzS]; exact dgtEnvelope_nonneg l r μ R₀ N z

private lemma dgtEnvelopeMass_ge {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) {N : ℕ} (hN : 0 < N) :
    (gaussianReal μ 1).real ((⋃ i : Fin k, Set.Icc (l i) (r i)) ∩ Set.Icc (μ - R₀) (μ + R₀)) ≤
      dgtEnvelopeMass l r μ R₀ N := by
  have hS₀_meas : MeasurableSet
      ((⋃ i : Fin k, Set.Icc (l i) (r i)) ∩ Set.Icc (μ - R₀) (μ + R₀)) :=
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).inter measurableSet_Icc
  rw [gaussianReal_real_eq_integral_indicator μ hS₀_meas, ← integral_dgtEnvelope_eq_mass l r μ R₀ N]
  exact integral_mono_ae ((integrable_gaussianPDFReal μ 1).indicator hS₀_meas)
    (integrable_dgtEnvelope l r μ R₀ N) (ae_indicator_gaussianPDFReal_le_dgtEnvelope l r μ R₀ hN)

private lemma dgtEnvelopeMass_le {k : ℕ} (l r : Fin k → ℝ) (μ : ℝ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {N : ℕ} (hN : 0 < N) (hN_fine : 2 * R₀ * (R₀ + 1) ≤ (N : ℝ)) :
    dgtEnvelopeMass l r μ R₀ N ≤ (k : ℝ) * Real.exp 1 *
      (gaussianReal μ 1).real ((⋃ i : Fin k, Set.Icc (l i) (r i)) ∩ Set.Icc (μ - R₀) (μ + R₀)) := by
  set S₀ := (⋃ i : Fin k, Set.Icc (l i) (r i)) ∩ Set.Icc (μ - R₀) (μ + R₀)
  have hS₀_meas : MeasurableSet S₀ :=
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).inter measurableSet_Icc
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [dgtEnvelopeMass_def]
  have hrow : ∀ i : Fin k, ∑ s : Fin N, dgtCellPeak l r μ R₀ N i s *
      (dgtCellRight l r μ R₀ N i s - dgtCellLeft l r μ R₀ N i s) ≤
      Real.exp 1 * (gaussianReal μ 1).real S₀ := fun i ↦ by
    set c := max (l i) (μ - R₀); set d := min (r i) (μ + R₀)
    by_cases hdc : c < d
    · have hcell : ∀ s : Fin N, dgtCellPeak l r μ R₀ N i s *
          (dgtCellRight l r μ R₀ N i s - dgtCellLeft l r μ R₀ N i s) ≤
          Real.exp 1 * ∫ z, (Set.Ioc (dgtCellLeft l r μ R₀ N i s)
            (dgtCellRight l r μ R₀ N i s)).indicator (gaussianPDFReal μ 1) z := fun s ↦ by
        set u := dgtCellLeft l r μ R₀ N i s; set v := dgtCellRight l r μ R₀ N i s
        set zStar := max u (min μ v); have huv := dgtCellLeft_le_right l r μ R₀ N i s
        have hwidth : (v - u) * R₀ ≤ 1 := by
          rw [show v - u = (d - c) / (N : ℝ) by
            simp only [u, v, dgtCellLeft, dgtCellRight, c, d,
              max_eq_left (sub_pos.mpr hdc).le]; ring, div_mul_eq_mul_div]
          refine (div_le_one hN_pos).mpr ?_
          have hdc_le : d - c ≤ 2 * R₀ := by
            linarith [le_max_right (l i) (μ - R₀), min_le_right (r i) (μ + R₀)]
          nlinarith
        have hu_ge : μ - R₀ ≤ u := (le_max_right (l i) (μ - R₀)).trans
          (le_add_of_nonneg_right (by positivity))
        have hv_le : v ≤ μ + R₀ := (by
          dsimp [v, dgtCellRight, c, d]; rw [max_eq_left (sub_pos.mpr hdc).le]
          have hs1 : ((s : ℝ) + 1) / (N : ℝ) ≤ 1 :=
            (div_le_one hN_pos).mpr (by exact_mod_cast s.isLt)
          nlinarith : v ≤ d).trans (min_le_right _ _)
        have hzStar : u ≤ zStar ∧ zStar ≤ v := ⟨le_max_left _ _, max_le huv (min_le_right _ _)⟩
        have hint_c : ∫ z, (Set.Ioc u v).indicator (fun _ ↦ dgtCellPeak l r μ R₀ N i s) z =
            dgtCellPeak l r μ R₀ N i s * (v - u) := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real,
            Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv), smul_eq_mul, mul_comm]
        rw [← hint_c, ← integral_const_mul]
        refine integral_mono
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
            measurableSet_Ioc)
          (((integrable_gaussianPDFReal μ 1).indicator measurableSet_Ioc).const_mul _)
          fun z ↦ ?_
        by_cases hz : z ∈ Set.Ioc u v
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          change gaussianPDFReal μ 1 zStar ≤ Real.exp 1 * gaussianPDFReal μ 1 z
          simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have h1 : |z - zStar| ≤ v - u := abs_le.mpr ⟨by linarith [hz.1, hzStar.2],
            by linarith [hz.2, hzStar.1]⟩
          have h2 : |(z - μ) + (zStar - μ)| ≤ 2 * R₀ := abs_le.mpr ⟨by linarith [hz.1, hzStar.1],
            by linarith [hz.2, hzStar.2]⟩
          have hp := mul_le_mul h1 h2 (abs_nonneg _) (sub_nonneg.mpr huv)
          rw [← abs_mul, show (z - zStar) * ((z - μ) + (zStar - μ)) =
            (z - μ) ^ 2 - (zStar - μ) ^ 2 by ring] at hp
          linarith [(le_abs_self _).trans hp]
        · simp [hz]
      calc ∑ s : Fin N, dgtCellPeak l r μ R₀ N i s *
            (dgtCellRight l r μ R₀ N i s - dgtCellLeft l r μ R₀ N i s)
          ≤ Real.exp 1 * ∫ z, ∑ s : Fin N, (Set.Ioc (dgtCellLeft l r μ R₀ N i s)
              (dgtCellRight l r μ R₀ N i s)).indicator (gaussianPDFReal μ 1) z := by
            rw [integral_finsetSum _ fun _ _ ↦ (integrable_gaussianPDFReal μ 1).indicator
              measurableSet_Ioc, Finset.mul_sum]
            exact Finset.sum_le_sum fun s _ ↦ hcell s
        _ ≤ Real.exp 1 * (gaussianReal μ 1).real S₀ := by
            rw [gaussianReal_real_eq_integral_indicator μ hS₀_meas]
            refine mul_le_mul_of_nonneg_left (integral_mono
              (integrable_finsetSum _ fun _ _ ↦ (integrable_gaussianPDFReal μ 1).indicator
                measurableSet_Ioc) ((integrable_gaussianPDFReal μ 1).indicator hS₀_meas)
              fun z ↦ ?_) (Real.exp_nonneg _)
            by_cases hex : ∃ s : Fin N, z ∈ Set.Ioc (dgtCellLeft l r μ R₀ N i s)
                (dgtCellRight l r μ R₀ N i s)
            · obtain ⟨s₀, hs₀⟩ := hex
              rw [Set.indicator_of_mem (dgtCell_subset_clipped l r μ R₀ hN i s₀ hs₀),
                Finset.sum_eq_single s₀]
              · rw [Set.indicator_of_mem hs₀]
              · intro s₁ _ hs₁
                refine Set.indicator_of_notMem (fun hs₁_mem ↦ hs₁ ?_) _
                rcases lt_or_gt_of_ne hs₁ with hlt | hgt
                · have h1 : (s₁ : ℝ) + 1 ≤ (s₀ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
                  have hle : dgtCellRight l r μ R₀ N i s₁ ≤ dgtCellLeft l r μ R₀ N i s₀ := by
                    dsimp [dgtCellRight, dgtCellLeft, c, d]; gcongr
                  linarith [hs₁_mem.2, hs₀.1]
                · have h1 : (s₀ : ℝ) + 1 ≤ (s₁ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
                  have hle : dgtCellRight l r μ R₀ N i s₀ ≤ dgtCellLeft l r μ R₀ N i s₁ := by
                    dsimp [dgtCellRight, dgtCellLeft, c, d]; gcongr
                  linarith [hs₀.2, hs₁_mem.1]
              · intro h; exact (h (Finset.mem_univ s₀)).elim
            · push Not at hex
              rw [Finset.sum_eq_zero fun s _ ↦ Set.indicator_of_notMem (hex s) _]
              exact Set.indicator_nonneg (fun y _ ↦ gaussianPDFReal_nonneg μ 1 y) z
    · have h0 : max (d - c) 0 = 0 := max_eq_right (by linarith)
      simp only [show ∀ s : Fin N, dgtCellRight l r μ R₀ N i s - dgtCellLeft l r μ R₀ N i s = 0
        from fun s ↦ by simp [dgtCellLeft, dgtCellRight, c, d, h0], mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (Real.exp_nonneg _) measureReal_nonneg
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])

private lemma isProbabilityMeasure_dgtProposalMeasure {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ)
    (N : ℕ) (hW : 0 < dgtEnvelopeMass l r μ R₀ N) :
    IsProbabilityMeasure (dgtProposalMeasure l r μ R₀ N) := by
  refine ⟨?_⟩
  rw [dgtProposalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_dgtEnvelope l r μ R₀ N).div_const _)
      (ae_of_all _ fun z ↦ div_nonneg (dgtEnvelope_nonneg l r μ R₀ N z) hW.le),
    integral_div, integral_dgtEnvelope_eq_mass l r μ R₀ N, div_self hW.ne', ENNReal.ofReal_one]

/-- Acceptance predicate for a single DGT19 rejection trial `(z, u) ∈ ℝ × [0, 1]`. -/
def dgtAcceptSet {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    p.1 ∈ (⋃ i : Fin k, Set.Icc (l i) (r i)) ∩ Set.Icc (μ - R₀) (μ + R₀) ∧
      0 ≤ p.2 ∧ p.2 * dgtEnvelope l r μ R₀ N p.1 ≤ gaussianPDFReal μ 1 p.1}

theorem dgtAcceptSet_def {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) :
    dgtAcceptSet l r μ R₀ N = {p : ℝ × ℝ |
      p.1 ∈ (⋃ i : Fin k, Set.Icc (l i) (r i)) ∩ Set.Icc (μ - R₀) (μ + R₀) ∧
        0 ≤ p.2 ∧ p.2 * dgtEnvelope l r μ R₀ N p.1 ≤ gaussianPDFReal μ 1 p.1} := rfl

/-- Explicit $L$-trial capped rejection-sampling algorithm returning the first accepted proposal or
the fallback draw `z_fb`. -/
def dgtRejectionSampler {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) :
    ∀ (L : ℕ), (Fin L → ℝ × ℝ) × ℝ → ℝ
  | 0, (_, z_fb) => z_fb
  | L + 1, (trials, z_fb) =>
      @ite ℝ (trials 0 ∈ dgtAcceptSet l r μ R₀ N) (Classical.propDecidable _)
        (trials 0).1 (dgtRejectionSampler l r μ R₀ N L (fun t ↦ trials t.succ, z_fb))

/-- Fallback point in $S = \bigcup_{i < k} [l_i, r_i]$ when nonempty, or `0`. -/
def dgtFallbackPoint {k : ℕ} (l r : Fin k → ℝ) : ℝ :=
  @dite ℝ (∃ i : Fin k, l i ≤ r i) (Classical.propDecidable _)
    (fun h ↦ l (Classical.choose h)) (fun _ ↦ 0)

/-- Output distribution of the constructive DGT19 approximate truncated-Gaussian sampler on
$S = \bigcup_{i < k} [l_i, r_i]$ at mean $\mu$ and accuracy $\zeta$. -/
def dgtTruncatedGaussianMeasure {k : ℕ} (l r : Fin k → ℝ) (μ ζ : ℝ) : Measure ℝ :=
  let S := ⋃ i : Fin k, Set.Icc (l i) (r i)
  let a := (gaussianReal μ 1).real S
  @ite (Measure ℝ) (0 < a ∧ 0 < ζ) (Classical.propDecidable _)
    (let R₀ := dgtWindowRadius a ζ; let N := dgtSubdivisions a ζ; let L := dgtTrialCount k ζ
     let S₀ := S ∩ Set.Icc (μ - R₀) (μ + R₀)
     let p_acc := (gaussianReal μ 1).real S₀ / dgtEnvelopeMass l r μ R₀ N
     let q_rej := (1 - p_acc) ^ L
     ENNReal.ofReal (1 - q_rej) • truncatedNormalMeasure μ 1 S₀ +
       ENNReal.ofReal q_rej • dgtProposalMeasure l r μ R₀ N)
    (@ite (Measure ℝ) (0 < a) (Classical.propDecidable _) (truncatedNormalMeasure μ 1 S)
      (@ite (Measure ℝ) (∃ i : Fin k, l i ≤ r i) (Classical.propDecidable _)
        (Measure.dirac (dgtFallbackPoint l r)) (gaussianReal 0 1)))

private lemma ite_classical_pos {α : Sort*} {c : Prop} (h : c) (t e : α) :
    @ite α c (Classical.propDecidable c) t e = t :=
  (@ite_eq_left_iff α c (Classical.propDecidable c) t e).mpr (absurd h ·)

private lemma ite_classical_neg {α : Sort*} {c : Prop} (h : ¬c) (t e : α) :
    @ite α c (Classical.propDecidable c) t e = e :=
  (@ite_eq_right_iff α c (Classical.propDecidable c) t e).mpr (absurd · h)

private lemma dite_classical_pos {α : Sort*} {c : Prop} (h : c) (t : c → α) (e : ¬c → α) :
    @dite α c (Classical.propDecidable c) t e = t h := by
  cases Classical.propDecidable c with | isTrue _ => rfl | isFalse hn => exact absurd h hn

/-- Unfolding formula for `dgtTruncatedGaussianMeasure` in the active regime
$0 < \mathcal{N}(S; \mu, 1)$ and $0 < \zeta$. -/
theorem dgtTruncatedGaussianMeasure_of_pos {k : ℕ} (l r : Fin k → ℝ) {μ ζ : ℝ}
    (ha : 0 < (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i))) (hζ : 0 < ζ) :
    let S := ⋃ i : Fin k, Set.Icc (l i) (r i)
    let a := (gaussianReal μ 1).real S
    let R₀ := dgtWindowRadius a ζ; let N := dgtSubdivisions a ζ; let L := dgtTrialCount k ζ
    let S₀ := S ∩ Set.Icc (μ - R₀) (μ + R₀)
    let p_acc := (gaussianReal μ 1).real S₀ / dgtEnvelopeMass l r μ R₀ N
    let q_rej := (1 - p_acc) ^ L
    dgtTruncatedGaussianMeasure l r μ ζ =
      ENNReal.ofReal (1 - q_rej) • truncatedNormalMeasure μ 1 S₀ +
        ENNReal.ofReal q_rej • dgtProposalMeasure l r μ R₀ N := by
  dsimp only [dgtTruncatedGaussianMeasure]; exact ite_classical_pos ⟨ha, hζ⟩ _ _

/-- Fallback distribution for `dgtTruncatedGaussianMeasure` when `S = ⋃ i, [l_i, r_i]` is empty. -/
theorem dgtTruncatedGaussianMeasure_of_not_nonempty {k : ℕ} (l r : Fin k → ℝ) (μ ζ : ℝ)
    (hne : ¬ (⋃ i : Fin k, Set.Icc (l i) (r i)).Nonempty) :
    dgtTruncatedGaussianMeasure l r μ ζ = gaussianReal 0 1 := by
  have hemp : (⋃ i : Fin k, Set.Icc (l i) (r i)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  have hzero : (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i)) = 0 := by
    rw [hemp, measureReal_empty]
  have hno : ¬ ∃ i : Fin k, l i ≤ r i := fun ⟨i, hi⟩ ↦ by
    have : l i ∈ (⋃ j : Fin k, Set.Icc (l j) (r j)) := Set.mem_iUnion.mpr ⟨i, le_rfl, hi⟩
    rw [hemp] at this; exact this
  dsimp only [dgtTruncatedGaussianMeasure]
  rw [ite_classical_neg (fun h : 0 < (gaussianReal μ 1).real _ ∧ 0 < ζ ↦ by
      rw [hzero] at h; exact lt_irrefl 0 h.1),
    ite_classical_neg (fun h : 0 < (gaussianReal μ 1).real _ ↦ by
      rw [hzero] at h; exact lt_irrefl 0 h),
    ite_classical_neg hno]

private lemma gaussianReal_clipped_pos {k : ℕ} (l r : Fin k → ℝ) {μ ζ : ℝ}
    (ha : 0 < (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i))) (hζ : 0 < ζ) :
    let S := ⋃ i : Fin k, Set.Icc (l i) (r i)
    let a := (gaussianReal μ 1).real S
    let R₀ := dgtWindowRadius a ζ; let S₀ := S ∩ Set.Icc (μ - R₀) (μ + R₀)
    (gaussianReal μ 1).real (S \ S₀) ≤ (min ζ (1 / 2) / 4) * a ∧
      (7 / 8 : ℝ) * a ≤ (gaussianReal μ 1).real S₀ := by
  intro S a R₀ S₀
  set ζ₀ := min ζ (1 / 2); have hζ₀_pos : 0 < ζ₀ := lt_min hζ (by norm_num)
  have hζ₀_le : ζ₀ ≤ 1 / 2 := min_le_right _ _; have ha_le1 : a ≤ 1 := measureReal_le_one
  have hlog_nn : 0 ≤ Real.log (8 / (a * ζ₀)) :=
    Real.log_nonneg ((one_le_div (mul_pos ha hζ₀_pos)).mpr (by nlinarith))
  have hR₀_nn : 0 ≤ R₀ := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hexp_R₀ : Real.exp (-(R₀ ^ 2 / 4)) = a * ζ₀ / 8 := by
    rw [show R₀ ^ 2 / 4 = Real.log (8 / (a * ζ₀)) by
      dsimp [R₀, dgtWindowRadius]; rw [mul_pow, Real.sq_sqrt hlog_nn]; ring,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hdiff_le : (gaussianReal μ 1).real (S \ S₀) ≤ (ζ₀ / 4) * a := by
    calc (gaussianReal μ 1).real (S \ S₀)
        ≤ (gaussianReal μ 1).real (Set.Icc (μ - R₀) (μ + R₀))ᶜ :=
          measureReal_mono (fun z ⟨hzS, hzS₀⟩ hzW ↦ hzS₀ ⟨hzS, hzW⟩) (measure_ne_top _ _)
      _ ≤ 2 * Real.exp (-(R₀ ^ 2 / 4)) := gaussianReal_tail_outside_Icc_le μ hR₀_nn
      _ = (ζ₀ / 4) * a := by rw [hexp_R₀]; ring
  have hS₀_meas : MeasurableSet S₀ :=
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).inter measurableSet_Icc
  have hunion := measureReal_union_add_inter (μ := gaussianReal μ 1) (s := S \ S₀) hS₀_meas
  rw [Set.sdiff_union_of_subset inter_subset_left, Set.sdiff_inter_self,
    measureReal_empty, add_zero] at hunion
  refine ⟨hdiff_le, ?_⟩
  change a = (gaussianReal μ 1).real (S \ S₀) + (gaussianReal μ 1).real S₀ at hunion; nlinarith

/-- `dgtTruncatedGaussianMeasure` is unconditionally a probability measure. -/
instance isProbabilityMeasure_dgtTruncatedGaussianMeasure {k : ℕ} (l r : Fin k → ℝ) (μ ζ : ℝ) :
    IsProbabilityMeasure (dgtTruncatedGaussianMeasure l r μ ζ) := by
  dsimp only [dgtTruncatedGaussianMeasure]
  by_cases h1 : 0 < (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i)) ∧ 0 < ζ
  · rw [ite_classical_pos h1]; rcases h1 with ⟨ha, hζ⟩
    set S := ⋃ i : Fin k, Set.Icc (l i) (r i); set a := (gaussianReal μ 1).real S
    set R₀ := dgtWindowRadius a ζ; set N := dgtSubdivisions a ζ; set L := dgtTrialCount k ζ
    set S₀ := S ∩ Set.Icc (μ - R₀) (μ + R₀)
    have hS₀_pos : 0 < (gaussianReal μ 1).real S₀ := by
      linarith [(gaussianReal_clipped_pos l r ha hζ).2]
    have hN : 0 < N := by simp only [N, dgtSubdivisions]; omega
    have hW_ge := dgtEnvelopeMass_ge l r μ R₀ hN
    have hW_pos : 0 < dgtEnvelopeMass l r μ R₀ N := hS₀_pos.trans_le hW_ge
    have hp_nn := div_nonneg hS₀_pos.le hW_pos.le; have hp_le1 := (div_le_one hW_pos).mpr hW_ge
    set q := (1 - (gaussianReal μ 1).real S₀ / dgtEnvelopeMass l r μ R₀ N) ^ L
    have hq0 : 0 ≤ q := pow_nonneg (by linarith) L
    have hq1 : q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have _ := isProbabilityMeasure_truncatedNormalMeasure_of_pos μ hS₀_pos
    have _ := isProbabilityMeasure_dgtProposalMeasure l r μ R₀ N hW_pos
    exact ⟨by
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) hq0, sub_add_cancel, ENNReal.ofReal_one]⟩
  · rw [ite_classical_neg h1]
    by_cases h2 : 0 < (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i))
    · rw [ite_classical_pos h2]; exact isProbabilityMeasure_truncatedNormalMeasure_of_pos μ h2
    · rw [ite_classical_neg h2]
      by_cases h3 : ∃ i : Fin k, l i ≤ r i
      · rw [ite_classical_pos h3]; infer_instance
      · rw [ite_classical_neg h3]; infer_instance

/-- Whenever $S = \bigcup_{i < k} [l_i, r_i]$ is nonempty, `dgtTruncatedGaussianMeasure` assigns
zero mass to $S^\mathrm{c}$. -/
theorem dgtTruncatedGaussianMeasure_compl_eq_zero {k : ℕ} (l r : Fin k → ℝ) (μ ζ : ℝ)
    (hne : (⋃ i : Fin k, Set.Icc (l i) (r i)).Nonempty) :
    (dgtTruncatedGaussianMeasure l r μ ζ) (⋃ i : Fin k, Set.Icc (l i) (r i))ᶜ = 0 := by
  have hS_meas : MeasurableSet (⋃ i : Fin k, Set.Icc (l i) (r i)) :=
    MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hex : ∃ i : Fin k, l i ≤ r i := by
    obtain ⟨z, hz⟩ := hne; obtain ⟨i, hli, hri⟩ := Set.mem_iUnion.mp hz; exact ⟨i, hli.trans hri⟩
  dsimp only [dgtTruncatedGaussianMeasure]
  by_cases h1 : 0 < (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i)) ∧ 0 < ζ
  · rw [ite_classical_pos h1]
    set S := ⋃ i : Fin k, Set.Icc (l i) (r i); set a := (gaussianReal μ 1).real S
    set R₀ := dgtWindowRadius a ζ; set N := dgtSubdivisions a ζ
    set S₀ := S ∩ Set.Icc (μ - R₀) (μ + R₀)
    have hN : 0 < N := by simp only [N, dgtSubdivisions]; omega
    have h1_zero : truncatedNormalMeasure μ 1 S₀ Sᶜ = 0 := measure_mono_null
      (compl_subset_compl.mpr inter_subset_left)
      ((ae_iff).mp (ae_mem_truncatedNormalMeasure μ (hS_meas.inter measurableSet_Icc)))
    have h2_zero : dgtProposalMeasure l r μ R₀ N Sᶜ = 0 := by
      rw [dgtProposalMeasure_def, withDensity_apply _ hS_meas.compl,
        setLIntegral_congr_fun hS_meas.compl (g := fun _ ↦ 0) fun z hz ↦ by
          have hzero : dgtEnvelope l r μ R₀ N z = 0 := by
            rw [dgtEnvelope_def]
            exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun s _ ↦
              Set.indicator_of_notMem
                (fun hm ↦ hz (dgtCell_subset_clipped l r μ R₀ hN i s hm).1) _
          simp [hzero], lintegral_zero]
    simp [h1_zero, h2_zero]
  · rw [ite_classical_neg h1]
    by_cases h2 : 0 < (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i))
    · rw [ite_classical_pos h2]; exact (ae_iff).mp (ae_mem_truncatedNormalMeasure μ hS_meas)
    · rw [ite_classical_neg h2, ite_classical_pos hex, Measure.dirac_apply' _ hS_meas.compl]
      have hmem : dgtFallbackPoint l r ∈ ⋃ i : Fin k, Set.Icc (l i) (r i) := by
        dsimp only [dgtFallbackPoint]; rw [dite_classical_pos hex]
        exact Set.mem_iUnion.mpr ⟨Classical.choose hex, le_rfl, Classical.choose_spec hex⟩
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _

private lemma measurableSet_dgtAcceptSet {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) :
    MeasurableSet (dgtAcceptSet l r μ R₀ N) := by
  have hS₀ : MeasurableSet
      ((⋃ i : Fin k, Set.Icc (l i) (r i)) ∩ Set.Icc (μ - R₀) (μ + R₀)) :=
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).inter measurableSet_Icc
  have henv : Measurable (dgtEnvelope l r μ R₀ N) := Finset.measurable_sum _ fun _ _ ↦
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc
  rw [dgtAcceptSet_def]
  exact (hS₀.preimage measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_snd.mul (henv.comp measurable_fst))
        ((measurable_gaussianPDFReal μ 1).comp measurable_fst)))

private lemma measurable_dgtRejectionSampler {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) (N : ℕ) :
    ∀ L : ℕ, Measurable (dgtRejectionSampler l r μ R₀ N L)
  | 0 => measurable_snd
  | L + 1 => by
      classical
      have h0 : MeasurableSet {w : (Fin (L + 1) → ℝ × ℝ) × ℝ | w.1 0 ∈ dgtAcceptSet l r μ R₀ N} :=
        (measurableSet_dgtAcceptSet l r μ R₀ N).preimage
          ((measurable_pi_apply (0 : Fin (L + 1))).comp measurable_fst)
      have hrec : Measurable (fun w : (Fin (L + 1) → ℝ × ℝ) × ℝ ↦
          dgtRejectionSampler l r μ R₀ N L (fun t ↦ w.1 t.succ, w.2)) :=
        (measurable_dgtRejectionSampler l r μ R₀ N L).comp ((measurable_pi_iff.mpr fun t ↦
          (measurable_pi_apply t.succ).comp measurable_fst).prodMk measurable_snd)
      exact Measurable.ite h0 (measurable_fst.comp
        ((measurable_pi_apply (0 : Fin (L + 1))).comp measurable_fst)) hrec

private lemma single_trial_accept_apply {k : ℕ} (l r : Fin k → ℝ) (μ R₀ : ℝ) {N : ℕ} (hN : 0 < N)
    (hS₀_pos : 0 < (gaussianReal μ 1).real
      ((⋃ i : Fin k, Set.Icc (l i) (r i)) ∩ Set.Icc (μ - R₀) (μ + R₀)))
    {E : Set ℝ} (hE : MeasurableSet E) :
    let S₀ := (⋃ i : Fin k, Set.Icc (l i) (r i)) ∩ Set.Icc (μ - R₀) (μ + R₀)
    (dgtProposalMeasure l r μ R₀ N |>.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        ({p : ℝ × ℝ | p.1 ∈ E} ∩ dgtAcceptSet l r μ R₀ N) =
      ENNReal.ofReal ((gaussianReal μ 1).real S₀ / dgtEnvelopeMass l r μ R₀ N) *
        truncatedNormalMeasure μ 1 S₀ E := by
  intro S₀; set W := dgtEnvelopeMass l r μ R₀ N; set U₀ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hS₀_meas : MeasurableSet S₀ :=
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).inter measurableSet_Icc
  have hW_pos : 0 < W := hS₀_pos.trans_le (dgtEnvelopeMass_ge l r μ R₀ hN)
  have _ := isProbabilityMeasure_dgtProposalMeasure l r μ R₀ N hW_pos
  have _ : IsProbabilityMeasure U₀ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hm_set : MeasurableSet ({p : ℝ × ℝ | p.1 ∈ E} ∩ dgtAcceptSet l r μ R₀ N) :=
    (hE.preimage measurable_fst).inter (measurableSet_dgtAcceptSet l r μ R₀ N)
  have henv_meas : Measurable (dgtEnvelope l r μ R₀ N) := Finset.measurable_sum _ fun _ _ ↦
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc
  rw [Measure.prod_apply hm_set, dgtProposalMeasure_def, lintegral_withDensity_eq_lintegral_mul
    volume ((henv_meas.div_const W).ennreal_ofReal) (measurable_measure_prodMk_left hm_set)]
  have hae : ∀ᵐ z ∂(volume : Measure ℝ),
      ((fun x ↦ ENNReal.ofReal (dgtEnvelope l r μ R₀ N x / W)) *
        fun z ↦ U₀ (Prod.mk z ⁻¹' ({p : ℝ × ℝ | p.1 ∈ E} ∩ dgtAcceptSet l r μ R₀ N))) z =
      ENNReal.ofReal ((S₀ ∩ E).indicator (gaussianPDFReal μ 1) z / W) := by
    filter_upwards [ae_indicator_gaussianPDFReal_le_dgtEnvelope l r μ R₀ hN] with z hdom
    dsimp only [Pi.mul_apply]
    by_cases hz : z ∈ S₀ ∩ E
    · rw [Set.indicator_of_mem hz]; have hzS₀ : z ∈ S₀ := hz.1
      rw [Set.indicator_of_mem hzS₀] at hdom
      have hH_pos : 0 < dgtEnvelope l r μ R₀ N z :=
        (gaussianPDFReal_pos μ 1 z one_ne_zero).trans_le hdom
      have hpre : Prod.mk z ⁻¹' ({p : ℝ × ℝ | p.1 ∈ E} ∩ dgtAcceptSet l r μ R₀ N) =
          Set.Icc 0 (gaussianPDFReal μ 1 z / dgtEnvelope l r μ R₀ N z) := by
        ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hz.2, true_and,
          dgtAcceptSet_def, Set.mem_Icc, le_div_iff₀ hH_pos]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hzS₀.1, hzS₀.2⟩, h⟩⟩
      rw [hpre, Measure.restrict_apply measurableSet_Icc, Set.Icc_inter_Icc, max_self,
        min_eq_left ((div_le_one hH_pos).mpr hdom), Real.volume_Icc, sub_zero,
        ← ENNReal.ofReal_mul (div_nonneg hH_pos.le hW_pos.le)]
      congr 1; field_simp [hH_pos.ne', hW_pos.ne']
    · rw [Set.indicator_of_notMem hz, zero_div, ENNReal.ofReal_zero]
      have hpre : Prod.mk z ⁻¹' ({p : ℝ × ℝ | p.1 ∈ E} ∩ dgtAcceptSet l r μ R₀ N) = ∅ := by
        ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
          dgtAcceptSet_def, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hzE hzS₀ _ _ ↦ hz ⟨hzS₀, hzE⟩
      rw [hpre, measure_empty, mul_zero]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal
    (((integrable_gaussianPDFReal μ 1).indicator (hS₀_meas.inter hE)).div_const W)
    (ae_of_all _ fun z ↦ div_nonneg
      (Set.indicator_nonneg (fun y _ ↦ gaussianPDFReal_nonneg μ 1 y) z) hW_pos.le),
    integral_div, ← gaussianReal_real_eq_integral_indicator μ (hS₀_meas.inter hE),
    truncatedNormalMeasure_def, ProbabilityTheory.cond_apply' hE,
    ← ofReal_measureReal (μ := gaussianReal μ 1) (s := S₀ ∩ E),
    ← ofReal_measureReal (μ := gaussianReal μ 1) (s := S₀),
    ← ENNReal.ofReal_inv_of_pos hS₀_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hS₀_pos.le),
    ← ENNReal.ofReal_mul (div_nonneg hS₀_pos.le hW_pos.le)]
  congr 1; field_simp [hS₀_pos.ne', hW_pos.ne']

/-- **Soundness of the explicit $L$-step rejection sampler (`HasLaw`)**: under $L$ i.i.d. draws
from `dgtProposalMeasure ×ˢ Unif[0, 1]` and an independent fallback draw from
`dgtProposalMeasure`, `dgtRejectionSampler` has exact pushforward law
`dgtTruncatedGaussianMeasure l r μ ζ`. -/
theorem hasLaw_dgtRejectionSampler {k : ℕ} (l r : Fin k → ℝ) {μ ζ : ℝ}
    (ha : 0 < (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i))) (hζ : 0 < ζ) :
    let a := (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i))
    let R₀ := dgtWindowRadius a ζ; let N := dgtSubdivisions a ζ; let L := dgtTrialCount k ζ
    let π₀ := dgtProposalMeasure l r μ R₀ N
    let τ := π₀.prod (volume.restrict (Set.Icc (0 : ℝ) 1))
    HasLaw (dgtRejectionSampler l r μ R₀ N L) (dgtTruncatedGaussianMeasure l r μ ζ)
      ((Measure.pi fun _ : Fin L ↦ τ).prod π₀) := by
  intro a R₀ N L π₀ τ
  set S₀ := (⋃ i : Fin k, Set.Icc (l i) (r i)) ∩ Set.Icc (μ - R₀) (μ + R₀)
  have hS₀_pos : 0 < (gaussianReal μ 1).real S₀ := by
    linarith [(gaussianReal_clipped_pos l r ha hζ).2]
  have hN : 0 < N := by simp only [N, dgtSubdivisions]; omega
  have hW_ge := dgtEnvelopeMass_ge l r μ R₀ hN
  have hW_pos : 0 < dgtEnvelopeMass l r μ R₀ N := hS₀_pos.trans_le hW_ge
  have _ := isProbabilityMeasure_dgtProposalMeasure l r μ R₀ N hW_pos
  have _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have _ := isProbabilityMeasure_truncatedNormalMeasure_of_pos μ hS₀_pos
  set p_acc := (gaussianReal μ 1).real S₀ / dgtEnvelopeMass l r μ R₀ N
  have hp_nn := div_nonneg hS₀_pos.le hW_pos.le; have hp_le1 := (div_le_one hW_pos).mpr hW_ge
  have hτAc : τ (dgtAcceptSet l r μ R₀ N)ᶜ = ENNReal.ofReal (1 - p_acc) := by
    have hτA : τ (dgtAcceptSet l r μ R₀ N) = ENNReal.ofReal p_acc := by
      simpa [τ, π₀, S₀, p_acc] using single_trial_accept_apply l r μ R₀ hN hS₀_pos .univ
    rw [measure_compl (measurableSet_dgtAcceptSet l r μ R₀ N) (measure_ne_top _ _),
      measure_univ, hτA, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp_nn]
  have hind : ∀ m : ℕ,
      ((Measure.pi fun _ : Fin m ↦ τ).prod π₀).map (dgtRejectionSampler l r μ R₀ N m) =
        ENNReal.ofReal (1 - (1 - p_acc) ^ m) • truncatedNormalMeasure μ 1 S₀ +
          ENNReal.ofReal ((1 - p_acc) ^ m) • π₀ := by
    intro m; induction m with
    | zero =>
        ext E hE; rw [Measure.map_apply (measurable_dgtRejectionSampler l r μ R₀ N 0) hE]
        have hpre : dgtRejectionSampler l r μ R₀ N 0 ⁻¹' E = Set.univ ×ˢ E := by
          ext; simp [dgtRejectionSampler]
        rw [hpre, Measure.prod_prod, measure_univ, one_mul]; simp
    | succ m ih =>
        ext E hE; rw [Measure.map_apply (measurable_dgtRejectionSampler l r μ R₀ N (m + 1)) hE]
        set A := dgtAcceptSet l r μ R₀ N; have hmA := measurableSet_dgtAcceptSet l r μ R₀ N
        set e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ × ℝ) 0
        set ev := (e0.prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc
        have hmp : MeasurePreserving ev ((Measure.pi fun _ : Fin (m + 1) ↦ τ).prod π₀)
            (τ.prod ((Measure.pi fun _ : Fin m ↦ τ).prod π₀)) :=
          ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ τ) 0).prod
            (MeasurePreserving.id π₀)).trans (measurePreserving_prodAssoc _ _ _)
        have hpre_eq : dgtRejectionSampler l r μ R₀ N (m + 1) ⁻¹' E =
            ev ⁻¹' ((({p : ℝ × ℝ | p.1 ∈ E} ∩ A) ×ˢ Set.univ) ∪
              (Aᶜ ×ˢ (dgtRejectionSampler l r μ R₀ N m ⁻¹' E))) := by
          ext ⟨trials, z_fb⟩
          change dgtRejectionSampler l r μ R₀ N (m + 1) (trials, z_fb) ∈ E ↔
            (trials 0, (fun t : Fin m ↦ trials t.succ, z_fb)) ∈ (({p : ℝ × ℝ | p.1 ∈ E} ∩ A) ×ˢ
              Set.univ) ∪ (Aᶜ ×ˢ (dgtRejectionSampler l r μ R₀ N m ⁻¹' E))
          dsimp only [dgtRejectionSampler]; split_ifs with hacc <;> simp [A, hacc]
        have hm1 : MeasurableSet (({p : ℝ × ℝ | p.1 ∈ E} ∩ A) ×ˢ
            (Set.univ : Set ((Fin m → ℝ × ℝ) × ℝ))) :=
          ((hE.preimage measurable_fst).inter hmA).prod .univ
        have hm2 : MeasurableSet (Aᶜ ×ˢ (dgtRejectionSampler l r μ R₀ N m ⁻¹' E)) :=
          hmA.compl.prod (hE.preimage (measurable_dgtRejectionSampler l r μ R₀ N m))
        have hdisj : Disjoint (({p : ℝ × ℝ | p.1 ∈ E} ∩ A) ×ˢ
            (Set.univ : Set ((Fin m → ℝ × ℝ) × ℝ)))
            (Aᶜ ×ˢ (dgtRejectionSampler l r μ R₀ N m ⁻¹' E)) :=
          Set.disjoint_left.mpr fun _ hp1 hp2 ↦ hp2.1 hp1.1.2
        rw [hpre_eq, hmp.measure_preimage (hm1.union hm2).nullMeasurableSet,
          measure_union hdisj hm2, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
          single_trial_accept_apply l r μ R₀ hN hS₀_pos hE, hτAc,
          ← Measure.map_apply (measurable_dgtRejectionSampler l r μ R₀ N m) hE, ih]
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_mul (by linarith), ← add_assoc, ← add_mul,
          ← ENNReal.ofReal_add hp_nn (mul_nonneg (by linarith)
            (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))))]
        congr 2 <;> congr 1 <;> ring
  exact ⟨(measurable_dgtRejectionSampler l r μ R₀ N L).aemeasurable,
    (hind L).trans (dgtTruncatedGaussianMeasure_of_pos l r ha hζ).symm⟩

/-- **Constructive Lemma 13 of DGT19 (`lem:truncatedGaussianSampler`)**: for any union of $k$
closed intervals $S = \bigcup_{i < k} [l_i, r_i]$ with $a = \mathcal{N}(S; \mu, 1) > 0$ and any
$\zeta > 0$, `dgtTruncatedGaussianMeasure l r μ ζ` is supported on $S$, satisfies
$\frac{1}{2} \mathrm{tvDist}(\text{sampler}, \mathcal{N}(\mu, 1, S)) \le \zeta$, and runs in
`dgtSamplerSteps k a ζ ≤ 80 (k^2 + 1)(1 + log(1/a) + max 0 (log(1/ζ)))` operations. -/
theorem dgtTruncatedGaussianSampler_spec {k : ℕ} (l r : Fin k → ℝ) {μ ζ : ℝ}
    (ha : 0 < (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i))) (hζ : 0 < ζ) :
    let S := ⋃ i : Fin k, Set.Icc (l i) (r i)
    let a := (gaussianReal μ 1).real S
    (dgtTruncatedGaussianMeasure l r μ ζ) Sᶜ = 0 ∧
      (1 / 2 : ℝ) * tvDist (dgtTruncatedGaussianMeasure l r μ ζ)
          (truncatedNormalMeasure μ 1 S) ≤ ζ ∧
      (dgtSamplerSteps k a ζ : ℝ) ≤
        80 * ((k : ℝ) ^ 2 + 1) * (1 + Real.log (1 / a) + max 0 (Real.log (1 / ζ))) := by
  intro S a
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    change 0 < (gaussianReal μ 1).real S at ha; rw [hemp, measureReal_empty] at ha
    exact lt_irrefl 0 ha
  refine ⟨dgtTruncatedGaussianMeasure_compl_eq_zero l r μ ζ hS_ne, ?_,
    dgtSamplerSteps_le_poly k ha measureReal_le_one hζ⟩
  set R₀ := dgtWindowRadius a ζ; set N := dgtSubdivisions a ζ; set L := dgtTrialCount k ζ
  set S₀ := S ∩ Set.Icc (μ - R₀) (μ + R₀); set ζ₀ := min ζ (1 / 2)
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hS₀_meas : MeasurableSet S₀ := hS_meas.inter measurableSet_Icc
  obtain ⟨hdiff_le, hS₀_ge⟩ := gaussianReal_clipped_pos l r ha hζ
  have hS₀_pos : 0 < (gaussianReal μ 1).real S₀ := by linarith
  have hR₀_nn : 0 ≤ R₀ := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hN : 0 < N := by simp only [N, dgtSubdivisions]; omega
  have hN_fine : 2 * R₀ * (R₀ + 1) ≤ (N : ℝ) := by
    dsimp [N, dgtSubdivisions]; rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (2 * R₀ * (R₀ + 1))]
  have hW_ge := dgtEnvelopeMass_ge l r μ R₀ hN
  have hW_le := dgtEnvelopeMass_le l r μ hR₀_nn hN hN_fine
  have hW_pos : 0 < dgtEnvelopeMass l r μ R₀ N := hS₀_pos.trans_le hW_ge
  have hk_pos : (0 : ℝ) < k := by
    by_contra hk0; have hk_eq : k = 0 := Nat.cast_nonpos.mp (le_of_not_gt hk0)
    subst hk_eq; simp [S] at hS_ne
  set p_acc := (gaussianReal μ 1).real S₀ / dgtEnvelopeMass l r μ R₀ N
  have hp_ge : 1 / ((k : ℝ) * Real.exp 1) ≤ p_acc := by
    rw [div_le_div_iff₀ (by positivity) hW_pos, one_mul]; linarith
  have hp_le1 := (div_le_one hW_pos).mpr hW_ge; have hp_nn := div_nonneg hS₀_pos.le hW_pos.le
  set q := (1 - p_acc) ^ L; have hq0 : 0 ≤ q := pow_nonneg (by linarith) L
  have hq1 : q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hζ₀_pos : 0 < ζ₀ := lt_min hζ (by norm_num)
  have hq_le : q ≤ ζ₀ / 2 := by
    have hpow : q ≤ Real.exp (-(L : ℝ) * p_acc) := by
      have h1 : (1 - p_acc) ^ L ≤ (Real.exp (-p_acc)) ^ L :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p_acc)]) L
      exact h1.trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hL_ge : 3 * (k : ℝ) * Real.log (2 / ζ₀) ≤ (L : ℝ) := by
      dsimp [L, dgtTrialCount]; rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil (3 * (k : ℝ) * Real.log (2 / ζ₀))]
    have hlog_nn : 0 ≤ Real.log (2 / ζ₀) :=
      Real.log_nonneg ((one_le_div hζ₀_pos).mpr (by linarith [min_le_right ζ (1 / 2)]))
    have hLp : Real.log (2 / ζ₀) ≤ (L : ℝ) * p_acc := by
      have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      calc Real.log (2 / ζ₀)
          = (Real.exp 1 * (k : ℝ) * Real.log (2 / ζ₀)) * (1 / ((k : ℝ) * Real.exp 1)) := by
            field_simp [hk_pos.ne', (Real.exp_pos 1).ne']
        _ ≤ (3 * (k : ℝ) * Real.log (2 / ζ₀)) * (1 / ((k : ℝ) * Real.exp 1)) := by gcongr
        _ ≤ (L : ℝ) * p_acc := mul_le_mul hL_ge hp_ge (by positivity) (by positivity)
    exact hpow.trans
      ((Real.exp_le_exp.mpr (by linarith : -(L : ℝ) * p_acc ≤ -Real.log (2 / ζ₀))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]))
  have _ := isProbabilityMeasure_truncatedNormalMeasure_of_pos μ hS₀_pos
  have _ := isProbabilityMeasure_truncatedNormalMeasure_of_pos μ ha
  have _ := isProbabilityMeasure_dgtProposalMeasure l r μ R₀ N hW_pos
  have htv1 : tvDist (dgtTruncatedGaussianMeasure l r μ ζ) (truncatedNormalMeasure μ 1 S₀) ≤
      2 * q := by
    have hetv : etvDist (dgtTruncatedGaussianMeasure l r μ ζ) (truncatedNormalMeasure μ 1 S₀) ≤
        2 * ENNReal.ofReal q := by
      rw [etvDist_le_two_mul_iff (by simp)]; intro E _
      rw [dgtTruncatedGaussianMeasure_of_pos l r ha hζ]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr (by linarith))
        zero_le).trans_eq (one_mul _))
        ((mul_le_mul_of_nonneg_left prob_le_one zero_le).trans_eq (mul_one _))
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hq0, ← tvDist] at hto
  have htv2 : tvDist (truncatedNormalMeasure μ 1 S₀) (truncatedNormalMeasure μ 1 S) ≤
      2 * (ζ₀ / 4) := by
    rw [tvDist_truncatedNormalMeasure_of_subset μ hS₀_meas inter_subset_left hS₀_pos]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mpr hdiff_le) zero_le_two
  linarith [min_le_left ζ (1 / 2), tvDist_triangle (dgtTruncatedGaussianMeasure l r μ ζ)
    (truncatedNormalMeasure μ 1 S₀) (truncatedNormalMeasure μ 1 S)]

private lemma measurable_dgtCell_joint {k : ℕ} (l r : Fin k → ℝ) (N : ℕ) (i : Fin k)
    (s : Fin N) :
    Measurable (fun q : ℝ × ℝ ↦ dgtCellLeft l r q.1 q.2 N i s) ∧
      Measurable (fun q : ℝ × ℝ ↦ dgtCellRight l r q.1 q.2 N i s) ∧
      Measurable (fun q : ℝ × ℝ ↦ dgtCellPeak l r q.1 q.2 N i s) := by
  have hc : Measurable (fun q : ℝ × ℝ ↦ max (l i) (q.1 - q.2)) :=
    measurable_const.max (measurable_fst.sub measurable_snd)
  have hd : Measurable (fun q : ℝ × ℝ ↦ min (r i) (q.1 + q.2)) :=
    measurable_const.min (measurable_fst.add measurable_snd)
  have hmL : Measurable (fun q : ℝ × ℝ ↦ dgtCellLeft l r q.1 q.2 N i s) :=
    hc.add (measurable_const.mul ((hd.sub hc).max measurable_const))
  have hmR : Measurable (fun q : ℝ × ℝ ↦ dgtCellRight l r q.1 q.2 N i s) :=
    hc.add (measurable_const.mul ((hd.sub hc).max measurable_const))
  have hmP : Measurable (fun q : ℝ × ℝ ↦ dgtCellPeak l r q.1 q.2 N i s) := by
    simp only [dgtCellPeak, gaussianPDFReal_def, NNReal.coe_one, mul_one]
    exact measurable_const.mul (Real.measurable_exp.comp
      ((((hmL.max (measurable_fst.min hmR)).sub measurable_fst).pow_const 2).neg.div_const 2))
  exact ⟨hmL, hmR, hmP⟩

private lemma measurable_dgtEnvelope_joint {k : ℕ} (l r : Fin k → ℝ) (N : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × ℝ ↦ dgtEnvelope l r p.1.1 p.1.2 N p.2) := by
  simp only [dgtEnvelope]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun s _ ↦ ?_
  obtain ⟨hmL0, hmR0, hmP0⟩ := measurable_dgtCell_joint l r N i s
  have hmFst : Measurable (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) := measurable_fst
  have hmL := hmL0.comp hmFst; have hmR := hmR0.comp hmFst; have hmP := hmP0.comp hmFst
  have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ |
      dgtCellLeft l r p.1.1 p.1.2 N i s < p.2 ∧ p.2 ≤ dgtCellRight l r p.1.1 p.1.2 N i s} :=
    (measurableSet_lt hmL measurable_snd).inter (measurableSet_le measurable_snd hmR)
  rw [show (fun p : (ℝ × ℝ) × ℝ ↦
      (Set.Ioc (dgtCellLeft l r p.1.1 p.1.2 N i s)
        (dgtCellRight l r p.1.1 p.1.2 N i s)).indicator
        (fun _ ↦ dgtCellPeak l r p.1.1 p.1.2 N i s) p.2) =
      {p : (ℝ × ℝ) × ℝ | dgtCellLeft l r p.1.1 p.1.2 N i s < p.2 ∧
        p.2 ≤ dgtCellRight l r p.1.1 p.1.2 N i s}.indicator
        (fun p ↦ dgtCellPeak l r p.1.1 p.1.2 N i s) from funext fun p ↦ by
    by_cases hp : dgtCellLeft l r p.1.1 p.1.2 N i s < p.2 ∧
        p.2 ≤ dgtCellRight l r p.1.1 p.1.2 N i s
    · rw [Set.indicator_of_mem (show p.2 ∈ Set.Ioc _ _ from hp), Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (show p.2 ∉ Set.Ioc _ _ from hp), Set.indicator_of_notMem hp]]
  exact hmP.indicator hset

private lemma measurable_dgtEnvelopeMass_joint {k : ℕ} (l r : Fin k → ℝ) (N : ℕ) :
    Measurable (fun q : ℝ × ℝ ↦ dgtEnvelopeMass l r q.1 q.2 N) := by
  simp only [dgtEnvelopeMass]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun s _ ↦ ?_
  obtain ⟨hmL, hmR, hmP⟩ := measurable_dgtCell_joint l r N i s
  exact hmP.mul (hmR.sub hmL)

private lemma continuous_gaussianPDFReal_joint :
    Continuous (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 1 p.2) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]; fun_prop

private lemma measurable_gaussianReal_set (T : Set ℝ) :
    Measurable (fun μ : ℝ ↦ (gaussianReal μ 1) T) := by
  rw [show (fun μ : ℝ ↦ (gaussianReal μ 1) T) = fun μ ↦
      ∫⁻ z, gaussianPDF μ 1 z ∂(volume.restrict T) by
    ext μ; rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply' _ T]]
  exact (continuous_gaussianPDFReal_joint.measurable.ennreal_ofReal).lintegral_prod_right'

private lemma measurable_dgtS0_set {k : ℕ} (l r : Fin k → ℝ) (ζ : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    let S := ⋃ i : Fin k, Set.Icc (l i) (r i)
    let R : ℝ → ℝ := fun μ ↦ dgtWindowRadius ((gaussianReal μ 1).real S) ζ
    Measurable (fun μ : ℝ ↦ (gaussianReal μ 1) ((S ∩ Set.Icc (μ - R μ) (μ + R μ)) ∩ E)) := by
  intro S R
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hm_a : Measurable (fun μ : ℝ ↦ (gaussianReal μ 1).real S) := by
    simpa only [measureReal_def] using (measurable_gaussianReal_set S).ennreal_toReal
  have hm_R : Measurable R := ((Real.measurable_log.comp (measurable_const.div
    (hm_a.mul measurable_const))).sqrt).const_mul 2
  set A : Set (ℝ × ℝ) := {p : ℝ × ℝ |
    (p.2 ∈ S ∧ (p.1 - R p.1 ≤ p.2 ∧ p.2 ≤ p.1 + R p.1)) ∧ p.2 ∈ E}
  have hA : MeasurableSet A := ((hS_meas.preimage measurable_snd).inter
    ((measurableSet_le (measurable_fst.sub (hm_R.comp measurable_fst)) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add (hm_R.comp measurable_fst))))).inter
    (hE.preimage measurable_snd)
  rw [show (fun μ : ℝ ↦ (gaussianReal μ 1) ((S ∩ Set.Icc (μ - R μ) (μ + R μ)) ∩ E)) = fun μ ↦
      ∫⁻ z, A.indicator (fun p ↦ ENNReal.ofReal (gaussianPDFReal p.1 1 p.2)) (μ, z) from
    funext fun μ ↦ by
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply' _ _,
        ← lintegral_indicator ((hS_meas.inter measurableSet_Icc).inter hE)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ (S ∩ Set.Icc (μ - R μ) (μ + R μ)) ∩ E
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show (μ, z) ∈ A from hz),
          gaussianPDF_def]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show (μ, z) ∉ A from hz)]]
  exact ((continuous_gaussianPDFReal_joint.measurable.ennreal_ofReal).indicator
    hA).lintegral_prod_right'

private lemma measurable_dgtProposalMeasure_eval {k : ℕ} (l r : Fin k → ℝ) (n : ℕ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (fun q : ℝ × ℝ ↦ dgtProposalMeasure l r q.1 q.2 n E) := by
  rw [show (fun q : ℝ × ℝ ↦ dgtProposalMeasure l r q.1 q.2 n E) = fun q ↦
      ∫⁻ z, ENNReal.ofReal (dgtEnvelope l r q.1 q.2 n z / dgtEnvelopeMass l r q.1 q.2 n)
        ∂(volume.restrict E) from
    funext fun q ↦ by rw [dgtProposalMeasure_def, withDensity_apply _ hE]]
  exact (((measurable_dgtEnvelope_joint l r n).div
    ((measurable_dgtEnvelopeMass_joint l r n).comp
      measurable_fst)).ennreal_ofReal).lintegral_prod_right'

/-- Measurability of `dgtTruncatedGaussianMeasure l r μ ζ` as a function of the mean `μ`. -/
theorem measurable_dgtTruncatedGaussianMeasure {k : ℕ} (l r : Fin k → ℝ) (ζ : ℝ) :
    Measurable (fun μ : ℝ ↦ dgtTruncatedGaussianMeasure l r μ ζ) := by
  set S := ⋃ i : Fin k, Set.Icc (l i) (r i)
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hm_a : Measurable (fun μ : ℝ ↦ (gaussianReal μ 1).real S) := by
    simpa only [measureReal_def] using (measurable_gaussianReal_set S).ennreal_toReal
  set R : ℝ → ℝ := fun μ ↦ dgtWindowRadius ((gaussianReal μ 1).real S) ζ
  have hm_R : Measurable R := ((Real.measurable_log.comp (measurable_const.div
    (hm_a.mul measurable_const))).sqrt).const_mul 2
  set N : ℝ → ℕ := fun μ ↦ dgtSubdivisions ((gaussianReal μ 1).real S) ζ
  have hm_N : Measurable N :=
    (((hm_R.const_mul 2).mul (hm_R.add measurable_const)).nat_ceil).add measurable_const
  have hm_arg : Measurable (fun μ : ℝ ↦ ((μ, R μ), N μ)) :=
    (measurable_id'.prodMk hm_R).prodMk hm_N
  have hm_W_pair :
      Measurable (fun p : (ℝ × ℝ) × ℕ ↦ dgtEnvelopeMass l r p.1.1 p.1.2 p.2) :=
    measurable_from_prod_countable_left fun n ↦ measurable_dgtEnvelopeMass_joint l r n
  have hm_W_raw := hm_W_pair.comp hm_arg
  have hm_W : Measurable (fun μ : ℝ ↦ dgtEnvelopeMass l r μ (R μ) (N μ)) := hm_W_raw
  have hm_S0_real : Measurable (fun μ : ℝ ↦
      (gaussianReal μ 1).real (S ∩ Set.Icc (μ - R μ) (μ + R μ))) := by
    rw [show (fun μ : ℝ ↦ (gaussianReal μ 1).real (S ∩ Set.Icc (μ - R μ) (μ + R μ))) = fun μ ↦
        ((gaussianReal μ 1) ((S ∩ Set.Icc (μ - R μ) (μ + R μ)) ∩ Set.univ)).toReal from
      funext fun μ ↦ by rw [inter_univ, measureReal_def]]
    exact (measurable_dgtS0_set l r ζ MeasurableSet.univ).ennreal_toReal
  have hm_q : Measurable (fun μ : ℝ ↦
      (1 - (gaussianReal μ 1).real (S ∩ Set.Icc (μ - R μ) (μ + R μ)) /
        dgtEnvelopeMass l r μ (R μ) (N μ)) ^ dgtTrialCount k ζ) :=
    (measurable_const.sub (hm_S0_real.div hm_W)).pow_const _
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have hm_propE_pair :
      Measurable (fun p : (ℝ × ℝ) × ℕ ↦ dgtProposalMeasure l r p.1.1 p.1.2 p.2 E) :=
    measurable_from_prod_countable_left fun n ↦ measurable_dgtProposalMeasure_eval l r n hE
  have hm_propE_raw := hm_propE_pair.comp hm_arg
  have hm_propE : Measurable (fun μ : ℝ ↦ dgtProposalMeasure l r μ (R μ) (N μ) E) := hm_propE_raw
  have hm_tnS0E : Measurable (fun μ : ℝ ↦
      truncatedNormalMeasure μ 1 (S ∩ Set.Icc (μ - R μ) (μ + R μ)) E) := by
    rw [show (fun μ : ℝ ↦ truncatedNormalMeasure μ 1 (S ∩ Set.Icc (μ - R μ) (μ + R μ)) E) =
        fun μ ↦ ((gaussianReal μ 1) ((S ∩ Set.Icc (μ - R μ) (μ + R μ)) ∩ Set.univ))⁻¹ *
          (gaussianReal μ 1) ((S ∩ Set.Icc (μ - R μ) (μ + R μ)) ∩ E) from funext fun μ ↦ by
      rw [truncatedNormalMeasure_def, ProbabilityTheory.cond_apply' hE, inter_univ]]
    exact (measurable_dgtS0_set l r ζ .univ).inv.mul (measurable_dgtS0_set l r ζ hE)
  have hm_tnSE : Measurable (fun μ : ℝ ↦ truncatedNormalMeasure μ 1 S E) := by
    rw [show (fun μ : ℝ ↦ truncatedNormalMeasure μ 1 S E) = fun μ ↦
        ((gaussianReal μ 1) S)⁻¹ * (gaussianReal μ 1) (S ∩ E) from funext fun μ ↦ by
      rw [truncatedNormalMeasure_def, ProbabilityTheory.cond_apply' hE]]
    exact (measurable_gaussianReal_set S).inv.mul
      (measurable_gaussianReal_set (S ∩ E))
  have hm_b1 : Measurable (fun μ : ℝ ↦
      ENNReal.ofReal (1 - (1 - (gaussianReal μ 1).real (S ∩ Set.Icc (μ - R μ) (μ + R μ)) /
        dgtEnvelopeMass l r μ (R μ) (N μ)) ^ dgtTrialCount k ζ) *
        truncatedNormalMeasure μ 1 (S ∩ Set.Icc (μ - R μ) (μ + R μ)) E +
      ENNReal.ofReal ((1 - (gaussianReal μ 1).real (S ∩ Set.Icc (μ - R μ) (μ + R μ)) /
        dgtEnvelopeMass l r μ (R μ) (N μ)) ^ dgtTrialCount k ζ) *
        dgtProposalMeasure l r μ (R μ) (N μ) E) :=
    (((measurable_const.sub hm_q).ennreal_ofReal).mul hm_tnS0E).add
      ((hm_q.ennreal_ofReal).mul hm_propE)
  have hsplit : (fun μ : ℝ ↦ dgtTruncatedGaussianMeasure l r μ ζ E) = fun μ ↦
      if 0 < (gaussianReal μ 1).real S ∧ 0 < ζ then
        ENNReal.ofReal (1 - (1 - (gaussianReal μ 1).real (S ∩ Set.Icc (μ - R μ) (μ + R μ)) /
          dgtEnvelopeMass l r μ (R μ) (N μ)) ^ dgtTrialCount k ζ) *
          truncatedNormalMeasure μ 1 (S ∩ Set.Icc (μ - R μ) (μ + R μ)) E +
        ENNReal.ofReal ((1 - (gaussianReal μ 1).real (S ∩ Set.Icc (μ - R μ) (μ + R μ)) /
          dgtEnvelopeMass l r μ (R μ) (N μ)) ^ dgtTrialCount k ζ) *
          dgtProposalMeasure l r μ (R μ) (N μ) E
      else if 0 < (gaussianReal μ 1).real S then truncatedNormalMeasure μ 1 S E
      else (@ite (Measure ℝ) (∃ i : Fin k, l i ≤ r i) (Classical.propDecidable _)
        (Measure.dirac (dgtFallbackPoint l r)) (gaussianReal 0 1)) E := by
    ext μ; dsimp only [dgtTruncatedGaussianMeasure, R, N, S]
    by_cases h1 : 0 < (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i)) ∧ 0 < ζ
    · rw [ite_classical_pos h1, ite_eq_left_iff.mpr (absurd h1 ·)]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    · rw [ite_classical_neg h1, ite_eq_right_iff.mpr (absurd · h1)]
      by_cases h2 : 0 < (gaussianReal μ 1).real (⋃ i : Fin k, Set.Icc (l i) (r i))
      · rw [ite_classical_pos h2, ite_eq_left_iff.mpr (absurd h2 ·)]
      · rw [ite_classical_neg h2, ite_eq_right_iff.mpr (absurd · h2)]
  rw [hsplit]
  exact Measurable.ite ((measurableSet_lt measurable_const hm_a).inter (.const (0 < ζ))) hm_b1
    (Measurable.ite (measurableSet_lt measurable_const hm_a) hm_tnSE measurable_const)

/-- Markov kernel $\kappa_{w, S, \zeta}(x) = \mathrm{dgtTruncatedGaussianMeasure}(l, r,
\langle w, x \rangle, \zeta)$ returning the approximate truncated-Gaussian response distribution
at covariate $x \in \mathbb{R}^d$. -/
def dgtTruncatedGaussianKernel {d k : ℕ} (l r : Fin k → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (ζ : ℝ) : Kernel (EuclideanSpace ℝ (Fin d)) ℝ where
  toFun x := dgtTruncatedGaussianMeasure l r ⟪w, x⟫_ℝ ζ
  measurable' := (measurable_dgtTruncatedGaussianMeasure l r ζ).comp
    (continuous_const.inner continuous_id).measurable

@[simp]
theorem dgtTruncatedGaussianKernel_apply {d k : ℕ} (l r : Fin k → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ζ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dgtTruncatedGaussianKernel l r w ζ x = dgtTruncatedGaussianMeasure l r ⟪w, x⟫_ℝ ζ := rfl

instance isMarkovKernel_dgtTruncatedGaussianKernel {d k : ℕ} (l r : Fin k → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ζ : ℝ) :
    IsMarkovKernel (dgtTruncatedGaussianKernel l r w ζ) :=
  ⟨fun x ↦ by rw [dgtTruncatedGaussianKernel_apply]; infer_instance⟩

end DGTSampler

end Papers.arxiv_2602_12534

end
