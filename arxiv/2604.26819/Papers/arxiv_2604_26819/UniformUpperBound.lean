module

/- Source paper attribution (adapted work):
   Adapted from: Yihan Zhang, "Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order",
   arXiv:2604.26819 (v2), https://arxiv.org/abs/2604.26819. Copyright (c) 2026 Yihan Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.Probability.GenericChaining.FerniqueTalagrand
public import Papers.arxiv_2604_26819.DimensionMonotonicity
public import Papers.arxiv_2604_26819.HighDimComparison

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Dimension-Free Sub-Gaussian Convex-Order Comparison and Large-Dimension Limit of `cmgfDim`

This module proves van Handel's dimension-free sub-Gaussian convex-order comparison theorem in
standard Lean axioms and deduces uniform boundedness and convergence of the multivariate
comparison constant `Papers.arxiv_2604_26819.cmgfDim` as $d \to \infty$, from Section 1 and
Section 2 of
Yihan Zhang, *Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order* (`arXiv:2604.26819v2`):

1. **Two-scale generic chaining tail inequality**: splitting an admissible partition chain at scale
   $h_0 = \lfloor \log_2 \lfloor u^2 \rfloor \rfloor$ into a single coarse step bounded by
   $2 u\,\mathrm{diam}(F)$ and fine dyadic steps bounded by $4 \gamma_2(F, d)$ yields
   $\mathbb{P}(\max_{x \in F} |V_x - V_{x_0}| > 4 \gamma_2(F, d) + 2 u\,\mathrm{diam}(F))
   \le 4 \exp(-u^2 / 2)$ for all $u \ge 1$.
2. **Dyadic drift peeling for inhomogeneous sub-Gaussian suprema**: combining the Fernique–Talagrand
   majorizing measure bound on $\gamma_2$ with Gaussian hinge lower bounds on vector norms across
   dyadic offset shells $2^k < b_i \le 2^{k+1}$ establishes
   $\mathbb{E}[\max_{i \in I} (\langle a_i, X \rangle - b_i)]
   \le \mathbb{E}[\max_{i \in I} (\langle a_i, C_{\mathrm{vH}} G \rangle - b_i)]$ with explicit
   universal constant `vanHandelUpperConst = 18 * ferniqueTalagrandUpperConst + 6000`.
3. **Dimension-free convex-order domination**: lifting from finite maxima of affine functions via
   supporting-hyperplane monotone approximation proves `vanHandelUpperConst ∈
   subgaussianComparisonSet d` for every $d \in \mathbb{N}$, together with universe-polymorphic
   random-variable domination under both tail-sense (`IsTailSubgaussianVec`) and MGF-sense
   (`IsSubgaussianVec`) $1$-sub-Gaussianity.
4. **Uniform upper bound and large-dimension limit**: deducing
   `cmgfDim d ≤ vanHandelUpperConst`, boundedness above of `Set.range cmgfDim`, and monotone
   convergence `cmgfDim d → cmgfLim` as $d \to \infty$, with strict separation `cmgf < cmgfLim`.

## Main declarations

- `Papers.arxiv_2604_26819.vanHandelUpperConst`, `Papers.arxiv_2604_26819.vanHandelUpperConst_pos`,
  `Papers.arxiv_2604_26819.one_lt_vanHandelUpperConst`.
- `Papers.arxiv_2604_26819.isConvexOrderLe_vanHandelUpperConst_smul_multivariateGaussian`,
  `Papers.arxiv_2604_26819.vanHandelUpperConst_mem_subgaussianComparisonSet`,
  `Papers.arxiv_2604_26819.isRVConvexOrderLe_vanHandelUpperConst_smul_of_isSubgaussianVec`,
  `isRVConvexOrderLe_six_mul_vanHandelUpperConst_smul_of_isTailSubgaussianVec`,
  `Papers.arxiv_2604_26819.exists_pos_universal_subgaussian_convexOrder_const`.
- `Papers.arxiv_2604_26819.cmgfDim_le_vanHandelUpperConst`,
  `Papers.arxiv_2604_26819.bddAbove_range_cmgfDim`,
  `Papers.arxiv_2604_26819.cmgfLim`, `Papers.arxiv_2604_26819.isLUB_range_cmgfDim`,
  `Papers.arxiv_2604_26819.cmgfDim_le_cmgfLim`,
  `Papers.arxiv_2604_26819.cmgfLim_le_vanHandelUpperConst`,
  `Papers.arxiv_2604_26819.tendsto_cmgfDim_atTop`,
  `Papers.arxiv_2604_26819.simplexLowerBound_le_cmgfLim`,
  `Papers.arxiv_2604_26819.simplexLowerBound_two_le_cmgfLim`,
  `Papers.arxiv_2604_26819.cmgf_lt_cmgfLim`,
  `Papers.arxiv_2604_26819.one_lt_cmgfLim`.

## Source correspondence

- `cx_mgf.tex` (`arXiv:2604.26819v2`):
  - Introduction `\cite[Theorem 1.1]{vanHandel}`, `\label{eqn:notion1}`, `\label{eqn:notion2}`
    (lines 73–90): `Papers.arxiv_2604_26819.vanHandelUpperConst`,
    `Papers.arxiv_2604_26819.vanHandelUpperConst_pos`,
    `Papers.arxiv_2604_26819.isConvexOrderLe_vanHandelUpperConst_smul_multivariateGaussian`,
    `Papers.arxiv_2604_26819.vanHandelUpperConst_mem_subgaussianComparisonSet`,
    `Papers.arxiv_2604_26819.isRVConvexOrderLe_vanHandelUpperConst_smul_of_isSubgaussianVec`,
    `isRVConvexOrderLe_six_mul_vanHandelUpperConst_smul_of_isTailSubgaussianVec`,
    `Papers.arxiv_2604_26819.exists_pos_universal_subgaussian_convexOrder_const`.
  - `\label{rk:highd}` (lines 204–209):
    `Papers.arxiv_2604_26819.cmgfDim_le_vanHandelUpperConst`,
    `Papers.arxiv_2604_26819.bddAbove_range_cmgfDim`, `Papers.arxiv_2604_26819.cmgfLim`,
    `Papers.arxiv_2604_26819.isLUB_range_cmgfDim`, `Papers.arxiv_2604_26819.cmgfDim_le_cmgfLim`,
    `Papers.arxiv_2604_26819.cmgfLim_le_vanHandelUpperConst`,
    `Papers.arxiv_2604_26819.tendsto_cmgfDim_atTop`,
    `Papers.arxiv_2604_26819.simplexLowerBound_le_cmgfLim`,
    `Papers.arxiv_2604_26819.simplexLowerBound_two_le_cmgfLim`,
    `Papers.arxiv_2604_26819.cmgf_lt_cmgfLim`,
    `Papers.arxiv_2604_26819.one_lt_cmgfLim`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2604_26819

/-! ### 1. Two-scale generic chaining tail bound (`4 * γ₂ + 2 * u * diam`) -/

section TwoScaleGenericChaining

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma nat_add_one_le_two_pow_local (h : ℕ) : h + 1 ≤ 2 ^ h := by
  induction h with
  | zero => decide
  | succ h ih => have := @Nat.one_le_two_pow h; rw [pow_succ]; omega

private lemma exists_cellOf_stabilize_local {X : Type*} {F : Finset X} {A : ℕ → Finset (Set X)}
    (hA : IsAdmissiblePartitionSeq (F : Set X) A) :
    ∃ H : ℕ, ∀ x ∈ F, ∀ h ≥ H, cellOf A h x = cellOf A H x := by
  classical
  let f : ℕ → ℕ := fun h ↦ ∑ x ∈ F, (F.filter fun y ↦ y ∈ cellOf A h x).card
  have hf_anti : Antitone f := antitone_nat_of_succ_le fun h ↦
    Finset.sum_le_sum fun x hx ↦ Finset.card_le_card fun y hy ↦ by
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hA.cellOf_succ_subset h (Finset.mem_coe.mpr hx) hy.2⟩
  obtain ⟨_, ⟨H, hH⟩, hmin⟩ := wellFounded_lt.has_min (Set.range f) ⟨f 0, 0, rfl⟩
  refine ⟨H, fun x hx h hh ↦ ?_⟩
  have heq_sum : f h = f H :=
    le_antisymm (hf_anti hh) (hH.symm ▸ le_of_not_gt (hmin (f h) ⟨h, rfl⟩))
  have hsub : ∀ z ∈ F, F.filter (fun y ↦ y ∈ cellOf A h z) ⊆
      F.filter (fun y ↦ y ∈ cellOf A H z) := fun z hz y hy ↦ by
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hA.cellOf_anti (Finset.mem_coe.mpr hz) hh hy.2⟩
  have hfeq : F.filter (fun y ↦ y ∈ cellOf A h x) =
      F.filter (fun y ↦ y ∈ cellOf A H x) := by
    refine Finset.eq_of_subset_of_card_le (hsub x hx) ?_
    by_contra hlt
    exact ne_of_lt (Finset.sum_lt_sum (fun z hz ↦ Finset.card_le_card (hsub z hz))
      ⟨x, hx, not_le.mp hlt⟩) heq_sum
  ext y
  have hyF : ∀ k, y ∈ cellOf A k x → y ∈ F := fun k hy ↦
    Finset.mem_coe.mp (hA.cellOf_subset k x hy)
  exact ⟨fun hy ↦ (Finset.mem_filter.mp (hfeq ▸ Finset.mem_filter.mpr ⟨hyF h hy, hy⟩)).2,
    fun hy ↦ (Finset.mem_filter.mp (hfeq.symm ▸ Finset.mem_filter.mpr ⟨hyF H hy, hy⟩)).2⟩

private lemma quasiEDiam_eq_zero_of_stabilize_local {X : Type*} {d : X → X → ℝ}
    {A : ℕ → Finset (Set X)} {x : X} {H : ℕ} (hstab : ∀ h ≥ H, cellOf A h x = cellOf A H x)
    (hfin : ennrealCellCost d A x < ⊤) : quasiEDiam d (cellOf A H x) = 0 := by
  by_contra hne
  have hge : ∀ n : ℕ, (n : ℝ≥0∞) * quasiEDiam d (cellOf A H x) ≤
      ennrealCellCost d A x := fun n ↦ by
    rw [ennrealCellCost_def]
    refine le_trans ?_ (sum_le_tsum (Finset.Ico H (H + n)))
    calc (n : ℝ≥0∞) * quasiEDiam d (cellOf A H x)
        = ∑ _h ∈ Finset.Ico H (H + n), (1 : ℝ≥0∞) * quasiEDiam d (cellOf A H x) := by
          simp [Nat.card_Ico]
      _ ≤ ∑ h ∈ Finset.Ico H (H + n),
            ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam d (cellOf A h x) := by
          refine Finset.sum_le_sum fun h hh ↦ ?_
          rw [hstab h (Finset.mem_Ico.mp hh).1]; gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two (by positivity))
  by_cases hq : quasiEDiam d (cellOf A H x) = ⊤
  · exact hfin.ne (top_unique (by simpa [hq] using hge 1))
  · have hq_pos : 0 < (quasiEDiam d (cellOf A H x)).toReal := ENNReal.toReal_pos hne hq
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((ennrealCellCost d A x).toReal / (quasiEDiam d (cellOf A H x)).toReal)
    have hr := ENNReal.toReal_mono hfin.ne (hge n)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
    linarith [(div_lt_iff₀ hq_pos).mp hn]

private lemma dist_le_quasiDiam_local {X : Type*} {d : X → X → ℝ} {C : Set X} {u v : X}
    (hu : u ∈ C) (hv : v ∈ C) (hfin : quasiEDiam d C ≠ ⊤) : d u v ≤ quasiDiam d C := by
  by_cases hnn : 0 ≤ d u v
  · rw [quasiDiam_def, ← ENNReal.toReal_ofReal hnn]
    exact ENNReal.toReal_mono hfin (ofReal_le_quasiEDiam hu hv)
  · exact (le_of_not_ge hnn).trans (quasiDiam_nonneg d C)

private lemma sum_fine_admissible_exp_le (h₀ H : ℕ) {u : ℝ}
    (hu_half : u ^ 2 / 2 ≤ (2 : ℝ) ^ h₀) :
    ∑ h ∈ Finset.Ico h₀ H, ((admissibleCard (h + 1) : ℕ) : ℝ) *
        (2 * Real.exp (-(4 * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 / 2)) ≤
      2 * Real.exp (-u ^ 2 / 2) := by
  have hexp1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have hinv := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith [Real.add_one_le_exp (1 : ℝ)])
    rwa [← Real.exp_neg, ← one_div] at hinv
  have hterm : ∀ h ∈ Finset.Ico h₀ H, ((admissibleCard (h + 1) : ℕ) : ℝ) *
        (2 * Real.exp (-(4 * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 / 2)) ≤
      2 * Real.exp (-u ^ 2 / 2) * (1 / 2 : ℝ) ^ (h + 1) := fun h hh ↦ by
    have h2h₀ : (2 : ℝ) ^ h₀ ≤ (2 : ℝ) ^ h := pow_le_pow_right₀ one_le_two (Finset.mem_Ico.mp hh).1
    have hpow2 : ((2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ h := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
        show (h : ℝ) / 2 * (2 : ℕ) = (h : ℝ) by norm_num, Real.rpow_natCast]
    have hcard : ((admissibleCard (h + 1) : ℕ) : ℝ) =
        Real.exp (2 * Real.log 2 * (2 : ℝ) ^ h) := by
      simp only [admissibleCard_succ, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (2 : ℝ) ^ (2 ^ (h + 1)) = Real.exp ((2 ^ (h + 1) : ℕ) * Real.log 2) by
        rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]]
      congr 1; push_cast; rw [pow_succ]; ring
    have h2h_ge : ((h : ℝ) + 1) ≤ (2 : ℝ) ^ h := by exact_mod_cast nat_add_one_le_two_pow_local h
    have hlog : Real.log 2 < 1 := log_two_lt_one
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ h := by positivity
    rw [show ((admissibleCard (h + 1) : ℕ) : ℝ) *
        (2 * Real.exp (-(4 * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 / 2)) =
        2 * (((admissibleCard (h + 1) : ℕ) : ℝ) *
          Real.exp (-(4 * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 / 2)) by ring,
      hcard, show -(4 * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 / 2 = -8 * (2 : ℝ) ^ h by
        rw [mul_pow, hpow2]; ring, ← Real.exp_add]
    rw [mul_assoc (2 : ℝ) (Real.exp (-u ^ 2 / 2))]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_two : (0 : ℝ) ≤ 2)
    calc Real.exp (2 * Real.log 2 * (2 : ℝ) ^ h + -8 * (2 : ℝ) ^ h)
        ≤ Real.exp (-u ^ 2 / 2 + -((h + 1 : ℕ) : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_; push_cast; nlinarith
      _ = Real.exp (-u ^ 2 / 2) * (Real.exp (-1)) ^ (h + 1) := by
          rw [Real.exp_add, show -((h + 1 : ℕ) : ℝ) = (h + 1 : ℕ) * (-1 : ℝ) by ring,
            Real.exp_nat_mul]
      _ ≤ Real.exp (-u ^ 2 / 2) * (1 / 2 : ℝ) ^ (h + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) hexp1 _)
            (Real.exp_nonneg _)
  have hgeo : ∑ h ∈ Finset.Ico h₀ H, (1 / 2 : ℝ) ^ (h + 1) ≤ 1 := by
    calc ∑ h ∈ Finset.Ico h₀ H, (1 / 2 : ℝ) ^ (h + 1)
        ≤ ∑ h ∈ Finset.range H, (1 / 2 : ℝ) ^ (h + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun h hh ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hh).2) (fun _ _ _ ↦ by positivity)
      _ = (1 / 2 : ℝ) * ∑ h ∈ Finset.range H, (1 / 2 : ℝ) ^ h := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ pow_succ' _ _
      _ ≤ 1 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
            show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ H := by positivity
          linarith
  exact ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hgeo (by positivity)).trans_eq (mul_one _))

private lemma coarse_admissible_exp_le {n h₀ : ℕ} {u : ℝ}
    (hcard : n ≤ admissibleCard h₀) (h2h₀_le : (2 : ℝ) ^ h₀ ≤ u ^ 2) :
    (n : ℝ) * (2 * Real.exp (-(2 * u) ^ 2 / 2)) ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  have hcard_le : (n : ℝ) ≤ Real.exp ((2 : ℝ) ^ h₀ * Real.log 2) := by
    have h1 : n ≤ 2 ^ (2 ^ h₀) := hcard.trans (admissibleCard_le_two_pow_two_pow h₀)
    calc (n : ℝ) ≤ ((2 ^ (2 ^ h₀) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = Real.exp ((2 : ℝ) ^ h₀ * Real.log 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat,
            show (2 : ℝ) ^ (2 ^ h₀) = Real.exp ((2 ^ h₀ : ℕ) * Real.log 2) by
              rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]]
          congr 1; push_cast; rfl
  calc (n : ℝ) * (2 * Real.exp (-(2 * u) ^ 2 / 2))
      ≤ Real.exp ((2 : ℝ) ^ h₀ * Real.log 2) * (2 * Real.exp (-2 * u ^ 2)) := by
        rw [show -(2 * u) ^ 2 / 2 = -2 * u ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 2 * Real.exp ((2 : ℝ) ^ h₀ * Real.log 2 + -2 * u ^ 2) := by rw [Real.exp_add]; ring
    _ ≤ 2 * Real.exp (-u ^ 2 / 2) := by
        gcongr
        have hlog : Real.log 2 < 1 := log_two_lt_one
        have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ h₀ := by positivity
        nlinarith

private lemma exists_coarse_scale_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    ∃ h₀ : ℕ, (2 : ℝ) ^ h₀ ≤ u ^ 2 ∧ u ^ 2 / 2 ≤ (2 : ℝ) ^ h₀ := by
  let n₀ : ℕ := ⌊u ^ 2⌋₊
  have hn₀_pos : 1 ≤ n₀ := Nat.floor_pos.mpr (by nlinarith)
  let h₀ : ℕ := Nat.log 2 n₀
  refine ⟨h₀, ?_, ?_⟩
  · have h1 : ((2 ^ h₀ : ℕ) : ℝ) ≤ (n₀ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n₀ ≠ 0)
    rw [Nat.cast_pow, Nat.cast_ofNat] at h1
    exact h1.trans (Nat.floor_le (by positivity))
  · have h2 : u ^ 2 < ((2 ^ (h₀ + 1) : ℕ) : ℝ) :=
      (Nat.lt_floor_add_one (u ^ 2)).trans_le
        (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n₀)
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ (2 : ℝ) h₀] at h2
    linarith

private lemma cellOf_quasiEDiam_ne_top_and_sum_le {X : Type*} {F : Finset X} {d : X → X → ℝ}
    {A : ℕ → Finset (Set X)} (hSfin : (⨆ x ∈ (F : Set X), ennrealCellCost d A x) < ⊤)
    (h₀ H : ℕ) :
    (∀ h, ∀ x ∈ F, quasiEDiam d (cellOf A h x) ≠ ⊤) ∧
      ∀ x ∈ F, ∑ h ∈ Finset.Ico h₀ H, (2 : ℝ) ^ ((h : ℝ) / 2) * quasiDiam d (cellOf A h x) ≤
        (⨆ y ∈ (F : Set X), ennrealCellCost d A y).toReal := by
  have hcell_fin : ∀ h, ∀ x ∈ F, quasiEDiam d (cellOf A h x) ≠ ⊤ := fun h x hx htop ↦ by
    have ht : ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam d (cellOf A h x) < ⊤ :=
      (le_tsum (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
        quasiEDiam d (cellOf A k x)) h).trans_lt
        (ennrealCellCost_def d A x ▸
          (le_iSup₂_of_le x (Finset.mem_coe.mpr hx) le_rfl).trans_lt hSfin)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at ht
    exact lt_irrefl ⊤ ht
  refine ⟨hcell_fin, fun x hx ↦ ?_⟩
  have hle_enn : ∑ h ∈ Finset.range H,
      ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * quasiEDiam d (cellOf A h x) ≤
        ⨆ y ∈ (F : Set X), ennrealCellCost d A y :=
    (sum_le_tsum (Finset.range H)).trans
      (ennrealCellCost_def d A x ▸ le_iSup₂_of_le x (Finset.mem_coe.mpr hx) le_rfl)
  have hto := ENNReal.toReal_mono hSfin.ne hle_enn
  rw [ENNReal.toReal_sum fun h _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hcell_fin h x hx)] at hto
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun h hh ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hh).2)
    fun _ _ _ ↦ mul_nonneg (by positivity) (quasiDiam_nonneg _ _)).trans
    ((Finset.sum_congr rfl fun h _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), quasiDiam_def]).le.trans hto)

private lemma measureReal_sup'_abs_sub_gt_four_mul_cost_add_diam_le
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : X → Ω → ℝ} {F : Finset X} {x₀ : X} {d : X → X → ℝ}
    (hF : F.Nonempty) (hx₀ : x₀ ∈ F) (htail : HasSubgaussianTailOn μ V (F : Set X) d 2)
    {A : ℕ → Finset (Set X)} (hA : IsAdmissiblePartitionSeq (F : Set X) A)
    (hSfin : (⨆ x ∈ (F : Set X), ennrealCellCost d A x) < ⊤) {u : ℝ} (hu : 1 ≤ u) :
    μ.real {ω | 4 * (⨆ x ∈ (F : Set X), ennrealCellCost d A x).toReal +
          2 * u * quasiDiam d (F : Set X) <
        F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)} ≤ 4 * Real.exp (-u ^ 2 / 2) := by
  classical
  set S_enn : ℝ≥0∞ := ⨆ x ∈ (F : Set X), ennrealCellCost d A x
  set S : ℝ := S_enn.toReal
  set D_F : ℝ := quasiDiam d (F : Set X)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  obtain ⟨h₀, h2h₀_le, hu_half⟩ := exists_coarse_scale_of_one_le hu
  obtain ⟨H₀, hstab₀⟩ := exists_cellOf_stabilize_local hA
  let H : ℕ := max H₀ h₀
  have hh₀H : h₀ ≤ H := le_max_right H₀ h₀
  have hstab : ∀ x ∈ F, ∀ h ≥ H, cellOf A h x = cellOf A H x := fun x hx h hh ↦
    (hstab₀ x hx h ((le_max_left H₀ h₀).trans hh)).trans
      (hstab₀ x hx H (le_max_left H₀ h₀)).symm
  let rep : ℕ → Set X → X := fun h C ↦ match h with
    | 0 => x₀
    | _ + 1 => if hC : C.Nonempty then hC.some else x₀
  have hrep_mem : ∀ h (C : Set X), C.Nonempty → (h = 0 → C = (F : Set X)) → rep h C ∈ C :=
    fun h C hC h0 ↦ by
      cases h with
      | zero => simpa [rep, h0 rfl] using hx₀
      | succ _ => simp only [rep, hC, ↓reduceDIte]; exact hC.some_mem
  let proj : ℕ → X → X := fun h x ↦ rep h (cellOf A h x)
  have hproj_mem : ∀ h, ∀ x ∈ F, proj h x ∈ cellOf A h x := fun h x hx ↦
    hrep_mem h (cellOf A h x) ⟨x, hA.mem_cellOf_self h (Finset.mem_coe.mpr hx)⟩
      (fun hh ↦ hh ▸ hA.cellOf_zero (Finset.mem_coe.mpr hx))
  have hproj_F : ∀ h, ∀ x ∈ F, proj h x ∈ (F : Set X) := fun h x hx ↦
    hA.cellOf_subset h x (hproj_mem h x hx)
  let N : Set Ω := ⋃ x ∈ F, {ω | V x ω ≠ V (proj H x) ω}
  have hN_zero : μ N = 0 := (measure_biUnion_null_iff F.countable_toSet).mpr fun x hx ↦ by
    have hq0 := quasiEDiam_eq_zero_of_stabilize_local (hstab x hx)
      ((le_iSup₂_of_le x (Finset.mem_coe.mpr hx) le_rfl).trans_lt hSfin)
    have hdle : d x (proj H x) ≤ 0 := by
      have hle := ofReal_le_quasiEDiam (d := d)
        (hA.mem_cellOf_self H (Finset.mem_coe.mpr hx)) (hproj_mem H x hx)
      rwa [hq0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact ae_iff.mp (htail.ae_eq_of_dist_le_zero (Finset.mem_coe.mpr hx) (hproj_F H x hx) hdle)
  obtain ⟨hcell_fin, hsum_cost⟩ := cellOf_quasiEDiam_ne_top_and_sum_le hSfin h₀ H
  have hF_fin : quasiEDiam d (F : Set X) ≠ ⊤ := by
    simpa only [hA.cellOf_zero (Finset.mem_coe.mpr hx₀)] using hcell_fin 0 x₀ hx₀
  let badCoarse : Set X → Set Ω := fun C ↦ if C.Nonempty then
    {ω | 2 * u * d (rep h₀ C) x₀ < |V (rep h₀ C) ω - V x₀ ω|} else ∅
  let u_fine : ℕ → ℝ := fun h ↦ 4 * (2 : ℝ) ^ ((h : ℝ) / 2)
  have hu_fine_pos : ∀ h, 0 < u_fine h := fun h ↦ by dsimp only [u_fine]; positivity
  let badFine : ℕ → Set X → Set Ω := fun h D ↦ if D.Nonempty then
    {ω | u_fine h * d (rep (h + 1) D) (proj h (rep (h + 1) D)) <
      |V (rep (h + 1) D) ω - V (proj h (rep (h + 1) D)) ω|} else ∅
  have hsub_union : {ω | 4 * S + 2 * u * D_F < F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)} ⊆
      N ∪ (⋃ C ∈ A h₀, badCoarse C) ∪
        (⋃ h ∈ Finset.Ico h₀ H, ⋃ D ∈ A (h + 1), badFine h D) := by
    intro ω hω
    by_cases hωN : ω ∈ N; · exact Or.inl (Or.inl hωN)
    by_cases hωC : ω ∈ ⋃ C ∈ A h₀, badCoarse C; · exact Or.inl (Or.inr hωC)
    right; by_contra hωF
    refine not_lt_of_ge (Finset.sup'_le hF _ fun x hx ↦ ?_) (show 4 * S + 2 * u * D_F < _ from hω)
    have hx_eq : V x ω = V (proj H x) ω := by by_contra hne; exact hωN (mem_biUnion hx hne)
    have hcoarse_le : |V (proj h₀ x) ω - V x₀ ω| ≤ 2 * u * D_F := by
      let C : Set X := cellOf A h₀ x
      have hC_ne : C.Nonempty := ⟨x, hA.mem_cellOf_self h₀ (Finset.mem_coe.mpr hx)⟩
      have hnotC : ω ∉ badCoarse C := fun hm ↦
        hωC (mem_biUnion (hA.cellOf_mem h₀ (Finset.mem_coe.mpr hx)) hm)
      dsimp only [badCoarse] at hnotC
      rw [ite_eq_left hC_ne] at hnotC
      exact (not_lt.mp hnotC).trans (mul_le_mul_of_nonneg_left
        (dist_le_quasiDiam_local (hproj_F h₀ x hx) (Finset.mem_coe.mpr hx₀) hF_fin) (by positivity))
    have hfine_step : ∀ h ∈ Finset.Ico h₀ H, |V (proj (h + 1) x) ω - V (proj h x) ω| ≤
        4 * ((2 : ℝ) ^ ((h : ℝ) / 2) * quasiDiam d (cellOf A h x)) := fun h hh ↦ by
      let D : Set X := cellOf A (h + 1) x
      have hD_ne : D.Nonempty := ⟨x, hA.mem_cellOf_self (h + 1) (Finset.mem_coe.mpr hx)⟩
      have hrep_in_C : rep (h + 1) D ∈ cellOf A h x :=
        hA.cellOf_succ_subset h (Finset.mem_coe.mpr hx) (hproj_mem (h + 1) x hx)
      have hproj_eq : proj h (rep (h + 1) D) = proj h x := by
        simp only [proj, hA.cellOf_eq_of_mem (hA.cellOf_mem h (Finset.mem_coe.mpr hx)) hrep_in_C]
      have hnotF : ω ∉ badFine h D := fun hm ↦
        hωF (mem_biUnion hh (mem_biUnion (hA.cellOf_mem (h + 1) (Finset.mem_coe.mpr hx)) hm))
      dsimp only [badFine] at hnotF
      rw [ite_eq_left hD_ne, hproj_eq] at hnotF
      exact (not_lt.mp hnotF).trans ((mul_le_mul_of_nonneg_left
        (dist_le_quasiDiam_local hrep_in_C (hproj_mem h x hx) (hcell_fin h x hx))
        (hu_fine_pos h).le).trans_eq (by dsimp only [u_fine]; ring))
    have htele : V (proj H x) ω - V x₀ ω = (V (proj h₀ x) ω - V x₀ ω) +
        ∑ h ∈ Finset.Ico h₀ H, (V (proj (h + 1) x) ω - V (proj h x) ω) := by
      rw [Finset.sum_Ico_sub (fun h ↦ V (proj h x) ω) hh₀H]; ring
    calc |V x ω - V x₀ ω|
        = |(V (proj h₀ x) ω - V x₀ ω) +
            ∑ h ∈ Finset.Ico h₀ H, (V (proj (h + 1) x) ω - V (proj h x) ω)| := by rw [hx_eq, htele]
      _ ≤ |V (proj h₀ x) ω - V x₀ ω| +
            ∑ h ∈ Finset.Ico h₀ H, |V (proj (h + 1) x) ω - V (proj h x) ω| :=
          (abs_add_le _ _).trans (by gcongr; exact Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 2 * u * D_F + 4 * ∑ h ∈ Finset.Ico h₀ H,
            (2 : ℝ) ^ ((h : ℝ) / 2) * quasiDiam d (cellOf A h x) := by
          rw [Finset.mul_sum]; exact add_le_add hcoarse_le (Finset.sum_le_sum hfine_step)
      _ ≤ 4 * S + 2 * u * D_F := by
          linarith [mul_le_mul_of_nonneg_left (hsum_cost x hx) (by norm_num : (0 : ℝ) ≤ 4)]
  have hcoarse_prob : μ.real (⋃ C ∈ A h₀, badCoarse C) ≤ 2 * Real.exp (-u ^ 2 / 2) := by
    have hcell_prob : ∀ C ∈ A h₀, μ.real (badCoarse C) ≤ 2 * Real.exp (-(2 * u) ^ 2 / 2) :=
      fun C hC ↦ by
        dsimp only [badCoarse]; split_ifs with hCne
        · have hmem_F : rep h₀ C ∈ (F : Set X) := by
            by_cases hh₀ : h₀ = 0
            · rw [hh₀]; exact Finset.mem_coe.mpr hx₀
            · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hh₀
              rw [hk] at hC ⊢
              exact hA.subset_self (k + 1) C hC (hrep_mem (k + 1) C hCne (by simp))
          exact htail _ hmem_F _ (Finset.mem_coe.mpr hx₀) (2 * u) (by positivity)
        · rw [measureReal_empty]; positivity
    exact (measureReal_biUnion_finset_le _ _).trans
      (((Finset.sum_le_sum hcell_prob).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        (coarse_admissible_exp_le (hA.card_le h₀) h2h₀_le))
  have hfine_prob : μ.real (⋃ h ∈ Finset.Ico h₀ H, ⋃ D ∈ A (h + 1), badFine h D) ≤
      2 * Real.exp (-u ^ 2 / 2) := by
    have hbad_le : ∀ h, ∀ D ∈ A (h + 1),
        μ.real (badFine h D) ≤ 2 * Real.exp (-(u_fine h) ^ 2 / 2) := fun h D hD ↦ by
      dsimp only [badFine]; split_ifs with hDne
      · have hu_F := hA.subset_self (h + 1) D hD (hrep_mem (h + 1) D hDne (by simp))
        exact htail _ hu_F _ (hproj_F h (rep (h + 1) D) (Finset.mem_coe.mp hu_F))
          (u_fine h) (hu_fine_pos h)
      · rw [measureReal_empty]; positivity
    calc μ.real (⋃ h ∈ Finset.Ico h₀ H, ⋃ D ∈ A (h + 1), badFine h D)
        ≤ ∑ h ∈ Finset.Ico h₀ H, ∑ D ∈ A (h + 1), μ.real (badFine h D) :=
          (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ h ∈ Finset.Ico h₀ H, ((admissibleCard (h + 1) : ℕ) : ℝ) *
            (2 * Real.exp (-(u_fine h) ^ 2 / 2)) := by
          refine Finset.sum_le_sum fun h _ ↦ ?_
          exact ((Finset.sum_le_sum fun D hD ↦ hbad_le h D hD).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hA.card_le (h + 1)) (by positivity))
      _ ≤ 2 * Real.exp (-u ^ 2 / 2) := sum_fine_admissible_exp_le h₀ H hu_half
  have hu1 := (measureReal_mono (μ := μ) hsub_union).trans (measureReal_union_le _ _)
  have hu2 := measureReal_union_le (μ := μ) N (⋃ C ∈ A h₀, badCoarse C)
  have hN_real : μ.real N = 0 := by rw [measureReal_def, hN_zero, ENNReal.toReal_zero]
  linarith

private lemma measureReal_sup'_abs_sub_gt_four_mul_gamma2_add_diam_le
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : X → Ω → ℝ} {F : Finset X} {x₀ : X} {d : X → X → ℝ}
    (hF : F.Nonempty) (hx₀ : x₀ ∈ F) (htail : HasSubgaussianTailOn μ V (F : Set X) d 2)
    (hfin : ennrealGamma2 (F : Set X) d ≠ ⊤) {u : ℝ} (hu : 1 ≤ u) :
    μ.real {ω | 4 * gamma2 (F : Set X) d + 2 * u * quasiDiam d (F : Set X) <
        F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)} ≤ 4 * Real.exp (-u ^ 2 / 2) := by
  set B : ℝ := 4 * gamma2 (F : Set X) d + 2 * u * quasiDiam d (F : Set X)
  set Z : Ω → ℝ := fun ω ↦ F.sup' hF (fun x ↦ |V x ω - V x₀ ω|)
  have hcov : {ω | B < Z ω} = ⋃ m : ℕ, {ω | B + ((m + 1 : ℕ) : ℝ)⁻¹ < Z ω} := by
    ext ω; simp only [mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hlt ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      refine ⟨m, ?_⟩
      have hm' : ((m + 1 : ℕ) : ℝ)⁻¹ < Z ω - B := by
        rw [Nat.cast_add, Nat.cast_one, ← one_div]; exact hm
      linarith
    · linarith [show (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ by positivity]
  have hstep : ∀ m : ℕ, μ.real {ω | B + ((m + 1 : ℕ) : ℝ)⁻¹ < Z ω} ≤
      4 * Real.exp (-u ^ 2 / 2) := fun m ↦ by
    set δ : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hlt_inf : ennrealGamma2 (F : Set X) d <
        ennrealGamma2 (F : Set X) d + ENNReal.ofReal (δ / 4) :=
      ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [ennrealGamma2_def] at hlt_inf
    obtain ⟨A, hA_lt⟩ := iInf_lt_iff.mp hlt_inf
    obtain ⟨hA, hS_lt⟩ := iInf_lt_iff.mp hA_lt
    have hSfin' : ennrealGamma2 (F : Set X) d + ENNReal.ofReal (δ / 4) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩
    have hS_fin_lt : (⨆ x ∈ (F : Set X), ennrealCellCost d A x) < ⊤ :=
      hS_lt.trans (lt_top_iff_ne_top.mpr hSfin')
    have hto : (⨆ x ∈ (F : Set X), ennrealCellCost d A x).toReal ≤
        gamma2 (F : Set X) d + δ / 4 := by
      have hm := ENNReal.toReal_mono hSfin' hS_lt.le
      rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ← gamma2_def,
        ENNReal.toReal_ofReal (by positivity)] at hm
    have hsub : {ω | B + δ < Z ω} ⊆
        {ω | 4 * (⨆ x ∈ (F : Set X), ennrealCellCost d A x).toReal +
          2 * u * quasiDiam d (F : Set X) < Z ω} :=
      fun ω (hω : B + δ < Z ω) ↦ lt_of_le_of_lt (by dsimp [B]; linarith) hω
    exact (measureReal_mono hsub).trans
      (measureReal_sup'_abs_sub_gt_four_mul_cost_add_diam_le hF hx₀ htail hA hS_fin_lt hu)
  have hmono : Monotone (fun m : ℕ ↦ {ω | B + ((m + 1 : ℕ) : ℝ)⁻¹ < Z ω}) := fun i j hij _ hω ↦ by
    change B + ((j + 1 : ℕ) : ℝ)⁻¹ < _
    have hinv : ((j + 1 : ℕ) : ℝ)⁻¹ ≤ ((i + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith [show B + ((i + 1 : ℕ) : ℝ)⁻¹ < _ from hω]
  have hle_enn : μ {ω | B < Z ω} ≤ ENNReal.ofReal (4 * Real.exp (-u ^ 2 / 2)) := by
    rw [hcov]
    refine le_of_tendsto (tendsto_measure_iUnion_atTop (μ := μ) hmono)
      (Eventually.of_forall fun m ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hstep m)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn

end TwoScaleGenericChaining

/-! ### 2. Gaussian hinge lower bounds and dyadic drift peeling -/

section DyadicDriftPeeling

/-- Explicit universal dimension-free sub-Gaussian convex-order comparison upper constant
`18 * ferniqueTalagrandUpperConst + 6000`. -/
noncomputable def vanHandelUpperConst : ℝ := 18 * ferniqueTalagrandUpperConst + 6000

lemma vanHandelUpperConst_def :
    vanHandelUpperConst = 18 * ferniqueTalagrandUpperConst + 6000 := by rfl

/-- Strict positivity of `vanHandelUpperConst`. -/
theorem vanHandelUpperConst_pos : 0 < vanHandelUpperConst := by
  rw [vanHandelUpperConst_def]; linarith [ferniqueTalagrandUpperConst_pos]

/-- `vanHandelUpperConst` is strictly greater than `1`. -/
theorem one_lt_vanHandelUpperConst : 1 < vanHandelUpperConst := by
  rw [vanHandelUpperConst_def]; linarith [ferniqueTalagrandUpperConst_pos]

section HilbertSpaceHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma map_inner_stdGaussian_eq_gaussianReal_one {u : E} (hu : ‖u‖ = 1) :
    (stdGaussian E).map (innerSL ℝ u) = gaussianReal 0 1 := by
  rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ u), integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, hu, one_pow, Real.toNNReal_one]

private lemma integrable_inner_stdGaussian_local (v : E) :
    Integrable (fun g ↦ ⟪v, g⟫) (stdGaussian E) :=
  (TauCeti.Probability.memLp_inner_stdGaussian v 1 (by simp)).integrable le_rfl

private lemma mul_inv_sqrt_two_pi_mul_exp_le_integral_max_inner_sub
    {a : E} (ha : a ≠ 0) {b : ℝ} (hb : 0 ≤ b) :
    ‖a‖ * (√(2 * Real.pi))⁻¹ * Real.exp (-((b / ‖a‖ + 2) ^ 2 / 2)) ≤
      ∫ g, max (⟪a, g⟫ - b) 0 ∂stdGaussian E := by
  set σ : ℝ := ‖a‖
  have hσ : 0 < σ := norm_pos_iff.mpr ha
  let u : E := σ⁻¹ • a
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, σ, hσ.ne']
  have ha_eq : ∀ g : E, ⟪a, g⟫ = σ * innerSL ℝ u g := fun g ↦ by simp [u, σ, hσ.ne']
  have hcont_max : Continuous (fun r : ℝ ↦ max (σ * r - b) 0) := by fun_prop
  have hint_pull : ∫ g, max (⟪a, g⟫ - b) 0 ∂stdGaussian E =
      ∫ r, max (σ * r - b) 0 ∂gaussianReal 0 1 := by
    rw [← map_inner_stdGaussian_eq_gaussianReal_one hu_norm,
      integral_map (innerSL ℝ u).measurable.aemeasurable hcont_max.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun g ↦ by dsimp only; rw [ha_eq g])
  rw [hint_pull]
  set s : ℝ := b / σ + 1
  have hs_nn : 0 ≤ s := by positivity
  have hint_r : Integrable (fun r : ℝ ↦ max (σ * r - b) 0) (gaussianReal 0 1) :=
    (((IsGaussian.integrable_id : Integrable (fun r : ℝ ↦ r) (gaussianReal 0 1)).const_mul σ).sub
      (integrable_const b)).sup (integrable_const 0)
  have hset_le : ∫ r in Ioi s, max (σ * r - b) 0 ∂gaussianReal 0 1 ≤
      ∫ r, max (σ * r - b) 0 ∂gaussianReal 0 1 :=
    setIntegral_le_integral hint_r (ae_of_all _ fun _ ↦ le_max_right _ 0)
  have hconst_le : σ * (gaussianReal 0 1).real (Ioi s) ≤
      ∫ r in Ioi s, max (σ * r - b) 0 ∂gaussianReal 0 1 := by
    refine setIntegral_ge_of_const_le_real measurableSet_Ioi (measure_ne_top _ _)
      (fun r (hr : s < r) ↦ ?_) hint_r.integrableOn
    have hmul : σ * s < σ * r := mul_lt_mul_of_pos_left hr hσ
    have hσs : σ * s = b + σ := by dsimp [s]; field_simp [hσ.ne']
    exact (by linarith : σ ≤ σ * r - b).trans (le_max_left _ 0)
  have htail_lb : gaussianPDFReal 0 1 (s + 1) ≤ (gaussianReal 0 1).real (Ioi s) := by
    simpa only [one_mul] using
      TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
        (m := 0) 1 hs_nn (t := 1)
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    show s + 1 = b / σ + 2 by dsimp [s]; ring] at htail_lb
  calc σ * (√(2 * Real.pi))⁻¹ * Real.exp (-((b / σ + 2) ^ 2 / 2))
      = σ * ((√(2 * Real.pi))⁻¹ * Real.exp (-((b / σ + 2) ^ 2 / 2))) := by ring
    _ ≤ σ * (gaussianReal 0 1).real (Ioi s) := mul_le_mul_of_nonneg_left htail_lb hσ.le
    _ ≤ ∫ r, max (σ * r - b) 0 ∂gaussianReal 0 1 := hconst_le.trans hset_le

private lemma eq_zero_of_integral_max_inner_sub_nonpos {a : E} {b : ℝ} (hb : 0 ≤ b)
    (hle : ∫ g, max (⟪a, g⟫ - b) 0 ∂stdGaussian E ≤ 0) : a = 0 := by
  by_contra ha
  have hpos : 0 < ‖a‖ * (√(2 * Real.pi))⁻¹ * Real.exp (-((b / ‖a‖ + 2) ^ 2 / 2)) :=
    mul_pos (mul_pos (norm_pos_iff.mpr ha)
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))) (Real.exp_pos _)
  exact not_lt_of_ge hle
    (hpos.trans_le (mul_inv_sqrt_two_pi_mul_exp_le_integral_max_inner_sub ha hb))

private lemma nat_mul_exp_div_two_le_four_pow {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.exp ((k : ℝ) / 2) ≤ (4 : ℝ) ^ k := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    by_contra hlt; push Not at hlt
    have hmul : (4 : ℝ) < Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by nlinarith
    rw [← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hmul
    linarith [Real.exp_one_lt_d9]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => norm_num; linarith
  | succ m ih =>
    have hstep : ((m + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc ((m + 1 + 1 : ℕ) : ℝ) * Real.exp (((m + 1 + 1 : ℕ) : ℝ) / 2)
        = (((m + 1 + 1 : ℕ) : ℝ) * Real.exp (1 / 2 : ℝ)) *
            Real.exp (((m + 1 : ℕ) : ℝ) / 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      _ ≤ (2 * ((m + 1 : ℕ) : ℝ) * 2) * Real.exp (((m + 1 : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hstep hexp_half (Real.exp_nonneg _) (by positivity)) (Real.exp_nonneg _)
      _ = 4 * (((m + 1 : ℕ) : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) / 2)) := by ring
      _ ≤ 4 * (4 : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_left (ih (Nat.succ_pos m)) (by norm_num)
      _ = (4 : ℝ) ^ (m + 1 + 1) := (pow_succ' (4 : ℝ) (m + 1)).symm

private lemma one_le_two_pow_div_sqrt_mul_exp_neg_quarter {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ ((2 : ℝ) ^ k / √(k : ℝ)) * Real.exp (-(k : ℝ) / 4) := by
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsq : √((k : ℝ) * Real.exp ((k : ℝ) / 2)) ≤ √((4 : ℝ) ^ k) :=
    Real.sqrt_le_sqrt (nat_mul_exp_div_two_le_four_pow hk)
  rw [Real.sqrt_mul hk_pos.le,
    show Real.exp ((k : ℝ) / 2) = (Real.exp ((k : ℝ) / 4)) ^ 2 by
      rw [sq, ← Real.exp_add]; congr 1; ring,
    Real.sqrt_sq (Real.exp_nonneg _),
    show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
    Real.sqrt_sq (by positivity)] at hsq
  have hden_pos : 0 < √(k : ℝ) * Real.exp ((k : ℝ) / 4) :=
    mul_pos (Real.sqrt_pos.mpr hk_pos) (Real.exp_pos _)
  rw [show -(k : ℝ) / 4 = -((k : ℝ) / 4) by ring, Real.exp_neg,
    show ((2 : ℝ) ^ k / √(k : ℝ)) * (Real.exp ((k : ℝ) / 4))⁻¹ =
      (2 : ℝ) ^ k / (√(k : ℝ) * Real.exp ((k : ℝ) / 4)) by field_simp]
  exact (one_le_div hden_pos).mpr hsq

private lemma norm_le_of_integral_max_inner_sub_le_one {k : ℕ} (hk : 1 ≤ k) {a : E} {b : ℝ}
    (hb0 : 0 ≤ b) (hbk : b ≤ 2 * (2 : ℝ) ^ k)
    (hint : ∫ g, max (⟪a, g⟫ - b) 0 ∂stdGaussian E ≤ 1) :
    ‖a‖ ≤ 500 * (2 : ℝ) ^ k / √(k : ℝ) := by
  by_contra hlt; push Not at hlt
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsq_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hσ_pos : 0 < ‖a‖ := lt_trans (by positivity) hlt
  have hratio : b / ‖a‖ ≤ √(k : ℝ) / 2 := by
    have h1 : b / ‖a‖ ≤ (2 * (2 : ℝ) ^ k) / (500 * (2 : ℝ) ^ k / √(k : ℝ)) :=
      div_le_div₀ (by positivity) hbk (by positivity) hlt.le
    rw [show (2 * (2 : ℝ) ^ k) / (500 * (2 : ℝ) ^ k / √(k : ℝ)) = √(k : ℝ) / 250 by
      field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0), hsq_pos.ne']; ring] at h1
    linarith
  have hquad : -((b / ‖a‖ + 2) ^ 2 / 2) ≥ -(k : ℝ) / 4 + (-4 : ℝ) := by
    have h1 : (b / ‖a‖ + 2) ^ 2 / 2 ≤ (b / ‖a‖) ^ 2 + 4 := by
      have : 0 ≤ (b / ‖a‖ - 2) ^ 2 / 2 := by positivity
      linarith
    have h2 : (b / ‖a‖) ^ 2 ≤ (k : ℝ) / 4 := by
      have hsq_le := pow_le_pow_left₀ (div_nonneg hb0 hσ_pos.le) hratio 2
      rwa [div_pow (√(k : ℝ)) 2 2, Real.sq_sqrt hk_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
        at hsq_le
    linarith
  have hpi_inv : (1 / 3 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      ((Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 9)).trans_eq
        (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]))
  have hexp4 : (1 / 81 : ℝ) ≤ Real.exp (-4 : ℝ) := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (Real.exp_pos 4) ?_
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg 1) he1 4).trans_eq (by norm_num)
  have hpref : (1 / 250 : ℝ) ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-4 : ℝ) :=
    (by norm_num : (1 / 250 : ℝ) ≤ (1 / 3) * (1 / 81)).trans
      (mul_le_mul hpi_inv hexp4 (by positivity) (by positivity))
  have hlb := mul_inv_sqrt_two_pi_mul_exp_le_integral_max_inner_sub
    (norm_ne_zero_iff.mp hσ_pos.ne') hb0
  have hstrict : 1 < ‖a‖ * (√(2 * Real.pi))⁻¹ * Real.exp (-((b / ‖a‖ + 2) ^ 2 / 2)) :=
    calc (1 : ℝ)
        < 2 * (((2 : ℝ) ^ k / √(k : ℝ)) * Real.exp (-(k : ℝ) / 4)) := by
          linarith [one_le_two_pow_div_sqrt_mul_exp_neg_quarter hk]
      _ = (500 * (2 : ℝ) ^ k / √(k : ℝ)) * (1 / 250) * Real.exp (-(k : ℝ) / 4) := by ring
      _ < ‖a‖ * ((√(2 * Real.pi))⁻¹ * Real.exp (-4 : ℝ)) * Real.exp (-(k : ℝ) / 4) :=
          mul_lt_mul_of_pos_right
            (lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (by norm_num))
              (mul_le_mul_of_nonneg_left hpref hσ_pos.le)) (Real.exp_pos _)
      _ = ‖a‖ * (√(2 * Real.pi))⁻¹ * Real.exp (-(k : ℝ) / 4 + (-4 : ℝ)) := by
          rw [Real.exp_add]; ring
      _ ≤ ‖a‖ * (√(2 * Real.pi))⁻¹ * Real.exp (-((b / ‖a‖ + 2) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
  exact not_lt_of_ge hint (hstrict.trans_le hlb)

end HilbertSpaceHelpers

section ProcessHelpers

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}

private lemma hasSubgaussianTailOn_inner_isSubgaussianVec (hX : IsSubgaussianVec X 1 P) :
    HasSubgaussianTailOn P (fun t ω ↦ ⟪t, X ω⟫) Set.univ dist 2 := by
  refine hasSubgaussianTailOn_of_hasSubgaussianMGF (fun _ _ _ _ ↦ dist_nonneg) fun x _ y _ ↦ ?_
  have hsub : HasSubgaussianMGF (fun ω ↦ ⟪x - y, X ω⟫) (‖x - y‖₊ ^ 2 * 1) P :=
    isSubgaussianVec_iff.mp hX (x - y)
  have hcongr := hsub.congr (ae_of_all P fun ω ↦ inner_sub_left x y (X ω))
  rwa [mul_one, show ‖x - y‖₊ ^ 2 = (dist x y).toNNReal ^ 2 by ext; simp [dist_eq_norm]] at hcongr

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integral_max_shellSup_sub_le (hX : IsSubgaussianVec X 1 P) {k : ℕ} (hk : 1 ≤ k)
    {T : Finset E} (h0 : (0 : E) ∈ T) (hw : gaussianWidthFinset T ≤ 3 * (2 : ℝ) ^ k)
    (hnorm : ∀ t ∈ T, ‖t‖ ≤ 500 * (2 : ℝ) ^ k / √(k : ℝ)) :
    Integrable (fun ω ↦ max (T.sup' ⟨0, h0⟩ (fun t ↦ ⟪t, X ω⟫) -
        vanHandelUpperConst * (2 : ℝ) ^ k) 0) P ∧
      ∫ ω, max (T.sup' ⟨0, h0⟩ (fun t ↦ ⟪t, X ω⟫) - vanHandelUpperConst * (2 : ℝ) ^ k) 0 ∂P ≤
        8000 * (1 / 8 : ℝ) ^ k := by
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsq_ge : 1 ≤ √(k : ℝ) :=
    (show (1 : ℝ) = √1 by norm_num).trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hk))
  have hT_ne : T.Nonempty := ⟨0, h0⟩
  have htail : HasSubgaussianTailOn P (fun t ω ↦ ⟪t, X ω⟫) (T : Set E) dist 2 :=
    (hasSubgaussianTailOn_inner_isSubgaussianVec hX).mono_set (Set.subset_univ _)
  have hfin : ennrealGamma2 (T : Set E) (dist : E → E → ℝ) ≠ ⊤ :=
    (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite T.finite_toSet).ne
  have hγ₂ : gamma2 (T : Set E) (dist : E → E → ℝ) ≤
      3 * ferniqueTalagrandUpperConst * (2 : ℝ) ^ k :=
    ((gamma2_le_const_mul_gaussianWidthFinset T).trans
      (mul_le_mul_of_nonneg_left hw ferniqueTalagrandUpperConst_pos.le)).trans_eq (by ring)
  set D_k : ℝ := 1000 * (2 : ℝ) ^ k / √(k : ℝ)
  have hDk_pos : 0 < D_k := by positivity
  have hdiam : quasiDiam (dist : E → E → ℝ) (T : Set E) ≤ D_k := by
    refine quasiDiam_le_of_forall hDk_pos.le fun x hx y hy ↦ ?_
    have hx' := hnorm x (Finset.mem_coe.mp hx)
    have hy' := hnorm y (Finset.mem_coe.mp hy)
    have htri : dist x y ≤ ‖x‖ + ‖y‖ := by rw [dist_eq_norm]; exact norm_sub_le x y
    have hsum_eq : 500 * (2 : ℝ) ^ k / √(k : ℝ) + 500 * (2 : ℝ) ^ k / √(k : ℝ) = D_k := by
      dsimp [D_k]; ring
    linarith
  let Y : Ω → ℝ := fun ω ↦ max (T.sup' hT_ne (fun t ↦ ⟪t, X ω⟫) -
    vanHandelUpperConst * (2 : ℝ) ^ k) 0
  have hY_int : Integrable Y P := by
    have hsup_int : Integrable (fun ω ↦ T.sup' hT_ne (fun t ↦ ⟪t, X ω⟫)) P :=
      integrable_finset_sup' hT_ne fun t _ ↦ (isSubgaussianVec_iff.mp hX t).integrable
    exact (hsup_int.sub (integrable_const _)).sup (integrable_const 0)
  set A_k : ℝ := 2000 * (2 : ℝ) ^ k
  have hAk_pos : 0 < A_k := by positivity
  have htail_Y : ∀ r ∈ Ioi (0 : ℝ), P.real {ω | r < Y ω} ≤
      4 * Real.exp (-(9 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(A_k⁻¹) * r) := by
    intro r (hr : 0 < r)
    let u : ℝ := 3 * √(k : ℝ) + r / (2 * D_k)
    have hu_ge : 1 ≤ u := by dsimp [u]; linarith [div_nonneg hr.le (by positivity : 0 ≤ 2 * D_k)]
    have hthresh : 4 * gamma2 (T : Set E) dist + 2 * u * quasiDiam dist (T : Set E) ≤
        vanHandelUpperConst * (2 : ℝ) ^ k + r := by
      have h2uD : 2 * u * D_k = 6000 * (2 : ℝ) ^ k + r := by
        dsimp [u, D_k]
        field_simp [(Real.sqrt_pos.mpr hk_pos).ne', (by positivity : (2 : ℝ) ^ k ≠ 0)]; ring
      have h1 : 2 * u * quasiDiam dist (T : Set E) ≤ 2 * u * D_k :=
        mul_le_mul_of_nonneg_left hdiam (by positivity)
      rw [vanHandelUpperConst_def]
      nlinarith [ferniqueTalagrandUpperConst_pos, (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    have hsub : {ω | r < Y ω} ⊆
        {ω | 4 * gamma2 (T : Set E) dist + 2 * u * quasiDiam dist (T : Set E) <
          T.sup' hT_ne (fun t ↦ |⟪t, X ω⟫ - ⟪(0 : E), X ω⟫|)} := by
      intro ω (hω : r < max _ 0)
      have hω' : r < T.sup' hT_ne (fun t ↦ ⟪t, X ω⟫) - vanHandelUpperConst * (2 : ℝ) ^ k := by
        rcases le_total 0 (T.sup' hT_ne (fun t ↦ ⟪t, X ω⟫) -
          vanHandelUpperConst * (2 : ℝ) ^ k) with hnn | hnp
        · rwa [max_eq_left hnn] at hω
        · rw [max_eq_right hnp] at hω; exact absurd hω hr.not_gt
      have hsup_le : T.sup' hT_ne (fun t ↦ ⟪t, X ω⟫) ≤
          T.sup' hT_ne (fun t ↦ |⟪t, X ω⟫ - ⟪(0 : E), X ω⟫|) :=
        Finset.sup'_le hT_ne _ fun t ht ↦
          (show ⟪t, X ω⟫ ≤ |⟪t, X ω⟫ - ⟪(0 : E), X ω⟫| by
            simpa only [inner_zero_left, sub_zero] using le_abs_self ⟪t, X ω⟫).trans
            (Finset.le_sup' (fun s ↦ |⟪s, X ω⟫ - ⟪(0 : E), X ω⟫|) ht)
      change 4 * gamma2 (T : Set E) dist + 2 * u * quasiDiam dist (T : Set E) < _
      linarith
    refine (measureReal_mono hsub).trans
      ((measureReal_sup'_abs_sub_gt_four_mul_gamma2_add_diam_le hT_ne h0 htail hfin hu_ge).trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have h2Dk_le : 2 * D_k ≤ A_k := by
      dsimp [D_k, A_k]
      rw [show 2 * (1000 * (2 : ℝ) ^ k / √(k : ℝ)) = (2000 * (2 : ℝ) ^ k) / √(k : ℝ) by ring]
      exact div_le_self (by positivity) hsq_ge
    have hr_div : r / A_k ≤ r / (2 * D_k) := div_le_div_of_nonneg_left hr.le (by positivity) h2Dk_le
    have hu_sq : u ^ 2 / 2 = (9 / 2 : ℝ) * (k : ℝ) +
        3 * √(k : ℝ) * (r / (2 * D_k)) + (r / (2 * D_k)) ^ 2 / 2 := by
      dsimp [u]; have hksq : (√(k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      ring_nf; nlinarith
    have hprod_ge : r / A_k ≤ 3 * √(k : ℝ) * (r / (2 * D_k)) :=
      hr_div.trans (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 3 * √(k : ℝ))
            (by positivity : 0 ≤ r / (2 * D_k)))
    have hsq_nn : 0 ≤ (r / (2 * D_k)) ^ 2 / 2 := by positivity
    rw [show -(A_k⁻¹) * r = -(r / A_k) by ring]; linarith
  refine ⟨hY_int, ?_⟩
  have hY_nn : 0 ≤ᵐ[P] Y := ae_of_all P fun _ ↦ le_max_right _ 0
  rw [integral_eq_lintegral_of_nonneg_ae hY_nn hY_int.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt P hY_nn hY_int.aemeasurable]
  let g : ℝ → ℝ := fun r ↦ 4 * Real.exp (-(9 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(A_k⁻¹) * r)
  have hneg : -(A_k⁻¹) < 0 := neg_lt_zero.mpr (inv_pos.mpr hAk_pos)
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := (integrableOn_exp_mul_Ioi hneg 0).const_mul _
  have hlint_le : ∫⁻ r in Ioi (0 : ℝ), P {ω | r < Y ω} ≤
      ENNReal.ofReal (8000 * (2 * Real.exp (-9 / 2 : ℝ)) ^ k) := by
    calc ∫⁻ r in Ioi (0 : ℝ), P {ω | r < Y ω}
        ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r) :=
          setLIntegral_mono' measurableSet_Ioi fun r hr ↦
            ENNReal.ofReal_toReal (measure_ne_top P _) ▸ ENNReal.ofReal_le_ofReal (htail_Y r hr)
      _ = ENNReal.ofReal (∫ r in Ioi (0 : ℝ), g r) :=
          (ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ by positivity)).symm
      _ = ENNReal.ofReal (8000 * (2 * Real.exp (-9 / 2 : ℝ)) ^ k) := by
          congr 1
          simp only [g, integral_const_mul, integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero]
          have hdiv : -1 / -A_k⁻¹ = A_k := by field_simp [hAk_pos.ne']
          rw [hdiv, show -(9 / 2 : ℝ) * (k : ℝ) = (k : ℕ) * (-9 / 2 : ℝ) by ring, Real.exp_nat_mul,
            show A_k = 2000 * (2 : ℝ) ^ k by rfl,
            show 4 * (Real.exp (-9 / 2 : ℝ)) ^ k * (2000 * (2 : ℝ) ^ k) =
              8000 * ((2 : ℝ) * Real.exp (-9 / 2 : ℝ)) ^ k by rw [mul_pow]; ring]
  have hbase_le : 2 * Real.exp (-9 / 2 : ℝ) ≤ 1 / 8 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he45 : (16 : ℝ) ≤ Real.exp (9 / 2 : ℝ) :=
      ((by norm_num : (16 : ℝ) = 2 ^ 4).trans_le (pow_le_pow_left₀ zero_le_two he1 4)).trans
        (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num))
    have hinv : Real.exp (-9 / 2 : ℝ) ≤ 1 / 16 := by
      rw [show (-9 / 2 : ℝ) = -(9 / 2 : ℝ) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num : (0 : ℝ) < 16) he45
    linarith
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le k) (by norm_num))

private lemma exists_dyadic_shell {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {b : ι → ℝ}
    {i : ι} (hi : i ∈ I) (hgt2 : 2 < b i) :
    ∃ k ∈ Finset.Icc 1 ⌈I.sup' hI b⌉₊, (2 : ℝ) ^ k < b i ∧ b i ≤ (2 : ℝ) ^ (k + 1) := by
  let K_max : ℕ := ⌈I.sup' hI b⌉₊
  have hbi_le_K : b i ≤ (K_max : ℝ) := (Finset.le_sup' b hi).trans (Nat.le_ceil _)
  have hK_ge1 : 1 ≤ K_max := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (K_max : ℝ))
  let S_i : Finset ℕ := (Finset.Icc 1 K_max).filter (fun k ↦ (2 : ℝ) ^ k < b i)
  have h1_mem : 1 ∈ S_i :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hK_ge1⟩, by simpa using hgt2⟩
  let k := S_i.max' ⟨1, h1_mem⟩
  obtain ⟨hk_Icc, hk_lt⟩ := Finset.mem_filter.mp (Finset.max'_mem S_i ⟨1, h1_mem⟩)
  refine ⟨k, hk_Icc, hk_lt, ?_⟩
  by_contra hgt; push Not at hgt
  by_cases hk_top : k + 1 ≤ K_max
  · have hk1_mem : k + 1 ∈ S_i :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk_top⟩, hgt⟩
    have := Finset.le_max' S_i (k + 1) hk1_mem; omega
  · have hk_eq : k = K_max := by have := (Finset.mem_Icc.mp hk_Icc).2; omega
    rw [hk_eq] at hgt
    have h2pow : ((K_max : ℝ) + 1) ≤ (2 : ℝ) ^ (K_max + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := K_max + 1)).le
    linarith

private lemma sum_Icc_eight_thousand_div_eight_pow_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (8000 : ℝ) * (1 / 8 : ℝ) ^ k ≤ 6000 := by
  have hsub : Finset.Icc 1 K ⊆ (Finset.range K).map ⟨(· + 1), add_left_injective 1⟩ := by
    intro k hk; obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_map.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
  calc ∑ k ∈ Finset.Icc 1 K, (8000 : ℝ) * (1 / 8 : ℝ) ^ k
      ≤ ∑ k ∈ (Finset.range K).map ⟨(· + 1), add_left_injective 1⟩,
          (8000 : ℝ) * (1 / 8 : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 1000 * ∑ m ∈ Finset.range K, (1 / 8 : ℝ) ^ m := by
        rw [Finset.sum_map, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by dsimp; rw [pow_succ]; ring
    _ ≤ 6000 := by
        rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1),
          show (1 / 8 : ℝ) - 1 = -(7 / 8) by norm_num]
        have : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ K := by positivity
        linarith

private lemma gaussianWidthFinset_le_one_add {T : Finset E} (hT : T.Nonempty)
    {M : E → ℝ} (hM_int : Integrable M (stdGaussian E)) (hW : ∫ g, M g ∂stdGaussian E ≤ 1)
    {c : ℝ} (hpt : ∀ g : E, ∀ t ∈ T, ⟪t, g⟫ ≤ M g + c) :
    gaussianWidthFinset T ≤ 1 + c := by
  rw [gaussianWidthFinset_of_nonempty hT]
  have hint_T : Integrable (fun g ↦ T.sup' hT (fun t ↦ ⟪t, g⟫)) (stdGaussian E) :=
    integrable_finset_sup' hT fun t _ ↦ integrable_inner_stdGaussian_local t
  have hrhs_int : Integrable (fun g ↦ M g + c) (stdGaussian E) :=
    Integrable.add hM_int (integrable_const c)
  refine (integral_mono hint_T hrhs_int fun g ↦ Finset.sup'_le hT _ (hpt g)).trans ?_
  rw [integral_add hM_int (integrable_const c), integral_const, probReal_univ, one_smul]
  linarith

private lemma integral_sup'_inner_sub_const_mul_le_of_le_one {ι : Type*}
    (hX : IsSubgaussianVec X 1 P) {I : Finset ι} (hI : I.Nonempty) {i₀ : ι} (hi₀ : i₀ ∈ I)
    {a : ι → E} {b : ι → ℝ} (ha₀ : a i₀ = 0) (hb₀ : b i₀ = 0) (hb_nn : ∀ i ∈ I, 0 ≤ b i)
    (hW : ∫ g, I.sup' hI (fun i ↦ ⟪a i, g⟫ - b i) ∂stdGaussian E ≤ 1) :
    ∫ ω, I.sup' hI (fun i ↦ ⟪a i, X ω⟫ - vanHandelUpperConst * b i) ∂P ≤
      vanHandelUpperConst := by
  classical
  have hM_nn : ∀ g : E, 0 ≤ I.sup' hI (fun j ↦ ⟪a j, g⟫ - b j) := fun g ↦
    (by simp [ha₀, hb₀] : (0 : ℝ) ≤ ⟪a i₀, g⟫ - b i₀).trans
      (Finset.le_sup' (fun j ↦ ⟪a j, g⟫ - b j) hi₀)
  have hM_gauss_int : Integrable (fun g ↦ I.sup' hI (fun i ↦ ⟪a i, g⟫ - b i)) (stdGaussian E) :=
    integrable_finset_sup' hI fun i _ ↦
      (integrable_inner_stdGaussian_local (a i)).sub (integrable_const (b i))
  let I₀ : Finset ι := I.filter (fun i ↦ b i ≤ 2)
  have hi₀_I₀ : i₀ ∈ I₀ := Finset.mem_filter.mpr ⟨hi₀, by linarith⟩
  let T₀ : Finset E := I₀.image a
  have h0_T₀ : (0 : E) ∈ T₀ := Finset.mem_image.mpr ⟨i₀, hi₀_I₀, ha₀⟩
  have hw₀ : gaussianWidthFinset T₀ ≤ 3 :=
    (gaussianWidthFinset_le_one_add ⟨0, h0_T₀⟩ hM_gauss_int hW (c := 2) fun g t ht ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hiI, hbi2⟩ := Finset.mem_filter.mp hi
      linarith [Finset.le_sup' (fun j ↦ ⟪a j, g⟫ - b j) hiI]).trans_eq (by norm_num)
  have hZ₀_le : ∫ ω, T₀.sup' ⟨0, h0_T₀⟩ (fun t ↦ ⟪t, X ω⟫) ∂P ≤
      18 * ferniqueTalagrandUpperConst := by
    have htail₀ : HasSubgaussianTailOn P (fun t ω ↦ ⟪t, X ω⟫) (T₀ : Set E) dist 2 :=
      (hasSubgaussianTailOn_inner_isSubgaussianVec hX).mono_set (Set.subset_univ _)
    have hfin₀ : ennrealGamma2 (T₀ : Set E) (dist : E → E → ℝ) ≠ ⊤ :=
      (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite T₀.finite_toSet).ne
    have hgc₀ := integral_sup'_le_six_mul_gamma2_of_centered ⟨0, h0_T₀⟩ h0_T₀
      (fun t _ ↦ (isSubgaussianVec_iff.mp hX t).integrable.aemeasurable)
      (by simp) (by simp) htail₀ hfin₀
    have hft₀ := gamma2_le_const_mul_gaussianWidthFinset T₀
    nlinarith [ferniqueTalagrandUpperConst_pos]
  let K_max : ℕ := ⌈I.sup' hI b⌉₊
  let I_shell : ℕ → Finset ι := fun k ↦
    I.filter (fun i ↦ (2 : ℝ) ^ k < b i ∧ b i ≤ (2 : ℝ) ^ (k + 1))
  let T_shell : ℕ → Finset E := fun k ↦ insert 0 ((I_shell k).image a)
  have h0_Tk : ∀ k, (0 : E) ∈ T_shell k := fun k ↦ Finset.mem_insert_self 0 _
  have hshell_bound : ∀ k ∈ Finset.Icc 1 K_max,
      Integrable (fun ω ↦ max ((T_shell k).sup' ⟨0, h0_Tk k⟩ (fun t ↦ ⟪t, X ω⟫) -
          vanHandelUpperConst * (2 : ℝ) ^ k) 0) P ∧
        ∫ ω, max ((T_shell k).sup' ⟨0, h0_Tk k⟩ (fun t ↦ ⟪t, X ω⟫) -
          vanHandelUpperConst * (2 : ℝ) ^ k) 0 ∂P ≤ 8000 * (1 / 8 : ℝ) ^ k := by
    intro k hk_Icc
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
    have hwk : gaussianWidthFinset (T_shell k) ≤ 3 * (2 : ℝ) ^ k := by
      refine (gaussianWidthFinset_le_one_add ⟨0, h0_Tk k⟩ hM_gauss_int hW
        (c := (2 : ℝ) ^ (k + 1)) fun g t ht ↦ ?_).trans ?_
      · rcases Finset.mem_insert.mp ht with rfl | ht'
        · simp only [inner_zero_left]
          linarith [hM_nn g, show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) by positivity]
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht'
          obtain ⟨hiI, _, hbi_hi⟩ := Finset.mem_filter.mp hi
          linarith [Finset.le_sup' (fun j ↦ ⟪a j, g⟫ - b j) hiI]
      · rw [pow_succ]; linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k)]
    have hnorm_k : ∀ t ∈ T_shell k, ‖t‖ ≤ 500 * (2 : ℝ) ^ k / √(k : ℝ) := fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · rw [norm_zero]; positivity
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht'
        obtain ⟨hiI, _, hbi_hi⟩ := Finset.mem_filter.mp hi
        have hint_max : Integrable (fun g ↦ max (⟪a i, g⟫ - b i) 0) (stdGaussian E) :=
          ((integrable_inner_stdGaussian_local (a i)).sub (integrable_const (b i))).sup
            (integrable_const 0)
        have hmax_le : ∫ g, max (⟪a i, g⟫ - b i) 0 ∂stdGaussian E ≤ 1 :=
          (integral_mono hint_max hM_gauss_int fun g ↦
            max_le (Finset.le_sup' (fun j ↦ ⟪a j, g⟫ - b j) hiI) (hM_nn g)).trans hW
        exact norm_le_of_integral_max_inner_sub_le_one hk1 (hb_nn i hiI)
          (hbi_hi.trans_eq (by rw [pow_succ]; ring)) hmax_le
    exact integral_max_shellSup_sub_le hX hk1 (h0_Tk k) hwk hnorm_k
  have hc_nn : 0 ≤ vanHandelUpperConst := vanHandelUpperConst_pos.le
  have hpt_dom : ∀ ω : Ω, I.sup' hI (fun i ↦ ⟪a i, X ω⟫ - vanHandelUpperConst * b i) ≤
      T₀.sup' ⟨0, h0_T₀⟩ (fun t ↦ ⟪t, X ω⟫) +
        ∑ k ∈ Finset.Icc 1 K_max,
          max ((T_shell k).sup' ⟨0, h0_Tk k⟩ (fun t ↦ ⟪t, X ω⟫) -
            vanHandelUpperConst * (2 : ℝ) ^ k) 0 := fun ω ↦ by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K_max,
        max ((T_shell k).sup' ⟨0, h0_Tk k⟩ (fun t ↦ ⟪t, X ω⟫) -
          vanHandelUpperConst * (2 : ℝ) ^ k) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0
    have hZ₀_nn : 0 ≤ T₀.sup' ⟨0, h0_T₀⟩ (fun t ↦ ⟪t, X ω⟫) :=
      (by simp : (0 : ℝ) ≤ ⟪(0 : E), X ω⟫).trans (Finset.le_sup' (fun t ↦ ⟪t, X ω⟫) h0_T₀)
    refine Finset.sup'_le hI _ fun i hi ↦ ?_
    by_cases hle2 : b i ≤ 2
    · have h1 : ⟪a i, X ω⟫ ≤ T₀.sup' ⟨0, h0_T₀⟩ (fun t ↦ ⟪t, X ω⟫) :=
        Finset.le_sup' (fun t ↦ ⟪t, X ω⟫)
          (Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨hi, hle2⟩))
      linarith [mul_nonneg hc_nn (hb_nn i hi)]
    · obtain ⟨k, hk_Icc, hk_lt, hk_le⟩ := exists_dyadic_shell hI hi (not_le.mp hle2)
      have hai_Tk : a i ∈ T_shell k := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨hi, hk_lt, hk_le⟩))
      have h1 : ⟪a i, X ω⟫ ≤ (T_shell k).sup' ⟨0, h0_Tk k⟩ (fun t ↦ ⟪t, X ω⟫) :=
        Finset.le_sup' (fun t ↦ ⟪t, X ω⟫) hai_Tk
      have h2 : vanHandelUpperConst * (2 : ℝ) ^ k ≤ vanHandelUpperConst * b i :=
        mul_le_mul_of_nonneg_left hk_lt.le hc_nn
      have hterm_le : ⟪a i, X ω⟫ - vanHandelUpperConst * b i ≤
          max ((T_shell k).sup' ⟨0, h0_Tk k⟩ (fun t ↦ ⟪t, X ω⟫) -
            vanHandelUpperConst * (2 : ℝ) ^ k) 0 :=
        (by linarith : _ ≤ (T_shell k).sup' ⟨0, h0_Tk k⟩ (fun t ↦ ⟪t, X ω⟫) -
          vanHandelUpperConst * (2 : ℝ) ^ k).trans (le_max_left _ 0)
      have hsingle := Finset.single_le_sum
        (f := fun m ↦ max ((T_shell m).sup' ⟨0, h0_Tk m⟩ (fun t ↦ ⟪t, X ω⟫) -
          vanHandelUpperConst * (2 : ℝ) ^ m) 0)
        (fun _ _ ↦ le_max_right _ 0) hk_Icc
      linarith
  have hlhs_int : Integrable
      (fun ω ↦ I.sup' hI (fun i ↦ ⟪a i, X ω⟫ - vanHandelUpperConst * b i)) P :=
    integrable_finset_sup' hI fun i _ ↦
      (isSubgaussianVec_iff.mp hX (a i)).integrable.sub (integrable_const _)
  have hZ₀_int : Integrable (fun ω ↦ T₀.sup' ⟨0, h0_T₀⟩ (fun t ↦ ⟪t, X ω⟫)) P :=
    integrable_finset_sup' ⟨0, h0_T₀⟩ fun t _ ↦ (isSubgaussianVec_iff.mp hX t).integrable
  have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K_max,
      max ((T_shell k).sup' ⟨0, h0_Tk k⟩ (fun t ↦ ⟪t, X ω⟫) -
        vanHandelUpperConst * (2 : ℝ) ^ k) 0) P :=
    integrable_finsetSum _ fun k hk ↦ (hshell_bound k hk).1
  have hrhs_int : Integrable (fun ω ↦ T₀.sup' ⟨0, h0_T₀⟩ (fun t ↦ ⟪t, X ω⟫) +
      ∑ k ∈ Finset.Icc 1 K_max,
        max ((T_shell k).sup' ⟨0, h0_Tk k⟩ (fun t ↦ ⟪t, X ω⟫) -
          vanHandelUpperConst * (2 : ℝ) ^ k) 0) P := Integrable.add hZ₀_int hsum_int
  have hsum_geo := sum_Icc_eight_thousand_div_eight_pow_le K_max
  calc ∫ ω, I.sup' hI (fun i ↦ ⟪a i, X ω⟫ - vanHandelUpperConst * b i) ∂P
      ≤ ∫ ω, (T₀.sup' ⟨0, h0_T₀⟩ (fun t ↦ ⟪t, X ω⟫) +
          ∑ k ∈ Finset.Icc 1 K_max,
            max ((T_shell k).sup' ⟨0, h0_Tk k⟩ (fun t ↦ ⟪t, X ω⟫) -
              vanHandelUpperConst * (2 : ℝ) ^ k) 0) ∂P := integral_mono hlhs_int hrhs_int hpt_dom
    _ = (∫ ω, T₀.sup' ⟨0, h0_T₀⟩ (fun t ↦ ⟪t, X ω⟫) ∂P) +
          ∑ k ∈ Finset.Icc 1 K_max,
            ∫ ω, max ((T_shell k).sup' ⟨0, h0_Tk k⟩ (fun t ↦ ⟪t, X ω⟫) -
              vanHandelUpperConst * (2 : ℝ) ^ k) 0 ∂P := by
        rw [integral_add hZ₀_int hsum_int,
          integral_finsetSum _ fun k hk ↦ (hshell_bound k hk).1]
    _ ≤ 18 * ferniqueTalagrandUpperConst +
          ∑ k ∈ Finset.Icc 1 K_max, (8000 : ℝ) * (1 / 8 : ℝ) ^ k :=
        add_le_add hZ₀_le (Finset.sum_le_sum fun k hk ↦ (hshell_bound k hk).2)
    _ ≤ vanHandelUpperConst := by rw [vanHandelUpperConst_def]; linarith

private lemma sup'_const_mul_of_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {c : ℝ} (hc : 0 < c) (f : ι → ℝ) :
    s.sup' hs (fun i ↦ c * f i) = c * s.sup' hs f := by
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc.le) ?_
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs f
  exact heq ▸ Finset.le_sup' (fun j ↦ c * f j) hi

private lemma integral_sup'_inner_sub_const_mul_le {ι : Type*}
    (hX : IsSubgaussianVec X 1 P) {I : Finset ι} (hI : I.Nonempty) {i₀ : ι} (hi₀ : i₀ ∈ I)
    {a : ι → E} {b : ι → ℝ} (ha₀ : a i₀ = 0) (hb₀ : b i₀ = 0) (hb_nn : ∀ i ∈ I, 0 ≤ b i) :
    ∫ ω, I.sup' hI (fun i ↦ ⟪a i, X ω⟫ - vanHandelUpperConst * b i) ∂P ≤
      vanHandelUpperConst * ∫ g, I.sup' hI (fun i ↦ ⟪a i, g⟫ - b i) ∂stdGaussian E := by
  set W : ℝ := ∫ g, I.sup' hI (fun i ↦ ⟪a i, g⟫ - b i) ∂stdGaussian E
  have hM_nn : ∀ g : E, 0 ≤ I.sup' hI (fun i ↦ ⟪a i, g⟫ - b i) := fun g ↦
    (by simp [ha₀, hb₀] : (0 : ℝ) ≤ ⟪a i₀, g⟫ - b i₀).trans
      (Finset.le_sup' (fun i ↦ ⟪a i, g⟫ - b i) hi₀)
  have hM_gauss_int : Integrable (fun g ↦ I.sup' hI (fun i ↦ ⟪a i, g⟫ - b i)) (stdGaussian E) :=
    integrable_finset_sup' hI fun i _ ↦
      (integrable_inner_stdGaussian_local (a i)).sub (integrable_const (b i))
  rcases eq_or_lt_of_le (integral_nonneg hM_nn : 0 ≤ W) with hW0 | hW_pos
  · have ha_zero : ∀ i ∈ I, a i = 0 := fun i hi ↦ by
      have hint_max : Integrable (fun g ↦ max (⟪a i, g⟫ - b i) 0) (stdGaussian E) :=
        ((integrable_inner_stdGaussian_local (a i)).sub (integrable_const (b i))).sup
          (integrable_const 0)
      have hle_W : ∫ g, max (⟪a i, g⟫ - b i) 0 ∂stdGaussian E ≤ W :=
        integral_mono hint_max hM_gauss_int fun g ↦
          max_le (Finset.le_sup' (fun j ↦ ⟪a j, g⟫ - b j) hi) (hM_nn g)
      exact eq_zero_of_integral_max_inner_sub_nonpos (hb_nn i hi) (hle_W.trans_eq hW0.symm)
    have hpt_zero : ∀ ω : Ω, I.sup' hI (fun i ↦ ⟪a i, X ω⟫ - vanHandelUpperConst * b i) = 0 :=
      fun ω ↦ le_antisymm
        (Finset.sup'_le hI _ fun i hi ↦ by
          rw [ha_zero i hi, inner_zero_left, zero_sub, neg_nonpos]
          exact mul_nonneg vanHandelUpperConst_pos.le (hb_nn i hi))
        ((by simp [ha₀, hb₀] : (0 : ℝ) ≤ ⟪a i₀, X ω⟫ - vanHandelUpperConst * b i₀).trans
          (Finset.le_sup' (fun i ↦ ⟪a i, X ω⟫ - vanHandelUpperConst * b i) hi₀))
    simp only [hpt_zero, integral_zero]
    dsimp only [W]
    rw [← hW0, mul_zero]
  · let a' : ι → E := fun i ↦ W⁻¹ • a i
    let b' : ι → ℝ := fun i ↦ W⁻¹ * b i
    have hW' : ∫ g, I.sup' hI (fun i ↦ ⟪a' i, g⟫ - b' i) ∂stdGaussian E ≤ 1 := by
      have hpt : ∀ g : E, I.sup' hI (fun i ↦ ⟪a' i, g⟫ - b' i) =
          W⁻¹ * I.sup' hI (fun i ↦ ⟪a i, g⟫ - b i) := fun g ↦ by
        rw [← sup'_const_mul_of_pos hI (inv_pos.mpr hW_pos)]
        exact Finset.sup'_congr hI rfl fun i _ ↦ by dsimp [a', b']; rw [real_inner_smul_left]; ring
      simp_rw [hpt]; rw [integral_const_mul, inv_mul_cancel₀ hW_pos.ne']
    have hres := integral_sup'_inner_sub_const_mul_le_of_le_one (a := a') (b := b') hX hI hi₀
      (by change W⁻¹ • a i₀ = 0; rw [ha₀, smul_zero])
      (by change W⁻¹ * b i₀ = 0; rw [hb₀, mul_zero])
      (fun i hi ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hb_nn i hi)) hW'
    have hlhs_eq : ∀ ω : Ω,
        I.sup' hI (fun i ↦ ⟪a' i, X ω⟫ - vanHandelUpperConst * b' i) =
          W⁻¹ * I.sup' hI (fun i ↦ ⟪a i, X ω⟫ - vanHandelUpperConst * b i) := fun ω ↦ by
      rw [← sup'_const_mul_of_pos hI (inv_pos.mpr hW_pos)]
      exact Finset.sup'_congr hI rfl fun i _ ↦ by dsimp [a', b']; rw [real_inner_smul_left]; ring
    simp_rw [hlhs_eq] at hres
    rwa [integral_const_mul, inv_mul_le_iff₀ hW_pos, mul_comm W] at hres

private lemma integral_sup'_inner_sub_le_smul_stdGaussian {ι : Type*}
    (hX : IsSubgaussianVec X 1 P) {I : Finset ι} (hI : I.Nonempty) {i₀ : ι} (hi₀ : i₀ ∈ I)
    {a : ι → E} {b : ι → ℝ} (ha₀ : a i₀ = 0) (hb₀ : b i₀ = 0) (hb_nn : ∀ i ∈ I, 0 ≤ b i) :
    ∫ ω, I.sup' hI (fun i ↦ ⟪a i, X ω⟫ - b i) ∂P ≤
      ∫ g, I.sup' hI (fun i ↦ ⟪a i, vanHandelUpperConst • g⟫ - b i) ∂stdGaussian E := by
  have hc_pos : 0 < vanHandelUpperConst := vanHandelUpperConst_pos
  let b' : ι → ℝ := fun i ↦ b i / vanHandelUpperConst
  have hpeel := integral_sup'_inner_sub_const_mul_le (a := a) (b := b') hX hI hi₀ ha₀
    (by change b i₀ / vanHandelUpperConst = 0; rw [hb₀, zero_div])
    (fun i hi ↦ div_nonneg (hb_nn i hi) hc_pos.le)
  have hlhs : ∀ ω : Ω, I.sup' hI (fun i ↦ ⟪a i, X ω⟫ - vanHandelUpperConst * b' i) =
      I.sup' hI (fun i ↦ ⟪a i, X ω⟫ - b i) := fun ω ↦
    Finset.sup'_congr hI rfl fun i _ ↦ by dsimp [b']; rw [mul_div_cancel₀ _ hc_pos.ne']
  have hrhs : ∀ g : E, vanHandelUpperConst * I.sup' hI (fun i ↦ ⟪a i, g⟫ - b' i) =
      I.sup' hI (fun i ↦ ⟪a i, vanHandelUpperConst • g⟫ - b i) := fun g ↦ by
    rw [← sup'_const_mul_of_pos hI hc_pos]
    exact Finset.sup'_congr hI rfl fun i _ ↦ by
      dsimp [b']; rw [real_inner_smul_right, mul_sub, mul_div_cancel₀ _ hc_pos.ne']
  simp_rw [hlhs] at hpeel
  rw [← integral_const_mul] at hpeel
  simp_rw [hrhs] at hpeel
  exact hpeel

end ProcessHelpers

end DyadicDriftPeeling

/-! ### 3. Dimension-free sub-Gaussian convex-order comparison -/

section DimensionFreeConvexOrder

private lemma integral_finset_sup'_affine_le_smul_stdGaussian
    {ι Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : IsSubgaussianVec X 1 P) (s : Finset ι) (hs : s.Nonempty)
    (U : ι → ℝ) (L : ι → E →L[ℝ] ℝ) :
    ∫ ω, s.sup' hs (fun i ↦ U i + L i (X ω)) ∂P ≤
      ∫ g, s.sup' hs (fun i ↦ U i + L i (vanHandelUpperConst • g)) ∂stdGaussian E := by
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs U
  let toVec := (InnerProductSpace.toDual ℝ E).symm
  let a : ι → E := fun i ↦ toVec (L i - L i₀)
  let b : ι → ℝ := fun i ↦ U i₀ - U i
  have ha_inner : ∀ (i : ι) (x : E), ⟪a i, x⟫ = L i x - L i₀ x := fun i x ↦ by
    simpa [a, toVec] using InnerProductSpace.toDual_symm_apply (x := x) (y := L i - L i₀)
  have ha₀ : a i₀ = 0 := by simp [a]
  have hb₀ : b i₀ = 0 := by simp [b]
  have hb_nn : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦ sub_nonneg.mpr (hi₀_eq ▸ Finset.le_sup' U hi)
  have hdecomp : ∀ x : E, s.sup' hs (fun i ↦ U i + L i x) =
      s.sup' hs (fun i ↦ ⟪a i, x⟫ - b i) + (U i₀ + L i₀ x) := fun x ↦ by
    refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ ?_) ?_
    · have hle : ⟪a i, x⟫ - b i ≤ s.sup' hs (fun j ↦ ⟪a j, x⟫ - b j) :=
        Finset.le_sup' (fun j ↦ ⟪a j, x⟫ - b j) hi
      rw [ha_inner i x] at hle; dsimp [b] at hle; linarith
    · obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' hs (fun k ↦ ⟪a k, x⟫ - b k)
      rw [hj_eq, ha_inner j x]
      have hle : U j + L j x ≤ s.sup' hs (fun k ↦ U k + L k x) :=
        Finset.le_sup' (fun k ↦ U k + L k x) hj
      dsimp [b]; linarith
  let v₀ : E := toVec (L i₀)
  have hv₀_inner : ∀ x : E, L i₀ x = ⟪v₀, x⟫ := fun x ↦
    (InnerProductSpace.toDual_symm_apply (x := x) (y := L i₀)).symm
  have hL₀_X_int : Integrable (fun ω ↦ L i₀ (X ω)) P := by
    simp_rw [hv₀_inner]; exact (isSubgaussianVec_iff.mp hX v₀).integrable
  have hL₀_X_zero : ∫ ω, L i₀ (X ω) ∂P = 0 := by
    simp_rw [hv₀_inner]; exact (isSubgaussianVec_iff.mp hX v₀).integral_eq_zero
  have haff_X_int : Integrable (fun ω ↦ U i₀ + L i₀ (X ω)) P :=
    Integrable.add (integrable_const (U i₀)) hL₀_X_int
  have hsup_X_int : Integrable (fun ω ↦ s.sup' hs (fun i ↦ ⟪a i, X ω⟫ - b i)) P :=
    integrable_finset_sup' hs fun i _ ↦
      (isSubgaussianVec_iff.mp hX (a i)).integrable.sub (integrable_const (b i))
  have hL₀_G_int : Integrable (fun g ↦ L i₀ (vanHandelUpperConst • g)) (stdGaussian E) := by
    simp_rw [map_smul]
    exact (L i₀).integrable_comp IsGaussian.integrable_id |>.const_mul vanHandelUpperConst
  have hL₀_G_zero : ∫ g, L i₀ (vanHandelUpperConst • g) ∂stdGaussian E = 0 := by
    simp_rw [map_smul, smul_eq_mul]
    rw [integral_const_mul, integral_strongDual_stdGaussian (L i₀), mul_zero]
  have haff_G_int : Integrable (fun g ↦ U i₀ + L i₀ (vanHandelUpperConst • g)) (stdGaussian E) :=
    Integrable.add (integrable_const (U i₀)) hL₀_G_int
  have hsup_G_int : Integrable
      (fun g ↦ s.sup' hs (fun i ↦ ⟪a i, vanHandelUpperConst • g⟫ - b i)) (stdGaussian E) :=
    integrable_finset_sup' hs fun i _ ↦ by
      simp_rw [real_inner_smul_right]
      exact ((integrable_inner_stdGaussian_local (a i)).const_mul vanHandelUpperConst).sub
        (integrable_const (b i))
  simp_rw [hdecomp]
  rw [integral_add hsup_X_int haff_X_int, integral_add hsup_G_int haff_G_int,
    integral_add (integrable_const (U i₀)) hL₀_X_int, hL₀_X_zero,
    integral_add (integrable_const (U i₀)) hL₀_G_int, hL₀_G_zero,
    integral_const, probReal_univ, integral_const, probReal_univ, one_smul, add_zero]
  gcongr
  exact integral_sup'_inner_sub_le_smul_stdGaussian hX hs hi₀ ha₀ hb₀ hb_nn

/-- Every $1$-sub-Gaussian Borel probability measure `μ` on `EuclideanSpace ℝ (Fin d)` is dominated
in convex order by the `vanHandelUpperConst`-scaled standard multivariate Gaussian measure. -/
theorem isConvexOrderLe_vanHandelUpperConst_smul_multivariateGaussian {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : IsSubgaussianVec id 1 μ) :
    IsConvexOrderLe μ
      ((multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map
        (fun x ↦ vanHandelUpperConst • x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : ℝ := vanHandelUpperConst
  let γ : Measure E := multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  let ν : Measure E := γ.map (fun x ↦ c • x)
  have hγ_std : γ = stdGaussian E := multivariateGaussian_zero_one
  have hsmul_meas : Measurable (fun x : E ↦ c • x) := (continuous_const_smul c).measurable
  have hid_μ : Integrable id μ := IsSubgaussianVec.integrable_euclideanSpace hμ
  have hid_ν : Integrable id ν :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hsmul_meas.aemeasurable).mpr
      ((c • ContinuousLinearMap.id ℝ E).integrable_comp IsGaussian.integrable_id)
  rw [isConvexOrderLe_iff]
  refine ⟨hid_μ, hid_ν, fun f hf hfμ hfν ↦ ?_⟩
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  obtain ⟨L, U, hle, hsup⟩ := hf.real_univ_sSup_of_nat_affine_eq hfc.lowerSemicontinuous
  let g : ℕ → E → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ U i + L i x)
  have hg_lip : ∀ N, LipschitzWith
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖L i‖₊) (g N) :=
    fun _ ↦ lipschitzWith_finset_sup'_affine _ _ U L
  have hg_int_μ : ∀ N, Integrable (g N) μ := fun _ ↦ integrable_finset_sup'_affine hid_μ _ _ U L
  have hg_int_ν : ∀ N, Integrable (g N) ν := fun _ ↦ integrable_finset_sup'_affine hid_ν _ _ U L
  have hg_mono : Monotone g := fun M N hMN x ↦
    Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hMN 1))
      Finset.nonempty_range_add_one
  have hg_le : ∀ N x, g N x ≤ f x := fun N x ↦
    (Finset.sup'_le_iff Finset.nonempty_range_add_one (fun i ↦ U i + L i x)).mpr fun i _ ↦ by
      have hix : L i x + U i ≤ f x := hle i x; linarith
  have hg_dom_N : ∀ N, ∫ x, g N x ∂μ ≤ ∫ y, f y ∂ν := fun N ↦ by
    have hmap_g : ∫ y, g N y ∂ν = ∫ z, g N (c • z) ∂stdGaussian E := by
      dsimp only [ν]
      rw [integral_map hsmul_meas.aemeasurable (hg_lip N).continuous.aestronglyMeasurable, hγ_std]
    exact ((integral_finset_sup'_affine_le_smul_stdGaussian hμ
      (Finset.range (N + 1)) Finset.nonempty_range_add_one U L).trans_eq hmap_g.symm).trans
      (integral_mono (hg_int_ν N) hfν (hg_le N))
  have h0_le_f : ∀ x, 0 ≤ f x - g 0 x := fun x ↦ sub_nonneg.mpr (hg_le 0 x)
  have h0_le_g : ∀ N x, 0 ≤ g N x - g 0 x := fun N x ↦ sub_nonneg.mpr (hg_mono (Nat.zero_le N) x)
  have hg_tendsto : ∀ x, Tendsto (fun N ↦ g N x - g 0 x) atTop (𝓝 (f x - g 0 x)) := fun x ↦ by
    refine (tendsto_atTop_isLUB (fun M N hMN ↦ hg_mono hMN x) ⟨?_, fun b hb ↦ ?_⟩).sub_const _
    · rintro _ ⟨N, rfl⟩; exact hg_le N x
    · have hx : (⨆ i, U i + L i x) = f x := by
        simpa only [iSup_apply, Pi.add_apply, Function.const_apply, add_comm (U _)] using
          congrFun hsup x
      rw [← hx]
      exact ciSup_le fun i ↦
        (Finset.le_sup' (fun j ↦ U j + L j x) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
          (hb (Set.mem_range_self i))
  have hiSup_eq : ∀ x, (⨆ N, ENNReal.ofReal (g N x - g 0 x)) = ENNReal.ofReal (f x - g 0 x) :=
    fun x ↦ tendsto_nhds_unique (tendsto_atTop_iSup fun M N hMN ↦
      ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_mono hMN x) _))
      ((ENNReal.continuous_ofReal.tendsto _).comp (hg_tendsto x))
  have hmeas_N : ∀ N, Measurable (fun x ↦ ENNReal.ofReal (g N x - g 0 x)) := fun N ↦
    ((hg_lip N).continuous.sub (hg_lip 0).continuous).measurable.ennreal_ofReal
  let B : ℝ := (∫ y, f y ∂ν) - ∫ x, g 0 x ∂μ
  have hB_nn : 0 ≤ B := sub_nonneg.mpr (hg_dom_N 0)
  have hbound_N : ∀ N, ∫⁻ x, ENNReal.ofReal (g N x - g 0 x) ∂μ ≤ ENNReal.ofReal B := fun N ↦ by
    have hdiff_N : Integrable (fun x ↦ g N x - g 0 x) μ := Integrable.sub (hg_int_μ N) (hg_int_μ 0)
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_N (ae_of_all μ (h0_le_g N)),
      integral_sub (hg_int_μ N) (hg_int_μ 0)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_dom_N N) _)
  have hlint_le : ∫⁻ x, ENNReal.ofReal (f x - g 0 x) ∂μ ≤ ENNReal.ofReal B := by
    simp_rw [← hiSup_eq]
    rw [lintegral_iSup hmeas_N
      (fun M N hMN x ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_mono hMN x) _))]
    exact iSup_le hbound_N
  have hdiff_f : Integrable (fun x ↦ f x - g 0 x) μ := Integrable.sub hfμ (hg_int_μ 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hdiff_f (ae_of_all μ h0_le_f)] at hlint_le
  have hint_sub_le : ∫ x, (f x - g 0 x) ∂μ ≤ B := (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hlint_le
  rw [integral_sub hfμ (hg_int_μ 0)] at hint_sub_le
  dsimp [B] at hint_sub_le; linarith

/-- The universal constant `vanHandelUpperConst` belongs to `subgaussianComparisonSet d` for every
dimension `d : ℕ`. -/
theorem vanHandelUpperConst_mem_subgaussianComparisonSet (d : ℕ) :
    vanHandelUpperConst ∈ subgaussianComparisonSet d :=
  mem_subgaussianComparisonSet_iff.mpr
    ⟨vanHandelUpperConst_pos, fun _ _ hμ ↦
      isConvexOrderLe_vanHandelUpperConst_smul_multivariateGaussian hμ⟩

private lemma isRVConvexOrderLe_const_smul {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {Q : Measure Ω'} {X : Ω → E} {Y : Ω' → E}
    (a : ℝ) (h : IsRVConvexOrderLe X P Y Q) :
    IsRVConvexOrderLe (fun ω ↦ a • X ω) P (fun ω' ↦ a • Y ω') Q := by
  let T : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hTX : (fun ω ↦ a • X ω) = T ∘ X := rfl
  have hTY : (fun ω' ↦ a • Y ω') = T ∘ Y := rfl
  rw [isRVConvexOrderLe_iff, hTX, hTY]
  exact ⟨T.integrable_comp h.integrable_left, T.integrable_comp h.integrable_right,
    fun f hf hfX hfY ↦ h.integral_le (hf.comp_linearMap T.toLinearMap) hfX hfY⟩

/-- Universe-polymorphic random-variable sub-Gaussian convex-order domination (MGF sense): every
$1$-sub-Gaussian random vector `X` in `EuclideanSpace ℝ (Fin d)` on a probability space is
dominated in convex order by `vanHandelUpperConst • G` for any standard Gaussian vector `G`. -/
theorem isRVConvexOrderLe_vanHandelUpperConst_smul_of_isSubgaussianVec.{u, v}
    {d : ℕ} {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {G : Ω' → EuclideanSpace ℝ (Fin d)}
    (hX : IsSubgaussianVec X 1 P)
    (hG : HasLaw G (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) Q) :
    IsRVConvexOrderLe X P (fun ω' ↦ vanHandelUpperConst • G ω') Q :=
  (mem_subgaussianComparisonSet_iff_forall_rv.{u, v}.mp
    (vanHandelUpperConst_mem_subgaussianComparisonSet d)).2 P Q X G hX hG

/-- Universe-polymorphic random-variable sub-Gaussian convex-order domination (tail sense): every
tail-sense $1$-sub-Gaussian random vector `X` in `EuclideanSpace ℝ (Fin d)` on a probability space
is dominated in convex order by `(6 * vanHandelUpperConst) • G` for any standard Gaussian vector
`G`. -/
theorem isRVConvexOrderLe_six_mul_vanHandelUpperConst_smul_of_isTailSubgaussianVec.{u, v}
    {d : ℕ} {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {G : Ω' → EuclideanSpace ℝ (Fin d)}
    (hX : IsTailSubgaussianVec X P)
    (hG : HasLaw G (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) Q) :
    IsRVConvexOrderLe X P (fun ω' ↦ (6 * vanHandelUpperConst) • G ω') Q := by
  have h16 := isRVConvexOrderLe_vanHandelUpperConst_smul_of_isSubgaussianVec
    hX.isSubgaussianVec_one_div_six_smul hG
  have h6 := isRVConvexOrderLe_const_smul (6 : ℝ) h16
  simpa only [smul_smul, show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, one_smul] using h6

/-- Dimension-free sub-Gaussian convex-order comparison theorem: there exists a strictly positive
universal constant `c` such that across all dimensions `d : ℕ` and probability spaces, every
centered $1$-sub-Gaussian random vector `X` in `EuclideanSpace ℝ (Fin d)` (in either the tail sense
or the MGF sense) is dominated in convex order by `c • G` for any standard Gaussian vector `G`. -/
theorem exists_pos_universal_subgaussian_convexOrder_const.{u, v} :
    ∃ c > (0 : ℝ), ∀ (d : ℕ) {Ω : Type u} {Ω' : Type v}
      [MeasurableSpace Ω] [MeasurableSpace Ω']
      (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω')
      (X : Ω → EuclideanSpace ℝ (Fin d)) (G : Ω' → EuclideanSpace ℝ (Fin d)),
      HasLaw G (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) Q →
      (IsTailSubgaussianVec X P → IsRVConvexOrderLe X P (fun ω' ↦ c • G ω') Q) ∧
        (IsSubgaussianVec X 1 P → IsRVConvexOrderLe X P (fun ω' ↦ c • G ω') Q) := by
  refine ⟨6 * vanHandelUpperConst, mul_pos (by norm_num) vanHandelUpperConst_pos,
    fun d Ω Ω' _ _ P _ Q X G hG ↦ ⟨fun hX ↦
      isRVConvexOrderLe_six_mul_vanHandelUpperConst_smul_of_isTailSubgaussianVec hX hG,
      fun hX ↦ isRVConvexOrderLe_six_mul_vanHandelUpperConst_smul_of_isTailSubgaussianVec
        (IsSubgaussianVec.isTailSubgaussianVec hX) hG⟩⟩

end DimensionFreeConvexOrder

/-! ### 4. Uniform upper bound and large-dimension limit of `cmgfDim` -/

section LargeDimLimit

/-- Dimension-free uniform upper bound `cmgfDim d ≤ vanHandelUpperConst` for every `d : ℕ`. -/
theorem cmgfDim_le_vanHandelUpperConst (d : ℕ) : cmgfDim d ≤ vanHandelUpperConst := by
  rw [cmgfDim_def]
  exact csInf_le (bddBelow_subgaussianComparisonSet d)
    (vanHandelUpperConst_mem_subgaussianComparisonSet d)

/-- The range of `cmgfDim` across all dimensions `d : ℕ` is bounded above in `ℝ`. -/
theorem bddAbove_range_cmgfDim : BddAbove (Set.range cmgfDim) :=
  ⟨vanHandelUpperConst, by rintro _ ⟨d, rfl⟩; exact cmgfDim_le_vanHandelUpperConst d⟩

/-- Finite high-dimensional limit `cmgfLim = ⨆ d : ℕ, cmgfDim d` of the monotone bounded sequence
`cmgfDim`. -/
noncomputable def cmgfLim : ℝ := ⨆ d : ℕ, cmgfDim d

lemma cmgfLim_def : cmgfLim = ⨆ d : ℕ, cmgfDim d := by rfl

/-- `cmgfLim` is the least upper bound of `Set.range cmgfDim`. -/
theorem isLUB_range_cmgfDim : IsLUB (Set.range cmgfDim) cmgfLim :=
  cmgfLim_def ▸ isLUB_ciSup bddAbove_range_cmgfDim

/-- For every dimension `d : ℕ`, `cmgfDim d ≤ cmgfLim`. -/
theorem cmgfDim_le_cmgfLim (d : ℕ) : cmgfDim d ≤ cmgfLim := by
  rw [cmgfLim_def]
  exact le_ciSup bddAbove_range_cmgfDim d

/-- Explicit finite upper bound `cmgfLim ≤ vanHandelUpperConst`. -/
theorem cmgfLim_le_vanHandelUpperConst : cmgfLim ≤ vanHandelUpperConst := by
  rw [cmgfLim_def]
  exact ciSup_le cmgfDim_le_vanHandelUpperConst

/-- As `d → ∞`, `cmgfDim d` converges to the finite limit `cmgfLim`. -/
theorem tendsto_cmgfDim_atTop : Tendsto cmgfDim atTop (𝓝 cmgfLim) := by
  rw [cmgfLim_def]
  exact tendsto_atTop_ciSup cmgfDim_monotone bddAbove_range_cmgfDim

/-- For every `d ≥ 2`, the regular-simplex lower bound satisfies `simplexLowerBound d ≤ cmgfLim`. -/
theorem simplexLowerBound_le_cmgfLim {d : ℕ} (hd : 2 ≤ d) :
    simplexLowerBound d ≤ cmgfLim :=
  (simplexLowerBound_le_cmgfDim hd).trans (cmgfDim_le_cmgfLim d)

/-- Explicit numerical lower bound `(8 / 9) * √(π * log 2) ≤ cmgfLim` from dimension `d = 2`. -/
theorem simplexLowerBound_two_le_cmgfLim :
    (8 / 9 : ℝ) * √(Real.pi * Real.log 2) ≤ cmgfLim :=
  eight_div_nine_mul_sqrt_pi_mul_log_two_le_cmgfDim_two.trans (cmgfDim_le_cmgfLim 2)

/-- Strict separation `cmgf < cmgfLim` between the one-dimensional comparison constant and the
high-dimensional limit. -/
theorem cmgf_lt_cmgfLim : cmgf < cmgfLim :=
  (cmgf_lt_cmgfDim_of_two_le (d := 2) le_rfl).trans_le (cmgfDim_le_cmgfLim 2)

/-- Strict lower bound `1 < cmgfLim`. -/
theorem one_lt_cmgfLim : 1 < cmgfLim :=
  one_lt_cmgf.trans cmgf_lt_cmgfLim

end LargeDimLimit

end Papers.arxiv_2604_26819
