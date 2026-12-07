module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_27326.CrystalFloquet
public import Papers.arxiv_2608_27326.TransferOperators

import PaperLib.Analysis.Fourier.OscillatoryDerivativeBound
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Fixed-Lacunarity $L^2$-Dolgopyat Estimate and Non-Analytic Dispersion

Formalization of Section 2.2 (`CCrystals.tex`, Lemmas 2.3–2.4, Theorem 2.2) and the non-analytic
branch of Theorem 1.2(1) of Leclerc–Sabri–Sahlsten, under standard Lean axioms, including the
counterexample (`counterexample_fixed_tree_lemma_literal_const`) and repaired Tree Lemma.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2608_27326

/-! ### 1. Normalized `k`-th derivative word sums and self-similarity -/

/-- Normalized `k`-th derivative sum along a base-`lam` word `a`. -/
@[nolint defsWithUnderscore]
def fixedWordSum (φ : ℝ → ℝ) (μ : ℝ) (lam k : ℕ) {n : ℕ} (a : Fin n → Fin lam) (θ : ℝ) : ℝ :=
  ∑ j : Fin n, iteratedDeriv k φ (wordBranch lam (wordPrefix a (j.1 + 1) (by omega)) θ) /
    (μ * (lam : ℝ) ^ k) ^ (j.1 + 1)

/-- Function-level unfolding of `fixedWordSum`. -/
theorem fixedWordSum_def (φ : ℝ → ℝ) (μ : ℝ) (lam k : ℕ) {n : ℕ} (a : Fin n → Fin lam) :
    fixedWordSum φ μ lam k a = fun θ ↦ ∑ j : Fin n, iteratedDeriv k φ
      (wordBranch lam (wordPrefix a (j.1 + 1) (by omega)) θ) /
        (μ * (lam : ℝ) ^ k) ^ (j.1 + 1) := by funext θ; rw [fixedWordSum]

/-- Pointwise unfolding of `fixedWordSum`. -/
@[simp] theorem fixedWordSum_apply (φ : ℝ → ℝ) (μ : ℝ) (lam k : ℕ) {n : ℕ}
    (a : Fin n → Fin lam) (θ : ℝ) : fixedWordSum φ μ lam k a θ = ∑ j : Fin n, iteratedDeriv k φ
      (wordBranch lam (wordPrefix a (j.1 + 1) (by omega)) θ) /
        (μ * (lam : ℝ) ^ k) ^ (j.1 + 1) := by rw [fixedWordSum]

/-- Empty-word normalization `fixedWordSum φ μ lam k a θ = 0`. -/
theorem fixedWordSum_zero (φ : ℝ → ℝ) (μ : ℝ) (lam k : ℕ)
    (a : Fin 0 → Fin lam) (θ : ℝ) : fixedWordSum φ μ lam k a θ = 0 := by simp

/-- Exact link between `iteratedDeriv k (wordBirkhoffPhase ...)` and `fixedWordSum`. -/
theorem inv_mul_iteratedDeriv_wordBirkhoffPhase_eq_fixedWordSum (φ : ℝ → ℝ) (μ : ℝ)
    (hμ : μ ≠ 0) (lam : ℕ) (t : ℝ) (ht : t ≠ 0) (m : ℤ) {n k : ℕ} (hk : 2 ≤ k)
    (hφ : ContDiff ℝ k φ) (a : Fin n → Fin lam) (θ : ℝ) :
    (t * μ ^ n)⁻¹ *
        iteratedDeriv k (wordBirkhoffPhase lam (weierstrassPhaseSeq φ μ lam t m) a) θ =
      fixedWordSum φ μ lam k a θ := by
  rw [iteratedDeriv_wordBirkhoffPhase_weierstrass φ μ hμ lam t m hk hφ a θ, fixedWordSum_apply,
    inv_mul_cancel_left₀ (mul_ne_zero ht (pow_ne_zero n hμ))]

/-- Self-similarity of `fixedWordSum` under word concatenation `Fin.append u v`. -/
theorem fixedWordSum_append (φ : ℝ → ℝ) (μ : ℝ) {lam k N m : ℕ} (hlam : 1 ≤ lam)
    (u : Fin N → Fin lam) (v : Fin m → Fin lam) (θ : ℝ) :
    fixedWordSum φ μ lam k (Fin.append u v) θ = fixedWordSum φ μ lam k u θ +
      fixedWordSum φ μ lam k v (wordBranch lam u θ) / (μ * (lam : ℝ) ^ k) ^ N := by
  simp only [fixedWordSum_apply]; rw [Fin.sum_univ_add, Finset.sum_div]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [show wordPrefix (Fin.append u v) ((Fin.castAdd m j).1 + 1) (by omega) =
        wordPrefix u (j.1 + 1) (by omega) from by
      ext ⟨i, hi⟩; simp only [wordPrefix_apply, Fin.val_castAdd] at hi ⊢
      exact congrArg Fin.val (Fin.append_left u v ⟨i, by omega⟩)]; rfl
  · simp only [Fin.val_natAdd]; have hlen : N + j.1 + 1 = N + (j.1 + 1) := by omega
    rw [show wordBranch lam (wordPrefix (Fin.append u v) (N + j.1 + 1) (by omega)) θ =
        wordBranch lam (wordPrefix v (j.1 + 1) (by omega)) (wordBranch lam u θ) from by
      rw [← wordBranch_append lam hlam u _ θ, wordBranch_apply, wordBranch_apply]
      refine congrArg₂ (· / ·) (congrArg (· + θ)
        (Fintype.sum_equiv (finCongr hlen) _ _ fun ⟨i, hi⟩ ↦ ?_)) (by rw [hlen])
      simp only [finCongr_apply, Fin.val_cast, wordPrefix_apply]; congr 3
      by_cases hiN : i < N
      · exact (Fin.append_left u v ⟨i, hiN⟩).trans (Fin.append_left u _ ⟨i, hiN⟩).symm
      · rw [show (⟨i, by omega⟩ : Fin (N + m)) = Fin.natAdd N ⟨i - N, by omega⟩ from
          Fin.ext (by simp; omega), show Fin.cast hlen ⟨i, hi⟩ = Fin.natAdd N ⟨i - N, by omega⟩
          from Fin.ext (by simp; omega), Fin.append_right, Fin.append_right, wordPrefix_apply],
      hlen, pow_add, div_div, mul_comm ((μ * (lam : ℝ) ^ k) ^ N)]

private lemma abs_sum_div_pow_le {n : ℕ} {f : Fin n → ℝ} {C M : ℝ} (hC : 1 < C) (hM : 0 ≤ M)
    (hf : ∀ j, |f j| ≤ M) : |∑ j : Fin n, f j / C ^ (j.1 + 1)| ≤ M / (C - 1) := by
  have hC0 : 0 < C := by linarith
  have hCm : 0 < C - 1 := sub_pos.mpr hC
  have hgeom (m : ℕ) : ∑ j : Fin m, (C ^ (j.1 + 1))⁻¹ ≤ (C - 1)⁻¹ := by
    induction m with | zero => simp [hCm.le] | succ m ih =>
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_one,
        show ∀ j : Fin m, (C ^ (j.1 + 1 + 1))⁻¹ = C⁻¹ * (C ^ (j.1 + 1))⁻¹ from
          fun j ↦ by rw [pow_succ', mul_inv], ← Finset.mul_sum]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hC0.le)) C⁻¹).trans_eq
        (by field_simp [hC0.ne', hCm.ne']; ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ ?_).trans
    ((Finset.mul_sum ..).symm.trans_le ((mul_le_mul_of_nonneg_left (hgeom n) hM).trans_eq
      (div_eq_mul_inv M (C - 1)).symm))
  rw [abs_div, abs_of_pos (pow_pos hC0 _), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hf j) (by positivity)

private lemma abs_fixedWordSum_le {φ : ℝ → ℝ} {μ : ℝ} {lam k n : ℕ} (hlam : 1 ≤ lam)
    (hμlam : 2 ≤ μ * (lam : ℝ) ^ k) {M : ℝ} (hM : 0 ≤ M) (hφM : ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv k φ x| ≤ M) (a : Fin n → Fin lam) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    |fixedWordSum φ μ lam k a θ| ≤ M :=
  (fixedWordSum_apply .. ▸ abs_sum_div_pow_le (by linarith) hM fun _ ↦
    hφM _ (wordBranch_mem_Icc lam hlam _ hθ)).trans (div_le_self hM (by linarith))

private lemma abs_fixedWordSum_sub_le {φ : ℝ → ℝ} {μ : ℝ} {lam k n : ℕ} (hlam : 1 ≤ lam)
    (hφ : ContDiff ℝ (k + 1) φ) (hμlam : 2 ≤ μ * (lam : ℝ) ^ k) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hφM₁ : ∀ x : ℝ, |iteratedDeriv (k + 1) φ x| ≤ M₁) (a : Fin n → Fin lam) (θ₁ θ₂ : ℝ) :
    |fixedWordSum φ μ lam k a θ₁ - fixedWordSum φ μ lam k a θ₂| ≤ M₁ * |θ₁ - θ₂| := by
  rw [fixedWordSum_apply, fixedWordSum_apply, ← Finset.sum_sub_distrib]; simp_rw [← sub_div]
  refine (abs_sum_div_pow_le (by linarith) (by positivity) fun j ↦
    ((Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (fun z _ ↦
      (hφ.differentiable_iteratedDeriv k (by norm_cast; omega)) z) (fun z _ ↦ by
      simpa [Real.norm_eq_abs, iteratedDeriv_succ] using hφM₁ z) convex_univ trivial trivial :
      |iteratedDeriv k φ _ - iteratedDeriv k φ _| ≤ _).trans
      (mul_le_mul_of_nonneg_left ?_ hM₁))).trans (div_le_self (by positivity) (by linarith))
  rw [Real.norm_eq_abs, wordBranch_eq_add _ _ θ₁, wordBranch_eq_add _ _ θ₂,
    add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (lam : ℝ) ^ _)]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ (by exact_mod_cast hlam))

private lemma exists_wordBranch_mem_Icc {lam : ℕ} (hlam : 2 ≤ lam) : ∀ (N : ℕ) {θ₀ : ℝ},
    θ₀ ∈ Icc (0 : ℝ) 1 → ∃ c : Fin N → Fin lam, θ₀ ∈ Icc (wordBranch lam c 0) (wordBranch lam c 1)
  | 0, _, hθ₀ => ⟨Fin.elim0, by simpa using hθ₀⟩
  | N + 1, θ₀, hθ₀ => by
    have hlam0 : (0 : ℝ) < lam := by positivity
    obtain ⟨a, θ₁, hθ₁, ha⟩ : ∃ (a : Fin lam) (θ₁ : ℝ), θ₁ ∈ Icc (0 : ℝ) 1 ∧
        invBranch lam a θ₁ = θ₀ := by
      rcases eq_or_lt_of_le hθ₀.2 with rfl | _
      · exact ⟨⟨lam - 1, by omega⟩, 1, ⟨zero_le_one, le_rfl⟩, by
          rw [invBranch_apply, Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hlam0.ne']; ring⟩
      · exact ⟨⟨Nat.floor (θ₀ * lam), (Nat.floor_lt (mul_nonneg hθ₀.1 hlam0.le)).mpr
          (by nlinarith)⟩, θ₀ * lam - Nat.floor (θ₀ * lam), ⟨sub_nonneg.mpr (Nat.floor_le
          (mul_nonneg hθ₀.1 hlam0.le)), by linarith [Nat.lt_floor_add_one (θ₀ * lam)]⟩, by
          rw [invBranch_apply]; field_simp [hlam0.ne']; ring⟩
    obtain ⟨c', hc'⟩ := exists_wordBranch_mem_Icc hlam N hθ₁
    refine ⟨Fin.append c' (fun _ : Fin 1 ↦ a), ?_⟩
    simp_rw [wordBranch_append lam (by omega), wordBranch_one, ← ha, invBranch_apply]
    exact ⟨by gcongr; exact hc'.1, by gcongr; exact hc'.2⟩

private lemma abs_sub_le_of_near {a₁ b₁ a₂ b₂ δ : ℝ} (h₁ : |a₁ - a₂| ≤ δ) (h₂ : |b₁ - b₂| ≤ δ) :
    |a₁ - b₁| ≤ |a₂ - b₂| + 2 * δ := by
  have := abs_sub_le a₁ a₂ b₁; have t2 := abs_sub_le a₂ b₂ b₁; rw [abs_sub_comm b₂ b₁] at t2
  linarith

private lemma rpow_le_rpow_via_log {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : x * Real.log a ≤ y * Real.log b) : a ^ x ≤ b ^ y := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, Real.exp_le_exp, mul_comm (Real.log a),
    mul_comm (Real.log b)]; exact h

private lemma supNormIcc_le_c1NormIcc (h : ℝ → ℂ) : supNormIcc h ≤ c1NormIcc h :=
  c1NormIcc_def h ▸ le_add_of_nonneg_right (supNormIcc_nonneg (deriv h))

private lemma supNormIcc_deriv_le_c1NormIcc (h : ℝ → ℂ) : supNormIcc (deriv h) ≤ c1NormIcc h :=
  c1NormIcc_def h ▸ le_add_of_nonneg_left (supNormIcc_nonneg h)

/-! ### 2. Holomorphic extensions, analytic primitives, and Separation Lemma (Lemma 2.3) -/

private lemma exists_bound_periodic_continuous {f : ℝ → ℝ} (hf_c : Continuous f)
    (hf_p : Function.Periodic f 1) : ∃ M > 0, ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hf_c.abs.continuousOn
  exact ⟨max 1 M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x ↦
    let ⟨y, hy, hyx⟩ := hf_p.exists_mem_Ico₀ zero_lt_one x
    hyx ▸ (hM₀ ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩).trans (le_max_right _ _)⟩

private lemma analyticOnNhd_iteratedDeriv {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) :
    ∀ k : ℕ, AnalyticOnNhd ℝ (iteratedDeriv k f) univ
  | 0 => by simpa using hf
  | k + 1 => fun x _ ↦ by
    rw [iteratedDeriv_succ]; exact (analyticOnNhd_iteratedDeriv hf k x trivial).deriv

private lemma periodic_iteratedDeriv {f : ℝ → ℝ} (hf : Function.Periodic f 1) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) 1 := fun x ↦
  (congrFun (iteratedDeriv_comp_add_const k f 1) x).symm.trans
    (by rw [show (fun y ↦ f (y + 1)) = f from funext hf])

private lemma exists_holomorphic_ball_of_analyticAt {f : ℝ → ℝ} (x₀ : ℝ) (hf : AnalyticAt ℝ f x₀) :
    ∃ r > 0, ∃ F : ℂ → ℂ, ∃ B : ℝ, DifferentiableOn ℂ F (Metric.ball (x₀ : ℂ) r) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) r, ‖F z‖ ≤ B) ∧
      ∀ y : ℝ, |y - x₀| < r → F (y : ℂ) = (f y : ℂ) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r, hr, hsum⟩ := Metric.eventually_nhds_iff.mp (hasFPowerSeriesAt_iff.mp hp)
  obtain ⟨M₁, hM₁⟩ := (hsum (y := r / 2) (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
    ).summable.norm.tendsto_atTop_zero.bddAbove_range
  let M₀ := max 1 M₁
  have hterm (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (x₀ : ℂ) (r / 4)) :
      ‖(p.coeff n : ℂ) * (z - (x₀ : ℂ)) ^ n‖ ≤ M₀ * (1 / 2 : ℝ) ^ n := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hcoeff : |p.coeff n| ≤ M₀ / (r / 2) ^ n := (le_div_iff₀ (by positivity)).mpr <| by
      simpa [abs_mul, abs_pow, abs_of_pos (half_pos hr), mul_comm] using
        (Real.norm_eq_abs _ ▸ (hM₁ ⟨n, rfl⟩).trans (le_max_right 1 M₁) :
          |(r / 2) ^ n * p.coeff n| ≤ M₀)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact (mul_le_mul hcoeff (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (by positivity)
      (by positivity)).trans_eq (by rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow,
        show (r / 4) / (r / 2) = 1 / 2 by field_simp [hr.ne']; norm_num])
  have hmaj := (summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left M₀
  refine ⟨r / 4, by positivity, fun z ↦ ∑' n : ℕ, (p.coeff n : ℂ) * (z - (x₀ : ℂ)) ^ n, 2 * M₀,
    Complex.differentiableOn_tsum_of_summable_norm hmaj (fun n ↦
      ((differentiable_id.sub_const _).pow n).const_mul _ |>.differentiableOn)
      Metric.isOpen_ball (fun n _ hz ↦ hterm n hz), fun z hz ↦ ?_, fun y hy ↦ ?_⟩
  · have hsz := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hterm n hz) hmaj
    exact (norm_tsum_le_tsum_norm hsz).trans ((hsz.tsum_le_tsum (fun n ↦ hterm n hz) hmaj).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num; ring))
  · have hsy := hsum (y :=
    y - x₀) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith [abs_lt.mp hy])
    rw [show x₀ + (y - x₀) = y by ring] at hsy
    exact ((Complex.ofRealCLM.hasSum hsy).congr_fun fun _ ↦ by
      simp [Complex.ofRealCLM_apply]; ring).tsum_eq

private lemma analyticAt_re_of_differentiableOn {F : ℂ → ℂ} {U : Set ℂ} {y : ℝ}
    (hU : IsOpen U) (hy : (y : ℂ) ∈ U) (hF : DifferentiableOn ℂ F U) :
    AnalyticAt ℝ (fun x : ℝ ↦ (F (x : ℂ)).re) y :=
  (Complex.reCLM.analyticAt _).comp ((((Complex.analyticOnNhd_iff_differentiableOn hU).mpr hF) _ hy
    |>.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt y))

private lemma analyticOnNhd_primitive {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) :
    AnalyticOnNhd ℝ (fun θ : ℝ ↦ ∫ s in (0 : ℝ)..θ, f s) univ := fun x₀ _ ↦ by
  obtain ⟨r, hr, F, _, hF, _, hFeq⟩ := exists_holomorphic_ball_of_analyticAt x₀ (hf x₀ trivial)
  obtain ⟨G, hG⟩ := hF.isExactOn_ball
  let J (y : ℝ) := ∫ s in (0 : ℝ)..y, f s
  let g : ℝ → ℝ := fun y ↦ (G (y : ℂ)).re + (J x₀ - (G (x₀ : ℂ)).re)
  have hJd (y : ℝ) : HasDerivAt J (f y) y := intervalIntegral.integral_hasDerivAt_right
    (hf.continuous.intervalIntegrable 0 y) (hf.continuous.stronglyMeasurableAtFilter _ _)
    hf.continuous.continuousAt
  have hGd {y : ℝ} (hy : y ∈ Metric.ball x₀ r) : HasDerivAt g (f y) y :=
    (((hG _ (by simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub] using hy)
      ).real_of_complex.add_const _).congr_deriv (by
      rw [hFeq y (by simpa [Metric.mem_ball, Real.dist_eq] using hy), Complex.ofReal_re]))
  exact ((analyticAt_re_of_differentiableOn Metric.isOpen_ball (Metric.mem_ball_self hr)
    fun z hz ↦ (hG z hz).differentiableAt.differentiableWithinAt).add analyticAt_const).congr
    (EventuallyEq.symm (eventually_of_mem (Metric.ball_mem_nhds x₀ hr) <|
      Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball x₀ r).isPreconnected
        (fun y _ ↦ (hJd y).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hGd hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hJd y).deriv.trans (hGd hy).deriv.symm) (Metric.mem_ball_self hr)
        (by dsimp [J, g]; ring)))

private lemma integral_sub_comp_nat_mul {f : ℝ → ℝ} (hf_c : Continuous f)
    (hf_p : Function.Periodic f 1) {lam : ℕ} (hlam : 1 ≤ lam) (a : ℝ) :
    ∫ θ in (0 : ℝ)..1, (a * f ((lam : ℝ) * θ) - f θ) = (a - 1) * ∫ θ in (0 : ℝ)..1, f θ := by
  have hc := integral_mul_comp_mul_eq_integral_mul_transferOp lam hlam (h₁ := fun x ↦ (f x : ℂ))
    (h₂ := fun _ ↦ (1 : ℂ)) (fun x ↦ congrArg Complex.ofReal (hf_p x))
    (Complex.continuous_ofReal.comp hf_c) continuousOn_const
  simp_rw [show ∀ θ, transferOp lam (fun _ ↦ (1 : ℂ)) θ = 1 from fun _ ↦ by
    simp [transferOp_apply, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (lam : ℂ) ≠ 0)],
    mul_one, intervalIntegral.integral_ofReal] at hc
  rw [intervalIntegral.integral_sub (f := fun θ ↦ a * f ((lam : ℝ) * θ)) (g := f)
      (((hf_c.comp (continuous_const.mul continuous_id)).const_mul a).intervalIntegrable 0 1)
      (hf_c.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, Complex.ofReal_inj.mp hc]; ring

private lemma stepA_forall_of_exists {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ univ)
    (hφ_per : Function.Periodic φ 1) {μ : ℝ} {lam k : ℕ} (hlam : 2 ≤ lam)
    (hμlam : 2 ≤ μ * (lam : ℝ) ^ k) (hex : ∃ ε₀ > 0, ∀ N₀ : ℕ, ∃ N ≥ N₀,
      ∃ a b : Fin N → Fin lam, ∃ θ₀ ∈ Icc (0 : ℝ) 1,
        ε₀ ≤ |fixedWordSum φ μ lam k a θ₀ - fixedWordSum φ μ lam k b θ₀|) :
    ∃ c_lam > 0, ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ a b : Fin N → Fin lam, ∀ θ ∈ Icc (0 : ℝ) 1,
      c_lam ≤ |fixedWordSum φ μ lam k a θ - fixedWordSum φ μ lam k b θ| := by
  obtain ⟨ε₀, hε₀, hex⟩ := hex
  obtain ⟨L, hL, hLbd⟩ := exists_bound_periodic_continuous
    (analyticOnNhd_iteratedDeriv hφ_anal (k + 1)).continuous (periodic_iteratedDeriv hφ_per (k + 1))
  obtain ⟨Nc, hNc⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε₀ / (4 * L))
    (show (lam : ℝ)⁻¹ < 1 by rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < lam))
  refine ⟨(ε₀ / 2) / (μ * (lam : ℝ) ^ k) ^ Nc, by positivity, fun N₀ ↦ ?_⟩
  obtain ⟨N, _, a, b, θ₀, hθ₀, hsep⟩ := hex N₀
  obtain ⟨c, hc⟩ := exists_wordBranch_mem_Icc hlam Nc hθ₀
  refine ⟨Nc + N, by omega, Fin.append c a, Fin.append c b, fun θ hθ ↦ ?_⟩
  rw [fixedWordSum_append φ μ (by omega) c a θ, fixedWordSum_append φ μ (by omega) c b θ,
    add_sub_add_left_eq_sub, ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < (μ * (lam : ℝ) ^ k) ^ Nc)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hwb : |wordBranch lam c θ - θ₀| ≤ ((lam : ℝ) ^ Nc)⁻¹ := by
    have ha := wordBranch_eq_add lam c 0; have hb := wordBranch_eq_add lam c 1
    have := wordBranch_eq_add lam c θ; rw [zero_div, add_zero] at ha; rw [one_div] at hb
    have : 0 ≤ θ / (lam : ℝ) ^ Nc := div_nonneg hθ.1 (by positivity)
    have : θ / (lam : ℝ) ^ Nc ≤ ((lam : ℝ) ^ Nc)⁻¹ :=
      (div_le_div_of_nonneg_right hθ.2 (by positivity)).trans_eq (one_div _)
    exact abs_le.mpr ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have herr (w : Fin N → Fin lam) :
      |fixedWordSum φ μ lam k w θ₀ - fixedWordSum φ μ lam k w (wordBranch lam c θ)| ≤ ε₀ / 4 :=
    (abs_fixedWordSum_sub_le (by omega) (hφ_anal.contDiff (n := (k + 1 : ℕ))) hμlam hL.le hLbd
      w _ _).trans <| (mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hwb) hL.le).trans
      <| by rw [← inv_pow]; exact (mul_le_mul_of_nonneg_left hNc.le hL.le).trans_eq
              (show L * (ε₀ / (4 * L)) = ε₀ / 4 by field_simp [hL.ne'])
  linarith [hsep, abs_sub_le_of_near (herr a) (herr b)]

private lemma integral_iteratedDeriv_succ_eq_zero {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ univ)
    (hφ_per : Function.Periodic φ 1) (m : ℕ) :
    ∫ θ in (0 : ℝ)..1, iteratedDeriv (m + 1) φ θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ by
      rw [iteratedDeriv_succ]; exact (analyticOnNhd_iteratedDeriv hφ_anal m θ trivial
        ).differentiableAt.hasDerivAt)
    ((analyticOnNhd_iteratedDeriv hφ_anal (m + 1)).continuous.intervalIntegrable 0 1)]
  have hper := periodic_iteratedDeriv hφ_per m 0; rw [zero_add] at hper; linarith

private lemma stepC_cohomology_integrate {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ univ)
    (hφ_per : Function.Periodic φ 1) {μ : ℝ} (hμ1 : μ < 1) {lam : ℕ} (hlam : 2 ≤ lam) (j : ℕ)
    (h : ∃ ψ' : ℝ → ℝ, AnalyticOnNhd ℝ ψ' univ ∧ Function.Periodic ψ' 1 ∧ ∀ θ : ℝ,
      iteratedDeriv (j + 1) φ θ = μ * (lam : ℝ) ^ (j + 1) * ψ' ((lam : ℝ) * θ) - ψ' θ) :
    ∃ ψ : ℝ → ℝ, AnalyticOnNhd ℝ ψ univ ∧ Function.Periodic ψ 1 ∧
      ∀ θ : ℝ, iteratedDeriv j φ θ = μ * (lam : ℝ) ^ j * ψ ((lam : ℝ) * θ) - ψ θ := by
  obtain ⟨ψ', hψ'_an, hψ'_per, hco⟩ := h
  let c₀ := ∫ s in (0 : ℝ)..1, ψ' s; let ψ₀ : ℝ → ℝ := fun θ ↦ ψ' θ - c₀
  have hψ₀_an : AnalyticOnNhd ℝ ψ₀ univ := hψ'_an.sub analyticOnNhd_const
  have hψ₀_per : Function.Periodic ψ₀ 1 := fun θ ↦ by simp [ψ₀, hψ'_per θ]
  have hc₀_eq : (μ * (lam : ℝ) ^ (j + 1) - 1) * c₀ = 0 := by
    rw [← integral_sub_comp_nat_mul hψ'_an.continuous hψ'_per (lam := lam) (by omega)]
    simp_rw [← hco]; exact integral_iteratedDeriv_succ_eq_zero hφ_anal hφ_per j
  have hco₀ (θ : ℝ) : iteratedDeriv (j + 1) φ θ =
      μ * (lam : ℝ) ^ (j + 1) * ψ₀ ((lam : ℝ) * θ) - ψ₀ θ := by
    dsimp only [ψ₀]; linarith [hco θ, hc₀_eq]
  have hψ₀_i0 : ∫ θ in (0 : ℝ)..1, ψ₀ θ = 0 := by
    rw [intervalIntegral.integral_sub (hψ'_an.continuous.intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const]; simp [c₀]
  let F : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, ψ₀ s; have hFa := analyticOnNhd_primitive hψ₀_an
  have hFp : Function.Periodic F 1 := fun θ ↦ by
    have hadd := hψ₀_per.intervalIntegral_add_eq 0 θ; simp only [zero_add, hψ₀_i0] at hadd
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hψ₀_an.continuous.intervalIntegrable (μ := volume) 0 θ)
      (hψ₀_an.continuous.intervalIntegrable θ (θ + 1))
    change F θ + ∫ x in θ..θ + 1, ψ₀ x = F (θ + 1) at hsp; linarith
  have hFd (θ : ℝ) : HasDerivAt F (ψ₀ θ) θ := intervalIntegral.integral_hasDerivAt_right
    (hψ₀_an.continuous.intervalIntegrable 0 θ)
    (hψ₀_an.continuous.stronglyMeasurableAtFilter _ _) hψ₀_an.continuous.continuousAt
  let D : ℝ → ℝ := fun θ ↦ iteratedDeriv j φ θ - (μ * (lam : ℝ) ^ j * F ((lam : ℝ) * θ) - F θ)
  have hdx (x : ℝ) := (show HasDerivAt (iteratedDeriv j φ) (iteratedDeriv (j + 1) φ x) x by
    rw [iteratedDeriv_succ]; exact (analyticOnNhd_iteratedDeriv hφ_anal j x trivial
      ).differentiableAt.hasDerivAt).sub ((((hFd ((lam : ℝ) * x)).comp x
    ((hasDerivAt_id x).const_mul (lam : ℝ))).const_mul (μ * (lam : ℝ) ^ j)).sub (hFd x))
  have hDc (θ : ℝ) : D θ = D 0 := is_const_of_deriv_eq_zero (fun x ↦ (hdx x).differentiableAt)
    (fun x ↦ by rw [(hdx x).deriv, hco₀ x, pow_succ]; ring) θ 0
  by_cases hj : μ * (lam : ℝ) ^ j = 1
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hj; linarith
    have hD0 : D 0 = 0 := by
      have h1 := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := 1) fun θ _ ↦ hDc θ
      dsimp only [D] at h1
      rw [intervalIntegral.integral_sub (μ := volume) (f := fun θ ↦ iteratedDeriv j φ θ)
          (g := fun θ ↦ μ * (lam : ℝ) ^ j * F ((lam : ℝ) * θ) - F θ)
          ((analyticOnNhd_iteratedDeriv hφ_anal j).continuous.intervalIntegrable 0 1)
          ((((hFa.continuous.comp (continuous_const.mul continuous_id)).const_mul _).sub
            hFa.continuous).intervalIntegrable 0 1),
        (by rw [show j = (j - 1) + 1 by omega]; exact
          integral_iteratedDeriv_succ_eq_zero hφ_anal hφ_per (j - 1) :
          ∫ θ in (0 : ℝ)..1, iteratedDeriv j φ θ = 0),
        integral_sub_comp_nat_mul hFa.continuous hFp (lam := lam) (by omega), hj, sub_self,
        zero_mul, sub_zero, intervalIntegral.integral_const, sub_zero, one_smul] at h1
      dsimp only [D]; rw [hj]; exact h1.symm
    exact ⟨F, hFa, hFp, fun θ ↦ by have h := hDc θ; dsimp only [D] at h; linarith⟩
  · refine ⟨fun θ ↦ F θ + D 0 / (μ * (lam : ℝ) ^ j - 1), hFa.add analyticOnNhd_const,
      fun θ ↦ by simp [hFp θ], fun θ ↦ ?_⟩
    have h := hDc θ; dsimp only [D] at h; have := mul_div_cancel₀ (D 0) (sub_ne_zero.mpr hj)
    linarith

private lemma stepBC_analytic_of_not_separated {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ univ)
    (hφ_per : Function.Periodic φ 1) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {lam k : ℕ}
    (hlam : 2 ≤ lam) (hμlam : 2 ≤ μ * (lam : ℝ) ^ k)
    (hnot : ∀ ε > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ a b : Fin N → Fin lam, ∀ θ ∈ Icc (0 : ℝ) 1,
      |fixedWordSum φ μ lam k a θ - fixedWordSum φ μ lam k b θ| < ε) :
    AnalyticOnNhd ℝ (weierstrassFun φ μ lam) univ := by
  have hφka := analyticOnNhd_iteratedDeriv hφ_anal k; have hφkp := periodic_iteratedDeriv hφ_per k
  obtain ⟨Mk, hMk_pos, hMk⟩ := exists_bound_periodic_continuous hφka.continuous hφkp
  obtain ⟨r₀, hr₀, F₀, B₀, hF₀d, hF₀b, hF₀e⟩ :=
    exists_holomorphic_ball_of_analyticAt 0 (hφka 0 trivial)
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans (hF₀b 0 (Metric.mem_ball_self hr₀))
  let pref (w : ℕ → Fin lam) (j : ℕ) : Fin (j + 1) → Fin lam := fun i ↦ w i.1
  let X_real (a : ℕ → Fin lam) (θ : ℝ) : ℝ := ∑' j : ℕ,
    iteratedDeriv k φ (wordBranch lam (pref a j) θ) / (μ * (lam : ℝ) ^ k) ^ (j + 1)
  have hbd_pow (w : ℕ → Fin lam) (j : ℕ) (θ : ℝ) :
      ‖iteratedDeriv k φ (wordBranch lam (pref w j) θ) / (μ * (lam : ℝ) ^ k) ^ (j + 1)‖ ≤
        Mk * (1 / 2 : ℝ) ^ (j + 1) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (μ * (lam : ℝ) ^ k) ^ (j + 1))]
    exact (div_le_div₀ hMk_pos.le (hMk _) (by positivity) (pow_le_pow_left₀ (by positivity)
      hμlam (j + 1))).trans_eq (by rw [div_eq_mul_inv, ← inv_pow, one_div])
  have hX_sum (a : ℕ → Fin lam) (θ : ℝ) : Summable fun j : ℕ ↦ iteratedDeriv k φ
      (wordBranch lam (pref a j) θ) / (μ * (lam : ℝ) ^ k) ^ (j + 1) := Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (Mk / 2)).congr fun j ↦ by rw [pow_succ']; ring) (hbd_pow a · θ)
  have hX_eq (a b : ℕ → Fin lam) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : X_real a θ = X_real b θ := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := hnot (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (3 * Mk))
      (by norm_num : (1 / 2 : ℝ) < 1)
    let N := max N₁ N₂
    have htail (w : ℕ → Fin lam) :
        |X_real w θ - fixedWordSum φ μ lam k (fun i : Fin N ↦ w i.1) θ| ≤ ε / 3 := by
      rw [show fixedWordSum φ μ lam k (fun i : Fin N ↦ w i.1) θ = ∑ j ∈ Finset.range N,
          iteratedDeriv k φ (wordBranch lam (pref w j) θ) / (μ * (lam : ℝ) ^ k) ^ (j + 1) from by
        rw [fixedWordSum_apply, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun _ _ ↦ congrArg (fun x ↦ iteratedDeriv k φ
          (wordBranch lam x θ) / _) (funext fun ⟨_, _⟩ ↦ by simp [wordPrefix_apply, pref])]
      dsimp only [X_real]; rw [← (hX_sum w θ).sum_add_tsum_nat_add N, add_sub_cancel_left]
      have hst := (summable_nat_add_iff N).mpr (hX_sum w θ)
      refine (norm_tsum_le_tsum_norm hst.norm).trans <| (hst.norm.tsum_le_tsum (fun j ↦
        (hbd_pow w (j + N) θ).trans_eq (by
          rw [show j + N + 1 = N + 1 + j by omega, pow_add]; ring))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
          (Mk * (1 / 2 : ℝ) ^ (N + 1)))).trans ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        show Mk * (1 / 2 : ℝ) ^ (N + 1) * (1 - 1 / 2)⁻¹ = Mk * (1 / 2 : ℝ) ^ N by ring]
      exact (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (le_max_right N₁ N₂)).trans hN₂.le) hMk_pos.le).trans_eq (by field_simp [hMk_pos.ne'])
    rw [Real.dist_eq]; linarith [abs_sub_le_of_near (htail a) (htail b),
      (hN₁ N (le_max_left _ _) (fun i ↦ a i.1) (fun i ↦ b i.1) θ hθ).le]
  let a₀ : ℕ → Fin lam := fun _ ↦ ⟨0, by omega⟩; let a₁ : ℕ → Fin lam := fun _ ↦ ⟨lam - 1, by omega⟩
  have hwb0 (m : ℕ) (θ : ℝ) : wordBranch lam (fun i : Fin m ↦ a₀ i.1) θ = θ / (lam : ℝ) ^ m := by
    rw [wordBranch_apply]; simp [a₀]
  let ψk : ℝ → ℝ := fun θ ↦ X_real a₀ θ
  have hψk_co (θ : ℝ) : iteratedDeriv k φ θ = μ * (lam : ℝ) ^ k * ψk ((lam : ℝ) * θ) - ψk θ := by
    have h0 : ψk ((lam : ℝ) * θ) =
        iteratedDeriv k φ θ / (μ * (lam : ℝ) ^ k) + ψk θ / (μ * (lam : ℝ) ^ k) := by
      dsimp only [ψk, X_real, pref]
      rw [(hX_sum a₀ ((lam : ℝ) * θ)).tsum_eq_zero_add, ← tsum_div_const]
      refine congrArg₂ (· + ·) (by rw [hwb0 1, zero_add, pow_one, pow_one,
        mul_div_cancel_left₀ _ (by positivity : (lam : ℝ) ≠ 0)]) (tsum_congr fun j ↦ ?_)
      rw [hwb0 (j + 1 + 1), hwb0 (j + 1), pow_succ' (lam : ℝ) (j + 1),
        mul_div_mul_left _ _ (by positivity : (lam : ℝ) ≠ 0),
        pow_succ' (μ * (lam : ℝ) ^ k) (j + 1), div_div, mul_comm ((μ * (lam : ℝ) ^ k) ^ (j + 1))]
    field_simp [(by positivity : μ * (lam : ℝ) ^ k ≠ 0)] at h0 ⊢; linarith
  have hψk_anal : AnalyticOnNhd ℝ ψk univ := by
    have hzb (j : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r₀) :
        z / (lam : ℂ) ^ (j + 1) ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_div, Complex.norm_pow, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_cast; omega))).trans_lt hz
    have hTd : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' j : ℕ, F₀ (z / (lam : ℂ) ^ (j + 1)) /
        ((μ * (lam : ℝ) ^ k : ℝ) : ℂ) ^ (j + 1)) (Metric.ball (0 : ℂ) r₀) :=
      Complex.differentiableOn_tsum_of_summable_norm (u := fun j ↦ B₀ * (1 / 2 : ℝ) ^ (j + 1))
        (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
          (B₀ / 2)).congr fun j ↦ by rw [pow_succ']; ring)
        (fun j ↦ (hF₀d.comp (differentiable_id.div_const _).differentiableOn
          (fun _ hz ↦ hzb j hz)).div_const _) Metric.isOpen_ball fun j _ hz ↦ by
          rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity : 0 < μ * (lam : ℝ) ^ k), div_eq_mul_inv]
          exact mul_le_mul (hF₀b _ (hzb j hz)) ((inv_anti₀ (by positivity) (pow_le_pow_left₀
            (by positivity) hμlam (j + 1))).trans_eq (by rw [one_div, inv_pow]))
            (by positivity) hB₀
    have hball {y : ℝ} (hy : y ∈ Metric.ball (0 : ℝ) r₀) : AnalyticAt ℝ ψk y :=
      (analyticAt_re_of_differentiableOn Metric.isOpen_ball (by
        simpa [Metric.mem_ball, dist_zero_right] using hy) hTd).congr
        (eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun u hu ↦ by
          have hu_abs : |u| < r₀ := by
            rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
          have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
          have hhas : HasSum (fun j : ℕ ↦ F₀ ((u : ℂ) / (lam : ℂ) ^ (j + 1)) /
              ((μ * (lam : ℝ) ^ k : ℝ) : ℂ) ^ (j + 1)) (ψk u : ℂ) := by
            refine (Complex.ofRealCLM.hasSum (hX_sum a₀ u).hasSum).congr_fun fun j ↦ ?_
            have hyr : |u / (lam : ℝ) ^ (j + 1) - 0| < r₀ := by
              rw [sub_zero, abs_div, abs_of_pos (pow_pos hlam_pos _)]
              exact (div_le_self (abs_nonneg u)
                (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ lam)))).trans_lt hu_abs
            dsimp only [pref]
            have h1 : F₀ ((u : ℂ) / (lam : ℂ) ^ (j + 1)) =
                ((iteratedDeriv k φ (u / (lam : ℝ) ^ (j + 1)) : ℝ) : ℂ) := by
              simpa using hF₀e (u / (lam : ℝ) ^ (j + 1)) hyr
            have h2 : ((μ * (lam : ℝ) ^ k : ℝ) : ℂ) = (μ : ℂ) * (lam : ℂ) ^ k := by
              push_cast; rfl
            rw [hwb0 (j + 1) u, Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_pow,
              h1, h2]
          change (∑' j : ℕ, F₀ ((u : ℂ) / (lam : ℂ) ^ (j + 1)) /
              ((μ * (lam : ℝ) ^ k : ℝ) : ℂ) ^ (j + 1)).re = ψk u
          rw [hhas.tsum_eq, Complex.ofReal_re])
    have hstep (y : ℝ) (hy : AnalyticAt ℝ ψk (y * (lam : ℝ)⁻¹)) : AnalyticAt ℝ ψk y := by
      have hlam_ne : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : ψk = fun u ↦ (iteratedDeriv k φ (u * (lam : ℝ)⁻¹) + ψk (u * (lam : ℝ)⁻¹)) *
          (μ * (lam : ℝ) ^ k)⁻¹ := funext fun u ↦ by
        have h := hψk_co (u * (lam : ℝ)⁻¹)
        rw [mul_left_comm (lam : ℝ), mul_inv_cancel₀ hlam_ne, mul_one] at h
        have hk0 : μ * (lam : ℝ) ^ k ≠ 0 := by positivity
        have hsol : ψk u * (μ * (lam : ℝ) ^ k) =
            iteratedDeriv k φ (u * (lam : ℝ)⁻¹) + ψk (u * (lam : ℝ)⁻¹) := by linarith
        exact (eq_div_of_mul_eq hk0 hsol).trans (div_eq_mul_inv _ _)
      rw [heq]
      have hmul : AnalyticAt ℝ (fun u ↦ u * (lam : ℝ)⁻¹) y :=
        (analyticAt_id (𝕜 := ℝ)).mul analyticAt_const
      exact (((hφka _ trivial).comp hmul).add
        (AnalyticAt.comp (f := fun u ↦ u * (lam : ℝ)⁻¹) (g := ψk) hy hmul)).mul analyticAt_const
    intro x₀ _
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r₀ / (|x₀| + 1))
      (show (lam : ℝ)⁻¹ < 1 by rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < lam))
    have hind (m : ℕ) : ∀ y : ℝ, AnalyticAt ℝ ψk (y * ((lam : ℝ)⁻¹) ^ m) → AnalyticAt ℝ ψk y := by
      induction m with | zero => intro y hy; simpa using hy | succ m ih =>
        intro y hy; exact ih y (hstep _ (by simpa [pow_succ, mul_assoc] using hy))
    refine hind m x₀ (hball ?_)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (by positivity : 0 < (lam : ℝ)⁻¹)]
    calc |x₀| * ((lam : ℝ)⁻¹) ^ m
        ≤ |x₀| * (r₀ / (|x₀| + 1)) := mul_le_mul_of_nonneg_left hm.le (abs_nonneg x₀)
      _ < (|x₀| + 1) * (r₀ / (|x₀| + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one |x₀|) (by positivity)
      _ = r₀ := mul_div_cancel₀ r₀ (by positivity)
  have hψk_per : Function.Periodic ψk 1 := fun θ ↦ by
    have hX_shift (x : ℝ) : X_real a₁ x = X_real a₀ (x - 1) := tsum_congr fun j ↦ by
      have hsum1 : ∑ i : Fin (j + 1), ((lam - 1 : ℕ) : ℝ) * (lam : ℝ) ^ (i : ℕ) =
          (lam : ℝ) ^ (j + 1) - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((lam - 1 : ℕ) : ℝ) * (lam : ℝ) ^ i) (j + 1),
          ← Finset.mul_sum, Nat.cast_sub (by omega : 1 ≤ lam), Nat.cast_one, mul_comm, geom_sum_mul]
      rw [show wordBranch lam (pref a₁ j) x = wordBranch lam (pref a₀ j) (x - 1) + 1 by
        rw [wordBranch_apply]; dsimp only [pref]; rw [hwb0]; simp only [a₁, hsum1]
        field_simp [(by positivity : (lam : ℝ) ≠ 0)]; ring, hφkp]
    have hev : ψk =ᶠ[𝓝 (1 / 2 : ℝ)] (fun x ↦ ψk (x - 1)) :=
      eventually_of_mem (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)) fun x hx ↦ by
        dsimp only [ψk]; rw [← hX_shift]; exact hX_eq a₀ a₁ hx
    simpa using congrFun (hψk_anal.eq_of_eventuallyEq (hψk_anal.comp (analyticOnNhd_id.sub
      analyticOnNhd_const) (mapsTo_univ _ _)) hev) (θ + 1)
  have hdown : ∀ r : ℕ, r ≤ k → ∃ ψ : ℝ → ℝ, AnalyticOnNhd ℝ ψ univ ∧ Function.Periodic ψ 1 ∧
      ∀ θ : ℝ, iteratedDeriv (k - r) φ θ = μ * (lam : ℝ) ^ (k - r) * ψ ((lam : ℝ) * θ) - ψ θ := by
    intro r; induction r with
    | zero => intro _; exact ⟨ψk, hψk_anal, hψk_per, by simpa using hψk_co⟩
    | succ r ih =>
      intro hr; obtain ⟨ψ', hψ'a, hψ'p, hψ'c⟩ := ih (by omega)
      rw [show k - r = (k - (r + 1)) + 1 by omega] at hψ'c
      exact stepC_cohomology_integrate hφ_anal hφ_per hμ1 hlam _ ⟨ψ', hψ'a, hψ'p, hψ'c⟩
  obtain ⟨ψ, hψ_anal, hψ_per, hψ_co⟩ := hdown k le_rfl
  rw [Nat.sub_self, iteratedDeriv_zero, pow_zero, mul_one] at hψ_co
  obtain ⟨Mψ, _, hMψ⟩ := exists_bound_periodic_continuous hψ_anal.continuous hψ_per
  obtain ⟨Mφ, _, hMφ⟩ := exists_bound_periodic_continuous hφ_anal.continuous hφ_per
  have hW_eq : weierstrassFun φ μ lam = fun θ ↦ -ψ θ := funext fun θ ↦ by
    have htel (M : ℕ) : ∑ j ∈ Finset.range M, μ ^ j * φ ((lam ^ j : ℕ) * θ) =
        μ ^ M * ψ ((lam ^ M : ℕ) * θ) - ψ θ := by
      induction M with | zero => simp | succ M ih =>
        rw [Finset.sum_range_succ, ih, hψ_co ((lam ^ M : ℕ) * θ),
          show ((lam ^ (M + 1) : ℕ) : ℝ) * θ = (lam : ℝ) * (((lam ^ M : ℕ) : ℝ) * θ) by
            push_cast; rw [pow_succ']; ring, pow_succ']; ring
    have hs : Summable fun j : ℕ ↦ μ ^ j * φ ((lam ^ j : ℕ) * θ) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hμ0.le hμ1).mul_left Mφ) fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hμ0, mul_comm Mφ]
        exact mul_le_mul_of_nonneg_left (hMφ _) (pow_nonneg hμ0.le j)
    have hzero : Tendsto (fun M : ℕ ↦ μ ^ M * ψ ((lam ^ M : ℕ) * θ)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (g := fun M : ℕ ↦ μ ^ M * Mψ)
        (fun _ ↦ norm_nonneg _) (fun M ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hμ0]
          exact mul_le_mul_of_nonneg_left (hMψ _) (pow_nonneg hμ0.le M))
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0.le hμ1).mul_const Mψ)
    exact tendsto_nhds_unique (by simpa [weierstrassFun_apply] using hs.hasSum.tendsto_sum_nat)
      ((by simpa using hzero.sub_const (ψ θ) :
        Tendsto (fun M : ℕ ↦ μ ^ M * ψ ((lam ^ M : ℕ) * θ) - ψ θ) atTop (𝓝 (-ψ θ))).congr
        fun M ↦ (htel M).symm)
  rw [hW_eq]; exact hψ_anal.neg

/-- Separation lemma for normalized `k`-th derivative word sums when `weierstrassFun` is not
real-analytic on `ℝ`. -/
theorem fixed_separation_lemma {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ Set.univ)
    (hφ_per : Function.Periodic φ 1) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {lam k : ℕ}
    (hlam : 2 ≤ lam) (_hk : 2 ≤ k) (hμlam : 2 ≤ μ * (lam : ℝ) ^ k)
    (hW_not_anal : ¬ AnalyticOnNhd ℝ (weierstrassFun φ μ lam) Set.univ) :
    ∃ c_lam > 0, ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ a b : Fin N → Fin lam, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      c_lam ≤ |fixedWordSum φ μ lam k a θ - fixedWordSum φ μ lam k b θ| := by
  refine stepA_forall_of_exists hφ_anal hφ_per hlam hμlam ?_
  by_contra hneg; push Not at hneg
  exact hW_not_anal (stepBC_analytic_of_not_separated hφ_anal hφ_per hμ0 hμ1 hlam hμlam hneg)

/-! ### 3. Tree Lemma (repaired Lemma 2.4) and literal-constant counterexample -/

private lemma treeParams_bounds {μ : ℝ} {lam k N : ℕ} (hlam : 2 ≤ lam)
    (hμlam : 2 ≤ μ * (lam : ℝ) ^ k) (hN : 1 ≤ N) :
    let ρ_lam := (1 - ((lam : ℝ) ^ N)⁻¹) ^ ((N : ℝ)⁻¹)
    let γ := -Real.log (1 - ((lam : ℝ) ^ N)⁻¹) / ((N : ℝ) * Real.log (μ * (lam : ℝ) ^ k))
    ρ_lam ∈ Ioo (0 : ℝ) 1 ∧ γ ∈ Ioc (0 : ℝ) 1 ∧ (2 ≤ N → γ < 1) ∧
      (1 - ((lam : ℝ) ^ N)⁻¹) * (μ * (lam : ℝ) ^ k) ^ ((N : ℝ) * γ) = 1 := by
  intro ρ_lam γ
  have hpow : (2 : ℝ) ≤ (lam : ℝ) ^ N := (show (2 : ℝ) ≤ lam by exact_mod_cast hlam).trans
    (le_self_pow₀ (by norm_cast; omega) (by omega))
  have hbp : 0 < 1 - ((lam : ℝ) ^ N)⁻¹ := by linarith [inv_anti₀ (by positivity) hpow]
  have hblt : 1 - ((lam : ℝ) ^ N)⁻¹ < 1 := by linarith [show 0 < ((lam : ℝ) ^ N)⁻¹ by positivity]
  have hlp : 0 < Real.log (μ * (lam : ℝ) ^ k) := Real.log_pos (lt_of_lt_of_le one_lt_two hμlam)
  have hlog1 : -Real.log (1 - ((lam : ℝ) ^ N)⁻¹) ≤ Real.log 2 := by
    rw [neg_le, ← Real.log_inv (2 : ℝ)]
    exact Real.log_le_log (by positivity) (by linarith [inv_anti₀ (by positivity) hpow])
  have hlog2 := Real.log_le_log (by norm_num) hμlam
  refine ⟨⟨Real.rpow_pos_of_pos hbp _, Real.rpow_lt_one hbp.le hblt (by positivity)⟩,
    ⟨div_pos (neg_pos.mpr (Real.log_neg hbp hblt)) (mul_pos (by positivity) hlp),
      (div_le_one (mul_pos (by positivity) hlp)).mpr
        (hlog1.trans <| hlog2.trans <| by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])⟩,
    fun hN2 ↦ (div_lt_one (mul_pos (by positivity) hlp)).mpr
      (hlog1.trans_lt <| by nlinarith [show (2 : ℝ) ≤ N by exact_mod_cast hN2]), ?_⟩
  rw [Real.rpow_def_of_pos (by positivity), show Real.log (μ * (lam : ℝ) ^ k) * ((N : ℝ) * γ) =
    -Real.log (1 - ((lam : ℝ) ^ N)⁻¹) by dsimp only [γ]; field_simp [hlp.ne'],
    Real.exp_neg, Real.exp_log hbp, mul_inv_cancel₀ hbp.ne']

private def wordAppendEquiv (N m lam : ℕ) :
    ((Fin N → Fin lam) × (Fin m → Fin lam)) ≃ (Fin (N + m) → Fin lam) where
  toFun p := Fin.append p.1 p.2
  invFun a := (fun i ↦ a (Fin.castAdd m i), fun j ↦ a (Fin.natAdd N j))
  left_inv p := by ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv a := by
    ext ⟨i, hi⟩; dsimp only; by_cases hiN : i < N
    · exact congrArg Fin.val (Fin.append_left _ _ ⟨i, hiN⟩)
    · rw [show (⟨i, hi⟩ : Fin (N + m)) = Fin.natAdd N ⟨i - N, by omega⟩ from
        Fin.ext (Nat.add_sub_of_le (le_of_not_gt hiN)).symm, Fin.append_right]

private abbrev wordFilt (φ : ℝ → ℝ) (μ : ℝ) (lam k m : ℕ) (θ u v : ℝ) :
    Finset (Fin m → Fin lam) :=
  Finset.univ.filter fun a : Fin m → Fin lam ↦ fixedWordSum φ μ lam k a θ ∈ Icc u v

/-- Repaired tree non-concentration lemma for `fixedWordSum` with
`C_lam := max ((c_lam / 8)⁻¹) 1 * ρ_lam ^ (-N)`. -/
theorem fixed_tree_lemma {φ : ℝ → ℝ} {μ : ℝ} {lam k N : ℕ} {c_lam : ℝ}
    (hlam : 2 ≤ lam) (hμlam : 2 ≤ μ * (lam : ℝ) ^ k)
    (hc_pos : 0 < c_lam) (hN : 1 ≤ N) {a₀ b₀ : Fin N → Fin lam}
    (hsep : ∀ θ ∈ Icc (0 : ℝ) 1,
      c_lam ≤ |fixedWordSum φ μ lam k a₀ θ - fixedWordSum φ μ lam k b₀ θ|)
    (hsmall : ∀ θ ∈ Icc (0 : ℝ) 1, |iteratedDeriv k φ θ| / (2 : ℝ) ^ N ≤ c_lam / 16) :
    let ρ_lam : ℝ := (1 - ((lam : ℝ) ^ N)⁻¹) ^ ((N : ℝ)⁻¹)
    let γ : ℝ := -Real.log (1 - ((lam : ℝ) ^ N)⁻¹) / ((N : ℝ) * Real.log (μ * (lam : ℝ) ^ k))
    let C_lam : ℝ := max ((c_lam / 8)⁻¹) 1 * ρ_lam ^ (-(N : ℝ))
    ρ_lam ∈ Ioo (0 : ℝ) 1 ∧ γ ∈ Ioc (0 : ℝ) 1 ∧ (2 ≤ N → γ < 1) ∧
      (1 - ((lam : ℝ) ^ N)⁻¹) * (μ * (lam : ℝ) ^ k) ^ ((N : ℝ) * γ) = 1 ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n → ∀ u v : ℝ, u ≤ v →
        ((lam : ℝ) ^ n)⁻¹ * ((Finset.univ.filter fun a : Fin n → Fin lam ↦
          fixedWordSum φ μ lam k a θ ∈ Icc u v).card : ℝ) ≤
          C_lam * ((v - u) ^ γ + ρ_lam ^ n) := by
  intro ρ_lam γ C_lam; obtain ⟨hρ, hγ, hγ_lt, hbal⟩ := treeParams_bounds hlam hμlam hN
  refine ⟨hρ, hγ, hγ_lt, hbal, ?_⟩
  let wf := wordFilt φ μ lam k; let K := μ * (lam : ℝ) ^ k
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hμlam
  have hρN : ρ_lam ^ N = 1 - ((lam : ℝ) ^ N)⁻¹ := by
    dsimp only [ρ_lam]; rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_cast; omega)))),
      inv_mul_cancel₀ (by positivity : (N : ℝ) ≠ 0), Real.rpow_one]
  have hC_pos : 0 < C_lam :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.rpow_pos_of_pos hρ.1 _)
  have hC_ge1 : 1 ≤ C_lam * ρ_lam ^ N := (le_max_right ((c_lam / 8)⁻¹) 1).trans_eq <| by
    dsimp only [C_lam]; rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hρ.1, neg_add_cancel,
      Real.rpow_zero, mul_one]
  intro θ hθ n; induction n using Nat.strong_induction_on generalizing θ with | ind n ih =>
    intro hn u v huv
    have hcard : (wf n θ u v).card ≤ lam ^ n :=
      (Finset.card_filter_le _ _).trans_eq (by simp [Finset.card_univ])
    have htriv : ((lam : ℝ) ^ n)⁻¹ * ((wf n θ u v).card : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard)
        (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
    by_cases hnN : n ≤ N
    · exact htriv.trans (hC_ge1.trans <| mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hρ.1.le
        hρ.2.le hnN).trans (le_add_of_nonneg_left (Real.rpow_nonneg (sub_nonneg.mpr huv) _)))
        hC_pos.le)
    · by_cases hlen : c_lam / 4 ≤ v - u
      · have hρinv : 1 ≤ ρ_lam ^ (-(N : ℝ)) := by
          rw [Real.rpow_neg hρ.1.le, Real.rpow_natCast]
          exact (one_le_inv₀ (pow_pos hρ.1 N)).mpr (pow_le_one₀ hρ.1.le hρ.2.le)
        refine htriv.trans ((?_ : 1 ≤ C_lam * (v - u) ^ γ).trans <| mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (pow_nonneg hρ.1.le n)) hC_pos.le)
        by_cases h1 : 1 ≤ v - u
        · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
            hρinv) (Real.one_le_rpow h1 hγ.1.le)
        · push Not at h1; have hvp : 0 < v - u := lt_of_lt_of_le (by positivity) hlen
          have hrg : v - u ≤ (v - u) ^ γ := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hvp h1.le hγ.2
          exact (((inv_mul_cancel₀ (by positivity : c_lam / 8 ≠ 0)).symm.trans_le
            (mul_le_mul_of_nonneg_left ((by linarith : c_lam / 8 ≤ v - u).trans hrg)
            (by positivity))).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hvp.le _)) |>.trans (le_mul_of_one_le_right (by positivity) hρinv)
            ).trans_eq (by ring)
      · push Not at hnN hlen
        obtain ⟨m, rfl, hm1⟩ : ∃ m : ℕ, n = N + m ∧ 1 ≤ m := ⟨n - N, by omega, by omega⟩
        let af (w : Fin N → Fin lam) := Finset.univ.filter fun r : Fin m → Fin lam ↦
          fixedWordSum φ μ lam k (Fin.append w r) θ ∈ Icc u v
        obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin N → Fin lam, fixedWordSum φ μ lam k w₀ θ < u - c_lam / 4 ∨
            v + c_lam / 4 < fixedWordSum φ μ lam k w₀ θ := by
          by_contra hn; push Not at hn
          have : |fixedWordSum φ μ lam k a₀ θ - fixedWordSum φ μ lam k b₀ θ| < c_lam :=
            abs_lt.mpr ⟨by linarith [(hn a₀).1, (hn b₀).2, hlen, hc_pos],
              by linarith [(hn a₀).2, (hn b₀).1, hlen, hc_pos]⟩
          linarith [hsep θ hθ]
        have hw₀z (r : Fin m → Fin lam) :
            fixedWordSum φ μ lam k (Fin.append w₀ r) θ ∉ Icc u v := fun hm ↦ by
          rw [fixedWordSum_append φ μ (by omega) w₀ r θ] at hm
          have hp : |fixedWordSum φ μ lam k r (wordBranch lam w₀ θ) / K ^ N| ≤ c_lam / 16 := by
            rw [abs_div, abs_of_pos (pow_pos hK N)]
            exact (div_le_div₀ (by positivity) (abs_fixedWordSum_le (by omega) hμlam (by positivity)
              (fun x hx ↦ (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).mp (hsmall x hx))
              r (wordBranch_mem_Icc lam (by omega) w₀ hθ)) (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)
              (pow_le_pow_left₀ (by positivity) hμlam N)).trans_eq
              (mul_div_cancel_right₀ _ (by positivity))
          rcases abs_le.mp hp with ⟨_, _⟩; rcases hw₀ with _ | _ <;> linarith [hm.1, hm.2]
        have herase : ((wf (N + m) θ u v).card : ℝ) =
            ∑ w ∈ Finset.univ.erase w₀, ((af w).card : ℝ) := by
          rw [show ((wf (N + m) θ u v).card : ℝ) = ∑ w, ((af w).card : ℝ) from by
              dsimp only [wf, wordFilt, af]; simp_rw [Finset.card_filter, Nat.cast_sum]
              exact (Equiv.sum_comp (wordAppendEquiv N m lam) _).symm.trans
                (Fintype.sum_prod_type _),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀),
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ hr ↦ hw₀z r hr),
            Nat.cast_zero, zero_add]
        have hterm (w : Fin N → Fin lam) : ((lam : ℝ) ^ m)⁻¹ * ((af w).card : ℝ) ≤
            C_lam * ((K ^ N * (v - u)) ^ γ + ρ_lam ^ m) := by
          let M := K ^ N; let u' := M * (u - fixedWordSum φ μ lam k w θ)
          let v' := M * (v - fixedWordSum φ μ lam k w θ)
          rw [show af w = wf m (wordBranch lam w θ) u' v' from by
              ext r; simp only [af, wf, wordFilt, Finset.mem_filter, Finset.mem_univ, true_and,
                fixedWordSum_append φ μ (by omega) w r θ, mem_Icc, u', v', M, K,
                ← sub_le_iff_le_add', ← le_sub_iff_add_le', le_div_iff₀ (pow_pos hK N),
                div_le_iff₀ (pow_pos hK N), mul_comm M],
            show M * (v - u) = v' - u' by dsimp only [u', v']; ring]
          exact ih m (by omega) (wordBranch lam w θ) (wordBranch_mem_Icc lam (by omega) w hθ)
            hm1 u' v' (by dsimp only [u', v']; gcongr)
        have hlhs : ((lam : ℝ) ^ (N + m))⁻¹ * ((wf (N + m) θ u v).card : ℝ) =
            ((lam : ℝ) ^ N)⁻¹ * ∑ w ∈ Finset.univ.erase w₀,
              ((lam : ℝ) ^ m)⁻¹ * ((af w).card : ℝ) := by
          rw [herase, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [pow_add, mul_inv, mul_assoc, mul_comm ((lam : ℝ) ^ m)⁻¹]
        have hsum_le : ∑ w ∈ Finset.univ.erase w₀, ((lam : ℝ) ^ m)⁻¹ * ((af w).card : ℝ) ≤
            ((lam : ℝ) ^ N - 1) * (C_lam * ((K ^ N * (v - u)) ^ γ + ρ_lam ^ m)) :=
          (Finset.sum_le_sum fun w _ ↦ hterm w).trans_eq <| by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w₀),
              Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub (Nat.one_le_pow N lam (by omega)), Nat.cast_pow, Nat.cast_one]
        rw [hlhs]; refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
        rw [← mul_assoc, mul_sub, inv_mul_cancel₀ (by positivity), mul_one,
          Real.mul_rpow (by positivity) (sub_nonneg.mpr huv), ← Real.rpow_natCast K N,
          ← Real.rpow_mul hK.le]
        calc (1 - ((lam : ℝ) ^ N)⁻¹) * (C_lam * (K ^ ((N : ℝ) * γ) * (v - u) ^ γ + ρ_lam ^ m))
            = C_lam * ((1 - ((lam : ℝ) ^ N)⁻¹) * K ^ ((N : ℝ) * γ) * (v - u) ^ γ +
                (1 - ((lam : ℝ) ^ N)⁻¹) * ρ_lam ^ m) := by ring
          _ = C_lam * ((v - u) ^ γ + ρ_lam ^ (N + m)) := by rw [hbal, one_mul, ← hρN, pow_add]

private lemma not_analyticOnNhd_weierstrass_1000_cos :
    ¬ AnalyticOnNhd ℝ (weierstrassFun (fun θ ↦ 1000 * Real.cos (2 * Real.pi * θ)) (1 / 2) 8)
      Set.univ := by
  intro hanal; let φ : ℝ → ℝ := fun θ ↦ 1000 * Real.cos (2 * Real.pi * θ)
  let W := weierstrassFun φ (1 / 2) 8
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((((hasDerivAt_iff_tendsto_slope.mp
    (hanal 0 trivial).differentiableAt.hasDerivAt).comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp <| (tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1 : ℝ) < 8)).const_mul_atTop (by norm_num : (0 : ℝ) < 2),
        Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity)⟩)).norm).eventually_lt_const
    (lt_add_one ‖deriv W 0‖))
  have hs (x : ℝ) : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * φ ((8 ^ j : ℕ) * x) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_left 1000) fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          mul_comm 1000, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num)
          (Real.abs_cos_le_one _)) (by positivity)
  have hlb (m : ℕ) : 4000 * (4 : ℝ) ^ m ≤ ‖slope W 0 ((2 * (8 : ℝ) ^ m)⁻¹)‖ := by
    let x := (2 * (8 : ℝ) ^ m)⁻¹; have hx : 0 < x := by positivity
    have hsumm_diff : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * 1000 *
        (1 - Real.cos (2 * Real.pi * ((8 ^ j : ℕ) : ℝ) * x))) :=
      ((hs 0).sub (hs x)).congr fun j ↦ by
        dsimp only [φ]; simp only [mul_zero, Real.cos_zero]; ring
    have hge := hsumm_diff.le_tsum m fun _ _ ↦
      mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
    rw [show 2 * Real.pi * ((8 ^ m : ℕ) : ℝ) * x = Real.pi by dsimp only [x]; push_cast; field_simp,
      Real.cos_pi] at hge
    have hsub : 2000 * (1 / 2 : ℝ) ^ m ≤ W 0 - W x := by
      rw [show W 0 - W x = ∑' j : ℕ, (1 / 2 : ℝ) ^ j * 1000 * (1 - Real.cos
          (2 * Real.pi * ((8 ^ j : ℕ) : ℝ) * x)) by
        simp only [W, weierstrassFun_apply]; rw [← (hs 0).tsum_sub (hs x)]
        exact tsum_congr fun _ ↦ by dsimp only [φ]; simp only [mul_zero, Real.cos_zero]; ring]
      linarith
    rw [slope_def_field, sub_zero, Real.norm_eq_abs, abs_div, abs_sub_comm,
      abs_of_nonneg (le_trans (by positivity) hsub), abs_of_pos hx, le_div_iff₀ hx]
    exact (show 4000 * (4 : ℝ) ^ m * x = 2000 * (1 / 2 : ℝ) ^ m by
      dsimp only [x]; rw [show (4 : ℝ) = (1 / 2 : ℝ) * 8 by norm_num, mul_pow]; field_simp; ring
      ).trans_le hsub
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt ((‖deriv W 0‖ + 1) / 4000) (by norm_num : (1 : ℝ) < 4)
  have h1 : ‖slope W 0 ((2 * (8 : ℝ) ^ max M m₀)⁻¹)‖ < ‖deriv W 0‖ + 1 := hM _ (le_max_left M m₀)
  linarith [hlb (max M m₀), (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4000)).mp
    (hm₀.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right M m₀)))]

/-- Counterexample showing that the literal constant `C_λ := (c_λ / 8)⁻¹ ρ_λ ^ (-N)` fails when
`c_λ > 8` (`C_lit < 1 / 8 ≤ LHS` at `n = 1, θ = 0`, `I = {ℓ_0(0)}`). -/
theorem counterexample_fixed_tree_lemma_literal_const :
    let φ : ℝ → ℝ := fun θ ↦ 1000 * Real.cos (2 * Real.pi * θ)
    let μ : ℝ := 1 / 2; let lam : ℕ := 8; let k : ℕ := 2; let N : ℕ := 10
    let c_lam : ℝ := 1600; let ρ_lam : ℝ := (1 - ((lam : ℝ) ^ N)⁻¹) ^ ((N : ℝ)⁻¹)
    let γ : ℝ := -Real.log (1 - ((lam : ℝ) ^ N)⁻¹) / ((N : ℝ) * Real.log (μ * (lam : ℝ) ^ k))
    let C_lit : ℝ := (c_lam / 8)⁻¹ * ρ_lam ^ (-(N : ℝ)); let θ₀ : ℝ := 0
    let u₀ : ℝ := fixedWordSum φ μ lam k (fun _ : Fin 1 ↦ (0 : Fin lam)) θ₀
    AnalyticOnNhd ℝ φ Set.univ ∧ Function.Periodic φ 1 ∧
      ¬ AnalyticOnNhd ℝ (weierstrassFun φ μ lam) Set.univ ∧
      (∃ a₀ b₀ : Fin N → Fin lam, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        c_lam ≤ |fixedWordSum φ μ lam k a₀ θ - fixedWordSum φ μ lam k b₀ θ|) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv k φ θ| / (2 : ℝ) ^ N ≤ c_lam / 16) ∧
      ρ_lam ∈ Set.Ioo (0 : ℝ) 1 ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - ((lam : ℝ) ^ N)⁻¹) * (μ * (lam : ℝ) ^ k) ^ ((N : ℝ) * γ) = 1 ∧
      (1 / 8 : ℝ) ≤ ((lam : ℝ) ^ 1)⁻¹ * ((Finset.univ.filter fun a : Fin 1 → Fin lam ↦
        fixedWordSum φ μ lam k a θ₀ ∈ Set.Icc u₀ u₀).card : ℝ) ∧
      C_lit * ((u₀ - u₀) ^ γ + ρ_lam ^ 1) < (1 / 8 : ℝ) := by
  intro φ μ lam k N c_lam ρ_lam γ C_lit θ₀ u₀
  have hφ2 (θ : ℝ) : iteratedDeriv k φ θ = -4000 * Real.pi ^ 2 * Real.cos (2 * Real.pi * θ) := by
    have hd1 (x : ℝ) : HasDerivAt φ (-(2000 * Real.pi * Real.sin (2 * Real.pi * x))) x :=
      (((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x ((hasDerivAt_id x).const_mul _)).const_mul
        1000).congr_deriv (by ring)
    dsimp only [k]; rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv φ = _ from funext fun x ↦
      (hd1 x).deriv]
    exact (((((Real.hasDerivAt_sin (2 * Real.pi * θ)).comp θ
      ((hasDerivAt_id θ).const_mul _)).const_mul (2000 * Real.pi)).neg).congr_deriv (by ring)).deriv
  have hφ2_bd (x : ℝ) : |iteratedDeriv k φ x| ≤ 40000 := by
    rw [hφ2, abs_mul, abs_mul, show |(-4000 : ℝ)| = 4000 by norm_num, abs_sq]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      Real.pi_lt_d2.le 2) (by norm_num)) (Real.abs_cos_le_one _) (abs_nonneg _)
      (by positivity)).trans (by norm_num)
  obtain ⟨hρ, hγ, hγ_lt, hbal⟩ := treeParams_bounds (μ := μ) (lam := lam) (k := k) (N := N)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun _ _ ↦ analyticAt_const.mul (Real.analyticAt_cos.comp
      (analyticAt_const.mul analyticAt_id)),
    fun _ ↦ by dsimp only [φ]; rw [mul_add, mul_one, Real.cos_add_two_pi],
    not_analyticOnNhd_weierstrass_1000_cos, ?_, fun θ _ ↦
      (div_le_div_of_nonneg_right (hφ2_bd θ) (by norm_num)).trans (by norm_num [N, c_lam]),
    hρ, ⟨hγ.1, hγ_lt (by norm_num)⟩, hbal, ?_, ?_⟩
  · let u1 : Fin 1 → Fin lam := fun _ ↦ ⟨0, by norm_num⟩
    let u4 : Fin 1 → Fin lam := fun _ ↦ ⟨4, by norm_num⟩
    let v9 : Fin 9 → Fin lam := fun _ ↦ ⟨0, by norm_num⟩
    refine ⟨Fin.append u1 v9, Fin.append u4 v9, fun θ hθ ↦ ?_⟩
    have hcos_lb : (0.7 : ℝ) ≤ Real.cos (2 * Real.pi * (θ / 8)) := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrt : (1.4 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨mul_nonneg (by positivity) (div_nonneg hθ.1 (by norm_num)),
          by nlinarith [hθ.2, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩
        (by nlinarith [hθ.2, Real.pi_pos] : 2 * Real.pi * (θ / 8) ≤ Real.pi / 4)
      rw [Real.cos_pi_div_four] at h1; linarith
    have hmain : (1725 : ℝ) ≤ |fixedWordSum φ μ lam k u1 θ - fixedWordSum φ μ lam k u4 θ| := by
      have hcb : Real.cos (2 * Real.pi * (1 / 2 + θ / 8)) = -Real.cos (2 * Real.pi * (θ / 8)) := by
        rw [show 2 * Real.pi * (1 / 2 + θ / 8) = 2 * Real.pi * (θ / 8) + Real.pi by ring,
          Real.cos_add_pi]
      have hu1 : invBranch lam (u1 0) θ = θ / 8 := by simp [invBranch_apply, u1, lam]
      have hu4 : invBranch lam (u4 0) θ = 1 / 2 + θ / 8 := by
        simp [invBranch_apply, u4, lam]; ring
      have hs_word (w : Fin 1 → Fin lam) : fixedWordSum φ μ lam k w θ =
          iteratedDeriv k φ (invBranch lam (w 0) θ) / (μ * (lam : ℝ) ^ k) := by
        rw [fixedWordSum_apply, Fin.sum_univ_one]
        simp only [Fin.val_zero, zero_add, pow_one]
        rw [show wordPrefix w 1 (by omega) = w from
          funext fun i ↦ wordPrefix_apply w 1 (by omega) i, wordBranch_one]
      rw [hs_word u1, hs_word u4, hu1, hu4]
      simp only [hφ2, hcb, show μ * (lam : ℝ) ^ k = 32 by norm_num [μ, lam, k]]
      rw [show (-4000 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (θ / 8))) / 32 -
          (-4000 * Real.pi ^ 2 * -Real.cos (2 * Real.pi * (θ / 8))) / 32 =
          -(250 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (θ / 8))) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      nlinarith [sq_lt_sq' (by linarith [Real.pi_gt_d2]) Real.pi_gt_d2]
    have htl (u : Fin 1 → Fin lam) :
        |fixedWordSum φ μ lam k u θ - fixedWordSum φ μ lam k (Fin.append u v9) θ| ≤ 56 := by
      rw [fixedWordSum_append φ μ (by norm_num [lam]) u v9 θ, sub_add_cancel_left, abs_neg,
        abs_div, pow_one, show |μ * (lam : ℝ) ^ k| = 32 by norm_num [μ, lam, k]]
      exact (div_le_div_of_nonneg_right ((fixedWordSum_apply .. ▸ abs_sum_div_pow_le
        (by norm_num [μ, lam, k]) (by norm_num) fun _ ↦ hφ2_bd _).trans
        (by norm_num [μ, lam, k] : (40000 : ℝ) / (μ * (lam : ℝ) ^ k - 1) ≤ 1792))
        (by norm_num)).trans (by norm_num)
    linarith [abs_sub_le_of_near (htl u1) (htl u4)]
  · exact (by norm_num [lam] : (1 / 8 : ℝ) = ((lam : ℝ) ^ 1)⁻¹ * 1).trans_le
      (mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr (Finset.card_pos.mpr
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨le_rfl, le_rfl⟩⟩⟩)) (by positivity))
  · rw [sub_self, Real.zero_rpow hγ.1.ne', zero_add, pow_one]
    have hρN : ρ_lam ^ (-(N : ℝ)) ≤ 2 := by
      rw [show ρ_lam ^ (-(N : ℝ)) = (1 - ((lam : ℝ) ^ N)⁻¹)⁻¹ by
        dsimp only [ρ_lam]; rw [← Real.rpow_mul (by norm_num [lam, N]), mul_neg,
          inv_mul_cancel₀ (by norm_num [N]), Real.rpow_neg_one],
        inv_le_comm₀ (by norm_num [lam, N]) (by norm_num)]; norm_num [lam, N]
    exact (mul_lt_mul' ((mul_le_mul_of_nonneg_left hρN (by positivity)).trans_eq
      (by norm_num [C_lit, c_lam]) : C_lit ≤ 1 / 100) hρ.2 (by positivity) (by norm_num)).trans
      (by norm_num)

/-! ### 4. $L^2$-Dolgopyat estimate (Theorem 2.2) and Theorem 1.2(1) non-analytic branch -/

private abbrev WordTriple (lam n frakN : ℕ) :=
  (Fin n → Fin lam) × (Fin n → Fin lam) × (Fin (2 * frakN) → Fin lam)

private abbrev oscTerm (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (h : ℝ → ℂ) {n frakN : ℕ}
    (p : WordTriple lam n frakN) : ℂ :=
  ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * ((wordBirkhoffPhase lam Φ p.1
    (wordBranch lam p.2.2 θ) - wordBirkhoffPhase lam Φ p.2.1 (wordBranch lam p.2.2 θ) : ℝ) : ℂ))
    * h (wordBranch lam (Fin.append p.2.2 p.1) θ) *
    starRingEnd ℂ (h (wordBranch lam (Fin.append p.2.2 p.2.1) θ))

private lemma fixed_L2_sep_term {φ : ℝ → ℝ} {μ : ℝ} (hμ0 : 0 < μ) {lam k n frakN : ℕ}
    (hlam : 2 ≤ lam) (hk : 2 ≤ k) (hφ_cd : ContDiff ℝ k φ) {t ε_raw : ℝ} (ht : 1 ≤ t) (m : ℤ)
    {h : ℝ → ℂ} (hh : ContDiff ℝ 1 h) (htμ : t ^ (1 / 2 : ℝ) ≤ t * μ ^ n)
    (hlam_frakN : (lam : ℝ) ^ frakN ≤ t ^ (1 / (8 * (k : ℝ))))
    (hε : ε_raw ≤ (2 * (k : ℝ) - 1) / (8 * (k : ℝ) ^ 2)) (p : WordTriple lam n frakN)
    (hsep : ∀ θ ∈ Icc (0 : ℝ) 1, ((lam : ℝ) ^ frakN)⁻¹ ≤ |fixedWordSum φ μ lam k p.1
      (wordBranch lam p.2.2 θ) - fixedWordSum φ μ lam k p.2.1 (wordBranch lam p.2.2 θ)|) :
    ‖oscTerm lam (weierstrassPhaseSeq φ μ lam t m) h p‖ ≤
      3 * higherVanDerCorputConst k * (c1NormIcc h) ^ 2 * t ^ (-ε_raw) := by
  let Φ := weierstrassPhaseSeq φ μ lam t m; let c1 := c1NormIcc h; have hc1 := c1NormIcc_nonneg h
  let a := p.1; let b := p.2.1; let c := p.2.2
  let c_val : ℝ := t * μ ^ n * ((lam : ℝ) ^ ((2 * k + 1) * frakN))⁻¹
  let g : ℝ → ℝ := fun θ ↦
    wordBirkhoffPhase lam Φ a (wordBranch lam c θ) - wordBirkhoffPhase lam Φ b (wordBranch lam c θ)
  let χ : ℝ → ℂ := fun θ ↦ h (wordBranch lam (Fin.append c a) θ) *
    starRingEnd ℂ (h (wordBranch lam (Fin.append c b) θ))
  have hwb {len : ℕ} (w : Fin len → Fin lam) : ContDiff ℝ k (wordBirkhoffPhase lam Φ w) :=
    wordBirkhoffPhase_def lam Φ w ▸ ContDiff.sum fun _ _ ↦
      (weierstrassPhaseSeq_contDiff φ μ lam t m hφ_cd _).comp (contDiff_wordBranch lam _)
  have hw (w : Fin n → Fin lam) : ContDiff ℝ k (fun x ↦
      wordBirkhoffPhase lam Φ w (wordBranch lam c x)) := (hwb w).comp (contDiff_wordBranch lam c)
  have hχcd : ContDiff ℝ 1 χ := (hh.comp (contDiff_wordBranch lam _)).mul
    (Complex.conjCLE.contDiff.comp (hh.comp (contDiff_wordBranch lam _)))
  have hg_ge (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : c_val ≤ |iteratedDeriv k g θ| := by
    have hm (w : Fin n → Fin lam) : iteratedDeriv k (wordBirkhoffPhase lam Φ w)
        (wordBranch lam c θ) = t * μ ^ n * fixedWordSum φ μ lam k w (wordBranch lam c θ) := by
      rw [← inv_mul_iteratedDeriv_wordBirkhoffPhase_eq_fixedWordSum φ μ hμ0.ne' lam t
        (by linarith) m hk hφ_cd w _, mul_inv_cancel_left₀ (by positivity)]
    change _ ≤ |iteratedDeriv k (fun x ↦ _) θ|
    rw [iteratedDeriv_fun_sub (x := θ) (hw a).contDiffAt (hw b).contDiffAt,
      iteratedDeriv_wordBranch_comp lam c (hwb a) θ, iteratedDeriv_wordBranch_comp lam c (hwb b) θ,
      hm a, hm b, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by positivity :
        0 < ((lam : ℝ) ^ _)⁻¹), abs_of_pos (by positivity : 0 < t * μ ^ n), show c_val =
        ((lam : ℝ) ^ (2 * frakN * k))⁻¹ * (t * μ ^ n * ((lam : ℝ) ^ frakN)⁻¹) by
          dsimp only [c_val]; rw [show (2 * k + 1) * frakN = 2 * frakN * k + frakN by ring,
            pow_add, mul_inv]; ring]
    gcongr; exact hsep θ hθ
  have hb0 {len : ℕ} (w : Fin len → Fin lam) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
      ‖h (wordBranch lam w θ)‖ ≤ c1 := (norm_le_supNormIcc hh.continuous.continuousOn
    (wordBranch_mem_Icc lam (by omega) w hθ)).trans (supNormIcc_le_c1NormIcc h)
  have hχ_bd : ‖χ 1‖ + ∫ θ in (0 : ℝ)..1, ‖deriv χ θ‖ ≤ 3 * c1 ^ 2 := by
    have hχ1 : ‖χ 1‖ ≤ c1 ^ 2 := by
      rw [show ‖χ 1‖ = _ * _ from norm_mul _ _, RCLike.norm_conj, sq]
      exact mul_le_mul (hb0 _ ⟨zero_le_one, le_rfl⟩) (hb0 _ ⟨zero_le_one, le_rfl⟩)
        (norm_nonneg _) hc1
    have hderiv (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : ‖deriv χ θ‖ ≤ 2 * c1 ^ 2 := by
      have hdχ : HasDerivAt χ _ θ := (hasDerivAt_comp_wordBranch lam (Fin.append c a)
        ((hh.differentiable one_ne_zero _).hasDerivAt (x := wordBranch lam _ θ))).mul
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_comp_wordBranch lam
        (Fin.append c b) ((hh.differentiable one_ne_zero _).hasDerivAt (x := wordBranch lam _ θ))))
      have hb1 (w : Fin (2 * frakN + n) → Fin lam) :
          ‖((lam : ℝ) ^ (2 * frakN + n))⁻¹ • deriv h (wordBranch lam w θ)‖ ≤ c1 :=
        (norm_smul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (by
          rw [Real.norm_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_cast; omega)))).trans
          ((norm_le_supNormIcc (hh.continuous_deriv le_rfl).continuousOn
            (wordBranch_mem_Icc lam (by omega) w hθ)).trans (supNormIcc_deriv_le_c1NormIcc h)))
      rw [hdχ.deriv]
      refine (norm_add_le _ _).trans ((add_le_add (b := c1 ^ 2) (d := c1 ^ 2) ?_ ?_).trans_eq
        (by ring))
      · rw [norm_mul, RCLike.norm_conj, sq]; exact mul_le_mul (hb1 _) (hb0 _ hθ) (norm_nonneg _) hc1
      · simp only [norm_mul, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, RCLike.norm_conj,
          sq]; exact mul_le_mul (hb0 _ hθ) (hb1 _) (norm_nonneg _) hc1
    linarith [hχ1, (intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hχcd.continuous_deriv le_rfl).norm.intervalIntegrable 0 1) intervalIntegrable_const
      hderiv).trans_eq (by rw [intervalIntegral.integral_const, sub_zero, one_smul])]
  have hc_pow : c_val ^ (-(1 / (k : ℝ))) ≤ t ^ (-ε_raw) := by
    have h1 : (lam : ℝ) ^ ((2 * k + 1) * frakN) ≤ t ^ ((2 * (k : ℝ) + 1) / (8 * (k : ℝ))) := by
      rw [mul_comm (2 * k + 1) frakN, pow_mul]; refine (pow_le_pow_left₀ (by positivity)
        hlam_frakN _).trans_eq ?_; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; push_cast; ring
    have hlow : t ^ ((2 * (k : ℝ) - 1) / (8 * (k : ℝ))) ≤ c_val := (by
      rw [← Real.rpow_add (by linarith)]; congr 1; field_simp; ring :
      t ^ ((2 * (k : ℝ) - 1) / (8 * (k : ℝ))) = t ^ (1 / 2 : ℝ) *
        t ^ (-((2 * (k : ℝ) + 1) / (8 * (k : ℝ))))).trans_le (by
      rw [Real.rpow_neg (by linarith)]
      exact mul_le_mul htμ (inv_anti₀ (by positivity) h1) (by positivity) (by positivity))
    exact ((Real.rpow_le_rpow_of_nonpos (by positivity) hlow (neg_nonpos.mpr
      (by positivity))).trans_eq (by rw [← Real.rpow_mul (by linarith)]; congr 1; field_simp)
      ).trans (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hε))
  have hvdc := MeasureTheory.norm_integral_mul_exp_I_le_of_two_le_iteratedDeriv_ge hk zero_le_one
    (by positivity : 0 < c_val) one_ne_zero ((hw a).sub (hw b)) hg_ge hχcd
  rw [show oscTerm lam Φ h p = ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * ((1 * g θ : ℝ) : ℂ)) *
    χ θ from intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [g, χ]; rw [one_mul, mul_assoc]]
  rw [abs_one, one_mul] at hvdc
  exact (hvdc.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hc_pow (higherVanDerCorputConst_nonneg k))
    hχ_bd (add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      norm_nonneg _))
    (mul_nonneg (higherVanDerCorputConst_nonneg k) (by positivity)))).trans_eq (by ring)

private lemma fixed_L2_bad_card {φ : ℝ → ℝ} {μ : ℝ} {lam k n frakN : ℕ} {Mk1 ρ_lam γ C_lam : ℝ}
    (hlam : 2 ≤ lam) (hμlam : 2 ≤ μ * (lam : ℝ) ^ k) (hφ_cd : ContDiff ℝ (k + 1) φ)
    (hMk1_pos : 0 < Mk1) (hMk1 : ∀ x : ℝ, |iteratedDeriv (k + 1) φ x| ≤ Mk1) (hn1 : 1 ≤ n)
    {t ε_raw : ℝ} (ht : 1 ≤ t)
    (hlam_frakN_ge : (lam : ℝ)⁻¹ * t ^ (1 / (8 * (k : ℝ))) ≤ (lam : ℝ) ^ frakN)
    (hρ : ρ_lam ∈ Ioo (0 : ℝ) 1) (hγ_pos : 0 < γ) (hC_lam_nn : 0 ≤ C_lam)
    (htree : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m : ℕ, 1 ≤ m → ∀ u v : ℝ, u ≤ v → ((lam : ℝ) ^ m)⁻¹ *
      ((Finset.univ.filter fun a : Fin m → Fin lam ↦ fixedWordSum φ μ lam k a θ ∈ Icc u v).card :
        ℝ) ≤ C_lam * ((v - u) ^ γ + ρ_lam ^ m))
    (hn_ge : Real.log t / (2 * |Real.log μ|) - 1 ≤ n) (hε1 : ε_raw ≤ γ / (8 * (k : ℝ)))
    (hε2 : ε_raw ≤ -Real.log ρ_lam / (2 * |Real.log μ|)) (P_bad : Finset (WordTriple lam n frakN))
    (hP_bad : ∀ p ∈ P_bad, ¬ ∀ θ ∈ Icc (0 : ℝ) 1, ((lam : ℝ) ^ frakN)⁻¹ ≤ |fixedWordSum φ μ lam k
      p.1 (wordBranch lam p.2.2 θ) - fixedWordSum φ μ lam k p.2.1 (wordBranch lam p.2.2 θ)|) :
    ((lam : ℝ) ^ (2 * n + 2 * frakN))⁻¹ * (P_bad.card : ℝ) ≤
      (C_lam * ((2 * (1 + 2 * Mk1)) ^ γ * (lam : ℝ) ^ γ + ρ_lam⁻¹)) * t ^ (-ε_raw) := by
  classical
  let δ := ((lam : ℝ) ^ frakN)⁻¹ + 2 * Mk1 * ((lam : ℝ) ^ (2 * frakN))⁻¹
  have hδ_le : 2 * δ ≤ 2 * (1 + 2 * Mk1) * ((lam : ℝ) ^ frakN)⁻¹ := by
    have : ((lam : ℝ) ^ (2 * frakN))⁻¹ ≤ ((lam : ℝ) ^ frakN)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_cast; omega) (by omega))
    dsimp only [δ]; nlinarith [hMk1_pos.le]
  let filt (bc : (Fin n → Fin lam) × (Fin (2 * frakN) → Fin lam)) := wordFilt φ μ lam k n
    (wordBranch lam bc.2 0) (fixedWordSum φ μ lam k bc.1 (wordBranch lam bc.2 0) - δ)
    (fixedWordSum φ μ lam k bc.1 (wordBranch lam bc.2 0) + δ)
  have hbad_sub (p : WordTriple lam n frakN) (hp : p ∈ P_bad) : p.1 ∈ filt (p.2.1, p.2.2) := by
    have hns := hP_bad p hp; push Not at hns; obtain ⟨θ, hθ, _⟩ := hns
    let x0 := wordBranch lam p.2.2 0; let x1 := wordBranch lam p.2.2 θ
    have hwb : |x1 - x0| ≤ ((lam : ℝ) ^ (2 * frakN))⁻¹ := by
      rw [show x1 - x0 = θ / (lam : ℝ) ^ (2 * frakN) by
        dsimp only [x1, x0]; rw [wordBranch_eq_add _ _ θ, wordBranch_eq_add _ _ 0]; ring,
        abs_div, abs_of_nonneg hθ.1, abs_of_pos (by positivity)]
      exact (div_le_div_of_nonneg_right hθ.2 (by positivity)).trans_eq (one_div _)
    have herr (w : Fin n → Fin lam) := (abs_fixedWordSum_sub_le (by omega) hφ_cd hμlam hMk1_pos.le
      hMk1 w x0 x1).trans (mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hwb)
      hMk1_pos.le)
    have hd := abs_le.mp (show |fixedWordSum φ μ lam k p.1 x0 - fixedWordSum φ μ lam k p.2.1 x0| ≤
      δ by dsimp only [δ]; linarith [abs_sub_le_of_near (herr p.1) (herr p.2.1)])
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by linarith, by linarith⟩⟩
  have hcard_le : P_bad.card ≤ ∑ bc, (filt bc).card := by
    rw [← Fintype.card_coe P_bad]; simp_rw [← Fintype.card_coe]; rw [← Fintype.card_sigma]
    exact Fintype.card_le_of_injective (fun p ↦ ⟨(p.1.2.1, p.1.2.2), ⟨p.1.1, hbad_sub p.1 p.2⟩⟩)
      fun ⟨⟨a₁, _, _⟩, _⟩ ⟨⟨a₂, _, _⟩, _⟩ h ↦ by
        obtain ⟨hbc, ha⟩ := Sigma.ext_iff.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
        obtain rfl : a₁ = a₂ := congrArg Subtype.val (eq_of_heq ha); rfl
  have hterm (bc : (Fin n → Fin lam) × (Fin (2 * frakN) → Fin lam)) :
      ((lam : ℝ) ^ n)⁻¹ * ((filt bc).card : ℝ) ≤
        (C_lam * ((2 * (1 + 2 * Mk1)) ^ γ * (lam : ℝ) ^ γ + ρ_lam⁻¹)) * t ^ (-ε_raw) := by
    let y := fixedWordSum φ μ lam k bc.1 (wordBranch lam bc.2 0)
    have ht1 := htree (wordBranch lam bc.2 0) (wordBranch_mem_Icc lam (by omega) bc.2
      ⟨le_rfl, zero_le_one⟩) n hn1 (y - δ) (y + δ) (by linarith [show 0 ≤ δ by positivity])
    rw [show (y + δ) - (y - δ) = 2 * δ by ring] at ht1
    have h2 : ((lam : ℝ) ^ frakN)⁻¹ ≤ (lam : ℝ) * t ^ (-(1 / (8 * (k : ℝ)))) := by
      rw [Real.rpow_neg (by linarith)]
      exact (inv_anti₀ (by positivity) hlam_frakN_ge).trans_eq (by rw [mul_inv, inv_inv])
    have hpg : (2 * δ) ^ γ ≤ (2 * (1 + 2 * Mk1)) ^ γ * (lam : ℝ) ^ γ * t ^ (-ε_raw) := by
      have h2' : ((lam : ℝ) ^ frakN)⁻¹ ^ γ ≤ (lam : ℝ) ^ γ * t ^ (-ε_raw) :=
        ((Real.rpow_le_rpow (by positivity) h2 hγ_pos.le).trans_eq (by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith)]
          congr 2; ring)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hε1)) (by positivity))
      exact ((Real.rpow_le_rpow (by positivity) hδ_le hγ_pos.le).trans_eq (Real.mul_rpow
        (by positivity) (by positivity))).trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2' (by positivity))
    have hρb : ρ_lam ^ n ≤ ρ_lam⁻¹ * t ^ (-ε_raw) := by
      have hpow : ρ_lam ^ (Real.log t / (2 * |Real.log μ|)) ≤ t ^ (-ε_raw) :=
        rpow_le_rpow_via_log hρ.1 (by linarith) (by
          rw [show Real.log t / (2 * |Real.log μ|) * Real.log ρ_lam =
            Real.log ρ_lam / (2 * |Real.log μ|) * Real.log t by ring]
          exact mul_le_mul_of_nonneg_right (by rw [← neg_neg (Real.log ρ_lam), neg_div]; linarith)
            (Real.log_nonneg ht))
      calc ρ_lam ^ n = ρ_lam ^ (n : ℝ) := (Real.rpow_natCast ρ_lam n).symm
        _ ≤ ρ_lam ^ (Real.log t / (2 * |Real.log μ|) - 1) :=
            Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le hn_ge
        _ = ρ_lam⁻¹ * ρ_lam ^ (Real.log t / (2 * |Real.log μ|)) := by
            rw [Real.rpow_sub hρ.1, Real.rpow_one, div_eq_mul_inv, mul_comm]
        _ ≤ ρ_lam⁻¹ * t ^ (-ε_raw) := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hρ.1.le)
    exact (ht1.trans (mul_le_mul_of_nonneg_left (add_le_add hpg hρb) hC_lam_nn)).trans_eq (by ring)
  calc ((lam : ℝ) ^ (2 * n + 2 * frakN))⁻¹ * (P_bad.card : ℝ)
      ≤ ((lam : ℝ) ^ (n + 2 * frakN))⁻¹ * ∑ bc, ((lam : ℝ) ^ n)⁻¹ * ((filt bc).card : ℝ) := by
        rw [show 2 * n + 2 * frakN = (n + 2 * frakN) + n by omega, pow_add, mul_inv, mul_assoc,
          ← Finset.mul_sum]; gcongr; exact_mod_cast hcard_le
    _ ≤ ((lam : ℝ) ^ (n + 2 * frakN))⁻¹ * ∑ _bc : (Fin n → Fin lam) × (Fin (2 * frakN) → Fin lam),
          (C_lam * ((2 * (1 + 2 * Mk1)) ^ γ * (lam : ℝ) ^ γ + ρ_lam⁻¹)) * t ^ (-ε_raw) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun bc _ ↦ hterm bc) (by positivity)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul]; push_cast
        rw [← pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Uniform polynomial contraction of the iterated twisted transfer operator on `C¹([0, 1], ℂ)`
when `weierstrassFun` is not real-analytic on `ℝ`. -/
theorem fixed_L2_dolgopyat {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ Set.univ)
    (hφ_per : Function.Periodic φ 1) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {lam : ℕ}
    (hlam : 2 ≤ lam) (hW_not_anal : ¬ AnalyticOnNhd ℝ (weierstrassFun φ μ lam) Set.univ) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t : ℝ, 1 ≤ t → ∀ m : ℤ, ∀ h : ℝ → ℂ, ContDiff ℝ 1 h →
      Real.sqrt (∫ θ in (0 : ℝ)..1, ‖iterTwistedTransferOp lam (weierstrassPhaseSeq φ μ lam t m)
        (Nat.floor (Real.log t / (2 * |Real.log μ|))) h θ‖ ^ 2) ≤ C * c1NormIcc h * t ^ (-ε₀) := by
  classical
  obtain ⟨r, hr0⟩ := pow_unbounded_of_one_lt (2 / μ) (Nat.one_lt_cast.mpr (by omega : 1 < lam))
  let k := max 2 r; have hk : 2 ≤ k := le_max_left _ _
  have hμlam : 2 ≤ μ * (lam : ℝ) ^ k := ((div_le_iff₀' hμ0).mp hr0.le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_cast; omega) (le_max_right 2 r)) hμ0.le)
  obtain ⟨Mk, hMk_pos, hMk⟩ := exists_bound_periodic_continuous
    (analyticOnNhd_iteratedDeriv hφ_anal k).continuous (periodic_iteratedDeriv hφ_per k)
  obtain ⟨Mk1, hMk1_pos, hMk1⟩ := exists_bound_periodic_continuous
    (analyticOnNhd_iteratedDeriv hφ_anal (k + 1)).continuous (periodic_iteratedDeriv hφ_per (k + 1))
  obtain ⟨c_lam, hc_pos, hsep_all⟩ :=
    fixed_separation_lemma hφ_anal hφ_per hμ0 hμ1 hlam hk hμlam hW_not_anal
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < c_lam / (16 * Mk))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N, hN_ge, a₀, b₀, hsep⟩ := hsep_all (max 2 N₀)
  obtain ⟨hρ, hγ, _, _, htree⟩ := fixed_tree_lemma hlam hμlam hc_pos (by omega) hsep fun θ _ ↦ by
    rw [one_div, inv_pow] at hN₀; rw [div_eq_mul_inv]
    exact ((mul_le_mul (hMk θ) (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
      ((le_max_right 2 N₀).trans hN_ge))) (by positivity) hMk_pos.le).trans
      (mul_le_mul_of_nonneg_left hN₀.le hMk_pos.le)).trans_eq (by field_simp [hMk_pos.ne'])
  let ρ_lam := (1 - ((lam : ℝ) ^ N)⁻¹) ^ ((N : ℝ)⁻¹)
  let γ := -Real.log (1 - ((lam : ℝ) ^ N)⁻¹) / ((N : ℝ) * Real.log (μ * (lam : ℝ) ^ k))
  let C_lam := max ((c_lam / 8)⁻¹) 1 * ρ_lam ^ (-(N : ℝ))
  have hlogμ_neg := Real.log_neg hμ0 hμ1; have habs_logμ := abs_of_neg hlogμ_neg
  have hlogμ_abs : 0 < 2 * |Real.log μ| := mul_pos two_pos (abs_pos.mpr hlogμ_neg.ne)
  have hloglam_pos : 0 < Real.log (lam : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  let ε_raw := min ((2 * (k : ℝ) - 1) / (8 * (k : ℝ) ^ 2))
    (min (γ / (8 * (k : ℝ))) (-Real.log ρ_lam / (2 * |Real.log μ|)))
  have hε_pos : 0 < ε_raw := lt_min (div_pos (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])
    (by positivity)) (lt_min (div_pos hγ.1 (by positivity))
    (div_pos (neg_pos.mpr (Real.log_neg hρ.1 hρ.2)) hlogμ_abs))
  let ε₀ := ε_raw / 2; let C_sep := 3 * higherVanDerCorputConst k
  let C_bad := C_lam * ((2 * (1 + 2 * Mk1)) ^ γ * (lam : ℝ) ^ γ + ρ_lam⁻¹)
  let C_sq := max 1 (max (C_sep + C_bad) (μ ^ (-2 * ε_raw)))
  refine ⟨ε₀, half_pos hε_pos, Real.sqrt C_sq, Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one
    (le_max_left _ _)), fun t ht m h hh ↦ ?_⟩
  let n : ℕ := Nat.floor (Real.log t / (2 * |Real.log μ|)); have hlogt_nn := Real.log_nonneg ht
  have hsqrt_pow : Real.sqrt (t ^ (-ε_raw)) = t ^ (-ε₀) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith), show (-ε_raw) * (1 / 2 : ℝ) = -ε₀ by ring]
  by_cases hn0 : n = 0
  · have hint : ∫ θ in (0 : ℝ)..1, ‖iterTwistedTransferOp lam
        (weierstrassPhaseSeq φ μ lam t m) n h θ‖ ^ 2 ≤ (c1NormIcc h) ^ 2 :=
      (intervalIntegral.integral_mono_on zero_le_one (((contDiff_iterTwistedTransferOp lam _ n
        (fun j ↦ weierstrassPhaseSeq_contDiff φ μ lam t m (hφ_anal.contDiff (n := 1)) j) hh
        ).continuous.norm.pow 2).intervalIntegrable 0 1) intervalIntegrable_const fun _ hθ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((norm_iterTwistedTransferOp_le lam (by omega) _ n
          hh.continuous.continuousOn hθ).trans (supNormIcc_le_c1NormIcc h)) 2).trans_eq (by simp)
    have ht_lt : t < μ ^ (-2 : ℝ) := by
      rw [← Real.exp_log (by linarith : 0 < t), Real.rpow_def_of_pos hμ0]
      exact Real.exp_lt_exp.mpr (by linarith [(div_lt_one hlogμ_abs).mp (Nat.floor_eq_zero.mp hn0)])
    have hlow : 1 ≤ μ ^ (-2 * ε_raw) * t ^ (-ε_raw) := (by rw [← Real.rpow_add hμ0]; simp :
      (1 : ℝ) = μ ^ (-2 * ε_raw) * μ ^ (2 * ε_raw)).trans_le (mul_le_mul_of_nonneg_left ((by
        rw [← Real.rpow_mul hμ0.le]; norm_num : μ ^ (2 * ε_raw) = (μ ^ (-2 : ℝ)) ^ (-ε_raw)
        ).trans_le (Real.rpow_le_rpow_of_nonpos (by linarith) ht_lt.le (by linarith)))
      (by positivity))
    have hc1n := c1NormIcc_nonneg h
    have hmul := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hlow) hc1n
    rw [Real.sqrt_mul (Real.rpow_nonneg hμ0.le _), hsqrt_pow, mul_left_comm, ← mul_assoc] at hmul
    exact ((Real.sqrt_le_sqrt hint).trans_eq (Real.sqrt_sq hc1n)).trans ((mul_one (c1NormIcc h)
      ).symm.trans_le (hmul.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))))
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let frakN : ℕ := Nat.floor (Real.log t / (8 * (k : ℝ) * Real.log (lam : ℝ)))
    let Φ := weierstrassPhaseSeq φ μ lam t m; let P : Finset (WordTriple lam n frakN) := Finset.univ
    let isSep (p : WordTriple lam n frakN) : Prop := ∀ θ ∈ Icc (0 : ℝ) 1, ((lam : ℝ) ^ frakN)⁻¹ ≤
      |fixedWordSum φ μ lam k p.1 (wordBranch lam p.2.2 θ) -
        fixedWordSum φ μ lam k p.2.1 (wordBranch lam p.2.2 θ)|
    let Psep := P.filter isSep; let Pbad := P.filter fun q ↦ ¬ isSep q
    let invL := ((lam : ℝ) ^ (2 * n + 2 * frakN))⁻¹
    have hsum_bd : ∫ θ in (0 : ℝ)..1, ‖iterTwistedTransferOp lam Φ n h θ‖ ^ 2 ≤
        invL * ∑ p ∈ P, ‖oscTerm lam Φ h p‖ := by
      rw [integral_norm_sq_iterTwistedTransferOp_eq_sum lam (by omega) Φ n frakN (fun j _ ↦
        (weierstrassPhaseSeq_contDiff φ μ lam t m (hφ_anal.contDiff (n := 1)) j
          ).continuous.continuousOn) hh.continuous.continuousOn]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp only [P]; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Complex.re_sum]
      exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
        Finset.sum_le_sum fun _ _ ↦ Complex.re_le_norm _
    have htμ_ge : t ^ (1 / 2 : ℝ) ≤ t * μ ^ n :=
      (by rw [← Real.rpow_add (by linarith)]; norm_num : t ^ (1 / 2 : ℝ) = t ^ (1 : ℝ) *
        t ^ (-(1 / 2 : ℝ))).trans_le (by
        rw [Real.rpow_one, ← Real.rpow_natCast μ n]; refine mul_le_mul_of_nonneg_left
          (rpow_le_rpow_via_log (by linarith) hμ0 ?_) (by linarith)
        have h1 := mul_le_mul_of_nonpos_right (Nat.floor_le (div_nonneg hlogt_nn hlogμ_abs.le))
          hlogμ_neg.le
        rw [habs_logμ, show Real.log t / (2 * -Real.log μ) * Real.log μ = -(1 / 2) * Real.log t by
          field_simp [hlogμ_neg.ne]] at h1; dsimp only [n]; rw [habs_logμ]; linarith)
    have hlam_le : (lam : ℝ) ^ frakN ≤ t ^ (1 / (8 * (k : ℝ))) :=
      (Real.rpow_natCast (lam : ℝ) frakN).symm ▸ rpow_le_rpow_via_log (by positivity) (by linarith)
        ((mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hlogt_nn (by positivity)))
          hloglam_pos.le).trans_eq (by field_simp [hloglam_pos.ne']))
    have hlam_ge : (lam : ℝ)⁻¹ * t ^ (1 / (8 * (k : ℝ))) ≤ (lam : ℝ) ^ frakN := by
      have hlp : (0 : ℝ) < lam := Nat.cast_pos.mpr (by omega)
      rw [inv_mul_le_iff₀ hlp, ← pow_succ', ← Real.rpow_natCast]
      exact rpow_le_rpow_via_log (by linarith) hlp <| (by rw [one_div_mul_eq_div]; field_simp
        [hloglam_pos.ne', (by positivity : (k : ℝ) ≠ 0)] : 1 / (8 * (k : ℝ)) * Real.log t =
          (Real.log t / (8 * (k : ℝ) * Real.log (lam : ℝ))) * Real.log (lam : ℝ)).trans_le
        ((mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le hloglam_pos.le).trans_eq
          (by push_cast; rfl))
    have hsep_sum : invL * ∑ p ∈ Psep, ‖oscTerm lam Φ h p‖ ≤
        C_sep * (c1NormIcc h) ^ 2 * t ^ (-ε_raw) := by
      have h1 : ∑ p ∈ Psep, ‖oscTerm lam Φ h p‖ ≤
          (P.card : ℝ) * (C_sep * (c1NormIcc h) ^ 2 * t ^ (-ε_raw)) :=
        ((Finset.sum_le_sum fun p hp ↦ fixed_L2_sep_term hμ0 hlam hk hφ_anal.contDiff ht m hh
          htμ_ge hlam_le (min_le_left _ _) p (Finset.mem_filter.mp hp).2).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (mul_nonneg (mul_nonneg (mul_nonneg
              (by norm_num) (higherVanDerCorputConst_nonneg k)) (sq_nonneg _)) (by positivity)))
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      simp only [P, invL, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast; rw [← mul_assoc, ← pow_add, ← pow_add, show n + (n + 2 * frakN) =
        2 * n + 2 * frakN by omega, inv_mul_cancel₀ (by positivity), one_mul]
    have hbad_sum : invL * ∑ p ∈ Pbad, ‖oscTerm lam Φ h p‖ ≤
        C_bad * (c1NormIcc h) ^ 2 * t ^ (-ε_raw) := by
      have hbt (p : WordTriple lam n frakN) : ‖oscTerm lam Φ h p‖ ≤ (c1NormIcc h) ^ 2 := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (c1NormIcc h) ^ 2)
          fun θ hθ ↦ ?_).trans_eq (by simp); rw [uIoc_of_le zero_le_one] at hθ
        have hb (w : Fin (2 * frakN + n) → Fin lam) := (norm_le_supNormIcc
          hh.continuous.continuousOn (wordBranch_mem_Icc lam (by omega) w ⟨hθ.1.le, hθ.2⟩)).trans
          (supNormIcc_le_c1NormIcc h)
        rw [norm_mul, norm_mul, show ‖Complex.exp (Complex.I * ((_ : ℝ) : ℂ))‖ = 1 by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I], one_mul, RCLike.norm_conj, sq]
        exact mul_le_mul (hb _) (hb _) (norm_nonneg _) (c1NormIcc_nonneg h)
      exact ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hbt p)
        (by positivity)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc])).trans
        ((mul_le_mul_of_nonneg_right (fixed_L2_bad_card (ε_raw := ε_raw) hlam hμlam
          (hφ_anal.contDiff (n := (k + 1 : ℕ))) hMk1_pos hMk1 hn1 ht hlam_ge hρ hγ.1
          (mul_nonneg (by positivity) (Real.rpow_nonneg hρ.1.le _)) htree
          (Nat.sub_one_lt_floor _).le ((min_le_right _ _).trans (min_le_left _ _))
          ((min_le_right _ _).trans (min_le_right _ _)) Pbad fun p hp ↦
            (Finset.mem_filter.mp hp).2) (sq_nonneg _)).trans_eq (by ring))
    have hint_total : ∫ θ in (0 : ℝ)..1, ‖iterTwistedTransferOp lam Φ n h θ‖ ^ 2 ≤
        C_sq * (c1NormIcc h) ^ 2 * t ^ (-ε_raw) := by
      have hsp := congrArg (invL * ·) (Finset.sum_filter_add_sum_filter_not P isSep
        fun p ↦ ‖oscTerm lam Φ h p‖); rw [mul_add] at hsp
      exact (hsum_bd.trans_eq hsp.symm).trans ((by linarith [hsep_sum, hbad_sum] :
        _ ≤ (C_sep + C_bad) * (c1NormIcc h) ^ 2 * t ^ (-ε_raw)).trans (by
          gcongr; exact (le_max_left _ _).trans (le_max_right _ _)))
    exact (Real.sqrt_le_sqrt hint_total).trans_eq (by
      rw [Real.sqrt_mul (mul_nonneg (by positivity) (sq_nonneg _)), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (c1NormIcc_nonneg h), hsqrt_pow])

/-- Uniform polynomial decay of Weierstrass oscillatory integrals in `|t| ≥ 1` uniformly over all
Fourier modes `m : ℤ` when `weierstrassFun` is not real-analytic on `ℝ`. -/
theorem main_part1_of_not_analytic {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ Set.univ)
    (hφ_per : Function.Periodic φ 1) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {lam : ℕ}
    (hlam : 2 ≤ lam) (hW_not_anal : ¬ AnalyticOnNhd ℝ (weierstrassFun φ μ lam) Set.univ) :
    ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t : ℝ, 1 ≤ |t| → ⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))‖ ≤ C * |t| ^ (-β) := by
  obtain ⟨ε₀, hε₀, C, hC, hdol⟩ := fixed_L2_dolgopyat hφ_anal hφ_per hμ0 hμ1 hlam hW_not_anal
  have hc1_one : c1NormIcc (fun _ : ℝ ↦ (1 : ℂ)) = 1 := by
    rw [c1NormIcc_def, supNormIcc_const, norm_one,
      show deriv (fun _ : ℝ ↦ (1 : ℂ)) = fun _ ↦ (0 : ℂ) by ext; simp,
      supNormIcc_const, norm_zero, add_zero]
  have hpos_t (t : ℝ) (ht : 1 ≤ t) (m : ℤ) : ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))‖ ≤ C * t ^ (-ε₀) := by
    rw [intervalIntegral.integral_congr (μ := volume) fun _ _ ↦ mul_comm _ _]
    have h2 := hdol t ht m (fun _ ↦ 1) contDiff_const; rw [hc1_one, mul_one] at h2
    exact (norm_oscIntegral_le_L2_iterTwisted lam (by omega) φ (weierstrassFun φ μ lam) μ
      (weierstrassFun_periodic hφ_per μ lam) (weierstrassFun_continuous hφ_anal.continuous hφ_per
      (by rw [abs_of_pos hμ0]; exact hμ1) lam) hφ_anal.continuous (weierstrassFun_autosimilar
      hφ_anal.continuous hφ_per (by rw [abs_of_pos hμ0]; exact hμ1) lam) t m _).trans h2
  refine ⟨ε₀, hε₀, C, hC, fun t ht ↦ ciSup_le fun m ↦ ?_⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢; exact hpos_t t ht m
  · rw [abs_of_neg ht0] at ht ⊢
    have hconj : star (∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ))
        * Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))) = ∫ θ in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (((-t : ℝ) : ℂ) * weierstrassFun φ μ lam θ)) := by
      change conj _ = _; rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj]; simp only [map_mul, Int.cast_neg,
        Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]
      congr 2 <;> push_cast <;> ring
    rw [← norm_star, hconj]; simpa only [Complex.ofReal_mul] using hpos_t (-t) ht (-m)

end Papers.arxiv_2608_27326
