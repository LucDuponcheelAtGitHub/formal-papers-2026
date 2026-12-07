module
/-
Source paper attribution (adapted work):
Authors: Jinglong Zhao
Title: "Optimal Control Variates for Survey Sampling and Causal Inference"
Source: arXiv:2608.15333 (v2), https://arxiv.org/abs/2608.15333v2
Copyright: Copyright (c) 2026 Jinglong Zhao. Retained under CC BY 4.0.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided on an "AS IS" and "AS AVAILABLE" basis without
  warranties or conditions of any kind (see Section 5 of CC BY 4.0).
Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source paper above. Modifications: translated informal mathematical definitions,
  statements, and proofs into Lean 4 syntax, types, and proof terms.
Non-endorsement: Nothing in this adaptation constitutes or implies permission to assert
  or imply that the original author(s) or licensor endorse, sponsor, or are connected
  with this adaptation or its use.
-/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2608_15333.DependencyNeighborhoodCLT

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance

/-!
# Asymptotic Theory for Plug-in Control Variate Estimators under Dependency Neighborhoods

Unified asymptotic engine for plug-in indicator control variate estimators with `p` control variates
over finite dependency-neighborhood designs, plus a counterexample showing singleton complement
independence alone does not imply asymptotic normality (`arXiv:2608.15333v2`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2608_15333.tendsto_plugInControlVariate_consistency`: consistency under
  `3 * α + 4 * β < 1` (Theorems 1, 3, EC.1).
* `Papers.arxiv_2608_15333.tendsto_plugInControlVariate_variance_sub`: first-order variance
  equivalence `(n : ℝ) * (variance (θPlugIn n) (P n) - variance (θOracle n) (P n)) → 0` under
  `4 * α + 4 * β < 1` (Theorems 1, 3, EC.1).
* `Papers.arxiv_2608_15333.tendstoInDistribution_plugInControlVariate_studentized`: Studentized
  asymptotic normality under `7 * α + 6 * β < 1` (Theorems 1, 3, EC.1).
* `Papers.arxiv_2608_15333.exists_plugInControlVariate_asymptotics_witness`: joint non-vacuity
  witness simultaneously inhabiting all hypotheses of the three asymptotic theorems above.
* `Papers.arxiv_2608_15333.exists_singletonIndep_not_clt_counterexample`: counterexample to the
  CLT under singleton complement independence (`Definition 1` vs `Lemma EC.2`; see
  `Papers/arxiv_2608_15333/README.md` (`## Formalization Notes`)).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15333v2`):
* Theorem 1 (`main.tex:516`), Theorem 3 (`main.tex:1104`), and Theorem EC.1
  (`main.tex:1873`):
  `tendsto_plugInControlVariate_consistency`,
  `tendsto_plugInControlVariate_variance_sub`,
  `tendstoInDistribution_plugInControlVariate_studentized`.

## Formalization notes

* Definition 1 (`main.tex:310`) states singleton neighborhood
  independence `W_i ⊥ {W_j}_{j ∉ N_i}` alone, whereas Lemma EC.2
  (`main.tex:2201`) and Claim 3 of Theorems 1, 3, and EC.1
  require pairwise neighborhood independence `(W_i, W_j) ⊥ {W_k}_{k ∉ N_i ∪ N_j}`; see
  `exists_singletonIndep_not_clt_counterexample` and
  `Papers/arxiv_2608_15333/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_15333

private lemma tendsto_natCast_rpow_atTop_nhds_zero {c : ℝ} (hc : c < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ c) atTop (𝓝 0) :=
  neg_neg c ▸ (tendsto_rpow_neg_atTop (neg_pos.mpr hc)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_linComb_rpow_zero {C1 C2 e1 e2 : ℝ} (h1 : e1 < 0) (h2 : e2 < 0) :
    Tendsto (fun n : ℕ ↦ C1 * (n : ℝ) ^ e1 + C2 * (n : ℝ) ^ e2) atTop (𝓝 0) := by
  simpa using ((tendsto_natCast_rpow_atTop_nhds_zero h1).const_mul C1).add
    ((tendsto_natCast_rpow_atTop_nhds_zero h2).const_mul C2)

private lemma tendsto_zero_of_eventually_abs_le {f g : ℕ → ℝ}
    (hfg : ∀ᶠ n in atTop, |f n| ≤ g n) (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hfg.mono fun n hn ↦ (Real.norm_eq_abs (f n)).trans_le hn)

private lemma tendsto_measureReal_of_eventually_empty {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {s : (n : ℕ) → Set (Ω n)} (h : ∀ᶠ n in atTop, ∀ ω, ω ∉ s n) :
    Tendsto (fun n ↦ (P n).real (s n)) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' <| h.mono fun n hn ↦
    ((congrArg (P n).real (eq_empty_of_forall_notMem hn)).trans measureReal_empty).symm

private lemma mul_rpow_sub_one {x : ℝ} (hx : 0 < x) (e : ℝ) : x * x ^ (e - 2) = x ^ (e - 1) := by
  nth_rw 1 [← rpow_one x]; rw [← rpow_add hx]; congr 1; ring

private lemma sq_rpow {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← rpow_natCast, ← rpow_mul hx]; congr 1; ring

private lemma measureReal_abs_ge_le_div_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ (f ω) ^ 2) P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |f ω|} ≤ (∫ ω, (f ω) ^ 2 ∂P) / ε ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hε), ← smul_eq_mul, ← setIntegral_const]
  exact (setIntegral_mono_on integrableOn_const hf_int.integrableOn
    (measurableSet_le measurable_const (continuous_abs.measurable.comp hf)) fun ω hω ↦
    sq_abs (f ω) ▸ pow_le_pow_left₀ hε.le hω 2).trans
    (setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _))

private lemma memLp_two_of_measurable_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {M : ℝ} (hf : Measurable f) (hM : ∀ ω, |f ω| ≤ M) :
    MemLp f 2 P :=
  memLp_of_bounded (Eventually.of_forall fun ω ↦ abs_le.mp (hM ω)) hf.aestronglyMeasurable 2

private lemma meas_lin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ξ : ι → Ω → ℝ} {N : ι → Finset ι} (hdep : HasDependencyNeighborhoods P ξ N)
    (u : ι → ℝ) : Measurable (fun ω ↦ ∑ i : ι, u i * ξ i ω) :=
  Finset.measurable_sum _ fun i _ ↦ (hdep.measurable i).const_mul (u i)

private lemma abs_lin_le {Ω ι : Type*} [Fintype ι] {ξ : ι → Ω → ℝ} (hbdd : ∀ i ω, |ξ i ω| ≤ 1)
    (u : ι → ℝ) (ω : Ω) : |∑ i : ι, u i * ξ i ω| ≤ ∑ i : ι, |u i| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hbdd i ω)

private lemma card_nbhd_le_max {ι : Type*} {N : ι → Finset ι} {d_bar x α : ℝ} (hx : 0 ≤ x)
    (h : ∀ i, ((N i).card : ℝ) ≤ d_bar * x ^ α) (i : ι) : ((N i).card : ℝ) ≤ max 0 d_bar * x ^ α :=
  (h i).trans (mul_le_mul_of_nonneg_right (le_max_right 0 d_bar) (rpow_nonneg hx α))

private lemma integrable_mul3_lin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {N : ι → Finset ι}
    (hdep : HasDependencyNeighborhoods P ξ N) (hbdd : ∀ i ω, |ξ i ω| ≤ 1)
    (c : ℝ) (u v w : ι → ℝ) :
    Integrable (fun ω ↦ c * ((∑ i, u i * ξ i ω) * (∑ j, v j * ξ j ω) * (∑ k, w k * ξ k ω))) P :=
  ((memLp_two_of_measurable_bdd (((meas_lin hdep u).mul (meas_lin hdep v)).mul (meas_lin hdep w))
    (M := (∑ i, |u i|) * (∑ j, |v j|) * (∑ k, |w k|)) fun ω ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (abs_lin_le hbdd u ω) (abs_lin_le hbdd v ω) (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (abs_lin_le hbdd w ω) (abs_nonneg _)
        (by positivity)).integrable one_le_two).const_mul c

private lemma abs_oracleWeight_le {p : ℕ} {ι : Type*} {wθ : ι → ℝ} {wX : Fin p → ι → ℝ}
    {γOpt : Fin p → ℝ} {n : ℕ} {α β Cθ CX Cγ : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    (hwθ : ∀ i, |wθ i| ≤ Cθ * (n : ℝ) ^ β) (hwX : ∀ r i, |wX r i| ≤ CX)
    (hγOpt : ∀ r, |γOpt r| ≤ Cγ * (n : ℝ) ^ (α / 2 + β)) (i : ι) :
    |wθ i - ∑ r : Fin p, γOpt r * wX r i| ≤
      (max 0 Cθ + (p : ℝ) * max 0 Cγ * max 0 CX) * (n : ℝ) ^ (α / 2 + β) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := zero_le_one.trans hn1
  have h1 : |wθ i| ≤ max 0 Cθ * (n : ℝ) ^ (α / 2 + β) :=
    (hwθ i).trans <| (mul_le_mul_of_nonneg_right (le_max_right 0 Cθ) (rpow_nonneg hn0 β)).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by linarith)) (le_max_left 0 Cθ))
  have h2 : |∑ r : Fin p, γOpt r * wX r i| ≤
      (p : ℝ) * max 0 Cγ * max 0 CX * (n : ℝ) ^ (α / 2 + β) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin p, |γOpt r * wX r i|
        ≤ ∑ _r : Fin p, (max 0 Cγ * (n : ℝ) ^ (α / 2 + β)) * max 0 CX :=
          Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul]
            exact mul_le_mul ((hγOpt r).trans (mul_le_mul_of_nonneg_right (le_max_right 0 Cγ)
              (rpow_nonneg hn0 _))) ((hwX r i).trans (le_max_right 0 CX)) (abs_nonneg _)
              (mul_nonneg (le_max_left 0 Cγ) (rpow_nonneg hn0 _))
      _ = (p : ℝ) * max 0 Cγ * max 0 CX * (n : ℝ) ^ (α / 2 + β) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (abs_sub _ _).trans (by linarith)

private lemma single_step_oracle_mean_var {n : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {N : ι → Finset ι}
    {θ : ℝ} {θOracle : Ω → ℝ} {u : ι → ℝ} (hdep : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hbdd : ∀ i ω, |ξ i ω| ≤ 1)
    (horacle : ∀ ω, θOracle ω - θ = (1 / (n : ℝ)) * ∑ i : ι, u i * ξ i ω) :
    Measurable (fun ω ↦ θOracle ω - θ) ∧ MemLp (fun ω ↦ θOracle ω - θ) 2 P ∧ MemLp θOracle 2 P ∧
      ∫ ω, (θOracle ω - θ) ∂P = 0 ∧ variance θOracle P = ∫ ω, (θOracle ω - θ) ^ 2 ∂P := by
  have hm_sub : Measurable (fun ω ↦ θOracle ω - θ) :=
    funext horacle ▸ (meas_lin hdep u).const_mul _
  have hsub_lp : MemLp (fun ω ↦ θOracle ω - θ) 2 P :=
    memLp_two_of_measurable_bdd hm_sub (M := |1 / (n : ℝ)| * ∑ i, |u i|) fun ω ↦ by
      rw [horacle ω, abs_mul]; exact mul_le_mul_of_nonneg_left (abs_lin_le hbdd u ω) (abs_nonneg _)
  have hshift : θOracle = fun ω ↦ (θOracle ω - θ) + θ := by ext ω; ring
  have hm0 : ∫ ω, (θOracle ω - θ) ∂P = 0 := by
    simp_rw [horacle]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      (Integrable.of_bound (hdep.measurable i).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hbdd i ω))).const_mul (u i)]
    simp_rw [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero, mul_zero]
  refine ⟨hm_sub, hsub_lp, hshift ▸ hsub_lp.add (memLp_const θ), hm0, ?_⟩
  nth_rw 1 [hshift]
  rw [variance_add_const hm_sub.aestronglyMeasurable θ,
    variance_of_integral_eq_zero hm_sub.aemeasurable hm0]

private lemma single_step_plugIn_sub_oracle_sq_le {p K n : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ}
    {N : ι → Finset ι} {θOracle θPlugIn : Ω → ℝ} {XCentered : Fin p → Ω → ℝ} {γOpt : Fin p → ℝ}
    {γHat : Fin p → Ω → ℝ} {wX wZ : Fin p → ι → ℝ} {α β d_bar CX CZ : ℝ} (hn : 0 < n)
    (hcard_ι : (Fintype.card ι : ℝ) ≤ (K : ℝ) * (n : ℝ)) (hdep : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hbdd : ∀ i ω, |ξ i ω| ≤ 1)
    (hcard_N : ∀ i, ((N i).card : ℝ) ≤ d_bar * (n : ℝ) ^ α) (hwX : ∀ r i, |wX r i| ≤ CX)
    (hwZ : ∀ r i, |wZ r i| ≤ CZ * (n : ℝ) ^ (α + 2 * β - 1))
    (hX : ∀ r ω, XCentered r ω = (1 / (n : ℝ)) * ∑ i : ι, wX r i * ξ i ω)
    (hγ : ∀ r ω, γHat r ω - γOpt r = ∑ i : ι, wZ r i * ξ i ω)
    (hplugIn : ∀ ω, θPlugIn ω = θOracle ω - ∑ r : Fin p, (γHat r ω - γOpt r) * XCentered r ω) :
    Measurable (fun ω ↦ θPlugIn ω - θOracle ω) ∧ MemLp (fun ω ↦ θPlugIn ω - θOracle ω) 2 P ∧
      ∫ ω, (θPlugIn ω - θOracle ω) ^ 2 ∂P ≤
        ((p : ℝ) ^ 2 * 9 * (K : ℝ) ^ 2 * (max 0 d_bar) ^ 2 * (max 0 CZ) ^ 2 * (max 0 CX) ^ 2) *
          (n : ℝ) ^ (4 * α + 4 * β - 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let d' := max 0 d_bar; let CX' := max 0 CX; let CZ' := max 0 CZ
  have hm_γ (r : Fin p) : Measurable (fun ω ↦ γHat r ω - γOpt r) :=
    funext (hγ r) ▸ meas_lin hdep (wZ r)
  have hm_X (r : Fin p) : Measurable (XCentered r) :=
    funext (hX r) ▸ (meas_lin hdep (wX r)).const_mul _
  have hm_Δ : Measurable (fun ω ↦ θPlugIn ω - θOracle ω) := by
    simp_rw [hplugIn, sub_sub_cancel_left]
    exact (Finset.measurable_sum _ fun r _ ↦ (hm_γ r).mul (hm_X r)).neg
  have hbdd_prod (r : Fin p) (ω : Ω) : |(γHat r ω - γOpt r) * XCentered r ω| ≤
      (∑ i, |wZ r i|) * (|1 / (n : ℝ)| * ∑ i, |wX r i|) := by
    rw [abs_mul, hγ r ω, hX r ω, abs_mul]
    exact mul_le_mul (abs_lin_le hbdd (wZ r) ω)
      (mul_le_mul_of_nonneg_left (abs_lin_le hbdd (wX r) ω) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hΔ_lp : MemLp (fun ω ↦ θPlugIn ω - θOracle ω) 2 P :=
    memLp_two_of_measurable_bdd hm_Δ
      (M := ∑ r, (∑ i, |wZ r i|) * (|1 / (n : ℝ)| * ∑ i, |wX r i|)) fun ω ↦ by
        rw [hplugIn ω, sub_sub_cancel_left, abs_neg]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ hbdd_prod r ω)
  refine ⟨hm_Δ, hΔ_lp, ?_⟩
  have hterm_int (r : Fin p) :
      Integrable (fun ω ↦ (γHat r ω - γOpt r) ^ 2 * (XCentered r ω) ^ 2) P :=
    (memLp_two_of_measurable_bdd ((hm_γ r).mul (hm_X r)) (hbdd_prod r)).integrable_sq.congr
      (Eventually.of_forall fun _ ↦ mul_pow _ _ 2)
  have hcs (ω : Ω) : (θPlugIn ω - θOracle ω) ^ 2 ≤
      (p : ℝ) * ∑ r, (γHat r ω - γOpt r) ^ 2 * (XCentered r ω) ^ 2 := by
    rw [hplugIn ω, sub_sub_cancel_left, neg_sq]
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_pow] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin p ↦ (1 : ℝ)) (fun r ↦ (γHat r ω - γOpt r) * XCentered r ω)
  have hterm_le (r : Fin p) : ∫ ω, (γHat r ω - γOpt r) ^ 2 * (XCentered r ω) ^ 2 ∂P ≤
      (9 * (K : ℝ) ^ 2 * d' ^ 2 * CZ' ^ 2 * CX' ^ 2) * (n : ℝ) ^ (4 * α + 4 * β - 2) := by
    have heq (ω : Ω) : (γHat r ω - γOpt r) ^ 2 * (XCentered r ω) ^ 2 =
        (∑ i, wZ r i * ξ i ω) ^ 2 * (∑ k, (wX r k / (n : ℝ)) * ξ k ω) ^ 2 := by
      rw [hγ r ω, hX r ω, one_div_mul_eq_div, Finset.sum_div]
      congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [heq]
    have hv (i : ι) : |wZ r i| ≤ CZ' * (n : ℝ) ^ (α + 2 * β - 1) :=
      (hwZ r i).trans (mul_le_mul_of_nonneg_right (le_max_right 0 CZ) (rpow_nonneg hn_pos.le _))
    have hw (k : ι) : |wX r k / (n : ℝ)| ≤ CX' / (n : ℝ) := by
      rw [abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right ((hwX r k).trans (le_max_right 0 CX)) hn_pos.le
    refine (hdep.integral_quadrilinear_sq_mul_sq_le hmean hbdd
      (card_nbhd_le_max hn_pos.le hcard_N) hv hw).trans ?_
    have hrpow : ((n : ℝ) ^ α) ^ 2 * ((n : ℝ) ^ (α + 2 * β - 1)) ^ 2 =
        (n : ℝ) ^ (4 * α + 4 * β - 2) := by
      rw [sq_rpow hn_pos.le, sq_rpow hn_pos.le, ← rpow_add hn_pos]; congr 1; ring
    calc 9 * (Fintype.card ι : ℝ) ^ 2 * (d' * (n : ℝ) ^ α) ^ 2 *
            (CZ' * (n : ℝ) ^ (α + 2 * β - 1)) ^ 2 * (CX' / (n : ℝ)) ^ 2
        ≤ 9 * ((K : ℝ) * (n : ℝ)) ^ 2 * (d' * (n : ℝ) ^ α) ^ 2 *
            (CZ' * (n : ℝ) ^ (α + 2 * β - 1)) ^ 2 * (CX' / (n : ℝ)) ^ 2 := by gcongr
      _ = (9 * (K : ℝ) ^ 2 * d' ^ 2 * CZ' ^ 2 * CX' ^ 2) * (n : ℝ) ^ (4 * α + 4 * β - 2) := by
          rw [← hrpow]; field_simp [hn_pos.ne']
  refine (integral_mono hΔ_lp.integrable_sq
    ((integrable_finsetSum _ fun r _ ↦ hterm_int r).const_mul (p : ℝ)) hcs).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun r _ ↦ hterm_int r]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm_le r)
    (Nat.cast_nonneg p)).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

section PublicTheorems

variable {p K : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {ξ : (n : ℕ) → ι n → Ω n → ℝ} {N : (n : ℕ) → ι n → Finset (ι n)}
  {θ : ℕ → ℝ} {θOracle θPlugIn : (n : ℕ) → Ω n → ℝ} {XCentered : (n : ℕ) → Fin p → Ω n → ℝ}
  {γOpt : (n : ℕ) → Fin p → ℝ} {γHat : (n : ℕ) → Fin p → Ω n → ℝ}
  {wθ : (n : ℕ) → ι n → ℝ} {wX wZ : (n : ℕ) → Fin p → ι n → ℝ} {α β d_bar Cθ CX Cγ CZ : ℝ}

/-- **Consistency of plug-in control variate estimators under dependency neighborhoods**:
if `3 * α + 4 * β < 1` (`0 ≤ α`, `0 ≤ β`), then `(P n).real {ω | ε ≤ |θPlugIn n ω - θ n|} → 0`
as `n → ∞` for every `ε > 0`. -/
theorem tendsto_plugInControlVariate_consistency (hα : 0 ≤ α) (hβ : 0 ≤ β) (h34 : 3 * α + 4 * β < 1)
    (hcard_ι : ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ) ≤ (K : ℝ) * (n : ℝ))
    (hdep : ∀ᶠ n in atTop, HasDependencyNeighborhoods (P n) (ξ n) (N n))
    (hmean : ∀ᶠ n in atTop, ∀ i, ∫ ω, ξ n i ω ∂P n = 0)
    (hbdd : ∀ᶠ n in atTop, ∀ i ω, |ξ n i ω| ≤ 1)
    (hcard_N : ∀ᶠ n in atTop, ∀ i, ((N n i).card : ℝ) ≤ d_bar * (n : ℝ) ^ α)
    (hwθ : ∀ᶠ n in atTop, ∀ i, |wθ n i| ≤ Cθ * (n : ℝ) ^ β)
    (hwX : ∀ᶠ n in atTop, ∀ r i, |wX n r i| ≤ CX)
    (hγOpt : ∀ᶠ n in atTop, ∀ r, |γOpt n r| ≤ Cγ * (n : ℝ) ^ (α / 2 + β))
    (hwZ : ∀ᶠ n in atTop, ∀ r i, |wZ n r i| ≤ CZ * (n : ℝ) ^ (α + 2 * β - 1))
    (horacle : ∀ᶠ n in atTop, ∀ ω, θOracle n ω - θ n =
      (1 / (n : ℝ)) * ∑ i, (wθ n i - ∑ r, γOpt n r * wX n r i) * ξ n i ω)
    (hX : ∀ᶠ n in atTop, ∀ r ω, XCentered n r ω = (1 / (n : ℝ)) * ∑ i, wX n r i * ξ n i ω)
    (hγ : ∀ᶠ n in atTop, ∀ r ω, γHat n r ω - γOpt n r = ∑ i, wZ n r i * ξ n i ω)
    (hplugIn : ∀ᶠ n in atTop, ∀ ω,
      θPlugIn n ω = θOracle n ω - ∑ r, (γHat n r ω - γOpt n r) * XCentered n r ω)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤ |θPlugIn n ω - θ n|}) atTop (𝓝 0) := by
  let d' := max 0 d_bar; let Cu := max 0 Cθ + (p : ℝ) * max 0 Cγ * max 0 CX
  let C_or := (K : ℝ) * d' * Cu ^ 2 / (ε / 2) ^ 2
  let C_Δ := ((p : ℝ) ^ 2 * 9 * (K : ℝ) ^ 2 * d' ^ 2 * (max 0 CZ) ^ 2 * (max 0 CX) ^ 2) /
    (ε / 2) ^ 2
  refine tendsto_zero_of_eventually_abs_le ?_ (tendsto_linComb_rpow_zero (C1 := C_or) (C2 := C_Δ)
    (e1 := 2 * α + 2 * β - 1) (e2 := 4 * α + 4 * β - 2) (by linarith) (by linarith))
  filter_upwards [eventually_gt_atTop 0, hcard_ι, hdep, hmean, hbdd, hcard_N, hwθ, hwX, hγOpt, hwZ,
    horacle, hX, hγ, hplugIn] with n hn hcard_ι_n hdep_n hmean_n hbdd_n hcard_N_n hwθ_n hwX_n
    hγOpt_n hwZ_n horacle_n hX_n hγ_n hplugIn_n
  rw [abs_of_nonneg measureReal_nonneg]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hm_or, hor_lp, -, -, -⟩ := single_step_oracle_mean_var hdep_n hmean_n hbdd_n horacle_n
  obtain ⟨hm_Δ, hΔ_lp, hΔ_sq_le⟩ := single_step_plugIn_sub_oracle_sq_le hn hcard_ι_n hdep_n hmean_n
    hbdd_n hcard_N_n hwX_n hwZ_n hX_n hγ_n hplugIn_n
  have hor_prob :
      (P n).real {ω | ε / 2 ≤ |θOracle n ω - θ n|} ≤ C_or * (n : ℝ) ^ (2 * α + 2 * β - 1) := by
    refine (measureReal_abs_ge_le_div_sq hm_or hor_lp.integrable_sq (half_pos hε)).trans ?_
    have heq (ω : Ω n) : (θOracle n ω - θ n) ^ 2 =
        (∑ i, ((wθ n i - ∑ r, γOpt n r * wX n r i) / (n : ℝ)) * ξ n i ω) ^ 2 := by
      rw [horacle_n ω, one_div_mul_eq_div, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hu (i : ι n) : |(wθ n i - ∑ r, γOpt n r * wX n r i) / (n : ℝ)| ≤
        Cu * (n : ℝ) ^ (α / 2 + β) / (n : ℝ) := by
      rw [abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (abs_oracleWeight_le hn hα hwθ_n hwX_n hγOpt_n i) hn_pos.le
    have hsq : ∫ ω, (θOracle n ω - θ n) ^ 2 ∂(P n) ≤
        (K : ℝ) * d' * Cu ^ 2 * (n : ℝ) ^ (2 * α + 2 * β - 1) := by
      simp_rw [heq]
      refine (hdep_n.integral_linear_sq_le hmean_n hbdd_n
        (card_nbhd_le_max hn_pos.le hcard_N_n) hu).trans ?_
      have hrpow : (n : ℝ) ^ α * ((n : ℝ) ^ (α / 2 + β)) ^ 2 / (n : ℝ) =
          (n : ℝ) ^ (2 * α + 2 * β - 1) := by
        rw [sq_rpow hn_pos.le, ← rpow_add hn_pos, ← rpow_sub_one hn_pos.ne']; congr 1; ring
      calc (Fintype.card (ι n) : ℝ) * (d' * (n : ℝ) ^ α) *
              (Cu * (n : ℝ) ^ (α / 2 + β) / (n : ℝ)) ^ 2
          ≤ ((K : ℝ) * (n : ℝ)) * (d' * (n : ℝ) ^ α) *
              (Cu * (n : ℝ) ^ (α / 2 + β) / (n : ℝ)) ^ 2 := by gcongr
        _ = (K : ℝ) * d' * Cu ^ 2 * (n : ℝ) ^ (2 * α + 2 * β - 1) := by
            rw [← hrpow]; field_simp [hn_pos.ne']
    exact (div_le_div_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by dsimp [C_or]; ring)
  have hΔ_prob : (P n).real {ω | ε / 2 ≤ |θPlugIn n ω - θOracle n ω|} ≤
      C_Δ * (n : ℝ) ^ (4 * α + 4 * β - 2) :=
    ((measureReal_abs_ge_le_div_sq hm_Δ hΔ_lp.integrable_sq (half_pos hε)).trans
      (div_le_div_of_nonneg_right hΔ_sq_le (sq_nonneg _))).trans_eq (by dsimp [C_Δ]; ring)
  have htri : {ω | ε ≤ |θPlugIn n ω - θ n|} ⊆
      {ω | ε / 2 ≤ |θOracle n ω - θ n|} ∪ {ω | ε / 2 ≤ |θPlugIn n ω - θOracle n ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢; by_contra! hlt
    linarith [hlt.1, hlt.2, (show |θPlugIn n ω - θ n| ≤
      |θOracle n ω - θ n| + |θPlugIn n ω - θOracle n ω| by
      rw [show θPlugIn n ω - θ n = (θOracle n ω - θ n) + (θPlugIn n ω - θOracle n ω) by ring]
      exact abs_add_le _ _)]
  exact ((measureReal_mono htri).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **First-order asymptotic variance equivalence for plug-in control variate estimators**:
if `4 * α + 4 * β < 1` (`0 ≤ α`, `0 ≤ β`), then
`(n : ℝ) * (variance (θPlugIn n) (P n) - variance (θOracle n) (P n)) → 0` as `n → ∞`. -/
theorem tendsto_plugInControlVariate_variance_sub (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h44 : 4 * α + 4 * β < 1)
    (hcard_ι : ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ) ≤ (K : ℝ) * (n : ℝ))
    (hdep : ∀ᶠ n in atTop, HasDependencyNeighborhoods (P n) (ξ n) (N n))
    (hmean : ∀ᶠ n in atTop, ∀ i, ∫ ω, ξ n i ω ∂P n = 0)
    (hbdd : ∀ᶠ n in atTop, ∀ i ω, |ξ n i ω| ≤ 1)
    (hcard_N : ∀ᶠ n in atTop, ∀ i, ((N n i).card : ℝ) ≤ d_bar * (n : ℝ) ^ α)
    (hwθ : ∀ᶠ n in atTop, ∀ i, |wθ n i| ≤ Cθ * (n : ℝ) ^ β)
    (hwX : ∀ᶠ n in atTop, ∀ r i, |wX n r i| ≤ CX)
    (hγOpt : ∀ᶠ n in atTop, ∀ r, |γOpt n r| ≤ Cγ * (n : ℝ) ^ (α / 2 + β))
    (hwZ : ∀ᶠ n in atTop, ∀ r i, |wZ n r i| ≤ CZ * (n : ℝ) ^ (α + 2 * β - 1))
    (horacle : ∀ᶠ n in atTop, ∀ ω, θOracle n ω - θ n =
      (1 / (n : ℝ)) * ∑ i, (wθ n i - ∑ r, γOpt n r * wX n r i) * ξ n i ω)
    (hX : ∀ᶠ n in atTop, ∀ r ω, XCentered n r ω = (1 / (n : ℝ)) * ∑ i, wX n r i * ξ n i ω)
    (hγ : ∀ᶠ n in atTop, ∀ r ω, γHat n r ω - γOpt n r = ∑ i, wZ n r i * ξ n i ω)
    (hplugIn : ∀ᶠ n in atTop, ∀ ω,
      θPlugIn n ω = θOracle n ω - ∑ r, (γHat n r ω - γOpt n r) * XCentered n r ω) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (variance (θPlugIn n) (P n) - variance (θOracle n) (P n)))
      atTop (𝓝 0) := by
  let d' := max 0 d_bar; let CX' := max 0 CX; let CZ' := max 0 CZ
  let Cu := max 0 Cθ + (p : ℝ) * max 0 Cγ * max 0 CX
  let C_var := (p : ℝ) ^ 2 * 9 * (K : ℝ) ^ 2 * d' ^ 2 * CZ' ^ 2 * CX' ^ 2
  let C_cov := 2 * ((p : ℝ) * 4 * (K : ℝ) * d' ^ 2 * Cu * CZ' * CX')
  refine tendsto_zero_of_eventually_abs_le ?_ (tendsto_linComb_rpow_zero (C1 := C_var) (C2 := C_cov)
    (e1 := 4 * α + 4 * β - 1) (e2 := (7 / 2) * α + 3 * β - 1) (by linarith) (by linarith))
  filter_upwards [eventually_gt_atTop 0, hcard_ι, hdep, hmean, hbdd, hcard_N, hwθ, hwX, hγOpt, hwZ,
    horacle, hX, hγ, hplugIn] with n hn hcard_ι_n hdep_n hmean_n hbdd_n hcard_N_n hwθ_n hwX_n
    hγOpt_n hwZ_n horacle_n hX_n hγ_n hplugIn_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Δ (ω : Ω n) : ℝ := θPlugIn n ω - θOracle n ω
  let u (i : ι n) : ℝ := wθ n i - ∑ r, γOpt n r * wX n r i
  obtain ⟨-, hor_sub_lp, hor_lp, hmean_or_sub, -⟩ :=
    single_step_oracle_mean_var hdep_n hmean_n hbdd_n horacle_n
  obtain ⟨-, hΔ_lp, hΔ_sq_le⟩ := single_step_plugIn_sub_oracle_sq_le hn hcard_ι_n hdep_n hmean_n
    hbdd_n hcard_N_n hwX_n hwZ_n hX_n hγ_n hplugIn_n
  have hvar_decomp : variance (θPlugIn n) (P n) - variance (θOracle n) (P n) =
      variance Δ (P n) + 2 * covariance (θOracle n) Δ (P n) := by
    rw [show θPlugIn n = θOracle n + Δ by ext ω; dsimp [Δ]; ring, variance_add hor_lp hΔ_lp]; ring
  have hvar_Δ_le : (n : ℝ) * |variance Δ (P n)| ≤ C_var * (n : ℝ) ^ (4 * α + 4 * β - 1) := by
    rw [abs_of_nonneg (variance_nonneg Δ (P n))]
    have hle := (variance_le_expectation_sq hΔ_lp.aestronglyMeasurable).trans hΔ_sq_le
    exact (mul_le_mul_of_nonneg_left hle hn_pos.le).trans_eq
      (by rw [mul_left_comm (n : ℝ) C_var, mul_rpow_sub_one hn_pos (4 * α + 4 * β)])
  have hcov_eq : covariance (θOracle n) Δ (P n) = ∫ ω, (θOracle n ω - θ n) * Δ ω ∂(P n) := by
    nth_rw 1 [show θOracle n = fun ω ↦ (θOracle n ω - θ n) + θ n by ext ω; ring]
    rw [covariance_add_const_left (hor_sub_lp.integrable one_le_two) (θ n),
      covariance_eq_sub hor_sub_lp hΔ_lp, hmean_or_sub, zero_mul, sub_zero]; rfl
  have hcov_le : 2 * (n : ℝ) * |covariance (θOracle n) Δ (P n)| ≤
      C_cov * (n : ℝ) ^ ((7 / 2) * α + 3 * β - 1) := by
    let F (r : Fin p) (ω : Ω n) : ℝ := (1 / (n : ℝ) ^ 2) *
      ((∑ i, u i * ξ n i ω) * (∑ j, wZ n r j * ξ n j ω) * (∑ k, wX n r k * ξ n k ω))
    have hprod_eq (ω : Ω n) : (θOracle n ω - θ n) * Δ ω = -∑ r, F r ω := by
      dsimp only [Δ, F]; rw [hplugIn_n ω, sub_sub_cancel_left, mul_neg, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by rw [horacle_n ω, hγ_n r ω, hX_n r ω]; ring
    rw [hcov_eq]; simp_rw [hprod_eq]
    rw [integral_neg, abs_neg, integral_finsetSum _ fun r _ ↦
      integrable_mul3_lin hdep_n hbdd_n _ u (wZ n r) (wX n r)]
    have hr_le (r : Fin p) : |∫ ω, F r ω ∂(P n)| ≤
        (4 * (K : ℝ) * d' ^ 2 * Cu * CZ' * CX') * (n : ℝ) ^ ((7 / 2) * α + 3 * β - 2) := by
      dsimp only [F]
      rw [integral_const_mul, abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hn_pos))]
      have hv (j : ι n) : |wZ n r j| ≤ CZ' * (n : ℝ) ^ (α + 2 * β - 1) :=
        (hwZ_n r j).trans (mul_le_mul_of_nonneg_right (le_max_right 0 CZ) (rpow_nonneg hn_pos.le _))
      have hw (k : ι n) : |wX n r k| ≤ CX' := (hwX_n r k).trans (le_max_right 0 CX)
      refine (mul_le_mul_of_nonneg_left (hdep_n.abs_integral_trilinear_le hmean_n hbdd_n
        (card_nbhd_le_max hn_pos.le hcard_N_n) (abs_oracleWeight_le hn hα hwθ_n hwX_n hγOpt_n) hv
        hw) (by positivity)).trans ?_
      have hrpow : ((n : ℝ) ^ α) ^ 2 * (n : ℝ) ^ (α / 2 + β) * (n : ℝ) ^ (α + 2 * β - 1) / (n : ℝ) =
          (n : ℝ) ^ ((7 / 2) * α + 3 * β - 2) := by
        rw [sq_rpow hn_pos.le, ← rpow_add hn_pos, ← rpow_add hn_pos, ← rpow_sub_one hn_pos.ne']
        congr 1; ring
      calc 1 / (n : ℝ) ^ 2 * (4 * (Fintype.card (ι n) : ℝ) * (d' * (n : ℝ) ^ α) ^ 2 *
              (Cu * (n : ℝ) ^ (α / 2 + β)) * (CZ' * (n : ℝ) ^ (α + 2 * β - 1)) * CX')
          ≤ 1 / (n : ℝ) ^ 2 * (4 * ((K : ℝ) * (n : ℝ)) * (d' * (n : ℝ) ^ α) ^ 2 *
              (Cu * (n : ℝ) ^ (α / 2 + β)) * (CZ' * (n : ℝ) ^ (α + 2 * β - 1)) * CX') := by gcongr
        _ = (4 * (K : ℝ) * d' ^ 2 * Cu * CZ' * CX') * (n : ℝ) ^ ((7 / 2) * α + 3 * β - 2) := by
            rw [← hrpow]; field_simp [hn_pos.ne']
    have hsum_le : |∑ r : Fin p, ∫ ω, F r ω ∂(P n)| ≤ ((p : ℝ) * 4 * (K : ℝ) * d' ^ 2 * Cu * CZ' *
        CX') * (n : ℝ) ^ ((7 / 2) * α + 3 * β - 2) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ hr_le r)).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    rw [show 2 * (n : ℝ) * (((p : ℝ) * 4 * (K : ℝ) * d' ^ 2 * Cu * CZ' * CX') *
        (n : ℝ) ^ ((7 / 2) * α + 3 * β - 2)) =
      C_cov * ((n : ℝ) * (n : ℝ) ^ ((7 / 2) * α + 3 * β - 2)) by dsimp [C_cov]; ring,
      mul_rpow_sub_one hn_pos ((7 / 2) * α + 3 * β)]
  rw [hvar_decomp, abs_mul, abs_of_pos hn_pos]
  have habs : |variance Δ (P n) + 2 * covariance (θOracle n) Δ (P n)| ≤
      |variance Δ (P n)| + 2 * |covariance (θOracle n) Δ (P n)| :=
    (abs_add_le _ _).trans_eq (by congr 1; rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)])
  exact ((mul_le_mul_of_nonneg_left habs hn_pos.le).trans_eq (by ring)).trans
    (add_le_add hvar_Δ_le hcov_le)

/-- **Studentized asymptotic normality for plug-in control variate estimators**:
if `7 * α + 6 * β < 1` (`0 ≤ α`, `0 ≤ β`), each `θPlugIn n` is measurable, and
`c_lo ≤ (n : ℝ) * variance (θOracle n) (P n)` eventually for `c_lo > 0`, then
`(θPlugIn n ω - θ n) / √(variance (θPlugIn n) (P n))` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_plugInControlVariate_studentized {c_lo : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h76 : 7 * α + 6 * β < 1) (hmeas_plugIn : ∀ n, Measurable (θPlugIn n))
    (hcard_ι : ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ) ≤ (K : ℝ) * (n : ℝ))
    (hdep : ∀ᶠ n in atTop, HasDependencyNeighborhoods (P n) (ξ n) (N n))
    (hmean : ∀ᶠ n in atTop, ∀ i, ∫ ω, ξ n i ω ∂P n = 0)
    (hbdd : ∀ᶠ n in atTop, ∀ i ω, |ξ n i ω| ≤ 1)
    (hcard_N : ∀ᶠ n in atTop, ∀ i, ((N n i).card : ℝ) ≤ d_bar * (n : ℝ) ^ α)
    (hwθ : ∀ᶠ n in atTop, ∀ i, |wθ n i| ≤ Cθ * (n : ℝ) ^ β)
    (hwX : ∀ᶠ n in atTop, ∀ r i, |wX n r i| ≤ CX)
    (hγOpt : ∀ᶠ n in atTop, ∀ r, |γOpt n r| ≤ Cγ * (n : ℝ) ^ (α / 2 + β))
    (hwZ : ∀ᶠ n in atTop, ∀ r i, |wZ n r i| ≤ CZ * (n : ℝ) ^ (α + 2 * β - 1))
    (horacle : ∀ᶠ n in atTop, ∀ ω, θOracle n ω - θ n =
      (1 / (n : ℝ)) * ∑ i, (wθ n i - ∑ r, γOpt n r * wX n r i) * ξ n i ω)
    (hX : ∀ᶠ n in atTop, ∀ r ω, XCentered n r ω = (1 / (n : ℝ)) * ∑ i, wX n r i * ξ n i ω)
    (hγ : ∀ᶠ n in atTop, ∀ r ω, γHat n r ω - γOpt n r = ∑ i, wZ n r i * ξ n i ω)
    (hplugIn : ∀ᶠ n in atTop, ∀ ω,
      θPlugIn n ω = θOracle n ω - ∑ r, (γHat n r ω - γOpt n r) * XCentered n r ω)
    (hc_lo : 0 < c_lo) (hvar_lo : ∀ᶠ n : ℕ in atTop, c_lo ≤ (n : ℝ) * variance (θOracle n) (P n)) :
    TendstoInDistribution
      (fun n ω ↦ (θPlugIn n ω - θ n) / Real.sqrt (variance (θPlugIn n) (P n)))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  classical
  let d' := max 0 d_bar; let CX' := max 0 CX; let CZ' := max 0 CZ
  let Cu := max 0 Cθ + (p : ℝ) * max 0 Cγ * max 0 CX
  have hd' : 0 ≤ d' := le_max_left 0 d_bar
  have hCu : 0 ≤ Cu := by positivity
  have hvar_or_pos {n : ℕ} (hn : 0 < n) (hv : c_lo ≤ (n : ℝ) * variance (θOracle n) (P n)) :
      0 < variance (θOracle n) (P n) :=
    (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hn)).mp (hc_lo.trans_le hv)
  let ξTilde (n : ℕ) (i : ι n) (ω : Ω n) : ℝ :=
    (wθ n i - ∑ r, γOpt n r * wX n r i) * ξ n i ω
  let SOracle (n : ℕ) (ω : Ω n) : ℝ :=
    if HasDependencyNeighborhoods (P n) (ξ n) (N n) then
      (∑ i, ξTilde n i ω) / Real.sqrt (∫ ω', (∑ i, ξTilde n i ω') ^ 2 ∂(P n))
    else 0
  have hSOracle_meas (n : ℕ) : Measurable (SOracle n) := by
    dsimp only [SOracle]; split_ifs with h <;>
      [exact (meas_lin h _).div_const _; exact measurable_const]
  have hSO_ev : ∀ᶠ n : ℕ in atTop,
      ∫ ω', (∑ i, ξTilde n i ω') ^ 2 ∂(P n) = (n : ℝ) ^ 2 * variance (θOracle n) (P n) ∧
        ∀ ω, SOracle n ω = (θOracle n ω - θ n) / Real.sqrt (variance (θOracle n) (P n)) := by
    filter_upwards [eventually_gt_atTop 0, hdep, hmean, hbdd, horacle] with n hn hd hm hb ho
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨-, -, -, -, hvar_eq⟩ := single_step_oracle_mean_var hd hm hb ho
    have hsum (ω : Ω n) : ∑ i, ξTilde n i ω = (n : ℝ) * (θOracle n ω - θ n) := by
      rw [ho ω]; field_simp [hn_pos.ne']; rfl
    have hsig : ∫ ω', (∑ i, ξTilde n i ω') ^ 2 ∂(P n) =
        (n : ℝ) ^ 2 * variance (θOracle n) (P n) := by
      simp_rw [hsum, mul_pow]; rw [integral_const_mul, hvar_eq]
    refine ⟨hsig, fun ω ↦ ?_⟩; dsimp only [SOracle]; split_ifs
    rw [hsum ω, hsig, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le,
      mul_div_mul_left _ _ hn_pos.ne']
  let C1 := d' ^ 2 * (K : ℝ) * Cu ^ 3 / (Real.sqrt c_lo) ^ 3
  let C2 := Real.sqrt 26 * d' ^ ((3 : ℝ) / 2) * Real.sqrt (K : ℝ) * Cu ^ 2 /
    (Real.sqrt Real.pi * c_lo)
  have hSOracle_clt : TendstoInDistribution SOracle atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
    refine tendstoInDistribution_of_wassersteinEDist_one_le hSOracle_meas
      (b := fun n ↦ C1 * (n : ℝ) ^ ((7 / 2) * α + 3 * β - 1 / 2) +
        C2 * (n : ℝ) ^ ((5 / 2) * α + 2 * β - 1 / 2)) ?_
      (tendsto_linComb_rpow_zero (by linarith) (by linarith))
    filter_upwards [eventually_gt_atTop 0, hcard_ι, hdep, hmean, hbdd, hcard_N, hwθ, hwX, hγOpt,
      hSO_ev, hvar_lo] with n hn hcard_ι_n hdep_n hmean_n hbdd_n hcard_N_n hwθ_n hwX_n hγOpt_n
      ⟨hsigma_eq, _⟩ hvar_lo_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [show SOracle n = fun ω ↦
      (∑ i, ξTilde n i ω) / Real.sqrt (∫ ω', (∑ i, ξTilde n i ω') ^ 2 ∂(P n)) by
      ext ω; dsimp only [SOracle]; split_ifs; rfl]
    have hdep_tilde : HasDependencyNeighborhoods (P n) (ξTilde n) (N n) :=
      hdep_n.comp fun _ ↦ measurable_const.mul measurable_id
    have hmean_tilde (i : ι n) : ∫ ω, ξTilde n i ω ∂(P n) = 0 := by
      dsimp only [ξTilde]; rw [integral_const_mul, hmean_n i, mul_zero]
    let M_n := Cu * (n : ℝ) ^ (α / 2 + β)
    have hM_n_nn : 0 ≤ M_n := mul_nonneg hCu (rpow_nonneg hn_pos.le _)
    have hbdd_tilde (i : ι n) (ω : Ω n) : |ξTilde n i ω| ≤ M_n := by
      dsimp only [ξTilde, M_n]; rw [abs_mul]
      exact (mul_le_mul (abs_oracleWeight_le hn hα hwθ_n hwX_n hγOpt_n i) (hbdd_n i ω)
        (abs_nonneg _) hM_n_nn).trans_eq (mul_one _)
    let σ_n := Real.sqrt (∫ ω', (∑ i, ξTilde n i ω') ^ 2 ∂(P n))
    have hσ_int_ge : c_lo * (n : ℝ) ≤ ∫ ω', (∑ i, ξTilde n i ω') ^ 2 ∂(P n) := by
      rw [hsigma_eq]; exact (mul_le_mul_of_nonneg_right hvar_lo_n hn_pos.le).trans_eq (by ring)
    have hσ_sq_ge : c_lo * (n : ℝ) ≤ σ_n ^ 2 := by
      dsimp only [σ_n]; rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hσ_ge : Real.sqrt c_lo * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ σ_n := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hc_lo.le]; exact Real.sqrt_le_sqrt hσ_int_ge
    refine (wassersteinEDist_dependencyNeighborhood_clt hdep_tilde hmean_tilde
      (fun i ↦ MemLp.of_bound (hdep_tilde.measurable i).aestronglyMeasurable M_n
        (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hbdd_tilde i ω)))
      (card_nbhd_le_max hn_pos.le hcard_N_n)
      (lt_of_lt_of_le (by positivity) hσ_ge)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmom (k : ℕ) : ∑ i : ι n, ∫ ω, |ξTilde n i ω| ^ k ∂(P n) ≤
        (K : ℝ) * (n : ℝ) * M_n ^ k := by
      refine ((Finset.sum_le_sum fun i _ ↦ (?_ : _ ≤ M_n ^ k)).trans_eq (by simp)).trans
        (mul_le_mul_of_nonneg_right hcard_ι_n (pow_nonneg hM_n_nn k))
      exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
        (integrable_const (M_n ^ k)) (Eventually.of_forall fun ω ↦
          pow_le_pow_left₀ (abs_nonneg _) (hbdd_tilde i ω) k)).trans_eq (by simp [probReal_univ])
    have hsum_m4 : ∑ i, ∫ ω, (ξTilde n i ω) ^ 4 ∂(P n) ≤ (K : ℝ) * (n : ℝ) * M_n ^ 4 :=
      (Finset.sum_congr rfl fun i _ ↦ congrArg (integral (P n))
        (funext fun ω ↦ (Even.pow_abs (by decide : Even 4) _).symm)).trans_le (hmom 4)
    have hterm1 : (d' * (n : ℝ) ^ α) ^ 2 / σ_n ^ 3 * ∑ i, ∫ ω, |ξTilde n i ω| ^ 3 ∂(P n) ≤
        C1 * (n : ℝ) ^ ((7 / 2) * α + 3 * β - 1 / 2) := by
      refine (mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) hσ_ge 3)) (hmom 3)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
        (by positivity)).trans_eq ?_
      have hrpow : ((n : ℝ) ^ α) ^ 2 * (n : ℝ) * ((n : ℝ) ^ (α / 2 + β)) ^ 3 /
          ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 3 = (n : ℝ) ^ ((7 / 2) * α + 3 * β - 1 / 2) := by
        rw [sq_rpow hn_pos.le, ← rpow_natCast ((n : ℝ) ^ (α / 2 + β)) 3, ← rpow_mul hn_pos.le,
          ← rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)) 3, ← rpow_mul hn_pos.le]
        nth_rw 2 [← rpow_one (n : ℝ)]
        rw [← rpow_add hn_pos, ← rpow_add hn_pos, ← rpow_sub hn_pos]; congr 1; ring
      rw [← hrpow]; dsimp only [C1, M_n]; ring
    have hterm2 : Real.sqrt 26 * (d' * (n : ℝ) ^ α) ^ ((3 : ℝ) / 2) /
          (Real.sqrt Real.pi * σ_n ^ 2) * Real.sqrt (∑ i, ∫ ω, (ξTilde n i ω) ^ 4 ∂(P n)) ≤
        C2 * (n : ℝ) ^ ((5 / 2) * α + 2 * β - 1 / 2) := by
      have hsqrt_m4 : Real.sqrt (∑ i, ∫ ω, (ξTilde n i ω) ^ 4 ∂(P n)) ≤
          Real.sqrt (K : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) * M_n ^ 2 :=
        (Real.sqrt_le_sqrt hsum_m4).trans_eq (by
          rw [show M_n ^ 4 = (M_n ^ 2) ^ 2 by ring,
            Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (K : ℝ) * (n : ℝ)),
            Real.sqrt_mul (Nat.cast_nonneg K), Real.sqrt_eq_rpow (n : ℝ),
            Real.sqrt_sq (sq_nonneg M_n)])
      refine (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hσ_sq_ge (Real.sqrt_nonneg _))) hsqrt_m4
        (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
      have hd_rpow : (d' * (n : ℝ) ^ α) ^ ((3 : ℝ) / 2) =
          d' ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 / 2) * α) := by
        rw [mul_rpow hd' (rpow_nonneg hn_pos.le α), ← rpow_mul hn_pos.le]; congr 2; ring
      have hrpow : (n : ℝ) ^ ((3 / 2) * α) * (n : ℝ) ^ ((1 : ℝ) / 2) *
          ((n : ℝ) ^ (α / 2 + β)) ^ 2 / (n : ℝ) = (n : ℝ) ^ ((5 / 2) * α + 2 * β - 1 / 2) := by
        rw [sq_rpow hn_pos.le, ← rpow_add hn_pos, ← rpow_add hn_pos, ← rpow_sub_one hn_pos.ne']
        congr 1; ring
      rw [hd_rpow, ← hrpow]; dsimp only [C2, M_n]
      field_simp [hn_pos.ne', hc_lo.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    exact add_le_add hterm1 hterm2
  let SPlugInOracle (n : ℕ) (ω : Ω n) : ℝ :=
    (θPlugIn n ω - θ n) / Real.sqrt (variance (θOracle n) (P n))
  have hSPlugInOracle_clt :
      TendstoInDistribution SPlugInOracle atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hSOracle_clt
      (fun n ↦ (((hmeas_plugIn n).sub measurable_const).div_const _).aemeasurable) fun ε hε ↦ ?_
    let C_rem := ((p : ℝ) ^ 2 * 9 * (K : ℝ) ^ 2 * d' ^ 2 * CZ' ^ 2 * CX' ^ 2) / (c_lo * ε ^ 2)
    refine tendsto_zero_of_eventually_abs_le ?_ (by simpa using
      (tendsto_natCast_rpow_atTop_nhds_zero (by linarith : 4 * α + 4 * β - 1 < 0)).const_mul C_rem)
    filter_upwards [eventually_gt_atTop 0, hcard_ι, hdep, hmean, hbdd, hcard_N, hwX, hwZ, hSO_ev,
      hX, hγ, hplugIn, hvar_lo] with n hn hcard_ι_n hdep_n hmean_n hbdd_n hcard_N_n hwX_n hwZ_n
      ⟨_, hSO⟩ hX_n hγ_n hplugIn_n hvar_lo_n
    rw [abs_of_nonneg measureReal_nonneg]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hvar_pos := hvar_or_pos hn hvar_lo_n
    have hdist_eq (ω : Ω n) : dist (SPlugInOracle n ω) (SOracle n ω) =
        |(θPlugIn n ω - θOracle n ω) / Real.sqrt (variance (θOracle n) (P n))| := by
      rw [Real.dist_eq, hSO ω]; dsimp only [SPlugInOracle]; rw [← sub_div]; congr 2; ring
    simp_rw [hdist_eq]
    obtain ⟨hm_Δ, hΔ_lp, hsq_le⟩ := single_step_plugIn_sub_oracle_sq_le hn hcard_ι_n hdep_n hmean_n
      hbdd_n hcard_N_n hwX_n hwZ_n hX_n hγ_n hplugIn_n
    have hdiff_int : Integrable (fun ω ↦
        ((θPlugIn n ω - θOracle n ω) / Real.sqrt (variance (θOracle n) (P n))) ^ 2) (P n) := by
      simp_rw [div_pow]; exact hΔ_lp.integrable_sq.div_const _
    refine (measureReal_abs_ge_le_div_sq (hm_Δ.div_const _) hdiff_int hε).trans ?_
    simp_rw [div_pow, Real.sq_sqrt hvar_pos.le, integral_div]
    have hvar_ge : c_lo / (n : ℝ) ≤ variance (θOracle n) (P n) := by
      rw [div_le_iff₀ hn_pos, mul_comm]; exact hvar_lo_n
    refine (div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hsq_le hvar_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (div_pos hc_lo hn_pos) hvar_ge))
      (sq_nonneg ε)).trans_eq ?_
    rw [show (((p : ℝ) ^ 2 * 9 * (K : ℝ) ^ 2 * d' ^ 2 * CZ' ^ 2 * CX' ^ 2) *
          (n : ℝ) ^ (4 * α + 4 * β - 2)) / (c_lo / (n : ℝ)) / ε ^ 2 =
        C_rem * ((n : ℝ) * (n : ℝ) ^ (4 * α + 4 * β - 2)) by
        dsimp only [C_rem]; field_simp [hc_lo.ne', hn_pos.ne', hε.ne'],
      mul_rpow_sub_one hn_pos (4 * α + 4 * β)]
  have hvar_diff_lim := tendsto_plugInControlVariate_variance_sub hα hβ
    (by linarith : 4 * α + 4 * β < 1) hcard_ι hdep hmean hbdd hcard_N hwθ hwX hγOpt hwZ horacle
    hX hγ hplugIn
  let ρ (n : ℕ) : ℝ := Real.sqrt (variance (θPlugIn n) (P n) / variance (θOracle n) (P n))
  have hratio_lim : Tendsto
      (fun n : ℕ ↦ variance (θPlugIn n) (P n) / variance (θOracle n) (P n)) atTop (𝓝 1) := by
    suffices hsub : Tendsto
        (fun n : ℕ ↦ variance (θPlugIn n) (P n) / variance (θOracle n) (P n) - 1) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsub
    refine tendsto_zero_of_eventually_abs_le (g := fun n ↦
      |(n : ℝ) * (variance (θPlugIn n) (P n) - variance (θOracle n) (P n))| / c_lo) ?_
      (by simpa using hvar_diff_lim.abs.div_const c_lo)
    filter_upwards [eventually_gt_atTop 0, hvar_lo] with n hn hvar_lo_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hvar_pos := hvar_or_pos hn hvar_lo_n
    rw [show variance (θPlugIn n) (P n) / variance (θOracle n) (P n) - 1 =
        ((n : ℝ) * (variance (θPlugIn n) (P n) - variance (θOracle n) (P n))) /
          ((n : ℝ) * variance (θOracle n) (P n)) by field_simp [hn_pos.ne', hvar_pos.ne'],
      abs_div, abs_of_pos (mul_pos hn_pos hvar_pos)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc_lo hvar_lo_n
  have hρ_lim : Tendsto ρ atTop (𝓝 1) :=
    Real.sqrt_one ▸ (Real.continuous_sqrt.tendsto 1).comp hratio_lim
  have hscaled_clt : TendstoInDistribution (fun n ω ↦ SPlugInOracle n ω / ρ n) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 1) := by
    simpa only [show (fun ω' : ℝ ↦ id ω' / (1 : ℝ)) = id by ext; simp] using
      hSPlugInOracle_clt.div_of_tendsto_measure_abs_sub_ge (s := fun n _ ↦ ρ n) one_ne_zero
        (fun _ ↦ aemeasurable_const) fun ε hε ↦ tendsto_measureReal_of_eventually_empty <|
          (hρ_lim.eventually (Metric.ball_mem_nhds 1 hε)).mono fun _ hn _ hge ↦
            not_lt_of_ge hge (Real.dist_eq _ _ ▸ hn)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hscaled_clt
    (fun n ↦ (((hmeas_plugIn n).sub measurable_const).div_const _).aemeasurable) fun _ hε ↦
      tendsto_measureReal_of_eventually_empty ?_
  filter_upwards [eventually_gt_atTop 0, hvar_lo,
    hratio_lim.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n hn hv hrat ω hge
  have hvar_pos := hvar_or_pos hn hv
  have hv_pos : 0 < variance (θPlugIn n) (P n) := by linarith [(lt_div_iff₀ hvar_pos).mp hrat]
  dsimp [SPlugInOracle, ρ] at hge
  rw [Real.sqrt_div hv_pos.le, div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hvar_pos).ne',
    dist_self] at hge
  exact not_le_of_gt hε hge

/-- **Joint non-vacuity witness for plug-in control variate asymptotics**: there exists a
non-degenerate product Bernoulli probability space with `p = 1` control variate, `α = β = 0`,
`c_lo = 1 > 0`, Rademacher `{±1}` innovations, and non-zero weights simultaneously satisfying all
hypotheses of `tendsto_plugInControlVariate_consistency`,
`tendsto_plugInControlVariate_variance_sub`, and
`tendstoInDistribution_plugInControlVariate_studentized`. -/
theorem exists_plugInControlVariate_asymptotics_witness :
    ∃ (p K : ℕ) (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : (n : ℕ) → Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (ι : ℕ → Type) (_ : ∀ n, Fintype (ι n)) (_ : ∀ n, DecidableEq (ι n))
      (ξ : (n : ℕ) → ι n → Ω n → ℝ) (N : (n : ℕ) → ι n → Finset (ι n))
      (θ : ℕ → ℝ) (θOracle θPlugIn : (n : ℕ) → Ω n → ℝ)
      (XCentered : (n : ℕ) → Fin p → Ω n → ℝ)
      (γOpt : (n : ℕ) → Fin p → ℝ) (γHat : (n : ℕ) → Fin p → Ω n → ℝ)
      (wθ : (n : ℕ) → ι n → ℝ) (wX wZ : (n : ℕ) → Fin p → ι n → ℝ)
      (α β d_bar Cθ CX Cγ CZ c_lo : ℝ),
      0 ≤ α ∧ 0 ≤ β ∧
      3 * α + 4 * β < 1 ∧ 4 * α + 4 * β < 1 ∧ 7 * α + 6 * β < 1 ∧
      (∀ n, Measurable (θPlugIn n)) ∧
      (∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ) ≤ (K : ℝ) * (n : ℝ)) ∧
      (∀ᶠ n in atTop, HasDependencyNeighborhoods (P n) (ξ n) (N n)) ∧
      (∀ᶠ n in atTop, ∀ i, ∫ ω, ξ n i ω ∂P n = 0) ∧
      (∀ᶠ n in atTop, ∀ i ω, |ξ n i ω| ≤ 1) ∧
      (∀ᶠ n in atTop, ∀ i, ((N n i).card : ℝ) ≤ d_bar * (n : ℝ) ^ α) ∧
      (∀ᶠ n in atTop, ∀ i, |wθ n i| ≤ Cθ * (n : ℝ) ^ β) ∧
      (∀ᶠ n in atTop, ∀ r i, |wX n r i| ≤ CX) ∧
      (∀ᶠ n in atTop, ∀ r, |γOpt n r| ≤ Cγ * (n : ℝ) ^ (α / 2 + β)) ∧
      (∀ᶠ n in atTop, ∀ r i, |wZ n r i| ≤ CZ * (n : ℝ) ^ (α + 2 * β - 1)) ∧
      (∀ᶠ n in atTop, ∀ ω, θOracle n ω - θ n =
        (1 / (n : ℝ)) * ∑ i, (wθ n i - ∑ r, γOpt n r * wX n r i) * ξ n i ω) ∧
      (∀ᶠ n in atTop, ∀ r ω,
        XCentered n r ω = (1 / (n : ℝ)) * ∑ i, wX n r i * ξ n i ω) ∧
      (∀ᶠ n in atTop, ∀ r ω, γHat n r ω - γOpt n r = ∑ i, wZ n r i * ξ n i ω) ∧
      (∀ᶠ n in atTop, ∀ ω,
        θPlugIn n ω = θOracle n ω - ∑ r, (γHat n r ω - γOpt n r) * XCentered n r ω) ∧
      0 < c_lo ∧
      (∀ᶠ n : ℕ in atTop, c_lo ≤ (n : ℝ) * variance (θOracle n) (P n)) := by
  classical
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let P : (n : ℕ) → Measure (Fin n → Bool) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false pHalf
  let ξ : (n : ℕ) → Fin n → (Fin n → Bool) → ℝ :=
    fun _ i ω ↦ if ω i then 1 else -1
  let N : (n : ℕ) → Fin n → Finset (Fin n) := fun _ i ↦ {i}
  let θ : ℕ → ℝ := fun _ ↦ 1
  let wθ : (n : ℕ) → Fin n → ℝ := fun _ _ ↦ 2
  let wX : (n : ℕ) → Fin 1 → Fin n → ℝ := fun _ _ _ ↦ 1
  let γOpt : (n : ℕ) → Fin 1 → ℝ := fun _ _ ↦ 1
  let wZ : (n : ℕ) → Fin 1 → Fin n → ℝ := fun n _ _ ↦ if n = 0 then 0 else (n : ℝ)⁻¹
  let θOracle : (n : ℕ) → (Fin n → Bool) → ℝ := fun n ω ↦
    θ n + (1 / (n : ℝ)) * ∑ i : Fin n, (wθ n i - ∑ r : Fin 1, γOpt n r * wX n r i) * ξ n i ω
  let XCentered : (n : ℕ) → Fin 1 → (Fin n → Bool) → ℝ := fun n r ω ↦
    (1 / (n : ℝ)) * ∑ i : Fin n, wX n r i * ξ n i ω
  let γHat : (n : ℕ) → Fin 1 → (Fin n → Bool) → ℝ := fun n r ω ↦
    γOpt n r + ∑ i : Fin n, wZ n r i * ξ n i ω
  let θPlugIn : (n : ℕ) → (Fin n → Bool) → ℝ := fun n ω ↦
    θOracle n ω - ∑ r : Fin 1, (γHat n r ω - γOpt n r) * XCentered n r ω
  have hdep_n (n : ℕ) : HasDependencyNeighborhoods (P n) (ξ n) (N n) := by
    have hind : iIndepFun (fun (i : Fin n) (ω : Fin n → Bool) ↦ ω i) (P n) :=
      iIndepFun_pi (μ := fun _ ↦ bernoulliMeasure true false pHalf)
        (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id.aemeasurable)
    exact (HasDependencyNeighborhoods.of_iIndepFun hind measurable_pi_apply).comp
      (fun _ ↦ Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1))
  have hmean_n (n : ℕ) (i : Fin n) : ∫ ω, ξ n i ω ∂(P n) = 0 := by
    have hmp := measurePreserving_eval
      (fun _ : Fin n ↦ (bernoulliMeasure true false pHalf : Measure Bool)) i
    let g : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hcomp : ∫ ω, g (Function.eval i ω) ∂(P n) =
        ∫ b, g b ∂(bernoulliMeasure true false pHalf) := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, hmp.map_eq]
    change ∫ ω, g (Function.eval i ω) ∂(P n) = 0
    rw [hcomp, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) pHalf
        (s := ({true} : Set Bool)) (MeasurableSet.singleton true) rfl (by decide),
      bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) pHalf
        (s := ({false} : Set Bool)) (MeasurableSet.singleton false) (by decide) rfl]
    dsimp only [g]; norm_num [pHalf]
  have hbdd_n (n : ℕ) (i : Fin n) (ω : Fin n → Bool) : |ξ n i ω| ≤ 1 := by
    dsimp only [ξ]; cases ω i <;> norm_num
  have horacle_n (n : ℕ) (ω : Fin n → Bool) :
      θOracle n ω - θ n =
        (1 / (n : ℝ)) * ∑ i : Fin n, (wθ n i - ∑ r : Fin 1, γOpt n r * wX n r i) * ξ n i ω := by
    dsimp only [θOracle]; ring
  refine ⟨1, 1, fun n ↦ Fin n → Bool, fun _ ↦ inferInstance, P, fun _ ↦ inferInstance,
    Fin, fun _ ↦ inferInstance, fun _ ↦ inferInstance, ξ, N, θ, θOracle, θPlugIn,
    XCentered, γOpt, γHat, wθ, wX, wZ, 0, 0, 1, 2, 1, 1, 1, 1,
    le_rfl, le_rfl, by norm_num, by norm_num, by norm_num,
    fun _ ↦ Measurable.of_discrete, ?_, Eventually.of_forall hdep_n,
    Eventually.of_forall hmean_n, Eventually.of_forall hbdd_n, ?_, ?_, ?_, ?_, ?_,
    Eventually.of_forall horacle_n, Eventually.of_forall fun _ _ _ ↦ rfl,
    Eventually.of_forall fun n r ω ↦ by dsimp only [γHat]; ring,
    Eventually.of_forall fun _ _ ↦ rfl, zero_lt_one, ?_⟩
  · exact Eventually.of_forall fun n ↦ by simp
  · exact Eventually.of_forall fun n i ↦ by simp [N]
  · exact Eventually.of_forall fun n i ↦ by dsimp only [wθ]; norm_num
  · exact Eventually.of_forall fun n r i ↦ by dsimp only [wX]; norm_num
  · exact Eventually.of_forall fun n r ↦ by dsimp only [γOpt]; norm_num
  · refine (eventually_gt_atTop 0).mono fun n hn r i ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [wZ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne'), abs_inv, abs_of_pos hn_pos]
    rw [mul_zero, add_zero, zero_sub, Real.rpow_neg_one, one_mul]
  · refine (eventually_gt_atTop 0).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨-, -, -, -, hvar_eq⟩ :=
      single_step_oracle_mean_var (hdep_n n) (hmean_n n) (hbdd_n n) (horacle_n n)
    rw [hvar_eq]
    have hsub_sq (ω : Fin n → Bool) :
        (θOracle n ω - θ n) ^ 2 =
          (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ξ n i ω * ξ n j ω := by
      rw [horacle_n n ω]
      have hcoef (i : Fin n) :
          (wθ n i - ∑ r : Fin 1, γOpt n r * wX n r i) * ξ n i ω = ξ n i ω := by
        dsimp only [wθ, γOpt, wX]; simp; ring
      simp_rw [hcoef, mul_pow, one_div_pow, sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hsub_sq]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ Integrable.of_finite]
    have hcross (i j : Fin n) :
        ∫ ω, ξ n i ω * ξ n j ω ∂(P n) = if i = j then 1 else 0 := by
      split_ifs with hij
      · subst hij
        have hone : (fun ω ↦ ξ n i ω * ξ n i ω) = fun _ ↦ (1 : ℝ) := by
          ext ω; dsimp only [ξ]; cases ω i <;> norm_num
        rw [hone, integral_const, probReal_univ, one_smul]
      · exact (hdep_n n).integral_mul_eq_zero_of_not_mem (hmean_n n i)
          (by simp [N, Ne.symm hij])
    have hrow (i : Fin n) : ∫ ω, ∑ j : Fin n, ξ n i ω * ξ n j ω ∂(P n) = 1 := by
      rw [integral_finsetSum _ fun j _ ↦ Integrable.of_finite]
      simp_rw [hcross]
      simp
    have hsum_cross :
        ∑ i : Fin n, ∫ ω, ∑ j : Fin n, ξ n i ω * ξ n j ω ∂(P n) = (n : ℝ) := by
      simp_rw [hrow]; simp
    rw [hsum_cross]
    field_simp [hn_pos.ne']
    exact le_rfl

end PublicTheorems

private abbrev ceSpace (m : ℕ) : Type := Bool × (Fin (2 * (m + 1)) → Bool)

private def ceMeasure (m : ℕ) : Measure (ceSpace m) :=
  (Fintype.card (ceSpace m) : ℝ≥0∞)⁻¹ • Measure.sum fun ω : ceSpace m ↦ Measure.dirac ω

private lemma ceMeasure_apply (m : ℕ) (s : Set (ceSpace m)) :
    ceMeasure m s = (Fintype.card (ceSpace m) : ℝ≥0∞)⁻¹ * ∑ ω : ceSpace m, s.indicator 1 ω := by
  rw [ceMeasure, smul_apply, smul_eq_mul, Measure.sum_apply_of_countable, tsum_fintype]
  congr 1; exact Finset.sum_congr rfl fun ω _ ↦ Measure.dirac_apply' ω MeasurableSet.of_discrete

private instance instIsProbabilityMeasureCeMeasure (m : ℕ) : IsProbabilityMeasure (ceMeasure m) :=
  ⟨by rw [ceMeasure_apply]; simp only [indicator_univ, Pi.one_apply, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)⟩

private lemma integral_ceMeasure (m : ℕ) (f : ceSpace m → ℝ) :
    ∫ ω, f ω ∂(ceMeasure m) = (1 / (Fintype.card (ceSpace m) : ℝ)) * ∑ ω : ceSpace m, f ω := by
  classical
  rw [integral_fintype Integrable.of_finite]
  have hsingle (ω : ceSpace m) : (ceMeasure m).real {ω} = 1 / (Fintype.card (ceSpace m) : ℝ) := by
    rw [Measure.real, ceMeasure_apply, show ∑ x : ceSpace m,
      ({ω} : Set (ceSpace m)).indicator (1 : ceSpace m → ℝ≥0∞) x = 1 by
      simp only [Set.indicator_apply, mem_singleton_iff, Pi.one_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte], mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  simp_rw [hsingle, smul_eq_mul, ← Finset.mul_sum]

private lemma sum_eq_zero_of_equiv_neg {α : Type*} [Fintype α] (e : Equiv.Perm α) (f : α → ℝ)
    (hf : ∀ x, f (e x) = -f x) : ∑ x : α, f x = 0 := by
  have h := Equiv.sum_comp e f; simp_rw [hf, Finset.sum_neg_distrib] at h; linarith

private def cePairIdx {m : ℕ} (i : Fin (4 * (m + 1))) : Fin (2 * (m + 1)) := ⟨i.1 / 2, by omega⟩

private def ceBit (m : ℕ) (i : Fin (4 * (m + 1))) (ω : ceSpace m) : Bool :=
  if i.1 % 2 = 0 then ω.2 (cePairIdx i) else if ω.1 then !(ω.2 (cePairIdx i)) else ω.2 (cePairIdx i)

private def ceIndicator (m : ℕ) (i : Fin (4 * (m + 1))) (ω : ceSpace m) : ℝ :=
  if ceBit m i ω then 1 else 0

private def ceCentered (m : ℕ) (i : Fin (4 * (m + 1))) (ω : ceSpace m) : ℝ :=
  2 * ceIndicator m i ω - 1

private def ceNbhd (m : ℕ) (i : Fin (4 * (m + 1))) : Finset (Fin (4 * (m + 1))) :=
  Finset.univ.filter fun j ↦ cePairIdx j = cePairIdx i

private def ceFlip {m : ℕ} (r : Fin (2 * (m + 1))) : Equiv.Perm (ceSpace m) where
  toFun ω := (ω.1, Function.update ω.2 r (!(ω.2 r)))
  invFun ω := (ω.1, Function.update ω.2 r (!(ω.2 r)))
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun r' ↦ by dsimp; by_cases h : r' = r <;> simp [h])
  right_inv := fun ⟨_, _⟩ ↦
    Prod.ext rfl (funext fun r' ↦ by dsimp; by_cases h : r' = r <;> simp [h])

private lemma ceBit_ceFlip_same {m : ℕ} (i : Fin (4 * (m + 1))) (ω : ceSpace m) :
    ceBit m i (ceFlip (cePairIdx i) ω) = !(ceBit m i ω) := by
  rcases ω with ⟨s, u⟩; dsimp only [ceBit, ceFlip, Equiv.coe_fn_mk]; rw [Function.update_self]
  by_cases hmod : i.1 % 2 = 0; · simp [hmod]
  · simp only [hmod, ↓reduceIte]; cases s <;> cases u (cePairIdx i) <;> rfl

private lemma ceCentered_neg {m : ℕ} {i j : Fin (4 * (m + 1))} {ω ω' : ceSpace m}
    (h : ceBit m i ω' = !(ceBit m j ω)) : ceCentered m i ω' = -ceCentered m j ω := by
  dsimp only [ceCentered, ceIndicator]; rw [h]; cases ceBit m j ω <;> norm_num

private lemma integral_ceCentered (m : ℕ) (i : Fin (4 * (m + 1))) :
    ∫ ω, ceCentered m i ω ∂(ceMeasure m) = 0 := by
  rw [integral_ceMeasure, sum_eq_zero_of_equiv_neg (ceFlip (cePairIdx i)) _ fun ω ↦
    ceCentered_neg (ceBit_ceFlip_same i ω), mul_zero]

private lemma indepFun_ceIndicator_compl (m : ℕ) (i : Fin (4 * (m + 1))) :
    IndepFun (ceIndicator m i)
      (fun ω (j : {j : Fin (4 * (m + 1)) // j ∉ ceNbhd m i}) ↦ ceIndicator m j.1 ω)
      (ceMeasure m) := by
  classical
  have hceBit (b : Bool) {E : Set (ceSpace m)} (hE : ∀ ω, ceFlip (cePairIdx i) ω ∈ E ↔ ω ∈ E) :
      ceMeasure m (ceBit m i ⁻¹' {b} ∩ E) = 2⁻¹ * ceMeasure m E := by
    have hswap : ∑ ω : ceSpace m, (ceBit m i ⁻¹' {b} ∩ E).indicator (1 : ceSpace m → ℝ≥0∞) ω =
        ∑ ω : ceSpace m, (ceBit m i ⁻¹' {!b} ∩ E).indicator 1 ω := by
      rw [← Equiv.sum_comp (ceFlip (cePairIdx i))]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp only [Set.indicator_apply, mem_inter_iff, mem_preimage, mem_singleton_iff, Pi.one_apply,
        ceBit_ceFlip_same, hE]
      cases ceBit m i ω <;> cases b <;> simp
    have h2 : 2 * ∑ ω : ceSpace m, (ceBit m i ⁻¹' {b} ∩ E).indicator (1 : ceSpace m → ℝ≥0∞) ω =
        ∑ ω : ceSpace m, E.indicator 1 ω := by
      rw [two_mul]; nth_rw 2 [hswap]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp only [Set.indicator_apply, mem_inter_iff, mem_preimage, mem_singleton_iff, Pi.one_apply]
      by_cases hω : ω ∈ E <;> cases ceBit m i ω <;> cases b <;> simp [hω]
    rw [ceMeasure_apply, ceMeasure_apply, ← h2, mul_left_comm (2 : ℝ≥0∞)⁻¹,
      ← mul_assoc (2 : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  let B2 : ceSpace m → ({j : Fin (4 * (m + 1)) // j ∉ ceNbhd m i} → Bool) :=
    fun ω j ↦ ceBit m j.1 ω
  have hB2_inv (ω : ceSpace m) : B2 (ceFlip (cePairIdx i) ω) = B2 ω := by
    ext j; rcases ω with ⟨_, _⟩
    have hj : cePairIdx j.1 ≠ cePairIdx i := by simpa [ceNbhd] using j.2
    dsimp only [B2, ceBit, ceFlip, Equiv.coe_fn_mk]; rw [Function.update_of_ne hj]
  have hind_bool : IndepFun (ceBit m i) B2 (ceMeasure m) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
    have hsingle (b : Bool) : ceMeasure m (ceBit m i ⁻¹' {b} ∩ B2 ⁻¹' t) =
        ceMeasure m (ceBit m i ⁻¹' {b}) * ceMeasure m (B2 ⁻¹' t) := by
      have hb : ceMeasure m (ceBit m i ⁻¹' {b}) = 2⁻¹ := by
        simpa using hceBit b (E := Set.univ) fun _ ↦ Iff.rfl
      rw [hb, hceBit b fun ω ↦ by simp [mem_preimage, hB2_inv]]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · rw [show s = Set.univ by ext b; cases b <;> simp [ht, hf], preimage_univ, univ_inter,
        measure_univ, one_mul]
    · rw [show s = {true} by ext b; cases b <;> simp [ht, hf]]; exact hsingle true
    · rw [show s = {false} by ext b; cases b <;> simp [ht, hf]]; exact hsingle false
    · rw [show s = ∅ by ext b; cases b <;> simp [ht, hf], preimage_empty, empty_inter,
        measure_empty, zero_mul]
  let g1 : Bool → ℝ := fun b ↦ if b then 1 else 0
  let g2 : ({j : Fin (4 * (m + 1)) // j ∉ ceNbhd m i} → Bool) →
      ({j : Fin (4 * (m + 1)) // j ∉ ceNbhd m i} → ℝ) := fun f j ↦ g1 (f j)
  have hg1 : Measurable g1 := Measurable.of_discrete
  exact hind_bool.comp (φ := g1) (ψ := g2) hg1
    (measurable_pi_iff.mpr fun j ↦ hg1.comp (measurable_pi_apply j))

private lemma variance_sum_ceCentered (m : ℕ) :
    variance (fun ω ↦ ∑ i : Fin (4 * (m + 1)), ceCentered m i ω) (ceMeasure m) =
      4 * ((m + 1 : ℕ) : ℝ) := by
  let T (ω : ceSpace m) : ℝ := ∑ i, ceCentered m i ω
  have hmean_T : ∫ ω, T ω ∂(ceMeasure m) = 0 := by
    dsimp only [T]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simp [integral_ceCentered]
  have horth (i j : Fin (4 * (m + 1))) : ∑ ω : ceSpace m, ceCentered m i ω * ceCentered m j ω =
      if i = j then (Fintype.card (ceSpace m) : ℝ) else 0 := by
    split_ifs with hij
    · subst hij; simp [show ∀ ω, ceCentered m i ω * ceCentered m i ω = 1 from fun ω ↦ by
        dsimp only [ceCentered, ceIndicator]; split_ifs <;> norm_num]
    · by_cases hp : cePairIdx i = cePairIdx j
      · let sFlip : Equiv.Perm (ceSpace m) :=
          { toFun := fun ω ↦ (!ω.1, ω.2), invFun := fun ω ↦ (!ω.1, ω.2)
            left_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl
            right_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl }
        refine sum_eq_zero_of_equiv_neg sFlip _ fun ω ↦ ?_
        have hfl (k : Fin (4 * (m + 1))) :
            ceBit m k (sFlip ω) = if k.1 % 2 = 0 then ceBit m k ω else !(ceBit m k ω) := by
          rcases ω with ⟨s, u⟩; dsimp only [ceBit, sFlip, Equiv.coe_fn_mk]
          by_cases hk : k.1 % 2 = 0; · simp [hk]
          · simp only [hk, ↓reduceIte]; cases s <;> cases u (cePairIdx k) <;> rfl
        have hpar : (i.1 % 2 = 0) ↔ ¬(j.1 % 2 = 0) := by
          have := i.2; have := j.2
          have hdiv : i.1 / 2 = j.1 / 2 := Fin.ext_iff.mp hp
          have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
          omega
        by_cases hi : i.1 % 2 = 0
        · have h1 : ceBit m i (sFlip ω) = ceBit m i ω := by simp [hfl, hi]
          have h2 : ceBit m j (sFlip ω) = !(ceBit m j ω) := by simp [hfl, hpar.mp hi]
          rw [show ceCentered m i (sFlip ω) = ceCentered m i ω by
            simp [ceCentered, ceIndicator, h1], ceCentered_neg h2, mul_neg]
        · have hj : j.1 % 2 = 0 := Classical.not_not.mp (mt hpar.mpr hi)
          have h1 : ceBit m i (sFlip ω) = !(ceBit m i ω) := by simp [hfl, hi]
          have h2 : ceBit m j (sFlip ω) = ceBit m j ω := by simp [hfl, hj]
          rw [ceCentered_neg h1, show ceCentered m j (sFlip ω) = ceCentered m j ω by
            simp [ceCentered, ceIndicator, h2], neg_mul]
      · refine sum_eq_zero_of_equiv_neg (ceFlip (cePairIdx i)) _ fun ω ↦ ?_
        have hfix : ceBit m j (ceFlip (cePairIdx i) ω) = ceBit m j ω := by
          rcases ω with ⟨_, _⟩; dsimp only [ceBit, ceFlip, Equiv.coe_fn_mk]
          rw [Function.update_of_ne (Ne.symm hp)]
        rw [ceCentered_neg (ceBit_ceFlip_same i ω), show ceCentered m j (ceFlip (cePairIdx i) ω) =
          ceCentered m j ω by simp [ceCentered, ceIndicator, hfix], neg_mul]
  rw [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable hmean_T, integral_ceMeasure]
  have hsq (ω : ceSpace m) : (T ω) ^ 2 = ∑ i, ∑ j, ceCentered m i ω * ceCentered m j ω := by
    dsimp only [T]; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsq]; rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp_rw [horth]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ceSpace m))]

/-- **Counterexample to asymptotic normality under singleton complement independence alone**:
there exist finite probability spaces `(Ω m, P m)`, `{0, 1}`-valued indicators
`W m : Fin (4 * (m + 1)) → Ω m → ℝ` with marginal expectation `1 / 2`, and reflexive symmetric
neighborhoods `N m` of constant size `2` such that every `W m i` is independent of
`{W m j}_{j ∉ N m i}`, the centered variables `ξ m i ω = 2 * W m i ω - 1` have sum variance
`4 * (m + 1) > 0`, yet the standardized sum equals `0` with probability at least `1 / 2` for every
`m` and therefore fails to converge in distribution to `gaussianReal 0 1`. -/
theorem exists_singletonIndep_not_clt_counterexample :
    ∃ (Ω : ℕ → Type) (_ : ∀ m, MeasurableSpace (Ω m))
      (P : (m : ℕ) → Measure (Ω m)) (_ : ∀ m, IsProbabilityMeasure (P m))
      (W : (m : ℕ) → Fin (4 * (m + 1)) → Ω m → ℝ)
      (N : (m : ℕ) → Fin (4 * (m + 1)) → Finset (Fin (4 * (m + 1)))),
      (∀ m i, Measurable (W m i)) ∧ (∀ m i ω, W m i ω = 0 ∨ W m i ω = 1) ∧
      (∀ m i, ∫ ω, W m i ω ∂(P m) = 1 / 2) ∧ (∀ m i, i ∈ N m i) ∧
      (∀ m i j, j ∈ N m i ↔ i ∈ N m j) ∧ (∀ m i, ((N m i).card : ℝ) = 2) ∧
      (∀ m i, IndepFun (W m i) (fun ω (j : {j // j ∉ N m i}) ↦ W m j.1 ω) (P m)) ∧
      (let ξ := fun m i ω ↦ 2 * W m i ω - 1;
        (∀ m i, ∫ ω, ξ m i ω ∂(P m) = 0) ∧ (∀ m i ω, |ξ m i ω| = 1) ∧
        (∀ m, variance (fun ω ↦ ∑ i, ξ m i ω) (P m) = 4 * ((m + 1 : ℕ) : ℝ)) ∧
        (∀ m, (1 : ℝ) / 2 ≤
          (P m).real {ω |
            (∑ i, ξ m i ω) / Real.sqrt (variance (fun ω' ↦ ∑ i, ξ m i ω') (P m)) = 0}) ∧
        ¬ TendstoInDistribution
          (fun m ω ↦ (∑ i, ξ m i ω) / Real.sqrt (variance (fun ω' ↦ ∑ i, ξ m i ω') (P m)))
          atTop (id : ℝ → ℝ) P (gaussianReal 0 1)) := by
  have hW_int (m : ℕ) (i : Fin (4 * (m + 1))) : ∫ ω, ceIndicator m i ω ∂(ceMeasure m) = 1 / 2 := by
    have h := integral_ceCentered m i; dsimp only [ceCentered] at h
    rw [integral_sub (Integrable.of_finite.const_mul 2) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul] at h
    linarith
  have hcard (m : ℕ) (i : Fin (4 * (m + 1))) : ((ceNbhd m i).card : ℝ) = 2 := by
    let j0 : Fin (4 * (m + 1)) := ⟨2 * (cePairIdx i).1, by omega⟩
    let j1 : Fin (4 * (m + 1)) := ⟨2 * (cePairIdx i).1 + 1, by omega⟩
    have heq : ceNbhd m i = {j0, j1} := by
      ext j; simp only [ceNbhd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, cePairIdx, Fin.ext_iff, j0, j1]; omega
    exact_mod_cast heq ▸ Finset.card_pair (by simp [j0, j1, Fin.ext_iff])
  refine ⟨ceSpace, fun _ ↦ inferInstance, ceMeasure, instIsProbabilityMeasureCeMeasure,
    ceIndicator, ceNbhd, fun _ _ ↦ Measurable.of_discrete,
    fun _ _ _ ↦ by dsimp only [ceIndicator]; split_ifs <;> simp,
    hW_int, fun _ _ ↦ by simp [ceNbhd], fun _ _ _ ↦ by simp [ceNbhd, eq_comm],
    hcard, indepFun_ceIndicator_compl, ?_⟩
  dsimp only
  let S (m : ℕ) (ω : ceSpace m) : ℝ :=
    (∑ i, (2 * ceIndicator m i ω - 1)) /
      Real.sqrt (variance (fun ω' ↦ ∑ i, (2 * ceIndicator m i ω' - 1)) (ceMeasure m))
  have hzero_mass (m : ℕ) : (1 : ℝ) / 2 ≤ (ceMeasure m).real {ω : ceSpace m | S m ω = 0} := by
    classical
    have htrue (u : Fin (2 * (m + 1)) → Bool) : ∑ i, ceCentered m i (true, u) = 0 := by
      let mv (i : Fin (4 * (m + 1))) : Fin (4 * (m + 1)) :=
        ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by have := i.2; split_ifs <;> omega⟩
      let mate : Equiv.Perm (Fin (4 * (m + 1))) :=
        { toFun := mv, invFun := mv
          left_inv := fun i ↦ by have := i.2; ext; dsimp [mv]; split_ifs <;> omega
          right_inv := fun i ↦ by have := i.2; ext; dsimp [mv]; split_ifs <;> omega }
      refine sum_eq_zero_of_equiv_neg mate _ fun i ↦ ceCentered_neg ?_
      have := i.2
      have hp : cePairIdx (mate i) = cePairIdx i := by
        ext; dsimp [cePairIdx, mate, mv]; split_ifs <;> omega
      by_cases h : i.1 % 2 = 0
      · have h' : ¬((mate i).1 % 2 = 0) := by dsimp [mate, mv]; split_ifs; omega
        simp only [ceBit, h, h', ↓reduceIte, hp]
      · have h' : (mate i).1 % 2 = 0 := by dsimp [mate, mv]; split_ifs; omega
        simp only [ceBit, h, h', ↓reduceIte, hp, Bool.not_not]
    have hsub : {ω : ceSpace m | ω.1 = true} ⊆ {ω : ceSpace m | S m ω = 0} := fun ⟨s, u⟩ hs ↦ by
      simp only [Set.mem_ofPred_eq] at hs ⊢; subst hs
      have hz := htrue u; dsimp only [ceCentered] at hz; dsimp [S]; rw [hz, zero_div]
    refine le_trans ?_ (measureReal_mono hsub)
    rw [Measure.real, ceMeasure_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      show ∑ u : Fin (2 * (m + 1)) → Bool,
        ({ω : ceSpace m | ω.1 = true}).indicator (1 : ceSpace m → ℝ≥0∞) (true, u) =
        (Fintype.card (Fin (2 * (m + 1)) → Bool) : ℝ≥0∞) by simp,
      show ∑ u : Fin (2 * (m + 1)) → Bool,
        ({ω : ceSpace m | ω.1 = true}).indicator (1 : ceSpace m → ℝ≥0∞) (false, u) = 0 by simp,
      add_zero, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Fintype.card_prod, Fintype.card_bool]
    push_cast
    field_simp [(Nat.cast_pos (α := ℝ).mpr
      (Fintype.card_pos (α := Fin (2 * (m + 1)) → Bool))).ne']
    exact le_rfl
  refine ⟨integral_ceCentered, fun _ _ _ ↦ by dsimp only [ceIndicator]; split_ifs <;> norm_num,
    variance_sum_ceCentered, hzero_mass, fun hclt ↦ ?_⟩
  let μ : ProbabilityMeasure ℝ := ⟨(gaussianReal 0 1).map (id : ℝ → ℝ),
    ⟨by rw [Measure.map_apply measurable_id MeasurableSet.univ]; simp⟩⟩
  have hnoAtoms : NullSingletonClass (μ : Measure ℝ) :=
    (show (μ : Measure ℝ) = gaussianReal 0 1 by simp [μ]) ▸
      nullSingletonClass_gaussianReal one_ne_zero
  obtain ⟨η, hη_pos, hev⟩ := ProbabilityMeasure.eventually_forall_measureReal_Icc_lt_of_tendsto
    hclt.tendsto (ε := 1 / 4) (by norm_num)
  obtain ⟨m, hm⟩ := hev.exists
  have hm0 := hm 0
  simp only [ProbabilityMeasure.coe_mk, zero_sub, zero_add] at hm0
  rw [Measure.real, Measure.map_apply Measurable.of_discrete measurableSet_Icc, ← Measure.real]
    at hm0
  have hsub0 : {ω : ceSpace m | S m ω = 0} ⊆ S m ⁻¹' Set.Icc (-η) η := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Icc] at hω ⊢
    rw [hω]; exact ⟨by linarith, by linarith⟩
  linarith [(hzero_mass m).trans (measureReal_mono hsub0)]

end Papers.arxiv_2608_15333
