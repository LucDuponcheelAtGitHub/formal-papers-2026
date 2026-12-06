module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2609_16100.Barrier
public import Papers.arxiv_2609_16100.Parameters
public import Papers.arxiv_2609_16100.SmoothApproximation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Barrier Cutoff Parameters and Taylor Truncation Thresholds

This module establishes spectral upper and lower bounds for the modified logarithmic barrier
`barrierPotential` and its degree-`2N` truncation `taylorBarrierPotential`, together with existence
of the cutoff radius `qstar`, level thresholds `0 < a < a'`, `b₁ = a' + 1`, `b₂ = b₁ + 1`, and
truncation degree `1 ≤ N` used to construct the smooth global convex approximation of the barrier
potential discharging Lemma `\label{lem:matrix-poincare}` (Appendix A) of Nikhil Bansal and Yunbum
Kook, *A Simpler Proof of the Matrix Spencer Theorem* (`arXiv:2609.16100`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2609.16100».barrierPotential_le_of_norm_le`: uniform upper bound
  `barrierPotential b α Y ≤ (d : ℝ) * (b * q₀ ^ 2 - α * Real.log (1 - q₀ ^ 2))` on symmetric
  matrices with `‖Y‖ ≤ q₀ < 1`.
- `Papers.«arxiv-2609.16100».exists_harmonic_partial_sum_gt`: divergence of harmonic partial sums
  `∑ k ∈ Finset.Icc 2 N₀, 1 / (k : ℝ)`.
- `Papers.«arxiv-2609.16100».taylorBarrierPotential_gt_of_norm_gt`: lower bound on
  `taylorBarrierPotential N b α Y` when `qstar < ‖Y‖` and `2 ≤ N₀ ≤ N`.
- `Papers.«arxiv-2609.16100».exists_taylor_cutoff_params`: existence of `qstar ∈ (q₀, 1)`,
  thresholds `0 < a < a'`, `b₁ = a' + 1`, `b₂ = b₁ + 1`, and degree `1 ≤ N` satisfying the
  norm-separation, value-error, and Hessian-error bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16100

open Filter Topology
open scoped Matrix.Norms.L2Operator

section BarrierUpperBound

private lemma neg_log_one_sub_sub_le {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    -Real.log (1 - x) - x ≤ -Real.log (1 - y) - y := by
  have h1mx : 0 < 1 - x := by linarith
  have h1my : 0 < 1 - y := by linarith
  have hlog : Real.log ((1 - y) / (1 - x)) ≤ (1 - y) / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1my h1mx)
  rw [Real.log_div h1my.ne' h1mx.ne'] at hlog
  have hfrac : (1 - y) / (1 - x) - 1 ≤ x - y := by
    rw [sub_le_iff_le_add, div_le_iff₀ h1mx]
    have hprod : 0 ≤ x * (y - x) := mul_nonneg hx0 (sub_nonneg.mpr hxy)
    have hid : (x - y + 1) * (1 - x) - (1 - y) = x * (y - x) := by ring
    linarith
  linarith

private lemma barrierPotential_le_sharp {b α q₀ : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ < 1) {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) (hYq₀ : ‖Y‖ ≤ q₀) :
    barrierPotential b α Y ≤
      (d : ℝ) * (b * q₀ ^ 2 + α * (-Real.log (1 - q₀ ^ 2) - q₀ ^ 2)) := by
  have heig : ∀ i : Fin d, |hY.eigenvalues i| ≤ q₀ := fun i ↦
    (abs_eigenvalue_le_l2_opNorm hY i).trans hYq₀
  have heig_sq : ∀ i : Fin d, hY.eigenvalues i ^ 2 ≤ q₀ ^ 2 := fun i ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
  have hq₀2_lt : q₀ ^ 2 < 1 := by nlinarith [hq₀0, hq₀1]
  have htr : (Y * Y).trace = ∑ i : Fin d, hY.eigenvalues i ^ 2 := by
    rw [← sq]
    simpa using hY.trace_pow_eq_sum_eigenvalues_pow 2
  have h1m_pos : ∀ i : Fin d, 0 < 1 - hY.eigenvalues i ^ 2 := fun i ↦ by linarith [heig_sq i]
  have hdet : Real.log (1 - Y * Y).det = ∑ i : Fin d, Real.log (1 - hY.eigenvalues i ^ 2) := by
    rw [det_one_sub_sq_eq_prod hY, Real.log_prod fun i _ ↦ (h1m_pos i).ne']
  have hsplit : barrierPotential b α Y =
      b * (∑ i : Fin d, hY.eigenvalues i ^ 2) +
        α * (∑ i : Fin d, (-Real.log (1 - hY.eigenvalues i ^ 2) - hY.eigenvalues i ^ 2)) := by
    rw [barrierPotential_def, htr, hdet]
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  have hsum1 : ∑ i : Fin d, hY.eigenvalues i ^ 2 ≤ (d : ℝ) * q₀ ^ 2 :=
    calc ∑ i : Fin d, hY.eigenvalues i ^ 2
        ≤ ∑ _i : Fin d, q₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ heig_sq i
      _ = (d : ℝ) * q₀ ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum2 :
      ∑ i : Fin d, (-Real.log (1 - hY.eigenvalues i ^ 2) - hY.eigenvalues i ^ 2) ≤
        (d : ℝ) * (-Real.log (1 - q₀ ^ 2) - q₀ ^ 2) :=
    calc ∑ i : Fin d, (-Real.log (1 - hY.eigenvalues i ^ 2) - hY.eigenvalues i ^ 2)
        ≤ ∑ _i : Fin d, (-Real.log (1 - q₀ ^ 2) - q₀ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ neg_log_one_sub_sub_le (sq_nonneg _) (heig_sq i) hq₀2_lt
      _ = (d : ℝ) * (-Real.log (1 - q₀ ^ 2) - q₀ ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsplit]
  calc b * (∑ i : Fin d, hY.eigenvalues i ^ 2) +
        α * (∑ i : Fin d, (-Real.log (1 - hY.eigenvalues i ^ 2) - hY.eigenvalues i ^ 2))
      ≤ b * ((d : ℝ) * q₀ ^ 2) + α * ((d : ℝ) * (-Real.log (1 - q₀ ^ 2) - q₀ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum1 hb) (mul_le_mul_of_nonneg_left hsum2 hα)
    _ = (d : ℝ) * (b * q₀ ^ 2 + α * (-Real.log (1 - q₀ ^ 2) - q₀ ^ 2)) := by ring

/-- Uniform upper bound on `barrierPotential b α Y` for symmetric matrices `Y` with `‖Y‖ ≤ q₀ < 1`
when `0 ≤ b` and `0 ≤ α`. -/
theorem barrierPotential_le_of_norm_le {b α q₀ : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ < 1) {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) (hYq₀ : ‖Y‖ ≤ q₀) :
    barrierPotential b α Y ≤ (d : ℝ) * (b * q₀ ^ 2 - α * Real.log (1 - q₀ ^ 2)) := by
  refine (barrierPotential_le_sharp hb hα hq₀0 hq₀1 hY hYq₀).trans ?_
  have hdiff :
      (d : ℝ) * (b * q₀ ^ 2 - α * Real.log (1 - q₀ ^ 2)) -
        (d : ℝ) * (b * q₀ ^ 2 + α * (-Real.log (1 - q₀ ^ 2) - q₀ ^ 2)) =
        (d : ℝ) * α * q₀ ^ 2 := by ring
  have hnonneg : 0 ≤ (d : ℝ) * α * q₀ ^ 2 := by positivity
  linarith

end BarrierUpperBound

section TaylorLowerBound

private lemma sum_range_one_div_succ_eq_sum_Icc {n : ℕ} (hn : 2 ≤ n) :
    (∑ i ∈ Finset.range n, (1 / (i + 1) : ℝ)) = 1 + ∑ k ∈ Finset.Icc 2 n, (1 / (k : ℝ)) := by
  have hbij : (∑ i ∈ Finset.range n, (1 / (i + 1) : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) :=
    Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := (Finset.mem_Icc.mp hk).1; omega⟩)
      (fun _ _ ↦ by rw [Nat.cast_add, Nat.cast_one])
  rw [hbij, show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) from by ext k; simp; omega,
    Finset.sum_insert (by simp), Nat.cast_one, div_one]

/-- Existence of a harmonic partial sum over `[2, N₀]` exceeding an arbitrary threshold `M`. -/
theorem exists_harmonic_partial_sum_gt (M : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ M < ∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ :=
    (Filter.tendsto_atTop_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop) (M + 2)
  refine ⟨max 2 N₁, le_max_left 2 N₁, ?_⟩
  have hle := hN₁ (max 2 N₁) (le_max_right 2 N₁)
  rw [sum_range_one_div_succ_eq_sum_Icc (le_max_left 2 N₁)] at hle
  linarith

private lemma exists_abs_eigenvalue_gt_of_lt_opNorm {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < ‖Y‖) :
    ∃ a : Fin d, q < |hY.eigenvalues a| := by
  by_contra h
  push Not at h
  have hnorm : ‖Y‖ ≤ q := by
    rw [hY.l2_opNorm_eq_norm_eigenvalues]
    exact (pi_norm_le_iff_of_nonneg hq0).mpr fun a ↦ by
      rw [Real.norm_eq_abs]
      exact h a
  exact (not_le_of_gt hq) hnorm

private lemma trace_even_pow_eq_sum {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) (k : ℕ) :
    (Y ^ (2 * k)).trace = ∑ i : Fin d, (hY.eigenvalues i ^ 2) ^ k := by
  simpa [pow_mul] using hY.trace_pow_eq_sum_eigenvalues_pow (2 * k)

private lemma trace_even_pow_nonneg {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) (k : ℕ) : 0 ≤ (Y ^ (2 * k)).trace := by
  rw [trace_even_pow_eq_sum hY k]
  exact Finset.sum_nonneg fun i _ ↦ pow_nonneg (sq_nonneg _) k

/-- Lower bound on `taylorBarrierPotential N b α Y` for symmetric `Y` with `qstar < ‖Y‖` when
`2 ≤ N₀ ≤ N`, `0 ≤ qstar < 1`, `0 ≤ b`, and `0 < α`. -/
theorem taylorBarrierPotential_gt_of_norm_gt {N₀ N : ℕ} {b α qstar : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hqstar0 : 0 ≤ qstar) (hqstar1 : qstar < 1)
    (hN : N₀ ≤ N) (hN₀ : 2 ≤ N₀) {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) (hYqstar : qstar < ‖Y‖) :
    α * qstar ^ (2 * N₀) * (∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ))) <
      taylorBarrierPotential N b α Y := by
  obtain ⟨a, ha⟩ := exists_abs_eigenvalue_gt_of_lt_opNorm hY hqstar0 hYqstar
  have ha_sq : qstar ^ 2 < hY.eigenvalues a ^ 2 := by
    have h1 : qstar ^ 2 < |hY.eigenvalues a| ^ 2 := pow_lt_pow_left₀ ha hqstar0 (by decide)
    rwa [sq_abs] at h1
  have hterm : ∀ k ∈ Finset.Icc 2 N₀,
      (1 / (k : ℝ)) * qstar ^ (2 * N₀) < (1 / (k : ℝ)) * (Y ^ (2 * k)).trace := by
    intro k hk
    obtain ⟨hk2, hkN₀⟩ := Finset.mem_Icc.mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpow1 : qstar ^ (2 * N₀) ≤ qstar ^ (2 * k) :=
      pow_le_pow_of_le_one hqstar0 hqstar1.le (by omega)
    have hpow2 : qstar ^ (2 * k) < (hY.eigenvalues a ^ 2) ^ k := by
      rw [pow_mul]
      exact pow_lt_pow_left₀ ha_sq (sq_nonneg qstar) (by omega)
    have hpow3 : (hY.eigenvalues a ^ 2) ^ k ≤ (Y ^ (2 * k)).trace := by
      rw [trace_even_pow_eq_sum hY k]
      exact Finset.single_le_sum (f := fun i : Fin d ↦ (hY.eigenvalues i ^ 2) ^ k)
        (fun i _ ↦ pow_nonneg (sq_nonneg _) k) (Finset.mem_univ a)
    exact mul_lt_mul_of_pos_left ((hpow1.trans_lt hpow2).trans_le hpow3) (one_div_pos.mpr hk_pos)
  have hne : (Finset.Icc 2 N₀).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hN₀⟩⟩
  have hsum_lt :
      ∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ)) * qstar ^ (2 * N₀) <
        ∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ)) * (Y ^ (2 * k)).trace :=
    Finset.sum_lt_sum_of_nonempty hne hterm
  have hsum_sub :
      ∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ)) * (Y ^ (2 * k)).trace ≤
        ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) * (Y ^ (2 * k)).trace :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hN) fun k _ _ ↦
      mul_nonneg (by positivity) (trace_even_pow_nonneg hY k)
  have hb_nonneg : 0 ≤ b * (Y * Y).trace := by
    rw [← sq]
    exact mul_nonneg hb (by simpa using trace_even_pow_nonneg hY 1)
  have hlhs_eq :
      α * qstar ^ (2 * N₀) * (∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ))) =
        α * ∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ)) * qstar ^ (2 * N₀) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs_eq, taylorBarrierPotential_def]
  have hmul_lt := mul_lt_mul_of_pos_left (hsum_lt.trans_le hsum_sub) hα
  linarith

end TaylorLowerBound

section CutoffParameters

private lemma exists_near_one_pow_ge_half {q₀ : ℝ} (hq₀ : q₀ < 1) (N₀ : ℕ) :
    ∃ qstar : ℝ, q₀ < qstar ∧ qstar < 1 ∧ (1 / 2 : ℝ) ≤ qstar ^ (2 * N₀) := by
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), (1 / 2 : ℝ) ≤ t ^ (2 * N₀) :=
    (continuousAt_pow (1 : ℝ) (2 * N₀)).tendsto.eventually_const_le
      (by rw [one_pow]; norm_num)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let qstar : ℝ := 1 - min ((1 - q₀) / 2) (δ₀ / 2)
  have hmin_pos : 0 < min ((1 - q₀) / 2) (δ₀ / 2) := lt_min (by linarith) (by linarith)
  have hmin_le1 : min ((1 - q₀) / 2) (δ₀ / 2) ≤ (1 - q₀) / 2 := min_le_left _ _
  have hmin_le2 : min ((1 - q₀) / 2) (δ₀ / 2) ≤ δ₀ / 2 := min_le_right _ _
  have hqstar_gt : q₀ < qstar := by dsimp [qstar]; linarith
  have hqstar_lt : qstar < 1 := by dsimp [qstar]; linarith
  have hdist : dist qstar 1 < δ₀ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    dsimp [qstar]
    linarith
  exact ⟨qstar, hqstar_gt, hqstar_lt, hball hdist⟩

private lemma tendsto_succ_mul_pow_atTop_nhds_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * r ^ N) atTop (𝓝 0) := by
  have h1 := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hsum : Tendsto (fun N : ℕ ↦ (N : ℝ) * r ^ N + r ^ N) atTop (𝓝 (0 + 0)) := h1.add h2
  rw [zero_add] at hsum
  refine hsum.congr fun N ↦ ?_
  ring

/-- Existence of cutoff radius `qstar ∈ (q₀, 1)`, thresholds `0 < a < a'`, `b₁ = a' + 1`,
`b₂ = b₁ + 1`, and Taylor truncation degree `1 ≤ N` guaranteeing norm confinement, two-sided
value accuracy, and Hessian accuracy. -/
theorem exists_taylor_cutoff_params {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {s q₀ δ ε : ℝ} (hq₀0 : 0 < q₀) (hq₀1 : q₀ < 1) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (qstar a a' b₁ b₂ : ℝ) (N : ℕ),
      q₀ < qstar ∧ qstar < 1 ∧ 0 < a ∧ a < a' ∧ b₁ = a' + 1 ∧ b₂ = b₁ + 1 ∧ 1 ≤ N ∧
      (∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian → ‖Y‖ ≤ q₀ →
        taylorBarrierPotential N (bParam L d n) (alphaParam L d n) Y ≤ a) ∧
      (∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
        taylorBarrierPotential N (bParam L d n) (alphaParam L d n) Y ≤ b₂ → ‖Y‖ ≤ qstar) ∧
      (∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian → ‖Y‖ ≤ qstar →
        0 ≤ barrierPotential (bParam L d n) (alphaParam L d n) Y -
          taylorBarrierPotential N (bParam L d n) (alphaParam L d n) Y ∧
        barrierPotential (bParam L d n) (alphaParam L d n) Y -
          taylorBarrierPotential N (bParam L d n) (alphaParam L d n) Y ≤ δ) ∧
      alphaParam L d n * (4 * ((N : ℝ) + 1) * qstar ^ (2 * N) / (1 - qstar ^ 2) ^ 2) *
        (d : ℝ) * ((n : ℝ) * s ^ 2 / (partialRadius L d n) ^ 2) ≤ ε := by
  set r := partialRadius L d n
  set b := bParam L d n
  set α := alphaParam L d n
  have hb_pos : 0 < b := bParam_pos hn hnd hL
  have hα_pos : 0 < α := alphaParam_pos hn hnd hL
  set a : ℝ := (d : ℝ) * (b * q₀ ^ 2 - α * Real.log (1 - q₀ ^ 2)) + 1
  set a' : ℝ := a + 1
  set b₁ : ℝ := a' + 1
  set b₂ : ℝ := b₁ + 1
  have h1mq₀2_pos : 0 < 1 - q₀ ^ 2 := by nlinarith [hq₀0, hq₀1]
  have h1mq₀2_le : 1 - q₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg q₀]
  have hlog_nonpos : Real.log (1 - q₀ ^ 2) ≤ 0 := Real.log_nonpos h1mq₀2_pos.le h1mq₀2_le
  have ha_pos : 0 < a := by
    have hlog_neg : α * Real.log (1 - q₀ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα_pos.le hlog_nonpos
    have hbq_nonneg : 0 ≤ b * q₀ ^ 2 := mul_nonneg hb_pos.le (sq_nonneg q₀)
    have hterm : 0 ≤ (d : ℝ) * (b * q₀ ^ 2 - α * Real.log (1 - q₀ ^ 2)) :=
      mul_nonneg (Nat.cast_nonneg d) (by linarith)
    dsimp [a]
    linarith
  have haa' : a < a' := by dsimp [a']; linarith
  obtain ⟨N₀, hN₀_ge, hharm⟩ := exists_harmonic_partial_sum_gt (2 * b₂ / α)
  obtain ⟨qstar, hq₀_qstar, hqstar1, hqstar_pow⟩ := exists_near_one_pow_ge_half hq₀1 N₀
  have hqstar0 : 0 < qstar := hq₀0.trans hq₀_qstar
  have hqstar2_lt : qstar ^ 2 < 1 := by nlinarith [hqstar0, hqstar1]
  set C₁ : ℝ := α * (d : ℝ) * qstar ^ 2 / (1 - qstar ^ 2)
  have htend1 : Tendsto (fun N : ℕ ↦ C₁ * (qstar ^ 2) ^ N) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg qstar) hqstar2_lt).const_mul C₁
    rwa [mul_zero] at h
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend1.eventually (Iio_mem_nhds hδ))
  set C₂ : ℝ := α * (4 / (1 - qstar ^ 2) ^ 2) * (d : ℝ) * ((n : ℝ) * s ^ 2 / r ^ 2)
  have htend2 : Tendsto (fun N : ℕ ↦ C₂ * (((N : ℝ) + 1) * (qstar ^ 2) ^ N)) atTop (𝓝 0) := by
    have h := (tendsto_succ_mul_pow_atTop_nhds_zero (sq_nonneg qstar) hqstar2_lt).const_mul C₂
    rwa [mul_zero] at h
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (htend2.eventually (Iio_mem_nhds hε))
  let N : ℕ := max (max N₀ 1) (max N₁ N₂)
  have hN₀N : N₀ ≤ N := le_trans (le_max_left N₀ 1) (le_max_left _ _)
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) (le_max_left _ _)
  have hN₁N : N₁ ≤ N := le_trans (le_max_left N₁ N₂) (le_max_right _ _)
  have hN₂N : N₂ ≤ N := le_trans (le_max_right N₁ N₂) (le_max_right _ _)
  refine ⟨qstar, a, a', b₁, b₂, N, hq₀_qstar, hqstar1, ha_pos, haa', rfl, rfl, hN1,
    ?_, ?_, ?_, ?_⟩
  · intro Y hY hYq₀
    have hdiff := (barrierPotential_sub_taylorBarrierPotential_bounds hN1 (b := b) hα_pos.le
      hq₀0.le hq₀1 hY hYq₀).1
    have hbar := barrierPotential_le_of_norm_le hb_pos.le hα_pos.le hq₀0.le hq₀1 hY hYq₀
    dsimp [a]
    linarith
  · intro Y hY hV
    by_contra hle
    have hgt : qstar < ‖Y‖ := lt_of_not_ge hle
    have hlow := taylorBarrierPotential_gt_of_norm_gt hb_pos.le hα_pos hqstar0.le hqstar1
      hN₀N hN₀_ge hY hgt
    have hharm_pos : 0 ≤ ∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ)) :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    have h1 : b₂ < α * (1 / 2) * ∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ)) := by
      have h2 : 2 * b₂ < (∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ))) * α :=
        (div_lt_iff₀ hα_pos).mp hharm
      have hring : α * (1 / 2) * (∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ))) =
          (1 / 2) * ((∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ))) * α) := by ring
      rw [hring]
      linarith
    have h2 : α * (1 / 2) * ∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ)) ≤
        α * qstar ^ (2 * N₀) * ∑ k ∈ Finset.Icc 2 N₀, (1 / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqstar_pow hα_pos.le) hharm_pos
    linarith
  · intro Y hY hYqstar
    have hbounds := barrierPotential_sub_taylorBarrierPotential_bounds hN1 (b := b) hα_pos.le
      hqstar0.le hqstar1 hY hYqstar
    refine ⟨hbounds.1, ?_⟩
    have hrew : α * (d : ℝ) * qstar ^ (2 * N + 2) / (1 - qstar ^ 2) =
        C₁ * (qstar ^ 2) ^ N := by
      dsimp [C₁]
      rw [pow_add, pow_mul]
      ring
    have hdiff := hbounds.2
    have hlt := hN₁ N hN₁N
    linarith
  · refine le_trans (le_of_eq ?_) (hN₂ N hN₂N).le
    dsimp [r, α, C₂]
    rw [pow_mul]
    ring

end CutoffParameters

end Papers.arxiv_2609_16100
