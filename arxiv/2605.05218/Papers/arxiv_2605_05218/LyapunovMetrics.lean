module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauri Kale, Rahul Vishwakarma, Holly
   Diamond, Ava Hedayatipour, Amin Rezaei, "Horizon-Constrained Rashomon Sets for Chaotic
   Forecasting", arXiv:2605.05218 (v1), https://arxiv.org/abs/2605.05218, DOI:
   https://doi.org/10.1063/5.0325059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2605_05218.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lyapunov-Weighted Rashomon Metrics and Tighter Multiplicity Bounds

Formalization of Lyapunov-weighted horizon metrics, normalized and classical uniform Rashomon
ratios, expected pairwise forecast disagreement, and sharp multiplicity bounds under chaotic
disagreement saturation envelopes.

## Main declarations

- `Papers.arxiv_2605_05218.lyapunovRawWeight`,
  `Papers.arxiv_2605_05218.lyapunovPartition`,
  `Papers.arxiv_2605_05218.lyapunovNormWeight`: exponential Lyapunov horizon weights, the
  partition function (with exact closed-form geometric series identity), normalization, and
  monotonicity properties.
- `Papers.arxiv_2605_05218.rashomonRatio`,
  `Papers.arxiv_2605_05218.lyapunovRashomonRatio`,
  `Papers.arxiv_2605_05218.lyapunovRashomonRatioAvg`,
  `Papers.arxiv_2605_05218.uniformRashomonRatio`: finite-pool Rashomon ratio, normalized
  Lyapunov-weighted Rashomon ratio, averaged variant, and classical uniform Rashomon ratio.
- `Papers.arxiv_2605_05218.effectiveAmbiguity`,
  `Papers.arxiv_2605_05218.forecastDisagreement`,
  `Papers.arxiv_2605_05218.horizonMaxDisagreement`,
  `Papers.arxiv_2605_05218.chaoticSaturationEnvelope`: horizon-weighted effective ambiguity,
  expected $L^1$ pairwise forecast disagreement over a Rashomon set, and the chaotic saturation
  envelope.
- `Papers.arxiv_2605_05218.effectiveAmbiguity_le_of_envelope`,
  `Papers.arxiv_2605_05218.effectiveAmbiguity_le_lyapunovRashomonRatio`,
  `Papers.arxiv_2605_05218.effectiveAmbiguity_le_lyapunovRashomonRatio_aligned`,
  `Papers.arxiv_2605_05218.effectiveAmbiguity_le_lyapunovRashomonRatio_geometric`: sharp
  Lyapunov-weighted multiplicity bounds achieving horizon-independent constant `1` under aligned
  weights and a `K`-uniform bound for geometric horizon distributions `q ≤ exp (-lam * dt)`.
- `Papers.arxiv_2605_05218.sum_mul_le_uniformRashomonRatio_sharp`,
  `Papers.arxiv_2605_05218.one_lt_uniformConstant_lyapunovNormWeight`,
  `Papers.arxiv_2605_05218.exists_chaotic_rashomon_metric_separation`: tight optimality
  characterization for the classical uniform Rashomon ratio constant `C_unif` (growing linearly
  with `K` and strictly exceeding `1` for `2 ≤ K`), together with a concrete `Fin 10` chaotic
  forecasting witness separating the Lyapunov and uniform ratios.

## Source correspondence

From Sections 4 and 7.2 of `main.tex` (`arXiv:2605.05218v1`):

- Definition 2, equation `(7)` and Section 7.2, equation `(30)`:
  `lyapunovRawWeight`, `lyapunovPartition`, `lyapunovNormWeight`, `rashomonRatio`,
  `lyapunovRashomonRatio` (normalized eq. `(30)` convention), and `lyapunovRashomonRatioAvg`
  (eq. `(7)` convention).
- Section 7.2, equations `(26)`–`(29)`, `(31)`–`(34)` and Theorem 2,
  equation `(8)`: `effectiveAmbiguity`, `forecastDisagreement`, `horizonMaxDisagreement`,
  `chaoticSaturationEnvelope`, `effectiveAmbiguity_le_of_envelope`,
  `effectiveAmbiguity_le_lyapunovRashomonRatio`,
  `effectiveAmbiguity_le_lyapunovRashomonRatio_aligned`,
  `effectiveAmbiguity_le_lyapunovRashomonRatio_geometric`,
  `sum_mul_le_uniformRashomonRatio_sharp`, and `one_lt_uniformConstant_lyapunovNormWeight`.
- See `README.md ## Formalization Notes` for notes on the `1/K` factor between eqs. `(7)` and
  `(30)`, the remainder term in eqs. `(33)`–`(34)`, and the uniform-weight comparison following
  eq. `(34)`.
-/

public section

namespace Papers.arxiv_2605_05218

open MeasureTheory

/-! ### Lyapunov Exponential Weights and Partition Function -/

/-- Unnormalized Lyapunov horizon weight $\exp(-\lambda k \Delta t)$ at lead time `k`. -/
@[nolint defsWithUnderscore]
noncomputable def lyapunovRawWeight (lam dt : ℝ) (k : ℕ) : ℝ := Real.exp (-lam * k * dt)

theorem lyapunovRawWeight_def (lam dt : ℝ) :
    lyapunovRawWeight lam dt = fun k : ℕ ↦ Real.exp (-lam * (k : ℝ) * dt) := by rfl

@[simp, grind =]
theorem lyapunovRawWeight_apply (lam dt : ℝ) (k : ℕ) :
    lyapunovRawWeight lam dt k = Real.exp (-lam * k * dt) := by rfl

theorem lyapunovRawWeight_pos (lam dt : ℝ) (k : ℕ) : 0 < lyapunovRawWeight lam dt k :=
  Real.exp_pos _

theorem lyapunovRawWeight_nonneg (lam dt : ℝ) (k : ℕ) : 0 ≤ lyapunovRawWeight lam dt k :=
  (lyapunovRawWeight_pos lam dt k).le

theorem lyapunovRawWeight_zero (lam dt : ℝ) : lyapunovRawWeight lam dt 0 = 1 := by simp

theorem lyapunovRawWeight_eq_pow (lam dt : ℝ) (k : ℕ) :
    lyapunovRawWeight lam dt k = (Real.exp (-lam * dt)) ^ k := by
  rw [lyapunovRawWeight_apply, show -lam * (k : ℝ) * dt = (k : ℝ) * (-lam * dt) by ring,
    Real.exp_nat_mul]

theorem lyapunovRawWeight_succ (lam dt : ℝ) (k : ℕ) :
    lyapunovRawWeight lam dt (k + 1) = Real.exp (-lam * dt) * lyapunovRawWeight lam dt k := by
  rw [lyapunovRawWeight_eq_pow, lyapunovRawWeight_eq_pow, pow_succ']

theorem lyapunovRawWeight_antitone {lam dt : ℝ} (h : 0 ≤ lam * dt) :
    Antitone (lyapunovRawWeight lam dt) := fun k₁ k₂ hk ↦ by
  simp only [lyapunovRawWeight_apply]
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem lyapunovRawWeight_strictAnti {lam dt : ℝ} (h : 0 < lam * dt) :
    StrictAnti (lyapunovRawWeight lam dt) := fun k₁ k₂ hk ↦ by
  simp only [lyapunovRawWeight_apply]
  have hk' : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk
  exact Real.exp_lt_exp.mpr (by nlinarith)

theorem lyapunovRawWeight_le_one {lam dt : ℝ} (h : 0 ≤ lam * dt) (k : ℕ) :
    lyapunovRawWeight lam dt k ≤ 1 := by
  simpa only [lyapunovRawWeight_zero] using lyapunovRawWeight_antitone h (Nat.zero_le k)

/-- Normalization partition function $Z = \sum_{k=1}^K \exp(-\lambda k \Delta t)$ over horizons
`1, ..., K`. -/
@[nolint defsWithUnderscore]
noncomputable def lyapunovPartition (K : ℕ) (lam dt : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, lyapunovRawWeight lam dt k

theorem lyapunovPartition_def (K : ℕ) (lam dt : ℝ) :
    lyapunovPartition K lam dt = ∑ k ∈ Finset.Icc 1 K, lyapunovRawWeight lam dt k := by rfl

theorem lyapunovPartition_zero (lam dt : ℝ) : lyapunovPartition 0 lam dt = 0 := by
  simp [lyapunovPartition_def]

theorem lyapunovPartition_nonneg (K : ℕ) (lam dt : ℝ) : 0 ≤ lyapunovPartition K lam dt :=
  Finset.sum_nonneg fun k _ ↦ lyapunovRawWeight_nonneg lam dt k

theorem lyapunovPartition_pos {K : ℕ} (hK : 1 ≤ K) (lam dt : ℝ) :
    0 < lyapunovPartition K lam dt :=
  Finset.sum_pos (fun k _ ↦ lyapunovRawWeight_pos lam dt k) (Finset.nonempty_Icc.mpr hK)

theorem lyapunovPartition_eq_of_mul_zero (K : ℕ) {lam dt : ℝ} (h : lam * dt = 0) :
    lyapunovPartition K lam dt = (K : ℝ) := by
  rw [lyapunovPartition_def]
  have hterm : ∀ k ∈ Finset.Icc 1 K, lyapunovRawWeight lam dt k = 1 := fun k _ ↦ by
    rw [lyapunovRawWeight_apply, show -lam * (k : ℝ) * dt = -(k : ℝ) * (lam * dt) by ring,
      h, mul_zero, Real.exp_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, mul_one]

theorem lyapunovPartition_eq_geom (K : ℕ) {lam dt : ℝ} (h : lam * dt ≠ 0) :
    lyapunovPartition K lam dt =
      Real.exp (-lam * dt) * (1 - Real.exp (-(K : ℝ) * lam * dt)) /
        (1 - Real.exp (-lam * dt)) := by
  rw [lyapunovPartition_def]
  have hsum : ∑ k ∈ Finset.Icc 1 K, lyapunovRawWeight lam dt k =
      ∑ k ∈ Finset.Ico 1 (K + 1), (Real.exp (-lam * dt)) ^ k := by
    rw [← Finset.Ico_succ_right_eq_Icc]
    exact Finset.sum_congr rfl fun k _ ↦ lyapunovRawWeight_eq_pow lam dt k
  have hne : Real.exp (-lam * dt) ≠ 1 :=
    Real.exp_zero ▸ Real.exp_injective.ne (fun hc ↦ h (by linarith))
  rw [hsum, geom_sum_Ico' hne (Nat.le_add_left 1 K)]
  have hexp : (Real.exp (-lam * dt)) ^ K = Real.exp (-(K : ℝ) * lam * dt) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [pow_one, pow_succ, ← hexp]; ring

theorem lyapunovPartition_le_inv (K : ℕ) {lam dt : ℝ} (h : 0 < lam * dt) :
    lyapunovPartition K lam dt ≤ Real.exp (-lam * dt) / (1 - Real.exp (-lam * dt)) := by
  rw [lyapunovPartition_eq_geom K h.ne']
  have hden : 0 < 1 - Real.exp (-lam * dt) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le
    (by linarith [Real.exp_pos (-(K : ℝ) * lam * dt)])) hden.le

theorem exp_mul_lyapunovPartition_le (K : ℕ) {lam dt : ℝ} (h : 0 < lam * dt) :
    Real.exp (lam * dt) * lyapunovPartition K lam dt ≤ 1 / (1 - Real.exp (-lam * dt)) := by
  calc
    Real.exp (lam * dt) * lyapunovPartition K lam dt
        ≤ Real.exp (lam * dt) * (Real.exp (-lam * dt) / (1 - Real.exp (-lam * dt))) :=
      mul_le_mul_of_nonneg_left (lyapunovPartition_le_inv K h) (Real.exp_pos _).le
    _ = 1 / (1 - Real.exp (-lam * dt)) := by
      rw [← mul_div_assoc, ← Real.exp_add, show lam * dt + -lam * dt = 0 by ring, Real.exp_zero]

theorem lyapunovRawWeight_le_lyapunovPartition {K k : ℕ} (lam dt : ℝ)
    (hk : k ∈ Finset.Icc 1 K) :
    lyapunovRawWeight lam dt k ≤ lyapunovPartition K lam dt :=
  Finset.single_le_sum (fun j _ ↦ lyapunovRawWeight_nonneg lam dt j) hk

/-- Normalized Lyapunov horizon weight $w_k = \exp(-\lambda k \Delta t) / Z$ for horizon `k`. -/
@[nolint defsWithUnderscore]
noncomputable def lyapunovNormWeight (K : ℕ) (lam dt : ℝ) (k : ℕ) : ℝ :=
  lyapunovRawWeight lam dt k / lyapunovPartition K lam dt

theorem lyapunovNormWeight_def (K : ℕ) (lam dt : ℝ) :
    lyapunovNormWeight K lam dt =
      fun k ↦ lyapunovRawWeight lam dt k / lyapunovPartition K lam dt := by rfl

@[simp, grind =]
theorem lyapunovNormWeight_apply (K : ℕ) (lam dt : ℝ) (k : ℕ) :
    lyapunovNormWeight K lam dt k =
      lyapunovRawWeight lam dt k / lyapunovPartition K lam dt := by rfl

theorem lyapunovNormWeight_nonneg (K : ℕ) (lam dt : ℝ) (k : ℕ) :
    0 ≤ lyapunovNormWeight K lam dt k :=
  div_nonneg (lyapunovRawWeight_nonneg lam dt k) (lyapunovPartition_nonneg K lam dt)

theorem lyapunovNormWeight_pos {K : ℕ} (hK : 1 ≤ K) (lam dt : ℝ) (k : ℕ) :
    0 < lyapunovNormWeight K lam dt k :=
  div_pos (lyapunovRawWeight_pos lam dt k) (lyapunovPartition_pos hK lam dt)

theorem lyapunovNormWeight_le_one {K k : ℕ} (lam dt : ℝ) (hk : k ∈ Finset.Icc 1 K) :
    lyapunovNormWeight K lam dt k ≤ 1 :=
  div_le_one_of_le₀ (lyapunovRawWeight_le_lyapunovPartition lam dt hk)
    (lyapunovPartition_nonneg K lam dt)

theorem sum_lyapunovNormWeight_eq_one {K : ℕ} (hK : 1 ≤ K) (lam dt : ℝ) :
    ∑ k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt k = 1 := by
  have hZ : lyapunovPartition K lam dt ≠ 0 := (lyapunovPartition_pos hK lam dt).ne'
  simp only [lyapunovNormWeight_apply, ← Finset.sum_div, ← lyapunovPartition_def]
  exact div_self hZ

theorem lyapunovNormWeight_antitone (K : ℕ) {lam dt : ℝ} (h : 0 ≤ lam * dt) :
    Antitone (lyapunovNormWeight K lam dt) := fun _ _ hk ↦
  div_le_div_of_nonneg_right (lyapunovRawWeight_antitone h hk) (lyapunovPartition_nonneg K lam dt)

theorem lyapunovNormWeight_strictAnti {K : ℕ} (hK : 1 ≤ K) {lam dt : ℝ} (h : 0 < lam * dt) :
    StrictAnti (lyapunovNormWeight K lam dt) := fun _ _ hk ↦
  div_lt_div_of_pos_right (lyapunovRawWeight_strictAnti h hk) (lyapunovPartition_pos hK lam dt)

theorem lyapunovNormWeight_one_eq {K : ℕ} (hK : 1 ≤ K) {lam dt : ℝ} (h : lam * dt ≠ 0) :
    lyapunovNormWeight K lam dt 1 =
      (1 - Real.exp (-lam * dt)) / (1 - Real.exp (-(K : ℝ) * lam * dt)) := by
  rw [lyapunovNormWeight_apply, lyapunovRawWeight_apply, Nat.cast_one, mul_one,
    lyapunovPartition_eq_geom K h]
  have hexp : Real.exp (-lam * dt) ≠ 0 := (Real.exp_pos _).ne'
  have hdenK : 1 - Real.exp (-(K : ℝ) * lam * dt) ≠ 0 := by
    intro hzero
    have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : -(K : ℝ) * lam * dt = 0 :=
      Real.exp_injective (by linarith [Real.exp_zero] : Real.exp (-(K : ℝ) * lam * dt) = Real.exp 0)
    exact (mul_ne_zero hKpos h) (by linarith)
  have hden1 : 1 - Real.exp (-lam * dt) ≠ 0 := by
    intro hzero
    have heq : -lam * dt = 0 :=
      Real.exp_injective (by linarith [Real.exp_zero] : Real.exp (-lam * dt) = Real.exp 0)
    exact h (by linarith)
  field_simp [hexp, hdenK, hden1]

theorem one_sub_exp_le_lyapunovNormWeight_one {K : ℕ} (hK : 1 ≤ K) {lam dt : ℝ}
    (h : 0 < lam * dt) :
    1 - Real.exp (-lam * dt) ≤ lyapunovNormWeight K lam dt 1 := by
  rw [lyapunovNormWeight_one_eq hK h.ne']
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum : 0 ≤ 1 - Real.exp (-lam * dt) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hden_pos : 0 < 1 - Real.exp (-(K : ℝ) * lam * dt) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  exact (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right hnum
    (by linarith [Real.exp_pos (-(K : ℝ) * lam * dt)]))

theorem lyapunovNormWeight_eq_unif_of_mul_zero {K k : ℕ} {lam dt : ℝ} (h : lam * dt = 0) :
    lyapunovNormWeight K lam dt k = 1 / (K : ℝ) := by
  rw [lyapunovNormWeight_apply, lyapunovRawWeight_apply,
    show -lam * (k : ℝ) * dt = -(k : ℝ) * (lam * dt) by ring, h, mul_zero, Real.exp_zero,
    lyapunovPartition_eq_of_mul_zero K h]

/-! ### Rashomon Ratios and Weighted Aggregations -/

/-- Horizon-`k` Rashomon ratio $|\mathcal{R}_{\varepsilon_k}^{(k)}| / |S|$ over a finite
hypothesis pool `S`. -/
@[nolint defsWithUnderscore]
noncomputable def rashomonRatio {H : Type*} (L : ℕ → H → ℝ) (S : Finset H) (eps : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  ((rashomonFinset (L k) S (eps k)).card : ℝ) / (S.card : ℝ)

theorem rashomonRatio_def {H : Type*} (L : ℕ → H → ℝ) (S : Finset H) (eps : ℕ → ℝ) :
    rashomonRatio L S eps =
      fun k ↦ ((rashomonFinset (L k) S (eps k)).card : ℝ) / (S.card : ℝ) := by rfl

@[simp, grind =]
theorem rashomonRatio_apply {H : Type*} (L : ℕ → H → ℝ) (S : Finset H) (eps : ℕ → ℝ)
    (k : ℕ) :
    rashomonRatio L S eps k = ((rashomonFinset (L k) S (eps k)).card : ℝ) / (S.card : ℝ) := by rfl

theorem rashomonRatio_nonneg {H : Type*} (L : ℕ → H → ℝ) (S : Finset H) (eps : ℕ → ℝ) (k : ℕ) :
    0 ≤ rashomonRatio L S eps k :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem rashomonRatio_le_one {H : Type*} (L : ℕ → H → ℝ) (S : Finset H) (eps : ℕ → ℝ) (k : ℕ) :
    rashomonRatio L S eps k ≤ 1 :=
  div_le_one_of_le₀
    (Nat.cast_le.mpr (Finset.card_le_card (rashomonFinset_subset (L k) S (eps k))))
    (Nat.cast_nonneg _)

theorem one_div_card_le_rashomonRatio {H : Type*} (L : ℕ → H → ℝ) {S : Finset H}
    (hS : S.Nonempty) (eps : ℕ → ℝ) {k : ℕ} (heps : 0 ≤ eps k) :
    1 / (S.card : ℝ) ≤ rashomonRatio L S eps k := by
  have h1 : (1 : ℝ) ≤ ((rashomonFinset (L k) S (eps k)).card : ℝ) := by
    exact_mod_cast one_le_card_rashomonFinset (L k) hS heps
  exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)

theorem rashomonRatio_pos {H : Type*} (L : ℕ → H → ℝ) {S : Finset H} (hS : S.Nonempty)
    (eps : ℕ → ℝ) {k : ℕ} (heps : 0 ≤ eps k) :
    0 < rashomonRatio L S eps k :=
  (one_div_pos.mpr (Nat.cast_pos.mpr hS.card_pos)).trans_le
    (one_div_card_le_rashomonRatio L hS eps heps)

theorem rashomonRatio_mono {H : Type*} (L : ℕ → H → ℝ) (S : Finset H) {eps₁ eps₂ : ℕ → ℝ}
    {k : ℕ} (h : eps₁ k ≤ eps₂ k) :
    rashomonRatio L S eps₁ k ≤ rashomonRatio L S eps₂ k :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (rashomonFinset_mono h)))
    (Nat.cast_nonneg _)

/-- Normalized Lyapunov-weighted Rashomon ratio $\sum_{k=1}^K w_k r_k$, where
`w_k = lyapunovNormWeight K lam dt k` sums to `1` for `1 ≤ K`. -/
@[nolint defsWithUnderscore]
noncomputable def lyapunovRashomonRatio (K : ℕ) (lam dt : ℝ) (r : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt k * r k

theorem lyapunovRashomonRatio_def (K : ℕ) (lam dt : ℝ) :
    lyapunovRashomonRatio K lam dt =
      fun r ↦ ∑ k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt k * r k := by rfl

@[simp, grind =]
theorem lyapunovRashomonRatio_apply (K : ℕ) (lam dt : ℝ) (r : ℕ → ℝ) :
    lyapunovRashomonRatio K lam dt r =
      ∑ k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt k * r k := by rfl

theorem lyapunovRashomonRatio_nonneg (K : ℕ) (lam dt : ℝ) {r : ℕ → ℝ}
    (hr : ∀ k ∈ Finset.Icc 1 K, 0 ≤ r k) : 0 ≤ lyapunovRashomonRatio K lam dt r :=
  Finset.sum_nonneg fun k hk ↦ mul_nonneg (lyapunovNormWeight_nonneg K lam dt k) (hr k hk)

theorem lyapunovRashomonRatio_le_one {K : ℕ} (hK : 1 ≤ K) (lam dt : ℝ) {r : ℕ → ℝ}
    (hr : ∀ k ∈ Finset.Icc 1 K, r k ≤ 1) : lyapunovRashomonRatio K lam dt r ≤ 1 := by
  calc
    lyapunovRashomonRatio K lam dt r
        ≤ ∑ k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt k * 1 :=
      Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (hr k hk) (lyapunovNormWeight_nonneg K lam dt k)
    _ = 1 := by simpa only [mul_one] using sum_lyapunovNormWeight_eq_one hK lam dt

theorem lyapunovRashomonRatio_mono (K : ℕ) (lam dt : ℝ) {r₁ r₂ : ℕ → ℝ}
    (h : ∀ k ∈ Finset.Icc 1 K, r₁ k ≤ r₂ k) :
    lyapunovRashomonRatio K lam dt r₁ ≤ lyapunovRashomonRatio K lam dt r₂ :=
  Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_left (h k hk) (lyapunovNormWeight_nonneg K lam dt k)

theorem lyapunovRashomonRatio_const {K : ℕ} (hK : 1 ≤ K) (lam dt c : ℝ) :
    lyapunovRashomonRatio K lam dt (fun _ ↦ c) = c := by
  rw [lyapunovRashomonRatio_apply, ← Finset.sum_mul, sum_lyapunovNormWeight_eq_one hK lam dt,
    one_mul]

/-- Horizon-averaged Lyapunov-weighted Rashomon ratio with the extra `1 / K` prefactor. -/
@[nolint defsWithUnderscore]
noncomputable def lyapunovRashomonRatioAvg (K : ℕ) (lam dt : ℝ) (r : ℕ → ℝ) : ℝ :=
  (1 / (K : ℝ)) * lyapunovRashomonRatio K lam dt r

theorem lyapunovRashomonRatioAvg_def (K : ℕ) (lam dt : ℝ) :
    lyapunovRashomonRatioAvg K lam dt =
      fun r ↦ (1 / (K : ℝ)) * lyapunovRashomonRatio K lam dt r := by rfl

@[simp, grind =]
theorem lyapunovRashomonRatioAvg_apply (K : ℕ) (lam dt : ℝ) (r : ℕ → ℝ) :
    lyapunovRashomonRatioAvg K lam dt r =
      (1 / (K : ℝ)) * lyapunovRashomonRatio K lam dt r := by rfl

theorem lyapunovRashomonRatioAvg_nonneg (K : ℕ) (lam dt : ℝ) {r : ℕ → ℝ}
    (hr : ∀ k ∈ Finset.Icc 1 K, 0 ≤ r k) : 0 ≤ lyapunovRashomonRatioAvg K lam dt r :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg K))
    (lyapunovRashomonRatio_nonneg K lam dt hr)

theorem lyapunovRashomonRatioAvg_le_inv {K : ℕ} (hK : 1 ≤ K) (lam dt : ℝ) {r : ℕ → ℝ}
    (hr : ∀ k ∈ Finset.Icc 1 K, r k ≤ 1) :
    lyapunovRashomonRatioAvg K lam dt r ≤ 1 / (K : ℝ) :=
  mul_le_of_le_one_right (one_div_nonneg.mpr (Nat.cast_nonneg K))
    (lyapunovRashomonRatio_le_one hK lam dt hr)

/-- Classical uniform horizon-averaged Rashomon ratio $\frac{1}{K} \sum_{k=1}^K r_k$. -/
@[nolint defsWithUnderscore]
noncomputable def uniformRashomonRatio (K : ℕ) (r : ℕ → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, r k

theorem uniformRashomonRatio_def (K : ℕ) :
    uniformRashomonRatio K = fun r ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, r k := by rfl

@[simp, grind =]
theorem uniformRashomonRatio_apply (K : ℕ) (r : ℕ → ℝ) :
    uniformRashomonRatio K r = (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, r k := by rfl

theorem uniformRashomonRatio_nonneg (K : ℕ) {r : ℕ → ℝ} (hr : ∀ k ∈ Finset.Icc 1 K, 0 ≤ r k) :
    0 ≤ uniformRashomonRatio K r :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg hr)

theorem uniformRashomonRatio_le_one (K : ℕ) {r : ℕ → ℝ} (hr : ∀ k ∈ Finset.Icc 1 K, r k ≤ 1) :
    uniformRashomonRatio K r ≤ 1 := by
  rw [uniformRashomonRatio_apply]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hsum : ∑ k ∈ Finset.Icc 1 K, r k ≤ (K : ℝ) :=
      (Finset.sum_le_sum hr).trans_eq (by
        rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one])
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    exact (mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hKpos.le)).trans_eq
      (one_div_mul_cancel hKpos.ne')

theorem uniformRashomonRatio_mono (K : ℕ) {r₁ r₂ : ℕ → ℝ}
    (h : ∀ k ∈ Finset.Icc 1 K, r₁ k ≤ r₂ k) :
    uniformRashomonRatio K r₁ ≤ uniformRashomonRatio K r₂ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (one_div_nonneg.mpr (Nat.cast_nonneg K))

theorem uniformRashomonRatio_const {K : ℕ} (hK : 1 ≤ K) (c : ℝ) :
    uniformRashomonRatio K (fun _ ↦ c) = c := by
  rw [uniformRashomonRatio_apply, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hKne]

theorem lyapunovRashomonRatio_eq_uniformRashomonRatio_of_mul_zero (K : ℕ) {lam dt : ℝ}
    (h : lam * dt = 0) (r : ℕ → ℝ) :
    lyapunovRashomonRatio K lam dt r = uniformRashomonRatio K r := by
  rw [lyapunovRashomonRatio_apply, uniformRashomonRatio_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [lyapunovNormWeight_eq_unif_of_mul_zero h]

/-! ### Effective Ambiguity and Pairwise Disagreement Envelope -/

/-- Horizon-weighted effective predictive ambiguity $\sum_{k=1}^K p_k \cdot \mathrm{amb}_k$ under
a horizon distribution `p`. -/
@[nolint defsWithUnderscore]
def effectiveAmbiguity (K : ℕ) (p amb : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, p k * amb k

theorem effectiveAmbiguity_def (K : ℕ) (p : ℕ → ℝ) :
    effectiveAmbiguity K p = fun amb ↦ ∑ k ∈ Finset.Icc 1 K, p k * amb k := by rfl

@[simp, grind =]
theorem effectiveAmbiguity_apply (K : ℕ) (p amb : ℕ → ℝ) :
    effectiveAmbiguity K p amb = ∑ k ∈ Finset.Icc 1 K, p k * amb k := by rfl

theorem effectiveAmbiguity_nonneg (K : ℕ) {p amb : ℕ → ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k) (hamb : ∀ k ∈ Finset.Icc 1 K, 0 ≤ amb k) :
    0 ≤ effectiveAmbiguity K p amb :=
  Finset.sum_nonneg fun k hk ↦ mul_nonneg (hp k hk) (hamb k hk)

theorem effectiveAmbiguity_mono (K : ℕ) {p amb₁ amb₂ : ℕ → ℝ}
    (hp : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k)
    (hamb : ∀ k ∈ Finset.Icc 1 K, amb₁ k ≤ amb₂ k) :
    effectiveAmbiguity K p amb₁ ≤ effectiveAmbiguity K p amb₂ :=
  Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hamb k hk) (hp k hk)

/-- Expected pairwise $L^1$ forecast disagreement $\mathbb{E}[\|\hat{X}_k^{h_1} -
\hat{X}_k^{h_2}\|]$ between models `h₁` and `h₂` at horizon `k`. -/
@[nolint defsWithUnderscore]
noncomputable def forecastDisagreement {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E)
    (k : ℕ) (h₁ h₂ : H) : ℝ :=
  ∫ ω, ‖Xhat h₁ k ω - Xhat h₂ k ω‖ ∂μ

theorem forecastDisagreement_def {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E) (k : ℕ) :
    forecastDisagreement μ Xhat k = fun h₁ h₂ ↦ ∫ ω, ‖Xhat h₁ k ω - Xhat h₂ k ω‖ ∂μ := by rfl

@[simp, grind =]
theorem forecastDisagreement_apply {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E) (k : ℕ) (h₁ h₂ : H) :
    forecastDisagreement μ Xhat k h₁ h₂ = ∫ ω, ‖Xhat h₁ k ω - Xhat h₂ k ω‖ ∂μ := by rfl

theorem forecastDisagreement_nonneg {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E) (k : ℕ) (h₁ h₂ : H) :
    0 ≤ forecastDisagreement μ Xhat k h₁ h₂ :=
  integral_nonneg fun _ ↦ norm_nonneg _

theorem forecastDisagreement_self {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E) (k : ℕ) (h : H) :
    forecastDisagreement μ Xhat k h h = 0 := by simp [forecastDisagreement_apply]

theorem forecastDisagreement_symm {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E) (k : ℕ) (h₁ h₂ : H) :
    forecastDisagreement μ Xhat k h₁ h₂ = forecastDisagreement μ Xhat k h₂ h₁ := by
  simp only [forecastDisagreement_apply, norm_sub_rev]

/-- Maximum expected pairwise forecast disagreement across all pairs in the horizon-`k` Rashomon
finset, returning `0` when the Rashomon finset is empty. -/
@[nolint defsWithUnderscore]
noncomputable def horizonMaxDisagreement {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E)
    (L : ℕ → H → ℝ) (S : Finset H) (eps : ℕ → ℝ) (k : ℕ) : ℝ := by
  classical
  exact if hR : (rashomonFinset (L k) S (eps k)).Nonempty then
    ((rashomonFinset (L k) S (eps k)) ×ˢ (rashomonFinset (L k) S (eps k))).sup'
      (hR.product hR) fun p ↦ forecastDisagreement μ Xhat k p.1 p.2
  else 0

theorem horizonMaxDisagreement_def {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E)
    (L : ℕ → H → ℝ) (S : Finset H) (eps : ℕ → ℝ) (k : ℕ)
    (hR : (rashomonFinset (L k) S (eps k)).Nonempty) :
    horizonMaxDisagreement μ Xhat L S eps k =
      ((rashomonFinset (L k) S (eps k)) ×ˢ (rashomonFinset (L k) S (eps k))).sup'
        (hR.product hR) fun p ↦ forecastDisagreement μ Xhat k p.1 p.2 := by
  classical
  simp [horizonMaxDisagreement, hR]

theorem horizonMaxDisagreement_nonneg {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E)
    (L : ℕ → H → ℝ) (S : Finset H) (eps : ℕ → ℝ) (k : ℕ) :
    0 ≤ horizonMaxDisagreement μ Xhat L S eps k := by
  classical
  by_cases hR : (rashomonFinset (L k) S (eps k)).Nonempty
  · rw [horizonMaxDisagreement_def μ Xhat L S eps k hR]
    obtain ⟨h, hh⟩ := hR
    let R := rashomonFinset (L k) S (eps k)
    have hmem : (h, h) ∈ R ×ˢ R := Finset.mem_product.mpr ⟨hh, hh⟩
    exact (forecastDisagreement_nonneg μ Xhat k h h).trans
      (Finset.le_sup' (s := R ×ˢ R) (fun p : H × H ↦ forecastDisagreement μ Xhat k p.1 p.2) hmem)
  · simp [horizonMaxDisagreement, hR]

theorem forecastDisagreement_le_horizonMaxDisagreement {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E)
    (L : ℕ → H → ℝ) (S : Finset H) (eps : ℕ → ℝ) (k : ℕ) {h₁ h₂ : H}
    (hh₁ : h₁ ∈ rashomonFinset (L k) S (eps k))
    (hh₂ : h₂ ∈ rashomonFinset (L k) S (eps k)) :
    forecastDisagreement μ Xhat k h₁ h₂ ≤ horizonMaxDisagreement μ Xhat L S eps k := by
  have hR : (rashomonFinset (L k) S (eps k)).Nonempty := ⟨h₁, hh₁⟩
  rw [horizonMaxDisagreement_def μ Xhat L S eps k hR]
  let R := rashomonFinset (L k) S (eps k)
  have hmem : (h₁, h₂) ∈ R ×ˢ R := Finset.mem_product.mpr ⟨hh₁, hh₂⟩
  exact Finset.le_sup' (s := R ×ˢ R) (fun p : H × H ↦ forecastDisagreement μ Xhat k p.1 p.2) hmem

theorem horizonMaxDisagreement_le {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E)
    (L : ℕ → H → ℝ) (S : Finset H) (eps : ℕ → ℝ) (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ h₁ ∈ rashomonFinset (L k) S (eps k),
      ∀ h₂ ∈ rashomonFinset (L k) S (eps k),
      forecastDisagreement μ Xhat k h₁ h₂ ≤ B) :
    horizonMaxDisagreement μ Xhat L S eps k ≤ B := by
  classical
  by_cases hR : (rashomonFinset (L k) S (eps k)).Nonempty
  · rw [horizonMaxDisagreement_def μ Xhat L S eps k hR]
    exact Finset.sup'_le _ _ fun p hp ↦
      hbound p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
  · simp [horizonMaxDisagreement, hR, hB]

/-- Chaotic disagreement saturation envelope $M (1 - \exp(-\mu \lambda k))$. -/
@[nolint defsWithUnderscore]
noncomputable def chaoticSaturationEnvelope (M mu lam : ℝ) (k : ℕ) : ℝ :=
  M * (1 - Real.exp (-mu * lam * k))

theorem chaoticSaturationEnvelope_def (M mu lam : ℝ) :
    chaoticSaturationEnvelope M mu lam =
      fun k : ℕ ↦ M * (1 - Real.exp (-mu * lam * (k : ℝ))) := by rfl

@[simp, grind =]
theorem chaoticSaturationEnvelope_apply (M mu lam : ℝ) (k : ℕ) :
    chaoticSaturationEnvelope M mu lam k = M * (1 - Real.exp (-mu * lam * k)) := by rfl

theorem chaoticSaturationEnvelope_nonneg {M mu lam : ℝ} (hM : 0 ≤ M) (hmu : 0 ≤ mu)
    (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ chaoticSaturationEnvelope M mu lam k := by
  rw [chaoticSaturationEnvelope_apply]
  refine mul_nonneg hM (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_))
  have hmul : 0 ≤ mu * lam * (k : ℝ) := mul_nonneg (mul_nonneg hmu hlam) (Nat.cast_nonneg k)
  linarith

theorem chaoticSaturationEnvelope_le {M mu lam : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    chaoticSaturationEnvelope M mu lam k ≤ M :=
  mul_le_of_le_one_right hM (by linarith [Real.exp_pos (-mu * lam * (k : ℝ))])

/-! ### Geometric Horizon Weights and Alignment Bounds -/

/-- Normalized geometric horizon distribution $q^k / \sum_{j=1}^K q^j$ on `1, ..., K`. -/
@[nolint defsWithUnderscore]
noncomputable def geometricWeight (K : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  q ^ k / ∑ j ∈ Finset.Icc 1 K, q ^ j

theorem geometricWeight_def (K : ℕ) (q : ℝ) :
    geometricWeight K q = fun k ↦ q ^ k / ∑ j ∈ Finset.Icc 1 K, q ^ j := by rfl

@[simp, grind =]
theorem geometricWeight_apply (K : ℕ) (q : ℝ) (k : ℕ) :
    geometricWeight K q k = q ^ k / ∑ j ∈ Finset.Icc 1 K, q ^ j := by rfl

theorem geometricWeight_nonneg (K : ℕ) {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    0 ≤ geometricWeight K q k :=
  div_nonneg (pow_nonneg hq k) (Finset.sum_nonneg fun j _ ↦ pow_nonneg hq j)

theorem sum_geometricWeight_eq_one {K : ℕ} (hK : 1 ≤ K) {q : ℝ} (hq : 0 < q) :
    ∑ k ∈ Finset.Icc 1 K, geometricWeight K q k = 1 := by
  have hZ : 0 < ∑ j ∈ Finset.Icc 1 K, q ^ j :=
    Finset.sum_pos (fun j _ ↦ pow_pos hq j) (Finset.nonempty_Icc.mpr hK)
  simp only [geometricWeight_apply, ← Finset.sum_div]
  exact div_self hZ.ne'

theorem geometricWeight_exp_eq_lyapunovNormWeight (K : ℕ) (lam dt : ℝ) (k : ℕ) :
    geometricWeight K (Real.exp (-lam * dt)) k = lyapunovNormWeight K lam dt k := by
  simp only [geometricWeight_apply, lyapunovNormWeight_apply, lyapunovPartition_def,
    ← lyapunovRawWeight_eq_pow]

theorem geometricWeight_le_lyapunovNormWeight {K : ℕ} (hK : 1 ≤ K) {q lam dt : ℝ}
    (hq_pos : 0 < q) (hlam_dt : 0 < lam * dt) (hq : q ≤ Real.exp (-lam * dt))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 K) :
    geometricWeight K q k ≤
      (1 / (1 - Real.exp (-lam * dt))) * lyapunovNormWeight K lam dt k := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hZq_ge : q ≤ ∑ j ∈ Finset.Icc 1 K, q ^ j := by
    simpa only [pow_one] using Finset.single_le_sum (fun j _ ↦ pow_nonneg hq_pos.le j)
      (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)
  have hqk : q ^ k ≤ q * (Real.exp (-lam * dt)) ^ (k - 1) := by
    calc
      q ^ k = q * q ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
      _ ≤ q * (Real.exp (-lam * dt)) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hq (k - 1)) hq_pos.le
  have hstep1 : geometricWeight K q k ≤ (Real.exp (-lam * dt)) ^ (k - 1) := by
    rw [geometricWeight_apply]
    exact (div_le_div₀ (mul_nonneg hq_pos.le (pow_nonneg (Real.exp_pos _).le (k - 1))) hqk hq_pos
      hZq_ge).trans_eq (mul_div_cancel_left₀ _ hq_pos.ne')
  have hstep2 : (Real.exp (-lam * dt)) ^ (k - 1) =
      (Real.exp (lam * dt) * lyapunovPartition K lam dt) * lyapunovNormWeight K lam dt k := by
    have hZ : lyapunovPartition K lam dt ≠ 0 := (lyapunovPartition_pos hK lam dt).ne'
    have hpow : (Real.exp (-lam * dt)) ^ (k - 1) =
        Real.exp (lam * dt) * lyapunovRawWeight lam dt k := by
      rw [lyapunovRawWeight_eq_pow]
      conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
      rw [← mul_assoc, ← Real.exp_add, show lam * dt + -lam * dt = 0 by ring, Real.exp_zero,
        one_mul]
    rw [hpow, lyapunovNormWeight_apply]
    field_simp [hZ]
  exact hstep1.trans (hstep2 ▸ mul_le_mul_of_nonneg_right
    (exp_mul_lyapunovPartition_le K hlam_dt) (lyapunovNormWeight_nonneg K lam dt k))

/-! ### Multiplicity Bounds and Optimality over Uniform Ratio -/

/-- Exact effective-ambiguity envelope bound decomposing the chaotic saturation factor. -/
theorem effectiveAmbiguity_le_of_envelope (K : ℕ) (mu lam M : ℝ) (p r amb : ℕ → ℝ)
    (hbound : ∀ k ∈ Finset.Icc 1 K,
      0 ≤ p k ∧ amb k ≤ r k * (M * (1 - Real.exp (-mu * lam * k)))) :
    effectiveAmbiguity K p amb ≤
      M * (∑ k ∈ Finset.Icc 1 K, p k * r k) -
        M * (∑ k ∈ Finset.Icc 1 K, p k * r k * Real.exp (-mu * lam * k)) := by
  rw [effectiveAmbiguity_apply]
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      p k * amb k ≤ M * (p k * r k) - M * (p k * r k * Real.exp (-mu * lam * k)) := fun k hk ↦ by
    obtain ⟨hp, hamb⟩ := hbound k hk
    linarith [mul_le_mul_of_nonneg_left hamb hp]
  calc
    ∑ k ∈ Finset.Icc 1 K, p k * amb k
        ≤ ∑ k ∈ Finset.Icc 1 K,
          (M * (p k * r k) - M * (p k * r k * Real.exp (-mu * lam * k))) :=
      Finset.sum_le_sum hterm
    _ = M * (∑ k ∈ Finset.Icc 1 K, p k * r k) -
          M * (∑ k ∈ Finset.Icc 1 K, p k * r k * Real.exp (-mu * lam * k)) := by
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]

/-- Factored disagreement envelope bound when `amb k ≤ r k * D k` and
`D k ≤ M * (1 - exp (-mu * lam * k))`. -/
theorem effectiveAmbiguity_le_of_disagreement (K : ℕ) (mu lam M : ℝ) (p r D amb : ℕ → ℝ)
    (hp : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k) (hr : ∀ k ∈ Finset.Icc 1 K, 0 ≤ r k)
    (hamb : ∀ k ∈ Finset.Icc 1 K, amb k ≤ r k * D k)
    (hD : ∀ k ∈ Finset.Icc 1 K, D k ≤ M * (1 - Real.exp (-mu * lam * k))) :
    effectiveAmbiguity K p amb ≤
      M * (∑ k ∈ Finset.Icc 1 K, p k * r k) -
        M * (∑ k ∈ Finset.Icc 1 K, p k * r k * Real.exp (-mu * lam * k)) :=
  effectiveAmbiguity_le_of_envelope K mu lam M p r amb fun k hk ↦
    ⟨hp k hk, (hamb k hk).trans (mul_le_mul_of_nonneg_left (hD k hk) (hr k hk))⟩

/-- Lyapunov-weighted multiplicity bound for any horizon distribution `p` dominated by a constant
multiple of `lyapunovNormWeight K lam dt`. -/
theorem effectiveAmbiguity_le_lyapunovRashomonRatio (K : ℕ) (lam dt mu M C_p : ℝ)
    (p r amb : ℕ → ℝ) (hM : 0 ≤ M) (hr : ∀ k ∈ Finset.Icc 1 K, 0 ≤ r k)
    (halign : ∀ k ∈ Finset.Icc 1 K, p k ≤ C_p * lyapunovNormWeight K lam dt k)
    (hbound : ∀ k ∈ Finset.Icc 1 K,
      0 ≤ p k ∧ amb k ≤ r k * (M * (1 - Real.exp (-mu * lam * k)))) :
    effectiveAmbiguity K p amb ≤ M * C_p * lyapunovRashomonRatio K lam dt r := by
  have henv := effectiveAmbiguity_le_of_envelope K mu lam M p r amb hbound
  have hrem_nonneg :
      0 ≤ M * (∑ k ∈ Finset.Icc 1 K, p k * r k * Real.exp (-mu * lam * k)) :=
    mul_nonneg hM (Finset.sum_nonneg fun k hk ↦
      mul_nonneg (mul_nonneg (hbound k hk).1 (hr k hk)) (Real.exp_pos _).le)
  have hsum : ∑ k ∈ Finset.Icc 1 K, p k * r k ≤ C_p * lyapunovRashomonRatio K lam dt r := by
    calc
      ∑ k ∈ Finset.Icc 1 K, p k * r k
          ≤ ∑ k ∈ Finset.Icc 1 K, C_p * (lyapunovNormWeight K lam dt k * r k) :=
        Finset.sum_le_sum fun k hk ↦ by
          linarith [mul_le_mul_of_nonneg_right (halign k hk) (hr k hk)]
      _ = C_p * lyapunovRashomonRatio K lam dt r := by
        rw [← Finset.mul_sum, lyapunovRashomonRatio_apply]
  calc
    effectiveAmbiguity K p amb ≤ M * (∑ k ∈ Finset.Icc 1 K, p k * r k) := by linarith
    _ ≤ M * (C_p * lyapunovRashomonRatio K lam dt r) := mul_le_mul_of_nonneg_left hsum hM
    _ = M * C_p * lyapunovRashomonRatio K lam dt r := by ring

/-- Aligned Lyapunov-weighted multiplicity bound with horizon-independent constant `C_p = 1`. -/
theorem effectiveAmbiguity_le_lyapunovRashomonRatio_aligned (K : ℕ) (lam dt mu M : ℝ)
    (r amb : ℕ → ℝ) (hM : 0 ≤ M) (hr : ∀ k ∈ Finset.Icc 1 K, 0 ≤ r k)
    (hamb : ∀ k ∈ Finset.Icc 1 K,
      amb k ≤ r k * (M * (1 - Real.exp (-mu * lam * k)))) :
    effectiveAmbiguity K (lyapunovNormWeight K lam dt) amb ≤
      M * lyapunovRashomonRatio K lam dt r := by
  have h := effectiveAmbiguity_le_lyapunovRashomonRatio K lam dt mu M 1
    (lyapunovNormWeight K lam dt) r amb hM hr (fun k _ ↦ by rw [one_mul])
    (fun k hk ↦ ⟨lyapunovNormWeight_nonneg K lam dt k, hamb k hk⟩)
  simpa only [mul_one] using h

/-- `K`-uniform Lyapunov-weighted multiplicity bound for normalized geometric horizon weights
`q ^ k / ∑ j, q ^ j` whenever `0 < q ≤ exp (-lam * dt)` and `0 < lam * dt`. -/
theorem effectiveAmbiguity_le_lyapunovRashomonRatio_geometric {K : ℕ} (hK : 1 ≤ K)
    {q lam dt mu M : ℝ} (hq_pos : 0 < q) (hlam_dt : 0 < lam * dt)
    (hq : q ≤ Real.exp (-lam * dt)) (hM : 0 ≤ M) (r amb : ℕ → ℝ)
    (hr : ∀ k ∈ Finset.Icc 1 K, 0 ≤ r k)
    (hamb : ∀ k ∈ Finset.Icc 1 K,
      amb k ≤ r k * (M * (1 - Real.exp (-mu * lam * k)))) :
    effectiveAmbiguity K (geometricWeight K q) amb ≤
      M * (1 / (1 - Real.exp (-lam * dt))) * lyapunovRashomonRatio K lam dt r :=
  effectiveAmbiguity_le_lyapunovRashomonRatio K lam dt mu M
    (1 / (1 - Real.exp (-lam * dt))) (geometricWeight K q) r amb hM hr
    (fun _ hk ↦ geometricWeight_le_lyapunovNormWeight hK hq_pos hlam_dt hq hk)
    (fun k hk ↦ ⟨geometricWeight_nonneg K hq_pos.le k, hamb k hk⟩)

/-- Measure-theoretic horizon-disagreement multiplicity bound linking `rashomonRatio` and
`horizonMaxDisagreement` to `lyapunovRashomonRatio`. -/
theorem effectiveAmbiguity_le_of_horizonMaxDisagreement {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (Xhat : H → ℕ → Ω → E) (L : ℕ → H → ℝ)
    (S : Finset H) (eps : ℕ → ℝ) (K : ℕ) (lam dt mu M C_p : ℝ) (p amb : ℕ → ℝ)
    (hM : 0 ≤ M) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam)
    (halign : ∀ k ∈ Finset.Icc 1 K, p k ≤ C_p * lyapunovNormWeight K lam dt k)
    (hamb : ∀ k ∈ Finset.Icc 1 K,
      0 ≤ p k ∧ amb k ≤ rashomonRatio L S eps k * horizonMaxDisagreement μ Xhat L S eps k)
    (hdis : ∀ k ∈ Finset.Icc 1 K, ∀ h₁ ∈ rashomonFinset (L k) S (eps k),
      ∀ h₂ ∈ rashomonFinset (L k) S (eps k),
      forecastDisagreement μ Xhat k h₁ h₂ ≤ M * (1 - Real.exp (-mu * lam * k))) :
    effectiveAmbiguity K p amb ≤
      M * C_p * lyapunovRashomonRatio K lam dt (rashomonRatio L S eps) := by
  refine effectiveAmbiguity_le_lyapunovRashomonRatio K lam dt mu M C_p p
    (rashomonRatio L S eps) amb hM (fun k _ ↦ rashomonRatio_nonneg L S eps k) halign ?_
  intro k hk
  exact ⟨(hamb k hk).1, (hamb k hk).2.trans (mul_le_mul_of_nonneg_left
    (horizonMaxDisagreement_le μ Xhat L S eps k
      (chaoticSaturationEnvelope_nonneg hM hmu hlam k) (hdis k hk))
    (rashomonRatio_nonneg L S eps k))⟩

/-- Upper bound for any horizon-weighted sum in terms of the classical uniform Rashomon ratio
with sharp constant `C_unif = K * sup' (Icc 1 K) p`. -/
theorem sum_mul_le_uniformRashomonRatio {K : ℕ} (hK : 1 ≤ K) (p r : ℕ → ℝ)
    (hr : ∀ k ∈ Finset.Icc 1 K, 0 ≤ r k) :
    ∑ k ∈ Finset.Icc 1 K, p k * r k ≤
      ((K : ℝ) * (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK) p) *
        uniformRashomonRatio K r := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKne' := Finset.nonempty_Icc.mpr hK
  rw [uniformRashomonRatio_apply]
  have hconst : ((K : ℝ) * (Finset.Icc 1 K).sup' hKne' p) *
      ((1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, r k) =
      ∑ k ∈ Finset.Icc 1 K, (Finset.Icc 1 K).sup' hKne' p * r k := by
    rw [← Finset.mul_sum]; field_simp [hKne]
  rw [hconst]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' p hk) (hr k hk)

/-- Tightness of `C_unif = K * sup' (Icc 1 K) p`: every strictly smaller constant `C < C_unif`
is violated by a `{0, 1}` Dirac indicator at a maximizing horizon. -/
theorem exists_violating_uniformRashomonRatio {K : ℕ} (hK : 1 ≤ K) (p : ℕ → ℝ) {C : ℝ}
    (hC : C < (K : ℝ) * (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK) p) :
    ∃ r : ℕ → ℝ, (∀ k, 0 ≤ r k ∧ r k ≤ 1) ∧
      C * uniformRashomonRatio K r < ∑ k ∈ Finset.Icc 1 K, p k * r k := by
  have hKne' := Finset.nonempty_Icc.mpr hK
  obtain ⟨k₀, hk₀, hsup⟩ := Finset.exists_mem_eq_sup' hKne' p
  let r : ℕ → ℝ := fun k ↦ if k = k₀ then 1 else 0
  refine ⟨r, fun k ↦ by dsimp only [r]; split_ifs <;> norm_num, ?_⟩
  have hsum_pr : ∑ k ∈ Finset.Icc 1 K, p k * r k = p k₀ := by
    have hterm : ∀ k ∈ Finset.Icc 1 K, p k * r k = if k = k₀ then p k₀ else 0 := fun k _ ↦ by
      dsimp only [r]; split_ifs with hk <;> [subst hk; skip] <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hk₀]
  have hsum_r : ∑ k ∈ Finset.Icc 1 K, r k = 1 := by rw [Finset.sum_ite_eq']; simp [hk₀]
  rw [hsum_pr, uniformRashomonRatio_apply, hsum_r, mul_one]
  rw [hsup] at hC
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show C * (1 / (K : ℝ)) = C / (K : ℝ) by ring]
  exact (div_lt_div_of_pos_right hC hKpos).trans_eq (mul_div_cancel_left₀ _ hKpos.ne')

/-- Sharp optimality characterization for bounding `∑ k ∈ Icc 1 K, p k * r k` via the classical
uniform Rashomon ratio: `C_unif = K * sup' (Icc 1 K) p` is both valid and optimal. -/
theorem sum_mul_le_uniformRashomonRatio_sharp {K : ℕ} (hK : 1 ≤ K) (p : ℕ → ℝ) :
    let C_unif := (K : ℝ) * (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK) p
    (∀ r : ℕ → ℝ, (∀ k ∈ Finset.Icc 1 K, 0 ≤ r k) →
      ∑ k ∈ Finset.Icc 1 K, p k * r k ≤ C_unif * uniformRashomonRatio K r) ∧
    (∀ C : ℝ, C < C_unif → ∃ r : ℕ → ℝ, (∀ k, 0 ≤ r k ∧ r k ≤ 1) ∧
      C * uniformRashomonRatio K r < ∑ k ∈ Finset.Icc 1 K, p k * r k) :=
  ⟨fun r hr ↦ sum_mul_le_uniformRashomonRatio hK p r hr,
   fun _ hC ↦ exists_violating_uniformRashomonRatio hK p hC⟩

/-- Closed-form expression for the uniform-ratio sharp constant of `lyapunovNormWeight`. -/
theorem uniformConstant_lyapunovNormWeight_eq {K : ℕ} (hK : 1 ≤ K) {lam dt : ℝ}
    (h : 0 < lam * dt) :
    (K : ℝ) * (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK) (lyapunovNormWeight K lam dt) =
      (K : ℝ) * lyapunovNormWeight K lam dt 1 ∧
    (K : ℝ) * lyapunovNormWeight K lam dt 1 =
      (K : ℝ) * (1 - Real.exp (-lam * dt)) / (1 - Real.exp (-(K : ℝ) * lam * dt)) := by
  have hKne' := Finset.nonempty_Icc.mpr hK
  have hsup : (Finset.Icc 1 K).sup' hKne' (lyapunovNormWeight K lam dt) =
      lyapunovNormWeight K lam dt 1 := le_antisymm
    (Finset.sup'_le hKne' _ fun k hk ↦ lyapunovNormWeight_antitone K h.le (Finset.mem_Icc.mp hk).1)
    (Finset.le_sup' (lyapunovNormWeight K lam dt) (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩))
  refine ⟨by rw [hsup], ?_⟩
  rw [lyapunovNormWeight_one_eq hK h.ne']; ring

/-- Linear lower bound `K * (1 - exp (-lam * dt)) ≤ C_unif` on the uniform-ratio constant of
`lyapunovNormWeight`. -/
theorem uniformConstant_lyapunovNormWeight_ge {K : ℕ} (hK : 1 ≤ K) {lam dt : ℝ}
    (h : 0 < lam * dt) :
    (K : ℝ) * (1 - Real.exp (-lam * dt)) ≤
      (K : ℝ) * (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK)
        (lyapunovNormWeight K lam dt) := by
  rw [(uniformConstant_lyapunovNormWeight_eq hK h).1]
  exact mul_le_mul_of_nonneg_left (one_sub_exp_le_lyapunovNormWeight_one hK h)
    (Nat.cast_nonneg K)

/-- For `2 ≤ K` and `0 < lam * dt`, the sharp classical uniform-ratio constant strictly exceeds
the Lyapunov-weighted constant `1`. -/
theorem one_lt_uniformConstant_lyapunovNormWeight {K : ℕ} (hK : 2 ≤ K) {lam dt : ℝ}
    (h : 0 < lam * dt) :
    1 < (K : ℝ) * (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr (by omega))
      (lyapunovNormWeight K lam dt) := by
  have hK1 : 1 ≤ K := by omega
  rw [(uniformConstant_lyapunovNormWeight_eq hK1 h).1]
  have hsum_eq : ∑ _k ∈ Finset.Icc 1 K, lyapunovNormWeight K lam dt 1 =
      (K : ℝ) * lyapunovNormWeight K lam dt 1 := by
    rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  rw [← hsum_eq, ← sum_lyapunovNormWeight_eq_one hK1 lam dt]
  exact Finset.sum_lt_sum (fun k hk ↦ lyapunovNormWeight_antitone K h.le (Finset.mem_Icc.mp hk).1)
    ⟨2, Finset.mem_Icc.mpr ⟨by omega, hK⟩, lyapunovNormWeight_strictAnti hK1 h (by omega)⟩

/-! ### Concrete Intended-Domain Chaotic Forecasting Witness -/

/-- Concrete `Fin 10` chaotic forecasting witness linking `horizonMseLoss` and `rashomonFinset` to
`rashomonRatio`, `horizonMaxDisagreement`, `lyapunovRashomonRatio`, and `uniformRashomonRatio`
for `K = 10`, `lam = 1`, `dt = 1`, exhibiting shrinking Rashomon sets, aligned ambiguity bound
`C = 1`, linear uniform-constant inflation `5 < C_unif`, and strict ratio separation. -/
theorem exists_chaotic_rashomon_metric_separation :
    ∃ (S : Finset (Fin 10)) (μ : Measure Unit)
      (X : ℕ → Unit → EuclideanSpace ℝ (Fin 1))
      (Xhat : Fin 10 → ℕ → Unit → EuclideanSpace ℝ (Fin 1))
      (eps : ℕ → ℝ),
      IsProbabilityMeasure μ ∧
      S.Nonempty ∧
      let L := horizonMseLoss μ X Xhat
      let r := rashomonRatio L S eps
      let w := lyapunovNormWeight 10 1 1
      let amb := fun k ↦ r k * horizonMaxDisagreement μ Xhat L S eps k
      let C_unif := (10 : ℝ) * (Finset.Icc 1 10).sup' (Finset.nonempty_Icc.mpr (by norm_num)) w
      (∀ k ∈ Finset.Icc 1 10, 0 < r k ∧ r k ≤ 1) ∧
      r 4 < r 1 ∧
      effectiveAmbiguity 10 w amb ≤ 40 * lyapunovRashomonRatio 10 1 1 r ∧
      (10 : ℝ) * (1 - Real.exp (-1)) ≤ C_unif ∧
      5 < C_unif ∧
      1 < C_unif ∧
      uniformRashomonRatio 10 r < lyapunovRashomonRatio 10 1 1 r := by
  let S : Finset (Fin 10) := Finset.univ
  let μ : Measure Unit := Measure.dirac ()
  let X : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let Xhat : Fin 10 → ℕ → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun h k _ ↦ !₂[(h.val : ℝ) * (2 : ℝ) ^ k]
  let eps : ℕ → ℝ := fun _ ↦ 100
  have hS : S.Nonempty := Finset.univ_nonempty
  let L := horizonMseLoss μ X Xhat
  let r := rashomonRatio L S eps
  let w := lyapunovNormWeight 10 1 1
  let amb := fun k ↦ r k * horizonMaxDisagreement μ Xhat L S eps k
  let C_unif := (10 : ℝ) * (Finset.Icc 1 10).sup' (Finset.nonempty_Icc.mpr (by norm_num)) w
  have hL : ∀ k (h : Fin 10), L k h = (h.val : ℝ) ^ 2 * (4 : ℝ) ^ k := by
    intro k h
    simp only [L, horizonMseLoss_def, mseLoss_def, μ, integral_dirac, X, Xhat, zero_sub, norm_neg,
      EuclideanSpace.real_norm_sq_eq]
    have hx : (![((h.val : ℝ) * (2 : ℝ) ^ k)] : Fin 1 → ℝ) 0 = (h.val : ℝ) * (2 : ℝ) ^ k := rfl
    rw [Fin.sum_univ_one, hx, mul_pow, show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num]
  have hopt : ∀ k, optimalLoss (L k) (S : Set (Fin 10)) = 0 := fun k ↦
    (optimalLoss_eq_of_isMinOn (Finset.mem_coe.mpr (Finset.mem_univ (0 : Fin 10))) fun h _ ↦ by
      change L k 0 ≤ L k h; rw [hL, hL]
      simp only [Fin.val_zero, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
      positivity).trans (by simp [hL])
  have hmem : ∀ k (h : Fin 10),
      h ∈ rashomonFinset (L k) S (eps k) ↔ (h.val : ℝ) ^ 2 * (4 : ℝ) ^ k ≤ 100 := fun k h ↦ by
    rw [mem_rashomonFinset]; simp only [S, Finset.mem_univ, hopt, zero_add, eps, hL, true_and]
  have hexp1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
  have hr_pos : ∀ k ∈ Finset.Icc 1 10, 0 < r k ∧ r k ≤ 1 := fun k _ ↦
    ⟨rashomonRatio_pos L hS eps (by norm_num : (0 : ℝ) ≤ eps k), rashomonRatio_le_one L S eps k⟩
  have hScard : (S.card : ℝ) = 10 := by simp [S]
  have hr_eq : ∀ k m : ℕ, (m : ℝ) ^ 2 * (4 : ℝ) ^ k ≤ 100 →
      100 < ((m + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ k →
      r k = ((Finset.univ.filter fun h : Fin 10 ↦ h.val ≤ m).card : ℝ) / 10 := by
    intro k m hm_le hm_gt
    have hfilt : rashomonFinset (L k) S (eps k) =
        Finset.univ.filter fun h : Fin 10 ↦ h.val ≤ m := by
      ext h; rw [hmem, Finset.mem_filter, and_iff_right (Finset.mem_univ h)]
      constructor
      · intro hh; by_contra hgt
        have hinc : (((m + 1 : ℕ) : ℝ)) ≤ (h.val : ℝ) :=
          Nat.cast_le.mpr (by omega : m + 1 ≤ h.val)
        have hsq : (((m + 1 : ℕ) : ℝ)) ^ 2 ≤ (h.val : ℝ) ^ 2 := by nlinarith
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
      · intro hle
        have hle' : (h.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
        have hsq : (h.val : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
    rw [show r k = rashomonRatio L S eps k from rfl, rashomonRatio_apply, hfilt, hScard]
  have hr1 : r 1 = 6 / 10 := by
    rw [hr_eq 1 5 (by norm_num) (by norm_num),
      show (Finset.univ.filter fun h : Fin 10 ↦ h.val ≤ 5).card = 6 by decide]; norm_num
  have hr2 : r 2 = 3 / 10 := by
    rw [hr_eq 2 2 (by norm_num) (by norm_num),
      show (Finset.univ.filter fun h : Fin 10 ↦ h.val ≤ 2).card = 3 by decide]; norm_num
  have hr3 : r 3 = 2 / 10 := by
    rw [hr_eq 3 1 (by norm_num) (by norm_num),
      show (Finset.univ.filter fun h : Fin 10 ↦ h.val ≤ 1).card = 2 by decide]; norm_num
  have hr_ge4 : ∀ k, 4 ≤ k → r k = 1 / 10 := fun k hk ↦ by
    have hpow : (256 : ℝ) ≤ (4 : ℝ) ^ k :=
      (show (256 : ℝ) = (4 : ℝ) ^ 4 by norm_num).symm ▸ pow_le_pow_right₀ (by norm_num) hk
    have hgt : 100 < ((0 + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ k := by
      simp only [zero_add, Nat.cast_one, one_pow, one_mul]; linarith
    rw [hr_eq k 0 (by norm_num) hgt,
      show (Finset.univ.filter fun h : Fin 10 ↦ h.val ≤ 0).card = 1 by decide]; norm_num
  have hr4 : r 4 = 1 / 10 := hr_ge4 4 le_rfl
  have hamb_bound : effectiveAmbiguity 10 w amb ≤ 40 * lyapunovRashomonRatio 10 1 1 r := by
    change effectiveAmbiguity 10 w amb ≤ 40 * lyapunovRashomonRatio 10 1 1 (rashomonRatio L S eps)
    have h0 := effectiveAmbiguity_le_of_horizonMaxDisagreement μ Xhat L S eps 10 1 1 1 40 1 w amb
      (by norm_num) (by norm_num) (by norm_num) (fun _ _ ↦ by rw [one_mul])
      (fun k _ ↦ ⟨lyapunovNormWeight_nonneg 10 1 1 k, le_rfl⟩) ?_
    · linarith
    · intro k hk h₁ hh₁ h₂ hh₂
      have hb : ∀ h ∈ rashomonFinset (L k) S (eps k), |(h.val : ℝ) * (2 : ℝ) ^ k| ≤ 10 := by
        intro h hh; have hdis := (hmem k h).mp hh
        rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs, mul_pow,
          show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
            rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num]; linarith
      have hfd : forecastDisagreement μ Xhat k h₁ h₂ ≤ 20 := by
        simp only [forecastDisagreement_apply, μ, integral_dirac, Xhat]
        have hnorm : ‖(!₂[(h₁.val : ℝ) * (2 : ℝ) ^ k] : EuclideanSpace ℝ (Fin 1)) -
            !₂[(h₂.val : ℝ) * (2 : ℝ) ^ k]‖ =
            |(h₁.val : ℝ) * (2 : ℝ) ^ k - (h₂.val : ℝ) * (2 : ℝ) ^ k| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
        rw [hnorm]; exact (abs_sub _ _).trans (by linarith [hb h₁ hh₁, hb h₂ hh₂])
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hexpk : Real.exp (-1 * 1 * (k : ℝ)) ≤ Real.exp (-1 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
  have hC_ge : (10 : ℝ) * (1 - Real.exp (-1)) ≤ C_unif := by
    have hge := uniformConstant_lyapunovNormWeight_ge (K := 10) (by norm_num) (lam := 1) (dt := 1)
      (by norm_num)
    rw [mul_one] at hge; exact hge
  have h5_lt : 5 < C_unif := by linarith
  have h1_lt : 1 < C_unif := by linarith
  have hsep : uniformRashomonRatio 10 r < lyapunovRashomonRatio 10 1 1 r := by
    have hunif : uniformRashomonRatio 10 r = 18 / 100 := by
      have h1234 : Finset.Icc 1 10 = insert 1 (insert 2 (insert 3 (Finset.Icc 4 10))) := by decide
      have htail : ∑ k ∈ Finset.Icc 4 10, r k = 7 * (1 / 10) := by
        rw [Finset.sum_congr rfl fun k hk ↦ hr_ge4 k (Finset.mem_Icc.mp hk).1,
          Finset.sum_const, Nat.card_Icc]
        norm_num
      rw [uniformRashomonRatio_apply, h1234, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), hr1, hr2, hr3, htail]
      norm_num
    have hlyap : 3 / 10 < lyapunovRashomonRatio 10 1 1 r := by
      have hw1_ge : 1 - Real.exp (-1 : ℝ) ≤ w 1 := by
        have h1 := one_sub_exp_le_lyapunovNormWeight_one (K := 10) (by norm_num) (lam := 1)
          (dt := 1) (by norm_num)
        rw [mul_one] at h1; exact h1
      have hterm1 : w 1 * r 1 ≤ lyapunovRashomonRatio 10 1 1 r := by
        rw [lyapunovRashomonRatio_apply]
        exact Finset.single_le_sum
          (fun k hk ↦ mul_nonneg (lyapunovNormWeight_nonneg 10 1 1 k) (hr_pos k hk).1.le)
          (by decide)
      have hmul1 : (3 : ℝ) / 10 < w 1 * r 1 := by rw [hr1]; linarith
      exact hmul1.trans_le hterm1
    linarith
  refine ⟨S, μ, X, Xhat, eps, inferInstance, hS, ?_⟩
  dsimp only
  refine ⟨hr_pos, ?_, hamb_bound, hC_ge, h5_lt, h1_lt, hsep⟩
  change r 4 < r 1
  rw [hr4, hr1]; norm_num

end Papers.arxiv_2605_05218
