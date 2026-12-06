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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Barrier Parameters and Algebraic Bounds for Matrix Spencer

This module defines the numerical constants and scaling parameters (`spencerL`, `partialRadius`,
`etaParam`, `bParam`, `alphaParam`) from Section 2 of Nikhil Bansal and Yunbum Kook, *A Simpler
Proof of the Matrix Spencer Theorem* (`arXiv:2609.16100`), together with the elementary parameter
inequalities needed for the curvature verification (`1 + 1 / b ≤ α`, `η ≤ 1 / 64`) and the final
interpolation derivative bound.

## Main declarations

- `Papers.«arxiv-2609.16100».spencerL`, `Papers.«arxiv-2609.16100».partialRadius`,
  `Papers.«arxiv-2609.16100».etaParam`, `Papers.«arxiv-2609.16100».bParam`,
  `Papers.«arxiv-2609.16100».alphaParam`: partial-coloring radius $r = L d^{1/3} n^{1/6}$ with
  $L = 36$, dimensionless scale $\eta = n / r^2$, and barrier weights $b = 16 \sqrt{\eta}$,
  $\alpha = 16 / \sqrt{\eta}$.
- `Papers.«arxiv-2609.16100».etaParam_le`,
  `Papers.«arxiv-2609.16100».one_add_inv_bParam_le_alphaParam`,
  `Papers.«arxiv-2609.16100».bParam_le_alphaParam`,
  `Papers.«arxiv-2609.16100».alphaParam_gt`: key parameter inequalities for $1 \le n \le d$ and
  $L \ge 36$.
- `Papers.«arxiv-2609.16100».neg_logPartitionF_deriv_bound`: verification that
  $2 (b (8 \eta d) + \alpha (128 \eta^2 d)) \le n / 10$ at $L = 36$.

## Source correspondence

- Section 2 (`\label{sec:general}`), eqs. `\eqref{eq:general-parameters}`: `spencerL`,
  `partialRadius`, `etaParam`, `bParam`, `alphaParam`, `etaParam_le`,
  `one_add_inv_bParam_le_alphaParam`, `neg_logPartitionF_deriv_bound`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_16100

/-- The partial-coloring constant $L = 36$. -/
def spencerL : ℝ := 36

/-- The partial-coloring radius $r = L d^{1/3} n^{1/6}$. -/
def partialRadius (L : ℝ) (d n : ℕ) : ℝ :=
  L * (d : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6)

/-- The dimensionless parameter $\eta = n / r^2$. -/
def etaParam (L : ℝ) (d n : ℕ) : ℝ :=
  (n : ℝ) / (partialRadius L d n) ^ 2

/-- The quadratic-term weight $b = 16 \sqrt{\eta}$. -/
def bParam (L : ℝ) (d n : ℕ) : ℝ :=
  16 * √(etaParam L d n)

/-- The higher-order barrier weight $\alpha = 16 / \sqrt{\eta}$. -/
def alphaParam (L : ℝ) (d n : ℕ) : ℝ :=
  16 / √(etaParam L d n)

/-- Definitional equation for `Papers.«arxiv-2609.16100».spencerL`. -/
theorem spencerL_def : spencerL = 36 := rfl

/-- Definitional equation for `Papers.«arxiv-2609.16100».partialRadius`. -/
theorem partialRadius_def (L : ℝ) (d n : ℕ) :
    partialRadius L d n = L * (d : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) := rfl

/-- Definitional equation for `Papers.«arxiv-2609.16100».etaParam`. -/
theorem etaParam_def (L : ℝ) (d n : ℕ) :
    etaParam L d n = (n : ℝ) / (partialRadius L d n) ^ 2 := rfl

/-- Definitional equation for `Papers.«arxiv-2609.16100».bParam`. -/
theorem bParam_def (L : ℝ) (d n : ℕ) :
    bParam L d n = 16 * √(etaParam L d n) := rfl

/-- Definitional equation for `Papers.«arxiv-2609.16100».alphaParam`. -/
theorem alphaParam_def (L : ℝ) (d n : ℕ) :
    alphaParam L d n = 16 / √(etaParam L d n) := rfl

/-- Positivity of `partialRadius L d n` for `1 ≤ n ≤ d` and `L ≥ 36`. -/
theorem partialRadius_pos {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L) :
    0 < partialRadius L d n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [partialRadius_def]
  positivity

/-- Positivity of `etaParam L d n` for `1 ≤ n ≤ d` and `L ≥ 36`. -/
theorem etaParam_pos {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L) :
    0 < etaParam L d n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr_pos := partialRadius_pos hn hnd hL
  rw [etaParam_def]
  positivity

/-- Positivity of `bParam L d n` for `1 ≤ n ≤ d` and `L ≥ 36`. -/
theorem bParam_pos {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L) :
    0 < bParam L d n := by
  have hη := etaParam_pos hn hnd hL
  rw [bParam_def]
  positivity

/-- Positivity of `alphaParam L d n` for `1 ≤ n ≤ d` and `L ≥ 36`. -/
theorem alphaParam_pos {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L) :
    0 < alphaParam L d n := by
  have hη := etaParam_pos hn hnd hL
  rw [alphaParam_def]
  positivity

/-- Closed-form expression $\eta = L^{-2} (n / d)^{2/3}$. -/
theorem etaParam_eq_rpow {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L) :
    etaParam L d n = L ^ (-2 : ℝ) * ((n : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hL_pos : 0 < L := by linarith
  have hd_pow : ((d : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (d : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_pos.le]
    norm_num
  have hn_pow : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hn_split : (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hL_rpow : L ^ (-2 : ℝ) = 1 / L ^ 2 := by
    rw [Real.rpow_neg hL_pos.le, Real.rpow_ofNat, inv_eq_one_div]
  rw [etaParam_def, partialRadius_def, show (L * (d : ℝ) ^ ((1 : ℝ) / 3) *
      (n : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = L ^ 2 * ((d : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 *
      ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 by ring, hd_pow, hn_pow,
    Real.div_rpow hn_pos.le hd_pos.le, hL_rpow]
  norm_num only
  have hn13 : (n : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hd23 : (d : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
  conv_lhs => lhs; rw [hn_split]
  field_simp

private lemma etaParam_le_inv_sq {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L) :
    etaParam L d n ≤ 1 / L ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [etaParam_eq_rpow hn hnd hL, Real.rpow_neg (by linarith)]
  norm_num only
  have hrpow : ((n : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one
    (div_nonneg hn_pos.le hd_pos.le) ((div_le_one hd_pos).mpr (by exact_mod_cast hnd)) (by norm_num)
  simpa [one_div] using mul_le_mul_of_nonneg_left hrpow (by positivity)

/-- Upper bound $\eta \le 1 / 64$ when $1 \le n \le d$ and $L \ge 36$. -/
theorem etaParam_le {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L) :
    etaParam L d n ≤ 1 / 64 :=
  (etaParam_le_inv_sq hn hnd hL).trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))

/-- Curvature parameter comparison $1 + b^{-1} \le \alpha$ for $1 \le n \le d$ and $L \ge 36$. -/
theorem one_add_inv_bParam_le_alphaParam {L : ℝ} {d n : ℕ}
    (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L) :
    1 + 1 / bParam L d n ≤ alphaParam L d n := by
  have hsqrt_pos : 0 < √(etaParam L d n) := Real.sqrt_pos.mpr (etaParam_pos hn hnd hL)
  have hsqrt_le : √(etaParam L d n) ≤ 1 / 8 :=
    (Real.sqrt_le_sqrt (etaParam_le hn hnd hL)).trans_eq
      (by rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  rw [bParam_def, alphaParam_def, le_div_iff₀ hsqrt_pos,
    show (1 + 1 / (16 * √(etaParam L d n))) * √(etaParam L d n) =
      √(etaParam L d n) + 1 / 16 by field_simp]
  linarith

/-- Ordering $b \le \alpha$ for $1 \le n \le d$ and $L \ge 36$. -/
theorem bParam_le_alphaParam {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L) :
    bParam L d n ≤ alphaParam L d n := by
  have hη_pos := etaParam_pos hn hnd hL
  have hη_le := etaParam_le hn hnd hL
  rw [bParam_def, alphaParam_def, le_div_iff₀ (Real.sqrt_pos.mpr hη_pos)]
  nlinarith [Real.mul_self_sqrt hη_pos.le]

/-- Lower bound $\alpha \ge 576$ for $1 \le n \le d$ and $L \ge 36$. -/
theorem alphaParam_gt {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L) :
    576 ≤ alphaParam L d n := by
  have hsqrt_le : √(etaParam L d n) ≤ 1 / L :=
    (Real.sqrt_le_sqrt (etaParam_le_inv_sq hn hnd hL)).trans_eq
      (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by linarith)])
  rw [alphaParam_def, le_div_iff₀ (Real.sqrt_pos.mpr (etaParam_pos hn hnd hL))]
  have h1 : 576 * √(etaParam L d n) ≤ 576 * (1 / L) :=
    mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
  have h2 : 576 * (1 / L) ≤ 16 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith
  exact h1.trans h2

/-- Analytic interpolation bound $2(b (8 \eta d) + \alpha (128 \eta^2 d)) \le n / 10$ at
$L = 36$. -/
theorem neg_logPartitionF_deriv_bound {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) :
    (2 : ℝ) * (bParam spencerL d n * (8 * etaParam spencerL d n * (d : ℝ)) +
      alphaParam spencerL d n * (128 * (etaParam spencerL d n) ^ 2 * (d : ℝ))) ≤
      (n : ℝ) / 10 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hL : (36 : ℝ) ≤ spencerL := by rw [spencerL_def]
  have hη_pos := etaParam_pos hn hnd hL
  set η := etaParam spencerL d n
  have hη_pow : η ^ (3 : ℕ) = spencerL ^ (-6 : ℝ) * ((n : ℝ) / (d : ℝ)) ^ 2 := by
    rw [show η = spencerL ^ (-2 : ℝ) * ((n : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) from
      etaParam_eq_rpow hn hnd hL, mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_nonneg hn_pos.le hd_pos.le),
      ← Real.rpow_natCast ((n : ℝ) / (d : ℝ)) 2]
    norm_num
  have hid : (2 : ℝ) * (bParam spencerL d n * (8 * η * (d : ℝ)) +
      alphaParam spencerL d n * (128 * η ^ 2 * (d : ℝ))) = 4352 * √η * η * (d : ℝ) := by
    rw [bParam_def, alphaParam_def]
    change (2 : ℝ) * (16 * √η * (8 * η * (d : ℝ)) + 16 / √η * (128 * η ^ 2 * (d : ℝ))) = _
    have hsqrt_ne : √η ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
    field_simp
    rw [Real.sq_sqrt hη_pos.le]
    ring
  have hid_sq : ((2 : ℝ) * (bParam spencerL d n * (8 * η * (d : ℝ)) +
      alphaParam spencerL d n * (128 * (etaParam spencerL d n) ^ 2 * (d : ℝ)))) ^ 2 =
      (4352 / 46656 * (n : ℝ)) ^ 2 := by
    change ((2 : ℝ) * (bParam spencerL d n * (8 * η * (d : ℝ)) +
      alphaParam spencerL d n * (128 * η ^ 2 * (d : ℝ)))) ^ 2 = _
    rw [hid, show (4352 * √η * η * (d : ℝ)) ^ 2 =
        4352 ^ 2 * ((√η * √η) * η ^ 2) * (d : ℝ) ^ 2 by ring,
      Real.mul_self_sqrt hη_pos.le, show η * η ^ 2 = η ^ 3 by ring, hη_pow, spencerL_def,
      show (36 : ℝ) ^ (-6 : ℝ) = 1 / 46656 ^ 2 by rw [Real.rpow_neg (by norm_num)]; norm_num]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp
  have hnonneg : 0 ≤ (2 : ℝ) * (bParam spencerL d n * (8 * η * (d : ℝ)) +
      alphaParam spencerL d n * (128 * η ^ 2 * (d : ℝ))) := by
    have := bParam_pos hn hnd hL
    have := alphaParam_pos hn hnd hL
    positivity
  rw [(sq_eq_sq₀ hnonneg (by positivity)).mp hid_sq]
  linarith

end Papers.arxiv_2609_16100
