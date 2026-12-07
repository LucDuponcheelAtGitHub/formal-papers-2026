module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00322.NormEquivConv

import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Discrete Bourgain–Morrey Spaces: Norm Axioms, Translations, and $\ell^1(\mathbb{Z})$-Convolution

This module formalizes the Banach norm axioms for `centeredNorm` and `dyadicLengthNorm`,
translation invariance and dyadic quasi-invariance (Lemma 3.7(i)), and the discrete convolution
product on $\ell^1(\mathbb{Z})$ of `arXiv:2602.00322v2` under standard Lean axioms. The
$\ell^1(\mathbb{Z})$-convolution action on `BourgainMorreySeq` is formalized in
`Papers.arxiv_2602_00322.Conv`.

## Main declarations

* **Norm axioms for the equivalent norms**:
  - `Papers.arxiv_2602_00322.centeredNorm_nonneg`,
    `Papers.arxiv_2602_00322.centeredNorm_eq_zero_iff`,
    `Papers.arxiv_2602_00322.centeredNorm_smul`,
    `Papers.arxiv_2602_00322.centeredNorm_add_le`,
    `Papers.arxiv_2602_00322.centeredNorm_le_of_abs_le` and dyadic-length analogues.
* **Translation operators and invariance**:
  - `Papers.arxiv_2602_00322.MemBourgainMorrey.shift`,
    `Papers.arxiv_2602_00322.BourgainMorreySeq.shift`: bounded translation operators on
    `BourgainMorreySeq p q r`.
  - `Papers.arxiv_2602_00322.centeredNorm_shift`,
    `Papers.arxiv_2602_00322.dyadicLengthNorm_shift`: exact translation invariance for the
    centered and dyadic-length norms.
  - `Papers.arxiv_2602_00322.BourgainMorreySeq.norm_shift_le`,
    `Papers.arxiv_2602_00322.BourgainMorreySeq.norm_shift_self`,
    `Papers.arxiv_2602_00322.exists_dyadic_norm_shift_ne`: dyadic quasi-invariance for all
    $1 \le p \le q \le \infty, 1 \le r \le \infty$, exact dyadic invariance when $r = p$, and a
    counterexample showing dyadic shift invariance fails when $r \ne p$.
* **Discrete $\ell^1(\mathbb{Z})$-convolution**:
  - `Papers.arxiv_2602_00322.seqConv`: discrete convolution
    $(x * y)_k = \sum_{n \in \mathbb{Z}} x_{k - n} y_n$.
  - `Papers.arxiv_2602_00322.lpOneConv`: $\ell^1(\mathbb{Z})$ convolution multiplication with
    submultiplicativity, commutativity, and unit element.

## Source correspondence

* Section 3.2, Lemma 3.7:
  - Translation invariance: `centeredNorm_shift`, `dyadicLengthNorm_shift`,
    `BourgainMorreySeq.norm_shift_le`, `BourgainMorreySeq.norm_shift_self`,
    `exists_dyadic_norm_shift_ne`.
  - Convolution foundations: `seqConv`, `lpOneConv`, `norm_lpOneConv_le`.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

private theorem inv_toReal_pos' {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp

/-! ### Section 1: Norm axioms for `centeredNorm` and `dyadicLengthNorm` -/

/-- Monotonicity of `centeredENorm` under pointwise absolute-value bounds. -/
theorem centeredENorm_le_of_abs_le {p q r : ℝ≥0∞} [Fact (1 ≤ r)]
    {x y : ℤ → ℝ} (hxy : ∀ l : ℤ, |x l| ≤ |y l|) :
    centeredENorm p q r x ≤ centeredENorm p q r y := by
  have hsum : ∀ m N, ∑ l ∈ centeredInterval m N, |x l| ^ p.toReal ≤
      ∑ l ∈ centeredInterval m N, |y l| ^ p.toReal := fun m N ↦
    Finset.sum_le_sum fun l _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hxy l) ENNReal.toReal_nonneg
  rcases eq_or_ne r ∞ with rfl | hr
  · simp only [centeredENorm_def, ↓reduceIte]
    refine iSup_le fun Nm ↦ le_trans ?_ (le_iSup (fun Nm' : ℕ × ℤ ↦ ENNReal.ofReal
      (((2 * Nm'.1 + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
        (∑ l ∈ centeredInterval Nm'.2 Nm'.1, |y l| ^ p.toReal) ^ (1 / p.toReal))) Nm)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
      (Nat.cast_nonneg _) _))
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) (hsum Nm.2 Nm.1)
      (one_div_nonneg.mpr ENNReal.toReal_nonneg)
  · simp only [centeredENorm_def, hr, ↓reduceIte]
    refine ENNReal.rpow_le_rpow (_root_.tsum_le_tsum fun Nm ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (hsum Nm.2 Nm.1) (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (one_div_nonneg.mpr ENNReal.toReal_nonneg)

/-- Monotonicity of `dyadicLengthENorm` under pointwise absolute-value bounds. -/
theorem dyadicLengthENorm_le_of_abs_le {p q r : ℝ≥0∞} [Fact (1 ≤ r)]
    {x y : ℤ → ℝ} (hxy : ∀ l : ℤ, |x l| ≤ |y l|) :
    dyadicLengthENorm p q r x ≤ dyadicLengthENorm p q r y := by
  have hsum : ∀ m N, ∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal ≤
      ∑ l ∈ centeredInterval m (2 ^ N), |y l| ^ p.toReal := fun m N ↦
    Finset.sum_le_sum fun l _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hxy l) ENNReal.toReal_nonneg
  rcases eq_or_ne r ∞ with rfl | hr
  · simp only [dyadicLengthENorm_def, ↓reduceIte]
    refine iSup_le fun Nm ↦ le_trans ?_ (le_iSup (fun Nm' : ℕ × ℤ ↦ ENNReal.ofReal
      (((2 ^ (Nm'.1 + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
        (∑ l ∈ centeredInterval Nm'.2 (2 ^ Nm'.1), |y l| ^ p.toReal) ^ (1 / p.toReal))) Nm)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
      (Nat.cast_nonneg _) _))
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) (hsum Nm.2 Nm.1)
      (one_div_nonneg.mpr ENNReal.toReal_nonneg)
  · simp only [dyadicLengthENorm_def, hr, ↓reduceIte]
    refine ENNReal.rpow_le_rpow (_root_.tsum_le_tsum fun Nm ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (hsum Nm.2 Nm.1) (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (one_div_nonneg.mpr ENNReal.toReal_nonneg)

private theorem centeredENorm_smul {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (c : ℝ) (x : ℤ → ℝ) :
    centeredENorm p q r (fun l ↦ c * x l) = ENNReal.ofReal |c| * centeredENorm p q r x := by
  have hp_pos : 0 < p.toReal := inv_toReal_pos' hp
  have hslice : ∀ m N, (∑ l ∈ centeredInterval m N, |c * x l| ^ p.toReal) ^ (1 / p.toReal) =
      |c| * (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (1 / p.toReal) := fun m N ↦ by
    have hsum : ∑ l ∈ centeredInterval m N, |c * x l| ^ p.toReal =
        |c| ^ p.toReal * ∑ l ∈ centeredInterval m N, |x l| ^ p.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rcases eq_or_ne r ∞ with rfl | hr
  · simp only [centeredENorm_def, ↓reduceIte]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun ⟨N, m⟩ ↦ ?_
    rw [hslice m N, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1; ring
  · have hr_pos : 0 < r.toReal := inv_toReal_pos' hr
    simp only [centeredENorm_def, hr, ↓reduceIte]
    have hmul : ENNReal.ofReal |c| = (ENNReal.ofReal (|c| ^ r.toReal)) ^ (1 / r.toReal) := by
      conv_lhs => rw [show |c| = (|c| ^ r.toReal) ^ (1 / r.toReal) by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one]]
      exact (ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (one_div_nonneg.mpr hr_pos.le)).symm
    rw [hmul, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr_pos.le),
      ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun ⟨N, m⟩ ↦ ?_
    have hslice_r : (∑ l ∈ centeredInterval m N, |c * x l| ^ p.toReal) ^ (r.toReal / p.toReal) =
        |c| ^ r.toReal *
          (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) := by
      have h := congrArg (· ^ r.toReal) (hslice m N)
      have hn1 : 0 ≤ ∑ l ∈ centeredInterval m N, |c * x l| ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hn2 : 0 ≤ ∑ l ∈ centeredInterval m N, |x l| ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      rw [← Real.rpow_mul hn1, one_div_mul_eq_div, Real.mul_rpow (abs_nonneg _)
        (Real.rpow_nonneg hn2 _), ← Real.rpow_mul hn2, one_div_mul_eq_div] at h
      exact h
    rw [hslice_r, ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1; ring

private theorem dyadicLengthENorm_smul {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (c : ℝ) (x : ℤ → ℝ) :
    dyadicLengthENorm p q r (fun l ↦ c * x l) = ENNReal.ofReal |c| * dyadicLengthENorm p q r x := by
  have hp_pos : 0 < p.toReal := inv_toReal_pos' hp
  have hslice : ∀ m N, (∑ l ∈ centeredInterval m (2 ^ N), |c * x l| ^ p.toReal) ^ (1 / p.toReal) =
      |c| * (∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal) ^ (1 / p.toReal) := fun m N ↦ by
    have hsum : ∑ l ∈ centeredInterval m (2 ^ N), |c * x l| ^ p.toReal =
        |c| ^ p.toReal * ∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rcases eq_or_ne r ∞ with rfl | hr
  · simp only [dyadicLengthENorm_def, ↓reduceIte]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun ⟨N, m⟩ ↦ ?_
    rw [hslice m N, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1; ring
  · have hr_pos : 0 < r.toReal := inv_toReal_pos' hr
    simp only [dyadicLengthENorm_def, hr, ↓reduceIte]
    have hmul : ENNReal.ofReal |c| = (ENNReal.ofReal (|c| ^ r.toReal)) ^ (1 / r.toReal) := by
      conv_lhs => rw [show |c| = (|c| ^ r.toReal) ^ (1 / r.toReal) by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one]]
      exact (ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (one_div_nonneg.mpr hr_pos.le)).symm
    rw [hmul, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr_pos.le),
      ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun ⟨N, m⟩ ↦ ?_
    have hslice_r :
        (∑ l ∈ centeredInterval m (2 ^ N), |c * x l| ^ p.toReal) ^ (r.toReal / p.toReal) =
          |c| ^ r.toReal *
            (∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal) ^ (r.toReal / p.toReal) := by
      have h := congrArg (· ^ r.toReal) (hslice m N)
      have hn1 : 0 ≤ ∑ l ∈ centeredInterval m (2 ^ N), |c * x l| ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hn2 : 0 ≤ ∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      rw [← Real.rpow_mul hn1, one_div_mul_eq_div, Real.mul_rpow (abs_nonneg _)
        (Real.rpow_nonneg hn2 _), ← Real.rpow_mul hn2, one_div_mul_eq_div] at h
      exact h
    rw [hslice_r, ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1; ring

private theorem finset_lp_add_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (A : Finset ℤ) (x y : ℤ → ℝ) :
    (∑ l ∈ A, |x l + y l| ^ p.toReal) ^ (1 / p.toReal) ≤
      (∑ l ∈ A, |x l| ^ p.toReal) ^ (1 / p.toReal) +
        (∑ l ∈ A, |y l| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_ge1 : 1 ≤ p.toReal := ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have h1 := Real.Lp_add_le_of_nonneg (s := A) (p := p.toReal) hp_ge1
    (fun l _ ↦ abs_nonneg (x l)) (fun l _ ↦ abs_nonneg (y l))
  have h2 : (∑ l ∈ A, |x l + y l| ^ p.toReal) ^ (1 / p.toReal) ≤
      (∑ l ∈ A, (|x l| + |y l|) ^ p.toReal) ^ (1 / p.toReal) := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
      (one_div_nonneg.mpr ENNReal.toReal_nonneg)
    exact Finset.sum_le_sum fun l _ ↦
      Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) ENNReal.toReal_nonneg
  simpa only [one_div] using h2.trans h1

private theorem lp_sequence_add_le_enn {ι : Type*} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑' i : ι, ENNReal.ofReal ((a i + b i) ^ r.toReal)) ^ (1 / r.toReal) ≤
      (∑' i : ι, ENNReal.ofReal (a i ^ r.toReal)) ^ (1 / r.toReal) +
        (∑' i : ι, ENNReal.ofReal (b i ^ r.toReal)) ^ (1 / r.toReal) := by
  have hr_pos : 0 < r.toReal := inv_toReal_pos' hr
  have hr_ge1 : 1 ≤ r.toReal := ENNReal.toReal_mono hr (Fact.out : 1 ≤ r)
  by_cases ha_top : (∑' i : ι, ENNReal.ofReal (a i ^ r.toReal)) = ∞
  · rw [ha_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr_pos), top_add]; exact le_top
  by_cases hb_top : (∑' i : ι, ENNReal.ofReal (b i ^ r.toReal)) = ∞
  · rw [hb_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr_pos), add_top]; exact le_top
  have hsa : Summable fun i : ι ↦ a i ^ r.toReal := by
    have hnn := ENNReal.summable_toNNReal_of_tsum_ne_top ha_top
    refine (NNReal.summable_coe.mpr hnn).congr fun i ↦ ?_
    change (ENNReal.ofReal (a i ^ r.toReal)).toReal = _
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (ha i) _)
  have hsb : Summable fun i : ι ↦ b i ^ r.toReal := by
    have hnn := ENNReal.summable_toNNReal_of_tsum_ne_top hb_top
    refine (NNReal.summable_coe.mpr hnn).congr fun i ↦ ?_
    change (ENNReal.ofReal (b i ^ r.toReal)).toReal = _
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (hb i) _)
  have hfin : ∀ F : Finset ι,
      (∑ i ∈ F, ENNReal.ofReal ((a i + b i) ^ r.toReal)) ^ (1 / r.toReal) ≤
        (∑' i : ι, ENNReal.ofReal (a i ^ r.toReal)) ^ (1 / r.toReal) +
          (∑' i : ι, ENNReal.ofReal (b i ^ r.toReal)) ^ (1 / r.toReal) := by
    intro F
    have hF := Real.Lp_add_le_of_nonneg (s := F) (p := r.toReal) hr_ge1
      (fun i _ ↦ ha i) (fun i _ ↦ hb i)
    have hFa : (∑ i ∈ F, a i ^ r.toReal) ^ (1 / r.toReal) ≤
        (∑' i : ι, a i ^ r.toReal) ^ (1 / r.toReal) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _)
        (hsa.sum_le_tsum F fun i _ ↦ Real.rpow_nonneg (ha i) _) (one_div_nonneg.mpr hr_pos.le)
    have hFb : (∑ i ∈ F, b i ^ r.toReal) ^ (1 / r.toReal) ≤
        (∑' i : ι, b i ^ r.toReal) ^ (1 / r.toReal) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hb i) _)
        (hsb.sum_le_tsum F fun i _ ↦ Real.rpow_nonneg (hb i) _) (one_div_nonneg.mpr hr_pos.le)
    have hcomb : (∑ i ∈ F, (a i + b i) ^ r.toReal) ^ (1 / r.toReal) ≤
        (∑' i : ι, a i ^ r.toReal) ^ (1 / r.toReal) +
          (∑' i : ι, b i ^ r.toReal) ^ (1 / r.toReal) := by
      simpa only [one_div] using hF.trans (add_le_add hFa hFb)
    have hL : (∑ i ∈ F, ENNReal.ofReal ((a i + b i) ^ r.toReal)) ^ (1 / r.toReal) =
        ENNReal.ofReal ((∑ i ∈ F, (a i + b i) ^ r.toReal) ^ (1 / r.toReal)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Real.rpow_nonneg (add_nonneg (ha i) (hb i)) _),
        ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (add_nonneg (ha i) (hb i)) _)
          (one_div_nonneg.mpr hr_pos.le)]
    have hRa : (∑' i : ι, ENNReal.ofReal (a i ^ r.toReal)) ^ (1 / r.toReal) =
        ENNReal.ofReal ((∑' i : ι, a i ^ r.toReal) ^ (1 / r.toReal)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (ha i) _) hsa,
        ENNReal.ofReal_rpow_of_nonneg
          (tsum_nonneg fun i ↦ Real.rpow_nonneg (ha i) _) (one_div_nonneg.mpr hr_pos.le)]
    have hRb : (∑' i : ι, ENNReal.ofReal (b i ^ r.toReal)) ^ (1 / r.toReal) =
        ENNReal.ofReal ((∑' i : ι, b i ^ r.toReal) ^ (1 / r.toReal)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (hb i) _) hsb,
        ENNReal.ofReal_rpow_of_nonneg
          (tsum_nonneg fun i ↦ Real.rpow_nonneg (hb i) _) (one_div_nonneg.mpr hr_pos.le)]
    rw [hL, hRa, hRb, ← ENNReal.ofReal_add
      (Real.rpow_nonneg (tsum_nonneg fun i ↦ Real.rpow_nonneg (ha i) _) _)
      (Real.rpow_nonneg (tsum_nonneg fun i ↦ Real.rpow_nonneg (hb i) _) _)]
    exact ENNReal.ofReal_le_ofReal hcomb
  rw [tsum_eq_iSup_sum]
  let e : ℝ≥0∞ ≃o ℝ≥0∞ :=
    { toFun := (· ^ (1 / r.toReal))
      invFun := (· ^ r.toReal)
      left_inv := fun t ↦ by
        dsimp; rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
      right_inv := fun t ↦ by
        dsimp; rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
      map_rel_iff' := fun {_ _} ↦ ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hr_pos) }
  change e (⨆ F, ∑ i ∈ F, ENNReal.ofReal ((a i + b i) ^ r.toReal)) ≤ _
  rw [e.map_iSup]
  exact iSup_le hfin

private theorem centeredENorm_add_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (x y : ℤ → ℝ) :
    centeredENorm p q r (x + y) ≤ centeredENorm p q r x + centeredENorm p q r y := by
  have htri : ∀ m N, ((2 * N + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
        (∑ l ∈ centeredInterval m N, |x l + y l| ^ p.toReal) ^ (1 / p.toReal) ≤
      ((2 * N + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (1 / p.toReal) +
        ((2 * N + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval m N, |y l| ^ p.toReal) ^ (1 / p.toReal) := fun m N ↦ by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (finset_lp_add_le hp _ x y)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rcases eq_or_ne r ∞ with rfl | hr
  · simp only [centeredENorm_def, ↓reduceIte]
    refine iSup_le fun Nm ↦ ?_
    refine (ENNReal.ofReal_le_ofReal (htri Nm.2 Nm.1)).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _))
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _))]
    exact add_le_add
      (le_iSup (fun Nm' : ℕ × ℤ ↦ ENNReal.ofReal
        (((2 * Nm'.1 + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval Nm'.2 Nm'.1, |x l| ^ p.toReal) ^ (1 / p.toReal))) Nm)
      (le_iSup (fun Nm' : ℕ × ℤ ↦ ENNReal.ofReal
        (((2 * Nm'.1 + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval Nm'.2 Nm'.1, |y l| ^ p.toReal) ^ (1 / p.toReal))) Nm)
  · have hr_pos : 0 < r.toReal := inv_toReal_pos' hr
    let w : ℕ → ℝ := fun N ↦ ((2 * N + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal - 2 / r.toReal)
    have hw_nn : ∀ N, 0 ≤ w N := fun N ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hpow_w : ∀ N, w N ^ r.toReal =
        ((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) := fun N ↦ by
      dsimp [w]
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; field_simp [hr_pos.ne']
    let a : ℕ × ℤ → ℝ := fun Nm ↦
      w Nm.1 * (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (1 / p.toReal)
    let b : ℕ × ℤ → ℝ := fun Nm ↦
      w Nm.1 * (∑ l ∈ centeredInterval Nm.2 Nm.1, |y l| ^ p.toReal) ^ (1 / p.toReal)
    have ha_nn : ∀ Nm, 0 ≤ a Nm := fun Nm ↦ mul_nonneg (hw_nn Nm.1)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    have hb_nn : ∀ Nm, 0 ≤ b Nm := fun Nm ↦ mul_nonneg (hw_nn Nm.1)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    have hterm_le : ∀ Nm : ℕ × ℤ,
        ((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
            (∑ l ∈ centeredInterval Nm.2 Nm.1, |(x + y) l| ^ p.toReal) ^ (r.toReal / p.toReal) ≤
          (a Nm + b Nm) ^ r.toReal := fun Nm ↦ by
      have hp1 := finset_lp_add_le hp (centeredInterval Nm.2 Nm.1) x y
      have hmul := mul_le_mul_of_nonneg_left hp1 (hw_nn Nm.1)
      have hn : 0 ≤ ∑ l ∈ centeredInterval Nm.2 Nm.1, |(x + y) l| ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hrp := Real.rpow_le_rpow (mul_nonneg (hw_nn Nm.1) (Real.rpow_nonneg hn _)) hmul hr_pos.le
      rw [Real.mul_rpow (hw_nn Nm.1) (Real.rpow_nonneg hn _), hpow_w Nm.1,
        ← Real.rpow_mul hn, one_div_mul_eq_div] at hrp
      refine hrp.trans_eq ?_
      dsimp [a, b]; rw [← mul_add]
    have ha_eq : ∀ Nm : ℕ × ℤ, a Nm ^ r.toReal =
        ((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
          (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
      fun Nm ↦ by
        have hn : 0 ≤ ∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        dsimp [a]
        rw [Real.mul_rpow (hw_nn Nm.1) (Real.rpow_nonneg hn _), hpow_w Nm.1,
          ← Real.rpow_mul hn, one_div_mul_eq_div]
    have hb_eq : ∀ Nm : ℕ × ℤ, b Nm ^ r.toReal =
        ((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
          (∑ l ∈ centeredInterval Nm.2 Nm.1, |y l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
      fun Nm ↦ by
        have hn : 0 ≤ ∑ l ∈ centeredInterval Nm.2 Nm.1, |y l| ^ p.toReal :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        dsimp [b]
        rw [Real.mul_rpow (hw_nn Nm.1) (Real.rpow_nonneg hn _), hpow_w Nm.1,
          ← Real.rpow_mul hn, one_div_mul_eq_div]
    simp only [centeredENorm_def, hr, ↓reduceIte]
    refine (ENNReal.rpow_le_rpow (_root_.tsum_le_tsum fun Nm ↦
      ENNReal.ofReal_le_ofReal (hterm_le Nm)) (one_div_nonneg.mpr hr_pos.le)).trans ?_
    simpa only [ha_eq, hb_eq] using lp_sequence_add_le_enn hr a b ha_nn hb_nn

private theorem dyadicLengthENorm_add_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (x y : ℤ → ℝ) :
    dyadicLengthENorm p q r (x + y) ≤ dyadicLengthENorm p q r x + dyadicLengthENorm p q r y := by
  have htri : ∀ m N, ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
        (∑ l ∈ centeredInterval m (2 ^ N), |x l + y l| ^ p.toReal) ^ (1 / p.toReal) ≤
      ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal) ^ (1 / p.toReal) +
        ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval m (2 ^ N), |y l| ^ p.toReal) ^ (1 / p.toReal) := fun m N ↦ by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (finset_lp_add_le hp _ x y)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rcases eq_or_ne r ∞ with rfl | hr
  · simp only [dyadicLengthENorm_def, ↓reduceIte]
    refine iSup_le fun Nm ↦ ?_
    refine (ENNReal.ofReal_le_ofReal (htri Nm.2 Nm.1)).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _))
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _))]
    exact add_le_add
      (le_iSup (fun Nm' : ℕ × ℤ ↦ ENNReal.ofReal
        (((2 ^ (Nm'.1 + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval Nm'.2 (2 ^ Nm'.1), |x l| ^ p.toReal) ^ (1 / p.toReal))) Nm)
      (le_iSup (fun Nm' : ℕ × ℤ ↦ ENNReal.ofReal
        (((2 ^ (Nm'.1 + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval Nm'.2 (2 ^ Nm'.1), |y l| ^ p.toReal) ^ (1 / p.toReal))) Nm)
  · have hr_pos : 0 < r.toReal := inv_toReal_pos' hr
    let w : ℕ → ℝ := fun N ↦ ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal - 1 / r.toReal)
    have hw_nn : ∀ N, 0 ≤ w N := fun N ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hpow_w : ∀ N, w N ^ r.toReal =
        ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) := fun N ↦ by
      dsimp [w]
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; field_simp [hr_pos.ne']
    let a : ℕ × ℤ → ℝ := fun Nm ↦
      w Nm.1 * (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^ (1 / p.toReal)
    let b : ℕ × ℤ → ℝ := fun Nm ↦
      w Nm.1 * (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |y l| ^ p.toReal) ^ (1 / p.toReal)
    have ha_nn : ∀ Nm, 0 ≤ a Nm := fun Nm ↦ mul_nonneg (hw_nn Nm.1)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    have hb_nn : ∀ Nm, 0 ≤ b Nm := fun Nm ↦ mul_nonneg (hw_nn Nm.1)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    have hterm_le : ∀ Nm : ℕ × ℤ,
        ((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
            (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |(x + y) l| ^ p.toReal) ^
              (r.toReal / p.toReal) ≤
          (a Nm + b Nm) ^ r.toReal := fun Nm ↦ by
      have hp1 := finset_lp_add_le hp (centeredInterval Nm.2 (2 ^ Nm.1)) x y
      have hmul := mul_le_mul_of_nonneg_left hp1 (hw_nn Nm.1)
      have hn : 0 ≤ ∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |(x + y) l| ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hrp := Real.rpow_le_rpow (mul_nonneg (hw_nn Nm.1) (Real.rpow_nonneg hn _)) hmul hr_pos.le
      rw [Real.mul_rpow (hw_nn Nm.1) (Real.rpow_nonneg hn _), hpow_w Nm.1,
        ← Real.rpow_mul hn, one_div_mul_eq_div] at hrp
      refine hrp.trans_eq ?_
      dsimp [a, b]; rw [← mul_add]
    have ha_eq : ∀ Nm : ℕ × ℤ, a Nm ^ r.toReal =
        ((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
          (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
      fun Nm ↦ by
        have hn : 0 ≤ ∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        dsimp [a]
        rw [Real.mul_rpow (hw_nn Nm.1) (Real.rpow_nonneg hn _), hpow_w Nm.1,
          ← Real.rpow_mul hn, one_div_mul_eq_div]
    have hb_eq : ∀ Nm : ℕ × ℤ, b Nm ^ r.toReal =
        ((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
          (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |y l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
      fun Nm ↦ by
        have hn : 0 ≤ ∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |y l| ^ p.toReal :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        dsimp [b]
        rw [Real.mul_rpow (hw_nn Nm.1) (Real.rpow_nonneg hn _), hpow_w Nm.1,
          ← Real.rpow_mul hn, one_div_mul_eq_div]
    simp only [dyadicLengthENorm_def, hr, ↓reduceIte]
    refine (ENNReal.rpow_le_rpow (_root_.tsum_le_tsum fun Nm ↦
      ENNReal.ofReal_le_ofReal (hterm_le Nm)) (one_div_nonneg.mpr hr_pos.le)).trans ?_
    simpa only [ha_eq, hb_eq] using lp_sequence_add_le_enn hr a b ha_nn hb_nn

/-- Nonnegativity of `centeredNorm`. -/
theorem centeredNorm_nonneg (p q r : ℝ≥0∞) (x : ℤ → ℝ) : 0 ≤ centeredNorm p q r x :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `dyadicLengthNorm`. -/
theorem dyadicLengthNorm_nonneg (p q r : ℝ≥0∞) (x : ℤ → ℝ) : 0 ≤ dyadicLengthNorm p q r x :=
  ENNReal.toReal_nonneg

/-- Monotonicity of `centeredNorm` under pointwise absolute-value bounds when $p \le q$ and
$y \in \ell^p_{q,r}(\mathbb{Z})$. -/
theorem centeredNorm_le_of_abs_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) {x y : ℤ → ℝ} (hy : MemBourgainMorrey p q r y)
    (hxy : ∀ l : ℤ, |x l| ≤ |y l|) :
    centeredNorm p q r x ≤ centeredNorm p q r y :=
  ENNReal.toReal_mono ((memBourgainMorrey_iff_centeredENorm_lt_top hpq hp y).mp hy).ne
    (centeredENorm_le_of_abs_le hxy)

/-- Monotonicity of `dyadicLengthNorm` under pointwise absolute-value bounds when $p \le q$ and
$y \in \ell^p_{q,r}(\mathbb{Z})$. -/
theorem dyadicLengthNorm_le_of_abs_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) {x y : ℤ → ℝ} (hy : MemBourgainMorrey p q r y)
    (hxy : ∀ l : ℤ, |x l| ≤ |y l|) :
    dyadicLengthNorm p q r x ≤ dyadicLengthNorm p q r y :=
  ENNReal.toReal_mono ((memBourgainMorrey_iff_dyadicLengthENorm_lt_top hpq hp y).mp hy).ne
    (dyadicLengthENorm_le_of_abs_le hxy)

/-- Definiteness of `centeredNorm` on `BourgainMorreySeq p q r`. -/
theorem centeredNorm_eq_zero_iff {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (x : BourgainMorreySeq p q r) :
    centeredNorm p q r x = 0 ↔ x = 0 := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hequiv⟩ := exists_centeredNorm_equiv p q r hpq hp
  obtain ⟨hlow, hup⟩ := hequiv x
  constructor
  · intro hx
    have hn : ‖x‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg x)
    exact norm_eq_zero.mp hn
  · rintro rfl
    have hn : centeredNorm p q r (0 : BourgainMorreySeq p q r) ≤
        c₂ * ‖(0 : BourgainMorreySeq p q r)‖ := hup
    rw [norm_zero, mul_zero] at hn
    exact le_antisymm hn (centeredNorm_nonneg p q r _)

/-- Definiteness of `dyadicLengthNorm` on `BourgainMorreySeq p q r`. -/
theorem dyadicLengthNorm_eq_zero_iff {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (x : BourgainMorreySeq p q r) :
    dyadicLengthNorm p q r x = 0 ↔ x = 0 := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hequiv⟩ := exists_dyadicLengthNorm_equiv p q r hpq hp
  obtain ⟨hlow, hup⟩ := hequiv x
  constructor
  · intro hx
    have hn : ‖x‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg x)
    exact norm_eq_zero.mp hn
  · rintro rfl
    have hn : dyadicLengthNorm p q r (0 : BourgainMorreySeq p q r) ≤
        c₂ * ‖(0 : BourgainMorreySeq p q r)‖ := hup
    rw [norm_zero, mul_zero] at hn
    exact le_antisymm hn (dyadicLengthNorm_nonneg p q r _)

/-- Absolute homogeneity of `centeredNorm` on `BourgainMorreySeq p q r`. -/
theorem centeredNorm_smul {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (c : ℝ) (x : ℤ → ℝ) :
    centeredNorm p q r (fun l ↦ c * x l) = |c| * centeredNorm p q r x := by
  simp only [centeredNorm_def, centeredENorm_smul hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Absolute homogeneity of `dyadicLengthNorm` on `BourgainMorreySeq p q r`. -/
theorem dyadicLengthNorm_smul {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (c : ℝ) (x : ℤ → ℝ) :
    dyadicLengthNorm p q r (fun l ↦ c * x l) = |c| * dyadicLengthNorm p q r x := by
  simp only [dyadicLengthNorm_def, dyadicLengthENorm_smul hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Triangle inequality for `centeredNorm` on `BourgainMorreySeq p q r`. -/
theorem centeredNorm_add_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (x y : BourgainMorreySeq p q r) :
    centeredNorm p q r (x + y) ≤ centeredNorm p q r x + centeredNorm p q r y := by
  have hx : centeredENorm p q r x ≠ ∞ :=
    ((memBourgainMorrey_iff_centeredENorm_lt_top hpq hp x).mp x.mem).ne
  have hy : centeredENorm p q r y ≠ ∞ :=
    ((memBourgainMorrey_iff_centeredENorm_lt_top hpq hp y).mp y.mem).ne
  simp only [centeredNorm_def]
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
    (centeredENorm_add_le hp x y)
  simpa [ENNReal.toReal_add hx hy] using h1

/-- Triangle inequality for `dyadicLengthNorm` on `BourgainMorreySeq p q r`. -/
theorem dyadicLengthNorm_add_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (x y : BourgainMorreySeq p q r) :
    dyadicLengthNorm p q r (x + y) ≤ dyadicLengthNorm p q r x + dyadicLengthNorm p q r y := by
  have hx : dyadicLengthENorm p q r x ≠ ∞ :=
    ((memBourgainMorrey_iff_dyadicLengthENorm_lt_top hpq hp x).mp x.mem).ne
  have hy : dyadicLengthENorm p q r y ≠ ∞ :=
    ((memBourgainMorrey_iff_dyadicLengthENorm_lt_top hpq hp y).mp y.mem).ne
  simp only [dyadicLengthNorm_def]
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
    (dyadicLengthENorm_add_le hp x y)
  simpa [ENNReal.toReal_add hx hy] using h1

/-! ### Section 2: Translation operators and shift invariance (Lemma 3.6) -/

/-- Integer shift of a sequence $x : \mathbb{Z} \to \mathbb{R}$ by $n \in \mathbb{Z}$:
$(T_n x)_k = x_{k - n}$. -/
def seqShift (n : ℤ) (x : ℤ → ℝ) : ℤ → ℝ := fun k ↦ x (k - n)

/-- Coordinate evaluation of `seqShift n x`. -/
@[simp, grind =]
theorem seqShift_apply (n : ℤ) (x : ℤ → ℝ) (k : ℤ) : seqShift n x k = x (k - n) := rfl

@[simp] theorem seqShift_zero (x : ℤ → ℝ) : seqShift 0 x = x := by ext k; simp

@[simp] theorem seqShift_seqShift (m n : ℤ) (x : ℤ → ℝ) :
    seqShift m (seqShift n x) = seqShift (m + n) x := by
  ext k; simp [sub_sub]

private theorem centeredInterval_sum_shift (n : ℤ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ) (p : ℝ) :
    ∑ l ∈ centeredInterval m N, |seqShift n x l| ^ p =
      ∑ l ∈ centeredInterval (m - n) N, |x l| ^ p := by
  refine Finset.sum_bij (fun l _ ↦ l - n) ?_ ?_ ?_ ?_
  · intro l hl
    rw [mem_centeredInterval] at hl ⊢
    omega
  · intro a _ b _ h; omega
  · intro l hl
    refine ⟨l + n, ?_, by omega⟩
    rw [mem_centeredInterval] at hl ⊢
    omega
  · intro l _; rfl

private theorem centeredENorm_shift (p q r : ℝ≥0∞) (n : ℤ) (x : ℤ → ℝ) :
    centeredENorm p q r (seqShift n x) = centeredENorm p q r x := by
  let e : ℕ × ℤ ≃ ℕ × ℤ :=
    { toFun := fun Nm ↦ (Nm.1, Nm.2 - n)
      invFun := fun Nm ↦ (Nm.1, Nm.2 + n)
      left_inv := fun ⟨N, m⟩ ↦ by simp
      right_inv := fun ⟨N, m⟩ ↦ by simp }
  rcases eq_or_ne r ∞ with rfl | hr
  · let f : ℕ × ℤ → ℝ≥0∞ := fun Nm ↦ ENNReal.ofReal
      (((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
        (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (1 / p.toReal))
    simp only [centeredENorm_def, ↓reduceIte, centeredInterval_sum_shift]
    change ⨆ Nm, f (e Nm) = ⨆ Nm, f Nm
    exact e.iSup_comp
  · let f : ℕ × ℤ → ℝ≥0∞ := fun Nm ↦ ENNReal.ofReal
      (((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
        (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (r.toReal / p.toReal))
    simp only [centeredENorm_def, hr, ↓reduceIte, centeredInterval_sum_shift]
    congr 1
    change ∑' Nm, f (e Nm) = ∑' Nm, f Nm
    exact e.tsum_eq f

private theorem dyadicLengthENorm_shift (p q r : ℝ≥0∞) (n : ℤ) (x : ℤ → ℝ) :
    dyadicLengthENorm p q r (seqShift n x) = dyadicLengthENorm p q r x := by
  let e : ℕ × ℤ ≃ ℕ × ℤ :=
    { toFun := fun Nm ↦ (Nm.1, Nm.2 - n)
      invFun := fun Nm ↦ (Nm.1, Nm.2 + n)
      left_inv := fun ⟨N, m⟩ ↦ by simp
      right_inv := fun ⟨N, m⟩ ↦ by simp }
  rcases eq_or_ne r ∞ with rfl | hr
  · let f : ℕ × ℤ → ℝ≥0∞ := fun Nm ↦ ENNReal.ofReal
      (((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
        (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^ (1 / p.toReal))
    simp only [dyadicLengthENorm_def, ↓reduceIte, centeredInterval_sum_shift]
    change ⨆ Nm, f (e Nm) = ⨆ Nm, f Nm
    exact e.iSup_comp
  · let f : ℕ × ℤ → ℝ≥0∞ := fun Nm ↦ ENNReal.ofReal
      (((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
        (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^ (r.toReal / p.toReal))
    simp only [dyadicLengthENorm_def, hr, ↓reduceIte, centeredInterval_sum_shift]
    congr 1
    change ∑' Nm, f (e Nm) = ∑' Nm, f Nm
    exact e.tsum_eq f

/-- Exact translation invariance of `centeredNorm` for all $1 \le p \le q \le \infty$ and
$1 \le r \le \infty$ (Lemma 3.6, `\label{lem:trans_conv}`). -/
theorem centeredNorm_shift (p q r : ℝ≥0∞) (n : ℤ) (x : ℤ → ℝ) :
    centeredNorm p q r (seqShift n x) = centeredNorm p q r x := by
  simp only [centeredNorm_def, centeredENorm_shift]

/-- Exact translation invariance of `dyadicLengthNorm` for all $1 \le p \le q \le \infty$ and
$1 \le r \le \infty$ (Lemma 3.6, `\label{lem:trans_conv}`). -/
theorem dyadicLengthNorm_shift (p q r : ℝ≥0∞) (n : ℤ) (x : ℤ → ℝ) :
    dyadicLengthNorm p q r (seqShift n x) = dyadicLengthNorm p q r x := by
  simp only [dyadicLengthNorm_def, dyadicLengthENorm_shift]

/-- Closure of `MemBourgainMorrey p q r` under integer translations when $1 \le p \le q \le \infty$,
$p < \infty$, and $1 \le r \le \infty$. -/
theorem MemBourgainMorrey.shift {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (n : ℤ) {x : ℤ → ℝ} (hx : MemBourgainMorrey p q r x) :
    MemBourgainMorrey p q r (seqShift n x) := by
  rw [memBourgainMorrey_iff_centeredENorm_lt_top hpq hp] at hx ⊢
  simpa only [centeredENorm_shift] using hx

/-- Bounded translation operator $T_n : x \mapsto (x_{k - n})_{k \in \mathbb{Z}}$ on
`BourgainMorreySeq p q r` when $1 \le p \le q \le \infty$, $p < \infty$, and
$1 \le r \le \infty$. -/
def BourgainMorreySeq.shift {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (n : ℤ) :
    BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨seqShift n x, x.mem.shift hpq hp n⟩
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
    (25 * (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
      (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)))
    (fun x ↦ by
      let y : BourgainMorreySeq p q r := ⟨seqShift n x, x.mem.shift hpq hp n⟩
      have hy1 := norm_le_mul_centeredNorm hpq hp y
      have hy2 : centeredNorm p q r y = centeredNorm p q r x := centeredNorm_shift p q r n x
      have hx3 := centeredNorm_le_mul_norm hpq hp x
      have hpos : (0 : ℝ) ≤ (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
          (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) := by positivity
      calc ‖y‖
          ≤ (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
              (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) *
                centeredNorm p q r x := by
            simpa only [hy2] using hy1
        _ ≤ (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
              (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * (25 * ‖x‖) :=
            mul_le_mul_of_nonneg_left hx3 hpos
        _ = _ := by ring)

/-- Coordinate formula for `BourgainMorreySeq.shift`. -/
@[simp, grind =]
theorem BourgainMorreySeq.shift_apply {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (n : ℤ) (x : BourgainMorreySeq p q r) (k : ℤ) :
    BourgainMorreySeq.shift hpq hp n x k = x (k - n) := rfl

@[simp]
theorem BourgainMorreySeq.shift_zero {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (x : BourgainMorreySeq p q r) :
    BourgainMorreySeq.shift hpq hp 0 x = x := by ext k; simp

@[simp]
theorem BourgainMorreySeq.shift_shift {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (m n : ℤ) (x : BourgainMorreySeq p q r) :
    BourgainMorreySeq.shift hpq hp m (BourgainMorreySeq.shift hpq hp n x) =
      BourgainMorreySeq.shift hpq hp (m + n) x := by ext k; simp [sub_sub]

/-- Explicit quasi-invariance bound for the dyadic norm under integer translations
(Lemma 3.6, `\label{lem:trans_conv}`). -/
theorem BourgainMorreySeq.norm_shift_le {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (n : ℤ) (x : BourgainMorreySeq p q r) :
    ‖BourgainMorreySeq.shift hpq hp n x‖ ≤
      25 * (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
        (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * ‖x‖ :=
  (BourgainMorreySeq.shift hpq hp n).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg x))

/-- Exact dyadic shift invariance when $r = p$ (`1 ≤ p ≤ q ≤ ∞`, `p < ∞`). -/
theorem BourgainMorreySeq.norm_shift_self {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (n : ℤ) (x : BourgainMorreySeq p q p) :
    ‖BourgainMorreySeq.shift hpq hp n x‖ = ‖x‖ := by
  have hp_pos : 0 < p.toReal := inv_toReal_pos' hp
  let y := BourgainMorreySeq.shift hpq hp n x
  have hinner : ∀ j : ℕ,
      (∑' k : ℤ, (∑ l ∈ dyadicInterval j k, |y l| ^ p.toReal)) =
        ∑' k : ℤ, (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) := fun j ↦ by
    rw [tsum_sum_dyadicInterval (fun _ ↦ by positivity) j,
      tsum_sum_dyadicInterval (fun _ ↦ by positivity) j]
    exact (Equiv.subRight n).tsum_eq (fun l ↦ |x l| ^ p.toReal)
  have hj_eq : ∀ j : ℕ,
      (∑' k : ℤ, ((2 : ℝ) ^ j) ^ (p.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ dyadicInterval j k, |y l| ^ p.toReal) ^ (p.toReal / p.toReal)) =
        ∑' k : ℤ, ((2 : ℝ) ^ j) ^ (p.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (p.toReal / p.toReal) := fun j ↦ by
    simp_rw [div_self hp_pos.ne', Real.rpow_one, tsum_mul_left, hinner j]
  rw [norm_eq_tsum_rpow hp hp y, norm_eq_tsum_rpow hp hp x]
  congr 1
  exact tsum_congr hj_eq

/-- Counterexample showing that the dyadic norm `‖·‖` is not shift-invariant in general when
$r \ne p$ (taking $p = 1$, $q = 2$, $r = \infty$, $x = e^{-1} + e^0$, and $n = 1$). -/
theorem exists_dyadic_norm_shift_ne :
    ∃ (p q r : ℝ≥0∞) (_ : Fact (1 ≤ p)) (_ : Fact (1 ≤ r))
      (hpq : p ≤ q) (hp : p ≠ ∞), r ≠ p ∧
      ∃ (n : ℤ) (x : BourgainMorreySeq p q r),
        ‖BourgainMorreySeq.shift hpq hp n x‖ ≠ ‖x‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
  have hpq : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp : (1 : ℝ≥0∞) ≠ ∞ := by norm_num
  refine ⟨1, 2, ∞, inferInstance, inferInstance, hpq, hp, by norm_num, 1,
    BourgainMorreySeq.unitVec h12 (-1) + BourgainMorreySeq.unitVec h12 0, ?_⟩
  let y : BourgainMorreySeq 1 2 ∞ :=
    BourgainMorreySeq.unitVec h12 (-1) + BourgainMorreySeq.unitVec h12 0
  let x : BourgainMorreySeq 1 2 ∞ := BourgainMorreySeq.shift hpq hp 1 y
  have hx_eq : ⇑x = unitSeq 0 + unitSeq 1 := by
    ext k
    simp only [x, BourgainMorreySeq.shift_apply, BourgainMorreySeq.coe_add, Pi.add_apply,
      BourgainMorreySeq.unitVec_apply, unitSeq_apply, y]
    split_ifs <;> norm_num <;> omega
  have hx_ge : Real.sqrt 2 ≤ ‖x‖ := by
    have h1 := BourgainMorreySeq.norm_toDyadicLp x ▸
      lp.norm_apply_le_norm (by simp) (BourgainMorreySeq.toDyadicLp x) (1, 0)
    have hslice : ‖dyadicSlice 1 2 ⇑x (1, 0)‖ = Real.sqrt 2 := by
      rw [norm_dyadicSlice_eq hp, dyadicWeight_eq_card_rpow 1 2 1 0, card_dyadicInterval]
      have hI : dyadicInterval 1 0 = {0, 1} := by
        ext l; simp only [mem_dyadicInterval, pow_one, mul_zero, zero_add,
          Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hI, Finset.sum_pair (by norm_num), hx_eq]
      simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.rpow_one,
        one_div, inv_one, Pi.add_apply, unitSeq_apply, ↓reduceIte, zero_ne_one, add_zero,
        zero_ne_one.symm, zero_add, Nat.cast_ofNat, pow_one, abs_one]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.sqrt_eq_rpow,
        show (2 : ℝ) ^ ((2 : ℝ)⁻¹ - 1) * 2 = (2 : ℝ) ^ ((2 : ℝ)⁻¹ - 1) * (2 : ℝ) ^ (1 : ℝ) by
          rw [Real.rpow_one],
        ← Real.rpow_add (by norm_num)]
      norm_num
    rw [BourgainMorreySeq.toDyadicLp_apply] at h1
    linarith
  have hy_le : ‖y‖ ≤ 1 := by
    rw [← BourgainMorreySeq.norm_toDyadicLp]
    refine lp.norm_le_of_forall_le zero_le_one fun ⟨j, k⟩ ↦ ?_
    rw [BourgainMorreySeq.toDyadicLp_apply, norm_dyadicSlice_eq hp,
      dyadicWeight_eq_card_rpow 1 2 j k, card_dyadicInterval]
    simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Real.rpow_one, one_div, inv_one]
    have hsum_le : ∑ l ∈ dyadicInterval j k, |y l| ≤ 1 := by
      have hy_val : ∀ l : ℤ, |y l| = if l = -1 ∨ l = 0 then 1 else 0 := fun l ↦ by
        change |BourgainMorreySeq.unitVec h12 (-1) l + BourgainMorreySeq.unitVec h12 0 l| = _
        simp only [BourgainMorreySeq.unitVec_apply]
        split_ifs <;> norm_num <;> omega
      by_cases hj : j = 0
      · subst hj; rw [dyadicInterval_zero, Finset.sum_singleton, hy_val]
        split_ifs <;> norm_num
      · have hdisj : ¬((-1 : ℤ) ∈ dyadicInterval j k ∧ (0 : ℤ) ∈ dyadicInterval j k) := by
          rintro ⟨hm1, h0⟩
          rw [mem_dyadicInterval] at hm1 h0
          have hpos : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
          have hk0 : k = 0 := by nlinarith
          subst hk0; omega
        by_cases hm1 : (-1 : ℤ) ∈ dyadicInterval j k
        · have h0 : (0 : ℤ) ∉ dyadicInterval j k := fun h0 ↦ hdisj ⟨hm1, h0⟩
          rw [Finset.sum_eq_single (-1)
            (fun l hl hne ↦ by
              rw [hy_val l, ite_eq_right]
              rintro (rfl | rfl)
              · exact hne rfl
              · exact h0 hl)
            (fun h ↦ absurd hm1 h), hy_val, ite_eq_left (Or.inl rfl)]
        · by_cases h0 : (0 : ℤ) ∈ dyadicInterval j k
          · rw [Finset.sum_eq_single 0
              (fun l hl hne ↦ by
                rw [hy_val l, ite_eq_right]
                rintro (rfl | rfl)
                · exact hm1 hl
                · exact hne rfl)
              (fun h ↦ absurd h0 h), hy_val, ite_eq_left (Or.inr rfl)]
          · rw [Finset.sum_eq_zero (fun l hl ↦ by
              rw [hy_val l, ite_eq_right]
              rintro (rfl | rfl)
              · exact hm1 hl
              · exact h0 hl)]
            norm_num
    have hw_le : ((2 ^ j : ℕ) : ℝ) ^ ((2 : ℝ)⁻¹ - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_two_pow) (by norm_num)
    exact ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (mul_one _)).trans hw_le
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ### Section 3: Discrete $\ell^1(\mathbb{Z})$-convolution (Lemma 3.6) -/

/-- Discrete convolution of two integer-indexed real sequences $x, y : \mathbb{Z} \to \mathbb{R}$:
$(x * y)_k = \sum_{n \in \mathbb{Z}} x_{k - n} y_n$. -/
noncomputable def seqConv (x y : ℤ → ℝ) : ℤ → ℝ := fun k ↦ ∑' n : ℤ, x (k - n) * y n

/-- Explicit coordinate formula for `seqConv`. -/
@[simp, grind =]
theorem seqConv_apply (x y : ℤ → ℝ) (k : ℤ) : seqConv x y k = ∑' n : ℤ, x (k - n) * y n := rfl

private theorem summable_abs_mul_shift {x y : ℤ → ℝ} (hx : Summable fun l : ℤ ↦ |x l|)
    (hy : Summable fun l : ℤ ↦ |y l|) (k : ℤ) :
    Summable fun n : ℤ ↦ |x (k - n) * y n| := by
  have hprod : Summable fun p : ℤ × ℤ ↦ |x p.1| * |y p.2| := hx.mul_of_nonneg hy
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have hinj : Function.Injective fun n : ℤ ↦ (k - n, n) := fun _ _ h ↦ congr_arg Prod.snd h
  refine (hprod.comp_injective hinj).congr fun n ↦ ?_
  dsimp [Function.comp_def]; rw [abs_mul]

private def convIndexEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun kn := (kn.1 - kn.2, kn.2)
  invFun mn := (mn.1 + mn.2, mn.2)
  left_inv kn := Prod.ext (sub_add_cancel kn.1 kn.2) rfl
  right_inv mn := Prod.ext (add_sub_cancel_right mn.1 mn.2) rfl

private theorem convIndexEquiv_apply (kn : ℤ × ℤ) :
    convIndexEquiv kn = (kn.1 - kn.2, kn.2) := rfl

private theorem summable_abs_mul_conv {x y : ℤ → ℝ} (hx : Summable fun l : ℤ ↦ |x l|)
    (hy : Summable fun l : ℤ ↦ |y l|) :
    Summable fun kn : ℤ × ℤ ↦ |x (kn.1 - kn.2)| * |y kn.2| := by
  have hprod : Summable fun p : ℤ × ℤ ↦ |x p.1| * |y p.2| :=
    hx.mul_of_nonneg hy (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  exact (convIndexEquiv.summable_iff (f := fun p : ℤ × ℤ ↦ |x p.1| * |y p.2|)).mpr hprod

/-- Discrete convolution of two $\ell^1(\mathbb{Z})$ sequences belongs to $\ell^1(\mathbb{Z})$
with submultiplicative norm bound $\|x * y\|_{\ell^1} \le \|x\|_{\ell^1} \|y\|_{\ell^1}$. -/
theorem memℓp_one_seqConv {x y : ℤ → ℝ} (hx : Memℓp x 1) (hy : Memℓp y 1) :
    Memℓp (seqConv x y) 1 := by
  rw [memℓp_gen_iff (by norm_num)] at hx hy ⊢
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hx hy ⊢
  have he : Summable fun kn : ℤ × ℤ ↦ |x (kn.1 - kn.2)| * |y kn.2| :=
    summable_abs_mul_conv hx hy
  have hfst : Summable fun k : ℤ ↦ ∑' n : ℤ, |x (k - n)| * |y n| := he.prod
  refine hfst.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_
  have hk_sum : Summable fun n : ℤ ↦ ‖x (k - n) * y n‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_mul_shift hx hy k
  have hle := norm_tsum_le_tsum_norm hk_sum
  simpa only [seqConv_apply, Real.norm_eq_abs, abs_mul] using hle

/-- Discrete convolution on $\ell^1(\mathbb{Z})$. -/
noncomputable def lpOneConv (x y : lp (fun _ : ℤ ↦ ℝ) 1) : lp (fun _ : ℤ ↦ ℝ) 1 :=
  ⟨seqConv ⇑x ⇑y, memℓp_one_seqConv (lp.memℓp x) (lp.memℓp y)⟩

/-- Coordinate formula for `lpOneConv`. -/
@[simp, grind =]
theorem lpOneConv_apply (x y : lp (fun _ : ℤ ↦ ℝ) 1) (k : ℤ) :
    lpOneConv x y k = ∑' n : ℤ, x (k - n) * y n := rfl

private theorem norm_lpOne_eq_tsum_abs (y : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖y‖ = ∑' n : ℤ, |y n| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, one_div, inv_one]

/-- Submultiplicativity of `lpOneConv`: `‖lpOneConv x y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_lpOneConv_le (x y : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖lpOneConv x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hx := lp.memℓp x
  have hy := lp.memℓp y
  rw [memℓp_gen_iff (by norm_num)] at hx hy
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hx hy
  have hprod : Summable fun p : ℤ × ℤ ↦ |x p.1| * |y p.2| :=
    hx.mul_of_nonneg hy (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have he : Summable fun kn : ℤ × ℤ ↦ |x (kn.1 - kn.2)| * |y kn.2| :=
    summable_abs_mul_conv hx hy
  have hconv := lp.memℓp (lpOneConv x y)
  rw [memℓp_gen_iff (by norm_num)] at hconv
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hconv
  have h1 : (∑' k : ℤ, |lpOneConv x y k|) ≤ ∑' k : ℤ, ∑' n : ℤ, |x (k - n)| * |y n| := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hconv he.prod
    have hk_sum : Summable fun n : ℤ ↦ ‖x (k - n) * y n‖ := by
      simpa only [Real.norm_eq_abs] using summable_abs_mul_shift hx hy k
    have hle := norm_tsum_le_tsum_norm hk_sum
    simpa only [lpOneConv_apply, Real.norm_eq_abs, abs_mul] using hle
  have h2 : (∑' k : ℤ, ∑' n : ℤ, |x (k - n)| * |y n|) =
      ∑' kn : ℤ × ℤ, |x (kn.1 - kn.2)| * |y kn.2| :=
    (he.tsum_prod' fun k ↦ he.prod_factor k).symm
  have h3 : (∑' kn : ℤ × ℤ, |x (kn.1 - kn.2)| * |y kn.2|) =
      ∑' mn : ℤ × ℤ, |x mn.1| * |y mn.2| :=
    convIndexEquiv.tsum_eq (fun mn : ℤ × ℤ ↦ |x mn.1| * |y mn.2|)
  have h4 : (∑' mn : ℤ × ℤ, |x mn.1| * |y mn.2|) = (∑' m : ℤ, |x m|) * (∑' n : ℤ, |y n|) := by
    rw [hprod.tsum_prod' fun m ↦ hprod.prod_factor m]
    simp_rw [tsum_mul_left]
    exact tsum_mul_right
  rw [norm_lpOne_eq_tsum_abs, norm_lpOne_eq_tsum_abs, norm_lpOne_eq_tsum_abs]
  linarith

/-- Commutativity of `seqConv`. -/
theorem seqConv_comm (x y : ℤ → ℝ) : seqConv x y = seqConv y x := by
  ext k
  let e : ℤ ≃ ℤ :=
    { toFun := fun n ↦ k - n
      invFun := fun n ↦ k - n
      left_inv := fun n ↦ sub_sub_cancel k n
      right_inv := fun n ↦ sub_sub_cancel k n }
  rw [seqConv_apply, seqConv_apply, ← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp [e]; rw [sub_sub_cancel, mul_comm]

/-- Commutativity of `lpOneConv`. -/
theorem lpOneConv_comm (x y : lp (fun _ : ℤ ↦ ℝ) 1) : lpOneConv x y = lpOneConv y x := by
  ext k; exact congr_fun (seqConv_comm ⇑x ⇑y) k

/-- Convolution with `lp.single 1 n 1` shifts an $\ell^1(\mathbb{Z})$ sequence by $n$. -/
theorem lpOneConv_single_right (x : lp (fun _ : ℤ ↦ ℝ) 1) (n : ℤ) :
    lpOneConv x (lp.single 1 n 1) = ⟨seqShift n ⇑x, by
      have hx := lp.memℓp x
      rw [memℓp_gen_iff (by norm_num)] at hx
      simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hx
      refine (memℓp_gen_iff (by norm_num)).mpr ?_
      simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, seqShift_apply]
      exact (Equiv.subRight n).summable_iff.mpr hx⟩ := by
  ext k
  rw [lpOneConv_apply]
  refine (tsum_eq_single n fun m hm ↦ ?_).trans (by simp [lp.single_apply, seqShift_apply])
  simp [lp.single_apply, hm]

/-- Unit element `lp.single 1 0 1` acts as the identity under `lpOneConv`. -/
@[simp]
theorem lpOneConv_single_zero_right (x : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneConv x (lp.single 1 0 1) = x := by
  ext k; rw [lpOneConv_single_right]; simp

@[simp]
theorem lpOneConv_single_zero_left (x : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneConv (lp.single 1 0 1) x = x := by
  rw [lpOneConv_comm, lpOneConv_single_zero_right]

end Papers.arxiv_2602_00322
