module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ugail, Alfonso Carriazo, "A
   Heisenberg Subdivision Scheme with Central Smoothness Loss", arXiv:2607.05446 (v1),
   https://arxiv.org/abs/2607.05446. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.ZygmundClass
public import Papers.arxiv_2607_05446.CentralConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zygmund Regularity Upper Bound and Loss of $C^1$ under Non-Cancellation

This module formalizes the second half of Section 5 (Section 5.5) of Ugail and
Carriazo (`arXiv:2607.05446v1`):

* `Papers.arxiv_2607_05446.isZygmundWith_of_dyadic_secondDiff`: dyadic characterization of the
  Zygmund class $\Lambda_*(\mathbb{R})$ (Lemma 5.9), establishing the constant $8C$
  on $0 < h < 1$ and global `Real.IsZygmund` membership.
* `Papers.arxiv_2607_05446.central_zygmund_upper_bound`: Zygmund upper bound
  (Theorem 5.10), proving uniform boundedness of $h^k = \Delta e^k$ via
  $\Delta S = D_2 \Delta$ and the contractivity of $D_2(1/16)$, membership of the central limit $Z$
  in `Real.IsZygmund`, the $O(|h| \log(1/|h|))$ modulus of continuity, and the $O(k)$ upper bound
  on scaled central first differences.
* `Papers.arxiv_2607_05446.abs_detail_sub_two_forcing_le`: uniform detail-remainder bound
  $|\alpha_i^{k+1} - 2 F_i^k| \le K_0 / 4$ (Corollary 5.11).
* `Papers.arxiv_2607_05446.HasLocalNonCancellation`,
  `Papers.arxiv_2607_05446.hasLocalNonCancellation_of_localDom`,
  `Papers.arxiv_2607_05446.central_limit_not_contDiff_one`: local signed non-cancellation
  (Definition 5.12, Eq. (32)), $\Theta(k)$ linear growth of scaled central
  first differences, and failure of $C^1$ regularity $Z \notin C^1(\mathbb{R})$
  (Theorem 5.13).
* `Papers.arxiv_2607_05446.collinear_horizontal_degenerate`: exact vanishing of the noncommutative
  correction and collapse to the Euclidean four-point limit when the horizontal control points lie
  on a line through the origin (Remark 5.16).

## Source correspondence

* `UgaileatlHeisenbergSubdivision.tex` (`arXiv:2607.05446v1`, Section 5.5):
  Lemma 5.9, Theorem 5.10, Corollary 5.11, Definition 5.12, Eq. (32), Theorem 5.13, and
  Remark 5.16.
-/

public section

namespace Papers.arxiv_2607_05446

open Filter Topology

noncomputable section

/-! ### Dyadic characterization of the Zygmund class (Lemma 5.9) -/

/-- One-step interpolation difference bound from level-$k$ second differences. -/
private lemma abs_dyadicInterp_succ_sub_le_of_secondDiff {z : ℕ → ℤ → ℝ} {C : ℝ}
    (hinterp : ∀ (k : ℕ) (i : ℤ), z (k + 1) (2 * i) = z k i)
    (hd2 : ∀ (k : ℕ) (i : ℤ), |z k (i + 2) - 2 * z k (i + 1) + z k i| ≤ C * (2 : ℝ)⁻¹ ^ k)
    (k : ℕ) (t : ℝ) :
    |dyadicInterp (k + 1) (z (k + 1)) t - dyadicInterp k (z k) t| ≤ C * (2 : ℝ)⁻¹ ^ (k + 2) := by
  have hC : 0 ≤ C := by
    have h0 := hd2 0 0
    simp only [pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  refine abs_dyadicInterp_succ_sub_le (fun i ↦ ?_) (fun i ↦ ?_) t
  · rw [hinterp k i, sub_self, abs_zero]
    positivity
  · have h2i1 : 2 * i + 2 = 2 * (i + 1) := by ring
    have hid : z (k + 1) (2 * i + 1) - (z k i + z k (i + 1)) / 2 =
        -(1 / 2) * (z (k + 1) (2 * i + 2) - 2 * z (k + 1) (2 * i + 1) + z (k + 1) (2 * i)) := by
      rw [h2i1, hinterp k (i + 1), hinterp k i]
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hstep := hd2 (k + 1) (2 * i)
    have hpow : (1 / 2 : ℝ) * (C * (2 : ℝ)⁻¹ ^ (k + 1)) = C * (2 : ℝ)⁻¹ ^ (k + 2) := by
      rw [pow_succ']; ring
    linarith

/-- Approximation error $|Z(t) - Z^k(t)| \le \frac{1}{2} C 2^{-k}$ from dyadic second
differences. -/
private lemma abs_sub_dyadicInterp_le_of_secondDiff {Z : ℝ → ℝ} {z : ℕ → ℤ → ℝ} {C : ℝ}
    (hZ_cont : Continuous Z)
    (hZ_node : ∀ (k : ℕ) (i : ℤ), Z ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) = z k i)
    (hd2 : ∀ (k : ℕ) (i : ℤ), |z k (i + 2) - 2 * z k (i + 1) + z k i| ≤ C * (2 : ℝ)⁻¹ ^ k)
    (k : ℕ) (t : ℝ) :
    |Z t - dyadicInterp k (z k) t| ≤ (1 / 2) * C * (2 : ℝ)⁻¹ ^ k := by
  have hC : 0 ≤ C := by
    have h0 := hd2 0 0
    simp only [pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have hinterp : ∀ (m : ℕ) (i : ℤ), z (m + 1) (2 * i) = z m i := by
    intro m i
    rw [← hZ_node (m + 1) (2 * i), ← hZ_node m i]
    congr 1
    rw [pow_succ', ← mul_assoc]
    push_cast; ring
  have htend : Tendsto (fun m : ℕ ↦ dyadicInterp m (z m) t) atTop (𝓝 (Z t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hcont_at⟩ := Metric.continuousAt_iff.mp (hZ_cont.continuousAt (x := t))
      (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
    have h2m_lt : (2 : ℝ)⁻¹ ^ m < δ / 2 :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) hm) hM
    let j : ℤ := ⌊t * (2 : ℝ) ^ m⌋
    have hj_le : (j : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ t := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (t * (2 : ℝ) ^ m)) hinv_pos.le
      rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        one_pow, mul_one] at h1
    have hj_lt : t < ((j + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ m := by
      have hfl : t * (2 : ℝ) ^ m < ((j + 1 : ℤ) : ℝ) := by
        push_cast; exact Int.lt_floor_add_one (t * (2 : ℝ) ^ m)
      have h2 := mul_lt_mul_of_pos_right hfl hinv_pos
      rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        one_pow, mul_one] at h2
    have hstep_eq : ((j + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ m =
        (j : ℝ) * (2 : ℝ)⁻¹ ^ m + (2 : ℝ)⁻¹ ^ m := by
      push_cast; ring
    have hd_j : dist ((j : ℝ) * (2 : ℝ)⁻¹ ^ m) t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    have hd_j1 : dist (((j + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ m) t < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have hZj := hcont_at hd_j
    have hZj1 := hcont_at hd_j1
    rw [Real.dist_eq, hZ_node m j] at hZj
    rw [Real.dist_eq, hZ_node m (j + 1)] at hZj1
    rw [dyadicInterp_of_mem_Ico hj_le hj_lt]
    set θ : ℝ := t * (2 : ℝ) ^ m - (j : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le _)
    have hθ1 : θ ≤ 1 := by
      have hfl : t * (2 : ℝ) ^ m < (j : ℝ) + 1 := Int.lt_floor_add_one _
      dsimp [θ]; linarith
    have halg : z m j + θ * (z m (j + 1) - z m j) - Z t =
        (1 - θ) * (z m j - Z t) + θ * (z m (j + 1) - Z t) := by ring
    rw [halg]
    have htri := abs_add_le ((1 - θ) * (z m j - Z t)) (θ * (z m (j + 1) - Z t))
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg hθ0] at htri
    nlinarith
  have hsum : ∀ n : ℕ,
      |dyadicInterp (k + n) (z (k + n)) t - dyadicInterp k (z k) t| ≤
        (1 / 2) * C * (2 : ℝ)⁻¹ ^ k := by
    intro n
    have hfin : ∀ p : ℕ,
        |dyadicInterp (k + p) (z (k + p)) t - dyadicInterp k (z k) t| ≤
          ∑ r ∈ Finset.range p, C * (2 : ℝ)⁻¹ ^ (k + r + 2) := by
      intro p
      induction p with
      | zero => simp
      | succ p ihp =>
        rw [Finset.sum_range_succ, ← Nat.add_assoc]
        have htri := abs_add_le
          (dyadicInterp (k + p + 1) (z (k + p + 1)) t - dyadicInterp (k + p) (z (k + p)) t)
          (dyadicInterp (k + p) (z (k + p)) t - dyadicInterp k (z k) t)
        rw [sub_add_sub_cancel] at htri
        linarith [abs_dyadicInterp_succ_sub_le_of_secondDiff hinterp hd2 (k + p) t]
    have hgeom : ∑ r ∈ Finset.range n, C * (2 : ℝ)⁻¹ ^ (k + r + 2) ≤
        (1 / 2) * C * (2 : ℝ)⁻¹ ^ k := by
      have hterm : ∀ r : ℕ, C * (2 : ℝ)⁻¹ ^ (k + r + 2) =
          (C * (2 : ℝ)⁻¹ ^ (k + 2)) * (2 : ℝ)⁻¹ ^ r := fun r ↦ by
        have hexp : k + r + 2 = (k + 2) + r := by ring
        rw [hexp, pow_add]; ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
      have hdiv : ((2 : ℝ)⁻¹ ^ n - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - (2 : ℝ)⁻¹ ^ n) := by ring
      rw [hdiv, pow_succ', pow_succ']
      have hpos : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
      have hkpos : 0 ≤ C * (2 : ℝ)⁻¹ ^ k := by positivity
      nlinarith
    exact le_trans (hfin n) hgeom
  have hcomp : (fun n : ℕ ↦ |dyadicInterp (k + n) (z (k + n)) t - dyadicInterp k (z k) t|) =
      (fun x : ℕ ↦
        |((fun m ↦ dyadicInterp m (z m) t) ∘ fun a ↦ a + k) x - dyadicInterp k (z k) t|) := by
    ext n; simp [Nat.add_comm]
  have ht_shift : Tendsto
      (fun n : ℕ ↦ |dyadicInterp (k + n) (z (k + n)) t - dyadicInterp k (z k) t|)
      atTop (𝓝 |Z t - dyadicInterp k (z k) t|) := by
    rw [hcomp]
    exact (htend.comp (tendsto_add_atTop_nat k)).sub_const (dyadicInterp k (z k) t) |>.abs
  exact le_of_tendsto' ht_shift hsum

/-- Symmetric second-difference bound for a single dyadic interpolant `dyadicInterp k u` at
scales $0 < h \le 2^{-k}$. -/
private lemma abs_secondDiff_dyadicInterp_le {u : ℤ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hd2 : ∀ j : ℤ, |u (j + 2) - 2 * u (j + 1) + u j| ≤ D)
    (k : ℕ) (x h : ℝ) (hh0 : 0 < h) (hhk : h ≤ (2 : ℝ)⁻¹ ^ k) :
    |Real.secondDiff (dyadicInterp k u) x h| ≤ 2 * D := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  let i : ℤ := ⌊x * (2 : ℝ) ^ k⌋
  let θ : ℝ := x * (2 : ℝ) ^ k - (i : ℝ)
  let η : ℝ := h * (2 : ℝ) ^ k
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le _)
  have hθ1 : θ < 1 := by
    have hfl : x * (2 : ℝ) ^ k < (i : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp [θ]; linarith
  have hη0 : 0 < η := mul_pos hh0 hpow
  have hη1 : η ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hhk hpow.le
    rwa [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow] at h1
  have hi_le : (i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ x := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x * (2 : ℝ) ^ k)) hinv_pos.le
    rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one] at h1
  have hi_lt : x < ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
    have hfl : x * (2 : ℝ) ^ k < ((i + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one _
    have h2 := mul_lt_mul_of_pos_right hfl hinv_pos
    rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one] at h2
  have hx_val : dyadicInterp k u x = u i + θ * (u (i + 1) - u i) := by
    rw [dyadicInterp_of_mem_Ico hi_le hi_lt]
  have hplus : |dyadicInterp k u (x + h) - (u i + (θ + η) * (u (i + 1) - u i))| ≤ D := by
    by_cases hle : θ + η ≤ 1
    · have h1 : (i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ x + h := by linarith
      have h2 : x + h ≤ ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        have hmul : (x + h) * (2 : ℝ) ^ k ≤ ((i + 1 : ℤ) : ℝ) := by
          push_cast; dsimp [θ, η] at hle; linarith
        have h3 := mul_le_mul_of_nonneg_right hmul hinv_pos.le
        rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, mul_one] at h3
      rw [dyadicInterp_of_mem_Icc h1 h2]
      have heq : u i + ((x + h) * (2 : ℝ) ^ k - (i : ℝ)) * (u (i + 1) - u i) -
          (u i + (θ + η) * (u (i + 1) - u i)) = 0 := by
        dsimp [θ, η]; ring
      rw [heq, abs_zero]; exact hD
    · push Not at hle
      have h1 : ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ x + h := by
        have hmul : ((i + 1 : ℤ) : ℝ) ≤ (x + h) * (2 : ℝ) ^ k := by
          push_cast; dsimp [θ, η] at hle; linarith
        have h3 := mul_le_mul_of_nonneg_right hmul hinv_pos.le
        rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, mul_one] at h3
      have h2 : x + h ≤ ((i + 1 + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        have hmul : (x + h) * (2 : ℝ) ^ k ≤ ((i + 1 + 1 : ℤ) : ℝ) := by
          push_cast; dsimp [θ, η] at hθ1 hη1 ⊢; linarith
        have h3 := mul_le_mul_of_nonneg_right hmul hinv_pos.le
        rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, mul_one] at h3
      rw [dyadicInterp_of_mem_Icc h1 h2]
      have hi2 : i + 1 + 1 = i + 2 := by ring
      rw [hi2]
      have heq : u (i + 1) + ((x + h) * (2 : ℝ) ^ k - ((i + 1 : ℤ) : ℝ)) * (u (i + 2) - u (i + 1)) -
          (u i + (θ + η) * (u (i + 1) - u i)) =
          (θ + η - 1) * (u (i + 2) - 2 * u (i + 1) + u i) := by
        dsimp [θ, η]; push_cast; ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [hd2 i]
  have hminus : |dyadicInterp k u (x - h) - (u i + (θ - η) * (u (i + 1) - u i))| ≤ D := by
    by_cases hge : 0 ≤ θ - η
    · have h1 : (i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ x - h := by
        have hmul : (i : ℝ) ≤ (x - h) * (2 : ℝ) ^ k := by
          dsimp [θ, η] at hge; linarith
        have h3 := mul_le_mul_of_nonneg_right hmul hinv_pos.le
        rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, mul_one] at h3
      have h2 : x - h ≤ ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by linarith
      rw [dyadicInterp_of_mem_Icc h1 h2]
      have heq : u i + ((x - h) * (2 : ℝ) ^ k - (i : ℝ)) * (u (i + 1) - u i) -
          (u i + (θ - η) * (u (i + 1) - u i)) = 0 := by
        dsimp [θ, η]; ring
      rw [heq, abs_zero]; exact hD
    · push Not at hge
      have h1 : ((i - 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ x - h := by
        have hmul : ((i - 1 : ℤ) : ℝ) ≤ (x - h) * (2 : ℝ) ^ k := by
          push_cast; dsimp [θ, η] at hθ0 hη1 ⊢; linarith
        have h3 := mul_le_mul_of_nonneg_right hmul hinv_pos.le
        rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, mul_one] at h3
      have h2 : x - h ≤ ((i - 1 + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        have hm1 : i - 1 + 1 = i := by ring
        rw [hm1]
        have hmul : (x - h) * (2 : ℝ) ^ k ≤ (i : ℝ) := by
          dsimp [θ, η] at hge; linarith
        have h3 := mul_le_mul_of_nonneg_right hmul hinv_pos.le
        rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, mul_one] at h3
      rw [dyadicInterp_of_mem_Icc h1 h2]
      have hm1 : i - 1 + 1 = i := by ring
      rw [hm1]
      have heq : u (i - 1) + ((x - h) * (2 : ℝ) ^ k - ((i - 1 : ℤ) : ℝ)) * (u i - u (i - 1)) -
          (u i + (θ - η) * (u (i + 1) - u i)) =
          (η - θ) * (u ((i - 1) + 2) - 2 * u ((i - 1) + 1) + u (i - 1)) := by
        have h2' : i - 1 + 2 = i + 1 := by ring
        rw [h2', hm1]
        dsimp [θ, η]; push_cast; ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [hd2 (i - 1)]
  rw [Real.secondDiff_apply, hx_val]
  have halg : dyadicInterp k u (x + h) + dyadicInterp k u (x - h) -
      2 * (u i + θ * (u (i + 1) - u i)) =
      (dyadicInterp k u (x + h) - (u i + (θ + η) * (u (i + 1) - u i))) +
        (dyadicInterp k u (x - h) - (u i + (θ - η) * (u (i + 1) - u i))) := by ring
  rw [halg]
  linarith [abs_add_le
    (dyadicInterp k u (x + h) - (u i + (θ + η) * (u (i + 1) - u i)))
    (dyadicInterp k u (x - h) - (u i + (θ - η) * (u (i + 1) - u i)))]

/-- Dyadic characterization of the Zygmund class (Lemma 5.9): if
$Z \in C^0(\mathbb{R})$ interpolates dyadic arrays $z^k_i = Z(i \cdot 2^{-k})$ whose second
differences satisfy $|z^k_{i+2} - 2 z^k_{i+1} + z^k_i| \le C \cdot 2^{-k}$ for all $k \ge 0$, then
$|\Delta_h^2 Z(x)| \le 8 C h$ for all $0 < h < 1$, and when $Z$ is bounded by $B_Z$ on $\mathbb{R}$,
$Z \in \Lambda_*(\mathbb{R})$ (`Real.IsZygmundWith (max (8 * C) (4 * B_Z)) Z`). -/
theorem isZygmundWith_of_dyadic_secondDiff {Z : ℝ → ℝ} {z : ℕ → ℤ → ℝ} {C B_Z : ℝ}
    (hZ_cont : Continuous Z)
    (hZ_node : ∀ (k : ℕ) (i : ℤ), Z ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) = z k i)
    (hZ_bd : ∀ t : ℝ, |Z t| ≤ B_Z)
    (hd2 : ∀ (k : ℕ) (i : ℤ), |z k (i + 2) - 2 * z k (i + 1) + z k i| ≤ C * (2 : ℝ)⁻¹ ^ k) :
    (∀ (x h : ℝ), 0 < h → h < 1 → |Real.secondDiff Z x h| ≤ 8 * C * h) ∧
      Real.IsZygmundWith (max (8 * C) (4 * B_Z)) Z ∧
      Real.IsZygmund Z := by
  have hC : 0 ≤ C := by
    have h0 := hd2 0 0
    simp only [pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have hBZ : 0 ≤ B_Z := le_trans (abs_nonneg (Z 0)) (hZ_bd 0)
  have hsmall : ∀ (x h : ℝ), 0 < h → h < 1 → |Real.secondDiff Z x h| ≤ 8 * C * h := by
    intro x h hh0 hh1
    have hinv_gt : 1 < 1 / h := (one_lt_div hh0).mpr hh1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let k : ℕ := ⌊Real.log (1 / h) / Real.log 2⌋₊
    have hk_le : (k : ℝ) ≤ Real.log (1 / h) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hinv_gt.le) hlog2.le)
    have hk_gt : Real.log (1 / h) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2k_le : (2 : ℝ) ^ k ≤ 1 / h := by
      have h1 := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hk_le)
      rwa [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_log (by positivity)] at h1
    have h2k_gt : 1 / h < (2 : ℝ) ^ (k + 1) := by
      have h1 := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp hk_gt)
      rwa [Real.exp_log (by positivity), ← Nat.cast_succ, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
    have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    have h_le_2k : h ≤ (2 : ℝ)⁻¹ ^ k := by
      have h1 : h * (2 : ℝ) ^ k ≤ 1 := (le_div_iff₀' hh0).mp h2k_le
      have h2 := mul_le_mul_of_nonneg_right h1 hinv_pos.le
      rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one,
        one_mul] at h2
    have h_gt_2k1 : (2 : ℝ)⁻¹ ^ (k + 1) < h := by
      have h1 : 1 < h * (2 : ℝ) ^ (k + 1) := (div_lt_iff₀' hh0).mp h2k_gt
      have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1))
      rwa [one_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        one_pow, mul_one] at h2
    have hZk_sd := abs_secondDiff_dyadicInterp_le (by positivity) (hd2 k) k x h hh0 h_le_2k
    have he1 := abs_sub_dyadicInterp_le_of_secondDiff hZ_cont hZ_node hd2 k (x + h)
    have he2 := abs_sub_dyadicInterp_le_of_secondDiff hZ_cont hZ_node hd2 k (x - h)
    have he0 := abs_sub_dyadicInterp_le_of_secondDiff hZ_cont hZ_node hd2 k x
    have hsplit : Real.secondDiff Z x h =
        Real.secondDiff (dyadicInterp k (z k)) x h +
          (Z (x + h) - dyadicInterp k (z k) (x + h)) +
          (Z (x - h) - dyadicInterp k (z k) (x - h)) -
          2 * (Z x - dyadicInterp k (z k) x) := by
      simp only [Real.secondDiff_apply]; ring
    have htri : |Real.secondDiff Z x h| ≤ 4 * C * (2 : ℝ)⁻¹ ^ k := by
      rw [hsplit]
      have t1 := abs_sub
        (Real.secondDiff (dyadicInterp k (z k)) x h +
          (Z (x + h) - dyadicInterp k (z k) (x + h)) +
          (Z (x - h) - dyadicInterp k (z k) (x - h)))
        (2 * (Z x - dyadicInterp k (z k) x))
      have t2 := abs_add_le
        (Real.secondDiff (dyadicInterp k (z k)) x h +
          (Z (x + h) - dyadicInterp k (z k) (x + h)))
        (Z (x - h) - dyadicInterp k (z k) (x - h))
      have t3 := abs_add_le
        (Real.secondDiff (dyadicInterp k (z k)) x h)
        (Z (x + h) - dyadicInterp k (z k) (x + h))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
      linarith
    have hpow_step : (2 : ℝ)⁻¹ ^ k = 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ']; ring
    nlinarith
  have hzyg_with : Real.IsZygmundWith (max (8 * C) (4 * B_Z)) Z := by
    refine Real.isZygmundWith_iff.mpr ⟨hZ_cont, by positivity, fun x h hh0 ↦ ?_⟩
    by_cases hh1 : h < 1
    · exact le_trans (hsmall x h hh0 hh1)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hh0.le)
    · push Not at hh1
      rw [Real.secondDiff_apply]
      have t1 := abs_sub (Z (x + h) + Z (x - h)) (2 * Z x)
      have t2 := abs_add_le (Z (x + h)) (Z (x - h))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
      have h4 : |Real.secondDiff Z x h| ≤ 4 * B_Z := by
        rw [Real.secondDiff_apply]; linarith [hZ_bd (x + h), hZ_bd (x - h), hZ_bd x]
      have hmax : 4 * B_Z ≤ max (8 * C) (4 * B_Z) := le_max_right _ _
      rw [← Real.secondDiff_apply]
      calc
        |Real.secondDiff Z x h| ≤ 4 * B_Z := h4
        _ = 4 * B_Z * 1 := by ring
        _ ≤ max (8 * C) (4 * B_Z) * h :=
          mul_le_mul hmax hh1 (by norm_num) (by positivity)
  exact ⟨hsmall, hzyg_with, hzyg_with.isZygmund⟩

/-! ### Zygmund upper bound (Theorem 5.10) and detail bound (Corollary 5.11) -/

/-- Scaled central second differences
$h_i^k = \Delta e_i^k = 2^k(z_{i+2}^k - 2 z_{i+1}^k + z_i^k)$. -/
def scaledCentralSecondDiff (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) : ℝ :=
  fwdDiff (scaledCentralDiff ω P₀ k) i

/-- Definitional unfolding of `scaledCentralSecondDiff`. -/
theorem scaledCentralSecondDiff_def (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    scaledCentralSecondDiff ω P₀ k i = fwdDiff (scaledCentralDiff ω P₀ k) i := by rfl

/-- Explicit expression for $h_i^k = 2^k (z_{i+2}^k - 2 z_{i+1}^k + z_i^k)$. -/
theorem scaledCentralSecondDiff_eq (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (i : ℤ) :
    scaledCentralSecondDiff ω P₀ k i =
      (2 : ℝ) ^ k * ((heisIter ω k P₀ (i + 2)).z - 2 * (heisIter ω k P₀ (i + 1)).z +
        (heisIter ω k P₀ i).z) := by
  have h1 : i + 1 + 1 = i + 2 := by ring
  simp only [scaledCentralSecondDiff, scaledCentralDiff_def, centralDiff_def, fwdDiff_apply, h1]
  ring

/-- Intertwined second-difference recursion $h^{k+1} = D_2(\omega) h^k + \Delta \hat{g}^{k+1}$
(Eq. (28)). -/
theorem scaled_central_secondDiff_recursion (ω : ℝ) (P₀ : ℤ → ExpHeis3) (k : ℕ) (n : ℤ) :
    scaledCentralSecondDiff ω P₀ (k + 1) n =
      diff2Op ω (scaledCentralSecondDiff ω P₀ k) n + fwdDiff (altForcing ω P₀ k) n := by
  calc
    scaledCentralSecondDiff ω P₀ (k + 1) n
      = fwdDiff (scaledDerivOp ω (scaledCentralDiff ω P₀ k)) n + fwdDiff (altForcing ω P₀ k) n := by
        simp only [scaledCentralSecondDiff, fwdDiff_apply, scaled_central_recursion]
        ring
    _ = diff2Op ω (scaledCentralSecondDiff ω P₀ k) n + fwdDiff (altForcing ω P₀ k) n := by
        rw [fwdDiff_scaledDerivOp]; rfl

/-- Uniform bound $|\Delta \hat{g}^{k+1}_n| \le 4 M_*$ on the differenced forcing. -/
private lemma abs_fwdDiff_altForcing_le {ω : ℝ} {P₀ : ℤ → ExpHeis3} {M_star : ℝ}
    (hF : ∀ (k : ℕ) (i : ℤ), |scaledCorrection ω P₀ k i| ≤ M_star) (k : ℕ) (n : ℤ) :
    |fwdDiff (altForcing ω P₀ k) n| ≤ 4 * M_star := by
  rcases Int.even_or_odd' n with ⟨i, rfl | rfl⟩
  · rw [fwdDiff_apply, altForcing_two_mul_add_one, altForcing_two_mul]
    have heq : -2 * scaledCorrection ω P₀ k i - 2 * scaledCorrection ω P₀ k i =
        (-4) * scaledCorrection ω P₀ k i := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [hF k i]
  · have h2 : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
    rw [fwdDiff_apply, h2, altForcing_two_mul, altForcing_two_mul_add_one]
    have heq : 2 * scaledCorrection ω P₀ k (i + 1) - -2 * scaledCorrection ω P₀ k i =
        2 * (scaledCorrection ω P₀ k (i + 1) + scaledCorrection ω P₀ k i) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (scaledCorrection ω P₀ k (i + 1)) (scaledCorrection ω P₀ k i),
      hF k (i + 1), hF k i]

/-- Uniform bound $|h_i^k| \le K_0$ on scaled central second differences via $D_2(1/16)$
contractivity (Eq. (25)). -/
theorem scaled_central_secondDiff_bounded {P₀ : ℤ → ExpHeis3} {C ε₀ : ℝ}
    (h : SmallnessHyp P₀ C ε₀) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (k : ℕ) (i : ℤ),
      |scaledCentralSecondDiff (1 / 16) P₀ k i| ≤ K₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨M_star, hM_nonneg, hF_bd⟩, _, _⟩ :=
    scaled_correction_tendsto_uniformly (1 / 16) (by norm_num) h
  let K₀ : ℝ := dglContractConst * (4 * C) + 4 * dglContractConst * M_star / (1 - dglContractRate)
  have hrate0 : 0 ≤ dglContractRate := dglContractRate_mem_Ioo.1.le
  have hrate1 : dglContractRate < 1 := dglContractRate_mem_Ioo.2
  have h1r : 0 < 1 - dglContractRate := sub_pos.mpr hrate1
  have hconst_pos : 0 < dglContractConst := by
    have h1 := diff2Op_one_sixteenth_contractive
      (h := fun _ ↦ 1) (B := 1) (fun _ ↦ by norm_num) 0 0
    simp only [Function.iterate_zero_apply, abs_one, pow_zero, mul_one] at h1
    linarith
  have hK₀_nonneg : 0 ≤ K₀ := by dsimp [K₀]; have := h.1; positivity
  have hh0_bd : ∀ i : ℤ, |scaledCentralSecondDiff (1 / 16) P₀ 0 i| ≤ 4 * C := by
    intro i
    rw [scaledCentralSecondDiff_eq]
    simp only [pow_zero, one_mul, heisIter_zero]
    have h1 := h.abs_z_le (i + 2)
    have h2 := h.abs_z_le (i + 1)
    have h3 := h.abs_z_le i
    have hid : (P₀ (i + 2)).z - 2 * (P₀ (i + 1)).z + (P₀ i).z =
        ((P₀ (i + 2)).z - (P₀ (i + 1)).z) - ((P₀ (i + 1)).z - (P₀ i).z) := by ring
    rw [hid]
    linarith [abs_sub ((P₀ (i + 2)).z - (P₀ (i + 1)).z) ((P₀ (i + 1)).z - (P₀ i).z),
      abs_sub (P₀ (i + 2)).z (P₀ (i + 1)).z, abs_sub (P₀ (i + 1)).z (P₀ i).z]
  let D2 : (ℤ → ℝ) →ₗ[ℝ] (ℤ → ℝ) := diff2Op (1 / 16)
  let hseq : ℕ → ℤ → ℝ := scaledCentralSecondDiff (1 / 16) P₀
  let gseq : ℕ → ℤ → ℝ := fun k ↦ fwdDiff (altForcing (1 / 16) P₀ k)
  have hD2_sum : ∀ (s : Finset ℕ) (f : ℕ → ℤ → ℝ) (i : ℤ),
      D2 (fun n ↦ ∑ j ∈ s, f j n) i = ∑ j ∈ s, D2 (f j) i := by
    intro s f i
    have hfun : (fun n ↦ ∑ j ∈ s, f j n) = ∑ j ∈ s, f j := by ext n; simp
    rw [hfun, map_sum, Finset.sum_apply]
  have hexact : ∀ (k : ℕ) (i : ℤ),
      hseq k i = (D2^[k] (hseq 0)) i + ∑ j ∈ Finset.range k, (D2^[k - 1 - j] (gseq j)) i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      have hrec : hseq (k + 1) i = D2 (hseq k) i + gseq k i :=
        scaled_central_secondDiff_recursion (1 / 16) P₀ k i
      have hhk : hseq k = D2^[k] (hseq 0) +
          fun n ↦ ∑ j ∈ Finset.range k, (D2^[k - 1 - j] (gseq j)) n := by
        ext n; exact ih n
      rw [hrec, hhk, map_add, Pi.add_apply, hD2_sum, ← Function.iterate_succ_apply' D2 k (hseq 0),
        Finset.sum_range_succ]
      have hterm : ∀ j ∈ Finset.range k,
          D2 (D2^[k - 1 - j] (gseq j)) i = (D2^[k + 1 - 1 - j] (gseq j)) i := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
        rw [hexp, Function.iterate_succ_apply']
      rw [Finset.sum_congr rfl hterm]
      have hlast : k + 1 - 1 - k = 0 := by omega
      rw [hlast, Function.iterate_zero_apply]
      ring
  refine ⟨K₀, hK₀_nonneg, fun k i ↦ ?_⟩
  change |hseq k i| ≤ K₀
  rw [hexact k i]
  have h0_bd : |(D2^[k] (hseq 0)) i| ≤ dglContractConst * (4 * C) := by
    have h1 := diff2Op_one_sixteenth_contractive hh0_bd k i
    have hpow1 : dglContractRate ^ k ≤ 1 := pow_le_one₀ hrate0 hrate1.le
    have h4C : 0 ≤ 4 * C := mul_nonneg (by norm_num) h.1
    calc
      |(D2^[k] (hseq 0)) i|
        ≤ dglContractConst * dglContractRate ^ k * (4 * C) := h1
      _ ≤ dglContractConst * 1 * (4 * C) := by
        nlinarith [mul_nonneg hconst_pos.le h4C]
      _ = dglContractConst * (4 * C) := by ring
  have hsum_bd : |∑ j ∈ Finset.range k, (D2^[k - 1 - j] (gseq j)) i| ≤
      4 * dglContractConst * M_star / (1 - dglContractRate) := by
    have htri : |∑ j ∈ Finset.range k, (D2^[k - 1 - j] (gseq j)) i| ≤
        ∑ j ∈ Finset.range k, |(D2^[k - 1 - j] (gseq j)) i| := Finset.abs_sum_le_sum_abs _ _
    have hterm_bd : ∀ j ∈ Finset.range k,
        |(D2^[k - 1 - j] (gseq j)) i| ≤
          (4 * dglContractConst * M_star) * dglContractRate ^ (k - 1 - j) := by
      intro j _
      have hg := diff2Op_one_sixteenth_contractive (abs_fwdDiff_altForcing_le hF_bd j)
        (k - 1 - j) i
      calc
        |(D2^[k - 1 - j] (gseq j)) i|
          ≤ dglContractConst * dglContractRate ^ (k - 1 - j) * (4 * M_star) := hg
        _ = (4 * dglContractConst * M_star) * dglContractRate ^ (k - 1 - j) := by ring
    have hsum1 : ∑ j ∈ Finset.range k, |(D2^[k - 1 - j] (gseq j)) i| ≤
        ∑ j ∈ Finset.range k, (4 * dglContractConst * M_star) * dglContractRate ^ (k - 1 - j) :=
      Finset.sum_le_sum hterm_bd
    have hrefl : ∑ j ∈ Finset.range k, dglContractRate ^ (k - 1 - j) =
        ∑ m ∈ Finset.range k, dglContractRate ^ m :=
      Finset.sum_range_reflect (fun m ↦ dglContractRate ^ m) k
    have hgeom : ∑ m ∈ Finset.range k, dglContractRate ^ m ≤ 1 / (1 - dglContractRate) := by
      rw [geom_sum_eq hrate1.ne]
      have hnum : (dglContractRate ^ k - 1) / (dglContractRate - 1) =
          (1 - dglContractRate ^ k) / (1 - dglContractRate) := by
        rw [← neg_sub dglContractRate 1, ← neg_sub (dglContractRate ^ k) 1, neg_div_neg_eq]
      rw [hnum]
      apply div_le_div_of_nonneg_right _ h1r.le
      linarith [pow_nonneg hrate0 k]
    have hcoeff0 : 0 ≤ 4 * dglContractConst * M_star := by positivity
    calc
      |∑ j ∈ Finset.range k, (D2^[k - 1 - j] (gseq j)) i|
        ≤ ∑ j ∈ Finset.range k, (4 * dglContractConst * M_star) * dglContractRate ^ (k - 1 - j) :=
          le_trans htri hsum1
      _ = (4 * dglContractConst * M_star) * ∑ j ∈ Finset.range k, dglContractRate ^ (k - 1 - j) :=
          by rw [← Finset.mul_sum]
      _ = (4 * dglContractConst * M_star) * ∑ m ∈ Finset.range k, dglContractRate ^ m := by
          rw [hrefl]
      _ ≤ (4 * dglContractConst * M_star) * (1 / (1 - dglContractRate)) :=
          mul_le_mul_of_nonneg_left hgeom hcoeff0
      _ = 4 * dglContractConst * M_star / (1 - dglContractRate) := by ring
  have hadd := abs_add_le ((D2^[k] (hseq 0)) i) (∑ j ∈ Finset.range k, (D2^[k - 1 - j] (gseq j)) i)
  dsimp [K₀]
  linarith

/-- Zygmund upper bound (Theorem 5.10): under `SmallnessHyp`, the central limit $Z$
satisfies $|z_{i+2}^k - 2 z_{i+1}^k + z_i^k| \le K_0 2^{-k}$, belongs to the Zygmund class
$\Lambda_*(\mathbb{R})$ (`Real.IsZygmund Z`, with $|\Delta_h^2 Z(x)| \le 8 K_0 h$ for $0 < h < 1$),
has $O(|h| \log(1/|h|))$ modulus of continuity, and satisfies the uniform $O(k)$ upper bound
$2^k |z_{i+1}^k - z_i^k| \le C_{\log} (k + 1)$. -/
theorem central_zygmund_upper_bound {P₀ : ℤ → ExpHeis3} {C ε₀ : ℝ}
    (h : SmallnessHyp P₀ C ε₀) :
    ∃ (Z : ℝ → ℝ) (K₀ B_Z M_zyg C_log : ℝ),
      0 ≤ K₀ ∧
      0 ≤ B_Z ∧
      0 ≤ M_zyg ∧
      0 ≤ C_log ∧
      Continuous Z ∧
      TendstoUniformly (fun k ↦ dyadicInterp k (fun j ↦ (heisIter (1 / 16) k P₀ j).z)) Z atTop ∧
      (∀ (k : ℕ) (i : ℤ),
        |(heisIter (1 / 16) k P₀ (i + 2)).z - 2 * (heisIter (1 / 16) k P₀ (i + 1)).z +
          (heisIter (1 / 16) k P₀ i).z| ≤ K₀ * (2 : ℝ)⁻¹ ^ k) ∧
      (∀ (x h : ℝ), 0 < h → h < 1 → |Real.secondDiff Z x h| ≤ 8 * K₀ * h) ∧
      Real.IsZygmundWith M_zyg Z ∧
      Real.IsZygmund Z ∧
      (∀ (x h : ℝ), 0 < |h| → |h| ≤ 1 / 2 →
        |Z (x + h) - Z x| ≤ 4 * |h| * (1 + Real.log (1 / |h|)) * (B_Z + M_zyg)) ∧
      (∀ (k : ℕ) (i : ℤ), (2 : ℝ) ^ k * |centralDiff (1 / 16) P₀ k i| ≤ C_log * ((k : ℝ) + 1)) := by
  obtain ⟨Z, _, _, hZ_cont, ⟨B_Z, hBZ_bd⟩, _, hZ_unif, hZ_node⟩ := central_uniform_convergence h
  obtain ⟨K₀, hK₀_nonneg, hh_bd⟩ := scaled_central_secondDiff_bounded h
  have hBZ_nonneg : 0 ≤ B_Z := le_trans (abs_nonneg (Z 0)) (hBZ_bd 0)
  have hd2_z : ∀ (k : ℕ) (i : ℤ),
      |(heisIter (1 / 16) k P₀ (i + 2)).z - 2 * (heisIter (1 / 16) k P₀ (i + 1)).z +
        (heisIter (1 / 16) k P₀ i).z| ≤ K₀ * (2 : ℝ)⁻¹ ^ k := by
    intro k i
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h1 := hh_bd k i
    rw [scaledCentralSecondDiff_eq, abs_mul, abs_of_pos hpow] at h1
    calc
      |(heisIter (1 / 16) k P₀ (i + 2)).z - 2 * (heisIter (1 / 16) k P₀ (i + 1)).z +
          (heisIter (1 / 16) k P₀ i).z|
        = (2 : ℝ) ^ k * |(heisIter (1 / 16) k P₀ (i + 2)).z -
            2 * (heisIter (1 / 16) k P₀ (i + 1)).z + (heisIter (1 / 16) k P₀ i).z| *
            (2 : ℝ)⁻¹ ^ k := by
          rw [mul_comm ((2 : ℝ) ^ k), mul_assoc, ← mul_pow,
            mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
      _ ≤ K₀ * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
  obtain ⟨hsmall, hzyg_with, hzyg⟩ :=
    isZygmundWith_of_dyadic_secondDiff hZ_cont hZ_node hBZ_bd hd2_z
  let M_zyg : ℝ := max (8 * K₀) (4 * B_Z)
  have hM_zyg_nonneg : 0 ≤ M_zyg := by dsimp [M_zyg]; positivity
  have hmod : ∀ (x h : ℝ), 0 < |h| → |h| ≤ 1 / 2 →
      |Z (x + h) - Z x| ≤ 4 * |h| * (1 + Real.log (1 / |h|)) * (B_Z + M_zyg) :=
    fun x h hh0 hh1 ↦
      Real.abs_sub_le_of_isZygmundWith_of_bounded hzyg_with hBZ_nonneg hBZ_bd x hh0 hh1
  let C_log : ℝ := 2 * C + 4 * (B_Z + M_zyg)
  have hC_log_nonneg : 0 ≤ C_log := by dsimp [C_log]; linarith [h.1]
  have hOk : ∀ (k : ℕ) (i : ℤ),
      (2 : ℝ) ^ k * |centralDiff (1 / 16) P₀ k i| ≤ C_log * ((k : ℝ) + 1) := by
    intro k i
    cases k with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, mul_one,
        centralDiff_def, fwdDiff_apply, heisIter_zero]
      have h1 := abs_sub (P₀ (i + 1)).z (P₀ i).z
      have h2 := h.abs_z_le (i + 1)
      have h3 := h.abs_z_le i
      dsimp [C_log]; linarith
    | succ m =>
      set k := m + 1
      have hstep_pt : ((i + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k =
          (i : ℝ) * (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ k := by
        push_cast; ring
      have hdiff_Z : centralDiff (1 / 16) P₀ k i =
          Z ((i : ℝ) * (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ k) - Z ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) := by
        rw [centralDiff_def, fwdDiff_apply, ← hZ_node k (i + 1), ← hZ_node k i, hstep_pt]
      have hh0 : 0 < |(2 : ℝ)⁻¹ ^ k| := by positivity
      have hh1 : |(2 : ℝ)⁻¹ ^ k| ≤ 1 / 2 := by
        rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)]
        dsimp [k]
        rw [pow_succ']
        have hle1 : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hm := hmod ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) ((2 : ℝ)⁻¹ ^ k) hh0 hh1
      rw [← hdiff_Z, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)] at hm
      have hinv : 1 / ((2 : ℝ)⁻¹ ^ k) = (2 : ℝ) ^ k := by
        rw [one_div, inv_pow, inv_inv]
      have hlog_le : Real.log (1 / ((2 : ℝ)⁻¹ ^ k)) ≤ (k : ℝ) := by
        rw [hinv, Real.log_pow]
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg k) hlog2
      have hmul := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
      have hcancel : (2 : ℝ) ^ k * (4 * (2 : ℝ)⁻¹ ^ k * (1 + Real.log (1 / (2 : ℝ)⁻¹ ^ k)) *
          (B_Z + M_zyg)) = 4 * (B_Z + M_zyg) * (1 + Real.log (1 / (2 : ℝ)⁻¹ ^ k)) := by
        calc
          (2 : ℝ) ^ k * (4 * (2 : ℝ)⁻¹ ^ k * (1 + Real.log (1 / (2 : ℝ)⁻¹ ^ k)) * (B_Z + M_zyg))
            = 4 * (B_Z + M_zyg) * (1 + Real.log (1 / (2 : ℝ)⁻¹ ^ k)) *
                ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) := by ring
          _ = 4 * (B_Z + M_zyg) * (1 + Real.log (1 / (2 : ℝ)⁻¹ ^ k)) := by
            rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
      rw [hcancel] at hmul
      have h4BM : 0 ≤ 4 * (B_Z + M_zyg) := by positivity
      have hstep1 : 4 * (B_Z + M_zyg) * (1 + Real.log (1 / (2 : ℝ)⁻¹ ^ k)) ≤
          4 * (B_Z + M_zyg) * ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) h4BM
      have hstep2 : 4 * (B_Z + M_zyg) * ((k : ℝ) + 1) ≤ C_log * ((k : ℝ) + 1) := by
        dsimp [C_log]
        nlinarith [h.1, Nat.cast_nonneg (α := ℝ) k]
      exact le_trans hmul (le_trans hstep1 hstep2)
  exact ⟨Z, K₀, B_Z, M_zyg, C_log, hK₀_nonneg, hBZ_nonneg, hM_zyg_nonneg, hC_log_nonneg,
    hZ_cont, hZ_unif, hd2_z, hsmall, hzyg_with, hzyg, hmod, hOk⟩

/-- Bounded detail remainder (Corollary 5.11):
$|\alpha_i^{k+1} - 2 F_i^k| \le K_0 / 4$ uniformly in $i, k$. -/
theorem abs_detail_sub_two_forcing_le {P₀ : ℤ → ExpHeis3} {K₀ : ℝ}
    (hh : ∀ (k : ℕ) (i : ℤ), |scaledCentralSecondDiff (1 / 16) P₀ k i| ≤ K₀)
    (k : ℕ) (i : ℤ) :
    |pairDetail (1 / 16) P₀ k i - 2 * scaledCorrection (1 / 16) P₀ k i| ≤ K₀ / 4 := by
  have hsplit := (mean_detail_split P₀ k i).2
  have hid : pairDetail (1 / 16) P₀ k i - 2 * scaledCorrection (1 / 16) P₀ k i =
      -(1 / 8) * (scaledCentralSecondDiff (1 / 16) P₀ k i +
        scaledCentralSecondDiff (1 / 16) P₀ k (i - 1)) := by
    have hm1 : i - 1 + 1 = i := by ring
    rw [hsplit]
    simp only [scaledCentralSecondDiff, fwdDiff_apply, hm1]
    ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  linarith [abs_add_le (scaledCentralSecondDiff (1 / 16) P₀ k i)
    (scaledCentralSecondDiff (1 / 16) P₀ k (i - 1)), hh k i, hh k (i - 1)]

/-! ### Local non-cancellation (Definition 5.12) and loss of $C^1$ (Theorem 5.13) -/

/-- Level-$k$ dyadic address $i_k = \lfloor t_0 2^k \rfloor$ tracking $t_0 \in \mathbb{R}$. -/
def dyadicAddress (t₀ : ℝ) (k : ℕ) : ℤ :=
  ⌊t₀ * (2 : ℝ) ^ k⌋

/-- Definitional unfolding of `dyadicAddress`. -/
theorem dyadicAddress_def (t₀ : ℝ) (k : ℕ) : dyadicAddress t₀ k = ⌊t₀ * (2 : ℝ) ^ k⌋ := by rfl

/-- Dyadic address binary branching: $i_{k+1} \in \{2 i_k, 2 i_k + 1\}$. -/
theorem dyadicAddress_succ_cases (t₀ : ℝ) (k : ℕ) :
    dyadicAddress t₀ (k + 1) = 2 * dyadicAddress t₀ k ∨
      dyadicAddress t₀ (k + 1) = 2 * dyadicAddress t₀ k + 1 := by
  have hfl : (dyadicAddress t₀ k : ℝ) ≤ t₀ * (2 : ℝ) ^ k := Int.floor_le _
  have hlt : t₀ * (2 : ℝ) ^ k < (dyadicAddress t₀ k : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul : t₀ * (2 : ℝ) ^ (k + 1) = 2 * (t₀ * (2 : ℝ) ^ k) := by rw [pow_succ']; ring
  have hge : 2 * dyadicAddress t₀ k ≤ dyadicAddress t₀ (k + 1) := by
    simp only [dyadicAddress_def] at hfl ⊢
    exact Int.le_floor.mpr (by push_cast; linarith)
  have hle : dyadicAddress t₀ (k + 1) ≤ 2 * dyadicAddress t₀ k + 1 := by
    suffices hlt' : dyadicAddress t₀ (k + 1) < 2 * dyadicAddress t₀ k + 2 by omega
    simp only [dyadicAddress_def] at hlt ⊢
    exact Int.floor_lt.mpr (by push_cast; linarith)
  omega

/-- Reconstruction sign $\epsilon_j \in \{\pm 1\}$ (`+1` if $i_j$ is even, `-1` if $i_j$ is odd). -/
def reconSign (t₀ : ℝ) (j : ℕ) : ℝ :=
  if Even (dyadicAddress t₀ j) then 1 else -1

/-- Definitional unfolding of `reconSign`. -/
theorem reconSign_def (t₀ : ℝ) (j : ℕ) :
    reconSign t₀ j = if Even (dyadicAddress t₀ j) then 1 else -1 := by rfl

/-- Single-step pathwise detail reconstruction (Eq. (34)):
$e_{i_{j+1}}^{j+1} = e_{i_j}^j + \epsilon_{j+1} \alpha_{i_j}^{j+1}$. -/
theorem scaledCentralDiff_dyadicAddress_step (P₀ : ℤ → ExpHeis3) (t₀ : ℝ) (j : ℕ) :
    scaledCentralDiff (1 / 16) P₀ (j + 1) (dyadicAddress t₀ (j + 1)) =
      scaledCentralDiff (1 / 16) P₀ j (dyadicAddress t₀ j) +
        reconSign t₀ (j + 1) * pairDetail (1 / 16) P₀ j (dyadicAddress t₀ j) := by
  rcases dyadicAddress_succ_cases t₀ j with hev | hodd
  · have hE : Even (dyadicAddress t₀ (j + 1)) := by rw [hev]; exact even_two_mul _
    have hs : reconSign t₀ (j + 1) = 1 := by simp [reconSign, hE]
    rw [hev, hs, one_mul]
    exact scaledCentralDiff_two_mul_eq P₀ j (dyadicAddress t₀ j)
  · have hO : ¬ Even (dyadicAddress t₀ (j + 1)) := by
      rw [hodd, Int.not_even_iff_odd]; exact odd_two_mul_add_one _
    have hs : reconSign t₀ (j + 1) = -1 := by simp [reconSign, hO]
    rw [hodd, hs, neg_one_mul, ← sub_eq_add_neg]
    exact scaledCentralDiff_two_mul_add_one_eq P₀ j (dyadicAddress t₀ j)

/-- Telescoping pathwise reconstruction from level $0$ to level $k$:
$e_{i_k}^k = e_{i_0}^0 + \sum_{j=0}^{k-1} \epsilon_{j+1} \alpha_{i_j}^{j+1}$. -/
theorem scaledCentralDiff_dyadicAddress_eq (P₀ : ℤ → ExpHeis3) (t₀ : ℝ) (k : ℕ) :
    scaledCentralDiff (1 / 16) P₀ k (dyadicAddress t₀ k) =
      scaledCentralDiff (1 / 16) P₀ 0 (dyadicAddress t₀ 0) +
        ∑ j ∈ Finset.range k,
          reconSign t₀ (j + 1) * pairDetail (1 / 16) P₀ j (dyadicAddress t₀ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [scaledCentralDiff_dyadicAddress_step, ih, Finset.sum_range_succ]
    ring

/-- Local signed non-cancellation condition (Definition 5.12) at $t_0 \in \mathbb{R}$:
$f(t_0) \ne 0$ and $\liminf_{k \to \infty} \frac{1}{k}
\left|\sum_{j=1}^k \epsilon_j \alpha_{i_{j-1}}^j\right| > 0$. -/
@[expose]
def HasLocalNonCancellation (P₀ : ℤ → ExpHeis3) (X Y : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  forcingLimitFn X Y t₀ ≠ 0 ∧
    ∃ c > 0, ∃ K : ℕ, ∀ k ≥ K,
      c * (k : ℝ) ≤
        |∑ j ∈ Finset.range k,
          reconSign t₀ (j + 1) * pairDetail (1 / 16) P₀ j (dyadicAddress t₀ j)|

/-- Pathwise second-difference-scale remainder $r_i^m = \frac{1}{8}(e_{i+1}^m - e_{i-1}^m)$
(Eq. (32)). -/
def localPathRemainder (P₀ : ℤ → ExpHeis3) (m : ℕ) (i : ℤ) : ℝ :=
  (1 / 8) * (scaledCentralDiff (1 / 16) P₀ m (i + 1) - scaledCentralDiff (1 / 16) P₀ m (i - 1))

/-- Definitional unfolding of `localPathRemainder`. -/
theorem localPathRemainder_def (P₀ : ℤ → ExpHeis3) (m : ℕ) (i : ℤ) :
    localPathRemainder P₀ m i =
      (1 / 8) * (scaledCentralDiff (1 / 16) P₀ m (i + 1) -
        scaledCentralDiff (1 / 16) P₀ m (i - 1)) := by rfl

/-- Sufficient condition (Eq. (32)) for `HasLocalNonCancellation`: if along the
dyadic path $i_j = \lfloor t_0 2^j \rfloor$ the local remainder stays strictly below
$2 |f(t_0)|$ and the signed forcing $\epsilon_{j+1} f(t_0)$ eventually has constant sign, then
`HasLocalNonCancellation` holds. -/
theorem hasLocalNonCancellation_of_localDom {P₀ : ℤ → ExpHeis3} {X Y : ℝ → ℝ} {t₀ : ℝ}
    (hF_path : Tendsto
      (fun j : ℕ ↦ scaledCorrection (1 / 16) P₀ j (dyadicAddress t₀ j))
      atTop (𝓝 (forcingLimitFn X Y t₀)))
    {δ : ℝ} (hδ : 0 < δ) (hδ_lt : δ < 2 * |forcingLimitFn X Y t₀|)
    (hr_dom : ∃ J₁ : ℕ, ∀ j ≥ J₁, |localPathRemainder P₀ j (dyadicAddress t₀ j)| ≤ δ)
    (hsign : ∃ (s : ℝ) (J₂ : ℕ), (s = 1 ∨ s = -1) ∧ ∀ j ≥ J₂,
      reconSign t₀ (j + 1) * forcingLimitFn X Y t₀ = s * |forcingLimitFn X Y t₀|) :
    HasLocalNonCancellation P₀ X Y t₀ := by
  have hf_ne : forcingLimitFn X Y t₀ ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hδ_lt
    linarith
  refine ⟨hf_ne, ?_⟩
  let margin : ℝ := 2 * |forcingLimitFn X Y t₀| - δ
  have hmargin_pos : 0 < margin := sub_pos.mpr hδ_lt
  obtain ⟨J₁, hJ₁⟩ := hr_dom
  obtain ⟨s, J₂, hs_cases, hJ₂⟩ := hsign
  have hF_close := Metric.tendsto_atTop.mp hF_path (margin / 4) (by positivity)
  obtain ⟨J₃, hJ₃⟩ := hF_close
  let J := max (max J₁ J₂) J₃
  have hstep_signed : ∀ j ≥ J,
      margin / 2 ≤ s * (reconSign t₀ (j + 1) * pairDetail (1 / 16) P₀ j (dyadicAddress t₀ j)) := by
    intro j hj
    have hj1 : J₁ ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
    have hj2 : J₂ ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
    have hj3 : J₃ ≤ j := le_trans (le_max_right _ _) hj
    have hsplit := (mean_detail_split P₀ j (dyadicAddress t₀ j)).2
    have hF_err : |scaledCorrection (1 / 16) P₀ j (dyadicAddress t₀ j) -
        forcingLimitFn X Y t₀| < margin / 4 := by
      simpa [Real.dist_eq] using hJ₃ j hj3
    have hr_bd := hJ₁ j hj1
    have hs_eq := hJ₂ j hj2
    have hs_sq : s * s = 1 := by rcases hs_cases with rfl | rfl <;> norm_num
    have heps_sq : reconSign t₀ (j + 1) * reconSign t₀ (j + 1) = 1 := by
      dsimp [reconSign]; split_ifs <;> norm_num
    have h_abs_eps : |reconSign t₀ (j + 1)| = 1 := by
      dsimp [reconSign]; split_ifs <;> norm_num
    have halg : s * (reconSign t₀ (j + 1) * pairDetail (1 / 16) P₀ j (dyadicAddress t₀ j)) =
        2 * |forcingLimitFn X Y t₀| +
          2 * s * reconSign t₀ (j + 1) *
            (scaledCorrection (1 / 16) P₀ j (dyadicAddress t₀ j) - forcingLimitFn X Y t₀) -
          s * reconSign t₀ (j + 1) * localPathRemainder P₀ j (dyadicAddress t₀ j) := by
      rw [hsplit]
      dsimp [localPathRemainder]
      calc
        s * (reconSign t₀ (j + 1) * (2 * scaledCorrection (1 / 16) P₀ j (dyadicAddress t₀ j) -
            1 / 8 * (scaledCentralDiff (1 / 16) P₀ j (dyadicAddress t₀ j + 1) -
              scaledCentralDiff (1 / 16) P₀ j (dyadicAddress t₀ j - 1))))
          = 2 * (s * (reconSign t₀ (j + 1) * forcingLimitFn X Y t₀)) +
              2 * s * reconSign t₀ (j + 1) *
                (scaledCorrection (1 / 16) P₀ j (dyadicAddress t₀ j) - forcingLimitFn X Y t₀) -
              s * reconSign t₀ (j + 1) *
                (1 / 8 * (scaledCentralDiff (1 / 16) P₀ j (dyadicAddress t₀ j + 1) -
                  scaledCentralDiff (1 / 16) P₀ j (dyadicAddress t₀ j - 1))) := by ring
        _ = 2 * |forcingLimitFn X Y t₀| +
              2 * s * reconSign t₀ (j + 1) *
                (scaledCorrection (1 / 16) P₀ j (dyadicAddress t₀ j) - forcingLimitFn X Y t₀) -
              s * reconSign t₀ (j + 1) *
                (1 / 8 * (scaledCentralDiff (1 / 16) P₀ j (dyadicAddress t₀ j + 1) -
                  scaledCentralDiff (1 / 16) P₀ j (dyadicAddress t₀ j - 1))) := by
          have h2s : 2 * (s * (s * |forcingLimitFn X Y t₀|)) =
              2 * (s * s) * |forcingLimitFn X Y t₀| := by ring
          rw [hs_eq, h2s, hs_sq, mul_one]
    have h_abs_s : |s| = 1 := by rcases hs_cases with rfl | rfl <;> norm_num
    have h_err1 : |2 * s * reconSign t₀ (j + 1) *
        (scaledCorrection (1 / 16) P₀ j (dyadicAddress t₀ j) - forcingLimitFn X Y t₀)| ≤
        2 * (margin / 4) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), h_abs_s, h_abs_eps]
      linarith
    have h_err2 : |s * reconSign t₀ (j + 1) * localPathRemainder P₀ j (dyadicAddress t₀ j)| ≤
        δ := by
      rw [abs_mul, abs_mul, h_abs_s, h_abs_eps]
      linarith
    have h1 := neg_abs_le (2 * s * reconSign t₀ (j + 1) *
      (scaledCorrection (1 / 16) P₀ j (dyadicAddress t₀ j) - forcingLimitFn X Y t₀))
    have h2 := le_abs_self
      (s * reconSign t₀ (j + 1) * localPathRemainder P₀ j (dyadicAddress t₀ j))
    dsimp [margin] at *
    linarith
  let B_head : ℝ := |∑ j ∈ Finset.range J,
    reconSign t₀ (j + 1) * pairDetail (1 / 16) P₀ j (dyadicAddress t₀ j)|
  let c : ℝ := margin / 4
  have hc_pos : 0 < c := by dsimp [c]; positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((B_head + (margin / 2) * (J : ℝ)) / c)
  refine ⟨c, hc_pos, max J K₀, fun k hk ↦ ?_⟩
  have hJk : J ≤ k := le_trans (le_max_left _ _) hk
  have hK₀k : K₀ ≤ k := le_trans (le_max_right _ _) hk
  let term : ℕ → ℝ := fun j ↦
    reconSign t₀ (j + 1) * pairDetail (1 / 16) P₀ j (dyadicAddress t₀ j)
  have hsplit_sum : ∑ j ∈ Finset.range k, term j =
      (∑ j ∈ Finset.range J, term j) + ∑ j ∈ Finset.Ico J k, term j :=
    (Finset.sum_range_add_sum_Ico term hJk).symm
  have htail_ge : (margin / 2) * ((k : ℝ) - (J : ℝ)) ≤
      s * ∑ j ∈ Finset.Ico J k, term j := by
    have h1 : ∑ _j ∈ Finset.Ico J k, (margin / 2) ≤
        ∑ j ∈ Finset.Ico J k, s * term j :=
      Finset.sum_le_sum fun j hj ↦ hstep_signed j (Finset.mem_Ico.mp hj).1
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hJk,
      ← Finset.mul_sum] at h1
    linarith
  have hs_abs : |s| = 1 := by rcases hs_cases with rfl | rfl <;> norm_num
  have habs_ge : (margin / 2) * ((k : ℝ) - (J : ℝ)) - B_head ≤
      |∑ j ∈ Finset.range k, term j| := by
    calc
      (margin / 2) * ((k : ℝ) - (J : ℝ)) - B_head
        ≤ (s * ∑ j ∈ Finset.Ico J k, term j) - B_head := by linarith
      _ ≤ |s * ∑ j ∈ Finset.Ico J k, term j| - |s * ∑ j ∈ Finset.range J, term j| := by
        have hhead_abs : |s * ∑ j ∈ Finset.range J, term j| = B_head := by
          rw [abs_mul, hs_abs, one_mul]
        linarith [le_abs_self (s * ∑ j ∈ Finset.Ico J k, term j)]
      _ ≤ |s * ∑ j ∈ Finset.Ico J k, term j - (-(s * ∑ j ∈ Finset.range J, term j))| := by
        have htri := abs_sub_abs_le_abs_sub
          (s * ∑ j ∈ Finset.Ico J k, term j) (-(s * ∑ j ∈ Finset.range J, term j))
        rwa [abs_neg] at htri
      _ = |s * ∑ j ∈ Finset.range k, term j| := by
        rw [sub_neg_eq_add, add_comm, ← mul_add, ← hsplit_sum]
      _ = |∑ j ∈ Finset.range k, term j| := by
        rw [abs_mul, hs_abs, one_mul]
  have hck : c * (k : ℝ) ≤ (margin / 2) * ((k : ℝ) - (J : ℝ)) - B_head := by
    have hk_gt : (B_head + (margin / 2) * (J : ℝ)) / c < (k : ℝ) :=
      lt_of_lt_of_le hK₀ (by exact_mod_cast hK₀k)
    rw [div_lt_iff₀ hc_pos] at hk_gt
    dsimp [c] at hk_gt ⊢
    linarith
  exact le_trans hck habs_ge

/-- **Theorem (`thm:nonC1`, Loss of $C^1$ under non-cancellation).**
Under the smallness hypothesis `SmallnessHyp P₀ C ε₀` and the local non-cancellation
condition `HasLocalNonCancellation P₀ X Y t₀` at `t₀`, the scaled central first
differences grow linearly along the dyadic path tracking `t₀`:
`|e^k_{i_k}| ≥ c * k` for all sufficiently large `k` (matching the `O(k)` upper bound of
`central_zygmund_upper_bound`), and consequently the central limit curve `Z` is **not**
continuously differentiable (`¬ ContDiff ℝ 1 Z`). -/
theorem central_limit_not_contDiff_one
    {P₀ : ℤ → ExpHeis3} {C ε₀ : ℝ} (h : SmallnessHyp P₀ C ε₀)
    {X Y Z : ℝ → ℝ}
    (hZ : TendstoUniformly
      (fun k ↦ dyadicInterp k (fun i ↦ (heisIter (1 / 16) k P₀ i).z)) Z atTop)
    {t₀ : ℝ} (hnc : HasLocalNonCancellation P₀ X Y t₀) :
    ¬ ContDiff ℝ 1 Z ∧
      ∃ (c : ℝ) (K : ℕ), 0 < c ∧
        ∀ k ≥ K, c * (k : ℝ) ≤ |scaledCentralDiff (1 / 16) P₀ k (dyadicAddress t₀ k)| := by
  obtain ⟨_, c₀, hc₀, K₀, hsum⟩ := hnc
  let e₀ : ℝ := |scaledCentralDiff (1 / 16) P₀ 0 (dyadicAddress t₀ 0)|
  let c : ℝ := c₀ / 2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (e₀ / c)
  let K : ℕ := max K₀ K₁
  have hlin : ∀ k ≥ K, c * (k : ℝ) ≤ |scaledCentralDiff (1 / 16) P₀ k (dyadicAddress t₀ k)| := by
    intro k hk
    have hk₀ : K₀ ≤ k := le_trans (le_max_left _ _) hk
    have hk₁ : K₁ ≤ k := le_trans (le_max_right _ _) hk
    have hrec := scaledCentralDiff_dyadicAddress_eq P₀ t₀ k
    have htri := abs_sub_abs_le_abs_sub
      (∑ j ∈ Finset.range k, reconSign t₀ (j + 1) * pairDetail (1 / 16) P₀ j (dyadicAddress t₀ j))
      (-scaledCentralDiff (1 / 16) P₀ 0 (dyadicAddress t₀ 0))
    rw [abs_neg, sub_neg_eq_add, add_comm, ← hrec] at htri
    have hs := hsum k hk₀
    have hk_gt : e₀ / c < (k : ℝ) := lt_of_lt_of_le hK₁ (by exact_mod_cast hk₁)
    rw [div_lt_iff₀ hc] at hk_gt
    dsimp [e₀, c] at hk_gt ⊢
    linarith
  refine ⟨fun hC1 ↦ ?_, c, K, hc, hlin⟩
  obtain ⟨Z_lim, _, _, _, _, _, hZ_lim, hZ_node⟩ := central_uniform_convergence h
  have hZ_eq : ∀ t : ℝ, Z t = Z_lim t := fun t ↦
    tendsto_nhds_unique (hZ.tendsto_at t) (hZ_lim.tendsto_at t)
  have hdiff : Differentiable ℝ Z := hC1.differentiable (by norm_num)
  have hcont_deriv : Continuous (deriv Z) := hC1.continuous_deriv_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_deriv.continuousOn : ContinuousOn (deriv Z) (Set.Icc (t₀ - 1) (t₀ + 1)))
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right _ _
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (M₀ / c)
  let k : ℕ := max K K₂
  have hkK : K ≤ k := le_max_left _ _
  have hk₂ : K₂ ≤ k := le_max_right _ _
  let ik : ℤ := dyadicAddress t₀ k
  let a : ℝ := (ik : ℝ) * (2 : ℝ)⁻¹ ^ k
  let b : ℝ := ((ik + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hcancel : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  have hba : b - a = (2 : ℝ)⁻¹ ^ k := by
    dsimp [a, b]; push_cast; ring
  have hab : a < b := by linarith
  have ha_le : a ≤ t₀ := by
    have hfl : (ik : ℝ) ≤ t₀ * (2 : ℝ) ^ k := Int.floor_le _
    have hmul := mul_le_mul_of_nonneg_right hfl hinv_pos.le
    rw [mul_assoc, hcancel, mul_one] at hmul
    exact hmul
  have ht₀_lt_b : t₀ < b := by
    have hfl : t₀ * (2 : ℝ) ^ k < ((ik + 1 : ℤ) : ℝ) := by
      dsimp [ik, dyadicAddress]; push_cast; exact Int.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hfl hinv_pos
    rw [mul_assoc, hcancel, mul_one] at hmul
    exact hmul
  have hinv_le_one : (2 : ℝ)⁻¹ ^ k ≤ 1 :=
    pow_le_one₀ (by positivity) (by norm_num)
  have ha_ge : t₀ - 1 ≤ a := by linarith
  have hb_le : b ≤ t₀ + 1 := by linarith
  have ha_mem : a ∈ Set.Icc (t₀ - 1) (t₀ + 1) := ⟨ha_ge, by linarith⟩
  have hb_mem : b ∈ Set.Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, hb_le⟩
  have hmvt : ‖Z b - Z a‖ ≤ M₀ * ‖b - a‖ :=
    (convex_Icc (t₀ - 1) (t₀ + 1)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hdiff x)
      (fun x hx ↦ le_trans (hM x hx) (le_max_left _ _)) ha_mem hb_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hmvt
  have hZa : Z a = (heisIter (1 / 16) k P₀ ik).z := by
    rw [hZ_eq]; exact hZ_node k ik
  have hZb : Z b = (heisIter (1 / 16) k P₀ (ik + 1)).z := by
    rw [hZ_eq]; exact hZ_node k (ik + 1)
  have hslope_eq : (Z b - Z a) / (b - a) = scaledCentralDiff (1 / 16) P₀ k ik := by
    rw [hZa, hZb, hba, inv_pow, div_inv_eq_mul, mul_comm]
    simp only [scaledCentralDiff_def, centralDiff_def, fwdDiff_apply]
  have hlow := hlin k hkK
  have hM_lt : M₀ < c * (k : ℝ) := by
    have hk_gt : M₀ / c < (k : ℝ) := lt_of_lt_of_le hK₂ (by exact_mod_cast hk₂)
    rw [div_lt_iff₀ hc] at hk_gt
    linarith
  have habs_slope : |scaledCentralDiff (1 / 16) P₀ k ik| ≤ M₀ := by
    rw [← hslope_eq, abs_div, abs_of_pos (sub_pos.mpr hab)]
    exact (div_le_iff₀ (sub_pos.mpr hab)).mpr hmvt
  linarith

/-- **Remark (`rem:generic`, Exceptional set: collinear horizontal control points).**
If all horizontal control points lie on a common line through the origin—equivalently,
all `2 × 2` horizontal determinants `x_i^0 y_j^0 - y_i^0 x_j^0` vanish—then collinearity
is preserved at every subdivision level `k`, the Heisenberg correction `R_i^k` vanishes
identically, the central coordinate reduces to the Euclidean four-point subdivision
scheme `((fourPointOp ω)^[k] (fun j ↦ (P₀ j).z))`, and the limiting forcing `f` vanishes
identically (so `HasLocalNonCancellation` cannot hold at any point `t₀`). -/
theorem collinear_horizontal_degenerate
    (ω : ℝ) (P₀ : ℤ → ExpHeis3)
    (hcol : ∀ i j : ℤ, (P₀ i).x * (P₀ j).y - (P₀ i).y * (P₀ j).x = 0) :
    (∀ (k : ℕ) (i j : ℤ),
      (heisIter ω k P₀ i).x * (heisIter ω k P₀ j).y -
        (heisIter ω k P₀ i).y * (heisIter ω k P₀ j).x = 0) ∧
    (∀ (k : ℕ) (i : ℤ), heisCorrection ω (heisIter ω k P₀) i = 0) ∧
    (∀ (k : ℕ) (i : ℤ),
      (heisIter ω k P₀ i).z = ((fourPointOp ω)^[k] (fun j ↦ (P₀ j).z)) i) := by
  have hcol_iter : ∀ (k : ℕ) (i j : ℤ),
      (heisIter ω k P₀ i).x * (heisIter ω k P₀ j).y -
        (heisIter ω k P₀ i).y * (heisIter ω k P₀ j).x = 0 := by
    intro k
    induction k with
    | zero => simp only [heisIter_zero]; exact hcol
    | succ k ih =>
      have hstep : heisIter ω (k + 1) P₀ = heisSubdivOp ω (heisIter ω k P₀) :=
        heisIter_succ ω k P₀
      have hstep_x : ∀ m : ℤ,
          (heisIter ω (k + 1) P₀ m).x = fourPointOp ω (fun r ↦ (heisIter ω k P₀ r).x) m := by
        intro m; rw [hstep, heisSubdivOp_x]
      have hstep_y : ∀ m : ℤ,
          (heisIter ω (k + 1) P₀ m).y = fourPointOp ω (fun r ↦ (heisIter ω k P₀ r).y) m := by
        intro m; rw [hstep, heisSubdivOp_y]
      have hhalf : ∀ (r : ℤ) (j : ℤ),
          (heisIter ω k P₀ r).x * (heisIter ω (k + 1) P₀ j).y -
            (heisIter ω k P₀ r).y * (heisIter ω (k + 1) P₀ j).x = 0 := by
        intro r j
        rw [hstep_x, hstep_y]
        rcases Int.even_or_odd' j with ⟨s, rfl | rfl⟩
        · simp only [fourPointOp_even]
          exact ih r s
        · simp only [fourPointOp_odd]
          have h1 := ih r (s - 1)
          have h2 := ih r s
          have h3 := ih r (s + 1)
          have h4 := ih r (s + 2)
          linear_combination (-ω) * h1 + (1 / 2 + ω) * h2 + (1 / 2 + ω) * h3 + (-ω) * h4
      intro i j
      rw [hstep_x i, hstep_y i]
      rcases Int.even_or_odd' i with ⟨r, rfl | rfl⟩
      · simp only [fourPointOp_even]
        exact hhalf r j
      · simp only [fourPointOp_odd]
        have h1 := hhalf (r - 1) j
        have h2 := hhalf r j
        have h3 := hhalf (r + 1) j
        have h4 := hhalf (r + 2) j
        linear_combination (-ω) * h1 + (1 / 2 + ω) * h2 + (1 / 2 + ω) * h3 + (-ω) * h4
  have hR_zero : ∀ (k : ℕ) (i : ℤ), heisCorrection ω (heisIter ω k P₀) i = 0 := by
    intro k i
    rw [heisCorrection_eq_sympArea]
    have h1 := hcol_iter k i (i - 1)
    have h2 := hcol_iter k i (i + 1)
    have h3 := hcol_iter k i (i + 2)
    linear_combination (-(ω / 2)) * h1 + ((1 / 2 + ω) / 2) * h2 + (-(ω / 2)) * h3
  have hz_eucl : ∀ (k : ℕ) (i : ℤ),
      (heisIter ω k P₀ i).z = ((fourPointOp ω)^[k] (fun j ↦ (P₀ j).z)) i := by
    intro k
    induction k with
    | zero => intro i; simp [heisIter_zero]
    | succ k ih =>
      intro i
      have hstep : heisIter ω (k + 1) P₀ = heisSubdivOp ω (heisIter ω k P₀) :=
        heisIter_succ ω k P₀
      have hfp : ((fourPointOp ω)^[k + 1] (fun j ↦ (P₀ j).z)) i =
          fourPointOp ω ((fourPointOp ω)^[k] (fun j ↦ (P₀ j).z)) i :=
        congr_fun (Function.iterate_succ_apply' (fourPointOp ω) k (fun j ↦ (P₀ j).z)) i
      rw [hstep, hfp]
      rcases Int.even_or_odd' i with ⟨r, rfl | rfl⟩
      · simp only [heisSubdivOp_z_even, fourPointOp_even]
        exact ih r
      · simp only [heisSubdivOp_z_odd, fourPointOp_odd, hR_zero k r]
        have h1 := ih (r - 1)
        have h2 := ih r
        have h3 := ih (r + 1)
        have h4 := ih (r + 2)
        linear_combination (-ω) * h1 + (1 / 2 + ω) * h2 + (1 / 2 + ω) * h3 + (-ω) * h4
  exact ⟨hcol_iter, hR_zero, hz_eucl⟩

end

end Papers.arxiv_2607_05446

