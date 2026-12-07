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

public import Papers.arxiv_2607_05446.CentralZygmundNonC1

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical Examples and Constructive Non-Vacuity Witnesses (Section 6)

This module formalizes the two benchmark control polygons of Section 6
of Ugail and Carriazo (`arXiv:2607.05446v1`) at $\omega = 1/16$, together with a constructive
intended-domain witness demonstrating joint consistency of `SmallnessHyp`,
`HasLocalNonCancellation`, and `¬ ContDiff ℝ 1 Z`:

* `Papers.arxiv_2607_05446.lShapedPolygon`, `lShaped_euclidean_z_zero`, `lShaped_level1_z3`:
  Example 1 (Figure 1), the L-shaped control polygon
  `{(0,0,0), (1,0,0), (1,1,0), (2,1,0), (2,2,0)}` (with one-sided endpoint clamping), showing
  that the Euclidean four-point scheme keeps $z^k_i \equiv 0$ identically whereas the Heisenberg
  scheme lifts the central coordinate to $z^1_3 = 1/4 \neq 0$ at refinement level $k = 1$.
* `Papers.arxiv_2607_05446.orderPolygonA`, `orderPolygonB`, `order_sensitivity_level1`:
  Example 2 (Figure 2), comparing traversal orders $\mathcal{A}$ and $\mathcal{B}$,
  yielding $z_{\mathcal{A},3}^1 = 1/5 > 0$ vs. $z_{\mathcal{B},3}^1 = -5/16 < 0$.
* `Papers.arxiv_2607_05446.witnessPolygon_nonC1_witness`: constructive intended-domain
  witness satisfying `SmallnessHyp`, `HasLocalNonCancellation` at $t_0 = 1/7$, and
  `¬ ContDiff ℝ 1 Z`.
-/

public section

namespace Papers.arxiv_2607_05446

open Filter Topology

noncomputable section

/-! ### Section 6.1: Example 1 — Central-coordinate lifting (Figure 1) -/

/-- Clamped bi-infinite extension of the L-shaped control polygon of Section 6.1:
`(0,0,0), (1,0,0), (1,1,0), (2,1,0), (2,2,0)`. -/
def lShapedPolygon (i : ℤ) : ExpHeis3 :=
  if i ≤ 0 then ⟨0, 0, 0⟩
  else if i = 1 then ⟨1, 0, 0⟩
  else if i = 2 then ⟨1, 1, 0⟩
  else if i = 3 then ⟨2, 1, 0⟩
  else ⟨2, 2, 0⟩

/-- Under Euclidean componentwise four-point subdivision, the L-shaped polygon remains in the
plane $z = 0$ at every refinement level $k$ and every index $i$. -/
theorem lShaped_euclidean_z_zero (k : ℕ) (i : ℤ) :
    ((fourPointOp (1 / 16))^[k] (fun j ↦ (lShapedPolygon j).z)) i = 0 := by
  have hz0 : (fun j ↦ (lShapedPolygon j).z) = 0 := by
    ext j
    simp only [lShapedPolygon, Pi.zero_apply]
    split_ifs <;> rfl
  rw [hz0]
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases Int.even_or_odd' i with ⟨r, rfl | rfl⟩
    · simp only [fourPointOp_even, ih r]
    · simp only [fourPointOp_odd, ih (r - 1), ih r, ih (r + 1), ih (r + 2)]
      ring

/-- Under Heisenberg subdivision with $\omega = 1/16$, the L-shaped polygon lifts out of the
horizontal plane at level $k = 1$: $z_3^1 = 1/4 \neq 0$. -/
theorem lShaped_level1_z3 :
    (heisIter (1 / 16) 1 lShapedPolygon 3).z = 1 / 4 ∧
      (heisIter (1 / 16) 1 lShapedPolygon 3).z ≠ 0 := by
  have h1 : (heisIter (1 / 16) 1 lShapedPolygon 3).z = 1 / 4 := by
    have hidx : (3 : ℤ) = 2 * 1 + 1 := by ring
    simp only [heisIter_one, hidx, odd_point_z_one_sixteenth]
    simp only [lShapedPolygon]
    norm_num
  exact ⟨h1, by rw [h1]; norm_num⟩

/-! ### Section 6.2: Example 2 — Traversal-order sensitivity (Figure 2) -/

/-- Clamped bi-infinite extension of traversal order $\mathcal{A}$ in Section 6.2:
`(0,0,0), (1,0,0), (1.5,0.8,0), (2.5,0.8,0), (3,1.6,0)`. -/
def orderPolygonA (i : ℤ) : ExpHeis3 :=
  if i ≤ 0 then ⟨0, 0, 0⟩
  else if i = 1 then ⟨1, 0, 0⟩
  else if i = 2 then ⟨3 / 2, 4 / 5, 0⟩
  else if i = 3 then ⟨5 / 2, 4 / 5, 0⟩
  else ⟨3, 8 / 5, 0⟩

/-- Clamped bi-infinite extension of traversal order $\mathcal{B}$ in Section 6.2:
`(0,0,0), (0.5,0.8,0), (1.5,0,0), (2,1.6,0), (3,0.8,0)`. -/
def orderPolygonB (i : ℤ) : ExpHeis3 :=
  if i ≤ 0 then ⟨0, 0, 0⟩
  else if i = 1 then ⟨1 / 2, 4 / 5, 0⟩
  else if i = 2 then ⟨3 / 2, 0, 0⟩
  else if i = 3 then ⟨2, 8 / 5, 0⟩
  else ⟨3, 4 / 5, 0⟩

/-- Traversal orders $\mathcal{A}$ and $\mathcal{B}$ produce central coordinates of opposite
signs and distinct magnitudes at level $k = 1$, node $2i + 1 = 3$:
$z_{\mathcal{A},3}^1 = 1/5 > 0$ whereas $z_{\mathcal{B},3}^1 = -5/16 < 0$. -/
theorem order_sensitivity_level1 :
    (heisIter (1 / 16) 1 orderPolygonA 3).z = 1 / 5 ∧
      (heisIter (1 / 16) 1 orderPolygonB 3).z = -(5 / 16) ∧
      (heisIter (1 / 16) 1 orderPolygonA 3).z ≠
        (heisIter (1 / 16) 1 orderPolygonB 3).z := by
  have hidx : (3 : ℤ) = 2 * 1 + 1 := by ring
  have hA : (heisIter (1 / 16) 1 orderPolygonA 3).z = 1 / 5 := by
    simp only [heisIter_one, hidx, odd_point_z_one_sixteenth, orderPolygonA]
    norm_num
  have hB : (heisIter (1 / 16) 1 orderPolygonB 3).z = -(5 / 16) := by
    simp only [heisIter_one, hidx, odd_point_z_one_sixteenth, orderPolygonB]
    norm_num
  exact ⟨hA, hB, by rw [hA, hB]; norm_num⟩

/-! ### Constructive Intended-Domain Non-Vacuity Witness -/

/-- Integer clamp to `[-20, 20]` used to build a bounded non-collinear initial polygon. -/
def witnessClamp (i : ℤ) : ℤ :=
  max (-20) (min 20 i)

private lemma witnessClamp_eq_self {i : ℤ} (hlo : -20 ≤ i) (hhi : i ≤ 20) :
    witnessClamp i = i := by
  dsimp [witnessClamp]
  rw [min_eq_right hhi, max_eq_right hlo]

private lemma abs_witnessClamp_le (i : ℤ) : |(witnessClamp i : ℝ)| ≤ 20 := by
  have h1 : (-20 : ℤ) ≤ witnessClamp i := le_max_left _ _
  have h2 : witnessClamp i ≤ 20 := max_le (by norm_num) (min_le_left _ _)
  rw [abs_le]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma abs_witnessClamp_diff_le (i : ℤ) :
    |(witnessClamp (i + 1) : ℝ) - (witnessClamp i : ℝ)| ≤ 1 := by
  have hlo : (-1 : ℤ) ≤ witnessClamp (i + 1) - witnessClamp i := by
    dsimp [witnessClamp]; omega
  have hhi : witnessClamp (i + 1) - witnessClamp i ≤ 1 := by
    dsimp [witnessClamp]; omega
  rw [abs_le]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- Bounded non-collinear initial polygon $P^0_i = (1, \eta \mathrm{clamp}_{[-20,20]}(i), 0)$
used as a constructive intended-domain witness. -/
def witnessPolygon (η : ℝ) (i : ℤ) : ExpHeis3 :=
  ⟨1, η * (witnessClamp i : ℝ), 0⟩

/-- `witnessPolygon η` satisfies `SmallnessHyp` with `C = 2` and `ε₀ = 1 / 100` whenever
`0 < η ≤ 1 / 1000`. -/
theorem witnessPolygon_smallnessHyp {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 1000) :
    SmallnessHyp (witnessPolygon η) 2 (1 / 100) := by
  refine ⟨by norm_num, by norm_num, fun i ↦ ?_, ?_, ?_⟩
  · rw [pointNorm_def]
    dsimp [witnessPolygon]
    rw [abs_of_pos zero_lt_one, abs_zero, add_zero, abs_mul, abs_of_pos hη0]
    have hcl := abs_witnessClamp_le i
    nlinarith
  · rw [horizDiffBound_def]
    refine ciSup_le fun i ↦ ?_
    simp only [witnessPolygon, fwdDiff_apply]
    simp only [sub_self, abs_zero, zero_add, ← mul_sub, abs_mul, abs_of_pos hη0]
    have hd := abs_witnessClamp_diff_le i
    nlinarith
  · rw [horizSecondDiffBound_def]
    refine ciSup_le fun i ↦ ?_
    simp only [witnessPolygon, sndDiff_apply]
    have hx : (1 : ℝ) - 2 * 1 + 1 = 0 := by ring
    rw [hx, abs_zero, zero_add]
    have hy : η * (witnessClamp (i - 1 + 2) : ℝ) - 2 * (η * (witnessClamp (i - 1 + 1) : ℝ)) +
        η * (witnessClamp (i - 1) : ℝ) =
        η * (((witnessClamp (i - 1 + 2) : ℝ) - (witnessClamp (i - 1 + 1) : ℝ)) -
          ((witnessClamp (i - 1 + 1) : ℝ) - (witnessClamp (i - 1) : ℝ))) := by ring
    rw [hy, abs_mul, abs_of_pos hη0]
    have htri := abs_sub ((witnessClamp (i - 1 + 2) : ℝ) - (witnessClamp (i - 1 + 1) : ℝ))
      ((witnessClamp (i - 1 + 1) : ℝ) - (witnessClamp (i - 1) : ℝ))
    have hi2 : i - 1 + 2 = (i - 1 + 1) + 1 := by ring
    rw [hi2] at htri ⊢
    have h12 := abs_witnessClamp_diff_le (i - 1 + 1)
    have h01 := abs_witnessClamp_diff_le (i - 1)
    have hsum : |((witnessClamp ((i - 1 + 1) + 1) : ℝ) - (witnessClamp (i - 1 + 1) : ℝ)) -
        ((witnessClamp (i - 1 + 1) : ℝ) - (witnessClamp (i - 1) : ℝ))| ≤ 2 := by linarith
    have hprod : η * |((witnessClamp ((i - 1 + 1) + 1) : ℝ) - (witnessClamp (i - 1 + 1) : ℝ)) -
        ((witnessClamp (i - 1 + 1) : ℝ) - (witnessClamp (i - 1) : ℝ))| ≤ η * 2 :=
      mul_le_mul_of_nonneg_left hsum hη0.le
    linarith

private def witnessCone (k : ℕ) (i : ℤ) : Prop :=
  -(16 : ℤ) * (2 : ℤ) ^ k - 3 ≤ i ∧ i ≤ (16 : ℤ) * (2 : ℤ) ^ k + 3

private lemma witnessCone_step_even {k : ℕ} {r : ℤ} (h : witnessCone (k + 1) (2 * r)) :
    witnessCone k (r - 1) ∧ witnessCone k r ∧ witnessCone k (r + 1) ∧ witnessCone k (r + 2) := by
  have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
  rcases h with ⟨hlo, hhi⟩
  rw [hpow] at hlo hhi
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma witnessCone_step_odd {k : ℕ} {r : ℤ} (h : witnessCone (k + 1) (2 * r + 1)) :
    witnessCone k (r - 1) ∧ witnessCone k r ∧ witnessCone k (r + 1) ∧ witnessCone k (r + 2) := by
  have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
  rcases h with ⟨hlo, hhi⟩
  rw [hpow] at hlo hhi
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private def strictCone (k : ℕ) (i : ℤ) : Prop :=
  -(16 : ℤ) * (2 : ℤ) ^ k ≤ i ∧ i ≤ (16 : ℤ) * (2 : ℤ) ^ k

private lemma strictCone_neighbors {k : ℕ} {i : ℤ} (h : strictCone k i) :
    witnessCone k (i - 2) ∧ witnessCone k (i - 1) ∧ witnessCone k i ∧
      witnessCone k (i + 1) ∧ witnessCone k (i + 2) := by
  rcases h with ⟨hlo, hhi⟩
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma witnessPolygon_x_all (η : ℝ) (k : ℕ) (i : ℤ) :
    (heisIter (1 / 16) k (witnessPolygon η) i).x = 1 := by
  induction k generalizing i with
  | zero => simp [heisIter_zero, witnessPolygon]
  | succ k ih =>
    rw [heisIter_succ]
    rcases Int.even_or_odd' i with ⟨r, rfl | rfl⟩
    · simp only [heisSubdivOp_even, ih r]
    · simp only [heisSubdivOp_odd, fourPointOp_odd, ih (r - 1), ih r, ih (r + 1), ih (r + 2)]
      ring

private lemma witnessPolygon_y_cone (η : ℝ) (k : ℕ) {i : ℤ} (hc : witnessCone k i) :
    (heisIter (1 / 16) k (witnessPolygon η) i).y = η * (i : ℝ) * (2 : ℝ)⁻¹ ^ k := by
  induction k generalizing i with
  | zero =>
    rcases hc with ⟨hlo, hhi⟩
    simp only [pow_zero] at hlo hhi
    simp only [heisIter_zero, pow_zero, mul_one, witnessPolygon]
    rw [witnessClamp_eq_self (by omega) (by omega)]
  | succ k ih =>
    rw [heisIter_succ]
    rcases Int.even_or_odd' i with ⟨r, rfl | rfl⟩
    · obtain ⟨_, h0, _, _⟩ := witnessCone_step_even hc
      simp only [heisSubdivOp_even, ih h0]
      rw [pow_succ']; push_cast; ring
    · obtain ⟨hm1, h0, hp1, hp2⟩ := witnessCone_step_odd hc
      simp only [heisSubdivOp_odd, fourPointOp_odd, ih hm1, ih h0, ih hp1, ih hp2]
      rw [pow_succ']; push_cast; ring

private lemma witnessPolygon_scaledCorrection_cone (η : ℝ) (k : ℕ) {i : ℤ}
    (hm1 : witnessCone k (i - 1)) (h0 : witnessCone k i)
    (hp1 : witnessCone k (i + 1)) (hp2 : witnessCone k (i + 2)) :
    scaledCorrection (1 / 16) (witnessPolygon η) k i = (1 / 4) * η := by
  have hx0 := witnessPolygon_x_all η k i
  have hxm1 := witnessPolygon_x_all η k (i - 1)
  have hxp1 := witnessPolygon_x_all η k (i + 1)
  have hxp2 := witnessPolygon_x_all η k (i + 2)
  have hy0 := witnessPolygon_y_cone η k h0
  have hym1 := witnessPolygon_y_cone η k hm1
  have hyp1 := witnessPolygon_y_cone η k hp1
  have hyp2 := witnessPolygon_y_cone η k hp2
  rw [scaledCorrection_def, heisCorrection_eq_sympArea, hx0, hxm1, hxp1, hxp2,
    hy0, hym1, hyp1, hyp2]
  push_cast
  have hcancel : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  calc
    (2 : ℝ) ^ k *
        (-((1 / 16 : ℝ) / 2) * (1 * (η * ((i : ℝ) - 1) * (2 : ℝ)⁻¹ ^ k) -
            η * (i : ℝ) * (2 : ℝ)⁻¹ ^ k * 1) +
          (1 / 2) * (1 / 2 + 1 / 16) * (1 * (η * ((i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) -
            η * (i : ℝ) * (2 : ℝ)⁻¹ ^ k * 1) -
          ((1 / 16 : ℝ) / 2) * (1 * (η * ((i : ℝ) + 2) * (2 : ℝ)⁻¹ ^ k) -
            η * (i : ℝ) * (2 : ℝ)⁻¹ ^ k * 1))
      = ((1 / 4 : ℝ) * η) * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k)) := by ring
    _ = (1 / 4) * η := by rw [hcancel, mul_one]

private lemma witnessPolygon_scaledCorrection_strictCone (η : ℝ) (k : ℕ) {i : ℤ}
    (hc : strictCone k i) :
    scaledCorrection (1 / 16) (witnessPolygon η) k i = (1 / 4) * η := by
  obtain ⟨_, hm1, h0, hp1, hp2⟩ := strictCone_neighbors hc
  exact witnessPolygon_scaledCorrection_cone η k hm1 h0 hp1 hp2

/-- Ideal periodic $z$-grid induced by constant scaled correction `c` inside `witnessCone`. -/
private def witnessGridZ (c : ℝ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | k + 1, n =>
    if Even n then witnessGridZ c k (n / 2)
    else fourPointOp (1 / 16) (witnessGridZ c k) (2 * ((n - 1) / 2) + 1) + c * (2 : ℝ)⁻¹ ^ k

private lemma witnessGridZ_two_mul (c : ℝ) (k : ℕ) (r : ℤ) :
    witnessGridZ c (k + 1) (2 * r) = witnessGridZ c k r := by
  have hev : Even (2 * r) := even_two_mul r
  simp only [witnessGridZ, hev, ↓reduceIte]
  congr 1; omega

private lemma witnessGridZ_two_mul_add_one (c : ℝ) (k : ℕ) (r : ℤ) :
    witnessGridZ c (k + 1) (2 * r + 1) =
      fourPointOp (1 / 16) (witnessGridZ c k) (2 * r + 1) + c * (2 : ℝ)⁻¹ ^ k := by
  have hodd : ¬ Even (2 * r + 1) := by rw [Int.not_even_iff_odd]; exact odd_two_mul_add_one r
  have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
  simp only [witnessGridZ, hodd, ↓reduceIte, hdiv]

private lemma witnessPolygon_z_cone (η : ℝ) (k : ℕ) {i : ℤ} (hc : witnessCone k i) :
    (heisIter (1 / 16) k (witnessPolygon η) i).z = witnessGridZ ((1 / 4) * η) k i := by
  induction k generalizing i with
  | zero => simp [heisIter_zero, witnessPolygon, witnessGridZ]
  | succ k ih =>
    rw [heisIter_succ]
    rcases Int.even_or_odd' i with ⟨r, rfl | rfl⟩
    · obtain ⟨_, h0, _, _⟩ := witnessCone_step_even hc
      rw [heisSubdivOp_z_even, witnessGridZ_two_mul, ih h0]
    · obtain ⟨hm1, h0, hp1, hp2⟩ := witnessCone_step_odd hc
      rw [heisSubdivOp_z_odd, witnessGridZ_two_mul_add_one, fourPointOp_odd, fourPointOp_odd,
        ih hm1, ih h0, ih hp1, ih hp2]
      have hsc : heisCorrection (1 / 16) (heisIter (1 / 16) k (witnessPolygon η)) r =
          ((1 / 4) * η) * (2 : ℝ)⁻¹ ^ k := by
        have h1 := witnessPolygon_scaledCorrection_cone η k hm1 h0 hp1 hp2
        rw [scaledCorrection_def] at h1
        calc
          heisCorrection (1 / 16) (heisIter (1 / 16) k (witnessPolygon η)) r
            = ((2 : ℝ) ^ k * heisCorrection (1 / 16) (heisIter (1 / 16) k (witnessPolygon η)) r) *
                (2 : ℝ)⁻¹ ^ k := by
              rw [mul_comm ((2 : ℝ) ^ k), mul_assoc, ← mul_pow,
                mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
          _ = ((1 / 4) * η) * (2 : ℝ)⁻¹ ^ k := by rw [h1]
      rw [hsc]

private lemma dyadicAddress_one_seventh (k : ℕ) :
    dyadicAddress (1 / 7) k = ((2 : ℤ) ^ k) / 7 := by
  rw [dyadicAddress_def, Int.floor_eq_iff]
  have h1 : 7 * (((2 : ℤ) ^ k) / 7) ≤ (2 : ℤ) ^ k := by omega
  have h2 : (2 : ℤ) ^ k < 7 * (((2 : ℤ) ^ k) / 7 + 1) := by omega
  have h1' : (7 : ℝ) * ((((2 : ℤ) ^ k) / 7 : ℤ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h1
  have h2' : (2 : ℝ) ^ k < (7 : ℝ) * (((((2 : ℤ) ^ k) / 7 : ℤ) : ℝ) + 1) := by exact_mod_cast h2
  constructor <;> linarith

private lemma two_pow_mod_seven (m : ℕ) :
    (2 : ℤ) ^ (3 * m) % 7 = 1 ∧
      (2 : ℤ) ^ (3 * m + 1) % 7 = 2 ∧
      (2 : ℤ) ^ (3 * m + 2) % 7 = 4 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e0 : (2 : ℤ) ^ (3 * (m + 1)) = 8 * (2 : ℤ) ^ (3 * m) := by ring
    have e1 : (2 : ℤ) ^ (3 * (m + 1) + 1) = 8 * (2 : ℤ) ^ (3 * m + 1) := by ring
    have e2 : (2 : ℤ) ^ (3 * (m + 1) + 2) = 8 * (2 : ℤ) ^ (3 * m + 2) := by ring
    refine ⟨?_, ?_, ?_⟩ <;> omega

private lemma dyadicAddress_one_seventh_cycle (m : ℕ) :
    dyadicAddress (1 / 7) (3 * m + 1) = 2 * dyadicAddress (1 / 7) (3 * m) ∧
      dyadicAddress (1 / 7) (3 * m + 2) = 2 * dyadicAddress (1 / 7) (3 * m + 1) ∧
      dyadicAddress (1 / 7) (3 * m + 3) = 2 * dyadicAddress (1 / 7) (3 * m + 2) + 1 := by
  obtain ⟨h0, h1, h2⟩ := two_pow_mod_seven m
  simp only [dyadicAddress_one_seventh]
  have e1 : (2 : ℤ) ^ (3 * m + 1) = 2 * (2 : ℤ) ^ (3 * m) := by ring
  have e2 : (2 : ℤ) ^ (3 * m + 2) = 2 * (2 : ℤ) ^ (3 * m + 1) := by ring
  have e3 : (2 : ℤ) ^ (3 * m + 3) = 2 * (2 : ℤ) ^ (3 * m + 2) := by ring
  refine ⟨?_, ?_, ?_⟩ <;> omega

private lemma reconSign_one_seventh_cycle (m : ℕ) :
    reconSign (1 / 7) (3 * m + 1) = 1 ∧
      reconSign (1 / 7) (3 * m + 2) = 1 ∧
      reconSign (1 / 7) (3 * m + 3) = -1 := by
  obtain ⟨h1, h2, h3⟩ := dyadicAddress_one_seventh_cycle m
  refine ⟨?_, ?_, ?_⟩
  · have hev : Even (dyadicAddress (1 / 7) (3 * m + 1)) := by rw [h1]; exact even_two_mul _
    simp only [reconSign_def, hev, ↓reduceIte]
  · have hev : Even (dyadicAddress (1 / 7) (3 * m + 2)) := by rw [h2]; exact even_two_mul _
    simp only [reconSign_def, hev, ↓reduceIte]
  · have hodd : ¬ Even (dyadicAddress (1 / 7) (3 * m + 3)) := by
      rw [h3, Int.not_even_iff_odd]; exact odd_two_mul_add_one _
    simp only [reconSign_def, hodd, ↓reduceIte]

/-- Scaled second difference of the ideal periodic $z$-grid at level `k`, index `n`. -/
private def gridSD (c : ℝ) (k : ℕ) (n : ℤ) : ℝ :=
  (2 : ℝ) ^ k * (witnessGridZ c k (n + 2) - 2 * witnessGridZ c k (n + 1) + witnessGridZ c k n)

private lemma gridSD_two_mul (c : ℝ) (k : ℕ) (r : ℤ) :
    gridSD c (k + 1) (2 * r) = (1 / 4) * gridSD c k (r - 1) + (1 / 4) * gridSD c k r - 4 * c := by
  have h1 : 2 * r + 2 = 2 * (r + 1) := by ring
  simp only [gridSD, h1, witnessGridZ_two_mul, witnessGridZ_two_mul_add_one, fourPointOp_odd]
  have hcancel1 : r - 1 + 2 = r + 1 := by ring
  have hcancel2 : r - 1 + 1 = r := by ring
  rw [hcancel1, hcancel2, pow_succ']
  have h2k : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  calc
    2 * (2 : ℝ) ^ k *
        (witnessGridZ c k (r + 1) -
          2 * (-(1 / 16 : ℝ) * witnessGridZ c k (r - 1) +
              (1 / 2 + 1 / 16) * witnessGridZ c k r +
              (1 / 2 + 1 / 16) * witnessGridZ c k (r + 1) -
              (1 / 16) * witnessGridZ c k (r + 2) + c * (2 : ℝ)⁻¹ ^ k) +
          witnessGridZ c k r)
      = (1 / 4) * ((2 : ℝ) ^ k * (witnessGridZ c k (r + 1) - 2 * witnessGridZ c k r +
            witnessGridZ c k (r - 1))) +
          (1 / 4) * ((2 : ℝ) ^ k * (witnessGridZ c k (r + 2) - 2 * witnessGridZ c k (r + 1) +
            witnessGridZ c k r)) -
          4 * c * ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) := by ring
    _ = (1 / 4) * ((2 : ℝ) ^ k * (witnessGridZ c k (r + 1) - 2 * witnessGridZ c k r +
            witnessGridZ c k (r - 1))) +
          (1 / 4) * ((2 : ℝ) ^ k * (witnessGridZ c k (r + 2) - 2 * witnessGridZ c k (r + 1) +
            witnessGridZ c k r)) - 4 * c := by rw [h2k, mul_one]

private lemma gridSD_two_mul_add_one (c : ℝ) (k : ℕ) (r : ℤ) :
    gridSD c (k + 1) (2 * r + 1) =
      -(1 / 8) * gridSD c k (r - 1) + (3 / 4) * gridSD c k r -
        (1 / 8) * gridSD c k (r + 1) + 4 * c := by
  have h1 : 2 * r + 1 + 2 = 2 * (r + 1) + 1 := by ring
  have h2 : 2 * r + 1 + 1 = 2 * (r + 1) := by ring
  simp only [gridSD, h1, h2, witnessGridZ_two_mul, witnessGridZ_two_mul_add_one, fourPointOp_odd]
  have hc1 : r + 1 - 1 = r := by ring
  have hc2 : r + 1 + 1 = r + 2 := by ring
  have hc3 : r + 1 + 2 = r + 3 := by ring
  have hc4 : r - 1 + 2 = r + 1 := by ring
  have hc5 : r - 1 + 1 = r := by ring
  rw [hc1, hc2, hc3, hc4, hc5, pow_succ']
  have h2k : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  calc
    2 * (2 : ℝ) ^ k *
        ((-(1 / 16 : ℝ) * witnessGridZ c k r +
            (1 / 2 + 1 / 16) * witnessGridZ c k (r + 1) +
            (1 / 2 + 1 / 16) * witnessGridZ c k (r + 2) -
            (1 / 16) * witnessGridZ c k (r + 3) + c * (2 : ℝ)⁻¹ ^ k) -
          2 * witnessGridZ c k (r + 1) +
          (-(1 / 16) * witnessGridZ c k (r - 1) +
            (1 / 2 + 1 / 16) * witnessGridZ c k r +
            (1 / 2 + 1 / 16) * witnessGridZ c k (r + 1) -
            (1 / 16) * witnessGridZ c k (r + 2) + c * (2 : ℝ)⁻¹ ^ k))
      = -(1 / 8) * ((2 : ℝ) ^ k * (witnessGridZ c k (r + 1) - 2 * witnessGridZ c k r +
            witnessGridZ c k (r - 1))) +
          (3 / 4) * ((2 : ℝ) ^ k * (witnessGridZ c k (r + 2) - 2 * witnessGridZ c k (r + 1) +
            witnessGridZ c k r)) -
          (1 / 8) * ((2 : ℝ) ^ k * (witnessGridZ c k (r + 3) - 2 * witnessGridZ c k (r + 2) +
            witnessGridZ c k (r + 1))) +
          4 * c * ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) := by ring
    _ = -(1 / 8) * ((2 : ℝ) ^ k * (witnessGridZ c k (r + 1) - 2 * witnessGridZ c k r +
            witnessGridZ c k (r - 1))) +
          (3 / 4) * ((2 : ℝ) ^ k * (witnessGridZ c k (r + 2) - 2 * witnessGridZ c k (r + 1) +
            witnessGridZ c k r)) -
          (1 / 8) * ((2 : ℝ) ^ k * (witnessGridZ c k (r + 3) - 2 * witnessGridZ c k (r + 2) +
            witnessGridZ c k (r + 1))) + 4 * c := by rw [h2k, mul_one]

private def stepEven (c : ℝ) (v : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (a, b, d, e) := v
  ((1 / 4) * a + (1 / 4) * b - 4 * c,
   -(1 / 8) * a + (3 / 4) * b - (1 / 8) * d + 4 * c,
   (1 / 4) * b + (1 / 4) * d - 4 * c,
   -(1 / 8) * b + (3 / 4) * d - (1 / 8) * e + 4 * c)

private def stepOdd (c : ℝ) (v : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (a, b, d, e) := v
  (-(1 / 8) * a + (3 / 4) * b - (1 / 8) * d + 4 * c,
   (1 / 4) * b + (1 / 4) * d - 4 * c,
   -(1 / 8) * b + (3 / 4) * d - (1 / 8) * e + 4 * c,
   (1 / 4) * d + (1 / 4) * e - 4 * c)

private def stepThree (c : ℝ) (v : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  stepOdd c (stepEven c (stepEven c v))

private def stencilVec (c : ℝ) (k : ℕ) (i : ℤ) : ℝ × ℝ × ℝ × ℝ :=
  (gridSD c k (i - 2), gridSD c k (i - 1), gridSD c k i, gridSD c k (i + 1))

private lemma stencilVec_two_mul (c : ℝ) (k : ℕ) (r : ℤ) :
    stencilVec c (k + 1) (2 * r) = stepEven c (stencilVec c k r) := by
  have h1 : 2 * r - 2 = 2 * (r - 1) := by ring
  have h2 : 2 * r - 1 = 2 * (r - 1) + 1 := by ring
  simp only [stencilVec, stepEven, h1, h2, gridSD_two_mul, gridSD_two_mul_add_one]
  have hc1 : r - 1 - 1 = r - 2 := by ring
  have hc2 : r - 1 + 1 = r := by ring
  rw [hc1, hc2]

private lemma stencilVec_two_mul_add_one (c : ℝ) (k : ℕ) (r : ℤ) :
    stencilVec c (k + 1) (2 * r + 1) = stepOdd c (stencilVec c k r) := by
  have h1 : 2 * r + 1 - 2 = 2 * (r - 1) + 1 := by ring
  have h2 : 2 * r + 1 - 1 = 2 * r := by ring
  have h3 : 2 * r + 1 + 1 = 2 * (r + 1) := by ring
  simp only [stencilVec, stepOdd, h1, h2, h3, gridSD_two_mul, gridSD_two_mul_add_one]
  have hc1 : r - 1 - 1 = r - 2 := by ring
  have hc2 : r - 1 + 1 = r := by ring
  have hc3 : r + 1 - 1 = r := by ring
  rw [hc1, hc2, hc3]

private def vecDist (u v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  max (max |u.1 - v.1| |u.2.1 - v.2.1|) (max |u.2.2.1 - v.2.2.1| |u.2.2.2 - v.2.2.2|)

private lemma vecDist_stepThree (c : ℝ) (u v : ℝ × ℝ × ℝ × ℝ) :
    vecDist (stepThree c u) (stepThree c v) ≤ (1 / 2) * vecDist u v := by
  rcases u with ⟨a1, b1, d1, e1⟩
  rcases v with ⟨a2, b2, d2, e2⟩
  set D := vecDist (a1, b1, d1, e1) (a2, b2, d2, e2)
  have ha : |a1 - a2| ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : |b1 - b2| ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hd : |d1 - d2| ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have he : |e1 - e2| ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  have hD : 0 ≤ D := le_trans (abs_nonneg (a1 - a2)) ha
  dsimp [vecDist, stepThree, stepOdd, stepEven]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · have hid :
        (-(1 / 8 : ℝ) * ((1 / 4) * ((1 / 4) * a1 + (1 / 4) * b1 - 4 * c) +
            (1 / 4) * (-(1 / 8) * a1 + (3 / 4) * b1 - (1 / 8) * d1 + 4 * c) - 4 * c) +
          (3 / 4) * (-(1 / 8) * ((1 / 4) * a1 + (1 / 4) * b1 - 4 * c) +
            (3 / 4) * (-(1 / 8) * a1 + (3 / 4) * b1 - (1 / 8) * d1 + 4 * c) -
            (1 / 8) * ((1 / 4) * b1 + (1 / 4) * d1 - 4 * c) + 4 * c) -
          (1 / 8) * ((1 / 4) * (-(1 / 8) * a1 + (3 / 4) * b1 - (1 / 8) * d1 + 4 * c) +
            (1 / 4) * ((1 / 4) * b1 + (1 / 4) * d1 - 4 * c) - 4 * c) + 4 * c) -
        (-(1 / 8 : ℝ) * ((1 / 4) * ((1 / 4) * a2 + (1 / 4) * b2 - 4 * c) +
            (1 / 4) * (-(1 / 8) * a2 + (3 / 4) * b2 - (1 / 8) * d2 + 4 * c) - 4 * c) +
          (3 / 4) * (-(1 / 8) * ((1 / 4) * a2 + (1 / 4) * b2 - 4 * c) +
            (3 / 4) * (-(1 / 8) * a2 + (3 / 4) * b2 - (1 / 8) * d2 + 4 * c) -
            (1 / 8) * ((1 / 4) * b2 + (1 / 4) * d2 - 4 * c) + 4 * c) -
          (1 / 8) * ((1 / 4) * (-(1 / 8) * a2 + (3 / 4) * b2 - (1 / 8) * d2 + 4 * c) +
            (1 / 4) * ((1 / 4) * b2 + (1 / 4) * d2 - 4 * c) - 4 * c) + 4 * c) =
        -(3 / 32) * (a1 - a2) + (5 / 16) * (b1 - b2) - (3 / 32) * (d1 - d2) := by ring
    rw [hid]
    have t1 := abs_sub (-(3 / 32 : ℝ) * (a1 - a2) + (5 / 16) * (b1 - b2)) ((3 / 32) * (d1 - d2))
    have t2 := abs_add_le (-(3 / 32 : ℝ) * (a1 - a2)) ((5 / 16) * (b1 - b2))
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 32),
      abs_of_pos (by norm_num : (0 : ℝ) < 5 / 16)] at t1 t2
    linarith
  · have hid :
        ((1 / 4 : ℝ) * (-(1 / 8) * ((1 / 4) * a1 + (1 / 4) * b1 - 4 * c) +
            (3 / 4) * (-(1 / 8) * a1 + (3 / 4) * b1 - (1 / 8) * d1 + 4 * c) -
            (1 / 8) * ((1 / 4) * b1 + (1 / 4) * d1 - 4 * c) + 4 * c) +
          (1 / 4) * ((1 / 4) * (-(1 / 8) * a1 + (3 / 4) * b1 - (1 / 8) * d1 + 4 * c) +
            (1 / 4) * ((1 / 4) * b1 + (1 / 4) * d1 - 4 * c) - 4 * c) - 4 * c) -
        ((1 / 4 : ℝ) * (-(1 / 8) * ((1 / 4) * a2 + (1 / 4) * b2 - 4 * c) +
            (3 / 4) * (-(1 / 8) * a2 + (3 / 4) * b2 - (1 / 8) * d2 + 4 * c) -
            (1 / 8) * ((1 / 4) * b2 + (1 / 4) * d2 - 4 * c) + 4 * c) +
          (1 / 4) * ((1 / 4) * (-(1 / 8) * a2 + (3 / 4) * b2 - (1 / 8) * d2 + 4 * c) +
            (1 / 4) * ((1 / 4) * b2 + (1 / 4) * d2 - 4 * c) - 4 * c) - 4 * c) =
        -(5 / 128) * (a1 - a2) + (3 / 16) * (b1 - b2) - (3 / 128) * (d1 - d2) := by ring
    rw [hid]
    have t1 := abs_sub (-(5 / 128 : ℝ) * (a1 - a2) + (3 / 16) * (b1 - b2)) ((3 / 128) * (d1 - d2))
    have t2 := abs_add_le (-(5 / 128 : ℝ) * (a1 - a2)) ((3 / 16) * (b1 - b2))
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 128),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 16),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 128)] at t1 t2
    linarith
  · have hid :
        (-(1 / 8 : ℝ) * (-(1 / 8) * ((1 / 4) * a1 + (1 / 4) * b1 - 4 * c) +
            (3 / 4) * (-(1 / 8) * a1 + (3 / 4) * b1 - (1 / 8) * d1 + 4 * c) -
            (1 / 8) * ((1 / 4) * b1 + (1 / 4) * d1 - 4 * c) + 4 * c) +
          (3 / 4) * ((1 / 4) * (-(1 / 8) * a1 + (3 / 4) * b1 - (1 / 8) * d1 + 4 * c) +
            (1 / 4) * ((1 / 4) * b1 + (1 / 4) * d1 - 4 * c) - 4 * c) -
          (1 / 8) * (-(1 / 8) * (-(1 / 8) * a1 + (3 / 4) * b1 - (1 / 8) * d1 + 4 * c) +
            (3 / 4) * ((1 / 4) * b1 + (1 / 4) * d1 - 4 * c) -
            (1 / 8) * (-(1 / 8) * b1 + (3 / 4) * d1 - (1 / 8) * e1 + 4 * c) + 4 * c) + 4 * c) -
        (-(1 / 8 : ℝ) * (-(1 / 8) * ((1 / 4) * a2 + (1 / 4) * b2 - 4 * c) +
            (3 / 4) * (-(1 / 8) * a2 + (3 / 4) * b2 - (1 / 8) * d2 + 4 * c) -
            (1 / 8) * ((1 / 4) * b2 + (1 / 4) * d2 - 4 * c) + 4 * c) +
          (3 / 4) * ((1 / 4) * (-(1 / 8) * a2 + (3 / 4) * b2 - (1 / 8) * d2 + 4 * c) +
            (1 / 4) * ((1 / 4) * b2 + (1 / 4) * d2 - 4 * c) - 4 * c) -
          (1 / 8) * (-(1 / 8) * (-(1 / 8) * a2 + (3 / 4) * b2 - (1 / 8) * d2 + 4 * c) +
            (3 / 4) * ((1 / 4) * b2 + (1 / 4) * d2 - 4 * c) -
            (1 / 8) * (-(1 / 8) * b2 + (3 / 4) * d2 - (1 / 8) * e2 + 4 * c) + 4 * c) + 4 * c) =
        -(5 / 512) * (a1 - a2) + (57 / 512) * (b1 - b2) +
          (13 / 512) * (d1 - d2) - (1 / 512) * (e1 - e2) := by ring
    rw [hid]
    have t1 := abs_sub
      (-(5 / 512 : ℝ) * (a1 - a2) + (57 / 512) * (b1 - b2) + (13 / 512) * (d1 - d2))
      ((1 / 512) * (e1 - e2))
    have t2 := abs_add_le
      (-(5 / 512 : ℝ) * (a1 - a2) + (57 / 512) * (b1 - b2)) ((13 / 512) * (d1 - d2))
    have t3 := abs_add_le (-(5 / 512 : ℝ) * (a1 - a2)) ((57 / 512) * (b1 - b2))
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 512),
      abs_of_pos (by norm_num : (0 : ℝ) < 57 / 512),
      abs_of_pos (by norm_num : (0 : ℝ) < 13 / 512),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 512)] at t1 t2 t3
    linarith
  · have hid :
        ((1 / 4 : ℝ) * ((1 / 4) * (-(1 / 8) * a1 + (3 / 4) * b1 - (1 / 8) * d1 + 4 * c) +
            (1 / 4) * ((1 / 4) * b1 + (1 / 4) * d1 - 4 * c) - 4 * c) +
          (1 / 4) * (-(1 / 8) * (-(1 / 8) * a1 + (3 / 4) * b1 - (1 / 8) * d1 + 4 * c) +
            (3 / 4) * ((1 / 4) * b1 + (1 / 4) * d1 - 4 * c) -
            (1 / 8) * (-(1 / 8) * b1 + (3 / 4) * d1 - (1 / 8) * e1 + 4 * c) + 4 * c) - 4 * c) -
        ((1 / 4 : ℝ) * ((1 / 4) * (-(1 / 8) * a2 + (3 / 4) * b2 - (1 / 8) * d2 + 4 * c) +
            (1 / 4) * ((1 / 4) * b2 + (1 / 4) * d2 - 4 * c) - 4 * c) +
          (1 / 4) * (-(1 / 8) * (-(1 / 8) * a2 + (3 / 4) * b2 - (1 / 8) * d2 + 4 * c) +
            (3 / 4) * ((1 / 4) * b2 + (1 / 4) * d2 - 4 * c) -
            (1 / 8) * (-(1 / 8) * b2 + (3 / 4) * d2 - (1 / 8) * e2 + 4 * c) + 4 * c) - 4 * c) =
        -(1 / 256) * (a1 - a2) + (23 / 256) * (b1 - b2) +
          (9 / 256) * (d1 - d2) + (1 / 256) * (e1 - e2) := by ring
    rw [hid]
    have t1 := abs_add_le
      (-(1 / 256 : ℝ) * (a1 - a2) + (23 / 256) * (b1 - b2) + (9 / 256) * (d1 - d2))
      ((1 / 256) * (e1 - e2))
    have t2 := abs_add_le
      (-(1 / 256 : ℝ) * (a1 - a2) + (23 / 256) * (b1 - b2)) ((9 / 256) * (d1 - d2))
    have t3 := abs_add_le (-(1 / 256 : ℝ) * (a1 - a2)) ((23 / 256) * (b1 - b2))
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 256),
      abs_of_pos (by norm_num : (0 : ℝ) < 23 / 256),
      abs_of_pos (by norm_num : (0 : ℝ) < 9 / 256)] at t1 t2 t3
    linarith

private def remOfVec (v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 / 8) * (v.2.1 + v.2.2.1)

/-- **Constructive intended-domain non-vacuity witness**:
for $P^0 = \mathrm{witnessPolygon}(1/1000)$,
the smallness hypothesis `SmallnessHyp P₀ 2 (1 / 100)` holds, the limit curve $(X, Y, Z)$ exists
with $X, Y \in C^1(\mathbb{R})$ and $Z \in \Lambda_*(\mathbb{R})$, the local non-cancellation
condition `HasLocalNonCancellation P₀ X Y (1 / 7)` holds at $t_0 = 1/7$, and consequently
$Z \notin C^1(\mathbb{R})$ (`¬ ContDiff ℝ 1 Z`). -/
theorem witnessPolygon_nonC1_witness :
    let P₀ := witnessPolygon (1 / 1000)
    SmallnessHyp P₀ 2 (1 / 100) ∧
      ∃ (X Y Z : ℝ → ℝ),
        ContDiff ℝ 1 X ∧
        ContDiff ℝ 1 Y ∧
        Real.IsZygmund Z ∧
        TendstoUniformly (fun k ↦ dyadicInterp k (fun j ↦ (heisIter (1 / 16) k P₀ j).x)) X
          atTop ∧
        TendstoUniformly (fun k ↦ dyadicInterp k (fun j ↦ (heisIter (1 / 16) k P₀ j).y)) Y
          atTop ∧
        TendstoUniformly (fun k ↦ dyadicInterp k (fun j ↦ (heisIter (1 / 16) k P₀ j).z)) Z
          atTop ∧
        HasLocalNonCancellation P₀ X Y (1 / 7) ∧
        ¬ ContDiff ℝ 1 Z := by
  dsimp only
  set P₀ := witnessPolygon (1 / 1000)
  have hsmall : SmallnessHyp P₀ 2 (1 / 100) :=
    witnessPolygon_smallnessHyp (by norm_num) (by norm_num)
  refine ⟨hsmall, ?_⟩
  obtain ⟨X, Y, hXc1, hYc1, hX_unif, hY_unif, _, _, hF_unif, _, _, _, _⟩ :=
    scaled_correction_tendsto_uniformly (1 / 16) (by norm_num) hsmall
  obtain ⟨Z, _, _, _, _, _, _, _, _, _, hZ_unif, _, _, _, hZ_zyg, _, _⟩ :=
    central_zygmund_upper_bound hsmall
  have hcone_all : ∀ k : ℕ, strictCone k (dyadicAddress (1 / 7) k) := by
    intro k
    rw [dyadicAddress_one_seventh]
    have h1 : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
    have h2 : ((2 : ℤ) ^ k) / 7 ≤ (2 : ℤ) ^ k := by omega
    have h3 : (0 : ℤ) ≤ ((2 : ℤ) ^ k) / 7 := by omega
    exact ⟨by omega, by omega⟩
  have hF_lim : Tendsto
      (fun j : ℕ ↦ scaledCorrection (1 / 16) P₀ j (dyadicAddress (1 / 7) j))
      atTop (𝓝 (forcingLimitFn X Y (1 / 7))) := by
    have ht0 : Tendsto (fun m : ℕ ↦ (dyadicAddress (1 / 7) m : ℝ) * (2 : ℝ)⁻¹ ^ m)
        atTop (𝓝 (1 / 7)) := by
      have hlo : ∀ m : ℕ, (1 / 7 : ℝ) - (2 : ℝ)⁻¹ ^ m ≤
          (dyadicAddress (1 / 7) m : ℝ) * (2 : ℝ)⁻¹ ^ m := by
        intro m
        have hfl := Int.sub_one_lt_floor ((1 / 7 : ℝ) * (2 : ℝ) ^ m)
        have hmul := mul_le_mul_of_nonneg_right hfl.le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m)
        have hcancel : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
        rw [dyadicAddress_def]
        linarith
      have hhi : ∀ m : ℕ, (dyadicAddress (1 / 7) m : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ (1 / 7 : ℝ) := by
        intro m
        have hfl := Int.floor_le ((1 / 7 : ℝ) * (2 : ℝ) ^ m)
        have hmul := mul_le_mul_of_nonneg_right hfl (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m)
        have hcancel : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
        rw [dyadicAddress_def]
        linarith
      have hzero : Tendsto (fun m : ℕ ↦ (1 / 7 : ℝ) - (2 : ℝ)⁻¹ ^ m) atTop (𝓝 (1 / 7)) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hzero tendsto_const_nhds hlo hhi
    have hf_cont : Continuous (forcingLimitFn X Y) := by
      have hf_eq : forcingLimitFn X Y =
          fun t ↦ (1 / 4 : ℝ) * (X t * deriv Y t - Y t * deriv X t) := by
        ext t; rw [forcingLimitFn_def]
      rw [hf_eq]
      have hdX : Continuous (deriv X) := by rw [contDiff_one_iff_deriv] at hXc1; exact hXc1.2
      have hdY : Continuous (deriv Y) := by rw [contDiff_one_iff_deriv] at hYc1; exact hYc1.2
      fun_prop
    have hf_tend := (hf_cont.continuousAt.tendsto).comp ht0
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K', hK'⟩ := Metric.tendsto_atTop.mp hf_tend (ε / 2) (by positivity)
    obtain ⟨K'', hK''⟩ := hF_unif (ε / 2) (by positivity)
    refine ⟨max K' K'', fun j hj ↦ ?_⟩
    rw [Real.dist_eq]
    have h1' := hK'' j (le_trans (le_max_right _ _) hj) (dyadicAddress (1 / 7) j)
    have h2' := hK' j (le_trans (le_max_left _ _) hj)
    rw [Real.dist_eq] at h2'
    dsimp only [Function.comp_apply] at h2'
    have htri := abs_add_le
      (scaledCorrection (1 / 16) P₀ j (dyadicAddress (1 / 7) j) -
        forcingLimitFn X Y ((dyadicAddress (1 / 7) j : ℝ) * (2 : ℝ)⁻¹ ^ j))
      (forcingLimitFn X Y ((dyadicAddress (1 / 7) j : ℝ) * (2 : ℝ)⁻¹ ^ j) -
        forcingLimitFn X Y (1 / 7))
    rw [sub_add_sub_cancel] at htri
    linarith
  set c_val : ℝ := (1 / 4) * (1 / 1000)
  have hF_const : ∀ j : ℕ,
      scaledCorrection (1 / 16) P₀ j (dyadicAddress (1 / 7) j) = c_val := fun j ↦
    witnessPolygon_scaledCorrection_strictCone (1 / 1000) j (hcone_all j)
  have hF_val : forcingLimitFn X Y (1 / 7) = c_val :=
    tendsto_nhds_unique hF_lim (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun j _ ↦
      (hF_const j).symm⟩))
  have hrem_eq : ∀ j : ℕ,
      localPathRemainder P₀ j (dyadicAddress (1 / 7) j) =
        remOfVec (stencilVec c_val j (dyadicAddress (1 / 7) j)) := by
    intro j
    obtain ⟨_, hcm1, hc0, hcp1, hcp2⟩ := strictCone_neighbors (hcone_all j)
    have hzm1 : (heisIter (1 / 16) j P₀ (dyadicAddress (1 / 7) j - 1)).z =
        witnessGridZ c_val j (dyadicAddress (1 / 7) j - 1) :=
      witnessPolygon_z_cone (1 / 1000) j hcm1
    have hz0 : (heisIter (1 / 16) j P₀ (dyadicAddress (1 / 7) j)).z =
        witnessGridZ c_val j (dyadicAddress (1 / 7) j) :=
      witnessPolygon_z_cone (1 / 1000) j hc0
    have hzp1 : (heisIter (1 / 16) j P₀ (dyadicAddress (1 / 7) j + 1)).z =
        witnessGridZ c_val j (dyadicAddress (1 / 7) j + 1) :=
      witnessPolygon_z_cone (1 / 1000) j hcp1
    have hzp2 : (heisIter (1 / 16) j P₀ (dyadicAddress (1 / 7) j + 2)).z =
        witnessGridZ c_val j (dyadicAddress (1 / 7) j + 2) :=
      witnessPolygon_z_cone (1 / 1000) j hcp2
    have ha1 : dyadicAddress (1 / 7) j - 1 + 2 = dyadicAddress (1 / 7) j + 1 := by ring
    have ha2 : dyadicAddress (1 / 7) j - 1 + 1 = dyadicAddress (1 / 7) j := by ring
    have ha3 : dyadicAddress (1 / 7) j + 1 + 1 = dyadicAddress (1 / 7) j + 2 := by ring
    rw [localPathRemainder_def, scaledCentralDiff_def, scaledCentralDiff_def,
      centralDiff_def, centralDiff_def, fwdDiff_apply, fwdDiff_apply,
      ha3, ha2, hzp2, hzp1, hz0, hzm1]
    dsimp [remOfVec, stencilVec, gridSD]
    rw [ha1, ha2]
    ring
  have hst_step : ∀ m : ℕ,
      stencilVec c_val (3 * (m + 1)) (dyadicAddress (1 / 7) (3 * (m + 1))) =
        stepThree c_val (stencilVec c_val (3 * m) (dyadicAddress (1 / 7) (3 * m))) := by
    intro m
    obtain ⟨h1, h2, h3⟩ := dyadicAddress_one_seventh_cycle m
    have e3 : 3 * (m + 1) = (3 * m + 2) + 1 := by ring
    rw [e3, h3, stencilVec_two_mul_add_one, h2, stencilVec_two_mul, h1, stencilVec_two_mul]
    rfl
  let v_star : ℝ × ℝ × ℝ × ℝ :=
    ((289 / 32) * c_val, -(511 / 128) * c_val, -(221 / 512) * c_val, -(1365 / 256) * c_val)
  have hv0 : stencilVec c_val 0 (dyadicAddress (1 / 7) 0) = (0, 0, 0, 0) := by
    have hd0 : dyadicAddress (1 / 7) 0 = 0 := by rw [dyadicAddress_one_seventh]; norm_num
    rw [hd0]
    simp only [stencilVec, gridSD, witnessGridZ, pow_zero, mul_zero, sub_self, add_zero]
  have hv3 : stencilVec c_val (3 * 1) (dyadicAddress (1 / 7) (3 * 1)) =
      (11 * c_val, -3 * c_val, 0, -5 * c_val) := by
    have h1 := hst_step 0
    simp only [Nat.mul_zero, hv0] at h1
    rw [h1]
    dsimp [stepThree, stepOdd, stepEven]
    ext <;> dsimp <;> ring
  have hv6 : stencilVec c_val (3 * 2) (dyadicAddress (1 / 7) (3 * 2)) = v_star := by
    have h2 := hst_step 1
    rw [h2, hv3]
    dsimp [stepThree, stepOdd, stepEven, v_star]
    ext <;> dsimp <;> ring
  have hdist_step1 : vecDist (stepThree c_val v_star) v_star ≤ c_val := by
    have hst : stepThree c_val (11 * c_val, -3 * c_val, 0, -5 * c_val) = v_star := by
      dsimp [stepThree, stepOdd, stepEven, v_star]; ext <;> dsimp <;> ring
    have hle := vecDist_stepThree c_val
      (stepThree c_val (11 * c_val, -3 * c_val, 0, -5 * c_val))
      (11 * c_val, -3 * c_val, 0, -5 * c_val)
    rw [hst] at hle
    have hd0 : vecDist v_star (11 * c_val, -3 * c_val, 0, -5 * c_val) ≤ 2 * c_val := by
      dsimp [vecDist, v_star]
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
        (ring_nf; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < c_val)]; norm_num)
    calc
      vecDist (stepThree c_val v_star) v_star
        ≤ (1 / 2) * vecDist v_star (11 * c_val, -3 * c_val, 0, -5 * c_val) := hle
      _ ≤ (1 / 2) * (2 * c_val) := mul_le_mul_of_nonneg_left hd0 (by norm_num)
      _ = c_val := by ring
  have hv_ball : ∀ m ≥ 2,
      vecDist (stencilVec c_val (3 * m) (dyadicAddress (1 / 7) (3 * m))) v_star ≤ 2 * c_val := by
    have hgeom : ∀ n : ℕ,
        vecDist (stencilVec c_val (3 * (2 + n)) (dyadicAddress (1 / 7) (3 * (2 + n)))) v_star ≤
          2 * c_val * (1 - (1 / 2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.add_zero, hv6, pow_zero, sub_self, mul_zero]
        dsimp [vecDist]; simp
      | succ n ihn =>
        have hstep : 3 * (2 + (n + 1)) = 3 * ((2 + n) + 1) := by ring
        rw [hstep, hst_step (2 + n)]
        set u := stencilVec c_val (3 * (2 + n)) (dyadicAddress (1 / 7) (3 * (2 + n)))
        have htri : vecDist (stepThree c_val u) v_star ≤
            vecDist (stepThree c_val u) (stepThree c_val v_star) +
              vecDist (stepThree c_val v_star) v_star := by
          have t1 := abs_sub_le (stepThree c_val u).1 (stepThree c_val v_star).1 v_star.1
          have t2 := abs_sub_le (stepThree c_val u).2.1 (stepThree c_val v_star).2.1 v_star.2.1
          have t3 := abs_sub_le (stepThree c_val u).2.2.1 (stepThree c_val v_star).2.2.1
            v_star.2.2.1
          have t4 := abs_sub_le (stepThree c_val u).2.2.2 (stepThree c_val v_star).2.2.2
            v_star.2.2.2
          have l1 : |(stepThree c_val u).1 - (stepThree c_val v_star).1| ≤
              vecDist (stepThree c_val u) (stepThree c_val v_star) :=
            le_trans (le_max_left _ _) (le_max_left _ _)
          have l2 : |(stepThree c_val u).2.1 - (stepThree c_val v_star).2.1| ≤
              vecDist (stepThree c_val u) (stepThree c_val v_star) :=
            le_trans (le_max_right _ _) (le_max_left _ _)
          have l3 : |(stepThree c_val u).2.2.1 - (stepThree c_val v_star).2.2.1| ≤
              vecDist (stepThree c_val u) (stepThree c_val v_star) :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have l4 : |(stepThree c_val u).2.2.2 - (stepThree c_val v_star).2.2.2| ≤
              vecDist (stepThree c_val u) (stepThree c_val v_star) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have r1 : |(stepThree c_val v_star).1 - v_star.1| ≤
              vecDist (stepThree c_val v_star) v_star :=
            le_trans (le_max_left _ _) (le_max_left _ _)
          have r2 : |(stepThree c_val v_star).2.1 - v_star.2.1| ≤
              vecDist (stepThree c_val v_star) v_star :=
            le_trans (le_max_right _ _) (le_max_left _ _)
          have r3 : |(stepThree c_val v_star).2.2.1 - v_star.2.2.1| ≤
              vecDist (stepThree c_val v_star) v_star :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have r4 : |(stepThree c_val v_star).2.2.2 - v_star.2.2.2| ≤
              vecDist (stepThree c_val v_star) v_star :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          dsimp [vecDist] at l1 l2 l3 l4 r1 r2 r3 r4 ⊢
          refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith
        have hcontr := vecDist_stepThree c_val u v_star
        calc
          vecDist (stepThree c_val u) v_star
            ≤ vecDist (stepThree c_val u) (stepThree c_val v_star) +
                vecDist (stepThree c_val v_star) v_star := htri
          _ ≤ (1 / 2) * vecDist u v_star + c_val := add_le_add hcontr hdist_step1
          _ ≤ (1 / 2) * (2 * c_val * (1 - (1 / 2 : ℝ) ^ n)) + c_val :=
              add_le_add_left (mul_le_mul_of_nonneg_left ihn (by norm_num)) c_val
          _ = 2 * c_val * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by rw [pow_succ']; ring
    intro m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 := hgeom n
    have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith [show (0 : ℝ) < c_val by norm_num [c_val]]
  have hblock_low : ∀ m ≥ 2,
      c_val ≤
        ∑ r ∈ Finset.range 3,
          reconSign (1 / 7) (3 * m + r + 1) *
            pairDetail (1 / 16) P₀ (3 * m + r) (dyadicAddress (1 / 7) (3 * m + r)) := by
    intro m hm
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have ha0 : 3 * m + 0 = 3 * m := by ring
    obtain ⟨hs1, hs2, hs3⟩ := reconSign_one_seventh_cycle m
    obtain ⟨hd1, hd2, _⟩ := dyadicAddress_one_seventh_cycle m
    have hs1' : reconSign (1 / 7) (3 * m + 0 + 1) = 1 := by simpa [ha0] using hs1
    rw [ha0, hs1', hs2, hs3]
    have sp0 := (mean_detail_split P₀ (3 * m) (dyadicAddress (1 / 7) (3 * m))).2
    have sp1 := (mean_detail_split P₀ (3 * m + 1) (dyadicAddress (1 / 7) (3 * m + 1))).2
    have sp2 := (mean_detail_split P₀ (3 * m + 2) (dyadicAddress (1 / 7) (3 * m + 2))).2
    rw [sp0, sp1, sp2, hF_const (3 * m), hF_const (3 * m + 1), hF_const (3 * m + 2)]
    rw [← localPathRemainder_def, ← localPathRemainder_def, ← localPathRemainder_def,
      hrem_eq (3 * m), hrem_eq (3 * m + 1), hrem_eq (3 * m + 2)]
    set v := stencilVec c_val (3 * m) (dyadicAddress (1 / 7) (3 * m))
    have hv1_eq : stencilVec c_val (3 * m + 1) (dyadicAddress (1 / 7) (3 * m + 1)) =
        stepEven c_val v := by
      rw [hd1, stencilVec_two_mul]
    have hv2_eq : stencilVec c_val (3 * m + 2) (dyadicAddress (1 / 7) (3 * m + 2)) =
        stepEven c_val (stepEven c_val v) := by
      rw [hd2, stencilVec_two_mul, hv1_eq]
    rw [hv1_eq, hv2_eq]
    have hball := hv_ball m hm
    change vecDist v v_star ≤ 2 * c_val at hball
    rcases v with ⟨a, b, d, e⟩
    have ha : |a - (289 / 32) * c_val| ≤ 2 * c_val :=
      le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hball
    have hb : |b - -(511 / 128) * c_val| ≤ 2 * c_val :=
      le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hball
    have hd : |d - -(221 / 512) * c_val| ≤ 2 * c_val :=
      le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hball
    have he : |e - -(1365 / 256) * c_val| ≤ 2 * c_val :=
      le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hball
    rw [abs_le] at ha hb hd he
    dsimp [remOfVec, stepEven]
    linarith [show (0 : ℝ) < c_val by norm_num [c_val]]
  have hnc : HasLocalNonCancellation P₀ X Y (1 / 7) := by
    refine ⟨by rw [hF_val]; norm_num [c_val], ?_⟩
    obtain ⟨K₀, hK₀_nonneg, hh_bd⟩ := scaled_central_secondDiff_bounded hsmall
    let term : ℕ → ℝ := fun j ↦
      reconSign (1 / 7) (j + 1) * pairDetail (1 / 16) P₀ j (dyadicAddress (1 / 7) j)
    let M_step : ℝ := 2 * c_val + K₀ / 4
    have hM_nonneg : 0 ≤ M_step := by
      dsimp [M_step, c_val]; positivity
    have hstep_bd : ∀ j : ℕ, |term j| ≤ M_step := by
      intro j
      have hs : |reconSign (1 / 7) (j + 1)| = 1 := by
        rw [reconSign_def]; split_ifs <;> norm_num
      have hd := abs_detail_sub_two_forcing_le hh_bd j (dyadicAddress (1 / 7) j)
      rw [hF_const j] at hd
      have htri := abs_add_le
        (pairDetail (1 / 16) P₀ j (dyadicAddress (1 / 7) j) - 2 * c_val) (2 * c_val)
      rw [sub_add_cancel, abs_of_pos (by norm_num [c_val] : (0 : ℝ) < 2 * c_val)] at htri
      dsimp [term, M_step]
      rw [abs_mul, hs, one_mul]
      linarith
    have hblock_sum : ∀ a b : ℕ,
        ∑ j ∈ Finset.Ico (3 * a) (3 * b), term j =
          ∑ m ∈ Finset.Ico a b, ∑ r ∈ Finset.range 3, term (3 * m + r) := by
      intro a b
      induction b with
      | zero => simp
      | succ b ih =>
        by_cases hab : a ≤ b
        · have h3ab : 3 * a ≤ 3 * b := by omega
          have heq : 3 * (b + 1) = 3 * b + 3 := by ring
          rw [heq, Finset.sum_Ico_succ_top (by omega : 3 * a ≤ 3 * b + 2),
            Finset.sum_Ico_succ_top (by omega : 3 * a ≤ 3 * b + 1),
            Finset.sum_Ico_succ_top h3ab, ih, Finset.sum_Ico_succ_top hab,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          have h0 : 3 * b + 0 = 3 * b := by ring
          rw [h0]
          ring
        · have h1 : Finset.Ico (3 * a) (3 * (b + 1)) = ∅ :=
            Finset.Ico_eq_empty_of_le (by omega)
          have h2 : Finset.Ico a (b + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
          simp [h1, h2]
    let B₀ : ℝ := |∑ j ∈ Finset.range 6, term j| + 2 * M_step
    have hB₀_nonneg : 0 ≤ B₀ := by dsimp [B₀]; positivity
    refine ⟨c_val / 4, by norm_num [c_val], Nat.ceil (12 * (B₀ + 3 * c_val) / c_val) + 6, ?_⟩
    intro k hk
    have hk6 : 6 ≤ k := by omega
    set q : ℕ := k / 3
    have hq2 : 2 ≤ q := by omega
    have h3q_le : 3 * q ≤ k := Nat.mul_div_le k 3
    have hk_le_3q : k ≤ 3 * q + 2 := by omega
    have hsplit_all : ∑ j ∈ Finset.range k, term j =
        (∑ j ∈ Finset.range 6, term j) +
          (∑ m ∈ Finset.Ico 2 q, ∑ r ∈ Finset.range 3, term (3 * m + r)) +
          (∑ j ∈ Finset.Ico (3 * q) k, term j) := by
      rw [← Finset.sum_range_add_sum_Ico term h3q_le,
        ← Finset.sum_range_add_sum_Ico term (by omega : 6 ≤ 3 * q)]
      have h6 : (6 : ℕ) = 3 * 2 := rfl
      rw [h6, hblock_sum 2 q]
    have hmid : ((q : ℝ) - 2) * c_val ≤
        ∑ m ∈ Finset.Ico 2 q, ∑ r ∈ Finset.range 3, term (3 * m + r) := by
      have hle := Finset.sum_le_sum (s := Finset.Ico 2 q) fun m hm ↦
        hblock_low m (Finset.mem_Ico.mp hm).1
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hq2] at hle
      exact hle
    have htail : |∑ j ∈ Finset.Ico (3 * q) k, term j| ≤ 2 * M_step := by
      calc
        |∑ j ∈ Finset.Ico (3 * q) k, term j|
          ≤ ∑ j ∈ Finset.Ico (3 * q) k, |term j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Ico (3 * q) k, M_step :=
            Finset.sum_le_sum fun j _ ↦ hstep_bd j
        _ = ((k - 3 * q : ℕ) : ℝ) * M_step := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ 2 * M_step := by
            have hksub : ((k - 3 * q : ℕ) : ℝ) ≤ 2 := by
              exact_mod_cast (show k - 3 * q ≤ 2 by omega)
            exact mul_le_mul_of_nonneg_right hksub hM_nonneg
    have hhead : -|∑ j ∈ Finset.range 6, term j| ≤ ∑ j ∈ Finset.range 6, term j :=
      neg_abs_le _
    have htail_low : -(2 * M_step) ≤ ∑ j ∈ Finset.Ico (3 * q) k, term j := by
      linarith [(abs_le.mp htail).1]
    have hceil : 12 * (B₀ + 3 * c_val) / c_val ≤ (k : ℝ) := by
      have hk_ceil : Nat.ceil (12 * (B₀ + 3 * c_val) / c_val) ≤ k := by omega
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hk_ceil)
    have hc_pos : 0 < c_val := by norm_num [c_val]
    have hck : 12 * (B₀ + 3 * c_val) ≤ c_val * (k : ℝ) := by
      rw [div_le_iff₀ hc_pos] at hceil
      linarith
    have hkq : (k : ℝ) ≤ 3 * (q : ℝ) + 2 := by exact_mod_cast hk_le_3q
    have hq_mul : c_val * (k : ℝ) ≤ 3 * ((q : ℝ) * c_val) + 2 * c_val := by
      nlinarith [hc_pos.le]
    have hquarter : (c_val / 4) * (k : ℝ) = (1 / 4) * (c_val * (k : ℝ)) := by ring
    have hsum_ge : (c_val / 4) * (k : ℝ) ≤ ∑ j ∈ Finset.range k, term j := by
      rw [hsplit_all, hquarter]
      rw [sub_mul] at hmid
      have hcomb : -|∑ j ∈ Finset.range 6, term j| + ((q : ℝ) * c_val - 2 * c_val) +
          -(2 * M_step) ≤
          (∑ j ∈ Finset.range 6, term j) +
            (∑ m ∈ Finset.Ico 2 q, ∑ r ∈ Finset.range 3, term (3 * m + r)) +
            (∑ j ∈ Finset.Ico (3 * q) k, term j) :=
        add_le_add (add_le_add hhead hmid) htail_low
      dsimp [B₀, M_step] at hck hcomb
      linarith
    exact le_trans hsum_ge (le_abs_self _)
  have hnotC1 : ¬ ContDiff ℝ 1 Z :=
    (central_limit_not_contDiff_one hsmall hZ_unif hnc).1
  exact ⟨X, Y, Z, hXc1, hYc1, hZ_zyg, hX_unif, hY_unif, hZ_unif, hnc, hnotC1⟩

end

end Papers.arxiv_2607_05446
