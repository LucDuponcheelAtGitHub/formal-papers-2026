module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2604_02518.Comparison
public import Papers.arxiv_2604_02518.Boundary

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Non-local Crandall–Ishii Lemma, Comparison Principle, and Uniqueness

Non-local Crandall–Ishii lemma (`\label{eq:ishii_matrix}`), Theorem 4 (`\label{thm:comparison}`),
continuity and uniqueness of viscosity BVP solutions right-continuous at zero (repaired
Corollary 2), and the discontinuous indicator counterexample `1_{(0, ∞)}`.

## Main declarations

* `Papers.«arxiv-2604.02518».nonlocal_ishii_lemma`: non-local Crandall–Ishii lemma on `ℝ`.
* `Papers.«arxiv-2604.02518».comparison_principle`: Theorem 4 (`\label{thm:comparison}`).
* `Papers.«arxiv-2604.02518».continuousOn_of_isViscositySolution_bounded`,
  `Papers.«arxiv-2604.02518».continuousOn_of_isViscosityBVPSolution`: continuity on `[0, ∞)` of
  bounded (`B([0, ∞))`) and `[0, 1]`-valued viscosity BVP solutions right-continuous at `0`.
* `Papers.«arxiv-2604.02518».unique_isViscositySolution_bounded`,
  `Papers.«arxiv-2604.02518».unique_isViscosityBVPSolution`: uniqueness of bounded (`B([0, ∞))`)
  and `[0, 1]`-valued viscosity BVP solutions right-continuous at `0`.
* `Papers.«arxiv-2604.02518».isViscosityBVPSolution_indicator_Ioi_zero`: `1_{(0, ∞)}` solves BVP.
* `Papers.«arxiv-2604.02518».counterexample_corollary2_discontinuous`: `1_{(0, ∞)}` witnesses
  non-uniqueness in `B([0, ∞))` without right-continuity at `0`.

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:comparison}`):
  - `\label{eq:ishii_matrix}`: `nonlocal_ishii_lemma`.
  - `\label{thm:comparison}`: `comparison_principle`.
  - Corollary 2 (repaired with right-continuity at `0` + discontinuous counterexample):
    `continuousOn_of_isViscositySolution_bounded`, `continuousOn_of_isViscosityBVPSolution`,
    `unique_isViscositySolution_bounded`, `unique_isViscosityBVPSolution`,
    `isViscosityBVPSolution_indicator_Ioi_zero`, `counterexample_corollary2_discontinuous`.

## Formalization notes

* Corollary 2 (`Pro_VSandR_L_20260406_1.tex`, lines 296–302, `arXiv:2604.02518v2`): the proof
  applies Theorem 5.1 directly to arbitrary bounded viscosity BVP solutions `Φ₁, Φ₂`,
  omitting the semicontinuous-envelope / right-continuity step at `u = 0`. Without right-continuity
  at `0`, `1_{(0, ∞)}` is a second bounded viscosity BVP solution (`README.md#formalization-notes`
  Item 1).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology TauCeti.PDE
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_02518

/-! ### Section 1: Real Semijet Calculus, Lifting, and Measure-Theoretic Helpers -/

private lemma real_clm_eq_smul_id (T : ℝ →L[ℝ] ℝ) :
    T = T 1 • ContinuousLinearMap.id ℝ ℝ := by ext; simp

private lemma isSymmetric_real (T : ℝ →L[ℝ] ℝ) : T.IsSymmetric := fun v w ↦ by
  rw [real_clm_eq_smul_id T]
  simp only [ContinuousLinearMap.coe_coe, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring

private lemma mem_upperSemijet_add_quartic {Ω : Set ℝ} {u : ℝ → ℝ} {x₀ x q : ℝ}
    {X : ℝ →L[ℝ] ℝ} (hq : (q, X) ∈ upperSemijet Ω u x) :
    (q + 4 * (x - x₀) ^ 3, X + (12 * (x - x₀) ^ 2) • ContinuousLinearMap.id ℝ ℝ) ∈
      upperSemijet Ω (fun y ↦ u y + (y - x₀) ^ 4) x := by
  rw [mem_upperSemijet_iff] at hq ⊢
  refine ⟨hq.1, isSymmetric_real _, fun ε hε ↦ ?_⟩
  set a : ℝ := x - x₀; set δ : ℝ := min 1 (ε / (2 * (4 * |a| + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hsmall : ∀ᶠ y in 𝓝[Ω] x, |y - x| < δ := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)] with y hy
    simpa [Metric.mem_ball, Real.dist_eq] using hy
  filter_upwards [hq.2.2 (ε / 2) (half_pos hε), hsmall] with y hy hyn
  have hexp : (y - x₀) ^ 4 = a ^ 4 + 4 * a ^ 3 * (y - x) + 6 * a ^ 2 * (y - x) ^ 2 +
      4 * a * (y - x) ^ 3 + (y - x) ^ 4 := by simp only [a]; ring
  have h1 : |y - x| ≤ 1 := hyn.le.trans (min_le_left _ _)
  have h2 : |y - x| ≤ ε / (2 * (4 * |a| + 1)) := hyn.le.trans (min_le_right _ _)
  have hpos : (0 : ℝ) < 4 * |a| + 1 := by positivity
  have ha : 4 * a * (y - x) ≤ 4 * |a| * |y - x| := by
    have := le_abs_self (4 * a * (y - x))
    rwa [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
  have h3 : 4 * a * (y - x) + (y - x) ^ 2 ≤ ε / 2 := by
    calc 4 * a * (y - x) + (y - x) ^ 2 ≤ 4 * |a| * |y - x| + |y - x| ^ 2 := by
          rw [← sq_abs (y - x)]; linarith
      _ ≤ (4 * |a| + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ ≤ (4 * |a| + 1) * (ε / (2 * (4 * |a| + 1))) := mul_le_mul_of_nonneg_left h2 hpos.le
      _ = ε / 2 := by field_simp [hpos.ne']
  have hrem : 4 * a * (y - x) ^ 3 + (y - x) ^ 4 ≤ (ε / 2) * (y - x) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (y - x)),
      show (4 * a * (y - x) + (y - x) ^ 2) * (y - x) ^ 2 =
        4 * a * (y - x) ^ 3 + (y - x) ^ 4 by ring]
  change u y + (y - x₀) ^ 4 ≤ u x + a ^ 4 + ⟪q + 4 * a ^ 3, y - x⟫_ℝ +
    (1 / 2 : ℝ) * ⟪(X + (12 * a ^ 2) • ContinuousLinearMap.id ℝ ℝ) (y - x), y - x⟫_ℝ +
    ε * ‖y - x‖ ^ 2
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hy ⊢; linarith

private lemma mem_closedUpperSemijet_add_quartic {Ω : Set ℝ} {u : ℝ → ℝ} {x₀ x q : ℝ}
    {X : ℝ →L[ℝ] ℝ} (hq : (q, X) ∈ closedUpperSemijet Ω u x) :
    (q + 4 * (x - x₀) ^ 3, X + (12 * (x - x₀) ^ 2) • ContinuousLinearMap.id ℝ ℝ) ∈
      closedUpperSemijet Ω (fun y ↦ u y + (y - x₀) ^ 4) x := by
  rw [mem_closedUpperSemijet_iff] at hq ⊢
  rcases hq with ⟨hxΩ, _, xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
  have hdiff := hxs.sub (tendsto_const_nhds (x := x₀))
  exact ⟨hxΩ, isSymmetric_real _, xs, fun k ↦ ps k + 4 * (xs k - x₀) ^ 3,
    fun k ↦ Xs k + (12 * (xs k - x₀) ^ 2) • ContinuousLinearMap.id ℝ ℝ,
    fun k ↦ mem_upperSemijet_add_quartic (hmem k), hxs, hus.add (hdiff.pow 4),
    hps.add ((hdiff.pow 3).const_mul 4),
    hXs.add (((hdiff.pow 2).const_mul 12).smul
      (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ ℝ)))⟩

private lemma mem_closedLowerSemijet_sub_quartic {Ω : Set ℝ} {v : ℝ → ℝ} {y₀ y q : ℝ}
    {Y : ℝ →L[ℝ] ℝ} (hq : (q, Y) ∈ closedLowerSemijet Ω v y) :
    (q - 4 * (y - y₀) ^ 3, Y - (12 * (y - y₀) ^ 2) • ContinuousLinearMap.id ℝ ℝ) ∈
      closedLowerSemijet Ω (fun z ↦ v z - (z - y₀) ^ 4) y := by
  rw [mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet] at hq ⊢
  have hres := mem_closedUpperSemijet_add_quartic (x₀ := y₀) hq
  rwa [show (fun z : ℝ ↦ (-v) z + (z - y₀) ^ 4) = -(fun z : ℝ ↦ v z - (z - y₀) ^ 4) from
      funext fun z ↦ by simp; ring,
    show -q + 4 * (y - y₀) ^ 3 = -(q - 4 * (y - y₀) ^ 3) by ring,
    show -Y + (12 * (y - y₀) ^ 2) • ContinuousLinearMap.id ℝ ℝ =
      -(Y - (12 * (y - y₀) ^ 2) • ContinuousLinearMap.id ℝ ℝ) from by ext; simp; ring] at hres

private lemma closedUpperSemijet_diagonal {Ω : Set ℝ} {u : ℝ → ℝ}
    {xs ps : ℕ → ℝ} {Xs : ℕ → ℝ →L[ℝ] ℝ} {x₀ p : ℝ} {X : ℝ →L[ℝ] ℝ}
    (hx₀ : x₀ ∈ Ω) (hmem : ∀ n : ℕ, (ps n, Xs n) ∈ closedUpperSemijet Ω u (xs n))
    (hxs : Tendsto xs atTop (𝓝 x₀)) (hus : Tendsto (fun n ↦ u (xs n)) atTop (𝓝 (u x₀)))
    (hps : Tendsto ps atTop (𝓝 p)) (hXs : Tendsto Xs atTop (𝓝 X)) :
    (p, X) ∈ closedUpperSemijet Ω u x₀ := by
  have hex : ∀ n : ℕ, ∃ x' p' : ℝ, ∃ X' : ℝ →L[ℝ] ℝ, (p', X') ∈ upperSemijet Ω u x' ∧
      dist x' (xs n) < 1 / ((n : ℝ) + 1) ∧ dist (u x') (u (xs n)) < 1 / ((n : ℝ) + 1) ∧
      dist p' (ps n) < 1 / ((n : ℝ) + 1) ∧ dist X' (Xs n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, _, xseq, pseq, Xseq, hm, hx, hu, hp, hX⟩ := mem_closedUpperSemijet_iff.mp (hmem n)
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hx _ hε).and ((Metric.tendsto_nhds.mp hu _ hε).and
      ((Metric.tendsto_nhds.mp hp _ hε).and (Metric.tendsto_nhds.mp hX _ hε)))).exists
    exact ⟨xseq k, pseq k, Xseq k, hm k, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩
  choose x' p' X' hmem' hx' hu' hp' hX' using hex
  have htri : ∀ {α : Type} [PseudoMetricSpace α] {a b : ℕ → α} {l : α}, Tendsto b atTop (𝓝 l) →
      (∀ n : ℕ, dist (a n) (b n) < 1 / ((n : ℝ) + 1)) → Tendsto a atTop (𝓝 l) :=
    fun {α} _ {a b l} hb hdist ↦ by
      rw [Metric.tendsto_atTop] at hb ⊢; intro ε hε
      obtain ⟨N₁, hN₁⟩ := hb (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
      exact (dist_triangle (a n) (b n) l).trans_lt
        (by linarith [hN₁ n (le_trans (le_max_left _ _) hn), hdist n])
  exact mem_closedUpperSemijet_iff.mpr ⟨hx₀, isSymmetric_real X, x', p', X', hmem',
    htri hxs hx', htri hus hu', htri hps hp', htri hXs hX'⟩

private lemma closedLowerSemijet_diagonal {Ω : Set ℝ} {v : ℝ → ℝ}
    {ys qs : ℕ → ℝ} {Ys : ℕ → ℝ →L[ℝ] ℝ} {y₀ q : ℝ} {Y : ℝ →L[ℝ] ℝ}
    (hy₀ : y₀ ∈ Ω) (hmem : ∀ n : ℕ, (qs n, Ys n) ∈ closedLowerSemijet Ω v (ys n))
    (hys : Tendsto ys atTop (𝓝 y₀)) (hvs : Tendsto (fun n ↦ v (ys n)) atTop (𝓝 (v y₀)))
    (hqs : Tendsto qs atTop (𝓝 q)) (hYs : Tendsto Ys atTop (𝓝 Y)) :
    (q, Y) ∈ closedLowerSemijet Ω v y₀ :=
  mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mpr <| closedUpperSemijet_diagonal hy₀
    (fun n ↦ mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp (hmem n))
    hys hvs.neg hqs.neg hYs.neg

private lemma exists_mem_eq_supConvOn_of_usc {s : Set ℝ} (hs : IsCompact s) (hne : s.Nonempty)
    {u : ℝ → ℝ} (hu : UpperSemicontinuousOn u s) (ε x : ℝ) :
    ∃ y ∈ s, supConvOn s u ε x = u y - ‖x - y‖ ^ 2 / (2 * ε) := by
  have husc : UpperSemicontinuousOn (fun y : ℝ ↦ u y - ‖x - y‖ ^ 2 / (2 * ε)) s := by
    simpa [sub_eq_add_neg] using hu.add ((((continuous_const.sub continuous_id).norm.pow 2
      ).div_const (2 * ε)).neg.continuousOn.upperSemicontinuousOn)
  obtain ⟨y, hy, hmax⟩ := husc.exists_isMaxOn hne hs; rw [supConvOn_def]
  exact ⟨y, hy, le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hmax hz))
    (le_csSup ⟨u y - ‖x - y‖ ^ 2 / (2 * ε), by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩ ⟨y, hy, rfl⟩)⟩

private lemma exists_mem_eq_infConvOn_of_lsc {s : Set ℝ} (hs : IsCompact s) (hne : s.Nonempty)
    {v : ℝ → ℝ} (hv : LowerSemicontinuousOn v s) (ε x : ℝ) :
    ∃ y ∈ s, infConvOn s v ε x = v y + ‖x - y‖ ^ 2 / (2 * ε) := by
  obtain ⟨y, hy, heq⟩ := exists_mem_eq_supConvOn_of_usc hs hne hv.neg ε x
  exact ⟨y, hy, by rw [infConvOn_def, heq]; simp only [Pi.neg_apply]; ring⟩

private lemma lift_closedUpperSemijet_supConvOn {R M ε d x₀ x p : ℝ} {X : ℝ →L[ℝ] ℝ}
    {u : ℝ → ℝ} (hR : 0 < R) (hε : 0 < ε) (hd : 0 < d) (hU_usc : UpperSemicontinuousOn u (Ici 0))
    (hM : ∀ z ∈ Icc 0 R, |u z| ≤ M) (hball : ball x₀ d ⊆ Ioo 0 R)
    (hx_dist : |x - x₀| < d / 4) (hdisp : Real.sqrt (4 * ε * M) < d / 4)
    (hjet : (p, X) ∈ closedUpperSemijet (Ioo 0 R) (supConvOn (Icc 0 R) u ε) x) :
    ∃ z ∈ Ioo 0 R, supConvOn (Icc 0 R) u ε x = u z - ‖x - z‖ ^ 2 / (2 * ε) ∧
      (p, X) ∈ closedUpperSemijet (Ioo 0 R) u z := by
  rw [mem_closedUpperSemijet_iff] at hjet
  rcases hjet with ⟨_, _, xs, ps, Xs, hmem, hxs, _, hps, hXs⟩
  have hne : (Icc 0 R).Nonempty := ⟨0, left_mem_Icc.mpr hR.le⟩
  choose x' hx'_Icc hsup_eq using fun j : ℕ ↦
    exists_mem_eq_supConvOn_of_usc isCompact_Icc hne (hU_usc.mono Icc_subset_Ici_self) ε (xs j)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hxs (d / 4) (by positivity)
  have htri_j : ∀ j : ℕ, J ≤ j → |x' j - x₀| < 3 * d / 4 := fun j hj ↦ by
    have h1 : |xs j - x| < d / 4 := by simpa [Real.dist_eq] using hJ j hj
    have h2 : |x' j - xs j| ≤ Real.sqrt (4 * ε * M) := by
      rw [abs_sub_comm]; simpa [Real.norm_eq_abs] using norm_sub_le_sqrt_of_eq_supConvOn hε hM
        (Ioo_subset_Icc_self (mem_upperSemijet_iff.mp (hmem j)).1) (hx'_Icc j) (hsup_eq j)
    linarith [abs_sub_le (x' j) (xs j) x₀, abs_sub_le (xs j) x x₀]
  have hx'_Ioo : ∀ j : ℕ, J ≤ j → x' j ∈ Ioo 0 R := fun j hj ↦
    hball (by rw [mem_ball, Real.dist_eq]; exact (htri_j j hj).trans (by linarith))
  have hmag : ∀ j : ℕ, J ≤ j →
      x' j = xs j + ε • ps j ∧ (ps j, Xs j) ∈ upperSemijet (Ioo 0 R) u (x' j) := fun j hj ↦
    let h := mem_upperSemijet_of_supConvOn isOpen_Ioo Ioo_subset_Icc_self hε
      (fun z hz ↦ (abs_le.mp (hM z hz)).2) (hx'_Ioo j hj) (hsup_eq j) (hmem j)
    ⟨h.1, h.2.1⟩
  set z : ℝ := x + ε * p
  have hz_lim : Tendsto (fun j : ℕ ↦ x' (j + J)) atTop (𝓝 z) := by
    rw [show (fun j : ℕ ↦ x' (j + J)) = fun j ↦ xs (j + J) + ε * ps (j + J) from
      funext fun j ↦ by simpa [smul_eq_mul] using (hmag (j + J) (Nat.le_add_left J j)).1]
    exact (hxs.comp (tendsto_add_atTop_nat J)).add
      ((tendsto_const_nhds (x := ε)).mul (hps.comp (tendsto_add_atTop_nat J)))
  have hz_Ioo : z ∈ Ioo 0 R := hball (by
    rw [mem_ball, Real.dist_eq]
    exact (le_of_tendsto ((hz_lim.sub (tendsto_const_nhds (x := x₀))).abs)
      (.of_forall fun j ↦ (htri_j (j + J) (Nat.le_add_left J j)).le)).trans_lt (by linarith))
  have hu_seq_lim : Tendsto (fun j : ℕ ↦ u (x' (j + J))) atTop
      (𝓝 (supConvOn (Icc 0 R) u ε x + ‖x - z‖ ^ 2 / (2 * ε))) := by
    rw [show (fun j : ℕ ↦ u (x' (j + J))) = fun j : ℕ ↦
      supConvOn (Icc 0 R) u ε (xs (j + J)) + ‖xs (j + J) - x' (j + J)‖ ^ 2 / (2 * ε) from
        funext fun j ↦ by linarith [hsup_eq (j + J)]]
    exact (((continuous_supConvOn hne isCompact_Icc.isBounded hε
      fun y hy ↦ (abs_le.mp (hM y hy)).2).tendsto x).comp
        (hxs.comp (tendsto_add_atTop_nat J))).add
      (((((hxs.comp (tendsto_add_atTop_nat J)).sub hz_lim).norm).pow 2).div_const (2 * ε))
  have huz_le : u z ≤ supConvOn (Icc 0 R) u ε x + ‖x - z‖ ^ 2 / (2 * ε) := by
    linarith [sub_sq_le_supConvOn hε (fun y hy ↦ (abs_le.mp (hM y hy)).2) (x := x)
      (Ioo_subset_Icc_self hz_Ioo)]
  have hle_uz : supConvOn (Icc 0 R) u ε x + ‖x - z‖ ^ 2 / (2 * ε) ≤ u z := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hev1 : ∀ᶠ j : ℕ in atTop, u (x' (j + J)) < u z + η / 2 :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
        (.of_forall fun j ↦ (hx'_Ioo (j + J) (Nat.le_add_left J j)).1.le))
        (hU_usc z hz_Ioo.1.le (u z + η / 2) (by linarith))
    have hev2 : ∀ᶠ j : ℕ in atTop,
        dist (u (x' (j + J))) (supConvOn (Icc 0 R) u ε x + ‖x - z‖ ^ 2 / (2 * ε)) < η / 2 :=
      Metric.tendsto_nhds.mp hu_seq_lim (η / 2) (half_pos hη)
    obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists; rw [Real.dist_eq, abs_lt] at hj2; linarith
  exact ⟨z, hz_Ioo, by linarith, mem_closedUpperSemijet_iff.mpr
    ⟨hz_Ioo, isSymmetric_real X, fun j ↦ x' (j + J), fun j ↦ ps (j + J), fun j ↦ Xs (j + J),
      fun j ↦ (hmag (j + J) (Nat.le_add_left J j)).2, hz_lim,
      (le_antisymm hle_uz huz_le) ▸ hu_seq_lim, hps.comp (tendsto_add_atTop_nat J),
      hXs.comp (tendsto_add_atTop_nat J)⟩⟩

private lemma lift_closedLowerSemijet_infConvOn {R M ε d y₀ y q : ℝ} {Y : ℝ →L[ℝ] ℝ}
    {v : ℝ → ℝ} (hR : 0 < R) (hε : 0 < ε) (hd : 0 < d) (hV_lsc : LowerSemicontinuousOn v (Ici 0))
    (hM : ∀ z ∈ Icc 0 R, |v z| ≤ M) (hball : ball y₀ d ⊆ Ioo 0 R)
    (hy_dist : |y - y₀| < d / 4) (hdisp : Real.sqrt (4 * ε * M) < d / 4)
    (hjet : (q, Y) ∈ closedLowerSemijet (Ioo 0 R) (infConvOn (Icc 0 R) v ε) y) :
    ∃ w ∈ Ioo 0 R, infConvOn (Icc 0 R) v ε y = v w + ‖y - w‖ ^ 2 / (2 * ε) ∧
      (q, Y) ∈ closedLowerSemijet (Ioo 0 R) v w := by
  have hjet' : (-q, -Y) ∈ closedUpperSemijet (Ioo 0 R) (supConvOn (Icc 0 R) (-v) ε) y := by
    have h := mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp hjet
    rwa [show -(infConvOn (Icc 0 R) v ε) = supConvOn (Icc 0 R) (-v) ε from
      funext fun z ↦ by rw [Pi.neg_apply, infConvOn_def, neg_neg]] at h
  obtain ⟨w, hw_Ioo, hsup, hjet_w⟩ := lift_closedUpperSemijet_supConvOn hR hε hd hV_lsc.neg
    (fun z hz ↦ by simpa using hM z hz) hball hy_dist hdisp hjet'
  refine ⟨w, hw_Ioo, ?_, mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mpr hjet_w⟩
  rw [infConvOn_def, hsup]; simp only [Pi.neg_apply]; ring

private lemma upperSemicontinuous_ext_of_usc {U : ℝ → ℝ} {M x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hM : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M) (husc : UpperSemicontinuousOn U (Ici 0)) :
    UpperSemicontinuous (fun z : ℝ ↦ if 0 < z then U (x₀ + z) else M + 1) := by
  intro z c hc; rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp only [not_lt.mpr hz.le, ↓reduceIte] at hc
    filter_upwards [Iio_mem_nhds hz] with y hy; simp [not_lt.mpr hy.le, hc]
  · simp only [lt_irrefl, ↓reduceIte] at hc; refine .of_forall fun y ↦ ?_
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceIte]; linarith [(abs_le.mp (hM (x₀ + y) (add_nonneg hx₀ hy.le))).2]
    · simp [hy, hc]
  · simp only [hz, ↓reduceIte] at hc
    have hpos : 0 < x₀ + z := add_pos_of_nonneg_of_pos hx₀ hz
    have hnhds : ∀ᶠ w in 𝓝 (x₀ + z), U w < c := by
      have h := husc (x₀ + z) hpos.le c hc; rwa [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hpos)] at h
    have ht : ContinuousAt (fun t : ℝ ↦ x₀ + t) z := continuousAt_const.add continuousAt_id
    filter_upwards [Ioi_mem_nhds hz, ht.eventually hnhds] with y hy hyU
    have hy0 : 0 < y := hy; simp [hy0, hyU]

private lemma integrableOn_Ioi_of_usc (p : ModelParams) {U : ℝ → ℝ} {M x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hM : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M) (husc : UpperSemicontinuousOn U (Ici 0)) :
    IntegrableOn (fun z : ℝ ↦ U (x₀ + z)) (Ioi (0 : ℝ)) p.jumpMeasure := by
  set g : ℝ → ℝ := fun z ↦ if 0 < z then U (x₀ + z) else M + 1
  have hae : g =ᵐ[p.jumpMeasure.restrict (Ioi 0)] fun z ↦ U (x₀ + z) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ by have hz0 : 0 < z := hz; simp [g, hz0]
  refine Integrable.of_bound
    ((upperSemicontinuous_ext_of_usc hx₀ hM husc).measurable.aestronglyMeasurable.congr hae)
    (max 0 M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs]; exact (hM (x₀ + z) (add_nonneg hx₀ (le_of_lt hz))).trans (le_max_right 0 M)

private lemma integrableOn_Ioi_of_lsc (p : ModelParams) {V : ℝ → ℝ} {M y₀ : ℝ} (hy₀ : 0 ≤ y₀)
    (hM : ∀ u : ℝ, 0 ≤ u → |V u| ≤ M) (hlsc : LowerSemicontinuousOn V (Ici 0)) :
    IntegrableOn (fun z : ℝ ↦ V (y₀ + z)) (Ioi (0 : ℝ)) p.jumpMeasure := by
  simpa using (integrableOn_Ioi_of_usc p hy₀ (fun u hu ↦ by simpa using hM u hu) hlsc.neg).neg

private lemma liminf_const_sub_eq {a : ℕ → ℝ} {M B : ℝ}
    (ha_lo : ∀ k, -B ≤ a k) (ha_hi : ∀ k, a k ≤ B) :
    Filter.liminf (fun k ↦ M - a k) atTop = M - Filter.limsup a atTop := by
  have ha_up : IsBoundedUnder (· ≤ ·) atTop a := ⟨B, eventually_atTop.mpr ⟨0, fun k _ ↦ ha_hi k⟩⟩
  have ha_lo_b : IsBoundedUnder (· ≥ ·) atTop a := ⟨-B, eventually_atTop.mpr ⟨0, fun k _ ↦ ha_lo k⟩⟩
  have hF_up : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ M - a k) :=
    ⟨M + B, eventually_atTop.mpr ⟨0, fun k _ ↦ show M - a k ≤ M + B by linarith [ha_lo k]⟩⟩
  have hF_lo_b : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ M - a k) :=
    ⟨M - B, eventually_atTop.mpr ⟨0, fun k _ ↦ show M - B ≤ M - a k by linarith [ha_hi k]⟩⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · have hev := eventually_lt_of_lt_liminf (by linarith :
      Filter.liminf (fun k ↦ M - a k) atTop - ε < Filter.liminf (fun k ↦ M - a k) atTop) hF_lo_b
    have hle := Filter.limsup_le_of_le ha_lo_b.isCoboundedUnder_le
      (hev.mono fun k hk ↦ show a k ≤ M - Filter.liminf (fun k ↦ M - a k) atTop + ε by linarith)
    linarith
  · have hev := eventually_lt_of_limsup_lt (by linarith :
      Filter.limsup a atTop < Filter.limsup a atTop + ε) ha_up
    have hle := Filter.le_liminf_of_le hF_up.isCoboundedUnder_ge
      (hev.mono fun k hk ↦ show M - Filter.limsup a atTop - ε ≤ M - a k by linarith)
    linarith

private lemma limsup_setIntegral_Ioi_le (p : ModelParams) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {M : ℝ}
    (hf_int : ∀ k : ℕ, IntegrableOn (f k) (Ioi (0 : ℝ)) p.jumpMeasure)
    (hg_int : IntegrableOn g (Ioi (0 : ℝ)) p.jumpMeasure)
    (hf_bdd : ∀ k : ℕ, ∀ z ∈ Ioi (0 : ℝ), |f k z| ≤ M)
    (hg_bdd : ∀ z ∈ Ioi (0 : ℝ), |g z| ≤ M)
    (hlimsup : ∀ z ∈ Ioi (0 : ℝ), Filter.limsup (fun k : ℕ ↦ f k z) atTop ≤ g z) :
    Filter.limsup (fun k : ℕ ↦ ∫ z in Ioi (0 : ℝ), f k z ∂p.jumpMeasure) atTop ≤
      ∫ z in Ioi (0 : ℝ), g z ∂p.jumpMeasure := by
  set μ : Measure ℝ := p.jumpMeasure.restrict (Ioi (0 : ℝ))
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_lt_top p.jumpMeasure _⟩
  have hμ_real : μ.real univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, jumpMeasure_Ioi_eq_one p]; simp
  have hF_nn : ∀ k : ℕ, ∀ᵐ z ∂μ, 0 ≤ M - f k z := fun k ↦
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ by linarith [(abs_le.mp (hf_bdd k z hz)).2]
  have hG_nn : ∀ᵐ z ∂μ, 0 ≤ M - g z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ by linarith [(abs_le.mp (hg_bdd z hz)).2]
  have hF_int : ∀ k : ℕ, Integrable (fun z ↦ M - f k z) μ := fun k ↦
    (integrable_const M).sub (hf_int k)
  have hG_int : Integrable (fun z ↦ M - g z) μ := (integrable_const M).sub hg_int
  have hF_le : ∀ k : ℕ, ∫ z, (M - f k z) ∂μ ≤ 2 * M := fun k ↦
    (integral_mono_ae (hF_int k) (integrable_const (2 * M))
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ by
        linarith [(abs_le.mp (hf_bdd k z hz)).1])).trans_eq (by simp [integral_const, hμ_real])
  have hae_liminf : ∀ᵐ z ∂μ, ENNReal.ofReal (M - g z) ≤
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (M - f k z)) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have heq := liminf_const_sub_eq (M := M) (fun k ↦ (abs_le.mp (hf_bdd k z hz)).1)
      fun k ↦ (abs_le.mp (hf_bdd k z hz)).2
    have hF_lo : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ M - f k z) :=
      ⟨0, eventually_atTop.mpr ⟨0, fun k _ ↦ show 0 ≤ M - f k z by
        linarith [(abs_le.mp (hf_bdd k z hz)).2]⟩⟩
    have hF_up : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ M - f k z) :=
      ⟨2 * M, eventually_atTop.mpr ⟨0, fun k _ ↦ show M - f k z ≤ 2 * M by
        linarith [(abs_le.mp (hf_bdd k z hz)).1]⟩⟩
    exact (ENNReal.ofReal_le_ofReal (by linarith [hlimsup z hz])).trans
      (Monotone.map_liminf_of_continuousAt (fun _ _ hab ↦ ENNReal.ofReal_le_ofReal hab)
        (fun k ↦ M - f k z) ENNReal.continuous_ofReal.continuousAt hF_up.isCoboundedUnder_ge
        hF_lo).le
  have hfatou : ∫⁻ z, ENNReal.ofReal (M - g z) ∂μ ≤
      Filter.liminf (fun k : ℕ ↦ ∫⁻ z, ENNReal.ofReal (M - f k z) ∂μ) atTop :=
    (lintegral_mono_ae hae_liminf).trans (lintegral_liminf_le' fun k ↦
      ENNReal.measurable_ofReal.comp_aemeasurable (hF_int k).aemeasurable)
  rw [← ofReal_integral_eq_lintegral_ofReal hG_int hG_nn] at hfatou
  have hInt_lo : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ ∫ z, (M - f k z) ∂μ) :=
    ⟨0, eventually_atTop.mpr ⟨0, fun k _ ↦ integral_nonneg_of_ae (μ := μ) (hF_nn k)⟩⟩
  have hInt_up : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ∫ z, (M - f k z) ∂μ) :=
    ⟨2 * M, eventually_atTop.mpr ⟨0, fun k _ ↦ hF_le k⟩⟩
  have hfatou' : ENNReal.ofReal (∫ z, (M - g z) ∂μ) ≤
      ENNReal.ofReal (Filter.liminf (fun k : ℕ ↦ ∫ z, (M - f k z) ∂μ) atTop) := by
    refine hfatou.trans_eq ?_
    rw [show (fun k : ℕ ↦ ∫⁻ z, ENNReal.ofReal (M - f k z) ∂μ) = fun k : ℕ ↦
      ENNReal.ofReal (∫ z, (M - f k z) ∂μ) from funext fun k ↦
        (ofReal_integral_eq_lintegral_ofReal (hF_int k) (hF_nn k)).symm]
    exact (Monotone.map_liminf_of_continuousAt (fun _ _ hab ↦ ENNReal.ofReal_le_ofReal hab)
      (fun k ↦ ∫ z, (M - f k z) ∂μ) ENNReal.continuous_ofReal.continuousAt
      hInt_up.isCoboundedUnder_ge hInt_lo).symm
  have hreal_ineq := (ENNReal.ofReal_le_ofReal_iff (Filter.le_liminf_of_le
    hInt_up.isCoboundedUnder_ge (eventually_atTop.mpr
      ⟨0, fun k _ ↦ integral_nonneg_of_ae (μ := μ) (hF_nn k)⟩))).mp hfatou'
  have hsub_G : ∫ z, (M - g z) ∂μ = M - ∫ z, g z ∂μ := by
    rw [integral_sub (integrable_const M) hg_int, integral_const, hμ_real, smul_eq_mul, one_mul]
  have hsub_F : ∀ k : ℕ, ∫ z, (M - f k z) ∂μ = M - ∫ z, f k z ∂μ := fun k ↦ by
    rw [integral_sub (integrable_const M) (hf_int k), integral_const, hμ_real, smul_eq_mul, one_mul]
  have hf_int_bdd : ∀ k : ℕ, |∫ z, f k z ∂μ| ≤ M := fun k ↦ by
    rw [abs_le]; have h1 := hF_le k
    have h2 : 0 ≤ ∫ z, (M - f k z) ∂μ := integral_nonneg_of_ae (μ := μ) (hF_nn k)
    rw [hsub_F k] at h1 h2; exact ⟨by linarith, by linarith⟩
  have heq_lim := liminf_const_sub_eq (M := M)
    (fun k ↦ (abs_le.mp (hf_int_bdd k)).1) (fun k ↦ (abs_le.mp (hf_int_bdd k)).2)
  simp only [hsub_F] at hreal_ineq; linarith

/-! ### Section 2: Non-local Crandall–Ishii Lemma -/

private lemma tendsto_of_pow_four_tendsto_zero {a : ℕ → ℝ} {a₀ : ℝ}
    (h4 : Tendsto (fun k : ℕ ↦ (a k - a₀) ^ 4) atTop (𝓝 0)) : Tendsto a atTop (𝓝 a₀) := by
  rw [Metric.tendsto_atTop] at h4 ⊢; intro ε hε
  obtain ⟨N, hN⟩ := h4 (ε ^ 4) (pow_pos hε 4); refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := hN k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  have hpow : |a k - a₀| ^ 4 = (a k - a₀) ^ 4 := by
    calc |a k - a₀| ^ 4 = (|a k - a₀| ^ 2) ^ 2 := by ring
      _ = ((a k - a₀) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (a k - a₀) ^ 4 := by ring
  rw [← hpow] at h1; rw [Real.dist_eq]; exact lt_of_pow_lt_pow_left₀ 4 hε.le h1

private lemma sub_pow_four_le {R z c : ℝ} (hz : z ∈ Icc 0 R) (hc : c ∈ Ioo 0 R) :
    (z - c) ^ 4 ≤ R ^ 4 := by
  have hzc : |z - c| ≤ R := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, hc.1, hc.2]
  calc (z - c) ^ 4 = (|z - c| ^ 2) ^ 2 := by rw [sq_abs]; ring
    _ ≤ (R ^ 2) ^ 2 := by gcongr
    _ = R ^ 4 := by ring

private lemma ball_subset_Ioo {R c d : ℝ} (hd : d ≤ min c (R - c)) : ball c d ⊆ Ioo 0 R :=
  fun z hz ↦ by
    rw [mem_ball, Real.dist_eq, abs_lt] at hz
    have h1 := hd.trans (min_le_left _ _); have h2 := hd.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩

private lemma closedBall_subset_Ioo {R c r : ℝ} (hc : c ∈ Ioo 0 R)
    (hr : r ≤ min c (R - c) / 2) : closedBall c r ⊆ Ioo 0 R := fun t ht ↦ by
  rw [mem_closedBall, Real.dist_eq, abs_le] at ht
  have h1 := hr.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 := hr.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

private lemma ishii_quartic_est {U V : ℝ → ℝ} {α R x₀ y₀ ε M : ℝ} (x y z w : ℝ)
    (hα : 0 < α) (hε : 0 < ε) (hx₀ : x₀ ∈ Ioo 0 R) (hy₀ : y₀ ∈ Ioo 0 R)
    (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) (hz : z ∈ Icc 0 R) (hw : w ∈ Icc 0 R)
    (hu₁_bdd : ∀ t ∈ Icc 0 R, |U t - (t - x₀) ^ 4| ≤ M)
    (hv₁_bdd : ∀ t ∈ Icc 0 R, |V t + (t - y₀) ^ 4| ≤ M)
    (hmax : ∀ a ∈ Icc 0 R, ∀ b ∈ Icc 0 R,
      U a - V b - (α / 2) * (a - b) ^ 2 ≤ U x₀ - V y₀ - (α / 2) * (x₀ - y₀) ^ 2)
    (hmax_conv : supConvOn (Icc 0 R) (fun t ↦ U t - (t - x₀) ^ 4) ε x₀ -
        infConvOn (Icc 0 R) (fun t ↦ V t + (t - y₀) ^ 4) ε y₀ - (α / 2) * (x₀ - y₀) ^ 2 ≤
      supConvOn (Icc 0 R) (fun t ↦ U t - (t - x₀) ^ 4) ε x -
        infConvOn (Icc 0 R) (fun t ↦ V t + (t - y₀) ^ 4) ε y - (α / 2) * (x - y) ^ 2)
    (hzeq : supConvOn (Icc 0 R) (fun t ↦ U t - (t - x₀) ^ 4) ε x =
      (U z - (z - x₀) ^ 4) - ‖x - z‖ ^ 2 / (2 * ε))
    (hweq : infConvOn (Icc 0 R) (fun t ↦ V t + (t - y₀) ^ 4) ε y =
      (V w + (w - y₀) ^ 4) + ‖y - w‖ ^ 2 / (2 * ε)) :
    (z - x₀) ^ 4 + (w - y₀) ^ 4 ≤ 2 * α * R * Real.sqrt (4 * ε * M) ∧
      U x₀ - V y₀ - (α / 2) * (x₀ - y₀) ^ 2 ≤
        U z - V w - (z - x₀) ^ 4 - (w - y₀) ^ 4 - (α / 2) * (x - y) ^ 2 := by
  have hu0 := le_supConvOn hε (fun t ht ↦ (abs_le.mp (hu₁_bdd t ht)).2) (Ioo_subset_Icc_self hx₀)
  have hv0 := infConvOn_le hε (fun t ht ↦ (abs_le.mp (hv₁_bdd t ht)).1) (Ioo_subset_Icc_self hy₀)
  have hm_zw := hmax z hz w hw
  have hdx : |z - x| ≤ Real.sqrt (4 * ε * M) := by
    rw [abs_sub_comm]
    simpa [Real.norm_eq_abs] using norm_sub_le_sqrt_of_eq_supConvOn hε hu₁_bdd hx hz hzeq
  have hdy : |y - w| ≤ Real.sqrt (4 * ε * M) := by
    simpa [Real.norm_eq_abs] using norm_sub_le_sqrt_of_eq_infConvOn hε hv₁_bdd hy hw hweq
  have hdiff_sq : (z - w) ^ 2 - (x - y) ^ 2 ≤ 4 * R * Real.sqrt (4 * ε * M) := by
    have h1 : |(z - x) + (y - w)| ≤ 2 * Real.sqrt (4 * ε * M) :=
      (abs_add_le _ _).trans (by linarith)
    have h2 : |(z - w) + (x - y)| ≤ 2 * R := by
      have hzw : |z - w| ≤ R := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, hw.1, hw.2]
      have hxy : |x - y| ≤ R := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      exact (abs_add_le _ _).trans (by linarith)
    calc (z - w) ^ 2 - (x - y) ^ 2 ≤ |(z - w) ^ 2 - (x - y) ^ 2| := le_abs_self _
      _ = |(z - x) + (y - w)| * |(z - w) + (x - y)| := by
          rw [show (z - w) ^ 2 - (x - y) ^ 2 = ((z - x) + (y - w)) * ((z - w) + (x - y)) by ring,
            abs_mul]
      _ ≤ 4 * R * Real.sqrt (4 * ε * M) := by
          linarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity)]
  have hq1 : 0 ≤ ‖x - z‖ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
  have hq2 : 0 ≤ ‖y - w‖ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
  simp only [sub_self, zero_pow (by norm_num : 4 ≠ 0), sub_zero, add_zero] at hu0 hv0
  have hbase : U x₀ - V y₀ - (α / 2) * (x₀ - y₀) ^ 2 ≤
      U z - V w - (z - x₀) ^ 4 - (w - y₀) ^ 4 - (α / 2) * (x - y) ^ 2 := by linarith
  exact ⟨by nlinarith [hdiff_sq], hbase⟩

private lemma ishii_lift_step {u₁ v₁ : ℝ → ℝ} {α R ε M d x₀ y₀ : ℝ} (x y : ℝ)
    (hα : 0 < α) (hR : 0 < R) (hε : 0 < ε) (hd : 0 < d)
    (hu₁_usc : UpperSemicontinuousOn u₁ (Ici 0)) (hv₁_lsc : LowerSemicontinuousOn v₁ (Ici 0))
    (hu₁_bdd : ∀ t ∈ Icc 0 R, |u₁ t| ≤ M) (hv₁_bdd : ∀ t ∈ Icc 0 R, |v₁ t| ≤ M)
    (hball_x₀ : ball x₀ d ⊆ Ioo 0 R) (hball_y₀ : ball y₀ d ⊆ Ioo 0 R)
    (hx : |x - x₀| < d / 4) (hy : |y - y₀| < d / 4) (hsq : Real.sqrt (4 * ε * M) < d / 4)
    (hmax_conv : ∀ a ∈ Icc 0 R, ∀ b ∈ Icc 0 R,
      supConvOn (Icc 0 R) u₁ ε a - infConvOn (Icc 0 R) v₁ ε b - (α / 2) * (a - b) ^ 2 ≤
        supConvOn (Icc 0 R) u₁ ε x - infConvOn (Icc 0 R) v₁ ε y - (α / 2) * (x - y) ^ 2) :
    ∃ (z w : ℝ) (X Y : ℝ →L[ℝ] ℝ), z ∈ Ioo 0 R ∧ w ∈ Ioo 0 R ∧
      supConvOn (Icc 0 R) u₁ ε x = u₁ z - ‖x - z‖ ^ 2 / (2 * ε) ∧
      infConvOn (Icc 0 R) v₁ ε y = v₁ w + ‖y - w‖ ^ 2 / (2 * ε) ∧
      (α * (x - y), X) ∈ closedUpperSemijet (Ioo 0 R) u₁ z ∧
      (α * (x - y), Y) ∈ closedLowerSemijet (Ioo 0 R) v₁ w ∧
      ∀ v w' : ℝ, -3 * α * (v ^ 2 + w' ^ 2) ≤ (X 1) * v ^ 2 - (Y 1) * w' ^ 2 ∧
        (X 1) * v ^ 2 - (Y 1) * w' ^ 2 ≤ 3 * α * (v - w') ^ 2 := by
  have hx_Ioo : x ∈ Ioo 0 R :=
    hball_x₀ (by rw [mem_ball, Real.dist_eq]; exact hx.trans (by linarith))
  have hy_Ioo : y ∈ Ioo 0 R :=
    hball_y₀ (by rw [mem_ball, Real.dist_eq]; exact hy.trans (by linarith))
  set r : ℝ := min (min x (R - x)) (min y (R - y)) / 2
  have hr_pos : 0 < r := half_pos (lt_min (lt_min hx_Ioo.1 (sub_pos.mpr hx_Ioo.2))
    (lt_min hy_Ioo.1 (sub_pos.mpr hy_Ioo.2)))
  have hcb_x : closedBall x r ⊆ Ioo 0 R :=
    closedBall_subset_Ioo hx_Ioo (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have hcb_y : closedBall y r ⊆ Ioo 0 R :=
    closedBall_subset_Ioo hy_Ioo (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hne : (Icc 0 R).Nonempty := ⟨0, left_mem_Icc.mpr hR.le⟩
  have hcu : ContinuousOn (supConvOn (Icc 0 R) u₁ ε) (Ioo 0 R) :=
    (continuous_supConvOn hne isCompact_Icc.isBounded hε
      fun t ht ↦ (abs_le.mp (hu₁_bdd t ht)).2).continuousOn
  have hcv : ContinuousOn (infConvOn (Icc 0 R) v₁ ε) (Ioo 0 R) :=
    (continuous_infConvOn hne isCompact_Icc.isBounded hε
      fun t ht ↦ (abs_le.mp (hv₁_bdd t ht)).1).continuousOn
  obtain ⟨X, Y, hX, hY, hquad⟩ := crandall_ishii_quadratic (E := ℝ) isOpen_Ioo hcu hcv
    (ε := 1 / α) (one_div_pos.mpr hα) hr_pos hcb_x hcb_y fun a ha b hb ↦ by
    have hm := hmax_conv a (Ioo_subset_Icc_self (hcb_x ha)) b (Ioo_subset_Icc_self (hcb_y hb))
    have heq : ∀ s t : ℝ, ‖s - t‖ ^ 2 / (2 * (1 / α)) = (α / 2) * (s - t) ^ 2 := fun s t ↦ by
      rw [Real.norm_eq_abs, sq_abs]; field_simp [hα.ne']
    rw [heq, heq]; exact hm
  rw [show (1 / (1 / α)) • (x - y) = α * (x - y) by simp [smul_eq_mul]] at hX hY
  obtain ⟨z, hz_Ioo, hzeq, hjet_z⟩ := lift_closedUpperSemijet_supConvOn hR hε hd hu₁_usc
    hu₁_bdd hball_x₀ hx hsq hX
  obtain ⟨w, hw_Ioo, hweq, hjet_w⟩ := lift_closedLowerSemijet_infConvOn hR hε hd hv₁_lsc
    hv₁_bdd hball_y₀ hy hsq hY
  refine ⟨z, w, X, Y, hz_Ioo, hw_Ioo, hzeq, hweq, hjet_z, hjet_w, fun v w' ↦ ?_⟩
  have hq := hquad v w'
  have hXv : ⟪X v, v⟫_ℝ = (X 1) * v ^ 2 := by
    conv_lhs => rw [real_clm_eq_smul_id X]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]; ring
  have hYw : ⟪Y w', w'⟫_ℝ = (Y 1) * w' ^ 2 := by
    conv_lhs => rw [real_clm_eq_smul_id Y]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]; ring
  have h1 : -(3 / (1 / α)) * (‖v‖ ^ 2 + ‖w'‖ ^ 2) = -3 * α * (v ^ 2 + w' ^ 2) := by
    simp only [Real.norm_eq_abs, sq_abs]; field_simp [hα.ne']
  have h2 : (3 / (1 / α)) * ‖v - w'‖ ^ 2 = 3 * α * (v - w') ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]; field_simp [hα.ne']
  rwa [hXv, hYw, h1, h2] at hq

private lemma tendsto_clm_add_smul_id {Ts : ℕ → ℝ →L[ℝ] ℝ} {cs : ℕ → ℝ} {T : ℝ}
    (hT : Tendsto (fun m ↦ Ts m 1) atTop (𝓝 T)) (hc : Tendsto cs atTop (𝓝 0)) :
    Tendsto (fun m ↦ Ts m + (cs m) • ContinuousLinearMap.id ℝ ℝ) atTop
      (𝓝 (T • ContinuousLinearMap.id ℝ ℝ)) := by
  rw [show (fun m ↦ Ts m + (cs m) • ContinuousLinearMap.id ℝ ℝ) =
    fun m ↦ (Ts m 1 + cs m) • ContinuousLinearMap.id ℝ ℝ from funext fun m ↦ by
      conv_lhs => rw [real_clm_eq_smul_id (Ts m)]; rw [← add_smul]]
  have hsum : Tendsto (fun m ↦ Ts m 1 + cs m) atTop (𝓝 T) := by simpa using hT.add hc
  exact hsum.smul tendsto_const_nhds

private lemma ishii_semijet_limit {U V : ℝ → ℝ} {α R x₀ y₀ : ℝ}
    {pk zk wk : ℕ → ℝ} {Xk Yk : ℕ → ℝ →L[ℝ] ℝ}
    (hx₀ : x₀ ∈ Ioo 0 R) (hy₀ : y₀ ∈ Ioo 0 R)
    (hpk_lim : Tendsto pk atTop (𝓝 (α * (x₀ - y₀))))
    (hzk_lim : Tendsto zk atTop (𝓝 x₀)) (hwk_lim : Tendsto wk atTop (𝓝 y₀))
    (hU_lim : Tendsto (fun k ↦ U (zk k)) atTop (𝓝 (U x₀)))
    (hV_lim : Tendsto (fun k ↦ V (wk k)) atTop (𝓝 (V y₀)))
    (hjet_u : ∀ k, (pk k, Xk k) ∈ closedUpperSemijet (Ioo 0 R) (fun x ↦ U x - (x - x₀) ^ 4) (zk k))
    (hjet_v : ∀ k, (pk k, Yk k) ∈ closedLowerSemijet (Ioo 0 R) (fun y ↦ V y + (y - y₀) ^ 4) (wk k))
    (hquad_k : ∀ k (v w : ℝ), -3 * α * (v ^ 2 + w ^ 2) ≤ (Xk k 1) * v ^ 2 - (Yk k 1) * w ^ 2 ∧
      (Xk k 1) * v ^ 2 - (Yk k 1) * w ^ 2 ≤ 3 * α * (v - w) ^ 2) :
    ∃ X Y : ℝ,
      (α * (x₀ - y₀), X • ContinuousLinearMap.id ℝ ℝ) ∈ closedUpperSemijet (Ioo 0 R) U x₀ ∧
      (α * (x₀ - y₀), Y • ContinuousLinearMap.id ℝ ℝ) ∈ closedLowerSemijet (Ioo 0 R) V y₀ ∧
      ∀ v w : ℝ, -3 * α * (v ^ 2 + w ^ 2) ≤ X * v ^ 2 - Y * w ^ 2 ∧
        X * v ^ 2 - Y * w ^ 2 ≤ 3 * α * (v - w) ^ 2 := by
  have hXY_mem : ∀ k : ℕ, (Xk k 1, Yk k 1) ∈ Icc (-3 * α) (3 * α) ×ˢ Icc (-3 * α) (3 * α) :=
    fun k ↦ by
      have h10 := hquad_k k 1 0; have h01 := hquad_k k 0 1
      simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        mul_one, mul_zero, sub_zero, zero_add, zero_sub] at h10 h01
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨⟨X, Y⟩, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hXY_mem
  have hX1_lim : Tendsto (fun m : ℕ ↦ Xk (φ m) 1) atTop (𝓝 X) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hY1_lim : Tendsto (fun m : ℕ ↦ Yk (φ m) 1) atTop (𝓝 Y) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hjet_U : ∀ k : ℕ, (pk k + 4 * (zk k - x₀) ^ 3,
      Xk k + (12 * (zk k - x₀) ^ 2) • ContinuousLinearMap.id ℝ ℝ) ∈
        closedUpperSemijet (Ioo 0 R) U (zk k) := fun k ↦ by
    have h := mem_closedUpperSemijet_add_quartic (x₀ := x₀) (hjet_u k)
    rwa [show (fun y ↦ U y - (y - x₀) ^ 4 + (y - x₀) ^ 4) = U from funext fun y ↦ by ring] at h
  have hjet_V : ∀ k : ℕ, (pk k - 4 * (wk k - y₀) ^ 3,
      Yk k - (12 * (wk k - y₀) ^ 2) • ContinuousLinearMap.id ℝ ℝ) ∈
        closedLowerSemijet (Ioo 0 R) V (wk k) := fun k ↦ by
    have h := mem_closedLowerSemijet_sub_quartic (y₀ := y₀) (hjet_v k)
    rwa [show (fun z ↦ V z + (z - y₀) ^ 4 - (z - y₀) ^ 4) = V from funext fun z ↦ by ring] at h
  have hz_diff := (hzk_lim.comp hφ_mono.tendsto_atTop).sub (tendsto_const_nhds (x := x₀))
  have hw_diff := (hwk_lim.comp hφ_mono.tendsto_atTop).sub (tendsto_const_nhds (x := y₀))
  have hp_lim : Tendsto (fun m ↦ pk (φ m) + 4 * (zk (φ m) - x₀) ^ 3)
      atTop (𝓝 (α * (x₀ - y₀))) := by
    rw [show α * (x₀ - y₀) = α * (x₀ - y₀) + 4 * (x₀ - x₀) ^ 3 by ring]
    exact (hpk_lim.comp hφ_mono.tendsto_atTop).add ((hz_diff.pow 3).const_mul 4)
  have hq_lim : Tendsto (fun m ↦ pk (φ m) - 4 * (wk (φ m) - y₀) ^ 3)
      atTop (𝓝 (α * (x₀ - y₀))) := by
    rw [show α * (x₀ - y₀) = α * (x₀ - y₀) - 4 * (y₀ - y₀) ^ 3 by ring]
    exact (hpk_lim.comp hφ_mono.tendsto_atTop).sub ((hw_diff.pow 3).const_mul 4)
  have hX_op_lim := tendsto_clm_add_smul_id hX1_lim (by
    rw [show (0 : ℝ) = 12 * (x₀ - x₀) ^ 2 by ring]; exact (hz_diff.pow 2).const_mul 12)
  have hY_op_lim : Tendsto (fun m ↦ Yk (φ m) - (12 * (wk (φ m) - y₀) ^ 2) •
      ContinuousLinearMap.id ℝ ℝ) atTop (𝓝 (Y • ContinuousLinearMap.id ℝ ℝ)) := by
    convert tendsto_clm_add_smul_id hY1_lim (by
      rw [show (0 : ℝ) = -(12 * (y₀ - y₀) ^ 2) by ring]
      exact ((hw_diff.pow 2).const_mul 12).neg) using 2
    ext; simp [sub_eq_add_neg]
  refine ⟨X, Y,
    closedUpperSemijet_diagonal hx₀ (fun m ↦ hjet_U (φ m))
      (hzk_lim.comp hφ_mono.tendsto_atTop) (hU_lim.comp hφ_mono.tendsto_atTop) hp_lim hX_op_lim,
    closedLowerSemijet_diagonal hy₀ (fun m ↦ hjet_V (φ m))
      (hwk_lim.comp hφ_mono.tendsto_atTop) (hV_lim.comp hφ_mono.tendsto_atTop) hq_lim hY_op_lim,
    fun v w ↦ ?_⟩
  have hlim_quad : Tendsto (fun m ↦ Xk (φ m) 1 * v ^ 2 - Yk (φ m) 1 * w ^ 2) atTop
      (𝓝 (X * v ^ 2 - Y * w ^ 2)) :=
    (hX1_lim.mul tendsto_const_nhds).sub (hY1_lim.mul tendsto_const_nhds)
  exact ⟨ge_of_tendsto hlim_quad (.of_forall fun m ↦ (hquad_k (φ m) v w).1),
    le_of_tendsto hlim_quad (.of_forall fun m ↦ (hquad_k (φ m) v w).2)⟩

/-- **Non-local Crandall–Ishii lemma** (`\label{eq:ishii_matrix}`): if `U` is bounded and upper
semicontinuous on `[0, ∞)`, `V` is bounded and lower semicontinuous on `[0, ∞)`, and `(x₀, y₀)`
in `(0, R)^2` maximizes `(x, y) ↦ U x - V y - (α / 2) * (x - y) ^ 2` on `[0, R]^2`, then there
exist real second derivatives `X, Y : ℝ` satisfying the coupled closed semijet memberships at
`x₀, y₀` with first derivative `α * (x₀ - y₀)` and `-3α(v^2 + w^2) ≤ X v^2 - Y w^2 ≤ 3α(v - w)^2`.
-/
theorem nonlocal_ishii_lemma {U V : ℝ → ℝ}
    (hU_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |U u| ≤ M)
    (hV_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |V u| ≤ M)
    (hU_usc : UpperSemicontinuousOn U (Ici 0))
    (hV_lsc : LowerSemicontinuousOn V (Ici 0))
    {α R x₀ y₀ : ℝ} (hα : 0 < α) (hR : 0 < R) (hx₀ : x₀ ∈ Ioo 0 R) (hy₀ : y₀ ∈ Ioo 0 R)
    (hmax : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      U x - V y - (α / 2) * (x - y) ^ 2 ≤ U x₀ - V y₀ - (α / 2) * (x₀ - y₀) ^ 2) :
    ∃ X Y : ℝ,
      (α * (x₀ - y₀), X • ContinuousLinearMap.id ℝ ℝ) ∈ closedUpperSemijet (Ioo 0 R) U x₀ ∧
      (α * (x₀ - y₀), Y • ContinuousLinearMap.id ℝ ℝ) ∈ closedLowerSemijet (Ioo 0 R) V y₀ ∧
      ∀ v w : ℝ, -3 * α * (v ^ 2 + w ^ 2) ≤ X * v ^ 2 - Y * w ^ 2 ∧
        X * v ^ 2 - Y * w ^ 2 ≤ 3 * α * (v - w) ^ 2 := by
  obtain ⟨MU, hMU⟩ := hU_bdd; obtain ⟨MV, hMV⟩ := hV_bdd
  set M : ℝ := max MU MV + R ^ 4 + 1
  have hpow4_nn : ∀ t : ℝ, 0 ≤ t ^ 4 := fun t ↦ by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]; exact sq_nonneg _
  set u₁ : ℝ → ℝ := fun x ↦ U x - (x - x₀) ^ 4; set v₁ : ℝ → ℝ := fun y ↦ V y + (y - y₀) ^ 4
  have hu₁_usc : UpperSemicontinuousOn u₁ (Ici 0) := by
    simpa [u₁, sub_eq_add_neg] using hU_usc.add
      (((continuous_id.sub continuous_const).pow 4).neg.continuousOn.upperSemicontinuousOn)
  have hv₁_lsc : LowerSemicontinuousOn v₁ (Ici 0) :=
    hV_lsc.add (((continuous_id.sub continuous_const).pow 4).continuousOn.lowerSemicontinuousOn)
  have hu₁_bdd : ∀ z ∈ Icc 0 R, |u₁ z| ≤ M := fun z hz ↦
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (hpow4_nn _)]
      linarith [hMU z hz.1, sub_pow_four_le hz hx₀, le_max_left MU MV])
  have hv₁_bdd : ∀ z ∈ Icc 0 R, |v₁ z| ≤ M := fun z hz ↦
    (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (hpow4_nn _)]
      linarith [hMV z hz.1, sub_pow_four_le hz hy₀, le_max_right MU MV])
  have hne : (Icc 0 R).Nonempty := ⟨0, left_mem_Icc.mpr hR.le⟩
  set d : ℝ := min (min x₀ (R - x₀)) (min y₀ (R - y₀))
  have hd_pos : 0 < d :=
    lt_min (lt_min hx₀.1 (sub_pos.mpr hx₀.2)) (lt_min hy₀.1 (sub_pos.mpr hy₀.2))
  have hball_x₀ : ball x₀ d ⊆ Ioo 0 R := ball_subset_Ioo (min_le_left _ _)
  have hball_y₀ : ball y₀ d ⊆ Ioo 0 R := ball_subset_Ioo (min_le_right _ _)
  set εs : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hεs_pos : ∀ k : ℕ, 0 < εs k := fun k ↦ by dsimp [εs]; positivity
  have hmax_ε : ∀ k : ℕ, ∃ xy ∈ Icc 0 R ×ˢ Icc 0 R, ∀ z ∈ Icc 0 R ×ˢ Icc 0 R,
      supConvOn (Icc 0 R) u₁ (εs k) z.1 - infConvOn (Icc 0 R) v₁ (εs k) z.2 -
          (α / 2) * (z.1 - z.2) ^ 2 ≤
        supConvOn (Icc 0 R) u₁ (εs k) xy.1 - infConvOn (Icc 0 R) v₁ (εs k) xy.2 -
          (α / 2) * (xy.1 - xy.2) ^ 2 := fun k ↦ by
    have hcu := continuous_supConvOn hne isCompact_Icc.isBounded (hεs_pos k)
      fun z hz ↦ (abs_le.mp (hu₁_bdd z hz)).2
    have hcv := continuous_infConvOn hne isCompact_Icc.isBounded (hεs_pos k)
      fun z hz ↦ (abs_le.mp (hv₁_bdd z hz)).1
    have hcont : Continuous (fun z : ℝ × ℝ ↦ supConvOn (Icc 0 R) u₁ (εs k) z.1 -
        infConvOn (Icc 0 R) v₁ (εs k) z.2 - (α / 2) * (z.1 - z.2) ^ 2) :=
      ((hcu.comp continuous_fst).sub (hcv.comp continuous_snd)).sub
        (continuous_const.mul ((continuous_fst.sub continuous_snd).pow 2))
    obtain ⟨xy, hxy, hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn (hne.prod hne)
      hcont.continuousOn
    exact ⟨xy, hxy, fun z hz ↦ hm hz⟩
  choose xys hxy_mem hxy_max using hmax_ε
  set xk : ℕ → ℝ := fun k ↦ (xys k).1; set yk : ℕ → ℝ := fun k ↦ (xys k).2
  choose x'k hx'_Icc hx'_eq using fun k : ℕ ↦
    exists_mem_eq_supConvOn_of_usc isCompact_Icc hne (hu₁_usc.mono Icc_subset_Ici_self)
      (εs k) (xk k)
  choose y'k hy'_Icc hy'_eq using fun k : ℕ ↦
    exists_mem_eq_infConvOn_of_lsc isCompact_Icc hne (hv₁_lsc.mono Icc_subset_Ici_self)
      (εs k) (yk k)
  have hsqrt_lim : Tendsto (fun k : ℕ ↦ Real.sqrt (4 * εs k * M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 4 * εs k * M) atTop (𝓝 0) := by
      simpa [εs] using ((tendsto_const_nhds (x := (4 : ℝ))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat).mul (tendsto_const_nhds (x := M))
    simpa using h1.sqrt
  have hquart_lim : Tendsto (fun k : ℕ ↦ 2 * α * R * Real.sqrt (4 * εs k * M)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * α * R)).mul hsqrt_lim
  have hq1 : ∀ k : ℕ, (x'k k - x₀) ^ 4 + (y'k k - y₀) ^ 4 ≤
      2 * α * R * Real.sqrt (4 * εs k * M) := fun k ↦
    (ishii_quartic_est (xk k) (yk k) (x'k k) (y'k k) hα (hεs_pos k) hx₀ hy₀
      (hxy_mem k).1 (hxy_mem k).2 (hx'_Icc k) (hy'_Icc k) hu₁_bdd hv₁_bdd hmax
      (hxy_max k (x₀, y₀) ⟨Ioo_subset_Icc_self hx₀, Ioo_subset_Icc_self hy₀⟩)
      (hx'_eq k) (hy'_eq k)).1
  have hx'_lim : Tendsto x'k atTop (𝓝 x₀) := tendsto_of_pow_four_tendsto_zero
    (squeeze_zero (fun _ ↦ hpow4_nn _) (fun k ↦ by linarith [hq1 k, hpow4_nn (y'k k - y₀)])
      hquart_lim)
  have hy'_lim : Tendsto y'k atTop (𝓝 y₀) := tendsto_of_pow_four_tendsto_zero
    (squeeze_zero (fun _ ↦ hpow4_nn _) (fun k ↦ by linarith [hq1 k, hpow4_nn (x'k k - x₀)])
      hquart_lim)
  have hxk_lim : Tendsto xk atTop (𝓝 x₀) := by
    have hdiff := squeeze_zero_norm (fun k ↦ by
      rw [Real.norm_eq_abs]; exact norm_sub_le_sqrt_of_eq_supConvOn (hεs_pos k) hu₁_bdd
        (hxy_mem k).1 (hx'_Icc k) (hx'_eq k)) hsqrt_lim
    simpa using hdiff.add hx'_lim
  have hyk_lim : Tendsto yk atTop (𝓝 y₀) := by
    have hdiff := squeeze_zero_norm (fun k ↦ by
      rw [Real.norm_eq_abs]; exact norm_sub_le_sqrt_of_eq_infConvOn (hεs_pos k) hv₁_bdd
        (hxy_mem k).2 (hy'_Icc k) (hy'_eq k)) hsqrt_lim
    simpa using hdiff.add hy'_lim
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hxk_lim (d / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hyk_lim (d / 4) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hsqrt_lim (d / 4) (by positivity)
  set K : ℕ := max N₁ (max N₂ N₃)
  have hstep : ∀ k : ℕ, ∃ (z w : ℝ) (X Y : ℝ →L[ℝ] ℝ), z ∈ Ioo 0 R ∧ w ∈ Ioo 0 R ∧
      supConvOn (Icc 0 R) u₁ (εs (k + K)) (xk (k + K)) =
        u₁ z - ‖xk (k + K) - z‖ ^ 2 / (2 * εs (k + K)) ∧
      infConvOn (Icc 0 R) v₁ (εs (k + K)) (yk (k + K)) =
        v₁ w + ‖yk (k + K) - w‖ ^ 2 / (2 * εs (k + K)) ∧
      (α * (xk (k + K) - yk (k + K)), X) ∈ closedUpperSemijet (Ioo 0 R) u₁ z ∧
      (α * (xk (k + K) - yk (k + K)), Y) ∈ closedLowerSemijet (Ioo 0 R) v₁ w ∧
      ∀ v w' : ℝ, -3 * α * (v ^ 2 + w' ^ 2) ≤ (X 1) * v ^ 2 - (Y 1) * w' ^ 2 ∧
        (X 1) * v ^ 2 - (Y 1) * w' ^ 2 ≤ 3 * α * (v - w') ^ 2 := fun k ↦
    ishii_lift_step (xk (k + K)) (yk (k + K)) hα hR (hεs_pos (k + K)) hd_pos hu₁_usc hv₁_lsc
      hu₁_bdd hv₁_bdd hball_x₀ hball_y₀
      (by simpa [Real.dist_eq] using hN₁ (k + K) (by omega))
      (by simpa [Real.dist_eq] using hN₂ (k + K) (by omega))
      (by simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hN₃ (k + K) (by omega))
      fun a ha b hb ↦ hxy_max (k + K) (a, b) ⟨ha, hb⟩
  choose zk wk Xk Yk hzk_Ioo hwk_Ioo hz_eq hw_eq hjet_u hjet_v hquad_k using hstep
  have hq2 : ∀ k : ℕ, (zk k - x₀) ^ 4 + (wk k - y₀) ^ 4 ≤
      2 * α * R * Real.sqrt (4 * εs (k + K) * M) ∧
      U x₀ - V y₀ - (α / 2) * (x₀ - y₀) ^ 2 ≤ U (zk k) - V (wk k) - (zk k - x₀) ^ 4 -
        (wk k - y₀) ^ 4 - (α / 2) * (xk (k + K) - yk (k + K)) ^ 2 := fun k ↦
    ishii_quartic_est (xk (k + K)) (yk (k + K)) (zk k) (wk k) hα (hεs_pos (k + K)) hx₀ hy₀
      (hxy_mem (k + K)).1 (hxy_mem (k + K)).2 (Ioo_subset_Icc_self (hzk_Ioo k))
      (Ioo_subset_Icc_self (hwk_Ioo k)) hu₁_bdd hv₁_bdd hmax
      (hxy_max (k + K) (x₀, y₀) ⟨Ioo_subset_Icc_self hx₀, Ioo_subset_Icc_self hy₀⟩)
      (hz_eq k) (hw_eq k)
  have hzk_lim : Tendsto zk atTop (𝓝 x₀) := tendsto_of_pow_four_tendsto_zero
    (squeeze_zero (fun _ ↦ hpow4_nn _) (fun k ↦ by
      dsimp only [Function.comp_apply]; linarith [(hq2 k).1, hpow4_nn (wk k - y₀)])
      (hquart_lim.comp (tendsto_add_atTop_nat K)))
  have hwk_lim : Tendsto wk atTop (𝓝 y₀) := tendsto_of_pow_four_tendsto_zero
    (squeeze_zero (fun _ ↦ hpow4_nn _) (fun k ↦ by
      dsimp only [Function.comp_apply]; linarith [(hq2 k).1, hpow4_nn (zk k - x₀)])
      (hquart_lim.comp (tendsto_add_atTop_nat K)))
  have hUV_ev : ∀ η > 0, ∀ᶠ k : ℕ in atTop, |U (zk k) - U x₀| < η ∧ |V (wk k) - V y₀| < η := by
    intro η hη
    have hevU : ∀ᶠ k : ℕ in atTop, U (zk k) < U x₀ + η / 2 :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzk_lim
        (.of_forall fun k ↦ (hzk_Ioo k).1.le)) (hU_usc x₀ hx₀.1.le (U x₀ + η / 2) (by linarith))
    have hevV : ∀ᶠ k : ℕ in atTop, V y₀ - η / 2 < V (wk k) :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hwk_lim
        (.of_forall fun k ↦ (hwk_Ioo k).1.le)) (hV_lsc y₀ hy₀.1.le (V y₀ - η / 2) (by linarith))
    have herr_lim : Tendsto (fun k : ℕ ↦ (zk k - x₀) ^ 4 + (wk k - y₀) ^ 4 +
        (α / 2) * ((xk (k + K) - yk (k + K)) ^ 2 - (x₀ - y₀) ^ 2)) atTop (𝓝 0) := by
      have hxy := ((hxk_lim.comp (tendsto_add_atTop_nat K)).sub
        (hyk_lim.comp (tendsto_add_atTop_nat K))).pow 2
      rw [show (0 : ℝ) = (x₀ - x₀) ^ 4 + (y₀ - y₀) ^ 4 +
        (α / 2) * ((x₀ - y₀) ^ 2 - (x₀ - y₀) ^ 2) by ring]
      exact (((hzk_lim.sub (tendsto_const_nhds (x := x₀))).pow 4).add
        ((hwk_lim.sub (tendsto_const_nhds (x := y₀))).pow 4)).add
        ((tendsto_const_nhds (x := α / 2)).mul (hxy.sub (tendsto_const_nhds (x := (x₀ - y₀) ^ 2))))
    filter_upwards [hevU, hevV, Metric.tendsto_nhds.mp herr_lim (η / 2) (half_pos hη)]
      with k hUk hVk hEk
    rw [Real.dist_eq, sub_zero, abs_lt] at hEk; have hbk := (hq2 k).2; rw [abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ishii_semijet_limit hx₀ hy₀
    (((hxk_lim.comp (tendsto_add_atTop_nat K)).sub
      (hyk_lim.comp (tendsto_add_atTop_nat K))).const_mul α)
    hzk_lim hwk_lim
    (Metric.tendsto_nhds.mpr fun η hη ↦ (hUV_ev η hη).mono fun k hk ↦ by
      simpa [Real.dist_eq] using hk.1)
    (Metric.tendsto_nhds.mpr fun η hη ↦ (hUV_ev η hη).mono fun k hk ↦ by
      simpa [Real.dist_eq] using hk.2)
    hjet_u hjet_v hquad_k

/-! ### Section 3: Comparison Principle (Theorem 4) -/

private lemma comparison_limit_integral_ineq (p : ModelParams) {U V : ℝ → ℝ}
    {M₀ M_sup R xhat : ℝ} {xk yk αk : ℕ → ℝ} {φ : ℕ → ℕ}
    (hU_M₀ : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M₀) (hV_M₀ : ∀ u : ℝ, 0 ≤ u → |V u| ≤ M₀)
    (hU_usc : UpperSemicontinuousOn U (Ici 0)) (hV_lsc : LowerSemicontinuousOn V (Ici 0))
    (hU_sub : IsViscositySubsolution p U) (hV_sup : IsViscositySupersolution p V)
    (hR_pos : 0 < R) (hαk_pos : ∀ k : ℕ, 0 < αk k)
    (hxy_mem : ∀ k : ℕ, (xk k, yk k) ∈ Icc 0 R ×ˢ Icc 0 R)
    (hxy_max : ∀ k : ℕ, ∀ z ∈ Icc 0 R ×ˢ Icc 0 R, U z.1 - V z.2 - (αk k / 2) * (z.1 - z.2) ^ 2 ≤
      U (xk k) - V (yk k) - (αk k / 2) * (xk k - yk k) ^ 2)
    (hM_le_k : ∀ k : ℕ, M_sup ≤ U (xk k) - V (yk k) - (αk k / 2) * (xk k - yk k) ^ 2)
    (hxhat_Ioo : xhat ∈ Ioo 0 R) (hxφ_lim : Tendsto (fun j : ℕ ↦ xk (φ j)) atTop (𝓝 xhat))
    (hyφ_lim : Tendsto (fun j : ℕ ↦ yk (φ j)) atTop (𝓝 xhat))
    (hα_diff_lim : Tendsto (fun j : ℕ ↦ αk (φ j) * (xk (φ j) - yk (φ j)) ^ 2) atTop (𝓝 0)) :
    0 ≤ ∫ z in Ioi (0 : ℝ), (U (xhat + z) - V (xhat + z) - M_sup) ∂p.jumpMeasure := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((hxφ_lim.eventually (isOpen_Ioo.mem_nhds hxhat_Ioo)).and
    (hyφ_lim.eventually (isOpen_Ioo.mem_nhds hxhat_Ioo)))
  have hineq_j : ∀ j : ℕ,
      0 ≤ (p.σ ^ 2 / 2) * (3 * αk (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2) +
        p.a * (αk (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2) - p.lam * M_sup +
        p.lam * ∫ z in Ioi (0 : ℝ),
          (U (xk (φ (j + J)) + z) - V (yk (φ (j + J)) + z)) ∂p.jumpMeasure := fun j ↦ by
    set m : ℕ := φ (j + J); obtain ⟨hxm, hym⟩ := hJ (j + J) (Nat.le_add_left J j)
    obtain ⟨X, Y, hX, hY, hmat⟩ := nonlocal_ishii_lemma ⟨M₀, hU_M₀⟩ ⟨M₀, hV_M₀⟩ hU_usc hV_lsc
      (hαk_pos m) hR_pos hxm hym fun x hx y hy ↦ hxy_max m (x, y) ⟨hx, hy⟩
    have hsub_ineq := closedUpperSemijet_ide_ineq p ⟨M₀, hU_M₀⟩ hU_usc hU_sub hxm.1 hX
    have hsup_ineq := closedLowerSemijet_ide_ineq p ⟨M₀, hV_M₀⟩ hV_lsc hV_sup hym.1 hY
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at hsub_ineq
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at hsup_ineq
    have hint_sub : ∫ z in Ioi (0 : ℝ), (U (xk m + z) - V (yk m + z)) ∂p.jumpMeasure =
        (∫ z in Ioi (0 : ℝ), U (xk m + z) ∂p.jumpMeasure) -
          ∫ z in Ioi (0 : ℝ), V (yk m + z) ∂p.jumpMeasure :=
      integral_sub (integrableOn_Ioi_of_usc p hxm.1.le hU_M₀ hU_usc)
        (integrableOn_Ioi_of_lsc p hym.1.le hV_M₀ hV_lsc)
    have hσ_le : (p.σ ^ 2 / 2) * (xk m ^ 2 * X - yk m ^ 2 * Y) ≤
        (p.σ ^ 2 / 2) * (3 * αk m * (xk m - yk m) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [(hmat (xk m) (yk m)).2]) (by positivity)
    have hUV_ge : M_sup ≤ U (xk m) - V (yk m) := by
      have hq : 0 ≤ (αk m / 2) * (xk m - yk m) ^ 2 := by have := hαk_pos m; positivity
      linarith [hM_le_k m]
    have hlam_le : -(p.lam * (U (xk m) - V (yk m))) ≤ -(p.lam * M_sup) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hUV_ge p.lam_pos.le)
    have hdrift : (p.a * xk m - p.c) * (αk m * (xk m - yk m)) -
        (p.a * yk m - p.c) * (αk m * (xk m - yk m)) = p.a * (αk m * (xk m - yk m) ^ 2) := by ring
    rw [hint_sub]; linarith
  set f : ℕ → ℝ → ℝ := fun j z ↦ U (xk (φ (j + J)) + z) - V (yk (φ (j + J)) + z)
  set g : ℝ → ℝ := fun z ↦ U (xhat + z) - V (xhat + z)
  have hf_int : ∀ j : ℕ, IntegrableOn (f j) (Ioi (0 : ℝ)) p.jumpMeasure := fun j ↦
    (integrableOn_Ioi_of_usc p (hxy_mem (φ (j + J))).1.1 hU_M₀ hU_usc).sub
      (integrableOn_Ioi_of_lsc p (hxy_mem (φ (j + J))).2.1 hV_M₀ hV_lsc)
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) p.jumpMeasure :=
    (integrableOn_Ioi_of_usc p hxhat_Ioo.1.le hU_M₀ hU_usc).sub
      (integrableOn_Ioi_of_lsc p hxhat_Ioo.1.le hV_M₀ hV_lsc)
  have hf_bdd : ∀ j : ℕ, ∀ z ∈ Ioi (0 : ℝ), |f j z| ≤ 2 * M₀ := fun j z hz ↦
    ((abs_sub _ _).trans (add_le_add (hU_M₀ _ (add_nonneg (hxy_mem (φ (j + J))).1.1 hz.le))
      (hV_M₀ _ (add_nonneg (hxy_mem (φ (j + J))).2.1 hz.le)))).trans_eq (by ring)
  have hg_bdd : ∀ z ∈ Ioi (0 : ℝ), |g z| ≤ 2 * M₀ := fun z hz ↦
    ((abs_sub _ _).trans (add_le_add (hU_M₀ _ (add_nonneg hxhat_Ioo.1.le hz.le))
      (hV_M₀ _ (add_nonneg hxhat_Ioo.1.le hz.le)))).trans_eq (by ring)
  have hlimsup_pt : ∀ z ∈ Ioi (0 : ℝ), Filter.limsup (fun j : ℕ ↦ f j z) atTop ≤ g z :=
    fun z hz ↦ by
      have hpos : 0 < xhat + z := add_pos hxhat_Ioo.1 hz
      have hb_lo : IsBoundedUnder (· ≥ ·) atTop (fun j : ℕ ↦ f j z) :=
        ⟨-(2 * M₀), eventually_atTop.mpr ⟨0, fun j _ ↦ (abs_le.mp (hf_bdd j z hz)).1⟩⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hevU : ∀ᶠ j : ℕ in atTop, U (xk (φ (j + J)) + z) < U (xhat + z) + ε / 2 :=
        ((hxφ_lim.comp (tendsto_add_atTop_nat J)).add tendsto_const_nhds).eventually
          (by have h := hU_usc (xhat + z) hpos.le (U (xhat + z) + ε / 2) (by linarith)
              rwa [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hpos)] at h)
      have hevV : ∀ᶠ j : ℕ in atTop, V (xhat + z) - ε / 2 < V (yk (φ (j + J)) + z) :=
        ((hyφ_lim.comp (tendsto_add_atTop_nat J)).add tendsto_const_nhds).eventually
          (by have h := hV_lsc (xhat + z) hpos.le (V (xhat + z) - ε / 2) (by linarith)
              rwa [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hpos)] at h)
      exact Filter.limsup_le_of_le hb_lo.isCoboundedUnder_le
        ((hevU.and hevV).mono fun j ⟨h1, h2⟩ ↦ show f j z ≤ g z + ε by dsimp [f, g]; linarith)
  have hint_limsup := limsup_setIntegral_Ioi_le p hf_int hg_int hf_bdd hg_bdd hlimsup_pt
  have hμ_real : (p.jumpMeasure.restrict (Ioi (0 : ℝ))).real univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, jumpMeasure_Ioi_eq_one p]; simp
  have hlim_ineq : 0 ≤ -p.lam * M_sup + p.lam * ∫ z in Ioi (0 : ℝ), g z ∂p.jumpMeasure := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hrem_lim : Tendsto (fun j : ℕ ↦
        (p.σ ^ 2 / 2) * (3 * (αk (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2)) +
          p.a * (αk (φ (j + J)) * (xk (φ (j + J)) - yk (φ (j + J))) ^ 2)) atTop (𝓝 0) := by
      have h0 := hα_diff_lim.comp (tendsto_add_atTop_nat J)
      simpa using ((h0.const_mul 3).const_mul (p.σ ^ 2 / 2)).add (h0.const_mul p.a)
    have hev_rem := (Metric.tendsto_nhds.mp hrem_lim (ε / 2) (half_pos hε)).mono fun j hj ↦ by
      rw [Real.dist_eq, sub_zero, abs_lt] at hj; exact hj.2
    have hbdd_int_up : IsBoundedUnder (· ≤ ·) atTop
        (fun j : ℕ ↦ ∫ z in Ioi (0 : ℝ), f j z ∂p.jumpMeasure) :=
      ⟨2 * M₀, eventually_atTop.mpr ⟨0, fun j _ ↦ show
        ∫ z in Ioi (0 : ℝ), f j z ∂p.jumpMeasure ≤ 2 * M₀ by
        calc ∫ z in Ioi (0 : ℝ), f j z ∂p.jumpMeasure
              ≤ ∫ _ : ℝ, (2 * M₀) ∂(p.jumpMeasure.restrict (Ioi 0)) :=
                integral_mono_ae (hf_int j) (integrableOn_const
                  (hs := measure_ne_top p.jumpMeasure _) (hC := ENNReal.coe_ne_top))
                  ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦
                    (abs_le.mp (hf_bdd j z hz)).2)
            _ = 2 * M₀ := by simp [integral_const, hμ_real]⟩⟩
    have hev_int : ∀ᶠ j : ℕ in atTop, ∫ z in Ioi (0 : ℝ), f j z ∂p.jumpMeasure <
        (∫ z in Ioi (0 : ℝ), g z ∂p.jumpMeasure) + ε / (2 * p.lam) :=
      eventually_lt_of_limsup_lt (by linarith [div_pos hε (mul_pos zero_lt_two p.lam_pos)])
        hbdd_int_up
    obtain ⟨j, hj1, hj2⟩ := (hev_rem.and hev_int).exists
    have hmul : p.lam * ((∫ z in Ioi (0 : ℝ), g z ∂p.jumpMeasure) + ε / (2 * p.lam)) =
        p.lam * (∫ z in Ioi (0 : ℝ), g z ∂p.jumpMeasure) + ε / 2 := by
      field_simp [p.lam_pos.ne']
    have hj_mul : p.lam * ∫ z in Ioi (0 : ℝ), f j z ∂p.jumpMeasure <
        p.lam * (∫ z in Ioi (0 : ℝ), g z ∂p.jumpMeasure) + ε / 2 := by
      linarith [mul_lt_mul_of_pos_left hj2 p.lam_pos]
    linarith [hineq_j j]
  have heq : ∫ z in Ioi (0 : ℝ), (g z - M_sup) ∂p.jumpMeasure =
      (∫ z in Ioi (0 : ℝ), g z ∂p.jumpMeasure) - M_sup := by
    rw [integral_sub hg_int (integrableOn_const (hs := measure_ne_top p.jumpMeasure _)
      (hC := ENNReal.coe_ne_top)), integral_const, hμ_real, smul_eq_mul, one_mul]
  linarith [nonneg_of_mul_nonneg_left
    (by linarith : 0 ≤ (-M_sup + ∫ z in Ioi (0 : ℝ), g z ∂p.jumpMeasure) * p.lam) p.lam_pos]

private lemma fullPositiveSupport_jump_contradiction (p : ModelParams)
    (hsupp : p.HasFullPositiveSupport) {U V : ℝ → ℝ} {M₀ M_sup R xhat : ℝ}
    (hU_M₀ : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M₀) (hV_M₀ : ∀ u : ℝ, 0 ≤ u → |V u| ≤ M₀)
    (hU_usc : UpperSemicontinuousOn U (Ici 0)) (hV_lsc : LowerSemicontinuousOn V (Ici 0))
    (hM_sup_pos : 0 < M_sup) (hR_pos : 0 < R) (hxhat_pos : 0 < xhat)
    (h_le_M_sup : ∀ u : ℝ, 0 ≤ u → U u - V u ≤ M_sup)
    (hR_lt : U (xhat + R) - V (xhat + R) < M_sup / 2)
    (hint_sub : 0 ≤ ∫ z in Ioi (0 : ℝ), (U (xhat + z) - V (xhat + z) - M_sup) ∂p.jumpMeasure) :
    False := by
  have hUV_int : IntegrableOn (fun z : ℝ ↦ U (xhat + z) - V (xhat + z))
      (Ioi (0 : ℝ)) p.jumpMeasure :=
    (integrableOn_Ioi_of_usc p hxhat_pos.le hU_M₀ hU_usc).sub
      (integrableOn_Ioi_of_lsc p hxhat_pos.le hV_M₀ hV_lsc)
  have hUV_usc : UpperSemicontinuousOn (fun u : ℝ ↦ U u - V u) (Ici 0) := by
    simpa [sub_eq_add_neg] using hU_usc.add hV_lsc.neg
  have hpos_xR : 0 < xhat + R := add_pos hxhat_pos hR_pos
  have hg_usc : UpperSemicontinuousAt (fun z : ℝ ↦ U (xhat + z) - V (xhat + z) - M_sup) R :=
    fun c hc ↦ by
      have h := hUV_usc (xhat + R) hpos_xR.le (c + M_sup) (by linarith)
      rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hpos_xR)] at h
      have ht : ContinuousAt (fun z : ℝ ↦ xhat + z) R := continuousAt_const.add continuousAt_id
      exact (ht.eventually h).mono fun z hz ↦ by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hg_usc (-M_sup / 4) (by linarith))
  set δ : ℝ := min δ₁ (R / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hR_pos)
  set I : Set ℝ := Ioo (R - δ) (R + δ)
  have hI_pos : 0 < R - δ := by linarith [min_le_right δ₁ (R / 2)]
  have hint_neg : ∫ z in Ioi (0 : ℝ), (U (xhat + z) - V (xhat + z) - M_sup) ∂p.jumpMeasure ≤
      ∫ z in Ioi (0 : ℝ), I.indicator (fun _ : ℝ ↦ -M_sup / 4) z ∂p.jumpMeasure := by
    refine setIntegral_mono_on (hUV_int.sub (integrableOn_const
      (hs := measure_ne_top p.jumpMeasure _) (hC := ENNReal.coe_ne_top)))
      ((integrableOn_const (hs := measure_ne_top p.jumpMeasure _)
        (hC := ENNReal.coe_ne_top)).indicator measurableSet_Ioo) measurableSet_Ioi fun z hz ↦ ?_
    by_cases hzI : z ∈ I
    · rw [indicator_of_mem hzI]
      exact (hδ₁ (y := z) (by rw [Real.dist_eq, abs_lt]; have := min_le_left δ₁ (R / 2)
                              exact ⟨by linarith [hzI.1], by linarith [hzI.2]⟩)).le
    · rw [indicator_of_notMem hzI]
      linarith [h_le_M_sup (xhat + z) (add_nonneg hxhat_pos.le (le_of_lt hz))]
  have hint_ind : ∫ z in Ioi (0 : ℝ), I.indicator (fun _ : ℝ ↦ -M_sup / 4) z ∂p.jumpMeasure =
      (-M_sup / 4) * p.jumpMeasure.real I := by
    rw [← integral_indicator measurableSet_Ioi, indicator_indicator,
      inter_eq_self_of_subset_right (fun z (hz : z ∈ I) ↦ lt_trans hI_pos hz.1),
      integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_comm]
  rw [ModelParams.hasFullPositiveSupport_def] at hsupp
  have hI_meas_pos : 0 < p.jumpMeasure.real I := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hsupp (R - δ) (R + δ) hI_pos (by linarith)).ne'
      (measure_ne_top p.jumpMeasure _)
  linarith [hint_ind ▸ hint_neg, mul_neg_of_neg_of_pos (by linarith : -M_sup / 4 < 0) hI_meas_pos]

/-- **Comparison principle** (`\label{thm:comparison}`): if `p` has full positive jump
support, `U` is a bounded upper semicontinuous viscosity subsolution and `V` is a bounded lower
semicontinuous viscosity supersolution on `[0, ∞)` satisfying `U 0 ≤ V 0` and
`limsup_{u → ∞} (U u - V u) ≤ 0`, then `U u ≤ V u` for all `u ≥ 0`. -/
theorem comparison_principle (p : ModelParams) (hsupp : p.HasFullPositiveSupport)
    {U V : ℝ → ℝ}
    (hU_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |U u| ≤ M)
    (hV_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |V u| ≤ M)
    (hU_usc : UpperSemicontinuousOn U (Ici 0))
    (hV_lsc : LowerSemicontinuousOn V (Ici 0))
    (hU_sub : IsViscositySubsolution p U)
    (hV_sup : IsViscositySupersolution p V)
    (h0 : U 0 ≤ V 0)
    (hinf : Filter.limsup (fun u : ℝ ↦ U u - V u) atTop ≤ 0) :
    ∀ u : ℝ, 0 ≤ u → U u ≤ V u := by
  by_contra hnot; push Not at hnot
  obtain ⟨u₀, hu₀_nn, hu₀_gt⟩ := hnot
  obtain ⟨MU, hMU⟩ := hU_bdd; obtain ⟨MV, hMV⟩ := hV_bdd
  set M₀ : ℝ := max (max MU MV) 1
  have hU_M₀ : ∀ u : ℝ, 0 ≤ u → |U u| ≤ M₀ := fun u hu ↦
    (hMU u hu).trans ((le_max_left MU MV).trans (le_max_left _ 1))
  have hV_M₀ : ∀ u : ℝ, 0 ≤ u → |V u| ≤ M₀ := fun u hu ↦
    (hMV u hu).trans ((le_max_right MU MV).trans (le_max_left _ 1))
  set M_sup : ℝ := sSup ((fun u : ℝ ↦ U u - V u) '' Ici 0)
  have h_bddAbove : BddAbove ((fun u : ℝ ↦ U u - V u) '' Ici 0) :=
    ⟨2 * M₀, fun _ h ↦ by
      rcases h with ⟨u, hu, rfl⟩
      linarith [(abs_le.mp (hU_M₀ u hu)).2, (abs_le.mp (hV_M₀ u hu)).1]⟩
  have h_img_ne : ((fun u : ℝ ↦ U u - V u) '' Ici 0).Nonempty := ⟨U u₀ - V u₀, u₀, hu₀_nn, rfl⟩
  have hM_sup_pos : 0 < M_sup :=
    lt_of_lt_of_le (sub_pos.mpr hu₀_gt) (le_csSup h_bddAbove ⟨u₀, hu₀_nn, rfl⟩)
  have h_le_M_sup : ∀ u : ℝ, 0 ≤ u → U u - V u ≤ M_sup := fun u hu ↦
    le_csSup h_bddAbove ⟨u, hu, rfl⟩
  have h_bdd_atTop : IsBoundedUnder (· ≤ ·) atTop (fun u : ℝ ↦ U u - V u) :=
    ⟨2 * M₀, eventually_atTop.mpr ⟨0, fun u hu ↦ show U u - V u ≤ 2 * M₀ by
      linarith [(abs_le.mp (hU_M₀ u hu)).2, (abs_le.mp (hV_M₀ u hu)).1]⟩⟩
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt (by linarith :
    Filter.limsup (fun u ↦ U u - V u) atTop < M_sup / 2) h_bdd_atTop)
  set R : ℝ := max R₁ 1
  have hR_pos : 0 < R := by linarith [le_max_right R₁ 1]
  have hR_lt : ∀ u : ℝ, R ≤ u → U u - V u < M_sup / 2 := fun u hu ↦
    hR₁ u ((le_max_left R₁ 1).trans hu)
  obtain ⟨_, ⟨u₁, hu₁_nn, rfl⟩, hu₁_gt⟩ := exists_lt_of_lt_csSup h_img_ne (half_lt_self hM_sup_pos)
  have hu₁_lt_R : u₁ < R := by by_contra hle; push Not at hle; linarith [hR_lt u₁ hle]
  have hUV_usc : UpperSemicontinuousOn (fun u : ℝ ↦ U u - V u) (Ici 0) := by
    simpa [sub_eq_add_neg] using hU_usc.add hV_lsc.neg
  have hIcc_ne : (Icc 0 R).Nonempty := ⟨0, left_mem_Icc.mpr hR_pos.le⟩
  obtain ⟨u_star, hu_star_mem, hu_star_max⟩ :=
    (hUV_usc.mono Icc_subset_Ici_self).exists_isMaxOn hIcc_ne isCompact_Icc
  have hu_star_eq : U u_star - V u_star = M_sup := by
    refine le_antisymm (h_le_M_sup u_star hu_star_mem.1) (csSup_le h_img_ne ?_)
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt u R with hle | hgt
    · exact hu_star_max ⟨hu, hle⟩
    · exact (hR_lt u hgt.le).le.trans (hu₁_gt.le.trans (hu_star_max ⟨hu₁_nn, hu₁_lt_R.le⟩))
  have hmax_step : ∀ k : ℕ, ∃ xy ∈ Icc 0 R ×ˢ Icc 0 R, ∀ z ∈ Icc 0 R ×ˢ Icc 0 R,
      U z.1 - V z.2 - (((k : ℝ) + 1) / 2) * (z.1 - z.2) ^ 2 ≤
        U xy.1 - V xy.2 - (((k : ℝ) + 1) / 2) * (xy.1 - xy.2) ^ 2 := fun k ↦ by
    have h1 : UpperSemicontinuousOn (fun z : ℝ × ℝ ↦ U z.1) (Icc 0 R ×ˢ Icc 0 R) :=
      fun z hz c hc ↦ ((continuous_fst.continuousWithinAt (s := Icc 0 R ×ˢ Icc 0 R)
        (x := z)).tendsto_nhdsWithin (fun _ hw ↦ hw.1.1)) (hU_usc z.1 hz.1.1 c hc)
    have h2 : UpperSemicontinuousOn (fun z : ℝ × ℝ ↦ -(V z.2)) (Icc 0 R ×ˢ Icc 0 R) :=
      fun z hz c hc ↦ ((continuous_snd.continuousWithinAt (s := Icc 0 R ×ˢ Icc 0 R)
        (x := z)).tendsto_nhdsWithin (fun _ hw ↦ hw.2.1)) (hV_lsc.neg z.2 hz.2.1 c hc)
    have hobj : UpperSemicontinuousOn
        (fun z : ℝ × ℝ ↦ U z.1 - V z.2 - (((k : ℝ) + 1) / 2) * (z.1 - z.2) ^ 2)
        (Icc 0 R ×ˢ Icc 0 R) := by
      simpa [sub_eq_add_neg, add_assoc] using h1.add (h2.add ((continuous_const.mul
        ((continuous_fst.sub continuous_snd).pow 2)).neg.continuousOn.upperSemicontinuousOn))
    obtain ⟨xy, hxy, hm⟩ := hobj.exists_isMaxOn (hIcc_ne.prod hIcc_ne)
      (isCompact_Icc.prod isCompact_Icc)
    exact ⟨xy, hxy, fun z hz ↦ hm hz⟩
  choose xys hxy_mem hxy_max using hmax_step
  set xk : ℕ → ℝ := fun k ↦ (xys k).1; set yk : ℕ → ℝ := fun k ↦ (xys k).2
  set αk : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hαk_pos : ∀ k : ℕ, 0 < αk k := fun k ↦ by dsimp [αk]; positivity
  have hM_le_k : ∀ k : ℕ, M_sup ≤ U (xk k) - V (yk k) - (αk k / 2) * (xk k - yk k) ^ 2 :=
    fun k ↦ by
      simpa [hu_star_eq, αk, xk, yk] using hxy_max k (u_star, u_star) ⟨hu_star_mem, hu_star_mem⟩
  have hdiff_lim : Tendsto (fun k : ℕ ↦ xk k - yk k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hlim : Tendsto (fun k : ℕ ↦ 4 * M₀ / αk k) atTop (𝓝 0) := by
      simpa [αk, div_eq_mul_inv] using
        (tendsto_const_nhds (x := 4 * M₀)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩; have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) (hαk_pos k).le)] at h1
    have hsq_le : (xk k - yk k) ^ 2 ≤ 4 * M₀ / αk k := by
      rw [le_div_iff₀ (hαk_pos k)]
      linarith [hM_le_k k, (abs_le.mp (hU_M₀ (xk k) (hxy_mem k).1.1)).2,
        (abs_le.mp (hV_M₀ (yk k) (hxy_mem k).2.1)).1]
    rw [Real.dist_eq, sub_zero]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((sq_abs (xk k - yk k)).symm ▸ hsq_le.trans_lt h1)
  obtain ⟨⟨xhat, yhat⟩, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hxy_mem
  have hxφ_lim : Tendsto (fun j : ℕ ↦ xk (φ j)) atTop (𝓝 xhat) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hyφ_lim : Tendsto (fun j : ℕ ↦ yk (φ j)) atTop (𝓝 yhat) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hyhat_eq : yhat = xhat := by
    have hsub := tendsto_nhds_unique (hdiff_lim.comp hφ_mono.tendsto_atTop) (hxφ_lim.sub hyφ_lim)
    linarith
  rw [hyhat_eq] at hyφ_lim
  have hxhat_mem : xhat ∈ Icc 0 R :=
    ⟨ge_of_tendsto hxφ_lim (.of_forall fun j ↦ (hxy_mem (φ j)).1.1),
      le_of_tendsto hxφ_lim (.of_forall fun j ↦ (hxy_mem (φ j)).1.2)⟩
  have hgap_ev : ∀ ε > 0, ∀ᶠ j : ℕ in atTop,
      U (xk (φ j)) - V (yk (φ j)) < U xhat - V xhat + ε := fun ε hε ↦ by
    have hevU : ∀ᶠ j : ℕ in atTop, U (xk (φ j)) < U xhat + ε / 2 :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxφ_lim
        (.of_forall fun j ↦ (hxy_mem (φ j)).1.1))
        (hU_usc xhat hxhat_mem.1 (U xhat + ε / 2) (by linarith))
    have hevV : ∀ᶠ j : ℕ in atTop, V xhat - ε / 2 < V (yk (φ j)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyφ_lim
        (.of_forall fun j ↦ (hxy_mem (φ j)).2.1))
        (hV_lsc xhat hxhat_mem.1 (V xhat - ε / 2) (by linarith))
    exact (hevU.and hevV).mono fun j ⟨h1, h2⟩ ↦ by linarith
  have hxhat_eq : U xhat - V xhat = M_sup := by
    refine le_antisymm (h_le_M_sup xhat hxhat_mem.1) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨j, hj⟩ := (hgap_ev ε hε).exists
    have hq : 0 ≤ (αk (φ j) / 2) * (xk (φ j) - yk (φ j)) ^ 2 := by
      have := hαk_pos (φ j); positivity
    linarith [hM_le_k (φ j)]
  have hxhat_Ioo : xhat ∈ Ioo 0 R :=
    ⟨lt_of_le_of_ne hxhat_mem.1 (fun h ↦ by rw [← h] at hxhat_eq; linarith),
      lt_of_le_of_ne hxhat_mem.2 (fun h ↦ by have := hR_lt R le_rfl; rw [h] at hxhat_eq; linarith)⟩
  have hα_diff_lim : Tendsto (fun j : ℕ ↦ αk (φ j) * (xk (φ j) - yk (φ j)) ^ 2) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ (hgap_ev (ε / 2) (half_pos hε)).mono fun j hj ↦ ?_
    have hnn : 0 ≤ αk (φ j) * (xk (φ j) - yk (φ j)) ^ 2 :=
      mul_nonneg (hαk_pos (φ j)).le (sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith [hM_le_k (φ j)]
  exact fullPositiveSupport_jump_contradiction p hsupp hU_M₀ hV_M₀ hU_usc hV_lsc hM_sup_pos hR_pos
    hxhat_Ioo.1 h_le_M_sup (hR_lt (xhat + R) (by linarith [hxhat_Ioo.1]))
    (comparison_limit_integral_ineq p hU_M₀ hV_M₀ hU_usc hV_lsc hU_sub hV_sup hR_pos hαk_pos
      hxy_mem hxy_max hM_le_k hxhat_Ioo hxφ_lim hyφ_lim hα_diff_lim)

/-! ### Section 4: Continuity and Uniqueness of Bounded Viscosity BVP Solutions -/

/-- Any bounded viscosity solution `w ∈ B([0, ∞))` satisfying `w(0) = 0`, `lim_{u → ∞} w(u) = 1`,
and right-continuity at `0` is continuous on the entire half-line `[0, ∞)`. -/
theorem continuousOn_of_isViscositySolution_bounded (p : ModelParams)
    (hsupp : p.HasFullPositiveSupport) {w : ℝ → ℝ}
    (hw_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |w u| ≤ M)
    (hw_sol : IsViscositySolution p w) (hw_bc : SatisfiesBoundaryConditions w)
    (hw0 : ContinuousWithinAt w (Ici 0) 0) :
    ContinuousOn w (Ici 0) := by
  obtain ⟨M, hM⟩ := hw_bdd
  rw [isViscositySolution_def] at hw_sol
  rw [satisfiesBoundaryConditions_def] at hw_bc
  rcases hw_sol with ⟨hw_sub, hw_sup⟩
  have husc_0 := uscEnv_eq_of_upperSemicontinuousWithinAt hM le_rfl hw0.upperSemicontinuousWithinAt
  have hlsc_0 := lscEnv_eq_of_lowerSemicontinuousWithinAt hM le_rfl hw0.lowerSemicontinuousWithinAt
  have hlim_env := tendsto_uscEnv_and_lscEnv_atTop hM hw_bc.2
  have hinf_env : Filter.limsup (fun u : ℝ ↦ uscEnv w u - lscEnv w u) atTop ≤ 0 := by
    have hdiff : Tendsto (fun u : ℝ ↦ uscEnv w u - lscEnv w u) atTop (𝓝 0) := by
      simpa using hlim_env.1.sub hlim_env.2
    rw [hdiff.limsup_eq]
  exact continuousOn_of_uscEnv_le_lscEnv hM
    (comparison_principle p hsupp ⟨M, fun u hu ↦ abs_uscEnv_le hM hu⟩
      ⟨M, fun u hu ↦ abs_lscEnv_le hM hu⟩ (upperSemicontinuousOn_uscEnv hM)
      (lowerSemicontinuousOn_lscEnv hM) ((isViscositySubsolution_uscEnv_iff hM).mpr hw_sub)
      ((isViscositySupersolution_lscEnv_iff hM).mpr hw_sup) (by linarith) hinf_env)

/-- Any `[0, 1]`-valued viscosity BVP solution `w` right-continuous at `0` is continuous on
`[0, ∞)`. -/
theorem continuousOn_of_isViscosityBVPSolution (p : ModelParams)
    (hsupp : p.HasFullPositiveSupport) {w : ℝ → ℝ}
    (hw : IsViscosityBVPSolution p w) (hw0 : ContinuousWithinAt w (Ici 0) 0) :
    ContinuousOn w (Ici 0) := by
  rw [isViscosityBVPSolution_def] at hw
  exact continuousOn_of_isViscositySolution_bounded p hsupp
    ⟨1, fun u hu ↦ abs_le.mpr ⟨by linarith [(hw.1 u hu).1], (hw.1 u hu).2⟩⟩
    hw.2.1 hw.2.2 hw0

/-- **Uniqueness of bounded viscosity BVP solutions**: if `p` has full positive jump support,
then any two bounded functions `w₁, w₂ ∈ B([0, ∞))` that are viscosity solutions of `L w = 0` on
`(0, ∞)`, satisfy `w(0) = 0` and `lim_{u → ∞} w(u) = 1`, and are right-continuous at `0` coincide
everywhere on `[0, ∞)`. -/
theorem unique_isViscositySolution_bounded (p : ModelParams)
    (hsupp : p.HasFullPositiveSupport) {w₁ w₂ : ℝ → ℝ}
    (hw₁_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |w₁ u| ≤ M)
    (hw₂_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |w₂ u| ≤ M)
    (hw₁_sol : IsViscositySolution p w₁) (hw₂_sol : IsViscositySolution p w₂)
    (hw₁_bc : SatisfiesBoundaryConditions w₁) (hw₂_bc : SatisfiesBoundaryConditions w₂)
    (hw₁_0 : ContinuousWithinAt w₁ (Ici 0) 0)
    (hw₂_0 : ContinuousWithinAt w₂ (Ici 0) 0) :
    ∀ u : ℝ, 0 ≤ u → w₁ u = w₂ u := by
  have hc₁ := continuousOn_of_isViscositySolution_bounded p hsupp hw₁_bdd hw₁_sol hw₁_bc hw₁_0
  have hc₂ := continuousOn_of_isViscositySolution_bounded p hsupp hw₂_bdd hw₂_sol hw₂_bc hw₂_0
  rw [isViscositySolution_def] at hw₁_sol hw₂_sol
  rw [satisfiesBoundaryConditions_def] at hw₁_bc hw₂_bc
  have hinf12 : Filter.limsup (fun u : ℝ ↦ w₁ u - w₂ u) atTop ≤ 0 := by
    have hdiff : Tendsto (fun u : ℝ ↦ w₁ u - w₂ u) atTop (𝓝 0) := by
      simpa using hw₁_bc.2.sub hw₂_bc.2
    rw [hdiff.limsup_eq]
  have hinf21 : Filter.limsup (fun u : ℝ ↦ w₂ u - w₁ u) atTop ≤ 0 := by
    have hdiff : Tendsto (fun u : ℝ ↦ w₂ u - w₁ u) atTop (𝓝 0) := by
      simpa using hw₂_bc.2.sub hw₁_bc.2
    rw [hdiff.limsup_eq]
  exact fun u hu ↦ le_antisymm
    (comparison_principle p hsupp hw₁_bdd hw₂_bdd hc₁.upperSemicontinuousOn
      hc₂.lowerSemicontinuousOn hw₁_sol.1 hw₂_sol.2 (by linarith [hw₁_bc.1, hw₂_bc.1]) hinf12 u hu)
    (comparison_principle p hsupp hw₂_bdd hw₁_bdd hc₂.upperSemicontinuousOn
      hc₁.lowerSemicontinuousOn hw₂_sol.1 hw₁_sol.2 (by linarith [hw₁_bc.1, hw₂_bc.1]) hinf21 u hu)

/-- **Uniqueness of `[0, 1]`-valued viscosity BVP solutions**: if `p` has full positive jump
support, then any two `[0, 1]`-valued viscosity solutions of the boundary value problem that are
right-continuous at `0` coincide on `[0, ∞)`. -/
theorem unique_isViscosityBVPSolution (p : ModelParams)
    (hsupp : p.HasFullPositiveSupport) {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsViscosityBVPSolution p w₁) (hw₂ : IsViscosityBVPSolution p w₂)
    (hw₁_0 : ContinuousWithinAt w₁ (Ici 0) 0)
    (hw₂_0 : ContinuousWithinAt w₂ (Ici 0) 0) :
    ∀ u : ℝ, 0 ≤ u → w₁ u = w₂ u := by
  rw [isViscosityBVPSolution_def] at hw₁ hw₂
  exact unique_isViscositySolution_bounded p hsupp
    ⟨1, fun u hu ↦ abs_le.mpr ⟨by linarith [(hw₁.1 u hu).1], (hw₁.1 u hu).2⟩⟩
    ⟨1, fun u hu ↦ abs_le.mpr ⟨by linarith [(hw₂.1 u hu).1], (hw₂.1 u hu).2⟩⟩
    hw₁.2.1 hw₂.2.1 hw₁.2.2 hw₂.2.2 hw₁_0 hw₂_0

/-! ### Section 5: Discontinuous BVP Solution Counterexample -/

/-- For every `p : ModelParams`, the indicator `1_{(0, ∞)}` is a viscosity solution of the
boundary value problem (`L w = 0` on `(0, ∞)`, `w(0) = 0`, `lim_{u → ∞} w(u) = 1`). -/
theorem isViscosityBVPSolution_indicator_Ioi_zero (p : ModelParams) :
    IsViscosityBVPSolution p (fun x : ℝ ↦ if 0 < x then 1 else 0) := by
  set w : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
  have hw_rng : ∀ u : ℝ, 0 ≤ u → 0 ≤ w u ∧ w u ≤ 1 := fun u _ ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw_env : ∀ x₀ : ℝ, 0 < x₀ → uscEnv w x₀ = 1 ∧ lscEnv w x₀ = 1 := fun x₀ hx₀ ↦ by
    have hne : (𝓝[Ici (0 : ℝ)] x₀).NeBot := nhdsWithin_Ici_neBot hx₀.le
    have hlim : Tendsto w (𝓝[Ici 0] x₀) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx₀)] with x hx
      have hx0 : 0 < x := hx; simp [w, hx0]
    exact ⟨by rw [uscEnv_apply, hlim.limsup_eq], by rw [lscEnv_apply, hlim.liminf_eq]⟩
  have hw_sub : IsViscositySubsolution p w := by
    rw [isViscositySubsolution_def]; intro x₀ hx₀ φ hφ heq ⟨ε, hε, hloc, hglob⟩
    have hφx₀ : φ x₀ = 1 := by rw [← heq, (hw_env x₀ hx₀).1]
    have hmin : IsLocalMin φ x₀ := by
      filter_upwards [(isOpen_Ioo (a := max 0 (x₀ - ε)) (b := x₀ + ε)).mem_nhds
        ⟨max_lt hx₀ (by linarith), by linarith⟩] with x hx
      have hx_pos : 0 < x := lt_of_le_of_lt (le_max_left 0 _) hx.1
      have h1 := hloc x ⟨lt_of_le_of_lt (le_max_right 0 _) hx.1, hx.2⟩ hx_pos.le
      rw [(hw_env x hx_pos).1] at h1; linarith
    have hφ_c2 : ContDiffAt ℝ 2 φ x₀ :=
      ((isTestFunction_def φ).mp hφ).1.contDiffAt (isOpen_Ioi.mem_nhds hx₀)
    have hd2 := TauCeti.deriv_deriv_nonneg_of_isLocalMin hφ_c2.continuousAt hmin
    have hint : 0 ≤ ∫ y in Ioi (0 : ℝ), (φ (x₀ + y) - φ x₀) ∂p.jumpMeasure := by
      refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
      have h1 := hglob (x₀ + y) (le_add_of_nonneg_right (le_of_lt hy))
      rw [(hw_env (x₀ + y) (add_pos hx₀ hy)).1] at h1; linarith
    rw [ideOperator_def, hmin.deriv_eq_zero]
    linarith [mul_nonneg (by positivity : 0 ≤ p.σ ^ 2 * x₀ ^ 2 / 2) hd2,
      mul_nonneg p.lam_pos.le hint]
  have hw_sup : IsViscositySupersolution p w := by
    rw [isViscositySupersolution_def]; intro x₀ hx₀ φ hφ heq ⟨ε, hε, hloc, hglob⟩
    have hφx₀ : φ x₀ = 1 := by rw [← heq, (hw_env x₀ hx₀).2]
    have hmax : IsLocalMax φ x₀ := by
      filter_upwards [(isOpen_Ioo (a := max 0 (x₀ - ε)) (b := x₀ + ε)).mem_nhds
        ⟨max_lt hx₀ (by linarith), by linarith⟩] with x hx
      have hx_pos : 0 < x := lt_of_le_of_lt (le_max_left 0 _) hx.1
      have h1 := hloc x ⟨lt_of_le_of_lt (le_max_right 0 _) hx.1, hx.2⟩ hx_pos.le
      rw [(hw_env x hx_pos).2] at h1; linarith
    have hφ_c2 : ContDiffAt ℝ 2 φ x₀ :=
      ((isTestFunction_def φ).mp hφ).1.contDiffAt (isOpen_Ioi.mem_nhds hx₀)
    have hd2 := TauCeti.deriv_deriv_nonpos_of_isLocalMax hφ_c2.continuousAt hmax
    have hint : ∫ y in Ioi (0 : ℝ), (φ (x₀ + y) - φ x₀) ∂p.jumpMeasure ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Ioi fun y hy ↦ ?_
      have h1 := hglob (x₀ + y) (le_add_of_nonneg_right (le_of_lt hy))
      rw [(hw_env (x₀ + y) (add_pos hx₀ hy)).2] at h1; linarith
    rw [ideOperator_def, hmax.deriv_eq_zero]
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ p.σ ^ 2 * x₀ ^ 2 / 2) hd2,
      mul_nonpos_of_nonneg_of_nonpos p.lam_pos.le hint]
  have hw_bvp : SatisfiesBoundaryConditions w := by
    rw [satisfiesBoundaryConditions_def]
    refine ⟨by simp [w], tendsto_atTop_of_eventually_const (i₀ := (1 : ℝ)) fun u hu ↦ ?_⟩
    simp [w, show (0 : ℝ) < u by linarith]
  rw [isViscosityBVPSolution_def, isViscositySolution_def]
  exact ⟨hw_rng, ⟨hw_sub, hw_sup⟩, hw_bvp⟩

/-- **Non-uniqueness without right-continuity at zero**: for `ModelParams.expStandard`,
`w = 1_{(0, ∞)}` is a bounded viscosity BVP solution that differs from
`survivalProb ModelParams.expStandard` on `(0, ∞)`. -/
theorem counterexample_corollary2_discontinuous :
    ∃ w : ℝ → ℝ, IsViscosityBVPSolution ModelParams.expStandard w ∧
      ∃ u : ℝ, 0 < u ∧ survivalProb ModelParams.expStandard u ≠ w u := by
  refine ⟨fun x : ℝ ↦ if 0 < x then 1 else 0,
    isViscosityBVPSolution_indicator_Ioi_zero ModelParams.expStandard, ?_⟩
  have htend := Metric.tendsto_nhds.mp
    (tendsto_survivalProb_nhdsGT_zero ModelParams.expStandard) (1 / 2) (by norm_num)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp htend)
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ_pos) one_pos, ?_⟩
  have hdist : dist (min (δ / 2) 1) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hδ_pos) one_pos)]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hlt := hδ hdist (lt_min (half_pos hδ_pos) one_pos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (survivalProb_nonneg _ _)] at hlt
  have hw_val : (if 0 < min (δ / 2) 1 then (1 : ℝ) else 0) = 1 :=
    ite_eq_left (lt_min (half_pos hδ_pos) one_pos)
  dsimp only; rw [hw_val]; linarith

end Papers.arxiv_2604_02518
