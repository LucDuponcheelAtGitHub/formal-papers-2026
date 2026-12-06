module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Son Pham, "The local minimality of
   differentiable functions", arXiv:2602.13965, https://arxiv.org/abs/2602.13965v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13965.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Counterexamples and Sharpness Witnesses for Relative Taylor Flatness and Theorem 3.2

This module provides compiling counterexamples and sharpness witnesses on `EuclideanSpace ℝ (Fin n)`
for Tien-Son Pham, *"The local minimality of differentiable functions"*, `arXiv:2602.13965v1`,
Section 3 (Lemma 3.1, Theorem 3.2, and Remark 3.3(i)).

## Main declarations

- `Papers.arxiv_2602_13965.exists_counterexample_taylorPolyReduced_bounds`: witness showing
  that omitting the `j = 0` constant term `g(z)` in `taylorPolyReduced` allows `g ≡ 1` to violate
  relative flatness bounds near `xBar ∈ Σ`.
- `Papers.arxiv_2602_13965.exists_counterexample_mainTheorem_item3`: counterexample for every
  `r ≥ 2` on `EuclideanSpace ℝ (Fin 1)` (`f(x) = x ^ (2 * r)`,
  `Σ = {0} ∪ {±1/k : k ≥ 1}`) showing that for general locally closed critical-point supersets
  `Σ`, `HasGradientLojasiewicz Σ r f 0` is strictly stronger than `(i)`, `(ii)`, `(iv)`, and `(v)`.
- `Papers.arxiv_2602_13965.exists_not_localMin_hasMixed_not_hasGradient`: non-minimizer witness
  for every `r ≥ 2` (`f(x) = -x ^ (2 * r)`) satisfying `HasMixedLojasiewicz` and
  `HasHornLojasiewicz` without `IsLocalMin` or `HasGradientLojasiewicz` (Remark 3.3(i)).
- `Papers.arxiv_2602_13965.exists_counterexample_mainTheorem_r_eq_one`: boundary counterexample at
  `r = 1` (`f = 0`, `Σ = Set.univ`, `xBar = 0`) showing `(i) ⇔ (ii) ⇔ (iv)` hold while `(iii)` and
  `(v)` fail whenever `xBar ∈ Σ`.

## Source correspondence

- Section 3 (lines 190–192, Lemma 3.1):
  `exists_counterexample_taylorPolyReduced_bounds`.
- Section 3, Theorem 3.2 (lines 219–299):
  `exists_counterexample_mainTheorem_item3`, `exists_counterexample_mainTheorem_r_eq_one`.
- Section 3, Remark 3.3(i) (lines 430–432):
  `exists_not_localMin_hasMixed_not_hasGradient`.

## Formalization Notes

- **Lines 190–192 (`arXiv:2602.13965v1`)**: Omitting the `j = 0` term `g(z)` from `T^r g(z)` admits
  nonzero constants into `F_r^Σ(x̄)`, violating Lemma 3.1
  (`exists_counterexample_taylorPolyReduced_bounds`).
- **Theorem 3.2 (lines 219–299, `arXiv:2602.13965v1`)**:
  1. For general locally closed `Σ` and `r ≥ 2`, item (iii) is strictly stronger than (i), (ii),
     (iv), and (v) (`exists_counterexample_mainTheorem_item3`).
  2. At `r = 1`, `dist(x, Σ)^{r-1} = 1` on `Σ` while `∇f(x̄) = 0`, so (iii) and (v) fail whenever
     `x̄ ∈ Σ` (`exists_counterexample_mainTheorem_r_eq_one`).
-/

public section

open Filter Set Asymptotics Metric
open scoped Topology NNReal ContDiff InnerProductSpace Pointwise Gradient

namespace Papers.arxiv_2602_13965

/-! ### Private Helpers -/

private lemma gradient_eq_zero_of_isLocalMin {n r : ℕ} (hr : 1 ≤ r)
    {V : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hV : IsOpen V) (hxV : xBar ∈ V)
    (hf : ContDiffOn ℝ r f V) (hmin : IsLocalMin f xBar) :
    gradient f xBar = 0 := by
  have hr1 : ((1 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) := by exact_mod_cast hr
  have _ : DifferentiableAt ℝ f xBar :=
    ((hf.contDiffAt (hV.mem_nhds hxV)).of_le hr1).differentiableAt one_ne_zero
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

private lemma norm_gradient_eq_norm_fderiv {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖gradient g x‖ = ‖fderiv ℝ g x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private noncomputable def vec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

@[simp]
private lemma vec1_apply (t : ℝ) (i : Fin 1) : vec1 t i = t := rfl

private lemma norm_vec1 (t : ℝ) : ‖vec1 t‖ = |t| := by
  have h := congrArg Real.sqrt (show ‖vec1 t‖ ^ 2 = t ^ 2 by simp [EuclideanSpace.norm_sq_eq])
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h

private lemma dist_eq_abs_coord0 (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm]
  have h := congrArg Real.sqrt (show ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 by
    simp [EuclideanSpace.norm_sq_eq])
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h

private def harmonicSetFin1 : Set (EuclideanSpace ℝ (Fin 1)) :=
  {0} ∪ {x | ∃ k : ℕ, 1 ≤ k ∧ (x 0 = 1 / (k : ℝ) ∨ x 0 = -(1 / (k : ℝ)))}

private lemma zero_mem_harmonicSetFin1 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ harmonicSetFin1 :=
  Or.inl rfl

private lemma isClosed_harmonicSetFin1 : IsClosed harmonicSetFin1 := by
  rw [← isSeqClosed_iff_isClosed]; intro u z hu hlim
  have hu0 : Tendsto (fun m ↦ u m 0) atTop (𝓝 (z 0)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto z |>.comp hlim
  by_cases hz : z = 0
  · subst hz; exact zero_mem_harmonicSetFin1
  · have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (by ext i; fin_cases i; exact h0)
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.1
      (hu0.eventually (Metric.ball_mem_nhds (z 0) (abs_pos.2 hz0)))
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.1
      ((hu0.inv₀ hz0).eventually (Metric.ball_mem_nhds (z 0)⁻¹ (by norm_num : (0 : ℝ) < 1 / 2)))
    let M₀ := max M₁ M₂
    have hum_int : ∀ m ≥ M₀, ∃ q : ℤ, (u m 0)⁻¹ = (q : ℝ) := fun m hm ↦ by
      have hne0 : u m 0 ≠ 0 := fun h0 ↦ by
        have hd := Metric.mem_ball.1 (hM₁ m ((le_max_left _ _).trans hm))
        rw [h0, Real.dist_eq, zero_sub, abs_neg] at hd; exact lt_irrefl _ hd
      rcases hu m with hm0 | ⟨k, _, hval⟩
      · rw [Set.mem_singleton_iff] at hm0; rw [hm0] at hne0; exact False.elim (hne0 rfl)
      · rcases hval with h | h
        · exact ⟨(k : ℤ), by rw [h, one_div, inv_inv]; simp⟩
        · exact ⟨-(k : ℤ), by rw [h, one_div, inv_neg, inv_inv]; simp⟩
    obtain ⟨q₀, hq₀⟩ := hum_int M₀ le_rfl
    have hconst : ∀ m ≥ M₀, u m 0 = u M₀ 0 := fun m hm ↦ by
      obtain ⟨q, hq⟩ := hum_int m hm
      have hd1 := Metric.mem_ball.1 (hM₂ m ((le_max_right _ _).trans hm))
      have hd2 := Metric.mem_ball.1 (hM₂ M₀ (le_max_right _ _))
      rw [Real.dist_eq] at hd1 hd2
      have htri := abs_sub_le (u m 0)⁻¹ (z 0)⁻¹ (u M₀ 0)⁻¹
      rw [abs_sub_comm (z 0)⁻¹] at htri
      have hlt1 : |(q : ℝ) - (q₀ : ℝ)| < 1 := by
        have hlt_inv : |(u m 0)⁻¹ - (u M₀ 0)⁻¹| < 1 := by linarith
        rwa [hq, hq₀] at hlt_inv
      have hq_eq : q = q₀ := by
        have hlt_int : |q - q₀| < (1 : ℤ) := by exact_mod_cast hlt1
        rcases abs_lt.1 hlt_int with ⟨_, _⟩; omega
      exact inv_injective (by rw [hq, hq₀, hq_eq])
    have hz_eq_u : z 0 = u M₀ 0 := tendsto_nhds_unique hu0
      (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M₀, fun m hm ↦ (hconst m hm).symm⟩))
    rw [show z = u M₀ by ext i; fin_cases i; exact hz_eq_u]; exact hu M₀

private lemma infDist_harmonicSetFin1_le_two_sq (x : EuclideanSpace ℝ (Fin 1)) (hx : ‖x‖ ≤ 1) :
    Metric.infDist x harmonicSetFin1 ≤ 2 * (x 0) ^ 2 := by
  have hx_abs : |x 0| ≤ 1 := by
    have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
    exact (sq_le_sq.1 (hsq ▸ pow_le_pow_left₀ (norm_nonneg x) hx 2)).trans_eq abs_one
  by_cases hx0 : x 0 = 0
  · rw [hx0, show x = 0 by ext i; fin_cases i; exact hx0,
      Metric.infDist_zero_of_mem zero_mem_harmonicSetFin1]; norm_num
  · set t : ℝ := |x 0| with ht_def
    have ht_pos : 0 < t := abs_pos.2 hx0
    have ht_inv_ge1 : (1 : ℝ) ≤ 1 / t := (one_le_div ht_pos).2 hx_abs
    set k : ℕ := Nat.floor (1 / t)
    have hk1 : 1 ≤ k := (Nat.le_floor_iff (by positivity)).2 (by simpa using ht_inv_ge1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk_le : (k : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
    have hlt_k1 : 1 / t < ((k + 1 : ℕ) : ℝ) := by
      have h := Nat.lt_floor_add_one (1 / t); change 1 / t < (k : ℝ) + 1 at h; exact_mod_cast h
    have ht_le_inv_k : t ≤ 1 / (k : ℝ) :=
      (le_div_iff₀ hk_pos).2 ((le_div_iff₀ ht_pos).1 hk_le |> fun h ↦ by linarith)
    have hinv_k1_lt_t : 1 / ((k + 1 : ℕ) : ℝ) < t :=
      (div_lt_iff₀ hk1_pos).2 ((div_lt_iff₀ ht_pos).1 hlt_k1 |> fun h ↦ by linarith)
    let z := vec1 ((if 0 ≤ x 0 then (1 : ℝ) else -1) * (1 / ((k + 1 : ℕ) : ℝ)))
    have hz_mem : z ∈ harmonicSetFin1 := by
      refine Or.inr ⟨k + 1, by omega, ?_⟩; dsimp [z]; split_ifs <;> simp
    have hdist_xz : dist x z = t - 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [dist_eq_abs_coord0]; dsimp [z]; split_ifs with hnn
      · have ht_eq : t = x 0 := by rw [ht_def, abs_of_nonneg hnn]
        change |x 0 - 1 * (1 / ((k + 1 : ℕ) : ℝ))| = t - 1 / ((k + 1 : ℕ) : ℝ)
        rw [one_mul, ht_eq]
        exact abs_of_pos (by linarith [ht_eq ▸ hinv_k1_lt_t])
      · push Not at hnn
        have ht_eq : t = -x 0 := by rw [ht_def, abs_of_neg hnn]
        change |x 0 - -1 * (1 / ((k + 1 : ℕ) : ℝ))| = t - 1 / ((k + 1 : ℕ) : ℝ)
        rw [neg_one_mul, sub_neg_eq_add, abs_of_neg (by linarith [ht_eq ▸ hinv_k1_lt_t]), ht_eq]
        ring
    have h1 : t - 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by linarith
    have h2 : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
    have h4 : 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hk_pos hk1_pos) (pow_pos hk1_pos 2)]
      have hk1_cast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      push_cast; nlinarith
    have hp : 1 / (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ t ^ 2 := by
      rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv_k1_lt_t.le 2
    have h5 : 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ 2 * t ^ 2 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hp zero_le_two
    have hgap : t - 1 / ((k + 1 : ℕ) : ℝ) ≤ 2 * t ^ 2 := h1.trans (h2 ▸ (h4.trans h5))
    exact (Metric.infDist_le_dist_of_mem hz_mem).trans
      (by rw [hdist_xz, ht_def, ← sq_abs (x 0)]; exact hgap)

private lemma le_infDist_harmonicSetFin1_midpoint {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤
      Metric.infDist (vec1 ((1 / (k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) / 2)) harmonicSetFin1 := by
  set m : ℝ := (1 / (k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) / 2 with hm_def
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hm_pos : 0 < m := by positivity
  have hgap_eq : (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) / 2 =
      1 / (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
  have hgap_nn : 0 ≤ (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) / 2 := by rw [hgap_eq]; positivity
  refine (Metric.le_infDist ⟨0, zero_mem_harmonicSetFin1⟩).2 fun z hz ↦ ?_
  rw [dist_eq_abs_coord0, vec1_apply]
  rcases hz with hz0 | ⟨j, _, hz_val⟩
  · rw [Set.mem_singleton_iff] at hz0
    rw [hz0, PiLp.zero_apply, sub_zero, abs_of_pos hm_pos, ← hgap_eq, hm_def]
    linarith [show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]
  · rcases hz_val with hpos_j | hneg_j
    · rw [hpos_j]
      by_cases hjk : j ≤ k
      · have hinv : 1 / (k : ℝ) ≤ 1 / (j : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hjk)
        have hdiff : (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) / 2 ≤ 1 / (j : ℝ) - m := by
          rw [hm_def]; linarith
        rwa [abs_sub_comm, abs_of_nonneg (hgap_nn.trans hdiff), ← hgap_eq]
      · have hinv : 1 / (j : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hk1_pos (by exact_mod_cast (show k + 1 ≤ j by omega))
        have hdiff : (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) / 2 ≤ m - 1 / (j : ℝ) := by
          rw [hm_def]; linarith
        rwa [abs_of_nonneg (hgap_nn.trans hdiff), ← hgap_eq]
    · rw [hneg_j, sub_neg_eq_add]
      have hj_nn : 0 ≤ 1 / (j : ℝ) := by positivity
      rw [abs_of_pos (by linarith), ← hgap_eq, hm_def]
      linarith [show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]

private lemma hasGradientAt_pow_coord0 (m : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ m)
      (vec1 ((m : ℝ) * (x 0) ^ (m - 1))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasDerivAt_pow m (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, vec1_apply, mul_comm]

private lemma not_hasGradientLojasiewicz_pow_harmonic {r : ℕ} (hr : 2 ≤ r) :
    ¬ HasGradientLojasiewicz harmonicSetFin1 r (fun x ↦ (x 0) ^ (2 * r)) 0 := by
  rintro ⟨c, hc, δ, hδ, hbd⟩
  set C₀ : ℝ := c / (4 : ℝ) ^ (r - 1)
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨k, hk_max⟩ := exists_nat_gt (max 1 (max (1 / δ) (((2 * r : ℕ) : ℝ) / C₀)))
  have hk1 : 1 ≤ k := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk_max : (1 : ℝ) < (k : ℝ)).le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set m : ℝ := (1 / (k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) / 2
  let xk : EuclideanSpace ℝ (Fin 1) := vec1 m
  have hm_pos : 0 < m := by positivity
  have hm_le_inv : m ≤ 1 / (k : ℝ) := by
    have := one_div_le_one_div_of_le hk_pos (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ↑(k + 1))
    dsimp [m]; linarith
  have hinv_lt_δ : 1 / (k : ℝ) < δ :=
    (one_div_lt hk_pos hδ).2
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk_max)
  have hxk_cb : xk ∈ Metric.closedBall 0 δ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_vec1, abs_of_pos hm_pos]
    exact hm_le_inv.trans hinv_lt_δ.le
  have hd_ge : 1 / (4 * (k : ℝ) ^ 2) ≤ Metric.infDist xk harmonicSetFin1 := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hden : 2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by push_cast; nlinarith
    exact (one_div_le_one_div_of_le (by positivity) hden).trans
      (le_infDist_harmonicSetFin1_midpoint hk1)
  have hlower : C₀ * (1 / (k : ℝ)) ^ (2 * r - 2) ≤
      c * Metric.infDist xk harmonicSetFin1 ^ (r - 1) := by
    have hpow := pow_le_pow_left₀ (by positivity) hd_ge (r - 1)
    have hrew : (1 / (4 * (k : ℝ) ^ 2)) ^ (r - 1) =
        (1 / (4 : ℝ) ^ (r - 1)) * (1 / (k : ℝ)) ^ (2 * r - 2) := by
      rw [one_div_pow, one_div_pow, mul_pow, ← pow_mul, show 2 * (r - 1) = 2 * r - 2 by omega]
      ring
    calc C₀ * (1 / (k : ℝ)) ^ (2 * r - 2)
        = c * (1 / (4 * (k : ℝ) ^ 2)) ^ (r - 1) := by rw [hrew]; dsimp [C₀]; ring
      _ ≤ c * Metric.infDist xk harmonicSetFin1 ^ (r - 1) := mul_le_mul_of_nonneg_left hpow hc.le
  have hgrad_xk : ‖gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ (2 * r)) xk‖ ≤
      (((2 * r : ℕ) : ℝ) / (k : ℝ)) * (1 / (k : ℝ)) ^ (2 * r - 2) := by
    rw [(hasGradientAt_pow_coord0 (2 * r) xk).gradient, norm_vec1]
    have hxk0 : xk 0 = m := rfl
    rw [hxk0, abs_of_nonneg (by positivity)]
    calc ((2 * r : ℕ) : ℝ) * m ^ (2 * r - 1)
        ≤ ((2 * r : ℕ) : ℝ) * (1 / (k : ℝ)) ^ (2 * r - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pos.le hm_le_inv _) (by positivity)
      _ = (((2 * r : ℕ) : ℝ) / (k : ℝ)) * (1 / (k : ℝ)) ^ (2 * r - 2) := by
          rw [show 2 * r - 1 = (2 * r - 2) + 1 by omega, pow_succ]; ring
  have hle_C₀ : C₀ ≤ ((2 * r : ℕ) : ℝ) / (k : ℝ) :=
    le_of_mul_le_mul_right (hlower.trans ((hbd xk hxk_cb).trans hgrad_xk))
      (pow_pos (by positivity) _)
  have hlt_C₀ : ((2 * r : ℕ) : ℝ) / (k : ℝ) < C₀ := by
    have h : ((2 * r : ℕ) : ℝ) / C₀ < (k : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk_max
    rw [div_lt_iff₀ hC₀] at h
    exact (div_lt_iff₀ hk_pos).2 (by linarith)
  linarith

/-! ### Public Counterexamples and Sharpness Witnesses -/

/-- Witness showing that replacing `taylorPoly` by the reduced homogeneous sum `taylorPolyReduced`
(`j = 1 .. r`, omitting the `j = 0` constant term) invalidates relative flatness value bounds:
the smooth constant function `g ≡ 1` has `taylorPolyReduced r g z ≡ 0` for all `z ∈ Σ`, yet
violates `|g x| ≤ c * Metric.infDist x Σ ^ r` near any `xBar ∈ Σ` for `r ≥ 1`. -/
theorem exists_counterexample_taylorPolyReduced_bounds {n r : ℕ} (hr : 1 ≤ r)
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ «Σ») :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ g ∧ (∀ z ∈ «Σ», ∀ x, taylorPolyReduced r g z x = 0) ∧
      ¬ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
        |g x| ≤ c * Metric.infDist x «Σ» ^ r := by
  refine ⟨fun _ ↦ 1, contDiff_const, fun z _ x ↦ ?_, ?_⟩
  · have h1 := taylorPoly_eq_add_taylorPolyReduced r (fun _ ↦ (1 : ℝ)) z x
    rw [taylorPoly_const] at h1; linarith
  · rintro ⟨c, _, δ, hδ, hbd⟩
    have h := hbd xBar (Metric.mem_closedBall_self hδ.le)
    rw [Metric.infDist_zero_of_mem hxBar, zero_pow (Nat.ne_of_gt hr), mul_zero, abs_one] at h
    linarith

/-- Counterexample for every `r ≥ 2` on `EuclideanSpace ℝ (Fin 1)` showing that for non-isolated
closed critical-point supersets `Σ`, `HasGradientLojasiewicz Σ r f xBar` is strictly stronger than
the equivalent conditions `IsFlatPerturbStable`, `HasValueLojasiewicz`, `HasMixedLojasiewicz`, and
`HasHornLojasiewicz` even at a global minimum of a polynomial `f(x) = x ^ (2 * r)`. -/
theorem exists_counterexample_mainTheorem_item3 (r : ℕ) (hr : 2 ≤ r) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) («Σ» : Set (EuclideanSpace ℝ (Fin 1))),
      ContDiff ℝ ∞ f ∧ ContDiffOn ℝ r f Set.univ ∧ IsClosed «Σ» ∧ IsLocallyClosedAt «Σ» 0 ∧
      {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) | gradient f x = 0} ⊆ «Σ» ∧
      IsLocalMin f 0 ∧ IsFlatPerturbStable «Σ» r f 0 ∧ HasValueLojasiewicz «Σ» r f 0 ∧
      HasMixedLojasiewicz «Σ» r f 0 ∧ HasHornLojasiewicz «Σ» r f 0 ∧
      ¬ HasGradientLojasiewicz «Σ» r f 0 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ (2 * r)
  let S := harmonicSetFin1
  have hf_cd : ContDiff ℝ ∞ f :=
    (contDiff_id.pow (2 * r)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hf_on : ContDiffOn ℝ r f Set.univ := (hf_cd.of_le (by simp)).contDiffOn
  have hcrit : {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) | gradient f x = 0} ⊆ S := by
    rintro x ⟨_, hx_grad⟩
    rw [(hasGradientAt_pow_coord0 (2 * r) x).gradient] at hx_grad
    have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx_grad
    simp only [vec1_apply, PiLp.zero_apply, mul_eq_zero] at hx0
    have h2r_ne : ((2 * r : ℕ) : ℝ) ≠ 0 := by positivity
    have hx_coord0 : x 0 = 0 := eq_zero_of_pow_eq_zero (hx0.resolve_left h2r_ne)
    rw [show x = 0 by ext i; fin_cases i; exact hx_coord0]
    exact zero_mem_harmonicSetFin1
  have hmin : IsLocalMin f 0 := Filter.Eventually.of_forall fun x ↦ by
    change (0 : ℝ) ^ (2 * r) ≤ (x 0) ^ (2 * r)
    rw [zero_pow (by omega), show 2 * r = r * 2 by ring, pow_mul]; exact sq_nonneg _
  have hval : HasValueLojasiewicz S r f 0 := by
    refine ⟨(1 / 2 : ℝ) ^ r, by positivity, 1, one_pos, fun x hx ↦ ?_⟩
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hpow := pow_le_pow_left₀ Metric.infDist_nonneg
      (infDist_harmonicSetFin1_le_two_sq x hx_norm) r
    rw [mul_pow, ← pow_mul] at hpow
    have hf0 : f 0 = 0 := by simp [f, zero_pow (by omega : 2 * r ≠ 0)]
    rw [hf0, sub_zero]
    calc (1 / 2 : ℝ) ^ r * Metric.infDist x S ^ r
        ≤ (1 / 2 : ℝ) ^ r * ((2 : ℝ) ^ r * (x 0) ^ (2 * r)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (x 0) ^ (2 * r) := by rw [← mul_assoc, ← mul_pow]; norm_num
  have htfae := localMin_stability_tfae_of_two_le hr isOpen_univ (mem_univ 0) hf_on hcrit hmin
  exact ⟨f, S, hf_cd, hf_on, isClosed_harmonicSetFin1,
    IsLocallyClosedAt.of_isClosed isClosed_harmonicSetFin1 0, hcrit, hmin,
    (htfae.out 1 2).2 hval, hval, (htfae.out 2 3).1 hval, (htfae.out 2 4).1 hval,
    not_hasGradientLojasiewicz_pow_harmonic hr⟩

/-- Non-minimizer witness for every `r ≥ 2` on `EuclideanSpace ℝ (Fin 1)` (`f(x) = -x ^ (2 * r)`)
satisfying `HasMixedLojasiewicz` and `HasHornLojasiewicz` around `0` without `IsLocalMin f 0` and
without `HasGradientLojasiewicz`. -/
theorem exists_not_localMin_hasMixed_not_hasGradient (r : ℕ) (hr : 2 ≤ r) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) («Σ» : Set (EuclideanSpace ℝ (Fin 1))),
      ContDiff ℝ ∞ f ∧ IsClosed «Σ» ∧ IsLocallyClosedAt «Σ» 0 ∧
      {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) | gradient f x = 0} ⊆ «Σ» ∧
      ¬ IsLocalMin f 0 ∧ HasMixedLojasiewicz «Σ» r f 0 ∧
      HasHornLojasiewicz «Σ» r f 0 ∧ ¬ HasGradientLojasiewicz «Σ» r f 0 := by
  let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ (2 * r)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := -f₀
  let S := harmonicSetFin1
  have hf_cd : ContDiff ℝ ∞ f :=
    ((contDiff_id.pow (2 * r)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).neg
  have hcrit : {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) | gradient f x = 0} ⊆ S := by
    rintro x ⟨_, hx_grad⟩
    have hx_norm0 : ‖gradient f₀ x‖ = 0 := by
      have h := congrArg norm hx_grad
      rw [norm_gradient_eq_norm_fderiv, fderiv_neg, norm_neg,
        ← norm_gradient_eq_norm_fderiv] at h
      simpa using h
    have hx_grad0 := norm_eq_zero.1 hx_norm0
    rw [(hasGradientAt_pow_coord0 (2 * r) x).gradient] at hx_grad0
    have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx_grad0
    simp only [vec1_apply, PiLp.zero_apply, mul_eq_zero] at hx0
    have h2r_ne : ((2 * r : ℕ) : ℝ) ≠ 0 := by positivity
    have hx_coord0 : x 0 = 0 := eq_zero_of_pow_eq_zero (hx0.resolve_left h2r_ne)
    rw [show x = 0 by ext i; fin_cases i; exact hx_coord0]
    exact zero_mem_harmonicSetFin1
  have hmix : HasMixedLojasiewicz S r f 0 := by
    refine ⟨(1 / 2 : ℝ) ^ r, by positivity, 1, one_pos, fun x hx ↦ ?_⟩
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hpow := pow_le_pow_left₀ Metric.infDist_nonneg
      (infDist_harmonicSetFin1_le_two_sq x hx_norm) r
    rw [mul_pow, ← pow_mul] at hpow
    have habs : |f x - f 0| = (x 0) ^ (2 * r) := by
      change |-(x 0) ^ (2 * r) - -(0 : ℝ) ^ (2 * r)| = (x 0) ^ (2 * r)
      rw [zero_pow (by omega), neg_zero, sub_zero, abs_neg]
      exact abs_of_nonneg (by rw [show 2 * r = r * 2 by ring, pow_mul]; exact sq_nonneg _)
    have h1 : (1 / 2 : ℝ) ^ r * Metric.infDist x S ^ r ≤ |f x - f 0| := by
      rw [habs]
      calc (1 / 2 : ℝ) ^ r * Metric.infDist x S ^ r
          ≤ (1 / 2 : ℝ) ^ r * ((2 : ℝ) ^ r * (x 0) ^ (2 * r)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (x 0) ^ (2 * r) := by rw [← mul_assoc, ← mul_pow]; norm_num
    linarith [mul_nonneg (Metric.infDist_nonneg (x := x) (s := S)) (norm_nonneg (gradient f x))]
  refine ⟨f, S, hf_cd, isClosed_harmonicSetFin1,
    IsLocallyClosedAt.of_isClosed isClosed_harmonicSetFin1 0, hcrit, ?_, hmix,
    hmix.hasHornLojasiewicz hr, ?_⟩
  · intro hmin_neg
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmin_neg
    have hle : f 0 ≤ f (vec1 (δ / 2)) :=
      hball (Metric.mem_ball (α := EuclideanSpace ℝ (Fin 1)) |>.2 (by
        rw [dist_zero_right, norm_vec1, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ))
    change -(0 : ℝ) ^ (2 * r) ≤ -((vec1 (δ / 2) 0) ^ (2 * r)) at hle
    rw [zero_pow (by omega), neg_zero, vec1_apply] at hle
    linarith [pow_pos (half_pos hδ) (2 * r)]
  · rintro ⟨c, hc, δ, hδ, hbd⟩
    refine not_hasGradientLojasiewicz_pow_harmonic hr ⟨c, hc, δ, hδ, fun x hx ↦ ?_⟩
    have hnorm : ‖gradient f x‖ = ‖gradient f₀ x‖ := by
      rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv, fderiv_neg, norm_neg]
    exact hnorm ▸ hbd x hx

/-- Counterexample at `r = 1` on `EuclideanSpace ℝ (Fin n)` (`f = 0`, `Σ = Set.univ`, `xBar = 0`):
all hypotheses and items (i), (ii), and (iv) hold, whereas items (iii) (`HasGradientLojasiewicz`)
and (v) (`HasHornLojasiewicz`) fail because `0 ^ (1 - 1) = 1` while `gradient f 0 = 0`. -/
theorem exists_counterexample_mainTheorem_r_eq_one (n : ℕ) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) («Σ» : Set (EuclideanSpace ℝ (Fin n))),
      ContDiff ℝ ∞ f ∧ IsLocallyClosedAt «Σ» 0 ∧
      {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) | gradient f x = 0} ⊆ «Σ» ∧
      IsLocalMin f 0 ∧ IsFlatPerturbStable «Σ» 1 f 0 ∧ HasValueLojasiewicz «Σ» 1 f 0 ∧
      HasMixedLojasiewicz «Σ» 1 f 0 ∧ ¬ HasGradientLojasiewicz «Σ» 1 f 0 ∧
      ¬ HasHornLojasiewicz «Σ» 1 f 0 := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 0
  have hf_on : ContDiffOn ℝ 1 f Set.univ := contDiffOn_const
  have hmin : IsLocalMin f 0 := Filter.Eventually.of_forall fun _ ↦ le_rfl
  have hval : HasValueLojasiewicz (Set.univ : Set (EuclideanSpace ℝ (Fin n))) 1 f 0 := by
    refine ⟨1, one_pos, 1, one_pos, fun x _ ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem (mem_univ x), pow_one, mul_zero, sub_self]
  have htfae := localMin_stability_tfae_of_one_le le_rfl isOpen_univ (mem_univ 0) hf_on
    (subset_univ _) hmin
  have hnot_horn : ¬ HasHornLojasiewicz (Set.univ : Set (EuclideanSpace ℝ (Fin n))) 1 f 0 := by
    rintro ⟨c, hc, δ, hδ, wBar, hwBar, hH⟩
    have h := hH 0 ⟨self_mem_hornNhd hwBar.le, Metric.mem_closedBall_self hδ.le⟩
    rw [Nat.sub_self, pow_zero, mul_one,
      gradient_eq_zero_of_isLocalMin le_rfl isOpen_univ (mem_univ 0) hf_on hmin, norm_zero] at h
    linarith
  exact ⟨f, Set.univ, contDiff_const, IsLocallyClosedAt.of_isClosed isClosed_univ 0, subset_univ _,
    hmin, (htfae.out 1 2).2 hval, hval, (htfae.out 2 3).1 hval,
    fun hg ↦ hnot_horn hg.hasHornLojasiewicz, hnot_horn⟩

end Papers.arxiv_2602_13965
