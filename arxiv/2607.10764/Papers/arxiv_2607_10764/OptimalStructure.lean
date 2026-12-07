module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang, Francois Chin
   Po Shin, "A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial
   Interference Suppression", arXiv:2607.10764 (v1), https://arxiv.org/abs/2607.10764v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2607_10764.EffectiveCovariance

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Strong Semi-Infinite Duality, KKT Conditions, and Optimal Beamformer Structure

This module formalizes Section II-C (canonical-to-SOCP Pareto scalarization) and Section III-B
of `arXiv:2607.10764v1` under standard Lean axioms:
1. **Weak and Strong Semi-Infinite Duality, Primal/Dual Attainment, KKT Conditions, and Pareto
   Scalarization**: `weak_duality_beam`, `kkt_and_complementary_slackness_of_optimal`,
   `exists_primal_dual_optimal_and_strong_duality`, `isReferenceSOCPOptimal_of_isBeamDualOptimal`,
   and `exists_penalty_isReferenceSOCPOptimal_of_isCanonicalBeamOptimal`.
2. **Optimal Beamformer Structure and Repaired
   Uniqueness**: `unique_primal_and_closedForm_of_posDef_effectiveCovariance` and the genuine 3D
   spherical-wave LEO counterexample `thm1_leo_nonuniqueness_and_singular_reff_counterexample`.

## Main declarations

- `Papers.arxiv_2607_10764.weak_duality_beam`,
  `Papers.arxiv_2607_10764.kkt_and_complementary_slackness_of_optimal`,
  `Papers.arxiv_2607_10764.exists_primal_dual_optimal_and_strong_duality`,
  `Papers.arxiv_2607_10764.isReferenceSOCPOptimal_of_isBeamDualOptimal`,
  `Papers.arxiv_2607_10764.exists_penalty_isReferenceSOCPOptimal_of_isCanonicalBeamOptimal`.
- `Papers.arxiv_2607_10764.unique_primal_and_closedForm_of_posDef_effectiveCovariance`,
  `Papers.arxiv_2607_10764.thm1_leo_nonuniqueness_and_singular_reff_counterexample`.

## Source correspondence

Anchored to `_used_paper_TWC_FULL.tex`:
- Section II-C (lines 1334–1339):
  `isReferenceSOCPOptimal_of_isBeamDualOptimal`,
  `exists_penalty_isReferenceSOCPOptimal_of_isCanonicalBeamOptimal`.
- Section III-B, Theorem 1 (lines 1490–1605):
  `weak_duality_beam`, `kkt_and_complementary_slackness_of_optimal`,
  `exists_primal_dual_optimal_and_strong_duality`,
  `unique_primal_and_closedForm_of_posDef_effectiveCovariance`,
  `thm1_leo_nonuniqueness_and_singular_reff_counterexample`.

## Formalization Notes

- **Section III-B, Theorem 1 (lines 1490–1578 of `arXiv:2607.10764v1`)**: When $\nu^\star = 0$
  and the active set $\mathcal{G}^\star$ spans a
  proper subspace of $\mathbb{C}^M$ (even with $\mathrm{span}\{a(q) : q \in \mathcal{G}\} =
  \mathbb{C}^M$ and $a_t \neq 0$), $R_{\mathrm{eff}}(\mu^\star, \nu^\star)$ can be singular and
  $w^\star$ non-unique (`thm1_leo_nonuniqueness_and_singular_reff_counterexample`). Stationarity
  $R_{\mathrm{eff}}(\mu^\star, \nu^\star) w^\star = \tfrac{1}{2} a_t$ holds unconditionally, while
  $w^\star = \tfrac{1}{2} R_{\mathrm{eff}}(\mu^\star, \nu^\star)^{-1} a_t$ and uniqueness hold
  whenever $R_{\mathrm{eff}}(\mu^\star, \nu^\star) \succ 0$.
-/

public section

namespace Papers.arxiv_2607_10764

open MeasureTheory Matrix Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Topology

private theorem continuousOn_star_dotProduct {M : ℕ} {Q : Type*} [TopologicalSpace Q]
    {a : Q → Fin M → ℂ} {G : Set Q} (ha : ContinuousOn a G) (w : Fin M → ℂ) :
    ContinuousOn (fun q ↦ star (a q) ⬝ᵥ w) G :=
  (by simp_rw [dotProduct]; fun_prop : Continuous fun u : Fin M → ℂ ↦ star u ⬝ᵥ w).comp_continuousOn
    ha
/-! ### 3. Weak Duality, Strong Duality, KKT Conditions, and Repaired Uniqueness -/

private theorem norm_dotProduct_add_sq {M : ℕ} (v w d : Fin M → ℂ) (t : ℝ) :
    ‖star v ⬝ᵥ (w + t • d)‖ ^ 2 = ‖star v ⬝ᵥ w‖ ^ 2 +
      2 * t * (star ((star v ⬝ᵥ w) • v) ⬝ᵥ d).re + t ^ 2 * ‖star v ⬝ᵥ d‖ ^ 2 := by
  rw [show t • d = (t : ℂ) • d from funext fun _ ↦ Complex.real_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul, star_smul, smul_dotProduct, smul_eq_mul,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]; ring

private theorem vecNormSq_add_real_smul {M : ℕ} (w d : Fin M → ℂ) (t : ℝ) :
    vecNormSq (w + t • d) = vecNormSq w + 2 * t * (star w ⬝ᵥ d).re + t ^ 2 * vecNormSq d := by
  rw [show t • d = (t : ℂ) • d from funext fun _ ↦ Complex.real_smul]
  simp only [vecNormSq_def, dotProduct, Complex.re_sum, Pi.add_apply, Pi.smul_apply,
    Pi.star_apply, smul_eq_mul]
  rw [show (∑ m : Fin M, ‖w m + (t : ℂ) * d m‖ ^ 2) =
      ∑ m : Fin M, (‖w m‖ ^ 2 + 2 * t * (star (w m) * d m).re + t ^ 2 * ‖d m‖ ^ 2) from
    Finset.sum_congr rfl fun m _ ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; ring,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem exists_riesz_pi_complex {M : ℕ} (f : StrongDual ℝ (Fin M → ℂ)) :
    ∃ d : Fin M → ℂ, ∀ u : Fin M → ℂ, f u = (star u ⬝ᵥ d).re := by
  classical
  refine ⟨fun m ↦ (f (Pi.single m 1) : ℂ) + Complex.I * (f (Pi.single m Complex.I) : ℂ), fun u ↦ ?_⟩
  conv_lhs => rw [show u = ∑ m : Fin M, ((u m).re • (Pi.single m (1 : ℂ) : Fin M → ℂ) +
      (u m).im • (Pi.single m Complex.I : Fin M → ℂ)) by
    ext k; rw [Finset.sum_apply]; simp [Pi.single_apply, Finset.sum_add_distrib, Complex.re_add_im],
    map_sum]
  rw [dotProduct, Complex.re_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_add, f.map_smul, f.map_smul, smul_eq_mul, smul_eq_mul, Pi.star_apply, RCLike.star_def]
  simp [Complex.mul_re]

private theorem exists_small_pos_quad_neg {A B C : ℝ} (hC : 0 ≤ C) (hA : A ≤ 0)
    (hAB : A = 0 → B < 0) :
    ∃ t₀ > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) t₀, A + 2 * t * B + t ^ 2 * C < 0 := by
  rcases lt_or_eq_of_le hA with hAlt | hAeq
  · have hden : 0 < 2 * |B| + C + 1 := by positivity
    refine ⟨min 1 (-A / (2 * |B| + C + 1)), lt_min zero_lt_one (div_pos (neg_pos.mpr hAlt) hden),
      fun t ⟨ht0, htle⟩ ↦ ?_⟩
    have ht1 : t ≤ 1 := htle.trans (min_le_left _ _)
    have ht2 := (le_div_iff₀ hden).mp (htle.trans (min_le_right _ _))
    have htsq : t ^ 2 * C ≤ t * C := mul_le_mul_of_nonneg_right (by nlinarith) hC
    linarith [mul_le_mul_of_nonneg_left (le_abs_self B) ht0.le]
  · have hBneg := hAB hAeq; have hden : 0 < C + 1 := by positivity
    refine ⟨-B / (C + 1), div_pos (neg_pos.mpr hBneg) hden, fun t ⟨ht0, htle⟩ ↦ ?_⟩
    have ht_bd := (le_div_iff₀ hden).mp htle; rw [hAeq]; nlinarith

private theorem not_exists_strict_ascent_of_optimal {M : ℕ} {Q : Type*} [TopologicalSpace Q]
    {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ}
    (hG : IsCompact G) (ha : ContinuousOn a G)
    {w_star : Fin M → ℂ} (hw_opt : IsCanonicalBeamOptimal a_t a G τ P_tot w_star)
    (h' : Fin M → ℂ) (h_obj : 0 < (star a_t ⬝ᵥ h').re)
    (h_leak : ∀ q ∈ G, ‖star (a q) ⬝ᵥ w_star‖ ^ 2 = τ →
      (star ((star (a q) ⬝ᵥ w_star) • a q) ⬝ᵥ h').re < 0)
    (h_pow : vecNormSq w_star = P_tot → (star w_star ⬝ᵥ h').re < 0) : False := by
  classical
  obtain ⟨t_P, ht_P, hP_ok⟩ := exists_small_pos_quad_neg (vecNormSq_nonneg h')
    (sub_nonpos.mpr hw_opt.1.2) fun h0 ↦ h_pow (sub_eq_zero.mp h0)
  let φ : ℝ → Q → ℝ := fun t q ↦ ‖star (a q) ⬝ᵥ (w_star + t • h')‖ ^ 2 - τ
  have hφ_mono : ∀ {s t : ℝ} {q : Q}, 0 < s → s ≤ t → q ∈ G → φ t q < 0 → φ s q < 0 :=
    fun {s t q} hs hst hq hφt ↦ by
      have hφ0 : φ 0 q ≤ 0 := by simpa [φ] using sub_nonpos.mpr (hw_opt.1.1 q hq)
      have hid : t * φ s q = (t - s) * φ 0 q + s * φ t q -
          s * (t - s) * t * ‖star (a q) ⬝ᵥ h'‖ ^ 2 := by
        dsimp [φ]; rw [norm_dotProduct_add_sq, norm_dotProduct_add_sq, norm_dotProduct_add_sq]; ring
      have ht_pos : 0 < t := hs.trans_le hst
      have hprod : 0 ≤ s * (t - s) * t * ‖star (a q) ⬝ᵥ h'‖ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hst)) ht_pos.le) (sq_nonneg _)
      nlinarith
  have hpt : ∀ q ∈ G, ∃ n : ℕ, ∃ U : Set Q, IsOpen U ∧ q ∈ U ∧
      ∀ q' ∈ U ∩ G, φ ((1 / 2 : ℝ) ^ n) q' < 0 := fun q hq ↦ by
    obtain ⟨t₀, ht₀, ht₀_ok⟩ := exists_small_pos_quad_neg (sq_nonneg ‖star (a q) ⬝ᵥ h'‖)
      (sub_nonpos.mpr (hw_opt.1.1 q hq)) fun h0 ↦ h_leak q hq (sub_eq_zero.mp h0)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht₀ (by norm_num : (1 / 2 : ℝ) < 1)
    have hφq : φ ((1 / 2 : ℝ) ^ n) q < 0 := by
      dsimp [φ]; rw [norm_dotProduct_add_sq]
      linarith [ht₀_ok ((1 / 2 : ℝ) ^ n) ⟨by positivity, hn.le⟩]
    have hcont : ContinuousOn (φ ((1 / 2 : ℝ) ^ n)) G :=
      ((continuous_norm.pow 2).comp_continuousOn
        (continuousOn_star_dotProduct ha _)).sub continuousOn_const
    obtain ⟨U, hUo, hqU, hUG⟩ := continuousOn_iff.mp hcont q hq (Iio 0) isOpen_Iio hφq
    exact ⟨n, U, hUo, hqU, fun q' hq' ↦ hUG hq'⟩
  choose n_q U_q hUo hqU hUG using fun q : G ↦ hpt q.1 q.2
  obtain ⟨F, hF_cov⟩ := hG.elim_finite_subcover (fun q : G ↦ U_q q) hUo fun q hq ↦
    mem_iUnion.mpr ⟨⟨q, hq⟩, hqU ⟨q, hq⟩⟩
  let N : ℕ := F.sup n_q
  let t_step : ℝ := min t_P ((1 / 2 : ℝ) ^ N)
  have ht_pos : 0 < t_step := lt_min ht_P (by positivity)
  have hfeas : IsCanonicalBeamFeasible a G τ P_tot (w_star + t_step • h') := by
    refine ⟨fun q hq ↦ ?_, by rw [vecNormSq_add_real_smul]; linarith [hP_ok _ ⟨ht_pos,
      min_le_left _ _⟩]⟩
    obtain ⟨q₀, hq₀F, hqU₀⟩ := mem_iUnion₂.mp (hF_cov hq)
    have hle_pow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ n_q q₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Finset.le_sup hq₀F)
    have hneg := hφ_mono ht_pos ((min_le_right _ _).trans hle_pow) hq (hUG q₀ q ⟨hqU₀, hq⟩)
    exact sub_nonpos.mp hneg.le
  have hle_opt := hw_opt.2 _ hfeas
  rw [show t_step • h' = (t_step : ℂ) • h' from funext fun _ ↦ Complex.real_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hle_opt; nlinarith

private theorem exists_kkt_cone_combination {M : ℕ} {Q : Type*} [TopologicalSpace Q]
    (a_t : Fin M → ℂ) {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ}
    (hG : IsCompact G) (ha : ContinuousOn a G)
    {w₀ : Fin M → ℂ} (hw₀_leak : ∀ q ∈ G, ‖star (a q) ⬝ᵥ w₀‖ ^ 2 < τ)
    (hw₀_pow : vecNormSq w₀ < P_tot)
    {w_star : Fin M → ℂ} (hw_opt : IsCanonicalBeamOptimal a_t a G τ P_tot w_star) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (q_pt : ι → Q) (ν_star : ℝ),
      (∀ i, 0 ≤ c i) ∧ (∀ i, q_pt i ∈ G ∧ ‖star (a (q_pt i)) ⬝ᵥ w_star‖ ^ 2 = τ) ∧
      0 ≤ ν_star ∧ ν_star * (P_tot - vecNormSq w_star) = 0 ∧
      (∑ i : ι, (c i : ℂ) • ((star (a (q_pt i)) ⬝ᵥ w_star) • a (q_pt i))) +
        (ν_star : ℂ) • w_star = ((1 / 2 : ℝ) : ℂ) • a_t := by
  classical
  let g_map : Q → (Fin M → ℂ) := fun q ↦ (star (a q) ⬝ᵥ w_star) • a q
  have hg_cont : ContinuousOn g_map G := (continuousOn_star_dotProduct ha w_star).smul ha
  let G_act : Set Q := {q ∈ G | ‖star (a q) ⬝ᵥ w_star‖ ^ 2 = τ}
  have hleak_cont : ContinuousOn (fun q ↦ ‖star (a q) ⬝ᵥ w_star‖ ^ 2) G :=
    (continuous_norm.pow 2).comp_continuousOn (continuousOn_star_dotProduct ha w_star)
  have hG_act_comp : IsCompact G_act := by
    obtain ⟨F, hF_cl, hFG⟩ := continuousOn_iff_isClosed.mp hleak_cont {τ} isClosed_singleton
    exact (show G_act = G ∩ F by ext q; simpa [G_act, and_comm] using congrArg (q ∈ ·) hFG) ▸
      hG.inter_right hF_cl
  let P_set : Set (Fin M → ℂ) := if vecNormSq w_star = P_tot then {w_star} else ∅
  have hP_comp : IsCompact P_set := by
    dsimp [P_set]; split_ifs <;> [exact isCompact_singleton; exact isCompact_empty]
  let y_t : Fin M → ℂ := ((1 / 2 : ℝ) : ℂ) • a_t
  let S' : Set (Fin M → ℂ) := (g_map '' G_act) ∪ (P_set ∪ {-y_t})
  have hS'_comp : IsCompact S' :=
    (hG_act_comp.image_of_continuousOn (hg_cont.mono fun _ hq ↦ hq.1)).union
      (hP_comp.union isCompact_singleton)
  have h0_mem : (0 : Fin M → ℂ) ∈ convexHull ℝ S' := by
    by_contra h0_not
    obtain ⟨f, u0, hf0, hf_gt⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S')
      hS'_comp.convexHull.isClosed h0_not
    have hu0_pos : 0 < u0 := by simpa using hf0
    obtain ⟨d_f, hd_f⟩ := exists_riesz_pi_complex f
    have hneg : ∀ v ∈ S', (star v ⬝ᵥ (-d_f)).re < 0 := fun v hv ↦ by
      have hfv := hf_gt v (subset_convexHull ℝ S' hv); rw [hd_f v] at hfv
      simp only [dotProduct_neg, Complex.neg_re]; linarith
    refine not_exists_strict_ascent_of_optimal hG ha hw_opt (-d_f) ?_
      (fun q hq heq ↦ hneg _ (Or.inl ⟨q, ⟨hq, heq⟩, rfl⟩))
      (fun hp ↦ hneg _ (Or.inr (Or.inl (by simp [P_set, hp]))))
    have hy := hneg (-y_t) (Or.inr (Or.inr rfl))
    simp only [y_t, star_neg, star_smul, neg_dotProduct, smul_dotProduct, RCLike.star_def,
      Complex.conj_ofReal, smul_eq_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hy; linarith
  obtain ⟨ι, hfin_ι, z_c, w_c, hz_sub, _, hw_pos, hw_sum, hsum0⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_mem
  let I_obj : Finset ι := Finset.univ.filter fun i ↦ z_c i = -y_t
  let I_rem : Finset ι := Finset.univ.filter fun i ↦ z_c i ≠ -y_t
  let I_leak : Finset ι := I_rem.filter fun i ↦ z_c i ∈ g_map '' G_act
  let I_pow : Finset ι := I_rem.filter fun i ↦ z_c i ∉ g_map '' G_act
  have hpow_mem : ∀ i ∈ I_pow, z_c i = w_star ∧ vecNormSq w_star = P_tot := fun i hi ↦ by
    have hz_ne := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hz_ng := (Finset.mem_filter.mp hi).2
    rcases hz_sub (mem_range_self i) with hg | (hzP | hzy)
    · exact False.elim (hz_ng hg)
    · dsimp [P_set] at hzP; split_ifs at hzP with hp
      · exact ⟨mem_singleton_iff.mp hzP, hp⟩
      · cases hzP
    · exact False.elim (hz_ne (mem_singleton_iff.mp hzy))
  let d0 : Fin M → ℂ := w₀ - w_star
  have hd0_neg : ∀ i ∈ I_rem, (star (z_c i) ⬝ᵥ d0).re < 0 := fun i hi ↦ by
    by_cases hg : z_c i ∈ g_map '' G_act
    · obtain ⟨q, ⟨hqG, hq_eq⟩, hzq⟩ := hg; rw [← hzq]
      have hsq := norm_dotProduct_add_sq (a q) w_star d0 1
      rw [one_smul, add_sub_cancel, hq_eq] at hsq
      linarith [hw₀_leak q hqG, sq_nonneg ‖star (a q) ⬝ᵥ d0‖]
    · obtain ⟨hz_w, hp⟩ := hpow_mem i (Finset.mem_filter.mpr ⟨hi, hg⟩); rw [hz_w]
      have hsq := vecNormSq_add_real_smul w_star d0 1
      rw [one_smul, add_sub_cancel, hp] at hsq; linarith [vecNormSq_nonneg d0]
  have hI_obj_ne : I_obj.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hrem_univ : I_rem = Finset.univ := by
      ext i; simp only [I_rem, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact fun heq ↦ Finset.eq_empty_iff_forall_notMem.mp hemp i (by simp [I_obj, heq])
    have huniv_ne : (Finset.univ : Finset ι).Nonempty := by
      by_contra hu; rw [Finset.not_nonempty_iff_eq_empty] at hu; simp [hu] at hw_sum
    have hneg_sum := Finset.sum_neg
      (fun i hi ↦ mul_neg_of_pos_of_neg (hw_pos i) (hd0_neg i (hrem_univ ▸ hi))) huniv_ne
    have h0_re : (star (∑ i : ι, w_c i • z_c i) ⬝ᵥ d0).re = 0 := by rw [hsum0]; simp
    rw [star_sum, sum_dotProduct, Complex.re_sum] at h0_re
    have hexp : ∑ i : ι, (star (w_c i • z_c i) ⬝ᵥ d0).re =
        ∑ i : ι, w_c i * (star (z_c i) ⬝ᵥ d0).re := Finset.sum_congr rfl fun i _ ↦ by
      rw [show w_c i • z_c i = (w_c i : ℂ) • z_c i from funext fun _ ↦ Complex.real_smul,
        star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  let lam0 : ℝ := ∑ i ∈ I_obj, w_c i
  have hlam0_pos : 0 < lam0 := Finset.sum_pos (fun i _ ↦ hw_pos i) hI_obj_ne
  let J := {i : ι // i ∈ I_leak}
  let q_J : J → Q := fun j ↦ (Finset.mem_filter.mp j.2).2.choose
  have hqJ : ∀ j : J, q_J j ∈ G_act ∧ g_map (q_J j) = z_c j.1 := fun j ↦
    (Finset.mem_filter.mp j.2).2.choose_spec
  let ν_star : ℝ := (∑ i ∈ I_pow, w_c i) / lam0
  refine ⟨J, inferInstance, fun j ↦ w_c j.1 / lam0, q_J, ν_star,
    fun j ↦ div_nonneg (hw_pos j.1).le hlam0_pos.le, fun j ↦ (hqJ j).1,
    div_nonneg (Finset.sum_nonneg fun i _ ↦ (hw_pos i).le) hlam0_pos.le, ?_, ?_⟩
  · rcases I_pow.eq_empty_or_nonempty with h_emp | ⟨i₀, hi₀⟩
    · simp [ν_star, h_emp]
    · simp [(hpow_mem i₀ hi₀).2]
  · have h1 : (∑ j : J, ((w_c j.1 / lam0 : ℝ) : ℂ) • g_map (q_J j)) =
        (lam0 : ℂ)⁻¹ • ∑ i ∈ I_leak, (w_c i : ℂ) • z_c i := by
      rw [← Finset.sum_coe_sort I_leak, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(hqJ j).2, smul_smul]; congr 1; push_cast; ring
    have h2 : (ν_star : ℂ) • w_star = (lam0 : ℂ)⁻¹ • ∑ i ∈ I_pow, (w_c i : ℂ) • z_c i := by
      rw [Finset.smul_sum, show ν_star = ∑ i ∈ I_pow, w_c i / lam0 from Finset.sum_div _ _ _,
        Complex.ofReal_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [(hpow_mem i hi).1, smul_smul]; congr 1; push_cast; ring
    have hobj : ∑ i ∈ I_obj, (w_c i : ℂ) • z_c i = -((lam0 : ℂ) • y_t) := by
      rw [show (lam0 : ℂ) • y_t = ∑ i ∈ I_obj, (w_c i : ℂ) • y_t by
        simp [lam0, Finset.sum_smul], ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, smul_neg]
    have htot : ∑ i ∈ Finset.univ, (w_c i : ℂ) • z_c i = 0 := by
      rw [← hsum0]; exact Finset.sum_congr rfl fun i _ ↦ funext fun _ ↦ Complex.real_smul.symm
    have hsplit : (∑ i ∈ I_leak, (w_c i : ℂ) • z_c i) + ∑ i ∈ I_pow, (w_c i : ℂ) • z_c i =
        (lam0 : ℂ) • y_t := by
      rw [Finset.sum_filter_add_sum_filter_not I_rem]
      have hall := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ z_c i = -y_t)
        (fun i ↦ (w_c i : ℂ) • z_c i)
      change (∑ i ∈ I_obj, (w_c i : ℂ) • z_c i) + ∑ i ∈ I_rem, (w_c i : ℂ) • z_c i = _ at hall
      rw [hobj, htot] at hall; exact eq_of_sub_eq_zero (by linear_combination hall)
    change (∑ j : J, ((w_c j.1 / lam0 : ℝ) : ℂ) • g_map (q_J j)) + (ν_star : ℂ) • w_star = y_t
    rw [h1, h2, ← smul_add, hsplit, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hlam0_pos.ne'), one_smul]

section MainDuality
variable {M : ℕ} {Q : Type*} [TopologicalSpace Q] [T2Space Q] [MeasurableSpace Q]
  [OpensMeasurableSpace Q]

/-- Weak duality: $\mathrm{Re}(a_t^H w) \le g(\mu, \nu)$ for primal-feasible $w$ and dual-feasible
$(\mu, \nu)$. -/
theorem weak_duality_beam {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ}
    (hG : IsCompact G) (ha : ContinuousOn a G)
    {w : Fin M → ℂ} (hprimal : IsCanonicalBeamFeasible a G τ P_tot w)
    {μ : Measure Q} {ν : ℝ} (hdual : IsBeamDualFeasible a_t a G τ P_tot μ ν) :
    (star a_t ⬝ᵥ w).re ≤ beamDualFunction a_t a G τ P_tot μ ν := by
  obtain ⟨hfin, hν, hbdd⟩ := hdual
  have hint := integrableOn_steering_mul_star_of_isCompact (μ := μ) hG ha
  refine (?_ : (star a_t ⬝ᵥ w).re ≤ beamLagrangian a_t a G τ P_tot w μ ν).trans
    (beamDualFunction_def a_t a G τ P_tot μ ν ▸ le_csSup hbdd ⟨w, rfl⟩)
  rw [beamLagrangian_eq_primal_add_slack a_t τ P_tot w ν hint]
  have hint_nn : 0 ≤ ∫ q in G, (τ - ‖star (a q) ⬝ᵥ w‖ ^ 2) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem hG.measurableSet] with q hq
    exact sub_nonneg.mpr (hprimal.1 q hq)
  linarith [mul_nonneg hν (sub_nonneg.mpr hprimal.2)]

/-- Zero-duality-gap characterization: complementary slackness and Wirtinger KKT stationarity. -/
theorem kkt_and_complementary_slackness_of_optimal {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q}
    {τ P_tot : ℝ} (hG : IsCompact G) (ha : ContinuousOn a G)
    {w_star : Fin M → ℂ} (hprimal : IsCanonicalBeamOptimal a_t a G τ P_tot w_star)
    {μ_star : Measure Q} {ν_star : ℝ}
    (hdual_feas : IsBeamDualFeasible a_t a G τ P_tot μ_star ν_star)
    (hgap : beamDualFunction a_t a G τ P_tot μ_star ν_star ≤ (star a_t ⬝ᵥ w_star).re) :
    beamDualFunction a_t a G τ P_tot μ_star ν_star = canonicalBeamOptimalValue a_t a G τ P_tot ∧
      (∫ q in G, (τ - ‖star (a q) ⬝ᵥ w_star‖ ^ 2) ∂μ_star) = 0 ∧
      ν_star * (P_tot - vecNormSq w_star) = 0 ∧
      effectiveCovariance a G μ_star ν_star *ᵥ w_star = ((1 / 2 : ℝ) : ℂ) • a_t := by
  obtain ⟨hfin, hν, hbdd⟩ := hdual_feas
  have hint := integrableOn_steering_mul_star_of_isCompact (μ := μ_star) hG ha
  have hpsd := posSemidef_effectiveCovariance hint hν
  have hint_nn : 0 ≤ ∫ q in G, (τ - ‖star (a q) ⬝ᵥ w_star‖ ^ 2) ∂μ_star := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem hG.measurableSet] with q hq
    exact sub_nonneg.mpr (hprimal.1.1 q hq)
  have hpow_nn := mul_nonneg hν (sub_nonneg.mpr hprimal.1.2)
  have hlag_exp := beamLagrangian_eq_primal_add_slack a_t τ P_tot w_star ν_star hint
  have hlag_le : beamLagrangian a_t a G τ P_tot w_star μ_star ν_star ≤
      beamDualFunction a_t a G τ P_tot μ_star ν_star := by
    rw [beamDualFunction_def]; exact le_csSup hbdd ⟨w_star, rfl⟩
  have hdual_eq : beamDualFunction a_t a G τ P_tot μ_star ν_star = (star a_t ⬝ᵥ w_star).re :=
    le_antisymm hgap (by linarith)
  have hlag_eq : beamLagrangian a_t a G τ P_tot w_star μ_star ν_star =
      beamDualFunction a_t a G τ P_tot μ_star ν_star := by linarith
  have hstat := (forall_beamLagrangian_le_iff_stationarity (τ := τ) (P_tot := P_tot) hpsd w_star).mp
    fun w ↦ by rw [hlag_eq, beamDualFunction_def]; exact le_csSup hbdd ⟨w, rfl⟩
  exact ⟨hdual_eq.trans (re_dotProduct_eq_canonicalBeamOptimalValue_of_isCanonicalBeamOptimal
    hprimal), by linarith, by linarith, hstat⟩

/-- Unconditional strong semi-infinite duality, primal/dual attainment, complementary slackness, and
Wirtinger KKT stationarity under compact $\mathcal{G}$, continuous $a$, and Slater condition. -/
theorem exists_primal_dual_optimal_and_strong_duality (a_t : Fin M → ℂ) {a : Q → Fin M → ℂ}
    {G : Set Q} {τ P_tot : ℝ} (hG : IsCompact G) (ha : ContinuousOn a G)
    (hslater : HasSlaterBeamCondition a G τ P_tot) :
    (∃ w_star, IsCanonicalBeamOptimal a_t a G τ P_tot w_star) ∧
      (∃ μ_star ν_star, IsBeamDualOptimal a_t a G τ P_tot μ_star ν_star ∧
        beamDualFunction a_t a G τ P_tot μ_star ν_star =
          canonicalBeamOptimalValue a_t a G τ P_tot) ∧
      ∀ w_star μ_star ν_star, IsCanonicalBeamOptimal a_t a G τ P_tot w_star →
        IsBeamDualOptimal a_t a G τ P_tot μ_star ν_star →
        (∫ q in G, (τ - ‖star (a q) ⬝ᵥ w_star‖ ^ 2) ∂μ_star) = 0 ∧
          ν_star * (P_tot - vecNormSq w_star) = 0 ∧
          effectiveCovariance a G μ_star ν_star *ᵥ w_star = ((1 / 2 : ℝ) : ℂ) • a_t := by
  classical
  obtain ⟨w₀, hw₀_leak, hw₀_pow⟩ := hslater
  obtain ⟨w_star, hw_opt⟩ := exists_isCanonicalBeamOptimal a_t
    ⟨w₀, fun q hq ↦ (hw₀_leak q hq).le, hw₀_pow.le⟩
  obtain ⟨ι, _, c, q_pt, ν_star, hc_nn, hq_act, hν_nn, hpow_cs, hcomb⟩ :=
    exists_kkt_cone_combination a_t hG ha hw₀_leak hw₀_pow hw_opt
  obtain ⟨hrest, hfin, hreal, hmom⟩ := atomic_sum_restrict_and_moment
    (Finset.univ : Finset ι) c q_pt hG.measurableSet (fun i _ ↦ hc_nn i)
    (fun i _ ↦ (hq_act i).1) a
  let μ_star : Measure Q := ∑ i : ι, ENNReal.ofReal (c i) • Measure.dirac (q_pt i)
  have hstat : effectiveCovariance a G μ_star ν_star *ᵥ w_star = ((1 / 2 : ℝ) : ℂ) • a_t := by
    rw [effectiveCovariance_def, hrest, hmom, add_mulVec, sum_mulVec, smul_mulVec, one_mulVec,
      ← hcomb]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mulVec]; congr 1; ext m
    simp [mulVec, dotProduct, steeringOuterProd_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  have hfin_rest : IsFiniteMeasure (μ_star.restrict G) := by rw [hrest]; exact hfin
  have hpsd := posSemidef_effectiveCovariance
    (integrableOn_steering_mul_star_of_isCompact (μ := μ_star) hG ha) hν_nn
  have hfeas_star : IsBeamDualFeasible a_t a G τ P_tot μ_star ν_star :=
    ⟨hfin_rest, hν_nn, (bddAbove_range_beamLagrangian_iff hpsd).mpr ⟨w_star, hstat⟩⟩
  have hquad : (star w_star ⬝ᵥ (steeringMomentMatrix a μ_star *ᵥ w_star)).re =
      τ * μ_star.real G := by
    rw [hmom, sum_mulVec, dotProduct_sum, Complex.re_sum, hreal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mulVec, dotProduct_smul, quadForm_steeringOuterProd, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re, (hq_act i).2, mul_comm]
  have hle_star : beamDualFunction a_t a G τ P_tot μ_star ν_star ≤ (star a_t ⬝ᵥ w_star).re := by
    rw [(beamDualFunction_eq_of_stationarity τ P_tot hpsd hstat).1, beamLagrangian_def,
      effectiveCovariance_def, hrest, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
      dotProduct_smul, (star_dotProduct_self_eq_vecNormSq w_star).1, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, hquad]
    linarith [hpow_cs]
  have hopt_star : IsBeamDualOptimal a_t a G τ P_tot μ_star ν_star :=
    ⟨hfeas_star, fun μ ν hfeas ↦ hle_star.trans (weak_duality_beam hG ha hw_opt.1 hfeas)⟩
  have hkkt_star := kkt_and_complementary_slackness_of_optimal hG ha hw_opt hfeas_star hle_star
  refine ⟨⟨w_star, hw_opt⟩, ⟨μ_star, ν_star, hopt_star, hkkt_star.1⟩, fun w' μ' ν' hw' hμ' ↦ ?_⟩
  have hle' : beamDualFunction a_t a G τ P_tot μ' ν' ≤ (star a_t ⬝ᵥ w').re :=
    (hμ'.2 μ_star ν_star hfeas_star).trans (hkkt_star.1.trans
      (re_dotProduct_eq_canonicalBeamOptimalValue_of_isCanonicalBeamOptimal hw').symm).le
  have hkkt' := kkt_and_complementary_slackness_of_optimal hG ha hw' hμ'.1 hle'
  exact ⟨hkkt'.2.1, hkkt'.2.2.1, hkkt'.2.2.2⟩

/-- Repaired closed-form and primal uniqueness theorem whenever $R_{\mathrm{eff}}(\mu^\star,
\nu^\star) \succ 0$. -/
theorem unique_primal_and_closedForm_of_posDef_effectiveCovariance (a_t : Fin M → ℂ)
    {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ} (hG : IsCompact G) (ha : ContinuousOn a G)
    (hslater : HasSlaterBeamCondition a G τ P_tot) {μ_star : Measure Q} {ν_star : ℝ}
    (hdual : IsBeamDualOptimal a_t a G τ P_tot μ_star ν_star)
    (hpd : (effectiveCovariance a G μ_star ν_star).PosDef) :
    (∃! w_star, IsCanonicalBeamOptimal a_t a G τ P_tot w_star) ∧
      ∀ w_star, IsCanonicalBeamOptimal a_t a G τ P_tot w_star ↔
        w_star = ((1 / 2 : ℝ) : ℂ) • ((effectiveCovariance a G μ_star ν_star)⁻¹ *ᵥ a_t) := by
  obtain ⟨⟨w₀_star, hw₀_opt⟩, _, hkkt_all⟩ :=
    exists_primal_dual_optimal_and_strong_duality a_t hG ha hslater
  have hformula : ∀ w, IsCanonicalBeamOptimal a_t a G τ P_tot w →
      w = ((1 / 2 : ℝ) : ℂ) • ((effectiveCovariance a G μ_star ν_star)⁻¹ *ᵥ a_t) := fun w hw ↦
    (isMax_beamLagrangian_iff_of_posDef (τ := τ) (P_tot := P_tot) hpd w).mp
      ((forall_beamLagrangian_le_iff_stationarity hpd.posSemidef w).mpr
        (hkkt_all w μ_star ν_star hw hdual).2.2)
  have hw₀_eq := hformula w₀_star hw₀_opt
  refine ⟨⟨w₀_star, hw₀_opt, fun w hw ↦ (hformula w hw).trans hw₀_eq.symm⟩,
    fun w ↦ ⟨hformula w, fun hw ↦ by rw [hw, ← hw₀_eq]; exact hw₀_opt⟩⟩

private theorem isReferenceSOCPFeasible_convex_combo {M : ℕ} {Q : Type*}
    {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {P_tot : ℝ}
    {w₀ w₁ : Fin M → ℂ} {t₀ t₁ θ : ℝ}
    (h₀ : IsReferenceSOCPFeasible a_t a G P_tot w₀ t₀)
    (h₁ : IsReferenceSOCPFeasible a_t a G P_tot w₁ t₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    IsReferenceSOCPFeasible a_t a G P_tot
      (((1 - θ : ℝ) : ℂ) • w₀ + (θ : ℂ) • w₁) ((1 - θ) * t₀ + θ * t₁) := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  refine ⟨add_nonneg (mul_nonneg h1θ h₀.1) (mul_nonneg hθ₀ h₁.1), ?_, fun q hq ↦ ?_, ?_⟩
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, h₀.2.1, h₁.2.1]; ring
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc ‖((1 - θ : ℝ) : ℂ) * (star (a q) ⬝ᵥ w₀) + (θ : ℂ) * (star (a q) ⬝ᵥ w₁)‖
        ≤ ‖((1 - θ : ℝ) : ℂ) * (star (a q) ⬝ᵥ w₀)‖ + ‖(θ : ℂ) * (star (a q) ⬝ᵥ w₁)‖ :=
          norm_add_le _ _
      _ = (1 - θ) * ‖star (a q) ⬝ᵥ w₀‖ + θ * ‖star (a q) ⬝ᵥ w₁‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg h1θ, Real.norm_of_nonneg hθ₀]
      _ ≤ (1 - θ) * t₀ + θ * t₁ :=
          add_le_add (mul_le_mul_of_nonneg_left (h₀.2.2.1 q hq) h1θ)
            (mul_le_mul_of_nonneg_left (h₁.2.2.1 q hq) hθ₀)
  · calc vecNormSq (((1 - θ : ℝ) : ℂ) • w₀ + (θ : ℂ) • w₁)
        ≤ ∑ m : Fin M, ((1 - θ) * ‖w₀ m‖ ^ 2 + θ * ‖w₁ m‖ ^ 2) := by
          rw [vecNormSq_def]; refine Finset.sum_le_sum fun m _ ↦ ?_
          have htri : ‖(((1 - θ : ℝ) : ℂ) • w₀ + (θ : ℂ) • w₁) m‖ ≤
              (1 - θ) * ‖w₀ m‖ + θ * ‖w₁ m‖ := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            calc ‖((1 - θ : ℝ) : ℂ) * w₀ m + (θ : ℂ) * w₁ m‖
                ≤ ‖((1 - θ : ℝ) : ℂ) * w₀ m‖ + ‖(θ : ℂ) * w₁ m‖ := norm_add_le _ _
              _ = (1 - θ) * ‖w₀ m‖ + θ * ‖w₁ m‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg h1θ, Real.norm_of_nonneg hθ₀]
          have hsq₁ : ‖(((1 - θ : ℝ) : ℂ) • w₀ + (θ : ℂ) • w₁) m‖ ^ 2 ≤
              ((1 - θ) * ‖w₀ m‖ + θ * ‖w₁ m‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          linarith [mul_nonneg (mul_nonneg hθ₀ h1θ) (sq_nonneg (‖w₀ m‖ - ‖w₁ m‖))]
      _ = (1 - θ) * vecNormSq w₀ + θ * vecNormSq w₁ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            vecNormSq_def, vecNormSq_def]
      _ ≤ (1 - θ) * P_tot + θ * P_tot :=
          add_le_add (mul_le_mul_of_nonneg_left h₀.2.2.2 h1θ)
            (mul_le_mul_of_nonneg_left h₁.2.2.2 hθ₀)
      _ = P_tot := by ring

private theorem isReferenceSOCPOptimal_of_lagrangeMultiplier {M : ℕ} {Q : Type*}
    {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot lam_g : ℝ}
    {w_star : Fin M → ℂ} (hopt : IsCanonicalBeamOptimal a_t a G τ P_tot w_star)
    (hτ : 0 < τ) (hlam_nonneg : 0 ≤ lam_g)
    (hlam : ∀ w t_g, IsReferenceSOCPFeasible a_t a G P_tot w t_g →
      (star a_t ⬝ᵥ w).re - lam_g * (t_g ^ 2 - τ) ≤ (star a_t ⬝ᵥ w_star).re) :
    IsReferenceSOCPOptimal a_t a G P_tot (2 * lam_g * Real.sqrt τ) w_star (Real.sqrt τ) := by
  have him_star := (im_dotProduct_eq_zero_and_re_eq_norm_of_isCanonicalBeamOptimal hopt).1
  have hfeas_star : IsReferenceSOCPFeasible a_t a G P_tot w_star (Real.sqrt τ) :=
    ⟨Real.sqrt_nonneg τ, him_star, fun q hq ↦ Real.le_sqrt_of_sq_le (hopt.1.1 q hq), hopt.1.2⟩
  refine ⟨hfeas_star, fun w t_g hfeas ↦ ?_⟩
  simp only [referenceSOCPObj_def]
  let d : ℝ := (star a_t ⬝ᵥ w).re - (star a_t ⬝ᵥ w_star).re -
    2 * lam_g * Real.sqrt τ * (t_g - Real.sqrt τ)
  let C : ℝ := lam_g * (t_g - Real.sqrt τ) ^ 2
  have hC : 0 ≤ C := mul_nonneg hlam_nonneg (sq_nonneg _)
  have hd_nonpos : d ≤ 0 := by
    by_contra hd_pos; push Not at hd_pos
    let θ : ℝ := min (1 / 2) (d / (2 * (C + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hd_pos (by linarith))
    have hθ_le_one : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hθ_le_div : θ ≤ d / (2 * (C + 1)) := min_le_right _ _
    have hfeas_θ := isReferenceSOCPFeasible_convex_combo hfeas_star hfeas hθ_pos.le hθ_le_one
    have hlag_θ := hlam (((1 - θ : ℝ) : ℂ) • w_star + (θ : ℂ) • w)
      ((1 - θ) * Real.sqrt τ + θ * t_g) hfeas_θ
    have hre_θ : (star a_t ⬝ᵥ (((1 - θ : ℝ) : ℂ) • w_star + (θ : ℂ) • w)).re =
        (1 - θ) * (star a_t ⬝ᵥ w_star).re + θ * (star a_t ⬝ᵥ w).re := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hpoly : ((1 - θ) * Real.sqrt τ + θ * t_g) ^ 2 - τ =
        2 * θ * Real.sqrt τ * (t_g - Real.sqrt τ) + θ ^ 2 * (t_g - Real.sqrt τ) ^ 2 := by
      calc ((1 - θ) * Real.sqrt τ + θ * t_g) ^ 2 - τ
          = ((1 - θ) * Real.sqrt τ + θ * t_g) ^ 2 - Real.sqrt τ ^ 2 := by rw [Real.sq_sqrt hτ.le]
        _ = 2 * θ * Real.sqrt τ * (t_g - Real.sqrt τ) + θ ^ 2 * (t_g - Real.sqrt τ) ^ 2 := by ring
    rw [hre_θ, hpoly] at hlag_θ
    have hθd_le : θ * d ≤ θ * (θ * C) := by dsimp only [d, C]; linarith
    have hd_le_θC : d ≤ θ * C := le_of_mul_le_mul_left hθd_le hθ_pos
    have hθC_lt : θ * C < d := by
      have h1 : θ * (2 * (C + 1)) ≤ d := (le_div_iff₀ (by linarith)).mp hθ_le_div
      linarith [mul_nonneg hθ_pos.le (by linarith : 0 ≤ C + 2)]
    exact (hd_le_θC.trans_lt hθC_lt).false
  dsimp only [d] at hd_nonpos; linarith

/-- Canonical-to-SOCP Pareto scalarization via the optimal dual leakage measure: for $\tau > 0$,
any canonical primal optimum $w^\star$ and dual optimum $(\mu^\star, \nu^\star)$ yield a reference
SOCP optimum $(w^\star, \sqrt{\tau})$ at penalty $\beta(\tau) = 2 \mu^\star(\mathcal{G})
\sqrt{\tau} \ge 0$. -/
theorem isReferenceSOCPOptimal_of_isBeamDualOptimal {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ}
    {G : Set Q} {τ P_tot : ℝ} (hG : IsCompact G) (ha : ContinuousOn a G)
    (hslater : HasSlaterBeamCondition a G τ P_tot) (hτ : 0 < τ)
    {w_star : Fin M → ℂ} (hopt : IsCanonicalBeamOptimal a_t a G τ P_tot w_star)
    {μ_star : Measure Q} {ν_star : ℝ} (hdual : IsBeamDualOptimal a_t a G τ P_tot μ_star ν_star) :
    IsReferenceSOCPOptimal a_t a G P_tot (2 * μ_star.real G * Real.sqrt τ) w_star
      (Real.sqrt τ) := by
  obtain ⟨_, ⟨μ₀, ν₀, hdual₀, hgap₀⟩, _⟩ :=
    exists_primal_dual_optimal_and_strong_duality a_t hG ha hslater
  have hopt_val := re_dotProduct_eq_canonicalBeamOptimalValue_of_isCanonicalBeamOptimal hopt
  have hdual_le : beamDualFunction a_t a G τ P_tot μ_star ν_star ≤ (star a_t ⬝ᵥ w_star).re :=
    (hdual.2 μ₀ ν₀ hdual₀.1).trans (hgap₀.trans hopt_val.symm).le
  refine isReferenceSOCPOptimal_of_lagrangeMultiplier hopt hτ measureReal_nonneg
    fun w t_g hfeas ↦ ?_
  obtain ⟨hfin, hν, hbdd⟩ := hdual.1
  have hint := integrableOn_steering_mul_star_of_isCompact (μ := μ_star) hG ha
  have hlag_le : beamLagrangian a_t a G τ P_tot w μ_star ν_star ≤ (star a_t ⬝ᵥ w_star).re :=
    (le_csSup hbdd ⟨w, rfl⟩).trans (beamDualFunction_def a_t a G τ P_tot μ_star ν_star ▸ hdual_le)
  rw [beamLagrangian_eq_primal_add_slack a_t τ P_tot w ν_star hint] at hlag_le
  have hfin_G : μ_star G ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ]; exact measure_ne_top _ univ
  have hc : IntegrableOn (fun q ↦ ((‖star (a q) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ)) G μ_star := by
    rw [show (fun q ↦ ((‖star (a q) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ)) =
        fun q ↦ ∑ i : Fin M, ∑ j : Fin M, star (w i) * (a q i * star (a q j)) * w j by
      ext q; rw [← quadForm_steeringOuterProd]
      simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      ((hint i j).const_mul (star (w i))).mul_const (w j)
  have hint_slack : IntegrableOn (fun q ↦ τ - ‖star (a q) ⬝ᵥ w‖ ^ 2) G μ_star :=
    (integrableOn_const hfin_G).sub (Complex.reCLM.integrable_comp hc)
  have hint_mono : μ_star.real G * (τ - t_g ^ 2) ≤
      ∫ q in G, (τ - ‖star (a q) ⬝ᵥ w‖ ^ 2) ∂μ_star := by
    have hconst : ∫ _ in G, (τ - t_g ^ 2) ∂μ_star = μ_star.real G * (τ - t_g ^ 2) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const hfin_G) hint_slack hG.measurableSet
      fun q hq ↦ sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) (hfeas.2.2.1 q hq) 2) τ
  linarith [mul_nonneg hν (sub_nonneg.mpr hfeas.2.2.2)]

/-- Unconditional canonical-to-SOCP Pareto scalarization (Section II-C): under compact
$\mathcal{G}$, continuous $a$, and the strict Slater condition, for every $\tau > 0$ and every
canonical primal optimum $w^\star$ there exists a non-negative penalty $\beta \ge 0$ such that
$(w^\star, \sqrt{\tau})$ is optimal for the reference SOCP. -/
theorem exists_penalty_isReferenceSOCPOptimal_of_isCanonicalBeamOptimal
    {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ}
    (hG : IsCompact G) (ha : ContinuousOn a G)
    (hslater : HasSlaterBeamCondition a G τ P_tot) (hτ : 0 < τ)
    {w_star : Fin M → ℂ} (hopt : IsCanonicalBeamOptimal a_t a G τ P_tot w_star) :
    ∃ β ≥ 0, IsReferenceSOCPOptimal a_t a G P_tot β w_star (Real.sqrt τ) := by
  obtain ⟨_, ⟨μ_star, ν_star, hdual, _⟩, _⟩ :=
    exists_primal_dual_optimal_and_strong_duality a_t hG ha hslater
  exact ⟨2 * μ_star.real G * Real.sqrt τ,
    mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) (Real.sqrt_nonneg τ),
    isReferenceSOCPOptimal_of_isBeamDualOptimal hG ha hslater hτ hopt hdual⟩

end MainDuality

/-! ### 4. Genuine 3D Spherical-Wave LEO Non-Uniqueness and Singular-$R_{\mathrm{eff}}$ Witness -/

private noncomputable def leoDist (x : ℝ) : ℝ := Real.sqrt ((x + 150) ^ 2 + 360000)
private noncomputable def leoR0 : ℝ := leoDist 0
private noncomputable def leoH (k x : ℝ) : ℂ :=
  ((leoR0 / leoDist x : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * ((leoDist x - leoR0 : ℝ) : ℂ))

private theorem norm_exp_neg_I_sub_linear_le (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ)) - (1 - Complex.I * (θ : ℂ))‖ ≤ 3 * θ ^ 2 ∧
      ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ ≤ 4 * |θ| := by
  let z : ℂ := -Complex.I * (θ : ℂ)
  have hz_norm : ‖z‖ = |θ| := by simp [z]
  have hexp_norm : ‖Complex.exp z‖ = 1 := by
    rw [show z = ((-θ : ℝ) : ℂ) * Complex.I by dsimp [z]; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hquad : ‖Complex.exp z - 1 - z‖ ≤ 3 * θ ^ 2 := by
    rcases le_or_gt |θ| 1 with hle | hgt
    · have h1 := Complex.norm_exp_sub_one_sub_id_le (hz_norm ▸ hle)
      rw [hz_norm, sq_abs] at h1; linarith [sq_nonneg θ]
    · have h1 := norm_sub_le (Complex.exp z - 1) z
      have h2 := norm_sub_le (Complex.exp z) 1
      rw [hexp_norm, norm_one] at h2; rw [hz_norm] at h1; nlinarith [sq_abs θ]
  refine ⟨?_, ?_⟩
  · rw [show Complex.exp (-Complex.I * (θ : ℂ)) - (1 - Complex.I * (θ : ℂ)) =
      Complex.exp z - 1 - z by dsimp [z]; ring]; exact hquad
  · rcases le_or_gt |θ| 1 with hle | hgt
    · have h1 := (norm_add_le (Complex.exp z - 1 - z) z).trans (add_le_add hquad (le_of_eq hz_norm))
      rw [sub_add_cancel, ← sq_abs θ] at h1; nlinarith [abs_nonneg θ]
    · have h1 := norm_sub_le (Complex.exp z) 1; rw [hexp_norm, norm_one] at h1; linarith

private theorem leo_pointwise_bounds {k y : ℝ} (hk : 0 < k) (hy : y ∈ Icc (-20 : ℝ) 20) :
    let η : ℂ := (k : ℂ) + ((leoR0⁻¹ : ℝ) : ℂ) * Complex.I
    ‖leoH k y‖ ^ 2 = 382500 / ((y + 150) ^ 2 + 360000) ∧
      ‖leoH k y - 1‖ ≤ (1 + 4 * k) * |y| ∧
      |(η * leoH k y).re - k| ≤ (4 * k + 1) * k ^ 2 * y ^ 2 := by
  intro η
  have hr0_sq : leoR0 ^ 2 = 382500 := by
    dsimp [leoR0, leoDist]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hr0_pos : 0 < leoR0 := Real.sqrt_pos.mpr (by norm_num)
  have hr0_ge : 600 ≤ leoR0 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 600), leoR0, leoDist]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hr0_le : leoR0 ≤ 700 := by nlinarith [hr0_sq, hr0_pos]
  have hd_ge : 600 ≤ leoDist y := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 600), leoDist]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y + 150)])
  have hd_sq : leoDist y ^ 2 = (y + 150) ^ 2 + 360000 := Real.sq_sqrt (by positivity)
  have hdiff_abs : |leoDist y - leoR0| ≤ |y| := by
    have hid : leoDist y - leoR0 = (300 * y + y ^ 2) / (leoDist y + leoR0) := by
      rw [eq_div_iff (by linarith)]; nlinarith [hd_sq, hr0_sq]
    rw [hid, abs_div, abs_of_pos (a := leoDist y + leoR0) (by linarith),
      div_le_iff₀ (by linarith)]
    have hy_abs : |y| ≤ 20 := abs_le.mpr hy
    have h1 := (abs_add_le (300 * y) (y ^ 2)).trans_eq
      (by rw [abs_mul, abs_of_pos (a := (300 : ℝ)) (by norm_num), abs_of_nonneg (sq_nonneg y)])
    nlinarith [sq_abs y, abs_nonneg y]
  let θ := k * (leoDist y - leoR0)
  let eθ := Complex.exp (-Complex.I * (θ : ℂ))
  have heθ_eq : leoH k y = ((leoR0 / leoDist y : ℝ) : ℂ) * eθ := by
    dsimp [leoH, eθ, θ]; congr 1; congr 1; push_cast; ring
  have heθ_norm : ‖eθ‖ = 1 := by
    have heθ_c : eθ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      dsimp [eθ]; congr 1; push_cast; ring
    rw [heθ_c, Complex.norm_exp_ofReal_mul_I]
  have hθ_abs : |θ| ≤ k * |y| := by
    dsimp [θ]; rw [abs_mul, abs_of_pos hk]; exact mul_le_mul_of_nonneg_left hdiff_abs hk.le
  have hθ_sq : θ ^ 2 ≤ k ^ 2 * y ^ 2 := by
    rw [← sq_abs θ, ← sq_abs y, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hθ_abs 2
  obtain ⟨heθ_q, heθ_l⟩ := norm_exp_neg_I_sub_linear_le θ
  have hn_sq : ‖leoH k y‖ ^ 2 = 382500 / ((y + 150) ^ 2 + 360000) := by
    rw [heθ_eq, norm_mul, heθ_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_pow, hr0_sq, hd_sq]
  have hlip : ‖leoH k y - 1‖ ≤ (1 + 4 * k) * |y| := by
    rw [heθ_eq, show ((leoR0 / leoDist y : ℝ) : ℂ) * eθ - 1 =
      ((leoR0 / leoDist y - 1 : ℝ) : ℂ) * eθ + (eθ - 1) by push_cast; ring]
    have ha1 : ‖((leoR0 / leoDist y - 1 : ℝ) : ℂ) * eθ‖ ≤ |y| := by
      rw [norm_mul, heθ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        show leoR0 / leoDist y - 1 = -(leoDist y - leoR0) / leoDist y by field_simp; ring,
        abs_div, abs_neg, abs_of_pos (a := leoDist y) (by linarith), div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg y]
    have ha2 : ‖eθ - 1‖ ≤ 4 * k * |y| := heθ_l.trans (by linarith)
    linarith [norm_add_le (((leoR0 / leoDist y - 1 : ℝ) : ℂ) * eθ) (eθ - 1)]
  refine ⟨hn_sq, hlip, ?_⟩
  let δe := eθ - (1 - Complex.I * (θ : ℂ))
  have hid_re : (η * leoH k y).re - k = (k * leoR0 * δe.re - δe.im) / leoDist y := by
    have he_sub : eθ = (1 - Complex.I * (θ : ℂ)) + δe := by dsimp [δe]; ring
    rw [heθ_eq, he_sub]; dsimp [η, θ]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
    field_simp [hr0_pos.ne', show leoDist y ≠ 0 by linarith]; ring
  rw [hid_re, abs_div, abs_of_pos (a := leoDist y) (by linarith), div_le_iff₀ (by linarith)]
  have hd_re : |δe.re| ≤ 3 * θ ^ 2 := (Complex.abs_re_le_norm δe).trans heθ_q
  have hd_im : |δe.im| ≤ 3 * θ ^ 2 := (Complex.abs_im_le_norm δe).trans heθ_q
  have h1 := (abs_sub (k * leoR0 * δe.re) δe.im).trans_eq
    (by rw [abs_mul, abs_of_pos (mul_pos hk hr0_pos)])
  have hkr : k * leoR0 ≤ 700 * k := by nlinarith
  have h2 := mul_le_mul hkr hd_re (abs_nonneg _) (by positivity)
  have h3 : (700 * k) * (3 * θ ^ 2) + 3 * θ ^ 2 ≤ (2100 * k + 3) * (k ^ 2 * y ^ 2) := by
    rw [show (700 * k) * (3 * θ ^ 2) + 3 * θ ^ 2 = (2100 * k + 3) * θ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hθ_sq (by positivity)
  have h4 : (2100 * k + 3) * (k ^ 2 * y ^ 2) ≤ (4 * k + 1) * k ^ 2 * y ^ 2 * 600 := by
    rw [show (4 * k + 1) * k ^ 2 * y ^ 2 * 600 = (2400 * k + 600) * (k ^ 2 * y ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : (4 * k + 1) * k ^ 2 * y ^ 2 * 600 ≤ (4 * k + 1) * k ^ 2 * y ^ 2 * leoDist y :=
    mul_le_mul_of_nonneg_left hd_ge (by positivity)
  linarith

private theorem leo_even_odd_bound {k s x : ℝ} (hk : 0 < k) (hx : x ∈ Icc (-20 : ℝ) 20) :
    let η : ℂ := (k : ℂ) + ((leoR0⁻¹ : ℝ) : ℂ) * Complex.I
    let C_lin : ℝ := (4 * k + 1) * k ^ 2 + ‖η‖ * (1 + 4 * k) ^ 2 + 1
    let c0 : ℝ := 292500 / 400000 ^ 2
    |s| * ‖η‖ ≤ 1 → 2 * |s| * C_lin ≤ c0 →
      ‖(leoH k x + leoH k (-x)) / 2 + (s : ℂ) * η * ((leoH k x - leoH k (-x)) / 2)‖ ^ 2 ≤ 1 := by
  intro η C_lin c0 hs_norm hs_clin
  have hnx : -x ∈ Icc (-20 : ℝ) 20 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨hn_x, hlip_x, hre_x⟩ := leo_pointwise_bounds hk hx
  obtain ⟨hn_nx, hlip_nx, hre_nx⟩ := leo_pointwise_bounds hk hnx
  change |(η * leoH k x).re - k| ≤ (4 * k + 1) * k ^ 2 * x ^ 2 at hre_x
  change |(η * leoH k (-x)).re - k| ≤ (4 * k + 1) * k ^ 2 * (-x) ^ 2 at hre_nx
  rw [abs_neg] at hlip_nx; rw [neg_sq] at hre_nx
  let Eh := (leoH k x + leoH k (-x)) / 2
  let Oh := (leoH k x - leoH k (-x)) / 2
  have hpara : ‖Eh‖ ^ 2 + ‖Oh‖ ^ 2 = (‖leoH k x‖ ^ 2 + ‖leoH k (-x)‖ ^ 2) / 2 := by
    dsimp [Eh, Oh]; simp only [← Complex.normSq_eq_norm_sq, map_div₀, Complex.normSq_ofNat]
    simp [Complex.normSq_apply]; ring
  have hrat : (‖leoH k x‖ ^ 2 + ‖leoH k (-x)‖ ^ 2) / 2 ≤ 1 - c0 * x ^ 2 := by
    rw [hn_x, hn_nx]
    have hd1_p : 0 < (x + 150) ^ 2 + 360000 := by positivity
    have hd2_p : 0 < (-x + 150) ^ 2 + 360000 := by positivity
    have hp := mul_le_mul (by nlinarith [hx.1, hx.2] : (x + 150) ^ 2 + 360000 ≤ 400000)
      (by nlinarith [hx.1, hx.2] : (-x + 150) ^ 2 + 360000 ≤ 400000) hd2_p.le (by positivity)
    have hid : 1 - (382500 / ((x + 150) ^ 2 + 360000) + 382500 / ((-x + 150) ^ 2 + 360000)) / 2 =
        x ^ 2 * (292500 + x ^ 2) / (((x + 150) ^ 2 + 360000) * ((-x + 150) ^ 2 + 360000)) := by
      field_simp [hd1_p.ne', hd2_p.ne']; ring
    have hge : c0 * x ^ 2 ≤ x ^ 2 * (292500 + x ^ 2) /
        (((x + 150) ^ 2 + 360000) * ((-x + 150) ^ 2 + 360000)) := by
      dsimp [c0]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (mul_pos hd1_p hd2_p)]
      nlinarith [sq_nonneg x]
    linarith
  have hE1 : ‖Eh - 1‖ ≤ (1 + 4 * k) * |x| := by
    rw [show Eh - 1 = ((leoH k x - 1) + (leoH k (-x) - 1)) / 2 by dsimp [Eh]; ring,
      norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (leoH k x - 1) (leoH k (-x) - 1)]
  have hO_bd : ‖Oh‖ ≤ (1 + 4 * k) * |x| := by
    rw [show Oh = ((leoH k x - 1) - (leoH k (-x) - 1)) / 2 by dsimp [Oh]; ring,
      norm_div, Complex.norm_ofNat]
    linarith [norm_sub_le (leoH k x - 1) (leoH k (-x) - 1)]
  have hO_re : |(η * Oh).re| ≤ (4 * k + 1) * k ^ 2 * x ^ 2 := by
    have hrew : (η * Oh).re = (((η * leoH k x).re - k) - ((η * leoH k (-x)).re - k)) / 2 := by
      rw [show η * Oh = (η * leoH k x - η * leoH k (-x)) / 2 by dsimp [Oh]; ring,
        Complex.div_ofNat_re, Complex.sub_re]; ring
    rw [hrew, abs_div, abs_of_pos (a := (2 : ℝ)) zero_lt_two]
    linarith [abs_sub ((η * leoH k x).re - k) ((η * leoH k (-x)).re - k)]
  have hcross : |((star Eh) * (η * Oh)).re| ≤ C_lin * x ^ 2 := by
    rw [show (star Eh) * (η * Oh) = η * Oh + star (Eh - 1) * (η * Oh) by
      rw [star_sub, star_one]; ring, Complex.add_re]
    have halg : (1 + 4 * k) * |x| * (‖η‖ * ((1 + 4 * k) * |x|)) =
        ‖η‖ * (1 + 4 * k) ^ 2 * x ^ 2 := by rw [← sq_abs x]; ring
    have hrem : |((star (Eh - 1)) * (η * Oh)).re| ≤ ‖η‖ * (1 + 4 * k) ^ 2 * x ^ 2 :=
      (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul, norm_star, norm_mul]
        exact (mul_le_mul hE1 (mul_le_mul_of_nonneg_left hO_bd (norm_nonneg η))
          (by positivity) (by positivity)).trans_eq halg)
    have htri := abs_add_le (η * Oh).re ((star (Eh - 1)) * (η * Oh)).re
    have hexp_c : C_lin * x ^ 2 =
        (4 * k + 1) * k ^ 2 * x ^ 2 + ‖η‖ * (1 + 4 * k) ^ 2 * x ^ 2 + x ^ 2 := by
      dsimp only [C_lin]; ring
    rw [hexp_c]; linarith [sq_nonneg x]
  have hexp_sq : ‖Eh + (s : ℂ) * η * Oh‖ ^ 2 =
      ‖Eh‖ ^ 2 + 2 * s * ((star Eh) * (η * Oh)).re + (s * ‖η‖) ^ 2 * ‖Oh‖ ^ 2 := by
    have hns : ‖(s : ℂ) * (η * Oh)‖ ^ 2 = (s * ‖η‖) ^ 2 * ‖Oh‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      ring
    have hc : Complex.normSq (Eh + (s : ℂ) * (η * Oh)) =
        Complex.normSq Eh + 2 * s * ((star Eh) * (η * Oh)).re +
          Complex.normSq ((s : ℂ) * (η * Oh)) := by simp [Complex.normSq_apply]; ring
    rw [← Complex.normSq_eq_norm_sq, show (s : ℂ) * η * Oh = (s : ℂ) * (η * Oh) by ring, hc,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hns]
  have hs_sq : (s * ‖η‖) ^ 2 * ‖Oh‖ ^ 2 ≤ ‖Oh‖ ^ 2 := by
    have ha : |s * ‖η‖| ≤ 1 := by simpa [abs_mul] using hs_norm
    have h1 : (s * ‖η‖) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans_eq (one_pow 2)
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have hlin_s : 2 * s * ((star Eh) * (η * Oh)).re ≤ 2 * |s| * C_lin * x ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (a := (2 : ℝ)) zero_lt_two,
      show 2 * |s| * |((star Eh) * (η * Oh)).re| = (2 * |s|) * |((star Eh) * (η * Oh)).re| by ring,
      show 2 * |s| * C_lin * x ^ 2 = (2 * |s|) * (C_lin * x ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hcross (by positivity)
  have hclin_x : 2 * |s| * C_lin * x ^ 2 ≤ c0 * x ^ 2 :=
    mul_le_mul_of_nonneg_right hs_clin (sq_nonneg x)
  rw [hexp_sq]
  calc ‖Eh‖ ^ 2 + 2 * s * ((star Eh) * (η * Oh)).re + (s * ‖η‖) ^ 2 * ‖Oh‖ ^ 2
      ≤ ‖Eh‖ ^ 2 + c0 * x ^ 2 + ‖Oh‖ ^ 2 :=
        add_le_add (add_le_add le_rfl (hlin_s.trans hclin_x)) hs_sq
    _ = (‖Eh‖ ^ 2 + ‖Oh‖ ^ 2) + c0 * x ^ 2 := by ring
    _ = (‖leoH k x‖ ^ 2 + ‖leoH k (-x)‖ ^ 2) / 2 + c0 * x ^ 2 := by rw [hpara]
    _ ≤ (1 - c0 * x ^ 2) + c0 * x ^ 2 := add_le_add hrat le_rfl
    _ = 1 := by ring

/-- Genuine 3D spherical-wave two-satellite LEO counterexample (`p₀ = (-150, 0, 600)`,
`p₁ = (150, 0, 600)`, target `q_star = (0, 0, 10)`, wavelength `3 / 20`, ground segment
`[-20, 20] × {0} × {0}`, $\tau = 1$, $P_{\mathrm{tot}} = 10^7$): all standing and local assumptions
hold, yet two distinct primal optima $w_1 \neq w_2$ exist and $R_{\mathrm{eff}}(\mu^\star,
\nu^\star)$ is singular at every dual optimum. -/
theorem thm1_leo_nonuniqueness_and_singular_reff_counterexample :
    let p : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![-150, 0, 600], WithLp.toLp 2 ![150, 0, 600]]
    let q_star : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 10]
    let k : ℝ := wavenumber (3 / 20)
    let a := nearFieldSteeringVec p k
    let a_t := a q_star
    let G : Set (EuclideanSpace ℝ (Fin 3)) :=
      (fun x : ℝ ↦ WithLp.toLp 2 ![x, 0, 0]) '' Icc (-20 : ℝ) 20
    IsCompact G ∧ ContinuousOn a G ∧ a_t ≠ 0 ∧ Submodule.span ℂ (a '' G) = ⊤ ∧
      HasSlaterBeamCondition a G 1 (10 ^ 7) ∧
      (∃ w₁ w₂, w₁ ≠ w₂ ∧ IsCanonicalBeamOptimal a_t a G 1 (10 ^ 7) w₁ ∧
        IsCanonicalBeamOptimal a_t a G 1 (10 ^ 7) w₂) ∧
      ∀ μ_star ν_star, IsBeamDualOptimal a_t a G 1 (10 ^ 7) μ_star ν_star →
        ¬ (effectiveCovariance a G μ_star ν_star).PosDef ∧
          ¬ IsUnit (effectiveCovariance a G μ_star ν_star) := by
  intro p q_star k a a_t G
  let seg : ℝ → EuclideanSpace ℝ (Fin 3) := fun x ↦ WithLp.toLp 2 ![x, 0, 0]
  have hseg_cont : Continuous seg := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const])
  have hG_comp : IsCompact G := isCompact_Icc.image hseg_cont
  have hG_disj : ∀ q ∈ G, ∀ m : Fin 2, q ≠ p m := by
    rintro _ ⟨x, _, rfl⟩ m h_eq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h_eq
    fin_cases m <;> simp [p] at h2
  have ha_cont : ContinuousOn a G := continuousOn_nearFieldSteeringVec p k hG_disj
  have hat_ne : a_t ≠ 0 := nearFieldSteeringVec_ne_zero k fun m h_eq ↦ by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h_eq
    fin_cases m <;> simp [q_star, p] at h2
  have hslater : HasSlaterBeamCondition a G 1 (10 ^ 7) :=
    hasSlaterBeamCondition_of_pos a G (by norm_num) (by norm_num)
  have hnorm3 : ∀ u v wz : ℝ, ‖(WithLp.toLp 2 ![u, v, wz] : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (u ^ 2 + v ^ 2 + wz ^ 2) := fun u v wz ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hrange_seg : ∀ x : ℝ, elemRange p (seg x) 0 = leoDist x ∧
      elemRange p (seg x) 1 = leoDist (-x) := fun x ↦ by
    have hs0 : seg x - p 0 = WithLp.toLp 2 ![x + 150, 0, -600] := by
      ext i; fin_cases i <;> simp [seg, p]
    have hs1 : seg x - p 1 = WithLp.toLp 2 ![x - 150, 0, -600] := by
      ext i; fin_cases i <;> simp [seg, p]
    exact ⟨by rw [elemRange_apply, hs0, hnorm3, leoDist]; congr 1; ring,
      by rw [elemRange_apply, hs1, hnorm3, leoDist]; congr 1; ring⟩
  have hspan : Submodule.span ℂ (a '' G) = ⊤ := by
    have hq0 : seg 0 ∈ G := ⟨0, by norm_num, rfl⟩
    have hq10 : seg 10 ∈ G := ⟨10, by norm_num, rfl⟩
    have ha0_eq : a (seg 0) 0 = a (seg 0) 1 := by
      change nearFieldSteeringVec p k (seg 0) 0 = nearFieldSteeringVec p k (seg 0) 1
      rw [nearFieldSteeringVec_apply, nearFieldSteeringVec_apply, (hrange_seg 0).1,
        (hrange_seg 0).2, neg_zero]
    have ha0_ne : a (seg 0) 0 ≠ 0 := nearFieldSteeringVec_apply_ne_zero k (hG_disj _ hq0 0)
    have ha10_ne : a (seg 10) 1 ≠ a (seg 10) 0 := fun heq ↦ by
      have hn := congrArg (‖·‖) heq
      rw [norm_nearFieldSteeringVec_apply, norm_nearFieldSteeringVec_apply, _root_.inv_inj,
        (hrange_seg 10).1, (hrange_seg 10).2] at hn
      have hsq := congrArg (· ^ 2) hn
      dsimp [leoDist] at hsq; rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
    rw [eq_top_iff]; intro v _
    let c1 : ℂ := (v 1 - v 0) / (a (seg 10) 1 - a (seg 10) 0)
    let c0 : ℂ := (v 0 - c1 * a (seg 10) 0) / a (seg 0) 0
    have hv_eq : v = c0 • a (seg 0) + c1 • a (seg 10) := by
      have hd_ne : a (seg 10) 1 - a (seg 10) 0 ≠ 0 := sub_ne_zero.mpr ha10_ne
      ext m; fin_cases m
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c0]
        rw [div_mul_cancel₀ _ ha0_ne]; ring
      · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c0, ← ha0_eq]
        rw [div_mul_cancel₀ _ ha0_ne]; dsimp [c1]; field_simp [hd_ne]; ring
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ c0 (Submodule.subset_span ⟨_, hq0, rfl⟩))
      (Submodule.smul_mem _ c1 (Submodule.subset_span ⟨_, hq10, rfl⟩))
  obtain ⟨w₁, w₂, hw_ne, hw₁_opt, hw₂_opt⟩ : ∃ w₁ w₂, w₁ ≠ w₂ ∧
      IsCanonicalBeamOptimal a_t a G 1 (10 ^ 7) w₁ ∧
      IsCanonicalBeamOptimal a_t a G 1 (10 ^ 7) w₂ := by
    have hk_pos : 0 < k := wavenumber_pos (by norm_num)
    have hr0_sq : leoR0 ^ 2 = 382500 := by
      dsimp [leoR0, leoDist]; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hr0_pos : 0 < leoR0 := Real.sqrt_pos.mpr (by norm_num)
    let η : ℂ := (k : ℂ) + ((leoR0⁻¹ : ℝ) : ℂ) * Complex.I
    have hη_ne : η ≠ 0 := fun h0 ↦ hk_pos.ne' (by simpa [η] using congrArg Complex.re h0)
    let c0 : ℝ := 292500 / 400000 ^ 2
    let C_lin : ℝ := (4 * k + 1) * k ^ 2 + ‖η‖ * (1 + 4 * k) ^ 2 + 1
    let s0 : ℝ := min (1 / (‖η‖ + 1)) (c0 / (2 * C_lin))
    have hs0_pos : 0 < s0 := by positivity
    let rt : ℝ := elemRange p q_star 0
    have hrt_eq1 : elemRange p q_star 1 = rt := by
      have hs0 : q_star - p 0 = WithLp.toLp 2 ![150, 0, -590] := by
        ext i; fin_cases i <;> simp [q_star, p]; ring
      have hs1 : q_star - p 1 = WithLp.toLp 2 ![-150, 0, -590] := by
        ext i; fin_cases i <;> simp [q_star, p]; ring
      change elemRange p q_star 1 = elemRange p q_star 0
      rw [elemRange_apply, elemRange_apply, hs0, hs1, hnorm3, hnorm3]; norm_num
    have hrt_pos : 0 < rt := elemRange_pos_iff.mpr fun h_eq ↦ by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h_eq; simp [q_star, p] at h2
    let ut : ℂ := Complex.exp (Complex.I * (k : ℂ) * (rt : ℂ))
    have hut_norm : ‖ut‖ = 1 := by
      have hut_eq : ut = Complex.exp (((k * rt : ℝ) : ℂ) * Complex.I) := by
        dsimp [ut]; congr 1; push_cast; ring
      rw [hut_eq, Complex.norm_exp_ofReal_mul_I]
    let mk_w : ℝ → (Fin 2 → ℂ) := fun s ↦
      ![ut * ((leoR0 : ℂ) / 2 + (leoR0 : ℂ) * (s : ℂ) / 2 * η),
        ut * ((leoR0 : ℂ) / 2 - (leoR0 : ℂ) * (s : ℂ) / 2 * η)]
    have hopt_mk : ∀ s : ℝ, |s| ≤ s0 → IsCanonicalBeamOptimal a_t a G 1 (10 ^ 7) (mk_w s) := by
      intro s hs
      have hs_norm : |s| * ‖η‖ ≤ 1 := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < ‖η‖ + 1)).mp (hs.trans (min_le_left _ _))
        nlinarith [norm_nonneg η]
      have hs_clin : 2 * |s| * C_lin ≤ c0 := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_lin)).mp
          (hs.trans (min_le_right _ _))
        linarith
      have hpow_ok : vecNormSq (mk_w s) ≤ 10 ^ 7 := by
        have hr0_lt : leoR0 < 700 := by nlinarith [hr0_sq, hr0_pos]
        have hbd : ∀ pm : ℂ, ‖pm‖ = 1 →
            ‖ut * ((leoR0 : ℂ) / 2 + pm * ((leoR0 : ℂ) * (s : ℂ) / 2 * η))‖ ≤ 700 := fun pm hpm ↦ by
          rw [norm_mul, hut_norm, one_mul]
          refine (norm_add_le _ _).trans ?_
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0_pos.le, Complex.norm_ofNat,
            norm_mul, hpm, one_mul, norm_mul, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0_pos.le, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
          nlinarith
        have h0w : ‖mk_w s 0‖ ^ 2 ≤ 700 ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [mk_w] using hbd 1 norm_one) 2
        have h1w : ‖mk_w s 1‖ ^ 2 ≤ 700 ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          (by rw [show mk_w s 1 = ut * ((leoR0 : ℂ) / 2 + (-1 : ℂ) * ((leoR0 : ℂ) * (s : ℂ) / 2 *
            η)) by dsimp [mk_w]; ring]; exact hbd (-1) (by simp)) 2
        rw [vecNormSq_def, Fin.sum_univ_two]; linarith
      have hleak_ok : ∀ q ∈ G, ‖star (a q) ⬝ᵥ mk_w s‖ ^ 2 ≤ 1 := by
        rintro _ ⟨x, hx, rfl⟩
        let u0 : ℂ := Complex.exp (Complex.I * (k : ℂ) * (leoR0 : ℂ))
        have hu0_n : ‖u0‖ = 1 := by
          have hu0_eq : u0 = Complex.exp (((k * leoR0 : ℝ) : ℂ) * Complex.I) := by
            dsimp [u0]; congr 1; push_cast; ring
          rw [hu0_eq, Complex.norm_exp_ofReal_mul_I]
        have hr0_c : (leoR0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0_pos.ne'
        have hconj_a : ∀ y : ℝ, star (a (seg y) 0) = star u0 * leoH k y / (leoR0 : ℂ) := fun y ↦ by
          change star (nearFieldSteeringVec p k (seg y) 0) = _
          rw [nearFieldSteeringVec_apply, (hrange_seg y).1, RCLike.star_def, map_div₀,
            ← Complex.exp_conj]
          dsimp [u0, leoH]
          rw [← Complex.exp_conj]
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_div]
          field_simp [hr0_c, show (leoDist y : ℂ) ≠ 0 from
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne']
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have ha1_eq : a (seg x) 1 = a (seg (-x)) 0 := by
          change nearFieldSteeringVec p k (seg x) 1 = nearFieldSteeringVec p k (seg (-x)) 0
          rw [nearFieldSteeringVec_apply, nearFieldSteeringVec_apply, (hrange_seg x).2,
            (hrange_seg (-x)).1]
        have hfac : star (a (seg x)) ⬝ᵥ mk_w s = (ut * star u0) *
            ((leoH k x + leoH k (-x)) / 2 + (s : ℂ) * η * ((leoH k x - leoH k (-x)) / 2)) := by
          rw [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.star_apply, ha1_eq, hconj_a x,
            hconj_a (-x)]
          dsimp [mk_w]; field_simp [hr0_c]; ring
        rw [hfac, norm_mul, norm_mul, hut_norm, norm_star, hu0_n, mul_one, one_mul]
        exact leo_even_odd_bound hk_pos hx hs_norm hs_clin
      refine ⟨⟨hleak_ok, hpow_ok⟩, fun w hw ↦ ?_⟩
      have hw_q0 := hw.1 (seg 0) ⟨0, by norm_num, rfl⟩
      have ha_s0 : ∀ m : Fin 2, a (seg 0) m =
          Complex.exp (Complex.I * (k : ℂ) * (leoR0 : ℂ)) / (leoR0 : ℂ) := fun m ↦ by
        change nearFieldSteeringVec p k (seg 0) m = _
        fin_cases m
        · rw [Fin.zero_eta, nearFieldSteeringVec_apply, (hrange_seg 0).1, leoR0]
        · rw [Fin.mk_one, nearFieldSteeringVec_apply, (hrange_seg 0).2, neg_zero, leoR0]
      have hsum_le : ‖w 0 + w 1‖ ≤ leoR0 := by
        have hd0 : star (a (seg 0)) ⬝ᵥ w =
            star (Complex.exp (Complex.I * (k : ℂ) * (leoR0 : ℂ)) / (leoR0 : ℂ)) * (w 0 + w 1) := by
          rw [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.star_apply, ha_s0 0, ha_s0 1]; ring
        have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (leoR0 : ℂ))‖ = 1 := by
          rw [show Complex.I * (k : ℂ) * (leoR0 : ℂ) = ((k * leoR0 : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hn0 : ‖star (a (seg 0)) ⬝ᵥ w‖ = ‖w 0 + w 1‖ / leoR0 := by
          rw [hd0, norm_mul, norm_star, norm_div, hexp, Complex.norm_real,
            Real.norm_of_nonneg hr0_pos.le, one_div_mul_eq_div]
        exact (div_le_one hr0_pos).mp (hn0 ▸ by nlinarith [norm_nonneg (star (a (seg 0)) ⬝ᵥ w)])
      have hat_v : ∀ m : Fin 2, a_t m = ut / (rt : ℂ) := fun m ↦ by
        change nearFieldSteeringVec p k q_star m = _
        fin_cases m <;>
          [rw [Fin.zero_eta, nearFieldSteeringVec_apply];
           rw [Fin.mk_one, nearFieldSteeringVec_apply, hrt_eq1]]
      have hval_s : (star a_t ⬝ᵥ mk_w s).re = leoR0 / rt := by
        have hrt_c : (rt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt_pos.ne'
        have hds : star a_t ⬝ᵥ mk_w s = (star ut * ut) * ((leoR0 : ℂ) / (rt : ℂ)) := by
          rw [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.star_apply, hat_v 0, hat_v 1,
            star_div₀, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def]
          dsimp [mk_w]; field_simp [hrt_c]; ring
        rw [hds, RCLike.star_def, Complex.conj_mul', hut_norm, Complex.ofReal_one, one_pow,
          one_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      have hval_w : (star a_t ⬝ᵥ w).re ≤ leoR0 / rt := by
        have hdw : star a_t ⬝ᵥ w = star (ut / (rt : ℂ)) * (w 0 + w 1) := by
          rw [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.star_apply, hat_v 0, hat_v 1]; ring
        refine (Complex.re_le_norm _).trans ?_
        rw [hdw, norm_mul, norm_star, norm_div, hut_norm, Complex.norm_real,
          Real.norm_of_nonneg hrt_pos.le, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hsum_le hrt_pos.le
      linarith
    refine ⟨mk_w s0, mk_w (-s0), fun heq ↦ ?_,
      hopt_mk s0 (by rw [abs_of_pos hs0_pos]), hopt_mk (-s0) (by rw [abs_neg, abs_of_pos hs0_pos])⟩
    have h0 := congrFun heq 0
    simp only [mk_w, Matrix.cons_val_zero, Complex.ofReal_neg] at h0
    have hut_ne : ut ≠ 0 := fun h0u ↦ by rw [h0u, norm_zero] at hut_norm; norm_num at hut_norm
    have hdiff : (leoR0 : ℂ) * (s0 : ℂ) * η = 0 := by linear_combination mul_left_cancel₀ hut_ne h0
    rcases mul_eq_zero.mp hdiff with hrs0 | hη0
    · rcases mul_eq_zero.mp hrs0 with hr0z | hs0z
      · exact hr0_pos.ne' (Complex.ofReal_eq_zero.mp hr0z)
      · exact hs0_pos.ne' (Complex.ofReal_eq_zero.mp hs0z)
    · exact hη_ne hη0
  refine ⟨hG_comp, ha_cont, hat_ne, hspan, hslater, ⟨w₁, w₂, hw_ne, hw₁_opt, hw₂_opt⟩, ?_⟩
  intro μ_star ν_star hdual
  have hkkt := (exists_primal_dual_optimal_and_strong_duality a_t hG_comp ha_cont hslater).2.2
  have hker : effectiveCovariance a G μ_star ν_star *ᵥ (w₁ - w₂) = 0 := by
    rw [mulVec_sub, (hkkt w₁ μ_star ν_star hw₁_opt hdual).2.2,
      (hkkt w₂ μ_star ν_star hw₂_opt hdual).2.2, sub_self]
  have hsub_ne : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hw_ne
  refine ⟨fun hpd ↦ ?_, fun hunit ↦ ?_⟩
  · have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hsub_ne
    rw [hker, dotProduct_zero] at hpos; exact lt_irrefl (0 : ℂ) hpos
  · have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hm := congrArg ((effectiveCovariance a G μ_star ν_star)⁻¹ *ᵥ ·) hker
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_zero] at hm
    exact hsub_ne hm

end Papers.arxiv_2607_10764
