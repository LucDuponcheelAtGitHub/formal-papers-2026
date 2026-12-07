module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Semenov, Alexander Fradkov, "A
   Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order
   Interactions", arXiv:2607.00091, https://arxiv.org/abs/2607.00091. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00091.Basic

import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2607_00091.SingularAndErgodic

/-!
# Block Nonsticking Assembly and Affine IPE Deduction

This module formalizes Appendix D (`app:proof_main_theorem_2`,
`main_34_.tex`, lines 598–709):

1. **Deduction of affine IPE from hyperplane nonsticking** (`affine_ipe_of_nonsticking`): for any
   bounded trajectory $z : \mathbb{R} \to \mathbb{R}^n$ whose outer-product regressor entries,
   hyperplane-neighborhood indicators, and squared affine projections are interval-integrable on
   $[0, T]$ for all $T \ge 0$, if the asymptotic upper visit frequency to every unit-normal
   hyperplane neighborhood $\{y \in \mathbb{R}^n : |a \cdot y + b| < \varepsilon\}$ vanishes as
   $\varepsilon \downarrow 0$, then $z$ is affinely integrally exciting
   (`IsAffinelyIntegrallyExciting`).
2. **Nonsticking assembly from unit-block sojourn bounds** (`nonsticking_of_block_sojourn_bound`):
   for a conservative polynomial ODE system `sys` and initial point $x \in K$ satisfying the
   Step 0 ergodic decay of asymptotic time spent in $W_\delta = \{y \in K : |Q(y)| < \delta\}$, if
   for every unit-normal hyperplane $H(a, b)$ and every $\delta > 0$ there is an entry-count
   bound $M_{\mathrm{entry}} \in \mathbb{N}$ such that for every $T_* > 0$ and all sufficiently
   small $\varepsilon > 0$ the unit-block sojourn time in $U_\varepsilon(H)$ on $[j, j + 1]$ is
   bounded by the unit-block sojourn time in $W_\delta$ plus $M_{\mathrm{entry}} T_*$, then the
   asymptotic upper visit frequency to $U_\varepsilon(H)$ vanishes as $\varepsilon \downarrow 0$.

## Main declarations

- `Papers.arxiv_2607_00091.affine_ipe_of_nonsticking`: deduction of affine IPE (`eq:main_ipe_2`)
  from hyperplane nonsticking (`eq:main_nonsticking_2`).
- `Papers.arxiv_2607_00091.nonsticking_of_block_sojourn_bound`: unit-block partition and
  good/bad-block assembly (`thm:main_nonsticking_2`, Steps 1–7).

## Source correspondence

Corresponds to `main_34_.tex`:

- Appendix D, Steps 1–7: `nonsticking_of_block_sojourn_bound`.
- Appendix D, final paragraph deducing Eq. (2) and
  Corollary 5 (Eq. (6)) from Theorem 4 (Eq. (5)): `affine_ipe_of_nonsticking`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2607_00091

section AffineIPEDeduction

variable {n : ℕ}

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_const
  | insert i s hi ih =>
    have hstep : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hstep]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert i s hi ih =>
    have hstep : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hstep, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isCompact_augUnitSphere (n : ℕ) :
    IsCompact {p : (Fin n → ℝ) × ℝ | (∑ i : Fin n, p.1 i ^ 2) + p.2 ^ 2 = 1} := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have hcont :
        Continuous (fun p : (Fin n → ℝ) × ℝ ↦ (∑ i : Fin n, p.1 i ^ 2) + p.2 ^ 2) :=
      (continuous_finset_sum' Finset.univ _ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).pow 2).add (continuous_snd.pow 2)
    exact isClosed_singleton.preimage hcont
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, fun p hp ↦ ?_⟩
    rw [mem_ofPred_eq] at hp
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, p.1 i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg (p.1 i)
    have hp2_sq : p.2 ^ 2 ≤ 1 := by linarith
    have hp2_norm : ‖p.2‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      nlinarith [abs_mul_abs_self p.2]
    have hp1_norm : ‖p.1‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hi_le : p.1 i ^ 2 ≤ ∑ j : Fin n, p.1 j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (p.1 j)) (Finset.mem_univ i)
      have hi_sq : p.1 i ^ 2 ≤ 1 := by linarith [sq_nonneg p.2]
      rw [Real.norm_eq_abs]
      nlinarith [abs_mul_abs_self (p.1 i)]
    rw [Prod.norm_def]
    exact max_le hp1_norm hp2_norm

private lemma abs_dotProduct_add_sub_le {n : ℕ} (a a' : Fin n → ℝ) (b b' : ℝ)
    {y : Fin n → ℝ} {R : ℝ} (hy : ‖y‖ ≤ R) :
    |(dotProduct a y + b) - (dotProduct a' y + b')| ≤
      (∑ i : Fin n, |a i - a' i| * R) + |b - b'| := by
  have hdiff :
      (dotProduct a y + b) - (dotProduct a' y + b') =
        (∑ i : Fin n, (a i - a' i) * y i) + (b - b') := by
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  have hyi : |y i| ≤ R := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm y i).trans hy
  exact mul_le_mul_of_nonneg_left hyi (abs_nonneg _)

private lemma liminf_ge_of_eventually_ge {f : ℝ → ℝ} {c M : ℝ}
    (hc : ∀ᶠ T : ℝ in atTop, c ≤ f T) (hM : ∀ᶠ T : ℝ in atTop, f T ≤ M) :
    c ≤ Filter.liminf f atTop := by
  rw [Filter.liminf_eq]
  refine le_csSup ⟨M, fun a ha ↦ ?_⟩ hc
  obtain ⟨T, hTa, hTM⟩ := (ha.and hM).exists
  exact hTa.trans hTM

private lemma liminf_sq_avg_ge_of_nonsticking (z : ℝ → Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ t : ℝ, ‖z t‖ ≤ R)
    (hint_ind : ∀ (a : Fin n → ℝ) (b ε T : ℝ), 0 ≤ T →
      IntervalIntegrable
        (fun t ↦ {y : Fin n → ℝ | |dotProduct a y + b| < ε}.indicator (fun _ ↦ (1 : ℝ)) (z t))
        volume 0 T)
    (hint_sq : ∀ (a : Fin n → ℝ) (b T : ℝ), 0 ≤ T →
      IntervalIntegrable (fun t ↦ (dotProduct a (z t) + b) ^ 2) volume 0 T)
    (hnonstick : ∀ (a : Fin n → ℝ) (b : ℝ), (∑ i : Fin n, a i ^ 2) = 1 →
      Tendsto (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        {y : Fin n → ℝ | |dotProduct a y + b| < ε}.indicator (fun _ ↦ (1 : ℝ)) (z t)) atTop)
        (𝓝[>] 0) (𝓝 0))
    {a : ℕ → Fin n → ℝ} {b : ℕ → ℝ} {a_hat : Fin n → ℝ} {b_hat : ℝ}
    (hsphere : (∑ i : Fin n, a_hat i ^ 2) + b_hat ^ 2 = 1)
    (ha_lim : Tendsto a atTop (𝓝 a_hat)) (hb_lim : Tendsto b atTop (𝓝 b_hat)) :
    ∃ α > 0, ∀ᶠ k : ℕ in atTop,
      α ≤ Filter.liminf (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        (dotProduct (a k) (z t) + b k) ^ 2) atTop := by
  have herr_lim :
      Tendsto (fun k : ℕ ↦ (∑ i : Fin n, |a k i - a_hat i| * R) + |b k - b_hat|) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ i : Fin n, |a k i - a_hat i| * R) atTop (𝓝 0) := by
      have h0 : (∑ _i : Fin n, (0 : ℝ)) = 0 := Finset.sum_const_zero
      rw [← h0]
      refine tendsto_finset_sum' Finset.univ _ _ fun i _ ↦ ?_
      have hi : Tendsto (fun k : ℕ ↦ |a k i - a_hat i|) atTop (𝓝 0) := by
        simpa only [Real.norm_eq_abs, sub_self, abs_zero] using
          ((tendsto_pi_nhds.mp ha_lim i).sub_const (a_hat i)).norm
      simpa only [zero_mul] using hi.mul_const R
    have hb0 : Tendsto (fun k : ℕ ↦ |b k - b_hat|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, sub_self, abs_zero] using (hb_lim.sub_const b_hat).norm
    simpa only [add_zero] using hsum_lim.add hb0
  by_cases ha0 : a_hat = 0
  · refine ⟨1 / 4, by positivity, ?_⟩
    have hb_sq : b_hat ^ 2 = 1 := by
      simpa [ha0] using hsphere
    have hb_abs : |b_hat| = 1 := by
      nlinarith [abs_mul_abs_self b_hat, abs_nonneg b_hat]
    have hev_err :
        ∀ᶠ k : ℕ in atTop, (∑ i : Fin n, |a k i - a_hat i| * R) + |b k - b_hat| ≤ 1 / 2 := by
      have hmem := Metric.tendsto_nhds.mp herr_lim (1 / 2) (by positivity)
      filter_upwards [hmem] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) hR) (abs_nonneg _))] at hk
      exact hk.le
    filter_upwards [hev_err] with k hk
    have hpt : ∀ t : ℝ, (1 / 4 : ℝ) ≤ (dotProduct (a k) (z t) + b k) ^ 2 := by
      intro t
      have hdiff := (abs_dotProduct_add_sub_le (a k) a_hat (b k) b_hat (hz t)).trans hk
      simp only [ha0, zero_dotProduct, zero_add] at hdiff
      have htri : |b_hat| - |dotProduct (a k) (z t) + b k| ≤
          |(dotProduct (a k) (z t) + b k) - b_hat| := by
        simpa only [abs_sub_comm] using abs_sub_abs_le_abs_sub b_hat (dotProduct (a k) (z t) + b k)
      have habs_ge : (1 / 2 : ℝ) ≤ |dotProduct (a k) (z t) + b k| := by linarith
      nlinarith [abs_mul_abs_self (dotProduct (a k) (z t) + b k)]
    let M : ℝ := ((∑ i : Fin n, |a k i| * R) + |b k|) ^ 2
    refine liminf_ge_of_eventually_ge (M := M) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hint_ge :
          (∫ _t in (0 : ℝ)..T, (1 / 4 : ℝ)) ≤
            ∫ t in (0 : ℝ)..T, (dotProduct (a k) (z t) + b k) ^ 2 :=
        intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
          (hint_sq (a k) (b k) T hT.le) fun t _ ↦ hpt t
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_ge
      calc
        (1 / 4 : ℝ) = T⁻¹ * (T * (1 / 4)) := by field_simp [hT.ne']
        _ ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, (dotProduct (a k) (z t) + b k) ^ 2 := by gcongr
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hpt_le : ∀ t : ℝ, (dotProduct (a k) (z t) + b k) ^ 2 ≤ M := by
        intro t
        have hdiff := abs_dotProduct_add_sub_le (a k) 0 (b k) 0 (hz t)
        simp only [zero_dotProduct, Pi.zero_apply, sub_zero, add_zero] at hdiff
        have hnonneg_rhs : 0 ≤ (∑ i : Fin n, |a k i| * R) + |b k| :=
          add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) hR) (abs_nonneg _)
        dsimp only [M]
        nlinarith [abs_mul_abs_self (dotProduct (a k) (z t) + b k),
          abs_nonneg (dotProduct (a k) (z t) + b k)]
      have hint_le :
          (∫ t in (0 : ℝ)..T, (dotProduct (a k) (z t) + b k) ^ 2) ≤ ∫ _t in (0 : ℝ)..T, M :=
        intervalIntegral.integral_mono_on hT.le (hint_sq (a k) (b k) T hT.le)
          intervalIntegrable_const fun t _ ↦ hpt_le t
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
      calc
        T⁻¹ * ∫ t in (0 : ℝ)..T, (dotProduct (a k) (z t) + b k) ^ 2
          ≤ T⁻¹ * (T * M) := by gcongr
        _ = M := by field_simp [hT.ne']
  · have hsum_pos : 0 < ∑ i : Fin n, a_hat i ^ 2 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha0
      have hi₀_pos : 0 < a_hat i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      exact hi₀_pos.trans_le
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a_hat j)) (Finset.mem_univ i₀))
    let c : ℝ := Real.sqrt (∑ i : Fin n, a_hat i ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hsum_pos
    have hc_sq : c ^ 2 = ∑ i : Fin n, a_hat i ^ 2 := Real.sq_sqrt hsum_pos.le
    let a₀ : Fin n → ℝ := fun i ↦ c⁻¹ * a_hat i
    let b₀ : ℝ := c⁻¹ * b_hat
    have ha₀_unit : (∑ i : Fin n, a₀ i ^ 2) = 1 := by
      calc
        (∑ i : Fin n, (c⁻¹ * a_hat i) ^ 2)
            = c⁻¹ ^ 2 * ∑ i : Fin n, a_hat i ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = c⁻¹ ^ 2 * c ^ 2 := by rw [hc_sq]
        _ = 1 := by field_simp [hc_pos.ne']
    have hscale : ∀ y : Fin n → ℝ, dotProduct a_hat y + b_hat = c * (dotProduct a₀ y + b₀) := by
      intro y
      simp only [a₀, b₀, dotProduct, Finset.mul_sum, mul_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hc_pos.ne']
      · field_simp [hc_pos.ne']
    obtain ⟨η, hη_pos, hη⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hnonstick a₀ b₀ ha₀_unit) (1 / 2) (by positivity)
    have hhalf_pos : 0 < η / 2 := half_pos hη_pos
    let ind : ℝ → ℝ := fun t ↦
      {y : Fin n → ℝ | |dotProduct a₀ y + b₀| < η / 2}.indicator (fun _ ↦ (1 : ℝ)) (z t)
    have hlimsup_lt : Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ind t) atTop < 1 / 2 := by
      have hdist := hη (mem_Ioi.mpr hhalf_pos) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
        exact half_lt_self hη_pos)
      have hnonneg :
          0 ≤ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ind t) atTop := by
        refine le_csInf
          ⟨1, eventually_map.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)⟩ ?_
        · have hle :
              (∫ t in (0 : ℝ)..T, ind t) ≤ ∫ _t in (0 : ℝ)..T, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hT.le (hint_ind a₀ b₀ (η / 2) T hT.le)
              intervalIntegrable_const fun _ _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
          calc
            T⁻¹ * ∫ t in (0 : ℝ)..T, ind t ≤ T⁻¹ * T := by gcongr
            _ = 1 := inv_mul_cancel₀ hT.ne'
        · rintro b' hb'
          obtain ⟨T, hT1, hTb⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_map.mp hb')).exists
          have hnonneg_int : 0 ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, ind t :=
            mul_nonneg (inv_nonneg.mpr hT1.le)
              (intervalIntegral.integral_nonneg hT1.le fun _ _ ↦
                indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          exact hnonneg_int.trans hTb
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
      exact hdist
    have hbdd_ind :
        IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ind t) :=
      ⟨1, eventually_map.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
        have hle :
            (∫ t in (0 : ℝ)..T, ind t) ≤ ∫ _t in (0 : ℝ)..T, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hT.le (hint_ind a₀ b₀ (η / 2) T hT.le)
            intervalIntegrable_const fun _ _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
        calc
          T⁻¹ * ∫ t in (0 : ℝ)..T, ind t ≤ T⁻¹ * T := by gcongr
          _ = 1 := inv_mul_cancel₀ hT.ne')⟩
    have hev_ind :
        ∀ᶠ T : ℝ in atTop, T⁻¹ * ∫ t in (0 : ℝ)..T, ind t < 1 / 2 :=
      Filter.eventually_lt_of_limsup_lt hlimsup_lt hbdd_ind
    let δ₀ : ℝ := c * (η / 2) / 2
    have hδ₀_pos : 0 < δ₀ := by positivity
    refine ⟨δ₀ ^ 2 / 2, by positivity, ?_⟩
    have hev_err :
        ∀ᶠ k : ℕ in atTop, (∑ i : Fin n, |a k i - a_hat i| * R) + |b k - b_hat| ≤ δ₀ := by
      have hmem := Metric.tendsto_nhds.mp herr_lim δ₀ hδ₀_pos
      filter_upwards [hmem] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) hR) (abs_nonneg _))] at hk
      exact hk.le
    filter_upwards [hev_err] with k hk
    have hpt : ∀ t : ℝ, δ₀ ^ 2 * (1 - ind t) ≤ (dotProduct (a k) (z t) + b k) ^ 2 := by
      intro t
      by_cases hmem : |dotProduct a₀ (z t) + b₀| < η / 2
      · have hind1 : ind t = 1 := indicator_of_mem hmem _
        rw [hind1, sub_self, mul_zero]
        exact sq_nonneg _
      · have hind0 : ind t = 0 := indicator_of_notMem hmem _
        rw [hind0, sub_zero, mul_one]
        have hge_eta : η / 2 ≤ |dotProduct a₀ (z t) + b₀| := not_lt.mp hmem
        have hhat_ge : 2 * δ₀ ≤ |dotProduct a_hat (z t) + b_hat| := by
          rw [hscale (z t), abs_mul, abs_of_pos hc_pos]
          dsimp only [δ₀]
          nlinarith
        have hdiff := (abs_dotProduct_add_sub_le (a k) a_hat (b k) b_hat (hz t)).trans hk
        have htri : |dotProduct a_hat (z t) + b_hat| - |dotProduct (a k) (z t) + b k| ≤
            |(dotProduct (a k) (z t) + b k) - (dotProduct a_hat (z t) + b_hat)| := by
          simpa only [abs_sub_comm] using
            abs_sub_abs_le_abs_sub (dotProduct a_hat (z t) + b_hat) (dotProduct (a k) (z t) + b k)
        have habs_ge : δ₀ ≤ |dotProduct (a k) (z t) + b k| := by linarith
        nlinarith [abs_mul_abs_self (dotProduct (a k) (z t) + b k)]
    let M : ℝ := ((∑ i : Fin n, |a k i| * R) + |b k|) ^ 2
    refine liminf_ge_of_eventually_ge (M := M) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hev_ind] with T hT hT_ind
      have hint_ge :
          (∫ t in (0 : ℝ)..T, δ₀ ^ 2 * (1 - ind t)) ≤
            ∫ t in (0 : ℝ)..T, (dotProduct (a k) (z t) + b k) ^ 2 :=
        intervalIntegral.integral_mono_on hT.le
          ((intervalIntegrable_const.sub (hint_ind a₀ b₀ (η / 2) T hT.le)).const_mul (δ₀ ^ 2))
          (hint_sq (a k) (b k) T hT.le) fun t _ ↦ hpt t
      have hleft_eq :
          T⁻¹ * ∫ t in (0 : ℝ)..T, δ₀ ^ 2 * (1 - ind t) =
            δ₀ ^ 2 * (1 - T⁻¹ * ∫ t in (0 : ℝ)..T, ind t) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub intervalIntegrable_const (hint_ind a₀ b₀ (η / 2) T hT.le),
          intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
          ← mul_assoc, mul_comm T⁻¹, mul_assoc, mul_sub, inv_mul_cancel₀ hT.ne']
      calc
        δ₀ ^ 2 / 2 = δ₀ ^ 2 * (1 - 1 / 2) := by ring
        _ ≤ δ₀ ^ 2 * (1 - T⁻¹ * ∫ t in (0 : ℝ)..T, ind t) := by gcongr
        _ = T⁻¹ * ∫ t in (0 : ℝ)..T, δ₀ ^ 2 * (1 - ind t) := hleft_eq.symm
        _ ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, (dotProduct (a k) (z t) + b k) ^ 2 := by gcongr
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hpt_le : ∀ t : ℝ, (dotProduct (a k) (z t) + b k) ^ 2 ≤ M := by
        intro t
        have hdiff := abs_dotProduct_add_sub_le (a k) 0 (b k) 0 (hz t)
        simp only [zero_dotProduct, Pi.zero_apply, sub_zero, add_zero] at hdiff
        have hnonneg_rhs : 0 ≤ (∑ i : Fin n, |a k i| * R) + |b k| :=
          add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) hR) (abs_nonneg _)
        dsimp only [M]
        nlinarith [abs_mul_abs_self (dotProduct (a k) (z t) + b k),
          abs_nonneg (dotProduct (a k) (z t) + b k)]
      have hint_le :
          (∫ t in (0 : ℝ)..T, (dotProduct (a k) (z t) + b k) ^ 2) ≤ ∫ _t in (0 : ℝ)..T, M :=
        intervalIntegral.integral_mono_on hT.le (hint_sq (a k) (b k) T hT.le)
          intervalIntegrable_const fun t _ ↦ hpt_le t
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
      calc
        T⁻¹ * ∫ t in (0 : ℝ)..T, (dotProduct (a k) (z t) + b k) ^ 2
          ≤ T⁻¹ * (T * M) := by gcongr
        _ = M := by field_simp [hT.ne']

/-- **Deduction of affine integral persistent excitation from hyperplane nonsticking**
(`app:proof_main_theorem_2`, lines 704–709): if $z : \mathbb{R} \to \mathbb{R}^n$ is bounded,
satisfies the natural interval-integrability hypotheses, and spends an asymptotically vanishing
fraction of time in the $\varepsilon$-neighborhood of every unit-normal affine hyperplane as
$\varepsilon \downarrow 0$, then $z$ is affinely integrally exciting
(`IsAffinelyIntegrallyExciting`). -/
theorem affine_ipe_of_nonsticking (z : ℝ → Fin n → ℝ)
    (hbdd : ∃ R : ℝ, ∀ t : ℝ, ‖z t‖ ≤ R)
    (hint_outer : ∀ (i j : Fin (n + 1)) (T : ℝ), 0 ≤ T →
      IntervalIntegrable (fun t ↦ regressorOuterProd z t i j) volume 0 T)
    (hint_ind : ∀ (a : Fin n → ℝ) (b ε T : ℝ), 0 ≤ T →
      IntervalIntegrable
        (fun t ↦ {y : Fin n → ℝ | |dotProduct a y + b| < ε}.indicator (fun _ ↦ (1 : ℝ)) (z t))
        volume 0 T)
    (hint_sq : ∀ (a : Fin n → ℝ) (b T : ℝ), 0 ≤ T →
      IntervalIntegrable (fun t ↦ (dotProduct a (z t) + b) ^ 2) volume 0 T)
    (hnonstick : ∀ (a : Fin n → ℝ) (b : ℝ), (∑ i : Fin n, a i ^ 2) = 1 →
      Tendsto (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        {y : Fin n → ℝ | |dotProduct a y + b| < ε}.indicator (fun _ ↦ (1 : ℝ)) (z t)) atTop)
        (𝓝[>] 0) (𝓝 0)) :
    IsAffinelyIntegrallyExciting z := by
  rw [scalar_ipe_equivalence z hint_outer]
  by_contra hnot
  rw [isScalarAffinelyIntegrallyExciting_def] at hnot
  push Not at hnot
  obtain ⟨R₀, hR₀⟩ := hbdd
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hz : ∀ t : ℝ, ‖z t‖ ≤ R := fun t ↦ (hR₀ t).trans (le_max_left R₀ 0)
  have hseq : ∀ k : ℕ, ∃ p : (Fin n → ℝ) × ℝ,
      ((∑ i : Fin n, p.1 i ^ 2) + p.2 ^ 2 = 1) ∧
      Filter.liminf (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        (dotProduct p.1 (z t) + p.2) ^ 2) atTop ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨a, b, hab, hle⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨(a, b), hab, hle⟩
  choose p hp_sphere hp_liminf using hseq
  obtain ⟨p_hat, hp_hat_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_augUnitSphere n).tendsto_subseq hp_sphere
  have ha_lim : Tendsto (fun m : ℕ ↦ (p (φ m)).1) atTop (𝓝 p_hat.1) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hb_lim : Tendsto (fun m : ℕ ↦ (p (φ m)).2) atTop (𝓝 p_hat.2) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  obtain ⟨α, hα, hev_ge⟩ :=
    liminf_sq_avg_ge_of_nonsticking z hR hz hint_ind hint_sq hnonstick hp_hat_mem ha_lim hb_lim
  have hinv_lim : Tendsto (fun m : ℕ ↦ 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hev_lt : ∀ᶠ m : ℕ in atTop, 1 / ((φ m : ℝ) + 1) < α := by
    have hmem := Metric.tendsto_nhds.mp hinv_lim α hα
    filter_upwards [hmem] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm
    exact hm
  obtain ⟨m, hm_ge, hm_lt⟩ := (hev_ge.and hev_lt).exists
  exact not_lt_of_ge (hm_ge.trans (hp_liminf (φ m))) hm_lt

end AffineIPEDeduction

section BlockNonstickingAssembly

variable {n : ℕ}

private noncomputable def nbhdTimeAvg (sys : ConservativePolyODESystem n)
    (a : Fin n → ℝ) (b ε T : ℝ) (x : Fin n → ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T,
    (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)

private lemma measurableSet_hyperplaneNbhd (sys : ConservativePolyODESystem n)
    (a : Fin n → ℝ) (b ε : ℝ) :
    MeasurableSet (hyperplaneNbhd sys.domain a b ε) := by
  have hdot : Continuous (fun y : Fin n → ℝ ↦ dotProduct a y) :=
    continuous_finset_sum' Finset.univ _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hcont : Continuous (fun y : Fin n → ℝ ↦ |dotProduct a y + b|) :=
    (hdot.add continuous_const).abs
  exact sys.isCompact_domain.measurableSet.inter (isOpen_lt hcont continuous_const).measurableSet

private lemma intervalIntegrable_hyperplaneNbhd_flow (sys : ConservativePolyODESystem n)
    (a : Fin n → ℝ) (b ε t₁ t₂ : ℝ) (x : Fin n → ℝ) :
    IntervalIntegrable
      (fun t ↦ (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x))
      volume t₁ t₂ := by
  have hg_sm :
      StronglyMeasurable
        ((hyperplaneNbhd sys.domain a b ε).indicator (fun _ : Fin n → ℝ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator (measurableSet_hyperplaneNbhd sys a b ε)
  have hg_comp :
      Measurable
        (fun t : ℝ ↦
          (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)) :=
    hg_sm.measurable.comp
      (sys.continuous_flow.measurable.comp (measurable_id.prodMk measurable_const))
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
    hg_comp.aestronglyMeasurable ?_
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only
  rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  exact indicator_le_self' (fun _ _ ↦ zero_le_one) _

private lemma continuous_mvPolynomial_eval (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have hsum : (fun y : Fin n → ℝ ↦ MvPolynomial.eval y (p + q)) =
        fun y : Fin n → ℝ ↦ MvPolynomial.eval y p + MvPolynomial.eval y q :=
      funext fun y ↦ map_add _ p q
    rw [hsum]
    exact hp.add hq
  | mul_X p i hp =>
    have hprod : (fun y : Fin n → ℝ ↦ MvPolynomial.eval y (p * MvPolynomial.X i)) =
        fun y : Fin n → ℝ ↦ MvPolynomial.eval y p * y i :=
      funext fun y ↦ by rw [map_mul, MvPolynomial.eval_X]
    rw [hprod]
    exact hp.mul (continuous_apply i)

private lemma measurableSet_singularSublevel' (sys : ConservativePolyODESystem n) (δ : ℝ) :
    MeasurableSet (singularSublevel sys.polyField sys.domain δ) := by
  obtain ⟨Qpoly, hQ⟩ := observabilityDet_eq_mvPolynomial_eval sys
  have hcont : Continuous (fun y : Fin n → ℝ ↦ |observabilityDet sys.polyField y|) := by
    have heq : observabilityDet sys.polyField = fun y ↦ MvPolynomial.eval y Qpoly :=
      funext fun y ↦ (hQ y).symm
    rw [heq]
    exact (continuous_mvPolynomial_eval Qpoly).abs
  exact sys.isCompact_domain.measurableSet.inter (isOpen_lt hcont continuous_const).measurableSet

private lemma intervalIntegrable_singularSublevel_flow (sys : ConservativePolyODESystem n)
    (δ t₁ t₂ : ℝ) (x : Fin n → ℝ) :
    IntervalIntegrable
      (fun t ↦
        (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x))
      volume t₁ t₂ := by
  have hg_sm :
      StronglyMeasurable
        ((singularSublevel sys.polyField sys.domain δ).indicator (fun _ : Fin n → ℝ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator (measurableSet_singularSublevel' sys δ)
  have hg_comp :
      Measurable
        (fun t : ℝ ↦
          (singularSublevel sys.polyField sys.domain δ).indicator
            (fun _ ↦ (1 : ℝ)) (sys.flow t x)) :=
    hg_sm.measurable.comp
      (sys.continuous_flow.measurable.comp (measurable_id.prodMk measurable_const))
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
    hg_comp.aestronglyMeasurable ?_
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only
  rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  exact indicator_le_self' (fun _ _ ↦ zero_le_one) _

private lemma nbhdTimeAvg_nonneg (sys : ConservativePolyODESystem n)
    (a : Fin n → ℝ) (b ε : ℝ) {T : ℝ} (hT : 0 ≤ T) (x : Fin n → ℝ) :
    0 ≤ nbhdTimeAvg sys a b ε T x := by
  rw [nbhdTimeAvg]
  exact mul_nonneg (inv_nonneg.mpr hT)
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)

private lemma nbhdTimeAvg_le_one (sys : ConservativePolyODESystem n)
    (a : Fin n → ℝ) (b ε : ℝ) {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) :
    nbhdTimeAvg sys a b ε T x ≤ 1 := by
  rw [nbhdTimeAvg]
  have hint :
      (∫ t in (0 : ℝ)..T,
        (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)) ≤
      ∫ _t in (0 : ℝ)..T, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hT.le
      (intervalIntegrable_hyperplaneNbhd_flow sys a b ε 0 T x)
      intervalIntegrable_const
      fun _ _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hint
  calc
    T⁻¹ * ∫ t in (0 : ℝ)..T,
        (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)
      ≤ T⁻¹ * T := by gcongr
    _ = 1 := inv_mul_cancel₀ hT.ne'

private lemma abs_nbhdTimeAvg_sub_floor_le (sys : ConservativePolyODESystem n)
    (a : Fin n → ℝ) (b ε : ℝ) {T : ℝ} (hT : 1 ≤ T) (x : Fin n → ℝ) :
    |nbhdTimeAvg sys a b ε T x - nbhdTimeAvg sys a b ε (⌊T⌋₊ : ℝ) x| ≤ 2 / T := by
  set N : ℝ := (⌊T⌋₊ : ℝ)
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.floor_pos.mpr hT)
  have hNT : N ≤ T := Nat.floor_le hT_pos.le
  have hTN1 : T - N ≤ 1 := by linarith [Nat.lt_floor_add_one T]
  let g : ℝ → ℝ := fun t ↦
    (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)
  have hsplit : (∫ t in (0 : ℝ)..T, g t) = (∫ t in (0 : ℝ)..N, g t) + ∫ t in N..T, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_hyperplaneNbhd_flow sys a b ε 0 N x)
      (intervalIntegrable_hyperplaneNbhd_flow sys a b ε N T x)).symm
  have hrem : |∫ t in N..T, g t| ≤ 1 := by
    have hnonneg : 0 ≤ ∫ t in N..T, g t :=
      intervalIntegral.integral_nonneg hNT fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hle : (∫ t in N..T, g t) ≤ ∫ _t in N..T, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hNT
        (intervalIntegrable_hyperplaneNbhd_flow sys a b ε N T x)
        intervalIntegrable_const
        fun _ _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    rw [abs_of_nonneg hnonneg]
    exact hle.trans hTN1
  have hmain_nonneg : 0 ≤ ∫ t in (0 : ℝ)..N, g t :=
    intervalIntegral.integral_nonneg hN_pos.le fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hmain_le : (∫ t in (0 : ℝ)..N, g t) ≤ N := by
    have hle : (∫ t in (0 : ℝ)..N, g t) ≤ ∫ _t in (0 : ℝ)..N, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hN_pos.le
        (intervalIntegrable_hyperplaneNbhd_flow sys a b ε 0 N x)
        intervalIntegrable_const
        fun _ _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
    exact hle
  have hdiff_eq : nbhdTimeAvg sys a b ε T x - nbhdTimeAvg sys a b ε N x =
      (T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, g t) + T⁻¹ * (∫ t in N..T, g t) := by
    simp only [nbhdTimeAvg, g]
    rw [hsplit]
    ring
  rw [hdiff_eq]
  have hterm1 : |(T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, g t)| ≤ 1 / T := by
    rw [abs_mul, abs_of_nonneg hmain_nonneg]
    have hinv_diff : |T⁻¹ - N⁻¹| = (T - N) / (T * N) := by
      have hle_inv : T⁻¹ ≤ N⁻¹ := inv_anti₀ hN_pos hNT
      rw [abs_of_nonpos (sub_nonpos.mpr hle_inv)]
      field_simp [hT_pos.ne', hN_pos.ne']
      ring
    rw [hinv_diff]
    calc
      (T - N) / (T * N) * (∫ t in (0 : ℝ)..N, g t)
        ≤ 1 / (T * N) * N := by gcongr
      _ = 1 / T := by field_simp [hT_pos.ne', hN_pos.ne']
  have hterm2 : |T⁻¹ * (∫ t in N..T, g t)| ≤ 1 / T := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le), inv_eq_one_div]
    calc
      1 / T * |∫ t in N..T, g t| ≤ 1 / T * 1 := by gcongr
      _ = 1 / T := mul_one _
  calc
    |(T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, g t) + T⁻¹ * (∫ t in N..T, g t)|
      ≤ |(T⁻¹ - N⁻¹) * (∫ t in (0 : ℝ)..N, g t)| + |T⁻¹ * (∫ t in N..T, g t)| := abs_add_le _ _
    _ ≤ 1 / T + 1 / T := add_le_add hterm1 hterm2
    _ = 2 / T := by ring

private lemma integral_zero_nat_eq_sum_blocks (g : ℝ → ℝ)
    (hg : ∀ j : ℕ, IntervalIntegrable g volume (j : ℝ) ((j + 1 : ℕ) : ℝ)) (m : ℕ) :
    (∫ t in (0 : ℝ)..(m : ℝ), g t) =
      ∑ j ∈ Finset.range m, ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), g t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h0m : IntervalIntegrable g volume (0 : ℝ) (m : ℝ) := by
      clear ih
      induction m with
      | zero => simp
      | succ k ihk => exact ihk.trans (hg k)
    exact (intervalIntegral.integral_add_adjacent_intervals h0m (hg m)).symm

private lemma nbhd_nat_avg_lt_three_eighths {γ : ℝ} (hγ : 0 < γ) {m : ℕ} (hm : 1 ≤ m)
    {v w : ℕ → ℝ}
    (hv_nonneg : ∀ j ∈ Finset.range m, 0 ≤ v j)
    (hw_le_one : ∀ j ∈ Finset.range m, w j ≤ 1)
    (hv_avg : (∑ j ∈ Finset.range m, v j) / (m : ℝ) < γ ^ 2 / 64)
    (hgood : ∀ j ∈ Finset.range m, v j < γ / 8 → w j ≤ γ / 4) :
    (∑ j ∈ Finset.range m, w j) / (m : ℝ) < 3 * γ / 8 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let B : Finset ℕ := (Finset.range m).filter (fun j ↦ γ / 8 ≤ v j)
  let G : Finset ℕ := (Finset.range m).filter (fun j ↦ ¬ (γ / 8 ≤ v j))
  have hB_sum : (B.card : ℝ) * (γ / 8) ≤ ∑ j ∈ B, v j := by
    have hnsmul : B.card • (γ / 8) ≤ ∑ j ∈ B, v j :=
      Finset.card_nsmul_le_sum B v (γ / 8) fun j hj ↦ (Finset.mem_filter.mp hj).2
    simpa only [nsmul_eq_mul] using hnsmul
  have hB_le_all : (∑ j ∈ B, v j) ≤ ∑ j ∈ Finset.range m, v j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ ↦ hv_nonneg j hj
  have hv_sum_lt : (∑ j ∈ Finset.range m, v j) < (m : ℝ) * (γ ^ 2 / 64) := by
    have := (div_lt_iff₀ hm_pos).mp hv_avg
    linarith
  have hB_card_lt : (B.card : ℝ) < (m : ℝ) * (γ / 8) := by
    have hprod_lt : (B.card : ℝ) * (γ / 8) < ((m : ℝ) * (γ / 8)) * (γ / 8) := by
      calc
        (B.card : ℝ) * (γ / 8) ≤ ∑ j ∈ B, v j := hB_sum
        _ ≤ ∑ j ∈ Finset.range m, v j := hB_le_all
        _ < (m : ℝ) * (γ ^ 2 / 64) := hv_sum_lt
        _ = ((m : ℝ) * (γ / 8)) * (γ / 8) := by ring
    exact lt_of_mul_lt_mul_right hprod_lt (by positivity)
  have hsplit : (∑ j ∈ Finset.range m, w j) = (∑ j ∈ B, w j) + ∑ j ∈ G, w j :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun j ↦ γ / 8 ≤ v j) w).symm
  have hB_w : (∑ j ∈ B, w j) ≤ (B.card : ℝ) := by
    calc
      (∑ j ∈ B, w j) ≤ ∑ _j ∈ B, (1 : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ hw_le_one j (Finset.filter_subset _ _ hj)
      _ = (B.card : ℝ) := by simp
  have hG_w : (∑ j ∈ G, w j) ≤ (m : ℝ) * (γ / 4) := by
    have hG_le : (∑ j ∈ G, w j) ≤ (G.card : ℝ) * (γ / 4) := by
      have hnsmul : ∑ j ∈ G, w j ≤ G.card • (γ / 4) :=
        Finset.sum_le_card_nsmul G w (γ / 4) fun j hj ↦ by
          obtain ⟨hj_mem, hj_not⟩ := Finset.mem_filter.mp hj
          exact hgood j hj_mem (not_le.mp hj_not)
      simpa only [nsmul_eq_mul] using hnsmul
    have hG_card : (G.card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    exact hG_le.trans (mul_le_mul_of_nonneg_right hG_card (by positivity))
  have hw_sum_lt : (∑ j ∈ Finset.range m, w j) < (m : ℝ) * (3 * γ / 8) := by
    calc
      (∑ j ∈ Finset.range m, w j) = (∑ j ∈ B, w j) + ∑ j ∈ G, w j := hsplit
      _ ≤ (B.card : ℝ) + (m : ℝ) * (γ / 4) := add_le_add hB_w hG_w
      _ < (m : ℝ) * (γ / 8) + (m : ℝ) * (γ / 4) := add_lt_add_of_lt_of_le hB_card_lt le_rfl
      _ = (m : ℝ) * (3 * γ / 8) := by ring
  exact (div_lt_iff₀ hm_pos).mpr (by linarith)

/-- **Unit-block nonsticking assembly** (`app:proof_main_theorem_2`, Steps 1–7): for a conservative
polynomial ODE system `sys` and initial state $x \in K$ satisfying the Step 0 ergodic decay of
asymptotic time spent in $W_\delta = \{y \in K : |Q(y)| < \delta\}$, if for every unit-normal
hyperplane $H(a, b)$ and every $\delta > 0$ there is an entry-count bound $M_{\mathrm{entry}} \in
\mathbb{N}$ such that for every $T_* > 0$ and all sufficiently small $\varepsilon > 0$ the
unit-block sojourn integral in $U_\varepsilon(H)$ on $[j, j + 1]$ is bounded by the unit-block
sojourn integral in $W_\delta$ plus $M_{\mathrm{entry}} T_*$, then the asymptotic upper visit
frequency to $U_\varepsilon(H)$ vanishes as $\varepsilon \downarrow 0$. -/
theorem nonsticking_of_block_sojourn_bound (sys : ConservativePolyODESystem n)
    {x : Fin n → ℝ} (hx : x ∈ sys.domain)
    (hstep0 : ∀ η > 0, ∃ δ > 0, ∀ᶠ T : ℝ in atTop,
      T⁻¹ * ∫ t in (0 : ℝ)..T,
        (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x) <
          η)
    (hblock : ∀ (a : Fin n → ℝ) (b : ℝ), (∑ i : Fin n, a i ^ 2) = 1 →
      ∀ δ > 0, ∃ M_entry : ℕ, ∀ T_star > 0, ∃ ε_0 > 0,
        ∀ ε ∈ Ioo 0 ε_0, ∀ j : ℕ,
          (∫ t in (j : ℝ)..(j + 1 : ℝ),
            (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)) ≤
            (∫ t in (j : ℝ)..(j + 1 : ℝ),
              (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ))
                (sys.flow t x)) +
              (M_entry : ℝ) * T_star) :
    ∀ (a : Fin n → ℝ) (b : ℝ), (∑ i : Fin n, a i ^ 2) = 1 →
      Tendsto (fun ε : ℝ ↦ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)) atTop)
        (𝓝[>] 0) (𝓝 0) := by
  intro a b hab
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro γ hγ
  obtain ⟨δ, hδ, hstep0_ev⟩ := hstep0 (γ ^ 2 / 64) (by positivity)
  obtain ⟨M_entry, hM_entry⟩ := hblock a b hab δ hδ
  let T_star : ℝ := γ / (8 * ((M_entry : ℝ) + 1))
  have hT_star_pos : 0 < T_star := by positivity
  obtain ⟨ε_0, hε_0, hε_bound⟩ := hM_entry T_star hT_star_pos
  have hMT_lt : (M_entry : ℝ) * T_star < γ / 8 := by
    have hfrac : (M_entry : ℝ) / ((M_entry : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    calc
      (M_entry : ℝ) * T_star = ((M_entry : ℝ) / ((M_entry : ℝ) + 1)) * (γ / 8) := by
        dsimp only [T_star]
        field_simp
      _ < 1 * (γ / 8) := mul_lt_mul_of_pos_right hfrac (by positivity)
      _ = γ / 8 := one_mul _
  refine ⟨ε_0, hε_0, fun {ε} hε_pos hε_dist ↦ ?_⟩
  have hε_lt : ε < ε_0 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
    exact hε_dist
  let g_sub : ℝ → ℝ := fun t ↦
    (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)
  let g_nbhd : ℝ → ℝ := fun t ↦
    (hyperplaneNbhd sys.domain a b ε).indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x)
  have hg_nbhd_eq :
      g_nbhd = fun t ↦
        {y : Fin n → ℝ | |dotProduct a y + b| < ε}.indicator (fun _ ↦ (1 : ℝ)) (sys.flow t x) := by
    ext t
    dsimp only [g_nbhd]
    by_cases hlt : |dotProduct a (sys.flow t x) + b| < ε
    · have hmem : sys.flow t x ∈ hyperplaneNbhd sys.domain a b ε :=
        (mem_hyperplaneNbhd_iff _ _ _ _ _).mpr ⟨sys.mapsTo_flow t hx, hlt⟩
      rw [indicator_of_mem hmem]
      symm
      exact indicator_of_mem hlt _
    · have hnot : sys.flow t x ∉ hyperplaneNbhd sys.domain a b ε := fun hmem ↦
        hlt ((mem_hyperplaneNbhd_iff _ _ _ _ _).mp hmem).2
      rw [indicator_of_notMem hnot]
      symm
      exact indicator_of_notMem hlt _
  let v : ℕ → ℝ := fun j ↦ ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), g_sub t
  let w : ℕ → ℝ := fun j ↦ ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), g_nbhd t
  have hv_nonneg : ∀ j : ℕ, 0 ≤ v j := fun j ↦
    intervalIntegral.integral_nonneg (by norm_cast; omega) fun _ _ ↦
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hw_le_one : ∀ j : ℕ, w j ≤ 1 := fun j ↦ by
    have hle : w j ≤ ∫ _t in (j : ℝ)..((j + 1 : ℕ) : ℝ), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_cast; omega)
        (intervalIntegrable_hyperplaneNbhd_flow sys a b ε _ _ x)
        intervalIntegrable_const fun _ _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    push_cast at hle
    linarith
  have hgood : ∀ j : ℕ, v j < γ / 8 → w j ≤ γ / 4 := by
    intro j hvj
    have hstep : w j ≤ v j + (M_entry : ℝ) * T_star := by
      have hraw := hε_bound ε ⟨hε_pos, hε_lt⟩ j
      dsimp only [w, v, g_nbhd, g_sub]
      push_cast
      exact hraw
    linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hstep0_ev
  let T_thresh : ℝ := max (T₀ + 1) (max 1 (16 / γ + 1))
  have hev_avg_lt : ∀ᶠ T : ℝ in atTop, nbhdTimeAvg sys a b ε T x ≤ γ / 2 := by
    filter_upwards [eventually_ge_atTop T_thresh] with T hT
    have hT_ge_one : 1 ≤ T := (le_max_left 1 _).trans ((le_max_right _ _).trans hT)
    have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge_one
    have hT_gt_16 : 16 / γ < T := by
      have hge : 16 / γ + 1 ≤ T := (le_max_right 1 _).trans ((le_max_right _ _).trans hT)
      linarith
    have htwo_div : 2 / T < γ / 8 := by
      rw [div_lt_div_iff₀ hT_pos (by positivity)]
      have h16 : 16 < T * γ := by
        have := (div_lt_iff₀ hγ).mp hT_gt_16
        linarith
      linarith
    set m : ℕ := ⌊T⌋₊
    have hm_ge_one : 1 ≤ m := Nat.floor_pos.mpr hT_ge_one
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge_one
    have hm_ge_T₀ : T₀ ≤ (m : ℝ) := by
      have hT01 : T₀ + 1 ≤ T := (le_max_left _ _).trans hT
      linarith [Nat.lt_floor_add_one T]
    have hv_avg : (∑ j ∈ Finset.range m, v j) / (m : ℝ) < γ ^ 2 / 64 := by
      have hsum_eq : (∫ t in (0 : ℝ)..(m : ℝ), g_sub t) = ∑ j ∈ Finset.range m, v j :=
        integral_zero_nat_eq_sum_blocks g_sub
          (fun j ↦ intervalIntegrable_singularSublevel_flow sys δ _ _ x) m
      have hstep := hT₀ (m : ℝ) hm_ge_T₀
      change (m : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(m : ℝ), g_sub t < γ ^ 2 / 64 at hstep
      rw [hsum_eq, inv_mul_eq_div] at hstep
      exact hstep
    have hw_nat_lt : nbhdTimeAvg sys a b ε (m : ℝ) x < 3 * γ / 8 := by
      have hsum_eq : (∫ t in (0 : ℝ)..(m : ℝ), g_nbhd t) = ∑ j ∈ Finset.range m, w j :=
        integral_zero_nat_eq_sum_blocks g_nbhd
          (fun j ↦ intervalIntegrable_hyperplaneNbhd_flow sys a b ε _ _ x) m
      change (m : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(m : ℝ), g_nbhd t < 3 * γ / 8
      rw [hsum_eq, inv_mul_eq_div]
      exact nbhd_nat_avg_lt_three_eighths hγ hm_ge_one
        (fun j _ ↦ hv_nonneg j) (fun j _ ↦ hw_le_one j) hv_avg (fun j _ ↦ hgood j)
    have hdiff := abs_nbhdTimeAvg_sub_floor_le sys a b ε hT_ge_one x
    have hdiff_le : nbhdTimeAvg sys a b ε T x - nbhdTimeAvg sys a b ε (m : ℝ) x ≤ 2 / T :=
      (le_abs_self _).trans hdiff
    linarith
  have hlimsup_le :
      Filter.limsup (fun T : ℝ ↦ nbhdTimeAvg sys a b ε T x) atTop ≤ γ / 2 := by
    rw [Filter.limsup_eq]
    refine csInf_le ⟨0, fun b' hb' ↦ ?_⟩ hev_avg_lt
    obtain ⟨T, hT1, hTb⟩ := ((eventually_gt_atTop (0 : ℝ)).and hb').exists
    exact (nbhdTimeAvg_nonneg sys a b ε hT1.le x).trans hTb
  have hlimsup_nonneg :
      0 ≤ Filter.limsup (fun T : ℝ ↦ nbhdTimeAvg sys a b ε T x) atTop := by
    rw [Filter.limsup_eq]
    refine le_csInf ⟨1, (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦
      nbhdTimeAvg_le_one sys a b ε hT x⟩ fun b' hb' ↦ ?_
    obtain ⟨T, hT1, hTb⟩ := ((eventually_gt_atTop (0 : ℝ)).and hb').exists
    exact (nbhdTimeAvg_nonneg sys a b ε hT1.le x).trans hTb
  have hgoal_eq :
      Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, g_nbhd t) atTop =
        Filter.limsup (fun T : ℝ ↦ nbhdTimeAvg sys a b ε T x) atTop := by
    simp only [nbhdTimeAvg, g_nbhd]
  change |Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, g_nbhd t) atTop - 0| < γ
  rw [hgoal_eq, sub_zero, abs_of_nonneg hlimsup_nonneg]
  linarith

end BlockNonstickingAssembly

end Papers.arxiv_2607_00091
