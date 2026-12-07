module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Agarwal, Gheorghe Craciun, Abhishek
   Deshpande, Jiaxin Jin, "Extinction in Reaction Network Models", arXiv:2601.08801,
   https://arxiv.org/abs/2601.08801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion
public import PaperLib.Analysis.ODE.PlanarAttraction
public import PaperLib.Analysis.ODE.PoincareBendixson.LimitSet

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import PaperLib.Analysis.ODE.MarkusYamabeFdn.TransversalMonotonicity

/-!
# Transversal Crossing and Consecutive-Trapping Helpers for Example 3.9

Helper lemmas adapted from `PaperLib.Analysis.ODE.MarkusYamabeFdn.PlanarBasinEscape` for use in
the boundary omega-limit set proof of the modified Ivanova network (`ModifiedIvanovaLimitSet`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_08801

open Filter MeasureTheory Metric Set Topology
open scoped NNReal
open PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion
open PaperLib.Analysis.ODE.MarkusYamabeFdn.TransversalMonotonicity

private lemma planarDot_eq (u v : ℝ × ℝ) : planarDot u v = u.1 * v.1 + u.2 * v.2 := rfl

/-- Local transversal crossing near a point on a planar transversal segment where `V` maintains
a uniform positive inner product with `V w`. -/
theorem mi_exists_transversal_crossing_near {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {w : ℝ × ℝ} (hw : V w ≠ 0) {δ' c_dot : ℝ}
    (hpos : ∀ p ∈ Metric.closedBall w (δ' * ‖(-(V w).2, (V w).1)‖),
      c_dot ≤ planarDot (V p) (V w))
    (hc_dot : 0 < c_dot)
    {γ : ℝ → ℝ × ℝ} (hγ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (γ 0) γ)
    {p₀ : ℝ × ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (-δ') δ')
    (hp₀ : p₀ = w + s₀ • (-(V w).2, (V w).1))
    {ε_s : ℝ} (hε_s : 0 < ε_s)
    (hs₀_margin : s₀ - ε_s ∈ Icc (-δ') δ' ∧ s₀ + ε_s ∈ Icc (-δ') δ') :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ t : ℝ, dist (γ t) p₀ < ρ →
      ∃ t' ∈ Ioo (t - η) (t + η), ∃ s' ∈ Icc (-δ') δ',
        γ t' = w + s' • (-(V w).2, (V w).1) ∧ |s' - s₀| < ε_s := by
  let n : ℝ × ℝ := (-(V w).2, (V w).1)
  have hn0 : n ≠ 0 := by
    intro h; apply hw; ext
    · simpa [n] using congrArg Prod.snd h
    · have := congrArg Prod.fst h; simp only [n, Prod.fst_zero, neg_eq_zero] at this; exact this
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  let f : ℝ × ℝ → ℝ := fun p ↦ planarDot (V p) (V w)
  have hf_cont : Continuous f :=
    ((continuous_fst.comp hV.continuous).mul continuous_const).add
      ((continuous_snd.comp hV.continuous).mul continuous_const)
  have hp₀_ball : p₀ ∈ Metric.closedBall w (δ' * ‖n‖) := by
    rw [hp₀, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hs₀) hn_pos.le
  obtain ⟨r₁, hr₁, hball_pos⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (c_dot / 2)
    (half_pos hc_dot)
  have hr₁_half : ∀ p ∈ Metric.closedBall p₀ (r₁ / 2), c_dot / 2 ≤ f p := fun p hp ↦ by
    have h1 := hball_pos (mem_closedBall.mp hp |>.trans_lt (half_lt_self hr₁))
    rw [Real.dist_eq, abs_lt] at h1
    linarith [hpos p₀ hp₀_ball, h1.1]
  let K : Set (ℝ × ℝ) := Metric.closedBall p₀ (r₁ / 2)
  have hK : IsCompact K := isCompact_closedBall p₀ (r₁ / 2)
  obtain ⟨M_V, hM_V⟩ := (hK.image hV.continuous).isBounded.subset_closedBall 0
  set M := max (‖(0 : ℝ × ℝ)‖ + M_V) 1
  have hM : 0 < M := by positivity
  have hV_bd : ∀ p ∈ K, ‖V p‖ ≤ M := fun p hp ↦ by
    have := mem_closedBall_zero_iff.mp (hM_V ⟨p, hp, rfl⟩)
    exact this.trans (by linarith [le_max_left (‖(0 : ℝ × ℝ)‖ + M_V) 1, norm_zero (E := ℝ × ℝ)])
  set η := min (r₁ / (4 * M)) (ε_s * ‖n‖ / (4 * M))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηM_r : η * M ≤ r₁ / 4 := by
    calc η * M ≤ (r₁ / (4 * M)) * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le
      _ = r₁ / 4 := by field_simp [hM.ne']
  have hηM_s : η * M ≤ ε_s * ‖n‖ / 4 := by
    calc η * M ≤ (ε_s * ‖n‖ / (4 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = ε_s * ‖n‖ / 4 := by field_simp [hM.ne']
  set vw_norm := |(V w).1| + |(V w).2| + 1
  have hvw_pos : 0 < vw_norm := by positivity
  set ρ := min (r₁ / 4) (min (ε_s * ‖n‖ / 4) (c_dot * η / (4 * vw_norm)))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨η, ρ, hη, hρ, fun t ht ↦ ?_⟩
  let ℓ : ℝ × ℝ → ℝ := fun q ↦ planarDot (q - w) (V w)
  have h_trap : ∀ u ∈ Icc (t - η) (t + η), γ u ∈ K := by
    intro u hu
    by_contra hnot
    let S_bad := {x ∈ Icc 0 η | γ (t + x) ∉ K ∨ γ (t - x) ∉ K}
    have hS_ne : S_bad.Nonempty := by
      rcases le_or_gt t u with htu | hut
      · exact ⟨u - t, ⟨sub_nonneg.mpr htu, by linarith [hu.2]⟩, Or.inl (by simpa)⟩
      · exact ⟨t - u, ⟨sub_nonneg.mpr hut.le, by linarith [hu.1]⟩, Or.inr (by simpa)⟩
    set x₀ := sInf S_bad
    have hx₀_mem : x₀ ∈ Icc 0 η :=
      ⟨le_csInf hS_ne fun _ h ↦ h.1.1,
        (csInf_le (⟨0, fun _ h ↦ h.1.1⟩ : BddBelow S_bad) hS_ne.some_mem).trans
          hS_ne.some_mem.1.2⟩
    have hx₀_pos : 0 < x₀ := by
      have h1 : IsOpen {x : ℝ | dist (γ (t + x)) p₀ < r₁ / 2 ∧ dist (γ (t - x)) p₀ < r₁ / 2} :=
        (isOpen_lt ((continuous_dist.comp ((hγ.continuous.comp (continuous_const.add
          continuous_id)).prodMk continuous_const))) continuous_const).inter
          (isOpen_lt ((continuous_dist.comp ((hγ.continuous.comp (continuous_const.sub
            continuous_id)).prodMk continuous_const))) continuous_const)
      have h0_mem : (0 : ℝ) ∈
          {x : ℝ | dist (γ (t + x)) p₀ < r₁ / 2 ∧ dist (γ (t - x)) p₀ < r₁ / 2} := by
        simp only [mem_ofPred_eq, add_zero, sub_zero]
        exact ⟨ht.trans_le ((min_le_left _ _).trans (by linarith [hr₁])),
          ht.trans_le ((min_le_left _ _).trans (by linarith [hr₁]))⟩
      obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.isOpen_iff.mp h1 0 h0_mem
      refine lt_of_lt_of_le hδ₀ (le_csInf hS_ne fun x hx ↦ ?_)
      by_contra hlt
      have hmem_ball : x ∈ Metric.ball (0 : ℝ) δ₀ := mem_ball.mpr
        (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1.1]; exact lt_of_not_ge hlt)
      have hmem := hδ₀_ball hmem_ball
      rcases hx.2 with hbad | hbad
      · exact hbad (mem_closedBall.mpr hmem.1.le)
      · exact hbad (mem_closedBall.mpr hmem.2.le)
    have h_stay_pos : ∀ x ∈ Ico 0 x₀, γ (t + x) ∈ K := fun x hx ↦ by
      by_contra hbad
      have hS_lb : BddBelow S_bad := ⟨0, fun _ h ↦ h.1.1⟩
      exact (not_lt_of_ge (csInf_le hS_lb ⟨⟨hx.1, hx.2.le.trans hx₀_mem.2⟩, Or.inl hbad⟩)) hx.2
    have h_stay_neg : ∀ x ∈ Ico 0 x₀, γ (t - x) ∈ K := fun x hx ↦ by
      by_contra hbad
      have hS_lb : BddBelow S_bad := ⟨0, fun _ h ↦ h.1.1⟩
      exact (not_lt_of_ge (csInf_le hS_lb ⟨⟨hx.1, hx.2.le.trans hx₀_mem.2⟩, Or.inr hbad⟩)) hx.2
    have h_stay_x0_pos : γ (t + x₀) ∈ K := by
      have hlim : Tendsto (fun x ↦ γ (t + x)) (𝓝[<] x₀) (𝓝 (γ (t + x₀))) :=
        (hγ.continuous.comp (continuous_const.add continuous_id)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      refine isClosed_closedBall.mem_of_tendsto hlim ?_
      filter_upwards [Ico_mem_nhdsLT hx₀_pos] with x hx
      exact h_stay_pos x hx
    have h_stay_x0_neg : γ (t - x₀) ∈ K := by
      have hlim : Tendsto (fun x ↦ γ (t - x)) (𝓝[<] x₀) (𝓝 (γ (t - x₀))) :=
        (hγ.continuous.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      refine isClosed_closedBall.mem_of_tendsto hlim ?_
      filter_upwards [Ico_mem_nhdsLT hx₀_pos] with x hx
      exact h_stay_neg x hx
    have hmv_pos : ‖γ (t + x₀) - γ t‖ ≤ M * x₀ := by
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x ↦ γ (t + x)) (f' := fun x ↦ V (γ (t + x)))
        (fun x _ ↦ by
          simpa [Function.comp_def] using
            ((hγ.hasDerivAt (t + x)).scomp x ((hasDerivAt_id' x).const_add t)).hasDerivWithinAt)
        (fun x hx ↦ by
          rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
          · exact hV_bd _ h_stay_x0_pos
          · exact hV_bd _ (h_stay_pos x ⟨hx.1, hx_lt⟩))
        (convex_Icc 0 x₀) (left_mem_Icc.mpr hx₀_pos.le) (right_mem_Icc.mpr hx₀_pos.le)
      simpa [Real.norm_of_nonneg hx₀_pos.le, mul_comm] using h1
    have hmv_neg : ‖γ (t - x₀) - γ t‖ ≤ M * x₀ := by
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x ↦ γ (t - x)) (f' := fun x ↦ -V (γ (t - x)))
        (fun x _ ↦ by
          simpa [Function.comp_def] using
            ((hγ.hasDerivAt (t - x)).scomp x
              ((hasDerivAt_const x t).sub (hasDerivAt_id' x))).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [norm_neg]
          rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
          · exact hV_bd _ h_stay_x0_neg
          · exact hV_bd _ (h_stay_neg x ⟨hx.1, hx_lt⟩))
        (convex_Icc 0 x₀) (left_mem_Icc.mpr hx₀_pos.le) (right_mem_Icc.mpr hx₀_pos.le)
      simpa [Real.norm_of_nonneg hx₀_pos.le, mul_comm] using h1
    have hρ_le_r : ρ ≤ r₁ / 4 := min_le_left _ _
    have hMx₀_le : M * x₀ ≤ r₁ / 4 :=
      (mul_le_mul_of_nonneg_left hx₀_mem.2 hM.le).trans (by rw [mul_comm]; exact hηM_r)
    have hx₀_lt_pos : dist (γ (t + x₀)) p₀ < r₁ / 2 := by
      calc dist (γ (t + x₀)) p₀ ≤ ‖γ (t + x₀) - γ t‖ + dist (γ t) p₀ := by
            simpa [dist_eq_norm] using dist_triangle (γ (t + x₀)) (γ t) p₀
        _ < M * x₀ + ρ := add_lt_add_of_le_of_lt hmv_pos ht
        _ ≤ r₁ / 2 := by linarith [hMx₀_le, hρ_le_r]
    have hx₀_lt_neg : dist (γ (t - x₀)) p₀ < r₁ / 2 := by
      calc dist (γ (t - x₀)) p₀ ≤ ‖γ (t - x₀) - γ t‖ + dist (γ t) p₀ := by
            simpa [dist_eq_norm] using dist_triangle (γ (t - x₀)) (γ t) p₀
        _ < M * x₀ + ρ := add_lt_add_of_le_of_lt hmv_neg ht
        _ ≤ r₁ / 2 := by linarith [hMx₀_le, hρ_le_r]
    have hopen : IsOpen {x : ℝ | dist (γ (t + x)) p₀ < r₁ / 2 ∧ dist (γ (t - x)) p₀ < r₁ / 2} :=
      (isOpen_lt ((continuous_dist.comp ((hγ.continuous.comp (continuous_const.add
        continuous_id)).prodMk continuous_const))) continuous_const).inter
        (isOpen_lt ((continuous_dist.comp ((hγ.continuous.comp (continuous_const.sub
          continuous_id)).prodMk continuous_const))) continuous_const)
    obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.isOpen_iff.mp hopen x₀ ⟨hx₀_lt_pos, hx₀_lt_neg⟩
    obtain ⟨x_bad, hx_bad_mem, _⟩ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right x₀ hδ₁)
    have hx_le : x₀ ≤ x_bad := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hx_bad_mem
    have hgood := hδ₁_ball (mem_ball.mpr
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_le)]; linarith))
    rcases hx_bad_mem.2 with hbad | hbad
    · exact hbad (mem_closedBall.mpr hgood.1.le)
    · exact hbad (mem_closedBall.mpr hgood.2.le)
  have hℓ_deriv : ∀ u : ℝ, HasDerivAt (ℓ ∘ γ) (f (γ u)) u := fun u ↦ by
    have hd : HasFDerivAt ℓ
        ((V w).1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (V w).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (γ u) := by
      convert (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (V w).1).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (V w).2)).comp (γ u)
        ((hasFDerivAt_id (γ u)).sub (hasFDerivAt_const w (γ u))) using 1
      · funext q; simp [ℓ, planarDot_eq]; ring
      · ext <;> simp
    convert hd.comp_hasDerivAt u (hγ.hasDerivAt u) using 1
    simp [f, planarDot_eq]; ring
  have hℓ_p0 : ℓ p₀ = 0 := by
    rw [hp₀]
    simp only [ℓ, add_sub_cancel_left, planarDot_eq, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  have hℓ_t_abs : |ℓ (γ t)| < c_dot * η / 4 := by
    have hdiff : ℓ (γ t) = planarDot (γ t - p₀) (V w) := by
      have : γ t - w = (γ t - p₀) + (p₀ - w) := by abel
      simp only [ℓ, this, planarDot_eq, Prod.fst_add, Prod.snd_add] at hℓ_p0 ⊢
      linarith
    rw [hdiff, planarDot_eq]
    have h1 : |(γ t - p₀).1| ≤ ‖γ t - p₀‖ := Real.norm_eq_abs _ ▸ norm_fst_le (γ t - p₀)
    have h2 : |(γ t - p₀).2| ≤ ‖γ t - p₀‖ := Real.norm_eq_abs _ ▸ norm_snd_le (γ t - p₀)
    have hle : |(γ t - p₀).1 * (V w).1 + (γ t - p₀).2 * (V w).2| ≤
        ‖γ t - p₀‖ * (|(V w).1| + |(V w).2|) := by
      calc |(γ t - p₀).1 * (V w).1 + (γ t - p₀).2 * (V w).2|
          ≤ |(γ t - p₀).1 * (V w).1| + |(γ t - p₀).2 * (V w).2| := abs_add_le _ _
        _ = |(γ t - p₀).1| * |(V w).1| + |(γ t - p₀).2| * |(V w).2| := by simp [abs_mul]
        _ ≤ ‖γ t - p₀‖ * |(V w).1| + ‖γ t - p₀‖ * |(V w).2| := by gcongr
        _ = ‖γ t - p₀‖ * (|(V w).1| + |(V w).2|) := by ring
    have hρ3 : ρ ≤ c_dot * η / (4 * vw_norm) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc |((γ t - p₀).1 * (V w).1 + (γ t - p₀).2 * (V w).2)|
        ≤ ‖γ t - p₀‖ * (|(V w).1| + |(V w).2|) := hle
      _ < ρ * vw_norm := by
          have hlt : ‖γ t - p₀‖ < ρ := by simpa [dist_eq_norm] using ht
          have : |(V w).1| + |(V w).2| < vw_norm := by linarith
          nlinarith [norm_nonneg (γ t - p₀), hρ]
      _ ≤ c_dot * η / 4 := by
          calc ρ * vw_norm ≤ (c_dot * η / (4 * vw_norm)) * vw_norm :=
                mul_le_mul_of_nonneg_right hρ3 hvw_pos.le
            _ = c_dot * η / 4 := by field_simp [hvw_pos.ne']
  have hℓ_cont : ContinuousOn (ℓ ∘ γ) (Icc (t - η) (t + η)) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hℓ_deriv u).continuousAt).continuousOn
  have hℓ_neg : ℓ (γ (t - η)) < 0 := by
    obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope (ℓ ∘ γ) (fun x ↦ f (γ x))
      (by linarith : t - η < t) (hℓ_cont.mono (Icc_subset_Icc_right (by linarith)))
      (fun x _ ↦ hℓ_deriv x)
    have hc_in : c ∈ Icc (t - η) t := Ioo_subset_Icc_self hc_ioo
    have hf_ge : c_dot / 2 ≤ f (γ c) := hr₁_half _ (h_trap c ⟨hc_in.1, hc_in.2.trans (by linarith)⟩)
    have hdiff_eq : (ℓ (γ t) - ℓ (γ (t - η))) = f (γ c) * η := by
      have := (div_eq_iff (by linarith : t - (t - η) ≠ 0)).mp hc_eq.symm
      simpa [Function.comp_def, sub_sub_cancel] using this
    nlinarith [hf_ge, hη, (abs_lt.mp hℓ_t_abs).2]
  have hℓ_pos : 0 < ℓ (γ (t + η)) := by
    obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope (ℓ ∘ γ) (fun x ↦ f (γ x))
      (by linarith : t < t + η) (hℓ_cont.mono (Icc_subset_Icc_left (by linarith)))
      (fun x _ ↦ hℓ_deriv x)
    have hc_in : c ∈ Icc t (t + η) := Ioo_subset_Icc_self hc_ioo
    have hf_ge : c_dot / 2 ≤ f (γ c) :=
      hr₁_half _ (h_trap c ⟨(by linarith : t - η ≤ t).trans hc_in.1, hc_in.2⟩)
    have hdiff_eq : ℓ (γ (t + η)) - ℓ (γ t) = f (γ c) * η := by
      have := (div_eq_iff (by linarith : (t + η) - t ≠ 0)).mp hc_eq.symm
      simpa [Function.comp_def, add_sub_cancel_left] using this
    nlinarith [hf_ge, hη, (abs_lt.mp hℓ_t_abs).1]
  have hiv : (0 : ℝ) ∈ Icc (ℓ (γ (t - η))) (ℓ (γ (t + η))) := ⟨hℓ_neg.le, hℓ_pos.le⟩
  obtain ⟨t', ht'_mem, ht'_eq⟩ := intermediate_value_Icc (by linarith : t - η ≤ t + η) hℓ_cont hiv
  have ht'_ioo : t' ∈ Ioo (t - η) (t + η) := by
    refine ⟨lt_of_le_of_ne ht'_mem.1 ?_, lt_of_le_of_ne ht'_mem.2 ?_⟩
    · intro h; rw [← h] at ht'_eq; exact absurd ht'_eq (by dsimp [Function.comp_def]; linarith)
    · intro h; rw [h] at ht'_eq; exact absurd ht'_eq (by dsimp [Function.comp_def]; linarith)
  have hmv_t' : ‖γ t' - γ t‖ ≤ M * η := by
    rcases le_or_gt t t' with htt' | ht't
    · have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc t t') (f := γ) (f' := fun x ↦ V (γ x))
        (fun x _ ↦ (hγ.hasDerivAt x).hasDerivWithinAt)
        (fun x hx ↦ hV_bd _ (h_trap x ⟨(by linarith : t - η ≤ t).trans hx.1,
          hx.2.trans ht'_mem.2⟩))
        (convex_Icc t t') (left_mem_Icc.mpr htt') (right_mem_Icc.mpr htt')
      have hle : ‖t' - t‖ ≤ η := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr htt')]; linarith [ht'_mem.2]
      exact h1.trans (mul_le_mul_of_nonneg_left hle hM.le)
    · have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc t' t) (f := γ) (f' := fun x ↦ V (γ x))
        (fun x _ ↦ (hγ.hasDerivAt x).hasDerivWithinAt)
        (fun x hx ↦ hV_bd _ (h_trap x ⟨ht'_mem.1.trans hx.1,
          hx.2.trans (by linarith : t ≤ t + η)⟩))
        (convex_Icc t' t) (left_mem_Icc.mpr ht't.le) (right_mem_Icc.mpr ht't.le)
      rw [norm_sub_rev] at h1
      have hle : ‖t - t'‖ ≤ η := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr ht't.le)]; linarith [ht'_mem.1]
      exact h1.trans (mul_le_mul_of_nonneg_left hle hM.le)
  have hdist_p0 : ‖γ t' - p₀‖ < ε_s * ‖n‖ := by
    have hρ2 : ρ ≤ ε_s * ‖n‖ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    calc ‖γ t' - p₀‖ ≤ ‖γ t' - γ t‖ + ‖γ t - p₀‖ := norm_sub_le_norm_sub_add_norm_sub _ (γ t) _
      _ < M * η + ρ := add_lt_add_of_le_of_lt hmv_t' (by simpa [dist_eq_norm] using ht)
      _ < ε_s * ‖n‖ := by
          rw [mul_comm M η]
          linarith [hηM_s, hρ2, mul_pos hε_s hn_pos]
  have h_decomp := ortho_basis_decomp (V w) (γ t' - w) hw
  have hγt'_eq : γ t' = w + (planarDot (γ t' - w) n / ((V w).1 ^ 2 + (V w).2 ^ 2)) • n := by
    have h1 : γ t' - w = (planarDot (γ t' - w) n / ((V w).1 ^ 2 + (V w).2 ^ 2)) • n := by
      dsimp only [ℓ, Function.comp_def] at ht'_eq
      dsimp only at h_decomp
      rw [ht'_eq, zero_div, zero_smul, add_zero] at h_decomp
      exact h_decomp
    exact eq_add_of_sub_eq' h1
  set s' := planarDot (γ t' - w) n / ((V w).1 ^ 2 + (V w).2 ^ 2)
  have hs'_dist : |s' - s₀| < ε_s := by
    have hdiff : γ t' - p₀ = (s' - s₀) • n := by rw [hγt'_eq, hp₀]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs] at hdist_p0
    exact (mul_lt_mul_iff_left₀ hn_pos).mp hdist_p0
  have hs'_mem : s' ∈ Icc (-δ') δ' := by
    have h1 := abs_lt.mp hs'_dist
    exact ⟨by linarith [hs₀_margin.1.1], by linarith [hs₀_margin.2.2]⟩
  exact ⟨t', ht'_ioo, s', hs'_mem, hγt'_eq, hs'_dist⟩

/-- Forward-or-backward Jordan trapping from consecutive crossings of a small transversal
segment by an injective two-sided solution of a `C¹` planar vector field. -/
theorem mi_transversal_consecutive_trap {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {w : ℝ × ℝ} (hw : V w ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ p ∈ Metric.closedBall w (δ * ‖(-(V w).2, (V w).1)‖),
      0 < planarDot (V p) (V w))
    {γ : ℝ → ℝ × ℝ} (hγ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (γ 0) γ)
    (hinj : Function.Injective γ)
    {t₁ t₂ s₁ s₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (hs₁ : s₁ ∈ Icc (-δ) δ) (hs₂ : s₂ ∈ Icc (-δ) δ)
    (hγ₁ : γ t₁ = w + s₁ • (-(V w).2, (V w).1))
    (hγ₂ : γ t₂ = w + s₂ • (-(V w).2, (V w).1))
    (hmiss : ∀ t ∈ Ioo t₁ t₂, ∀ s ∈ Icc (-δ) δ, γ t ≠ w + s • (-(V w).2, (V w).1)) :
    let seg : ℝ → ℝ × ℝ := fun u ↦ (1 - u) • γ t₂ + u • γ t₁
    let C : Set (ℝ × ℝ) := (γ '' Icc t₁ t₂) ∪ (seg '' Icc 0 1)
    (∀ t ≥ t₂, γ t ∈ closure (_root_.ODE.planarJordanInside C)) ∨
    (∀ t ≤ t₁, γ t ∈ closure (_root_.ODE.planarJordanInside C)) := by
  intro seg C
  let n : ℝ × ℝ := (-(V w).2, (V w).1)
  let ℓ : ℝ × ℝ → ℝ := fun q ↦ planarDot (q - w) (V w)
  have hn0 : n ≠ 0 := by
    intro h; apply hw; ext
    · simpa [n] using congrArg Prod.snd h
    · have := congrArg Prod.fst h; simp only [n, Prod.fst_zero, neg_eq_zero] at this; exact this
  have hne : s₁ ≠ s₂ := fun h ↦ ht₁₂.ne (hinj (hγ₁.trans (by rw [h, ← hγ₂])))
  have hmiss_seg : ∀ t ∈ Ioo t₁ t₂, ∀ u ∈ Icc (0 : ℝ) 1, γ t ≠ seg u := by
    intro t ht u hu heq
    apply hmiss t ht ((1 - u) * s₂ + u * s₁) ⟨by nlinarith [hs₁.1, hs₂.1, hu.1, hu.2],
      by nlinarith [hs₁.2, hs₂.2, hu.1, hu.2]⟩
    rw [heq]; simp only [seg, hγ₁, hγ₂]; module
  have hC : _root_.ODE.IsPlanarJordanCurve C :=
    isPlanarJordanCurve_orbit_segment ht₁₂ hγ.continuous hinj hne hγ₁ hγ₂ hn0 hmiss_seg
  obtain ⟨δ', _, hδ', _, hnear⟩ := strict_sign_near_transversal hV hw hδ hpos hγ
  let transSeg := {p : ℝ × ℝ | ∃ s ∈ Icc (-δ) δ, p = w + s • n}
  have hℓ_pos_near : ∀ t : ℝ, γ t ∈ transSeg → ∃ ε > 0,
      (∀ u ∈ Ico (t - ε) t, ℓ (γ u) < 0) ∧ (∀ u ∈ Ioc t (t + ε), 0 < ℓ (γ u)) := by
    rintro t ⟨s, hs, hγs⟩
    obtain ⟨ε, hε, _, h1, h2⟩ := hnear t ⟨s, ⟨(by linarith : -δ' ≤ -δ).trans hs.1,
      hs.2.trans hδ'.le⟩, hγs⟩
    exact ⟨ε, hε, h1, h2⟩
  obtain ⟨ε₂, hε₂, hℓ₂_neg, hℓ₂_pos⟩ := hℓ_pos_near t₂ ⟨s₂, hs₂, hγ₂⟩
  obtain ⟨ε₁, hε₁, hℓ₁_neg, hℓ₁_pos⟩ := hℓ_pos_near t₁ ⟨s₁, hs₁, hγ₁⟩
  rcases transversal_side_dichotomy hw hγ.continuous hinj ht₁₂ hne hγ₁ hγ₂ hmiss_seg with
    hUp | hUm
  · left
    obtain ⟨r₂, hr₂, hb_up, _⟩ := transversal_endpoint_pos_side hw hγ.continuous hinj
      ht₁₂ hne hγ₁ hγ₂ hmiss_seg hε₂ hℓ₂_neg
    obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r₂ hr₂
    set η := min (ε₂ / 2) (δ₂ / 2)
    have hη : 0 < η := lt_min (half_pos hε₂) (half_pos hδ₂)
    have hη_le1 : η ≤ ε₂ / 2 := min_le_left _ _
    have hη_le2 : η ≤ δ₂ / 2 := min_le_right _ _
    have h_init : ∀ t ∈ Ioc t₂ (t₂ + η), γ t ∈ _root_.ODE.planarJordanInside C := by
      intro t ht
      refine (hb_up hUp) ⟨hδ₂_ball (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]), ?_⟩
      exact hℓ₂_pos t ⟨ht.1, ht.2.trans (by linarith)⟩
    have h_all : ∀ t > t₂, γ t ∈ _root_.ODE.planarJordanInside C := by
      intro t ht
      by_contra hnot
      let B := {u : ℝ | t₂ < u ∧ γ u ∉ _root_.ODE.planarJordanInside C}
      have hB_ne : B.Nonempty := ⟨t, ht, hnot⟩
      have hB_bdd : ∀ u ∈ B, t₂ + η ≤ u := fun u hu ↦ by
        by_contra hlt
        exact hu.2 (h_init u ⟨hu.1, (not_le.mp hlt).le⟩)
      set t_star := sInf B
      have ht_star_ge : t₂ + η ≤ t_star := le_csInf hB_ne hB_bdd
      have ht_star_gt : t₂ < t_star := by linarith
      have h_before : ∀ u ∈ Ioo t₂ t_star, γ u ∈ _root_.ODE.planarJordanInside C := fun u hu ↦ by
        by_contra hbad
        have hB_lb : BddBelow B := ⟨t₂, fun _ h ↦ h.1.le⟩
        exact (not_lt_of_ge (csInf_le hB_lb ⟨hu.1, hbad⟩)) hu.2
      have h_in_cl : γ t_star ∈ closure (_root_.ODE.planarJordanInside C) := by
        have hlim : Tendsto γ (𝓝[<] t_star) (𝓝 (γ t_star)) :=
          hγ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine isClosed_closure.mem_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT ht_star_gt] with u hu
        exact subset_closure (h_before u hu)
      have h_not_in : γ t_star ∉ _root_.ODE.planarJordanInside C := by
        intro hin
        obtain ⟨δs, hδs, hδs_ball⟩ := Metric.isOpen_iff.mp
          (hC.isOpen_planarJordanInside.preimage hγ.continuous) t_star hin
        obtain ⟨u, hu_mem, _⟩ := exists_lt_of_csInf_lt hB_ne (lt_add_of_pos_right t_star hδs)
        have h_le : t_star ≤ u := csInf_le (⟨t₂, fun _ h ↦ h.1.le⟩ : BddBelow B) hu_mem
        exact hu_mem.2 (hδs_ball (mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_le)]; linarith)))
      have h_fr : γ t_star ∈ frontier (_root_.ODE.planarJordanInside C) :=
        ⟨h_in_cl, by simpa [hC.isOpen_planarJordanInside.interior_eq] using h_not_in⟩
      rw [hC.frontier_planarJordanInside] at h_fr
      have h_seg : γ t_star ∈ seg '' Ioo (0 : ℝ) 1 := by
        rcases h_fr with ⟨s, hs, hseq⟩ | ⟨u, hu, hueq⟩
        · exfalso; have := hinj hseq; subst this; linarith [hs.2]
        · rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · exfalso; simp only [seg, sub_zero, one_smul, zero_smul, add_zero] at hueq
            have := hinj hueq; linarith
          · rcases eq_or_lt_of_le hu.2 with rfl | hu1
            · exfalso; simp only [seg, sub_self, zero_smul, one_smul, zero_add] at hueq
              have := hinj hueq; linarith [ht₁₂]
            · exact ⟨u, ⟨hu0, hu1⟩, hueq⟩
      obtain ⟨r_s, hr_s, _, hs_out⟩ := hUp (γ t_star) h_seg
      have h_mem_seg : γ t_star ∈ transSeg := by
        obtain ⟨u, hu, hueq⟩ := h_seg
        refine ⟨(1 - u) * s₂ + u * s₁, ⟨by nlinarith [hs₁.1, hs₂.1, hu.1.le, hu.2.le],
          by nlinarith [hs₁.2, hs₂.2, hu.1.le, hu.2.le]⟩, ?_⟩
        rw [← hueq]; simp only [seg, hγ₁, hγ₂]; module
      obtain ⟨ε_s, hε_s, hℓs_neg, _⟩ := hℓ_pos_near t_star h_mem_seg
      obtain ⟨δ_s, hδ_s, hδs_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_s hr_s
      set τ := min (min (ε_s / 2) (δ_s / 2)) ((t_star - t₂) / 2)
      have hτ : 0 < τ :=
        lt_min (lt_min (half_pos hε_s) (half_pos hδ_s)) (half_pos (sub_pos.mpr ht_star_gt))
      have hτ_le1 : τ ≤ ε_s / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hτ_le2 : τ ≤ δ_s / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hτ_le3 : τ ≤ (t_star - t₂) / 2 := min_le_right _ _
      have h1_in := h_before (t_star - τ) ⟨by linarith, by linarith⟩
      have h2_out : γ (t_star - τ) ∈ _root_.ODE.planarJordanOutside C := hs_out
        ⟨hδs_ball (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hτ]
                      linarith [hδ_s]),
          hℓs_neg (t_star - τ) ⟨by linarith [hε_s], by linarith⟩⟩
      exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside C))
        h1_in h2_out
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_gt
    · rw [hC.closure_planarJordanInside]
      exact Or.inr (Or.inl ⟨t₂, right_mem_Icc.mpr ht₁₂.le, rfl⟩)
    · exact subset_closure (h_all t ht_gt)
  · right
    obtain ⟨r₁, hr₁, _, hb_um⟩ := transversal_endpoint_neg_side hw hγ.continuous hinj
      ht₁₂ hne hγ₁ hγ₂ hmiss_seg hε₁ hℓ₁_pos
    obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r₁ hr₁
    set η := min (ε₁ / 2) (δ₁ / 2)
    have hη : 0 < η := lt_min (half_pos hε₁) (half_pos hδ₁)
    have hη_le1 : η ≤ ε₁ / 2 := min_le_left _ _
    have hη_le2 : η ≤ δ₁ / 2 := min_le_right _ _
    have h_init : ∀ t ∈ Ico (t₁ - η) t₁, γ t ∈ _root_.ODE.planarJordanInside C := by
      intro t ht
      refine (hb_um hUm) ⟨hδ₁_ball (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]; linarith [ht.1]), ?_⟩
      exact hℓ₁_neg t ⟨ht.1.trans' (by linarith), ht.2⟩
    have h_all : ∀ t < t₁, γ t ∈ _root_.ODE.planarJordanInside C := by
      intro t ht
      by_contra hnot
      let B := {u : ℝ | u < t₁ ∧ γ u ∉ _root_.ODE.planarJordanInside C}
      have hB_ne : B.Nonempty := ⟨t, ht, hnot⟩
      have hB_bdd : ∀ u ∈ B, u ≤ t₁ - η := fun u hu ↦ by
        by_contra hgt
        exact hu.2 (h_init u ⟨(not_le.mp hgt).le, hu.1⟩)
      set t_star := sSup B
      have ht_star_le : t_star ≤ t₁ - η := csSup_le hB_ne hB_bdd
      have ht_star_lt : t_star < t₁ := by linarith
      have h_after : ∀ u ∈ Ioo t_star t₁, γ u ∈ _root_.ODE.planarJordanInside C := fun u hu ↦ by
        by_contra hbad
        have hB_ub : BddAbove B := ⟨t₁, fun _ h ↦ h.1.le⟩
        exact (not_lt_of_ge (le_csSup hB_ub ⟨hu.2, hbad⟩)) hu.1
      have h_in_cl : γ t_star ∈ closure (_root_.ODE.planarJordanInside C) := by
        have hlim : Tendsto γ (𝓝[>] t_star) (𝓝 (γ t_star)) :=
          hγ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine isClosed_closure.mem_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT ht_star_lt] with u hu
        exact subset_closure (h_after u hu)
      have h_not_in : γ t_star ∉ _root_.ODE.planarJordanInside C := by
        intro hin
        obtain ⟨δs, hδs, hδs_ball⟩ := Metric.isOpen_iff.mp
          (hC.isOpen_planarJordanInside.preimage hγ.continuous) t_star hin
        obtain ⟨u, hu_mem, _⟩ := exists_lt_of_lt_csSup hB_ne (sub_lt_self t_star hδs)
        have h_le : u ≤ t_star := le_csSup (⟨t₁, fun _ h ↦ h.1.le⟩ : BddAbove B) hu_mem
        exact hu_mem.2 (hδs_ball (mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h_le), neg_sub]; linarith)))
      have h_fr : γ t_star ∈ frontier (_root_.ODE.planarJordanInside C) :=
        ⟨h_in_cl, by simpa [hC.isOpen_planarJordanInside.interior_eq] using h_not_in⟩
      rw [hC.frontier_planarJordanInside] at h_fr
      have h_seg : γ t_star ∈ seg '' Ioo (0 : ℝ) 1 := by
        rcases h_fr with ⟨s, hs, hseq⟩ | ⟨u, hu, hueq⟩
        · exfalso; have := hinj hseq; subst this; linarith [hs.1]
        · rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · exfalso; simp only [seg, sub_zero, one_smul, zero_smul, add_zero] at hueq
            have := hinj hueq; linarith [ht₁₂]
          · rcases eq_or_lt_of_le hu.2 with rfl | hu1
            · exfalso; simp only [seg, sub_self, zero_smul, one_smul, zero_add] at hueq
              have := hinj hueq; linarith
            · exact ⟨u, ⟨hu0, hu1⟩, hueq⟩
      obtain ⟨r_s, hr_s, _, hs_out⟩ := hUm (γ t_star) h_seg
      have h_mem_seg : γ t_star ∈ transSeg := by
        obtain ⟨u, hu, hueq⟩ := h_seg
        refine ⟨(1 - u) * s₂ + u * s₁, ⟨by nlinarith [hs₁.1, hs₂.1, hu.1.le, hu.2.le],
          by nlinarith [hs₁.2, hs₂.2, hu.1.le, hu.2.le]⟩, ?_⟩
        rw [← hueq]; simp only [seg, hγ₁, hγ₂]; module
      obtain ⟨ε_s, hε_s, _, hℓs_pos⟩ := hℓ_pos_near t_star h_mem_seg
      obtain ⟨δ_s, hδ_s, hδs_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_s hr_s
      set τ := min (min (ε_s / 2) (δ_s / 2)) ((t₁ - t_star) / 2)
      have hτ : 0 < τ :=
        lt_min (lt_min (half_pos hε_s) (half_pos hδ_s)) (half_pos (sub_pos.mpr ht_star_lt))
      have hτ_le1 : τ ≤ ε_s / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hτ_le2 : τ ≤ δ_s / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hτ_le3 : τ ≤ (t₁ - t_star) / 2 := min_le_right _ _
      have h1_in := h_after (t_star + τ) ⟨by linarith, by linarith⟩
      have h2_out : γ (t_star + τ) ∈ _root_.ODE.planarJordanOutside C := hs_out
        ⟨hδs_ball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hτ]; linarith [hδ_s]),
          hℓs_pos (t_star + τ) ⟨by linarith, by linarith [hε_s]⟩⟩
      exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside C))
        h1_in h2_out
    intro t ht
    rcases eq_or_lt_of_le ht with h_eq | ht_lt
    · rw [h_eq, hC.closure_planarJordanInside]
      exact Or.inr (Or.inl ⟨t₁, left_mem_Icc.mpr ht₁₂.le, rfl⟩)
    · exact subset_closure (h_all t ht_lt)

end Papers.arxiv_2601_08801
