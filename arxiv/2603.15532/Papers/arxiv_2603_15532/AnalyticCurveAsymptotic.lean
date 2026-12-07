module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15532.CurveSelection
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Exterior Cone Bounds and Analytic Curve Separation Asymptotics

Formalizes local analytic reparametrization by Puiseux arcs and the analytic-curve separation
asymptotic (`analytic_curve_separation_asymptotic`) from Section 3 (`\label{Section3}`, lines
280–281) of Phi-Dung Hoang and Hong-Duc Nguyen, *On the separation Łojasiewicz exponents of real
analytic sets in the real plane* (`arXiv:2603.15532v2`), proved entirely under standard Lean
axioms:

1. **Exterior cone bound (`exists_exterior_cone_asymptotic`)**: outside the real Weierstrass cone
   `|x| ≤ M |y|`, the separation exponent along `2 M |y| ≤ |x|` is exactly `1`.
2. **Analytic curve separation asymptotic (`analytic_curve_separation_asymptotic`)**: along any
   real analytic curve $\gamma : (\mathbb{R}, 0) \to (\mathbb{R}^2, 0)$ not eventually contained in
   $V_f \cap V_g$ on $\mathcal{N}_>(0)$, there exists a rational exponent
   $1 \le \ell \le \max\{\mathscr{L}_+(V_f, V_g), \mathscr{L}_-(V_f, V_g)\}$ such that
   $d(\gamma(t), V_f) + d(\gamma(t), V_g) \asymp d(\gamma(t), V_f \cap V_g)^\ell$ as $t \to 0^+$.

## Main declarations

* `Papers.«arxiv-2603.15532».exists_exterior_cone_asymptotic`
* `Papers.«arxiv-2603.15532».analytic_curve_separation_asymptotic`

## Source correspondence

* `Separation_Loj_8.tex`, Section `\label{Section3}`
  (lines 280–281).
-/

public section

open Filter HahnSeries Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Exterior Cone Bounds and Weierstrass Box Membership -/

private theorem exists_Ioo_of_eventually_nhdsGT {P : ℝ → Prop} (h : ∀ᶠ t : ℝ in 𝓝[>] 0, P t) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, P t := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, hδ, fun t ht ↦ hb ?_ ht.1⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2

private theorem setDist_le_setDist_inter_left {f g : ℝ → ℝ → ℝ}
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) (p : ℝ × ℝ) :
    setDist p (zeroLocus2D f) ≤ setDist p (zeroLocus2D f ∩ zeroLocus2D g) :=
  le_setDist_of_forall_mem ⟨(0, 0), show (0, 0) ∈ zeroLocus2D f ∩ zeroLocus2D g from ⟨hf0, hg0⟩⟩
    fun _ hq ↦ setDist_le_dist_of_mem hq.1

private theorem setDist_le_setDist_inter_right {f g : ℝ → ℝ → ℝ}
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) (p : ℝ × ℝ) :
    setDist p (zeroLocus2D g) ≤ setDist p (zeroLocus2D f ∩ zeroLocus2D g) :=
  le_setDist_of_forall_mem ⟨(0, 0), show (0, 0) ∈ zeroLocus2D f ∩ zeroLocus2D g from ⟨hf0, hg0⟩⟩
    fun _ hq ↦ setDist_le_dist_of_mem hq.2

private theorem sum_setDist_le_two_inter_rpow_one {f g : ℝ → ℝ → ℝ}
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) (p : ℝ × ℝ) :
    setDist p (zeroLocus2D f) + setDist p (zeroLocus2D g) ≤
      2 * setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  linarith [setDist_le_setDist_inter_left hf0 hg0 p, setDist_le_setDist_inter_right hf0 hg0 p]

private theorem exists_linear_bound_on_finset {R : Finset PuiseuxSeries}
    {β_eval : PuiseuxSeries → ℝ → ℝ}
    (hord : ∀ γ ∈ R, (1 : WithTop ℚ) ≤ puiseuxOrder γ)
    (hconv : ∀ γ ∈ R,
      ∃ hg : Real.IsPuiseuxAtZero (β_eval γ), toPuiseuxOfConv (β_eval γ) hg = γ) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧
      ∀ γ ∈ R, ∀ y ∈ Ioo 0 δ, |β_eval γ y| ≤ M * y := by
  classical
  have h_each : ∀ γ : R, ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ y ∈ Ioo 0 δ, |β_eval γ.1 y| ≤ C * y := by
    rintro ⟨γ, hγ⟩
    obtain ⟨hg, heq⟩ := hconv γ hγ
    exact (hasPuiseuxOrderAsymptotic_toPuiseuxOfConv (β_eval γ) hg).exists_abs_le_linear
      (heq.symm ▸ hord γ hγ)
  choose C_g δ_g _ hδ_g hb_g using h_each
  let M : ℝ := R.attach.fold max 0 C_g
  have hM0 : 0 ≤ M := (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
  let δ : ℝ := if h : R.Nonempty then R.attach.inf' h.attach δ_g else 1
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h.attach).mpr fun x _ ↦ hδ_g x
    · exact one_pos
  refine ⟨M, δ, hM0, hδ, fun γ hγ y hy ↦ ?_⟩
  let x : R := ⟨γ, hγ⟩
  have hδ_le : δ ≤ δ_g x := by
    dsimp only [δ]
    split_ifs with h
    · exact Finset.inf'_le δ_g (Finset.mem_attach _ x)
    · exact absurd ⟨γ, hγ⟩ h
  have hC_le : C_g x ≤ M :=
    (Finset.le_fold_max (C_g x)).mpr (Or.inr ⟨x, Finset.mem_attach _ x, le_rfl⟩)
  exact (hb_g x y ⟨hy.1, hy.2.trans_le hδ_le⟩).trans
    (mul_le_mul_of_nonneg_right hC_le hy.1.le)

/-- Outside the Weierstrass cone `|x| ≤ M |y|`, the separation Łojasiewicz asymptotic holds with
exact exponent `1` along `2 * M * |y| ≤ |x|`. -/
theorem exists_exterior_cone_asymptotic {f g : ℝ → ℝ → ℝ} {m_f : ℕ}
    (hf : IsMiniRegularInX f m_f) (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) :
    ∃ M C₁ r_cone : ℝ, 1 ≤ M ∧ 0 < C₁ ∧ C₁ ≤ 2 ∧ 0 < r_cone ∧
      ∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ r_cone → 2 * M * |p.2| ≤ |p.1| →
        C₁ * setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ (1 : ℝ) ≤
          setDist p (zeroLocus2D f) + setDist p (zeroLocus2D g) ∧
        setDist p (zeroLocus2D f) + setDist p (zeroLocus2D g) ≤
          2 * setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ (1 : ℝ) := by
  let f_neg : ℝ → ℝ → ℝ := reflectY f
  have hf_neg : IsMiniRegularInX f_neg m_f := hf.reflectY
  have hf_neg0 : f_neg 0 0 = 0 := by simp [f_neg, hf0]
  obtain ⟨β_pos, δ_pos, _, hδ_pos, _, hconv_pos, _, _, _, hf_box_pos, hslice_pos⟩ :=
    exists_miniRegular_weierstrass_box hf hf0
  obtain ⟨β_neg, δ_neg, _, hδ_neg, _, hconv_neg, _, _, _, hf_box_neg, _⟩ :=
    exists_miniRegular_weierstrass_box hf_neg hf_neg0
  obtain ⟨M_pos, δ_lin_pos, _, hδ_lin_pos, hlin_pos⟩ :=
    exists_linear_bound_on_finset
      (fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf hβ) hconv_pos
  obtain ⟨M_neg, δ_lin_neg, _, hδ_lin_neg, hlin_neg⟩ :=
    exists_linear_bound_on_finset
      (fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf_neg hβ) hconv_neg
  let M : ℝ := max 1 (max M_pos M_neg)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos_le : M_pos ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_neg_le : M_neg ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let δ_box : ℝ := min (min δ_pos δ_lin_pos) (min δ_neg δ_lin_neg)
  have hδ_box : 0 < δ_box := lt_min (lt_min hδ_pos hδ_lin_pos) (lt_min hδ_neg hδ_lin_neg)
  have hcone_f : ∀ z ∈ zeroLocus2D f, |z.1| < δ_box → |z.2| < δ_box → |z.1| ≤ M * |z.2| := by
    intro z hz hz1 hz2
    rcases lt_trichotomy z.2 0 with hz_neg | hz0 | hz_pos
    · have hy_pos : 0 < -z.2 := neg_pos.mpr hz_neg
      have hy_abs : |-z.2| < δ_box := by simpa using hz2
      rw [abs_of_pos hy_pos] at hy_abs
      have hy_δ : -z.2 < δ_neg :=
        hy_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hy_lin : -z.2 < δ_lin_neg :=
        hy_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hz1_δ : |z.1| < δ_neg :=
        hz1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hfn0 : f_neg z.1 (-z.2) = 0 := by
        dsimp only [f_neg]
        rw [reflectY_apply, neg_neg]
        exact hz
      obtain ⟨γ, hγ, hz1_eq⟩ := (hf_box_neg z.1 (-z.2) hz1_δ hy_pos hy_δ).mp hfn0
      rw [hz1_eq, abs_of_neg hz_neg]
      exact (hlin_neg γ hγ (-z.2) ⟨hy_pos, hy_lin⟩).trans
        (mul_le_mul_of_nonneg_right hM_neg_le hy_pos.le)
    · have hz1_δ : |z.1| < δ_pos :=
        hz1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hz0' : f z.1 0 = 0 := by
        have hz' : f z.1 z.2 = 0 := hz
        rwa [hz0] at hz'
      have hz1_0 : z.1 = 0 := (hslice_pos z.1 hz1_δ).mp hz0'
      simp [hz1_0, hz0]
    · have hy_pos_abs : |z.2| = z.2 := abs_of_pos hz_pos
      have hy_δ : z.2 < δ_pos :=
        (hy_pos_abs ▸ hz2).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hy_lin : z.2 < δ_lin_pos :=
        (hy_pos_abs ▸ hz2).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hz1_δ : |z.1| < δ_pos :=
        hz1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      obtain ⟨γ, hγ, hz1_eq⟩ := (hf_box_pos z.1 z.2 hz1_δ hz_pos hy_δ).mp hz
      rw [hz1_eq, hy_pos_abs]
      exact (hlin_pos γ hγ z.2 ⟨hz_pos, hy_lin⟩).trans
        (mul_le_mul_of_nonneg_right hM_pos_le hz_pos.le)
  let C₁ : ℝ := 1 / (3 * (1 + M))
  have hC₁ : 0 < C₁ := by positivity
  have hC₁_le_1 : C₁ ≤ 1 := by dsimp only [C₁]; rw [div_le_one (by linarith)]; linarith
  let r_cone : ℝ := min (1 / 2) (δ_box / 3)
  have hr_cone : 0 < r_cone := lt_min (by norm_num) (div_pos hδ_box (by norm_num))
  refine ⟨M, C₁, r_cone, hM1, hC₁, by linarith, hr_cone, fun p hp hsec ↦ ?_⟩
  have hp_box : ‖euclidPt p‖ ≤ δ_box / 3 := hp.trans (min_le_right _ _)
  have hp1_le_norm : |p.1| ≤ ‖euclidPt p‖ := by
    simpa using abs_sub_le_euclidPt_dist_fst p (0, 0)
  have hp2_le_norm : |p.2| ≤ ‖euclidPt p‖ := by
    simpa using abs_sub_le_euclidPt_dist_snd p (0, 0)
  have hnorm_le_32 : ‖euclidPt p‖ ≤ (3 / 2) * |p.1| := by
    have hp2_half : |p.2| ≤ (1 / 2) * |p.1| := by nlinarith [abs_nonneg p.2]
    calc ‖euclidPt p‖ = dist (euclidPt p) (euclidPt (0, 0)) := by simp
      _ ≤ |p.1 - 0| + |p.2 - 0| := euclidPt_dist_le_abs_add_abs _ _
      _ = |p.1| + |p.2| := by simp
      _ ≤ (3 / 2) * |p.1| := by linarith
  have hdist_f : C₁ * ‖euclidPt p‖ ≤ setDist p (zeroLocus2D f) := by
    refine le_setDist_of_forall_mem ⟨(0, 0), show (0, 0) ∈ zeroLocus2D f from hf0⟩ fun z hz ↦ ?_
    by_cases hz1 : δ_box ≤ |z.1|
    · calc C₁ * ‖euclidPt p‖ ≤ 1 * ‖euclidPt p‖ :=
            mul_le_mul_of_nonneg_right hC₁_le_1 (norm_nonneg _)
        _ ≤ δ_box - |p.1| := by linarith
        _ ≤ |z.1| - |p.1| := by linarith
        _ ≤ |p.1 - z.1| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub z.1 p.1
        _ ≤ dist (euclidPt p) (euclidPt z) := abs_sub_le_euclidPt_dist_fst p z
    · push Not at hz1
      by_cases hz2 : δ_box ≤ |z.2|
      · calc C₁ * ‖euclidPt p‖ ≤ 1 * ‖euclidPt p‖ :=
              mul_le_mul_of_nonneg_right hC₁_le_1 (norm_nonneg _)
          _ ≤ δ_box - |p.2| := by linarith
          _ ≤ |z.2| - |p.2| := by linarith
          _ ≤ |p.2 - z.2| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub z.2 p.2
          _ ≤ dist (euclidPt p) (euclidPt z) := abs_sub_le_euclidPt_dist_snd p z
      · push Not at hz2
        have hzc : |z.1| ≤ M * |z.2| := hcone_f z hz hz1 hz2
        have hd1 : |p.1| - |z.1| ≤ dist (euclidPt p) (euclidPt z) :=
          (abs_sub_abs_le_abs_sub p.1 z.1).trans (abs_sub_le_euclidPt_dist_fst p z)
        have hd2 : |z.2| - |p.2| ≤ dist (euclidPt p) (euclidPt z) :=
          (abs_sub_abs_le_abs_sub z.2 p.2).trans
            (abs_sub_comm p.2 z.2 ▸ abs_sub_le_euclidPt_dist_snd p z)
        have hM0 : 0 ≤ M := zero_le_one.trans hM1
        have hmul2 : M * (|z.2| - |p.2|) ≤ M * dist (euclidPt p) (euclidPt z) :=
          mul_le_mul_of_nonneg_left hd2 hM0
        have hcomb : (1 / 3) * ‖euclidPt p‖ ≤ (1 + M) * dist (euclidPt p) (euclidPt z) := by
          nlinarith
        dsimp only [C₁]
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' (by linarith : (0 : ℝ) < 3 * (1 + M))]
        linarith
  have hd_inter_le_norm : setDist p (zeroLocus2D f ∩ zeroLocus2D g) ≤ ‖euclidPt p‖ := by
    simpa using setDist_le_dist_of_mem (p := p)
      (show (0, 0) ∈ zeroLocus2D f ∩ zeroLocus2D g from ⟨hf0, hg0⟩)
  rw [Real.rpow_one]
  refine ⟨?_, by simpa [Real.rpow_one] using sum_setDist_le_two_inter_rpow_one hf0 hg0 p⟩
  calc C₁ * setDist p (zeroLocus2D f ∩ zeroLocus2D g)
      ≤ C₁ * ‖euclidPt p‖ := mul_le_mul_of_nonneg_left hd_inter_le_norm hC₁.le
    _ ≤ setDist p (zeroLocus2D f) := hdist_f
    _ ≤ setDist p (zeroLocus2D f) + setDist p (zeroLocus2D g) :=
        le_add_of_nonneg_right (setDist_nonneg _ _)

private theorem analyticAt_rpow_const_of_pos {c a : ℝ} (hc : 0 < c) :
    AnalyticAt ℝ (fun x : ℝ ↦ x ^ a) c := by
  have hpow : AnalyticAt ℝ (fun x : ℝ ↦ c ^ a * (1 + (x - c) / c) ^ a) c :=
    analyticAt_const.fun_mul
      ((Real.one_add_rpow_hasFPowerSeriesAt_zero (a := a)).analyticAt.comp_of_eq
        ((analyticAt_id.sub analyticAt_const).fun_div analyticAt_const hc.ne') (by simp))
  refine hpow.congr (eventually_of_mem (Ioi_mem_nhds hc) fun x hx ↦ ?_)
  dsimp only
  rw [show 1 + (x - c) / c = x / c by field_simp [hc.ne']; ring,
    Real.div_rpow hx.le hc.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc a).ne']

/-- Any convergent real Puiseux root `φ` of order `≥ 1` belonging to `realPuiseuxRoots f` lies
eventually in `zeroLocus2D f` along `(φ s, s)` as `s → 0⁺`. -/
theorem mem_weierstrass_zeroLocus_of_mem_realPuiseuxRoots {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0)
    {φ : ℝ → ℝ} (hφ : Real.IsPuiseuxAtZero φ)
    (hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ))
    (hmem : toPuiseuxOfConv φ hφ ∈ realPuiseuxRoots f) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (φ s, s) ∈ zeroLocus2D f := by
  obtain ⟨β_eval, δ₀, _, hδ₀, _, hconv, _, _, _, hbox, _⟩ :=
    exists_miniRegular_weierstrass_box hf hf0
  obtain ⟨hγ_puis, hγ_conv⟩ := hconv (toPuiseuxOfConv φ hφ) hmem
  have hev_eq : φ =ᶠ[𝓝[>] 0] β_eval (toPuiseuxOfConv φ hφ) :=
    (toPuiseuxOfConv_eq_iff hφ hγ_puis).mp hγ_conv.symm
  obtain ⟨M, δ_lin, _, hδ_lin, hlin⟩ :=
    (hasPuiseuxOrderAsymptotic_toPuiseuxOfConv φ hφ).exists_abs_le_linear hord1
  have hlt_δ₀ : ∀ᶠ s : ℝ in 𝓝[>] 0, s < min δ₀ (min δ_lin (δ₀ / (M + 1))) :=
    eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (lt_min hδ₀ (lt_min hδ_lin (div_pos hδ₀ (by positivity)))))
  filter_upwards [hev_eq, hlt_δ₀, self_mem_nhdsWithin] with s hs_eq hs_lt hs_pos
  have hs_δ₀ : s < δ₀ := hs_lt.trans_le (min_le_left _ _)
  have hs_lin : s < δ_lin := hs_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs_div : s < δ₀ / (M + 1) :=
    hs_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hM_lt : (M + 1) * s < δ₀ := (lt_div_iff₀' (by positivity : (0 : ℝ) < M + 1)).mp hs_div
  have hφ_abs : |φ s| < δ₀ := by
    have := hlin s ⟨hs_pos, hs_lin⟩
    nlinarith [hs_pos]
  exact (hbox (φ s) s hφ_abs hs_pos hs_δ₀).mpr ⟨_, hmem, hs_eq⟩

/-! ### 2. Analytic Curve Separation Asymptotic -/

/-- **Analytic curve separation asymptotic (`Separation_Loj_8.tex`, lines 280–281)**:
along any real analytic curve $\gamma : (\mathbb{R}, 0) \to (\mathbb{R}^2, 0)$ passing through the
origin and not eventually contained in $V_f \cap V_g$ on $\mathcal{N}_>(0)$, there exists a
rational number $1 \le \ell \le \max\{\mathscr{L}_+(V_f, V_g), \mathscr{L}_-(V_f, V_g)\}$ such
that $d(\gamma(t), V_f) + d(\gamma(t), V_g) \asymp d(\gamma(t), V_f \cap V_g)^\ell$ as
$t \to 0^+$. -/
theorem analytic_curve_separation_asymptotic {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {γ : ℝ → ℝ × ℝ} (hγ : AnalyticAt ℝ γ 0) (hγ0 : γ 0 = (0, 0))
    (hnot_in : ¬ ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ zeroLocus2D f ∩ zeroLocus2D g) :
    ∃ ℓ : ℚ, 1 ≤ ℓ ∧
      ℓ ≤ max (separationLojasiewiczPlus f g) (separationLojasiewiczMinus f g) ∧
      ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
        ∀ t ∈ Ioo 0 δ,
          C₁ * setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ) ≤
            setDist (γ t) (zeroLocus2D f) + setDist (γ t) (zeroLocus2D g) ∧
          setDist (γ t) (zeroLocus2D f) + setDist (γ t) (zeroLocus2D g) ≤
            C₂ * setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ) := by
  classical
  let x : ℝ → ℝ := fun t ↦ (γ t).1
  let y : ℝ → ℝ := fun t ↦ (γ t).2
  have hx : AnalyticAt ℝ x 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (γ 0) |>.comp hγ
  have hy : AnalyticAt ℝ y 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (γ 0) |>.comp hγ
  have hy0 : y 0 = 0 := congrArg Prod.snd hγ0
  have hL1 : 1 ≤ max (separationLojasiewiczPlus f g) (separationLojasiewiczMinus f g) :=
    (one_le_separationLojasiewiczPlus f g).trans (le_max_left _ _)
  obtain ⟨M, C_cone, r_cone, hM1, hC_cone, hC_cone_le, hr_cone, hcone⟩ :=
    exists_exterior_cone_asymptotic hf hf0 hg0
  have hγ_norm : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖euclidPt (γ t)‖ ≤ r_cone := by
    have hcont : ContinuousAt (fun t ↦ ‖euclidPt (γ t)‖) 0 := by
      have hsub : ContinuousAt (fun t ↦ dist (euclidPt (γ t)) (euclidPt (0, 0))) 0 := by
        have hcomp : ContinuousAt (fun t ↦ Real.sqrt ((x t - 0) ^ 2 + (y t - 0) ^ 2)) 0 :=
          ((hx.continuousAt.sub continuousAt_const).pow 2 |>.add
            ((hy.continuousAt.sub continuousAt_const).pow 2)).sqrt
        refine hcomp.congr (Eventually.of_forall fun t ↦ ?_)
        exact (euclidPt_dist (γ t) (0, 0)).symm
      exact hsub.congr (Eventually.of_forall fun t ↦ by simp [dist_eq_norm])
    have hzero_val : (fun t ↦ ‖euclidPt (γ t)‖) 0 < r_cone := by simpa [hγ0] using hr_cone
    exact eventually_nhdsWithin_of_eventually_nhds
      ((hcont.eventually (Iio_mem_nhds hzero_val)).mono fun _ ht ↦ ht.le)
  by_cases hy_zero : y =ᶠ[𝓝 0] 0
  · have hy_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, y t = 0 := eventually_nhdsWithin_of_eventually_nhds hy_zero
    obtain ⟨δ, hδ, hδ_prop⟩ := exists_Ioo_of_eventually_nhdsGT (hγ_norm.and hy_ev)
    refine ⟨1, le_rfl, hL1, C_cone, 2, δ, hC_cone, hC_cone_le, hδ, fun t ht ↦ ?_⟩
    obtain ⟨ht_norm, ht_y0⟩ := hδ_prop t ht
    rw [Rat.cast_one]
    refine hcone (γ t) ht_norm ?_
    change 2 * M * |y t| ≤ |x t|
    rw [ht_y0, abs_zero, mul_zero]; exact abs_nonneg _
  · obtain ⟨n, u, hu, hu0, hy_eq⟩ :=
      (hy.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hy_zero
    have hn_pos : 0 < n := by
      by_contra hn0; push Not at hn0
      have h0 : n = 0 := Nat.eq_zero_of_le_zero hn0
      subst h0
      have hy0' : y 0 = u 0 := by simpa using hy_eq.self_of_nhds
      exact hu0 (hy0'.symm.trans hy0)
    let σ : ℝ := if 0 < u 0 then 1 else -1
    have hσ_sq : σ * σ = 1 := by dsimp only [σ]; split_ifs <;> norm_num
    let w : ℝ → ℝ := fun t ↦ σ * u t
    have hw : AnalyticAt ℝ w 0 := analyticAt_const.fun_mul hu
    have hw0 : 0 < w 0 := by
      dsimp only [w, σ]; split_ifs with hu_pos
      · rwa [one_mul]
      · have hu_neg : u 0 < 0 := lt_of_le_of_ne (not_lt.mp hu_pos) hu0
        linarith
    let a_exp : ℝ := (n : ℝ)⁻¹
    let h_w : ℝ → ℝ := fun t ↦ (w t) ^ a_exp
    have hh_w : AnalyticAt ℝ h_w 0 := (analyticAt_rpow_const_of_pos hw0).comp_of_eq hw rfl
    let s_fun : ℝ → ℝ := fun t ↦ t * h_w t
    have hs_an : AnalyticAt ℝ s_fun 0 := analyticAt_id.fun_mul hh_w
    have hs0 : s_fun 0 = 0 := by simp [s_fun]
    have hs_deriv : HasDerivAt s_fun (h_w 0) 0 := by
      have hm : HasDerivAt (fun t ↦ t * h_w t) (1 * h_w 0 + 0 * deriv h_w 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul hh_w.differentiableAt.hasDerivAt
      simpa [s_fun] using hm
    have hs_deriv_eq : deriv s_fun 0 = h_w 0 := hs_deriv.deriv
    have hs_deriv_ne : deriv s_fun 0 ≠ 0 := by
      rw [hs_deriv_eq]; exact (Real.rpow_pos_of_pos hw0 _).ne'
    let hs_strict : HasStrictDerivAt s_fun (deriv s_fun 0) 0 := hs_an.hasStrictDerivAt
    let τ : ℝ → ℝ := hs_strict.localInverse s_fun (deriv s_fun 0) 0 hs_deriv_ne
    have hτ_an : AnalyticAt ℝ τ 0 := hs0 ▸ hs_an.analyticAt_localInverse hs_deriv_ne
    have hleft : ∀ᶠ t : ℝ in 𝓝 0, τ (s_fun t) = t :=
      hs_strict.eventually_left_inverse hs_deriv_ne
    have hτ0 : τ 0 = 0 := by simpa [hs0] using hleft.self_of_nhds
    let φ : ℝ → ℝ := fun s ↦ x (τ (s ^ a_exp))
    have hxτ : AnalyticAt ℝ (x ∘ τ) 0 := hx.comp_of_eq hτ_an hτ0
    have hφ : Real.IsPuiseuxAtZero φ := by
      refine ⟨n, hn_pos, 0, x ∘ τ, hxτ, eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_⟩
      have hr_pow : (r ^ n) ^ a_exp = r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        rw [show (n : ℝ) * a_exp = 1 from mul_inv_cancel₀ hn_ne, Real.rpow_one]
      dsimp only [φ, Function.comp_def]; rw [hr_pow, zpow_zero, one_mul]
    let s_pow : ℝ → ℝ := fun t ↦ (s_fun t) ^ n
    have hw_pos_nhd : ∀ᶠ t : ℝ in 𝓝 0, 0 < w t := hw.continuousAt.eventually (Ioi_mem_nhds hw0)
    have hs_fun_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < s_fun t := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hw_pos_nhd, self_mem_nhdsWithin]
        with t hwt ht0
      exact mul_pos ht0 (Real.rpow_pos_of_pos hwt _)
    have hs_pow_tendsto : Tendsto s_pow (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : ContinuousAt s_pow 0 := hs_an.continuousAt.pow n
        have hs0' : s_pow 0 = 0 := by simp [s_pow, hs0, zero_pow hn_pos.ne']
        exact (hs0' ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
      · exact hs_fun_pos.mono fun _ ht ↦ pow_pos ht n
    have hγ_eq_s_pow : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t = (φ (s_pow t), σ * s_pow t) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hy_eq.and (hleft.and hw_pos_nhd)),
        hs_fun_pos] with t ⟨hyt, hτt, hwt⟩ hst
      have hs_inv : (s_pow t) ^ a_exp = s_fun t := by
        dsimp only [s_pow]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hst.le]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        rw [show (n : ℝ) * a_exp = 1 from mul_inv_cancel₀ hn_ne, Real.rpow_one]
      have hφ_eq : φ (s_pow t) = x t := by dsimp only [φ]; rw [hs_inv, hτt]
      have hs_pow_eq : s_pow t = t ^ n * w t := by
        dsimp only [s_pow, s_fun, h_w]
        rw [mul_pow, ← Real.rpow_natCast ((w t) ^ a_exp), ← Real.rpow_mul hwt.le]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        rw [show a_exp * (n : ℝ) = 1 from inv_mul_cancel₀ hn_ne, Real.rpow_one]
      have hyt_eq : σ * s_pow t = y t := by
        rw [hs_pow_eq, hyt, smul_eq_mul, sub_zero]
        dsimp only [w]
        calc σ * (t ^ n * (σ * u t)) = (σ * σ) * (t ^ n * u t) := by ring
          _ = t ^ n * u t := by rw [hσ_sq, one_mul]
      ext <;> [exact hφ_eq.symm; exact hyt_eq.symm]
    by_cases hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ)
    · have hnot_in_push : ¬ ∀ᶠ s : ℝ in 𝓝[>] 0, (φ s, σ * s) ∈ zeroLocus2D f ∩ zeroLocus2D g := by
        intro hev
        apply hnot_in
        filter_upwards [hγ_eq_s_pow, hs_pow_tendsto.eventually hev] with t hgt hmem
        rwa [hgt]
      by_cases hu_pos : 0 < u 0
      · have hσ1 : σ = 1 := by simp [σ, hu_pos]
        have hnot_roots : toPuiseuxOfConv φ hφ ∉
            ((by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) :
              Finset PuiseuxSeries) := by
          intro hmem
          rw [Finset.mem_inter] at hmem
          apply hnot_in_push
          filter_upwards [mem_weierstrass_zeroLocus_of_mem_realPuiseuxRoots hf hf0 hφ hord1 hmem.1,
            mem_weierstrass_zeroLocus_of_mem_realPuiseuxRoots hg hg0 hφ hord1 hmem.2]
            with s hsf hsg
          simpa [hσ1] using And.intro hsf hsg
        obtain ⟨hℓ1, C₁, C₂, δ_s, hC₁, hC₁₂, hδ_s, hb_s⟩ :=
          arc_separation_asymptotic hf hg hf0 hg0 hφ hord1 hnot_roots
        let ℓ := arcSeparationExp (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f) (realPuiseuxRoots g)
          (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g)
        have hℓ_le : ℓ ≤ max (separationLojasiewiczPlus f g) (separationLojasiewiczMinus f g) :=
          (puiseuxSeparationExp_eq_max hf hg hf0 hg0).2.1 (toPuiseuxOfConv φ hφ) hord1
            (isRealPuiseux_toPuiseuxOfConv φ hφ)
        have hs_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, s_pow t ∈ Ioo 0 δ_s :=
          hs_pow_tendsto.eventually (Ioo_mem_nhdsGT hδ_s)
        obtain ⟨δ, hδ, hδ_prop⟩ := exists_Ioo_of_eventually_nhdsGT (hγ_eq_s_pow.and hs_lt)
        refine ⟨ℓ, hℓ1, hℓ_le, C₁, C₂, δ, hC₁, hC₁₂, hδ, fun t ht ↦ ?_⟩
        obtain ⟨hγt, hst⟩ := hδ_prop t ht
        rw [hγt, hσ1, one_mul]
        exact hb_s (s_pow t) hst
      · have hσm1 : σ = -1 := by simp [σ, hu_pos]
        have hnot_roots : toPuiseuxOfConv φ hφ ∉
            ((by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) :
              Finset PuiseuxSeries) := by
          intro hmem
          rw [Finset.mem_inter] at hmem
          apply hnot_in_push
          have hmf := mem_weierstrass_zeroLocus_of_mem_realPuiseuxRoots
            hf.reflectY (by simp [hf0]) hφ hord1 hmem.1
          have hmg := mem_weierstrass_zeroLocus_of_mem_realPuiseuxRoots
            hg.reflectY (by simp [hg0]) hφ hord1 hmem.2
          refine (hmf.and hmg).mono fun s ⟨hsf, hsg⟩ ↦ ?_
          have hsf' : f (φ s) (-s) = 0 := by
            change reflectY f (φ s) s = 0 at hsf; rwa [reflectY_apply] at hsf
          have hsg' : g (φ s) (-s) = 0 := by
            change reflectY g (φ s) s = 0 at hsg; rwa [reflectY_apply] at hsg
          rw [hσm1, neg_one_mul]
          exact ⟨hsf', hsg'⟩
        obtain ⟨hℓ1, C₁, C₂, δ_s, hC₁, hC₁₂, hδ_s, hb_s⟩ :=
          arc_separation_asymptotic_reflectY hf hg hf0 hg0 hφ hord1 hnot_roots
        let ℓ := arcSeparationExp (toPuiseuxOfConv φ hφ)
          (realPuiseuxRoots (reflectY f)) (realPuiseuxRoots (reflectY g))
          (by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g))
        have hℓ_le : ℓ ≤ max (separationLojasiewiczPlus f g) (separationLojasiewiczMinus f g) :=
          (puiseuxSeparationExp_eq_max hf hg hf0 hg0).2.2.1 (toPuiseuxOfConv φ hφ) hord1
            (isRealPuiseux_toPuiseuxOfConv φ hφ)
        have hs_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, s_pow t ∈ Ioo 0 δ_s :=
          hs_pow_tendsto.eventually (Ioo_mem_nhdsGT hδ_s)
        obtain ⟨δ, hδ, hδ_prop⟩ := exists_Ioo_of_eventually_nhdsGT (hγ_eq_s_pow.and hs_lt)
        refine ⟨ℓ, hℓ1, hℓ_le, C₁, C₂, δ, hC₁, hC₁₂, hδ, fun t ht ↦ ?_⟩
        obtain ⟨hγt, hst⟩ := hδ_prop t ht
        rw [hγt, hσm1, neg_one_mul]
        exact hb_s (s_pow t) hst
    · push Not at hord1
      have hφ_ne : toPuiseuxOfConv φ hφ ≠ 0 := by
        intro h0; rw [h0, puiseuxOrder_zero] at hord1; exact not_lt_of_ge le_top hord1
      obtain ⟨q, hq⟩ := exists_puiseuxOrder_eq_coe hφ_ne
      have hq_lt_1 : q < 1 := WithTop.coe_lt_coe.mp (hq ▸ hord1)
      obtain ⟨A₁, _, δ_φ, hA₁, _, hδ_φ, hb_φ⟩ :=
        (hasPuiseuxOrderAsymptotic_toPuiseuxOfConv φ hφ).2 q hq
      let ε : ℝ := 1 - (q : ℝ)
      have hε_pos : 0 < ε := sub_pos.mpr (by exact_mod_cast hq_lt_1)
      have h_cone_s : ∀ᶠ s : ℝ in 𝓝[>] 0, 2 * M * |σ * s| ≤ |φ s| := by
        have h_rpow_tend : Tendsto (fun s : ℝ ↦ s ^ ε) (𝓝[>] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun s : ℝ ↦ s ^ ε) 0 :=
            continuousAt_id.rpow_const (Or.inr hε_pos.le)
          simpa [Real.zero_rpow hε_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h_small : ∀ᶠ s : ℝ in 𝓝[>] 0, s ^ ε < A₁ / (2 * M) :=
          h_rpow_tend.eventually (Iio_mem_nhds (div_pos hA₁ (by positivity)))
        filter_upwards [Ioo_mem_nhdsGT hδ_φ, h_small] with s hs_φ hs_eps
        have hφ_lo : A₁ * s ^ (q : ℝ) ≤ |φ s| := (hb_φ s hs_φ).1
        have hs_eq : s = s ^ (q : ℝ) * s ^ ε := by
          rw [← Real.rpow_add hs_φ.1, add_sub_cancel, Real.rpow_one]
        have hσ_abs : |σ * s| = s := by
          have h1 : |σ| = 1 := by dsimp only [σ]; split_ifs <;> simp
          rw [abs_mul, h1, one_mul, abs_of_pos hs_φ.1]
        rw [hσ_abs]
        calc 2 * M * s = 2 * M * (s ^ (q : ℝ) * s ^ ε) := by conv_lhs => rw [hs_eq]
          _ = (2 * M * s ^ ε) * s ^ (q : ℝ) := by ring
          _ ≤ A₁ * s ^ (q : ℝ) := mul_le_mul_of_nonneg_right
              ((lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * M)).mp hs_eps).le
              (Real.rpow_pos_of_pos hs_φ.1 _).le
          _ ≤ |φ s| := hφ_lo
      obtain ⟨δ, hδ, hδ_prop⟩ := exists_Ioo_of_eventually_nhdsGT
        (hγ_norm.and (hγ_eq_s_pow.and (hs_pow_tendsto.eventually h_cone_s)))
      refine ⟨1, le_rfl, hL1, C_cone, 2, δ, hC_cone, hC_cone_le, hδ, fun t ht ↦ ?_⟩
      obtain ⟨ht_norm, hγt, hcone_t⟩ := hδ_prop t ht
      rw [Rat.cast_one]
      refine hcone (γ t) ht_norm ?_
      simpa [hγt] using hcone_t

end Papers.arxiv_2603_15532
