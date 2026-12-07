module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Hernández, Joan Mateu, Laura Prat,
   "Uniform $L^2$-bounds for the $n$-th Calderón commutator on Lipschitz graphs",
   arXiv:2610.20489, https://arxiv.org/abs/2610.20489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20489.ContourExtraction

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The Weak-$L^2$ Principal-Value Calderón Commutator Operator and Corollary 9

This module formalizes the weak-$L^2$ operator construction in Section 2.2 (lines 311–334) and
**Corollary 9** (`cor:principle`, Section 5) of Hernández, Mateu, and Prat (`arXiv:2610.20489v3`):

* Density of $C_c^\infty(\mathbb{R})$ in $L^2(\mathbb{R})$ via smooth bump-function mollification
  (`exists_isTestFunction_approx_L2`) and Riesz representation of bounded bilinear forms on
  $C_c^\infty(\mathbb{R}) \times C_c^\infty(\mathbb{R})$ (`exists_unique_op_of_testBilinear`).
* The $n$-th Calderón commutator operator $T_{A, n} \in \mathcal{B}(L^2(\mathbb{R}))$
  (`calderonOp`), satisfying $\langle T_{A, n} f, g \rangle = t_n(f, g)$ on
  $C_c^\infty(\mathbb{R})$, $T_{A, n} = 0$ when $\|A'\|_\infty = 0$, and
  $T_{c A, n} = c^n T_{A, n}$ for $c > 0$.
* **Corollary 9** (`cor:principle`, `opNorm_calderonOp_le_contourIntegral`): for any positively
  oriented piecewise $C^1$ Jordan curve $\Gamma \subset \mathbb{C} \setminus [-1, 1]$ enclosing
  $[-1, 1]$ with $\sup_{\lambda \in \Gamma} M(\lambda) \le M_{\mathrm{bound}}$,
  $$\|T_{A, n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})}
  \le \frac{C_{M_{\mathrm{bound}}}}{2\pi} \int_\Gamma \frac{|\lambda|^n}{d_\lambda}\,|d\lambda|.$$
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_20489

/-! ### 1. Density of $C_c^\infty(\mathbb{R})$ in $L^2(\mathbb{R})$ and Riesz Extension -/

/-- Density of $C_c^\infty(\mathbb{R})$ in $L^2(\mathbb{R})$ (Section 2.1, line 206). -/
theorem exists_isTestFunction_approx_L2 (f : Lp ℂ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℂ, ∃ (hφ : IsTestFunction φ), ‖hφ.toLp - f‖ ≤ ε := by
  obtain ⟨h, hh_supp, hfh, hh_cont, _⟩ := MemLp.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Lp.memLp f) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨R, hRpos, hR⟩ := hh_supp.exists_pos_le_norm
  let K : Set ℝ := Set.Icc (-R - 1) (R + 1)
  let K2 : Set ℝ := Set.Icc (-R - 2) (R + 2)
  have huc : UniformContinuousOn h K2 :=
    isCompact_Icc.uniformContinuousOn_of_continuous hh_cont.continuousOn
  let Cvol : ℝ := Real.sqrt (2 * R + 2) + 1
  have hCvol_pos : 0 < Cvol := by positivity
  let η : ℝ := (ε / 2) / Cvol
  have hη_pos : 0 < η := div_pos (half_pos hε) hCvol_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := half_pos hδ_pos
      rIn_lt_rOut := half_lt_self hδ_pos }
  let φ : ℝ → ℂ := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := by
    dsimp only [φ]
    exact (b.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (b.contDiff_normed (n := (⊤ : ℕ∞)))
      (hh_cont.locallyIntegrable (μ := volume))
  have hφ_supp : HasCompactSupport φ := by
    dsimp only [φ]
    exact (b.hasCompactSupport_normed (μ := volume)).convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hh_supp
  let hφ : IsTestFunction φ := ⟨hφ_smooth, hφ_supp⟩
  refine ⟨φ, hφ, ?_⟩
  have hφh_pt : ∀ x : ℝ, ‖φ x - h x‖ ≤ K.indicator (fun _ : ℝ ↦ η) x := by
    intro x
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, ← dist_eq_norm]
      refine b.dist_normed_convolution_le hh_cont.aestronglyMeasurable fun y hy ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hx2 : x ∈ K2 := ⟨by linarith [hxK.1], by linarith [hxK.2]⟩
      have hy2 : y ∈ K2 := ⟨by linarith [hxK.1, (abs_lt.mp hy).1, hδ_le_half],
        by linarith [hxK.2, (abs_lt.mp hy).2, hδ_le_half]⟩
      exact (hδ₀ y hy2 x hx2 (by rw [Real.dist_eq]; exact hy.trans_le hδ_le_δ₀)).le
    · rw [indicator_of_notMem hxK]
      have hx_out : R + 1 < |x| := by
        simp only [K, Set.mem_Icc] at hxK
        by_contra hle; push Not at hle
        exact hxK ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      have hball_zero : ∀ y ∈ Metric.ball x b.rOut, h y = h x := by
        intro y hy
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy
        have hy_gt : R < |y| := by
          have := abs_sub_abs_le_abs_sub x y
          linarith
        have hx_gt : R < |x| := by linarith
        rw [hR y (by simpa [Real.norm_eq_abs] using hy_gt.le),
          hR x (by simpa [Real.norm_eq_abs] using hx_gt.le)]
      have hφx : φ x = h x := b.normed_convolution_eq_right hball_zero
      simp [hφx]
  have hφh_lp : eLpNorm (fun x : ℝ ↦ φ x - h x) 2 volume ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_mono_ae_real (g := K.indicator (fun _ : ℝ ↦ η))
      (hφ_smooth.continuous.sub hh_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall hφh_pt)).trans ?_
    have hK_meas : MeasurableSet K := measurableSet_Icc
    have hvolK : (volume : Measure ℝ) K = ENNReal.ofReal (R + 1 - (-R - 1)) :=
      @Real.volume_Icc (-R - 1) (R + 1)
    rw [eLpNorm_indicator_const (μ := volume) (p := 2) hK_meas.nullMeasurableSet
        (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal hη_pos.le,
      hvolK, ENNReal.ofReal_rpow_of_nonneg (by linarith [hRpos]) (by norm_num),
      ← ENNReal.ofReal_mul hη_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt (R + 1 - (-R - 1)) = Real.sqrt (2 * R + 2) := by congr 1; ring
    rw [hsqrt]
    calc η * Real.sqrt (2 * R + 2)
        ≤ η * Cvol := mul_le_mul_of_nonneg_left (by simp [Cvol]) hη_pos.le
      _ = ε / 2 := div_mul_cancel₀ _ hCvol_pos.ne'
  have hhf_lp : eLpNorm (fun x : ℝ ↦ h x - (f : ℝ → ℂ) x) 2 volume ≤ ENNReal.ofReal (ε / 2) := by
    have heq : eLpNorm (fun x : ℝ ↦ h x - (f : ℝ → ℂ) x) 2 volume =
        eLpNorm ((f : ℝ → ℂ) - h) 2 volume :=
      eLpNorm_congr_norm_ae
        (hh_cont.aestronglyMeasurable.sub (Lp.aestronglyMeasurable f))
        ((Lp.aestronglyMeasurable f).sub hh_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ norm_sub_rev (h x) ((f : ℝ → ℂ) x))
    rw [heq]
    exact hfh
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  have hae_split : ((hφ.toLp - f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      (fun x : ℝ ↦ φ x - h x) + (fun x : ℝ ↦ h x - (f : ℝ → ℂ) x) := by
    filter_upwards [Lp.coeFn_sub hφ.toLp f, hφ.coeFn_toLp] with x h1 h2
    rw [h1]
    simp only [Pi.add_apply, Pi.sub_apply, h2]
    ring
  rw [eLpNorm_congr_ae hae_split]
  calc eLpNorm ((fun x : ℝ ↦ φ x - h x) + (fun x : ℝ ↦ h x - (f : ℝ → ℂ) x)) 2 volume
      ≤ eLpNorm (fun x : ℝ ↦ φ x - h x) 2 volume +
          eLpNorm (fun x : ℝ ↦ h x - (f : ℝ → ℂ) x) 2 volume :=
        eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hφh_lp hhf_lp
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Left additivity of `calderonBilinearForm` on $C_c^\infty(\mathbb{R})$. -/
lemma calderonBilinearForm_add_left (A : ℝ → ℝ) (n : ℕ) (f₁ f₂ g : ℝ → ℂ)
    (hf₁ : IsTestFunction f₁) (hf₂ : IsTestFunction f₂) (hg : IsTestFunction g)
    {L : ℝ≥0} (hA : LipschitzWith L A) :
    calderonBilinearForm A n (fun x ↦ f₁ x + f₂ x) g =
      calderonBilinearForm A n f₁ g + calderonBilinearForm A n f₂ g := by
  simp only [calderonBilinearForm_def, ← mul_add]
  congr 1
  have h1 := integrable_calderonBilinearForm hA n hf₁ hg
  have h2 := integrable_calderonBilinearForm hA n hf₂ hg
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; ring

/-- Left $\mathbb{C}$-homogeneity of `calderonBilinearForm`. -/
lemma calderonBilinearForm_smul_left (A : ℝ → ℝ) (n : ℕ) (c : ℂ) (f g : ℝ → ℂ) :
    calderonBilinearForm A n (fun x ↦ c * f x) g = c * calderonBilinearForm A n f g := by
  simp only [calderonBilinearForm_def]
  have hpull : (∫ p : ℝ × ℝ,
      calderonKernel A n p.1 p.2 * (c * f p.2 * g p.1 - c * f p.1 * g p.2)
      ∂(volume.prod volume)) =
      c * ∫ p : ℝ × ℝ,
        calderonKernel A n p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2) ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    congr 1; ext p; ring
  rw [hpull]; ring

/-- Right additivity of `calderonBilinearForm` on $C_c^\infty(\mathbb{R})$. -/
lemma calderonBilinearForm_add_right (A : ℝ → ℝ) (n : ℕ) (f g₁ g₂ : ℝ → ℂ)
    (hf : IsTestFunction f) (hg₁ : IsTestFunction g₁) (hg₂ : IsTestFunction g₂)
    {L : ℝ≥0} (hA : LipschitzWith L A) :
    calderonBilinearForm A n f (fun x ↦ g₁ x + g₂ x) =
      calderonBilinearForm A n f g₁ + calderonBilinearForm A n f g₂ := by
  simp only [calderonBilinearForm_def, ← mul_add]
  congr 1
  have h1 := integrable_calderonBilinearForm hA n hf hg₁
  have h2 := integrable_calderonBilinearForm hA n hf hg₂
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; ring

/-- Right $\mathbb{C}$-homogeneity of `calderonBilinearForm`. -/
lemma calderonBilinearForm_smul_right (A : ℝ → ℝ) (n : ℕ) (c : ℂ) (f g : ℝ → ℂ) :
    calderonBilinearForm A n f (fun x ↦ c * g x) = c * calderonBilinearForm A n f g := by
  simp only [calderonBilinearForm_def]
  have hpull : (∫ p : ℝ × ℝ,
      calderonKernel A n p.1 p.2 * (f p.2 * (c * g p.1) - f p.1 * (c * g p.2))
      ∂(volume.prod volume)) =
      c * ∫ p : ℝ × ℝ,
        calderonKernel A n p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2) ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    congr 1; ext p; ring
  rw [hpull]; ring

private lemma isTestFunction_add {f₁ f₂ : ℝ → ℂ} (hf₁ : IsTestFunction f₁)
    (hf₂ : IsTestFunction f₂) : IsTestFunction (fun x ↦ f₁ x + f₂ x) :=
  ⟨hf₁.1.add hf₂.1, hf₁.2.add hf₂.2⟩

private lemma isTestFunction_sub {f₁ f₂ : ℝ → ℂ} (hf₁ : IsTestFunction f₁)
    (hf₂ : IsTestFunction f₂) : IsTestFunction (fun x ↦ f₁ x - f₂ x) :=
  ⟨hf₁.1.sub hf₂.1, hf₁.2.sub hf₂.2⟩

private lemma isTestFunction_smul (c : ℂ) {f : ℝ → ℂ} (hf : IsTestFunction f) :
    IsTestFunction (fun x ↦ c * f x) :=
  ⟨contDiff_const.mul hf.1, hf.2.mul_left⟩

private lemma toLp_add {f₁ f₂ : ℝ → ℂ} (hf₁ : IsTestFunction f₁) (hf₂ : IsTestFunction f₂) :
    (isTestFunction_add hf₁ hf₂).toLp = hf₁.toLp + hf₂.toLp := by
  apply Lp.ext
  filter_upwards [(isTestFunction_add hf₁ hf₂).coeFn_toLp,
    Lp.coeFn_add hf₁.toLp hf₂.toLp, hf₁.coeFn_toLp, hf₂.coeFn_toLp] with x h1 h2 h3 h4
  simp only [Pi.add_apply, h1, h2, h3, h4]

private lemma toLp_sub {f₁ f₂ : ℝ → ℂ} (hf₁ : IsTestFunction f₁) (hf₂ : IsTestFunction f₂) :
    (isTestFunction_sub hf₁ hf₂).toLp = hf₁.toLp - hf₂.toLp := by
  apply Lp.ext
  filter_upwards [(isTestFunction_sub hf₁ hf₂).coeFn_toLp,
    Lp.coeFn_sub hf₁.toLp hf₂.toLp, hf₁.coeFn_toLp, hf₂.coeFn_toLp] with x h1 h2 h3 h4
  simp only [Pi.sub_apply, h1, h2, h3, h4]

private lemma toLp_smul (c : ℂ) {f : ℝ → ℂ} (hf : IsTestFunction f) :
    (isTestFunction_smul c hf).toLp = c • hf.toLp := by
  apply Lp.ext
  filter_upwards [(isTestFunction_smul c hf).coeFn_toLp,
    Lp.coeFn_smul c hf.toLp, hf.coeFn_toLp] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul, h1, h2, h3]

/-- Existence and uniqueness of a bounded linear operator $T$ on $L^2(\mathbb{R})$ representing
a bounded bilinear form $t$ on $C_c^\infty(\mathbb{R})$ (Section 2.1, `lem:riesz`). -/
theorem exists_unique_op_of_testBilinear
    (t : (ℝ → ℂ) → (ℝ → ℂ) → ℂ)
    (ht_add_left : ∀ {f₁ f₂ g}, IsTestFunction f₁ → IsTestFunction f₂ → IsTestFunction g →
      t (fun x ↦ f₁ x + f₂ x) g = t f₁ g + t f₂ g)
    (ht_smul_left : ∀ (c : ℂ) {f g}, IsTestFunction f → IsTestFunction g →
      t (fun x ↦ c * f x) g = c * t f g)
    (ht_add_right : ∀ {f g₁ g₂}, IsTestFunction f → IsTestFunction g₁ → IsTestFunction g₂ →
      t f (fun x ↦ g₁ x + g₂ x) = t f g₁ + t f g₂)
    (ht_smul_right : ∀ (c : ℂ) {f g}, IsTestFunction f → IsTestFunction g →
      t f (fun x ↦ c * g x) = c * t f g)
    {B : ℝ} (hB : 0 ≤ B)
    (ht_bound : ∀ {f g} (hf : IsTestFunction f) (hg : IsTestFunction g),
      ‖t f g‖ ≤ B * ‖hf.toLp‖ * ‖hg.toLp‖) :
    ∃! T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ {f g} (hf : IsTestFunction f) (hg : IsTestFunction g),
        pairingLp (T hf.toLp) hg.toLp = t f g := by
  have ht_diff : ∀ {f₁ f₂ g₁ g₂} (hf₁ : IsTestFunction f₁) (hf₂ : IsTestFunction f₂)
      (hg₁ : IsTestFunction g₁) (hg₂ : IsTestFunction g₂),
      ‖t f₁ g₁ - t f₂ g₂‖ ≤
        B * ‖hf₁.toLp - hf₂.toLp‖ * ‖hg₁.toLp‖ + B * ‖hf₂.toLp‖ * ‖hg₁.toLp - hg₂.toLp‖ := by
    intro f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂
    have hsub1 : t (fun x ↦ f₁ x - f₂ x) g₁ = t f₁ g₁ - t f₂ g₁ := by
      have := ht_add_left (isTestFunction_sub hf₁ hf₂) hf₂ hg₁
      have hcongr : (fun x ↦ (f₁ x - f₂ x) + f₂ x) = f₁ := by ext x; ring
      rw [hcongr] at this
      linear_combination this.symm
    have hsub2 : t f₂ (fun x ↦ g₁ x - g₂ x) = t f₂ g₁ - t f₂ g₂ := by
      have := ht_add_right hf₂ (isTestFunction_sub hg₁ hg₂) hg₂
      have hcongr : (fun x ↦ (g₁ x - g₂ x) + g₂ x) = g₁ := by ext x; ring
      rw [hcongr] at this
      linear_combination this.symm
    have hdecomp : t f₁ g₁ - t f₂ g₂ =
        t (fun x ↦ f₁ x - f₂ x) g₁ + t f₂ (fun x ↦ g₁ x - g₂ x) := by
      rw [hsub1, hsub2]; ring
    rw [hdecomp]
    calc ‖t (fun x ↦ f₁ x - f₂ x) g₁ + t f₂ (fun x ↦ g₁ x - g₂ x)‖
        ≤ ‖t (fun x ↦ f₁ x - f₂ x) g₁‖ + ‖t f₂ (fun x ↦ g₁ x - g₂ x)‖ := norm_add_le _ _
      _ ≤ B * ‖(isTestFunction_sub hf₁ hf₂).toLp‖ * ‖hg₁.toLp‖ +
            B * ‖hf₂.toLp‖ * ‖(isTestFunction_sub hg₁ hg₂).toLp‖ :=
          add_le_add (ht_bound (isTestFunction_sub hf₁ hf₂) hg₁)
            (ht_bound hf₂ (isTestFunction_sub hg₁ hg₂))
      _ = B * ‖hf₁.toLp - hf₂.toLp‖ * ‖hg₁.toLp‖ +
            B * ‖hf₂.toLp‖ * ‖hg₁.toLp - hg₂.toLp‖ := by
          rw [toLp_sub, toLp_sub]
  let approx : Lp ℂ 2 (volume : Measure ℝ) → ℕ → ℝ → ℂ := fun f k ↦
    (exists_isTestFunction_approx_L2 f
      (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1))).choose
  have happrox_test : ∀ f k, IsTestFunction (approx f k) := fun f k ↦
    (exists_isTestFunction_approx_L2 f
      (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1))).choose_spec.1
  have happrox_dist : ∀ f k, ‖(happrox_test f k).toLp - f‖ ≤ ((k : ℝ) + 1)⁻¹ := fun f k ↦
    (exists_isTestFunction_approx_L2 f
      (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1))).choose_spec.2
  have hcauchy : ∀ f g : Lp ℂ 2 (volume : Measure ℝ),
      CauchySeq fun k : ℕ ↦ t (approx f k) (approx g k) := by
    intro f g
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let M : ℝ := B * (‖f‖ + ‖g‖ + 2) + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hfm : ‖(happrox_test f m).toLp - (happrox_test f k).toLp‖ ≤
        ((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ := by
      calc ‖(happrox_test f m).toLp - (happrox_test f k).toLp‖
          = ‖((happrox_test f m).toLp - f) - ((happrox_test f k).toLp - f)‖ := by abel_nf
        _ ≤ ‖(happrox_test f m).toLp - f‖ + ‖(happrox_test f k).toLp - f‖ := norm_sub_le _ _
        _ ≤ ((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ := add_le_add (happrox_dist f m) (happrox_dist f k)
    have hgm : ‖(happrox_test g m).toLp - (happrox_test g k).toLp‖ ≤
        ((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ := by
      calc ‖(happrox_test g m).toLp - (happrox_test g k).toLp‖
          = ‖((happrox_test g m).toLp - g) - ((happrox_test g k).toLp - g)‖ := by abel_nf
        _ ≤ ‖(happrox_test g m).toLp - g‖ + ‖(happrox_test g k).toLp - g‖ := norm_sub_le _ _
        _ ≤ ((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ := add_le_add (happrox_dist g m) (happrox_dist g k)
    have hgk_norm : ‖(happrox_test g m).toLp‖ ≤ ‖g‖ + 1 := by
      have h1 : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      calc ‖(happrox_test g m).toLp‖
          = ‖((happrox_test g m).toLp - g) + g‖ := by abel_nf
        _ ≤ ‖(happrox_test g m).toLp - g‖ + ‖g‖ := norm_add_le _ _
        _ ≤ 1 + ‖g‖ := add_le_add_left ((happrox_dist g m).trans h1) _
        _ = ‖g‖ + 1 := add_comm _ _
    have hfk_norm : ‖(happrox_test f k).toLp‖ ≤ ‖f‖ + 1 := by
      have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      calc ‖(happrox_test f k).toLp‖
          = ‖((happrox_test f k).toLp - f) + f‖ := by abel_nf
        _ ≤ ‖(happrox_test f k).toLp - f‖ + ‖f‖ := norm_add_le _ _
        _ ≤ 1 + ‖f‖ := add_le_add_left ((happrox_dist f k).trans h1) _
        _ = ‖f‖ + 1 := add_comm _ _
    have hN1 : ((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ < ε / M := by
      have hN_cast : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hN_cast2 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have h1 : 2 * M / ε < (N : ℝ) + 1 := by linarith
      have h2 : 2 / ((N : ℝ) + 1) < ε / M := by
        rw [div_lt_div_iff₀ (by positivity) hM_pos]
        have := (div_lt_iff₀ hε).mp h1
        linarith
      have h3 : ((m : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      have h4 : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      linarith [show ((N : ℝ) + 1)⁻¹ + ((N : ℝ) + 1)⁻¹ = 2 / ((N : ℝ) + 1) by ring]
    calc ‖t (approx f m) (approx g m) - t (approx f k) (approx g k)‖
        ≤ B * ‖(happrox_test f m).toLp - (happrox_test f k).toLp‖ * ‖(happrox_test g m).toLp‖ +
            B * ‖(happrox_test f k).toLp‖ * ‖(happrox_test g m).toLp - (happrox_test g k).toLp‖ :=
          ht_diff (happrox_test f m) (happrox_test f k) (happrox_test g m) (happrox_test g k)
      _ ≤ B * (((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) * (‖g‖ + 1) +
            B * (‖f‖ + 1) * (((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) := by
          gcongr
      _ ≤ M * (((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) := by
          have : 0 ≤ ((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ := by positivity
          nlinarith [show M = B * (‖f‖ + ‖g‖ + 2) + 1 from rfl]
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hN1 hM_pos
      _ = ε := mul_div_cancel₀ _ hM_pos.ne'
  let tExt : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) → ℂ :=
    fun f g ↦ limUnder atTop fun k : ℕ ↦ t (approx f k) (approx g k)
  have htExt_tendsto : ∀ f g, Tendsto (fun k : ℕ ↦ t (approx f k) (approx g k))
      atTop (𝓝 (tExt f g)) := fun f g ↦ (hcauchy f g).tendsto_limUnder
  have htExt_conv : ∀ {f g : Lp ℂ 2 (volume : Measure ℝ)} {φ ψ : ℕ → ℝ → ℂ}
      (hφ : ∀ k, IsTestFunction (φ k)) (hψ : ∀ k, IsTestFunction (ψ k))
      (hφ_lim : Tendsto (fun k ↦ (hφ k).toLp) atTop (𝓝 f))
      (hψ_lim : Tendsto (fun k ↦ (hψ k).toLp) atTop (𝓝 g)),
      Tendsto (fun k ↦ t (φ k) (ψ k)) atTop (𝓝 (tExt f g)) := by
    intro f g φ ψ hφ hψ hφ_lim hψ_lim
    have hdiff0 : Tendsto (fun k ↦ t (φ k) (ψ k) - t (approx f k) (approx g k))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hap1 : Tendsto (fun k ↦ (happrox_test f k).toLp) atTop (𝓝 f) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist f) ?_
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hap2 : Tendsto (fun k ↦ (happrox_test g k).toLp) atTop (𝓝 g) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist g) ?_
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hdom : Tendsto (fun k ↦
          B * ‖(hφ k).toLp - (happrox_test f k).toLp‖ * ‖(hψ k).toLp‖ +
          B * ‖(happrox_test f k).toLp‖ * ‖(hψ k).toLp - (happrox_test g k).toLp‖)
          atTop (𝓝 0) := by
        have h1 := ((tendsto_const_nhds (x := B)).mul
          ((hφ_lim.sub hap1).norm)).mul hψ_lim.norm
        have h2 := ((tendsto_const_nhds (x := B)).mul hap1.norm).mul
          ((hψ_lim.sub hap2).norm)
        simpa using h1.add h2
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ht_diff (hφ k) (happrox_test f k) (hψ k) (happrox_test g k)) hdom
    simpa using (htExt_tendsto f g).add hdiff0
  have htExt_test : ∀ {f g} (hf : IsTestFunction f) (hg : IsTestFunction g),
      tExt hf.toLp hg.toLp = t f g := fun hf hg ↦
    tendsto_nhds_unique (htExt_conv (fun _ ↦ hf) (fun _ ↦ hg) tendsto_const_nhds tendsto_const_nhds)
      tendsto_const_nhds
  have htExt_bound : ∀ f g, ‖tExt f g‖ ≤ B * ‖f‖ * ‖g‖ := by
    intro f g
    have hap1 : Tendsto (fun k ↦ (happrox_test f k).toLp) atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist f) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hap2 : Tendsto (fun k ↦ (happrox_test g k).toLp) atTop (𝓝 g) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist g) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto (htExt_tendsto f g).norm
      (((tendsto_const_nhds (x := B)).mul hap1.norm).mul hap2.norm)
      (Filter.Eventually.of_forall fun k ↦ ht_bound (happrox_test f k) (happrox_test g k))
  have htExt_add_left : ∀ f₁ f₂ g, tExt (f₁ + f₂) g = tExt f₁ g + tExt f₂ g := by
    intro f₁ f₂ g
    have hap1 : Tendsto (fun k ↦ (happrox_test f₁ k).toLp) atTop (𝓝 f₁) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist f₁) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hap2 : Tendsto (fun k ↦ (happrox_test f₂ k).toLp) atTop (𝓝 f₂) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist f₂) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hapg : Tendsto (fun k ↦ (happrox_test g k).toLp) atTop (𝓝 g) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist g) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsum : Tendsto (fun k ↦ (isTestFunction_add (happrox_test f₁ k) (happrox_test f₂ k)).toLp)
        atTop (𝓝 (f₁ + f₂)) := by
      have heq_fn : (fun k ↦ (isTestFunction_add (happrox_test f₁ k) (happrox_test f₂ k)).toLp) =
          fun k ↦ (happrox_test f₁ k).toLp + (happrox_test f₂ k).toLp :=
        funext fun k ↦ toLp_add (happrox_test f₁ k) (happrox_test f₂ k)
      rw [heq_fn]
      exact hap1.add hap2
    have hlim1 := htExt_conv _ _ hsum hapg
    have hlim2 := (htExt_tendsto f₁ g).add (htExt_tendsto f₂ g)
    have heq : (fun k ↦ t (fun x ↦ approx f₁ k x + approx f₂ k x) (approx g k)) =
        fun k ↦ t (approx f₁ k) (approx g k) + t (approx f₂ k) (approx g k) :=
      funext fun k ↦ ht_add_left (happrox_test f₁ k) (happrox_test f₂ k) (happrox_test g k)
    rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have htExt_smul_left : ∀ (c : ℂ) f g, tExt (c • f) g = c * tExt f g := by
    intro c f g
    have hap1 : Tendsto (fun k ↦ (happrox_test f k).toLp) atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist f) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hapg : Tendsto (fun k ↦ (happrox_test g k).toLp) atTop (𝓝 g) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist g) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsmul : Tendsto (fun k ↦ (isTestFunction_smul c (happrox_test f k)).toLp)
        atTop (𝓝 (c • f)) := by
      have heq_fn : (fun k ↦ (isTestFunction_smul c (happrox_test f k)).toLp) =
          fun k ↦ c • (happrox_test f k).toLp :=
        funext fun k ↦ toLp_smul c (happrox_test f k)
      rw [heq_fn]
      exact hap1.const_smul c
    have hlim1 := htExt_conv _ _ hsmul hapg
    have hlim2 := (htExt_tendsto f g).const_mul c
    have heq : (fun k ↦ t (fun x ↦ c * approx f k x) (approx g k)) =
        fun k ↦ c * t (approx f k) (approx g k) :=
      funext fun k ↦ ht_smul_left c (happrox_test f k) (happrox_test g k)
    rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have htExt_add_right : ∀ f g₁ g₂, tExt f (g₁ + g₂) = tExt f g₁ + tExt f g₂ := by
    intro f g₁ g₂
    have hapf : Tendsto (fun k ↦ (happrox_test f k).toLp) atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist f) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hap1 : Tendsto (fun k ↦ (happrox_test g₁ k).toLp) atTop (𝓝 g₁) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist g₁) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hap2 : Tendsto (fun k ↦ (happrox_test g₂ k).toLp) atTop (𝓝 g₂) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist g₂) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsum : Tendsto (fun k ↦ (isTestFunction_add (happrox_test g₁ k) (happrox_test g₂ k)).toLp)
        atTop (𝓝 (g₁ + g₂)) := by
      have heq_fn : (fun k ↦ (isTestFunction_add (happrox_test g₁ k) (happrox_test g₂ k)).toLp) =
          fun k ↦ (happrox_test g₁ k).toLp + (happrox_test g₂ k).toLp :=
        funext fun k ↦ toLp_add (happrox_test g₁ k) (happrox_test g₂ k)
      rw [heq_fn]
      exact hap1.add hap2
    have hlim1 := htExt_conv _ _ hapf hsum
    have hlim2 := (htExt_tendsto f g₁).add (htExt_tendsto f g₂)
    have heq : (fun k ↦ t (approx f k) (fun x ↦ approx g₁ k x + approx g₂ k x)) =
        fun k ↦ t (approx f k) (approx g₁ k) + t (approx f k) (approx g₂ k) :=
      funext fun k ↦ ht_add_right (happrox_test f k) (happrox_test g₁ k) (happrox_test g₂ k)
    rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have htExt_smul_right : ∀ (c : ℂ) f g, tExt f (c • g) = c * tExt f g := by
    intro c f g
    have hapf : Tendsto (fun k ↦ (happrox_test f k).toLp) atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist f) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hapg : Tendsto (fun k ↦ (happrox_test g k).toLp) atTop (𝓝 g) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist g) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsmul : Tendsto (fun k ↦ (isTestFunction_smul c (happrox_test g k)).toLp)
        atTop (𝓝 (c • g)) := by
      have heq_fn : (fun k ↦ (isTestFunction_smul c (happrox_test g k)).toLp) =
          fun k ↦ c • (happrox_test g k).toLp :=
        funext fun k ↦ toLp_smul c (happrox_test g k)
      rw [heq_fn]
      exact hapg.const_smul c
    have hlim1 := htExt_conv _ _ hapf hsmul
    have hlim2 := (htExt_tendsto f g).const_mul c
    have heq : (fun k ↦ t (approx f k) (fun x ↦ c * approx g k x)) =
        fun k ↦ c * t (approx f k) (approx g k) :=
      funext fun k ↦ ht_smul_right c (happrox_test f k) (happrox_test g k)
    rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  let conjLp : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun g ↦
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp g).toLp
      (fun x : ℝ ↦ starRingEnd ℂ ((g : ℝ → ℂ) x))
  have hconj_ae : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      (conjLp g : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ starRingEnd ℂ ((g : ℝ → ℂ) x) := fun g ↦
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp g).coeFn_toLp
  have hconj_norm : ∀ g, ‖conjLp g‖ = ‖g‖ := by
    intro g
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hconj_ae g)]
    congr 1
    exact eLpNorm_congr_norm_ae
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp g).aestronglyMeasurable
      (Lp.aestronglyMeasurable g) (Filter.Eventually.of_forall fun x ↦ Complex.norm_conj _)
  have hconj_add : ∀ g₁ g₂, conjLp (g₁ + g₂) = conjLp g₁ + conjLp g₂ := by
    intro g₁ g₂; apply Lp.ext
    filter_upwards [hconj_ae (g₁ + g₂), Lp.coeFn_add (conjLp g₁) (conjLp g₂),
      hconj_ae g₁, hconj_ae g₂, Lp.coeFn_add g₁ g₂] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply, map_add, h1, h2, h3, h4, h5]
  have hconj_smul : ∀ (c : ℂ) g, conjLp (c • g) = starRingEnd ℂ c • conjLp g := by
    intro c g; apply Lp.ext
    filter_upwards [hconj_ae (c • g), Lp.coeFn_smul (starRingEnd ℂ c) (conjLp g),
      hconj_ae g, Lp.coeFn_smul c g] with x h1 h2 h3 h4
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, h1, h2, h3, h4]
  let dualFun : Lp ℂ 2 (volume : Measure ℝ) → (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ) :=
    fun f ↦ LinearMap.mkContinuous
      { toFun := fun g ↦ starRingEnd ℂ (tExt f (conjLp g))
        map_add' := fun g₁ g₂ ↦ by rw [hconj_add, htExt_add_right, map_add]
        map_smul' := fun c g ↦ by
          rw [hconj_smul, htExt_smul_right, map_mul, RingHom.id_apply, starRingEnd_self_apply,
            smul_eq_mul] }
      (B * ‖f‖)
      (fun g ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.norm_conj]
        exact (htExt_bound f (conjLp g)).trans_eq (by rw [hconj_norm]))
  let T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure ℝ))).symm (dualFun f)
        map_add' := fun f₁ f₂ ↦ by
          rw [← map_add]
          congr 1; ext g
          simp [dualFun, htExt_add_left]
        map_smul' := fun c f ↦ by
          have hdual_smul : dualFun (c • f) = starRingEnd ℂ c • dualFun f := by
            ext g
            simp [dualFun, htExt_smul_left]
          rw [hdual_smul, LinearIsometryEquiv.map_smulₛₗ, RingHom.id_apply,
            starRingEnd_self_apply] }
      B
      (fun f ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
        exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (norm_nonneg f)) fun g ↦ by
          simp only [dualFun, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Complex.norm_conj]
          exact (htExt_bound f (conjLp g)).trans_eq (by rw [hconj_norm]))
  have hT_pair : ∀ f g, pairingLp (T f) g = tExt f g := by
    intro f g
    have hinner : inner ℂ (T f) (conjLp g) = dualFun f (conjLp g) :=
      InnerProductSpace.toDual_symm_apply
    have hpair_eq : inner ℂ (T f) (conjLp g) = starRingEnd ℂ (pairingLp (T f) g) := by
      rw [L2.inner_def, pairingLp_def, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [hconj_ae g] with x hx
      simp [hx, RCLike.inner_apply, mul_comm]
    have hconj_conj : conjLp (conjLp g) = g := by
      apply Lp.ext
      filter_upwards [hconj_ae (conjLp g), hconj_ae g] with x h1 h2
      simp [h1, h2]
    have hstar : starRingEnd ℂ (pairingLp (T f) g) = starRingEnd ℂ (tExt f g) := by
      rw [← hpair_eq, hinner]
      simp [dualFun, hconj_conj]
    have h1 := congrArg (starRingEnd ℂ) hstar
    simpa only [starRingEnd_self_apply] using h1
  refine ⟨T, fun hf hg ↦ ?_, fun T' hT' ↦ ?_⟩
  · rw [hT_pair, htExt_test hf hg]
  · ext f
    have hop0 : ‖T' - T‖ ≤ 0 := by
      have hpair0 : ∀ u v : Lp ℂ 2 (volume : Measure ℝ),
          pairingLp ((T' - T) u) v = 0 := by
        intro u v
        have heq_ext : ∀ u v, pairingLp (T' u) v = tExt u v := by
          intro u v
          have hapu : Tendsto (fun k ↦ (happrox_test u k).toLp) atTop (𝓝 u) := by
            rw [tendsto_iff_norm_sub_tendsto_zero]
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist u) ?_
            exact tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hapv : Tendsto (fun k ↦ (happrox_test v k).toLp) atTop (𝓝 v) := by
            rw [tendsto_iff_norm_sub_tendsto_zero]
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist v) ?_
            exact tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hcont : Tendsto (fun k ↦ pairingLp (T' (happrox_test u k).toLp)
              (happrox_test v k).toLp) atTop (𝓝 (pairingLp (T' u) v)) := by
            rw [tendsto_iff_norm_sub_tendsto_zero]
            have hdiff_p : ∀ k, ‖pairingLp (T' (happrox_test u k).toLp) (happrox_test v k).toLp -
                pairingLp (T' u) v‖ ≤
                ‖T'‖ * ‖(happrox_test u k).toLp - u‖ * ‖(happrox_test v k).toLp‖ +
                ‖T'‖ * ‖u‖ * ‖(happrox_test v k).toLp - v‖ := by
              intro k
              have hsplit : pairingLp (T' (happrox_test u k).toLp) (happrox_test v k).toLp -
                  pairingLp (T' u) v =
                  pairingLp (T' ((happrox_test u k).toLp - u)) (happrox_test v k).toLp +
                  pairingLp (T' u) ((happrox_test v k).toLp - v) := by
                simp only [pairingLp_def, map_sub]
                have h0a : Integrable (fun x : ℝ ↦
                    (T' (happrox_test u k).toLp : ℝ → ℂ) x *
                      ((happrox_test v k).toLp : ℝ → ℂ) x) volume :=
                  (Lp.memLp (T' (happrox_test u k).toLp)).integrable_mul
                    (Lp.memLp (happrox_test v k).toLp)
                have h0b : Integrable (fun x : ℝ ↦ (T' u : ℝ → ℂ) x * (v : ℝ → ℂ) x) volume :=
                  (Lp.memLp (T' u)).integrable_mul (Lp.memLp v)
                have h1 : Integrable (fun x : ℝ ↦
                    ((T' (happrox_test u k).toLp - T' u : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x *
                      ((happrox_test v k).toLp : ℝ → ℂ) x) volume :=
                  (Lp.memLp (T' (happrox_test u k).toLp - T' u)).integrable_mul
                    (Lp.memLp (happrox_test v k).toLp)
                have h2 : Integrable (fun x : ℝ ↦
                    (T' u : ℝ → ℂ) x *
                      (((happrox_test v k).toLp - v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x)
                    volume :=
                  (Lp.memLp (T' u)).integrable_mul (Lp.memLp ((happrox_test v k).toLp - v))
                rw [← integral_sub h0a h0b, ← integral_add h1 h2]
                refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_sub (T' (happrox_test u k).toLp) (T' u),
                  Lp.coeFn_sub (happrox_test v k).toLp v] with x hx1 hx2
                simp only [Pi.sub_apply, hx1, hx2]
                ring
              rw [hsplit]
              calc ‖pairingLp (T' ((happrox_test u k).toLp - u)) (happrox_test v k).toLp +
                      pairingLp (T' u) ((happrox_test v k).toLp - v)‖
                  ≤ ‖pairingLp (T' ((happrox_test u k).toLp - u)) (happrox_test v k).toLp‖ +
                      ‖pairingLp (T' u) ((happrox_test v k).toLp - v)‖ := norm_add_le _ _
                _ ≤ ‖T' ((happrox_test u k).toLp - u)‖ * ‖(happrox_test v k).toLp‖ +
                      ‖T' u‖ * ‖(happrox_test v k).toLp - v‖ :=
                    add_le_add (norm_pairingLp_le _ _) (norm_pairingLp_le _ _)
                _ ≤ (‖T'‖ * ‖(happrox_test u k).toLp - u‖) * ‖(happrox_test v k).toLp‖ +
                      (‖T'‖ * ‖u‖) * ‖(happrox_test v k).toLp - v‖ :=
                    add_le_add (mul_le_mul_of_nonneg_right (T'.le_opNorm _) (norm_nonneg _))
                      (mul_le_mul_of_nonneg_right (T'.le_opNorm _) (norm_nonneg _))
            have hdom : Tendsto (fun k ↦
                ‖T'‖ * ‖(happrox_test u k).toLp - u‖ * ‖(happrox_test v k).toLp‖ +
                ‖T'‖ * ‖u‖ * ‖(happrox_test v k).toLp - v‖) atTop (𝓝 0) := by
              have h1 := ((tendsto_const_nhds (x := ‖T'‖)).mul
                (hapu.sub (tendsto_const_nhds (x := u))).norm).mul hapv.norm
              have h2 := ((tendsto_const_nhds (x := ‖T'‖)).mul
                (tendsto_const_nhds (x := ‖u‖))).mul
                (hapv.sub (tendsto_const_nhds (x := v))).norm
              simpa using h1.add h2
            exact squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_p hdom
          have hlim_t : Tendsto (fun k ↦ pairingLp (T' (happrox_test u k).toLp)
              (happrox_test v k).toLp) atTop (𝓝 (tExt u v)) := by
            have heq_k : (fun k ↦ pairingLp (T' (happrox_test u k).toLp)
                (happrox_test v k).toLp) =
                fun k ↦ t (approx u k) (approx v k) :=
              funext fun k ↦ hT' (happrox_test u k) (happrox_test v k)
            rw [heq_k]
            exact htExt_tendsto u v
          exact tendsto_nhds_unique hcont hlim_t
        have hsub_p : pairingLp ((T' - T) u) v = pairingLp (T' u) v - pairingLp (T u) v := by
          simp only [pairingLp_def, sub_apply]
          have h1 : Integrable (fun x : ℝ ↦ (T' u : ℝ → ℂ) x * (v : ℝ → ℂ) x) volume :=
            (Lp.memLp (T' u)).integrable_mul (Lp.memLp v)
          have h2 : Integrable (fun x : ℝ ↦ (T u : ℝ → ℂ) x * (v : ℝ → ℂ) x) volume :=
            (Lp.memLp (T u)).integrable_mul (Lp.memLp v)
          rw [← integral_sub h1 h2]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (T' u) (T u)] with x hx
          simp only [Pi.sub_apply, hx]
          ring
        rw [hsub_p, heq_ext, hT_pair, sub_self]
      exact opNorm_le_of_pairingLp_bound (T' - T) le_rfl
        fun u v ↦ by rw [hpair0 u v, norm_zero]; simp
    have hnorm0 : ‖T' - T‖ = 0 := le_antisymm hop0 (norm_nonneg _)
    have hdiff0 : T' - T = 0 := norm_eq_zero.mp hnorm0
    rw [DFunLike.congr_fun (eq_of_sub_eq_zero hdiff0) f]

/-! ### 2. The Weak-$L^2$ Principal-Value Calderón Commutator Operator $T_{A, n}$ -/

/-- Weak-$L^2$ principal-value Calderón commutator operator for a $1$-Lipschitz function $A$. -/
noncomputable def calderonOpOfOne (A : ℝ → ℝ) (hA : LipschitzWith 1 A)
    {n : ℕ} (hn : 1 ≤ n) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (exists_unique_op_of_testBilinear (calderonBilinearForm A n)
    (fun hf₁ hf₂ hg ↦ calderonBilinearForm_add_left A n _ _ _ hf₁ hf₂ hg hA)
    (fun c {f g} _ _ ↦ calderonBilinearForm_smul_left A n c f g)
    (fun hf hg₁ hg₂ ↦ calderonBilinearForm_add_right A n _ _ _ hf hg₁ hg₂ hA)
    (fun c {f g} _ _ ↦ calderonBilinearForm_smul_right A n c f g)
    (mul_nonneg (by positivity) (cmmConstant_nonneg 1))
    (fun hf hg ↦ norm_calderonBilinearForm_le_of_lipschitzOne hA hn hf hg)).choose

private lemma pairingLp_calderonOpOfOne {A : ℝ → ℝ} (hA : LipschitzWith 1 A)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    pairingLp (calderonOpOfOne A hA hn hf.toLp) hg.toLp = calderonBilinearForm A n f g :=
  (exists_unique_op_of_testBilinear (calderonBilinearForm A n)
    (fun hf₁ hf₂ hg ↦ calderonBilinearForm_add_left A n _ _ _ hf₁ hf₂ hg hA)
    (fun c {f g} _ _ ↦ calderonBilinearForm_smul_left A n c f g)
    (fun hf hg₁ hg₂ ↦ calderonBilinearForm_add_right A n _ _ _ hf hg₁ hg₂ hA)
    (fun c {f g} _ _ ↦ calderonBilinearForm_smul_right A n c f g)
    (mul_nonneg (by positivity) (cmmConstant_nonneg 1))
    (fun hf hg ↦ norm_calderonBilinearForm_le_of_lipschitzOne hA hn hf hg)).choose_spec.1 hf hg

/-- Minimal Lipschitz constant $\|A'\|_\infty$ of a real Lipschitz function
$A : \mathbb{R} \to \mathbb{R}$ (Section 1, line 116). -/
noncomputable def minLipConst (A : ℝ → ℝ) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ LipschitzWith (Real.toNNReal L) A}

theorem minLipConst_nonneg (A : ℝ → ℝ) : 0 ≤ minLipConst A :=
  Real.sInf_nonneg fun _ h ↦ h.1

theorem lipschitzWith_minLipConst {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A) :
    LipschitzWith (Real.toNNReal (minLipConst A)) A := by
  have hne : {c : ℝ | 0 ≤ c ∧ LipschitzWith (Real.toNNReal c) A}.Nonempty :=
    ⟨(L : ℝ), L.coe_nonneg, by simpa using hA⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (minLipConst_nonneg A)]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
    rw [← div_le_iff₀ hdist_pos]
    refine le_csInf hne fun c hc ↦ ?_
    rw [div_le_iff₀ hdist_pos]
    have h := hc.2.dist_le_mul x y
    rwa [Real.coe_toNNReal c hc.1] at h

theorem minLipConst_le {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A) :
    minLipConst A ≤ (L : ℝ) :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨L.coe_nonneg, by simpa using hA⟩

/-- The $n$-th Calderón commutator operator $T_{A, n} \in \mathcal{B}(L^2(\mathbb{R}))$
(Eq. 1.1 and Section 2.2, lines 311–327), defined as the weak-$L^2$ principal-value operator
representing the bilinear form $t_n(f, g)$ on $C_c^\infty(\mathbb{R})$. -/
noncomputable def calderonOp (A : ℝ → ℝ) (n : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := by
  classical
  exact if h : (∃ L : ℝ≥0, LipschitzWith L A) ∧ 1 ≤ n ∧ 0 < minLipConst A then
    ((minLipConst A : ℂ) ^ n) •
      calderonOpOfOne (fun x ↦ A x / minLipConst A)
        (by
          have hL0 := lipschitzWith_minLipConst h.1.choose_spec
          refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
          rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div, abs_div,
            abs_of_pos h.2.2, div_le_iff₀ h.2.2, mul_comm]
          have h1 := hL0.dist_le_mul x y
          rw [Real.coe_toNNReal _ (minLipConst_nonneg A), Real.dist_eq] at h1
          exact h1)
        h.2.1
  else 0

/-- Identification $\langle T_{A, n} f, g \rangle = t_n(f, g)$ for all
$f, g \in C_c^\infty(\mathbb{R})$ (Section 2.2, line 321). -/
theorem pairingLp_calderonOp_toLp {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    pairingLp (calderonOp A n hf.toLp) hg.toLp = calderonBilinearForm A n f g := by
  classical
  by_cases hL0 : 0 < minLipConst A
  · have hcond : (∃ L' : ℝ≥0, LipschitzWith L' A) ∧ 1 ≤ n ∧ 0 < minLipConst A :=
      ⟨⟨L, hA⟩, hn, hL0⟩
    have hA_div : LipschitzWith 1 (fun x ↦ A x / minLipConst A) := by
      have hL0' := lipschitzWith_minLipConst hA
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div, abs_div,
        abs_of_pos hL0, div_le_iff₀ hL0, mul_comm]
      have h1 := hL0'.dist_le_mul x y
      rw [Real.coe_toNNReal _ (minLipConst_nonneg A), Real.dist_eq] at h1
      exact h1
    have hcal : calderonOp A n = ((minLipConst A : ℂ) ^ n) •
        calderonOpOfOne (fun x ↦ A x / minLipConst A) hA_div hn := by
      unfold calderonOp
      split_ifs
      rfl
    rw [hcal, smul_apply]
    have hpull : pairingLp (((minLipConst A : ℂ) ^ n) •
        calderonOpOfOne (fun x ↦ A x / minLipConst A) hA_div hn hf.toLp) hg.toLp =
        ((minLipConst A : ℂ) ^ n) *
          pairingLp (calderonOpOfOne (fun x ↦ A x / minLipConst A) hA_div hn hf.toLp) hg.toLp := by
      simp only [pairingLp_def]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ((minLipConst A : ℂ) ^ n)
        (calderonOpOfOne (fun x ↦ A x / minLipConst A) hA_div hn hf.toLp)] with x hx
      simp [hx]; ring
    rw [hpull, pairingLp_calderonOpOfOne]
    have hA_eq : A = fun x ↦ minLipConst A * (A x / minLipConst A) := by
      ext x; rw [mul_div_cancel₀ _ hL0.ne']
    conv_rhs => rw [hA_eq]
    rw [calderonBilinearForm_const_mul]
  · have hL0_eq : minLipConst A = 0 := le_antisymm (not_lt.mp hL0) (minLipConst_nonneg A)
    have hLip0 : LipschitzWith 0 A := by
      have h := lipschitzWith_minLipConst hA
      simpa [hL0_eq] using h
    have hcond : ¬((∃ L' : ℝ≥0, LipschitzWith L' A) ∧ 1 ≤ n ∧ 0 < minLipConst A) := by
      intro h; linarith [h.2.2]
    have hcal : calderonOp A n = 0 := by
      unfold calderonOp
      split_ifs
      rfl
    rw [hcal, zero_apply, pairingLp_def]
    have h0 :
        (∫ x : ℝ, ((0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x * (hg.toLp : ℝ → ℂ) x) = 0 := by
      have hae : ∀ᵐ x : ℝ,
          ((0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x * (hg.toLp : ℝ → ℂ) x = 0 := by
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
        simp
      rw [integral_congr_ae hae, integral_zero]
    rw [h0, calderonBilinearForm_of_lipschitzZero hLip0 hn]

/-- Convergence of truncated commutator pairings to $\langle T_{A, n} f, g \rangle$ as
$\varepsilon \to 0^+$ (Section 2.2, lines 316–322). -/
theorem tendsto_pairing_truncatedCalderonOp_calderonOp {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℂ}
    (hf : IsTestFunction f) (hg : IsTestFunction g) :
    Tendsto (fun ε : ℝ ↦ pairing (truncatedCalderonOp A n ε f) g)
      (𝓝[>] (0 : ℝ)) (𝓝 (pairingLp (calderonOp A n hf.toLp) hg.toLp)) := by
  rw [pairingLp_calderonOp_toLp hA hn hf hg]
  exact tendsto_pairing_truncatedCalderonOp hA n hf hg

/-- Vanishing of $T_{A, n}$ when $\|A'\|_\infty = 0$ (Section 1, line 173). -/
theorem calderonOp_of_lipschitzZero {A : ℝ → ℝ} (hA : LipschitzWith 0 A) {n : ℕ} (_hn : 1 ≤ n) :
    calderonOp A n = 0 := by
  classical
  have hle0 : minLipConst A ≤ 0 := by simpa using minLipConst_le hA
  have hcond : ¬((∃ L' : ℝ≥0, LipschitzWith L' A) ∧ 1 ≤ n ∧ 0 < minLipConst A) := by
    intro h; linarith [h.2.2]
  unfold calderonOp
  split_ifs
  rfl

/-- Homogeneity $T_{c A, n} = c^n T_{A, n}$ for $c > 0$ (Section 1, line 173). -/
theorem calderonOp_const_mul {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A) {c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) :
    calderonOp (fun x ↦ c * A x) n = ((c : ℂ) ^ n) • calderonOp A n := by
  let Lc : ℝ≥0 := Real.toNNReal c * L
  have hAc : LipschitzWith Lc (fun x ↦ c * A x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal c hc.le, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hA.dist_le_mul x y) hc.le
  have huniq := exists_unique_op_of_testBilinear (calderonBilinearForm (fun x ↦ c * A x) n)
    (fun hf₁ hf₂ hg ↦ calderonBilinearForm_add_left _ n _ _ _ hf₁ hf₂ hg hAc)
    (fun d {f g} _ _ ↦ calderonBilinearForm_smul_left _ n d f g)
    (fun hf hg₁ hg₂ ↦ calderonBilinearForm_add_right _ n _ _ _ hf hg₁ hg₂ hAc)
    (fun d {f g} _ _ ↦ calderonBilinearForm_smul_right _ n d f g)
    (B := c ^ n * ‖calderonOp A n‖)
    (mul_nonneg (by positivity) (norm_nonneg _))
    (fun {f g} hf hg ↦ by
      rw [calderonBilinearForm_const_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hc.le]
      have hscale_A : ‖calderonBilinearForm A n f g‖ ≤
          ‖calderonOp A n‖ * ‖hf.toLp‖ * ‖hg.toLp‖ := by
        rw [← pairingLp_calderonOp_toLp hA hn hf hg]
        exact (norm_pairingLp_le _ _).trans
          (mul_le_mul_of_nonneg_right ((calderonOp A n).le_opNorm _) (norm_nonneg _))
      calc c ^ n * ‖calderonBilinearForm A n f g‖
          ≤ c ^ n * (‖calderonOp A n‖ * ‖hf.toLp‖ * ‖hg.toLp‖) :=
            mul_le_mul_of_nonneg_left hscale_A (by positivity)
        _ = (c ^ n * ‖calderonOp A n‖) * ‖hf.toLp‖ * ‖hg.toLp‖ := by ring)
  have h1 : ∀ {f g} (hf : IsTestFunction f) (hg : IsTestFunction g),
      pairingLp (calderonOp (fun x ↦ c * A x) n hf.toLp) hg.toLp =
        calderonBilinearForm (fun x ↦ c * A x) n f g :=
    fun hf hg ↦ pairingLp_calderonOp_toLp hAc hn hf hg
  have h2 : ∀ {f g} (hf : IsTestFunction f) (hg : IsTestFunction g),
      pairingLp (((c : ℂ) ^ n • calderonOp A n) hf.toLp) hg.toLp =
        calderonBilinearForm (fun x ↦ c * A x) n f g := by
    intro f g hf hg
    simp only [smul_apply, pairingLp_def]
    have hpull : (∫ x : ℝ, (((c : ℂ) ^ n • calderonOp A n hf.toLp : Lp ℂ 2 (volume : Measure ℝ)) :
        ℝ → ℂ) x * (hg.toLp : ℝ → ℂ) x) =
        ((c : ℂ) ^ n) * pairingLp (calderonOp A n hf.toLp) hg.toLp := by
      simp only [pairingLp_def]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ((c : ℂ) ^ n) (calderonOp A n hf.toLp)] with x hx
      simp [hx]; ring
    rw [hpull, pairingLp_calderonOp_toLp hA hn hf hg, calderonBilinearForm_const_mul]
  exact huniq.unique h1 h2

/-- Operator norm bound on $T_{A, n}$ from a uniform $C_c^\infty(\mathbb{R})$ bilinear bound
(Section 2.2, lines 328–334). -/
theorem opNorm_calderonOp_le_of_test_bound {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (ht_bound : ∀ {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g),
      ‖calderonBilinearForm A n f g‖ ≤ B * ‖hf.toLp‖ * ‖hg.toLp‖) :
    ‖calderonOp A n‖ ≤ B := by
  refine opNorm_le_of_pairingLp_bound (calderonOp A n) hB fun f g ↦ ?_
  let approx : Lp ℂ 2 (volume : Measure ℝ) → ℕ → ℝ → ℂ := fun u k ↦
    (exists_isTestFunction_approx_L2 u (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1))).choose
  have happrox_test : ∀ u k, IsTestFunction (approx u k) := fun u k ↦
    (exists_isTestFunction_approx_L2 u
      (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1))).choose_spec.1
  have happrox_dist : ∀ u k, ‖(happrox_test u k).toLp - u‖ ≤ ((k : ℝ) + 1)⁻¹ := fun u k ↦
    (exists_isTestFunction_approx_L2 u
      (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1))).choose_spec.2
  have hapf : Tendsto (fun k ↦ (happrox_test f k).toLp) atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist f) ?_
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hapg : Tendsto (fun k ↦ (happrox_test g k).toLp) atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (happrox_dist g) ?_
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_pair : Tendsto (fun k ↦ pairingLp (calderonOp A n (happrox_test f k).toLp)
      (happrox_test g k).toLp) atTop (𝓝 (pairingLp (calderonOp A n f) g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_p : ∀ k, ‖pairingLp (calderonOp A n (happrox_test f k).toLp)
        (happrox_test g k).toLp - pairingLp (calderonOp A n f) g‖ ≤
        ‖calderonOp A n‖ * ‖(happrox_test f k).toLp - f‖ * ‖(happrox_test g k).toLp‖ +
        ‖calderonOp A n‖ * ‖f‖ * ‖(happrox_test g k).toLp - g‖ := by
      intro k
      have hsplit : pairingLp (calderonOp A n (happrox_test f k).toLp) (happrox_test g k).toLp -
          pairingLp (calderonOp A n f) g =
          pairingLp (calderonOp A n ((happrox_test f k).toLp - f)) (happrox_test g k).toLp +
          pairingLp (calderonOp A n f) ((happrox_test g k).toLp - g) := by
        simp only [pairingLp_def, map_sub]
        have h0a : Integrable (fun x : ℝ ↦
            (calderonOp A n (happrox_test f k).toLp : ℝ → ℂ) x *
              ((happrox_test g k).toLp : ℝ → ℂ) x) volume :=
          (Lp.memLp (calderonOp A n (happrox_test f k).toLp)).integrable_mul
            (Lp.memLp (happrox_test g k).toLp)
        have h0b : Integrable (fun x : ℝ ↦ (calderonOp A n f : ℝ → ℂ) x * (g : ℝ → ℂ) x) volume :=
          (Lp.memLp (calderonOp A n f)).integrable_mul (Lp.memLp g)
        have h1 : Integrable (fun x : ℝ ↦
            ((calderonOp A n (happrox_test f k).toLp - calderonOp A n f :
              Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x *
              ((happrox_test g k).toLp : ℝ → ℂ) x) volume :=
          (Lp.memLp (calderonOp A n (happrox_test f k).toLp - calderonOp A n f)).integrable_mul
            (Lp.memLp (happrox_test g k).toLp)
        have h2 : Integrable (fun x : ℝ ↦
            (calderonOp A n f : ℝ → ℂ) x *
              (((happrox_test g k).toLp - g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x) volume :=
          (Lp.memLp (calderonOp A n f)).integrable_mul (Lp.memLp ((happrox_test g k).toLp - g))
        rw [← integral_sub h0a h0b, ← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (calderonOp A n (happrox_test f k).toLp) (calderonOp A n f),
          Lp.coeFn_sub (happrox_test g k).toLp g] with x hx1 hx2
        simp only [Pi.sub_apply, hx1, hx2]
        ring
      rw [hsplit]
      calc ‖pairingLp (calderonOp A n ((happrox_test f k).toLp - f)) (happrox_test g k).toLp +
              pairingLp (calderonOp A n f) ((happrox_test g k).toLp - g)‖
          ≤ ‖pairingLp (calderonOp A n ((happrox_test f k).toLp - f)) (happrox_test g k).toLp‖ +
              ‖pairingLp (calderonOp A n f) ((happrox_test g k).toLp - g)‖ := norm_add_le _ _
        _ ≤ ‖calderonOp A n ((happrox_test f k).toLp - f)‖ * ‖(happrox_test g k).toLp‖ +
              ‖calderonOp A n f‖ * ‖(happrox_test g k).toLp - g‖ :=
            add_le_add (norm_pairingLp_le _ _) (norm_pairingLp_le _ _)
        _ ≤ (‖calderonOp A n‖ * ‖(happrox_test f k).toLp - f‖) * ‖(happrox_test g k).toLp‖ +
              (‖calderonOp A n‖ * ‖f‖) * ‖(happrox_test g k).toLp - g‖ :=
            add_le_add (mul_le_mul_of_nonneg_right ((calderonOp A n).le_opNorm _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right ((calderonOp A n).le_opNorm _) (norm_nonneg _))
    have hdom : Tendsto (fun k ↦
        ‖calderonOp A n‖ * ‖(happrox_test f k).toLp - f‖ * ‖(happrox_test g k).toLp‖ +
        ‖calderonOp A n‖ * ‖f‖ * ‖(happrox_test g k).toLp - g‖) atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := ‖calderonOp A n‖)).mul
        (hapf.sub (tendsto_const_nhds (x := f))).norm).mul hapg.norm
      have h2 := ((tendsto_const_nhds (x := ‖calderonOp A n‖)).mul
        (tendsto_const_nhds (x := ‖f‖))).mul
        (hapg.sub (tendsto_const_nhds (x := g))).norm
      simpa using h1.add h2
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_p hdom
  refine le_of_tendsto_of_tendsto hlim_pair.norm
    (((tendsto_const_nhds (x := B)).mul hapf.norm).mul hapg.norm)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [pairingLp_calderonOp_toLp hA hn (happrox_test f k) (happrox_test g k)]
  exact ht_bound (happrox_test f k) (happrox_test g k)

/-! ### 3. Corollary 9 (`cor:principle`): Contour Principle Bound -/

/-- **Corollary 9 (`cor:principle`)**: Let $\Gamma \subset \mathbb{C} \setminus [-1, 1]$ be a
positively oriented piecewise $C^1$ Jordan curve with $[-1, 1]$ in its interior, and suppose
$M_\Gamma = \sup_{\lambda \in \Gamma} M(\lambda) \le M_{\mathrm{bound}}$. Then for every
$1$-Lipschitz $A : \mathbb{R} \to \mathbb{R}$ and every $n \ge 1$,
$$
\|T_{A, n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})}
\le \frac{C_{M_{\mathrm{bound}}}}{2\pi} \int_\Gamma \frac{|\lambda|^n}{d_\lambda}\,|d\lambda|.
$$ -/
theorem opNorm_calderonOp_le_contourIntegral {A : ℝ → ℝ} (hA : LipschitzWith 1 A)
    {Γ : PiecewiseC1Contour} (hΓ : IsPositivelyOrientedJordanEnclosingUnitSegment Γ)
    {M_bound : ℝ}
    (hM_le : ∀ lam ∈ Γ.carrier, graphLipBound lam ≤ M_bound)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖calderonOp A n‖ ≤
      (cmmConstant M_bound / (2 * Real.pi)) *
        contourArcIntegral Γ (fun lam : ℂ ↦ ‖lam‖ ^ n / unitSegmentDist lam) := by
  have harc_nonneg : 0 ≤ contourArcIntegral Γ (fun lam : ℂ ↦ ‖lam‖ ^ n / unitSegmentDist lam) := by
    simp only [contourArcIntegral_def]
    refine List.sum_nonneg ?_
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, _, rfl⟩
    exact intervalIntegral.integral_nonneg p.hab fun t _ ↦
      mul_nonneg (div_nonneg (pow_nonneg (norm_nonneg _) _) Metric.infDist_nonneg) (norm_nonneg _)
  have hCM_nn : 0 ≤ cmmConstant M_bound := cmmConstant_nonneg M_bound
  refine opNorm_calderonOp_le_of_test_bound hA hn
    (mul_nonneg (div_nonneg hCM_nn (by positivity)) harc_nonneg) fun {f g} hf hg ↦ ?_
  rw [calderonBilinearForm_eq_contourIntegral hA hΓ hn hf hg, norm_mul, norm_inv]
  have h2pi : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [h2pi]
  have harc_bound : ‖contourIntegral Γ (fun lam : ℂ ↦ lam ^ n * deformedBilinearForm A lam f g)‖ ≤
      (cmmConstant M_bound * ‖hf.toLp‖ * ‖hg.toLp‖) *
        contourArcIntegral Γ (fun lam : ℂ ↦ ‖lam‖ ^ n / unitSegmentDist lam) := by
    refine (norm_contourIntegral_le _ _).trans ?_
    simp only [contourArcIntegral_def]
    have hpull_sum : ∀ ps : List SmoothCurvePiece,
        (∀ p ∈ ps, p ∈ Γ.pieces) →
        (ps.map fun p ↦ ∫ t in p.a..p.b,
          ‖p.γ t ^ n * deformedBilinearForm A (p.γ t) f g‖ * ‖p.γ' t‖).sum ≤
        (cmmConstant M_bound * ‖hf.toLp‖ * ‖hg.toLp‖) *
          (ps.map fun p ↦ ∫ t in p.a..p.b,
            (‖p.γ t‖ ^ n / unitSegmentDist (p.γ t)) * ‖p.γ' t‖).sum := by
      intro ps hsub
      induction ps with
      | nil => simp
      | cons p rest ih =>
        have hp : p ∈ Γ.pieces := hsub p (List.mem_cons_self ..)
        have ih_val := ih fun r hr ↦ hsub r (List.mem_cons_of_mem _ hr)
        obtain ⟨d_min, M_sp, hd_min, _, hbounds⟩ := piece_exists_dist_and_speed_bounds hΓ hp
        simp only [List.map_cons, List.sum_cons, mul_add]
        refine add_le_add ?_ ih_val
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on p.hab ?_ ?_ fun t ht ↦ ?_
        · obtain ⟨t₂, _, hmax_norm⟩ := isCompact_Icc.exists_isMaxOn
            (⟨p.a, left_mem_Icc.mpr p.hab⟩ : (Set.Icc p.a p.b).Nonempty)
            (p.continuousOn.norm.pow n)
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le p.hab]
          refine IntegrableOn.of_bound measure_Icc_lt_top ?_
            ((max (‖p.γ t₂‖ ^ n) 0) * (cmmConstant M_bound / d_min) *
              ‖hf.toLp‖ * ‖hg.toLp‖ * M_sp)
            (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
          · exact (((p.continuousOn.pow n).aestronglyMeasurable measurableSet_Icc).mul
              (aestronglyMeasurable_deformedBilinearForm_on_piece hA hΓ hp hf hg)).norm.mul
              (p.contDeriv.norm.aestronglyMeasurable measurableSet_Icc)
          · obtain ⟨hd_le, hsp_le⟩ := hbounds t ht
            have hγt_not : p.γ t ∉ realUnitSegment :=
              fun hmem ↦ Set.disjoint_left.mp hΓ.2.1 ⟨p, hp, t, ht, rfl⟩ hmem
            have hp_le : ‖p.γ t‖ ^ n ≤ max (‖p.γ t₂‖ ^ n) 0 :=
              (hmax_norm ht).trans (le_max_left _ _)
            have hCM_le : cmmConstant (graphLipBound (p.γ t)) ≤ cmmConstant M_bound :=
              cmmConstant_mono (graphLipBound_nonneg hγt_not)
                (hM_le (p.γ t) ⟨p, hp, t, ht, rfl⟩)
            have hr_le : ‖deformedBilinearForm A (p.γ t) f g‖ ≤
                (cmmConstant M_bound / d_min) * ‖hf.toLp‖ * ‖hg.toLp‖ := by
              calc ‖deformedBilinearForm A (p.γ t) f g‖
                  ≤ (cmmConstant (graphLipBound (p.γ t)) / unitSegmentDist (p.γ t)) *
                      ‖hf.toLp‖ * ‖hg.toLp‖ :=
                    norm_deformedBilinearForm_le hA hγt_not hf hg
                _ ≤ (cmmConstant M_bound / d_min) * ‖hf.toLp‖ * ‖hg.toLp‖ := by
                    have hdiv : cmmConstant (graphLipBound (p.γ t)) / unitSegmentDist (p.γ t) ≤
                        cmmConstant M_bound / d_min :=
                      div_le_div₀ hCM_nn hCM_le hd_min hd_le
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)) (norm_nonneg _)
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
              norm_mul, norm_pow]
            calc (‖p.γ t‖ ^ n * ‖deformedBilinearForm A (p.γ t) f g‖) * ‖p.γ' t‖
                ≤ ((max (‖p.γ t₂‖ ^ n) 0) *
                    ((cmmConstant M_bound / d_min) * ‖hf.toLp‖ * ‖hg.toLp‖)) * M_sp := by
                  gcongr
              _ = (max (‖p.γ t₂‖ ^ n) 0) * (cmmConstant M_bound / d_min) *
                    ‖hf.toLp‖ * ‖hg.toLp‖ * M_sp := by ring
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le p.hab]
          have hcont_dist : ContinuousOn (fun t : ℝ ↦ unitSegmentDist (p.γ t)) (Set.Icc p.a p.b) :=
            (Metric.continuous_infDist_pt realUnitSegment).comp_continuousOn p.continuousOn
          have hcont_rhs : ContinuousOn
              (fun t : ℝ ↦ (‖p.γ t‖ ^ n / unitSegmentDist (p.γ t)) * ‖p.γ' t‖)
              (Set.Icc p.a p.b) :=
            (((p.continuousOn.norm.pow n).div hcont_dist
              fun t ht ↦ ne_of_gt (lt_of_lt_of_le hd_min (hbounds t ht).1)).mul p.contDeriv.norm)
          exact (hcont_rhs.integrableOn_Icc (μ := volume)).const_mul
            (cmmConstant M_bound * ‖hf.toLp‖ * ‖hg.toLp‖)
        · have hγt_not : p.γ t ∉ realUnitSegment :=
            fun hmem ↦ Set.disjoint_left.mp hΓ.2.1 ⟨p, hp, t, ht, rfl⟩ hmem
          have hdist_nn : 0 ≤ unitSegmentDist (p.γ t) := Metric.infDist_nonneg
          have hCM_le : cmmConstant (graphLipBound (p.γ t)) ≤ cmmConstant M_bound :=
            cmmConstant_mono (graphLipBound_nonneg hγt_not)
              (hM_le (p.γ t) ⟨p, hp, t, ht, rfl⟩)
          calc ‖p.γ t ^ n * deformedBilinearForm A (p.γ t) f g‖ * ‖p.γ' t‖
              = (‖p.γ t‖ ^ n * ‖deformedBilinearForm A (p.γ t) f g‖) * ‖p.γ' t‖ := by
                rw [norm_mul, norm_pow]
            _ ≤ (‖p.γ t‖ ^ n * ((cmmConstant (graphLipBound (p.γ t)) /
                  unitSegmentDist (p.γ t)) * ‖hf.toLp‖ * ‖hg.toLp‖)) * ‖p.γ' t‖ := by
                gcongr
                exact norm_deformedBilinearForm_le hA hγt_not hf hg
            _ ≤ (‖p.γ t‖ ^ n * ((cmmConstant M_bound /
                  unitSegmentDist (p.γ t)) * ‖hf.toLp‖ * ‖hg.toLp‖)) * ‖p.γ' t‖ := by
                gcongr
            _ = (cmmConstant M_bound * ‖hf.toLp‖ * ‖hg.toLp‖) *
                  ((‖p.γ t‖ ^ n / unitSegmentDist (p.γ t)) * ‖p.γ' t‖) := by ring
    exact hpull_sum Γ.pieces fun _ hp ↦ hp
  calc (2 * Real.pi)⁻¹ *
        ‖contourIntegral Γ (fun lam : ℂ ↦ lam ^ n * deformedBilinearForm A lam f g)‖
      ≤ (2 * Real.pi)⁻¹ *
          ((cmmConstant M_bound * ‖hf.toLp‖ * ‖hg.toLp‖) *
            contourArcIntegral Γ (fun lam : ℂ ↦ ‖lam‖ ^ n / unitSegmentDist lam)) :=
        mul_le_mul_of_nonneg_left harc_bound (by positivity)
    _ = ((cmmConstant M_bound / (2 * Real.pi)) *
          contourArcIntegral Γ (fun lam : ℂ ↦ ‖lam‖ ^ n / unitSegmentDist lam)) *
          ‖hf.toLp‖ * ‖hg.toLp‖ := by ring

end Papers.arxiv_2610_20489
