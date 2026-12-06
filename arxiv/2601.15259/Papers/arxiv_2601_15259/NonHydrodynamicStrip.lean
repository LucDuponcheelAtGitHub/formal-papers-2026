module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.NonHydrodynamicContour

/-!
# Continuity of $y_\beta$, Uniform Strip Bounds, and Dissipation-Rate Ratios

Continuity of the non-hydrodynamic root coordinate $\beta \mapsto y_\beta$ on $(0, \infty)$,
uniform horizontal-strip pole isolation and $L^1$ remainder bounds for $\beta' \in
[\beta, \beta + \varepsilon]$, and the shifted-strip dissipation-rate limit theorem for
`arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.continuousAt_zetaImagCoord`:
  continuity of $\beta \mapsto y_\beta$ on $(0, \infty)$.
* `Papers.arxiv_2601_15259.exists_uniform_strip_nonhydro_bound`:
  uniform pole isolation and $L^1$ strip remainder bounds for $\beta' \in [\beta, \beta +
  \varepsilon]$ when $\sqrt{\pi/2} \le \beta$.
* `Papers.arxiv_2601_15259.mul_dissipationRate_eq_shifted_strip_ratio`,
  `Papers.arxiv_2601_15259.tendsto_nonHydrodynamic_dissipationRate_of_tendsto`:
  exact $\tau\,\Delta[\hat{\rho}]$ shifted-strip quotient identity and Knudsen limit theorem for
  families $\tau\,r(\tau) \to \beta^+$.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 3.3
  (`Theorem \ref{mainthm}`(2), lines 247--254) and Section 5.2 (lines 546--692).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped Interval

namespace Papers.arxiv_2601_15259

/-! ### 1. Continuity of $y_\beta$ and Uniform Strip Remainder Bounds -/

/-- Continuity of the non-hydrodynamic root coordinate $\beta \mapsto y_\beta$ on
$(0, \infty)$. -/
theorem continuousAt_zetaImagCoord {β : ℝ} (hβ : 0 < β) :
    ContinuousAt zetaImagCoord β := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let y : ℝ := zetaImagCoord β
  have hy : plasmaDispersionImagAxis y = β := plasmaDispersionImagAxis_zetaImagCoord hβ
  have hlt1 : plasmaDispersionImagAxis (y - ε) < β :=
    hy ▸ strictMono_plasmaDispersionImagAxis (by linarith)
  have hlt2 : β < plasmaDispersionImagAxis (y + ε) :=
    hy ▸ strictMono_plasmaDispersionImagAxis (by linarith)
  let δ : ℝ := min (β / 2)
    (min (β - plasmaDispersionImagAxis (y - ε)) (plasmaDispersionImagAxis (y + ε) - β))
  refine ⟨δ, lt_min (half_pos hβ) (lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)),
    fun {β'} hβ' ↦ ?_⟩
  rw [Real.dist_eq] at hβ' ⊢
  have h1 : δ ≤ β / 2 := min_le_left _ _
  have h2 : δ ≤ β - plasmaDispersionImagAxis (y - ε) := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ ≤ plasmaDispersionImagAxis (y + ε) - β :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hβ'_pos : 0 < β' := by linarith [(abs_lt.mp hβ').1]
  have hlo : y - ε < zetaImagCoord β' :=
    (lt_zetaImagCoord_iff hβ'_pos).mpr (by linarith [(abs_lt.mp hβ').1])
  have hhi : zetaImagCoord β' < y + ε :=
    (zetaImagCoord_lt_iff hβ'_pos).mpr (by linarith [(abs_lt.mp hβ').2])
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma exists_ball_inj_plasmaDispersionBranchPos (z₀ : ℂ)
    (hf' : deriv plasmaDispersionBranchPos z₀ ≠ 0) :
    ∃ r > 0, Set.InjOn plasmaDispersionBranchPos (Metric.ball z₀ r) := by
  let f' : ℂ → ℂ := deriv plasmaDispersionBranchPos
  have hf'_cont : Continuous f' := by
    rw [show f' = fun ζ : ℂ ↦ -1 - ζ * plasmaDispersionBranchPos ζ from
      funext deriv_plasmaDispersionBranchPos]
    exact continuous_const.sub
      (continuous_id.mul differentiable_plasmaDispersionBranchPos.continuous)
  have hlt : 0 < ‖f' z₀‖ / 2 := half_pos (norm_pos_iff.mpr hf')
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hf'_cont.continuousAt (‖f' z₀‖ / 2) hlt
  refine ⟨r, hr, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
  by_contra hne
  let γ : ℝ → ℂ := fun s ↦ z₁ + (s : ℂ) * (z₂ - z₁)
  have hγ_ball : ∀ s ∈ uIcc (0 : ℝ) 1, γ s ∈ Metric.ball z₀ r := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    have heq_s : γ s - z₀ = ((1 - s : ℝ) : ℂ) * (z₁ - z₀) + (s : ℂ) * (z₂ - z₀) := by
      dsimp only [γ]; push_cast; ring
    rw [Metric.mem_ball, Complex.dist_eq, heq_s]
    have h1 : ‖((1 - s : ℝ) : ℂ) * (z₁ - z₀)‖ = (1 - s) * ‖z₁ - z₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    have h2 : ‖(s : ℂ) * (z₂ - z₀)‖ = s * ‖z₂ - z₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have hle1 : (1 - s) * ‖z₁ - z₀‖ ≤ (1 - s) * r :=
      mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hz₁).le (sub_nonneg.mpr hs.2)
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simpa [γ] using mem_ball_iff_norm.mp hz₁
    · have hlt2 : s * ‖z₂ - z₀‖ < s * r :=
        mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hz₂) hs0
      calc ‖((1 - s : ℝ) : ℂ) * (z₁ - z₀) + (s : ℂ) * (z₂ - z₀)‖
          ≤ ‖((1 - s : ℝ) : ℂ) * (z₁ - z₀)‖ + ‖(s : ℂ) * (z₂ - z₀)‖ := norm_add_le _ _
        _ = (1 - s) * ‖z₁ - z₀‖ + s * ‖z₂ - z₀‖ := by rw [h1, h2]
        _ < (1 - s) * r + s * r := add_lt_add_of_le_of_lt hle1 hlt2
        _ = r := by ring
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ plasmaDispersionBranchPos (γ t))
        ((z₂ - z₁) * f' (γ s)) s := fun s _ ↦ by
    have hγd : HasDerivAt γ (z₂ - z₁) s := by
      simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (z₂ - z₁)).const_add z₁
    have hz := (hasDerivAt_plasmaDispersionBranchPos (γ s)).comp s hγd
    rw [← deriv_plasmaDispersionBranchPos] at hz
    exact hz.congr_deriv (by ring)
  have hint_c : Continuous (fun s : ℝ ↦ f' (γ s)) :=
    hf'_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul hint_c).intervalIntegrable 0 1)
  have hγ0 : γ 0 = z₁ := by simp [γ]
  have hγ1 : γ 1 = z₂ := by simp [γ]
  rw [hγ1, hγ0, heq, sub_self, intervalIntegral.integral_const_mul] at hftc
  have hint0 : (∫ s in (0 : ℝ)..1, f' (γ s)) = 0 :=
    (mul_eq_zero.mp hftc).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  have hbd : ‖(∫ s in (0 : ℝ)..1, f' (γ s)) - f' z₀‖ ≤ ‖f' z₀‖ / 2 := by
    have hsub_eq : (∫ s in (0 : ℝ)..1, f' (γ s)) - f' z₀ =
        ∫ s in (0 : ℝ)..1, (f' (γ s) - f' z₀) := by
      rw [intervalIntegral.integral_sub (hint_c.intervalIntegrable 0 1)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hsub_eq]
    have hle_pt : ∀ s ∈ Ι (0 : ℝ) 1, ‖f' (γ s) - f' z₀‖ ≤ ‖f' z₀‖ / 2 := fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      have hmem : γ s ∈ Metric.ball z₀ r :=
        hγ_ball s (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ⟨hs.1.le, hs.2⟩)
      simpa only [Complex.dist_eq] using (hball hmem).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hle_pt
    simpa using hle
  rw [hint0, zero_sub, norm_neg] at hbd
  linarith

private lemma exists_uniform_pole_isolation {β : ℝ} (hβ_crit : Real.sqrt (Real.pi / 2) ≤ β) :
    ∃ ε > 0, ∃ Y > 0, ∃ Y_gap > 0, zetaImagCoord β < Y ∧ Y < Y_gap ∧
      (∀ β' ∈ Icc β (β + ε),
        zetaImagCoord β' + (Y - zetaImagCoord β) / 2 ≤ Y ∧
        (∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ β'⁻¹ →
          plasmaDispersionBranchPos ζ = Complex.I * (β' : ℂ) →
          ζ = plasmaDispersionRoot β')) := by
  have hβ : 0 < β := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hβ_crit
  have hy_nn : 0 ≤ zetaImagCoord β := (zero_le_zetaImagCoord_iff hβ).mpr hβ_crit
  obtain ⟨δ, hδ, huniq₀⟩ :=
    exists_strip_unique_root_plasmaDispersionBranchPos hβ (inv_pos.mpr hβ).le
  let Y : ℝ := zetaImagCoord β + δ / 2
  let Y_gap : ℝ := zetaImagCoord β + 3 * δ / 4
  have hy_cont : ContinuousAt zetaImagCoord β := continuousAt_zetaImagCoord hβ
  have hroot_cont : ContinuousAt plasmaDispersionRoot β := by
    rw [plasmaDispersionRoot_def]
    exact (Complex.continuous_ofReal.continuousAt.comp hy_cont).neg.mul continuousAt_const
  obtain ⟨r_inj, hr_inj, hinj⟩ := exists_ball_inj_plasmaDispersionBranchPos
    (plasmaDispersionRoot β) (deriv_plasmaDispersionBranchPos_plasmaDispersionRoot_ne_zero hβ)
  obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.continuousAt_iff.mp hy_cont (δ / 4) (by linarith [hδ.1])
  obtain ⟨ε₂, hε₂, hε₂_sub⟩ := Metric.continuousAt_iff.mp hroot_cont (r_inj / 2) (half_pos hr_inj)
  have huniq_near : ∃ ε > 0, ∀ β' ∈ Icc β (β + ε),
      ∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ β'⁻¹ →
        plasmaDispersionBranchPos ζ = Complex.I * (β' : ℂ) →
        ζ = plasmaDispersionRoot β' := by
    by_contra! hbad
    have hchoose : ∀ n : ℕ, ∃ β' ∈ Icc β (β + ((n : ℝ) + 1)⁻¹),
        ∃ ζ : ℂ, -Y_gap ≤ ζ.im ∧ ζ.im ≤ β'⁻¹ ∧
          plasmaDispersionBranchPos ζ = Complex.I * (β' : ℂ) ∧
          ζ ≠ plasmaDispersionRoot β' := fun n ↦ hbad ((n : ℝ) + 1)⁻¹ (by positivity)
    choose βs hβs ζs hζ_low hζ_high hζ_eq hζ_ne using hchoose
    let M_im : ℝ := max Y_gap β⁻¹
    obtain ⟨C_Z, _, hC_Z⟩ := norm_plasmaDispersionBranchPos_le_of_strip M_im
    let R : ℝ := max 1 (C_Z / β + 1)
    let K : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {ζ : ℂ | -Y_gap ≤ ζ.im ∧ ζ.im ≤ β⁻¹}
    have hK_cpct : IsCompact K := (isCompact_closedBall (0 : ℂ) R).inter_right
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))
    have hζ_mem : ∀ n : ℕ, ζs n ∈ K := fun n ↦ by
      have hβn : β ≤ βs n := (hβs n).1
      have hβn_pos : 0 < βs n := hβ.trans_le hβn
      have him_high : (ζs n).im ≤ β⁻¹ := (hζ_high n).trans (inv_anti₀ hβ hβn)
      have him_abs : |(ζs n).im| ≤ M_im := abs_le.mpr
        ⟨by linarith [hζ_low n, le_max_left Y_gap β⁻¹], him_high.trans (le_max_right _ _)⟩
      have hball : ζs n ∈ Metric.closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff]; by_contra! hgt
        have hζ0 : ζs n ≠ 0 := norm_ne_zero_iff.mp (by linarith [le_max_left 1 (C_Z / β + 1)])
        have hZ := hC_Z (ζs n) hζ0 him_abs
        rw [hζ_eq n, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hβn_pos.le] at hZ
        have hCβ : C_Z / β < ‖ζs n‖ :=
          lt_of_lt_of_le (by linarith [le_max_right 1 (C_Z / β + 1)]) hgt.le
        have hlt : C_Z * ‖ζs n‖⁻¹ < β := by
          rw [← div_eq_mul_inv, div_lt_iff₀ (norm_pos_iff.mpr hζ0)]
          rw [div_lt_iff₀ hβ] at hCβ; linarith
        linarith
      exact ⟨hball, hζ_low n, him_high⟩
    obtain ⟨ζ_lim, hζ_limK, φ, hφ_mono, hφ_lim⟩ := hK_cpct.tendsto_subseq hζ_mem
    have hβ_lim : Tendsto (fun n : ℕ ↦ βs (φ n)) atTop (𝓝 β) := by
      have h0 : Tendsto (fun n : ℕ ↦ β + ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 β) := by
        simpa using (tendsto_const_nhds (x := β)).add (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun n ↦ (hβs (φ n)).1)
        (Eventually.of_forall fun n ↦ (hβs (φ n)).2)
    have hZ_lim : plasmaDispersionBranchPos ζ_lim = Complex.I * (β : ℂ) := tendsto_nhds_unique
      (differentiable_plasmaDispersionBranchPos.continuous.continuousAt.tendsto.comp hφ_lim)
      ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        hβ_lim)).congr fun n ↦ (hζ_eq (φ n)).symm)
    have hlow_lim : -(zetaImagCoord β + δ) ≤ ζ_lim.im := by
      have h1 := hζ_limK.2.1; dsimp only [Y_gap] at h1; linarith [hδ.1]
    have hlim_eq : ζ_lim = plasmaDispersionRoot β := huniq₀ ζ_lim hlow_lim hζ_limK.2.2 hZ_lim
    have hev1 : ∀ᶠ n : ℕ in atTop, ζs (φ n) ∈ Metric.ball (plasmaDispersionRoot β) r_inj :=
      hlim_eq ▸ hφ_lim (Metric.ball_mem_nhds _ hr_inj)
    have hev2 : ∀ᶠ n : ℕ in atTop,
        plasmaDispersionRoot (βs (φ n)) ∈ Metric.ball (plasmaDispersionRoot β) r_inj := by
      filter_upwards [hβ_lim (Metric.ball_mem_nhds β hε₂)] with n hn
      exact Metric.mem_ball.mpr ((hε₂_sub hn).trans (half_lt_self hr_inj))
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    exact hζ_ne (φ n) (hinj hn1 hn2 ((hζ_eq (φ n)).trans
      (plasmaDispersionBranchPos_plasmaDispersionRoot (hβ.trans_le (hβs (φ n)).1)).symm))
  obtain ⟨ε₀, hε₀, huniq_ε⟩ := huniq_near
  refine ⟨min ε₀ (ε₁ / 2), lt_min hε₀ (half_pos hε₁), Y, by dsimp only [Y]; linarith [hδ.1],
    Y_gap, by dsimp only [Y_gap]; linarith [hδ.1], by dsimp only [Y]; linarith [hδ.1],
    by dsimp only [Y, Y_gap]; linarith [hδ.1], fun β' hβ' ↦ ?_⟩
  have h1 : |β' - β| < ε₁ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hβ'.1)]
    exact (sub_le_iff_le_add'.mpr hβ'.2).trans_lt (by linarith [min_le_right ε₀ (ε₁ / 2)])
  have hy' : |zetaImagCoord β' - zetaImagCoord β| < δ / 4 := by
    simpa [Real.dist_eq] using hε₁_sub (by simpa [Real.dist_eq] using h1)
  have hle_y : zetaImagCoord β' + (Y - zetaImagCoord β) / 2 ≤ Y := by
    have := (abs_lt.mp hy').2; dsimp only [Y]; linarith
  exact ⟨hle_y, huniq_ε β' ⟨hβ'.1, by linarith [hβ'.2, min_le_left ε₀ (ε₁ / 2)]⟩⟩

/-- Uniform pole isolation, spectral-gap separation, and $L^1$ horizontal-strip remainder bounds
for $\beta' \in [\beta, \beta + \varepsilon]$ when $\sqrt{\pi/2} \le \beta$. -/
theorem exists_uniform_strip_nonhydro_bound {β : ℝ} (hβ_crit : Real.sqrt (Real.pi / 2) ≤ β) :
    ∃ ε > 0, ∃ Y > 0, ∃ Y_gap > 0, ∃ δ₀ > 0, ∃ K > 0, Y < Y_gap ∧
      (∀ β' ∈ Icc β (β + ε), zetaImagCoord β' + δ₀ ≤ Y ∧
        (∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ β'⁻¹ →
          plasmaDispersionBranchPos ζ = Complex.I * (β' : ℂ) →
          ζ = plasmaDispersionRoot β')) ∧
      (∀ {r τ : ℝ}, 0 < r → 0 < τ → τ * r ∈ Icc β (β + ε) → ∀ {t : ℝ}, 0 ≤ t →
        ‖∫ x : ℝ, bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I)‖ ≤
          K * Real.exp (-(1 + (τ * r) * Y) * t / τ) ∧
        ‖∫ x : ℝ, bgkQ2StripRemainder r τ t Y x‖ ≤
          K * Real.exp (-(1 + (τ * r) * Y) * t / τ)) := by
  have hβ : 0 < β := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hβ_crit
  obtain ⟨ε, hε, Y, hY_pos, Y_gap, hYg_pos, hY_lowβ, hY_lt, hiso⟩ :=
    exists_uniform_pole_isolation hβ_crit
  have hδ₀_pos : 0 < (Y - zetaImagCoord β) / 2 := half_pos (sub_pos.mpr hY_lowβ)
  obtain ⟨K₀, hK₀, hZ₀⟩ := norm_plasmaDispersionBranchPos_le_of_strip Y
  obtain ⟨K₁, hK₁, hZ₁⟩ := norm_plasmaDispersionBranchPos_add_inv_le_of_strip Y
  let R_unif : ℝ := max 1 (2 * K₀ / β)
  have hR1 : 1 ≤ R_unif := le_max_left _ _
  have hR_pos : 0 < R_unif := by positivity
  let C₁_unif : ℝ := 2 * K₁ / β
  let C₂_unif : ℝ := 2 * ((β + ε) * K₁ + K₀) / β ^ 2
  have hden_ne : ∀ p : ℝ × ℝ, p ∈ Icc (-R_unif) R_unif ×ˢ Icc β (β + ε) →
      Complex.I * (p.2 : ℂ) - plasmaDispersionBranchPos ((p.1 : ℂ) - (Y : ℂ) * Complex.I) ≠
        0 := by
    rintro ⟨x, β'⟩ ⟨_, hβ'⟩ h0
    have hβ'_pos : 0 < β' := hβ.trans_le hβ'.1
    have hζ_im : ((x : ℂ) - (Y : ℂ) * Complex.I).im = -Y := by simp
    have hle_inv : -Y ≤ β'⁻¹ := by linarith [inv_pos.mpr hβ'_pos, hY_pos]
    have hroot := (hiso β' hβ').2 ((x : ℂ) - (Y : ℂ) * Complex.I)
      (by rw [hζ_im]; linarith) (by rw [hζ_im]; exact hle_inv) (sub_eq_zero.mp h0).symm
    have him := congrArg Complex.im hroot
    rw [hζ_im, plasmaDispersionRoot_im] at him
    have := (hiso β' hβ').1
    linarith
  have hζ_ne : ∀ x : ℝ, (x : ℂ) - (Y : ℂ) * Complex.I ≠ 0 := fun x h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  let S_cpct : Set (ℝ × ℝ) := Icc (-R_unif) R_unif ×ˢ Icc β (β + ε)
  have hS_cpct : IsCompact S_cpct := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S_cpct.Nonempty := ⟨(0, β), ⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ ‖bgkW1BranchPos p.2 ((p.1 : ℂ) - (Y : ℂ) * Complex.I)‖
  let g₂ : ℝ × ℝ → ℝ := fun p ↦
    ‖bgkW2BranchPos p.2 ((p.1 : ℂ) - (Y : ℂ) * Complex.I) +
      1 / (Complex.I * (p.2 : ℂ) * ((p.1 : ℂ) - (Y : ℂ) * Complex.I))‖
  have hζ_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) - (Y : ℂ) * Complex.I) := by fun_prop
  have hZ_cont : Continuous (fun p : ℝ × ℝ ↦
      plasmaDispersionBranchPos ((p.1 : ℂ) - (Y : ℂ) * Complex.I)) :=
    differentiable_plasmaDispersionBranchPos.continuous.comp hζ_cont
  have hg₁_cont : ContinuousOn g₁ S_cpct := by
    refine ContinuousOn.norm ?_
    simp_rw [bgkW1BranchPos_def]
    exact ((hζ_cont.continuousOn.mul hZ_cont.continuousOn).add continuousOn_const).div
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp continuous_snd).continuousOn).sub
        hZ_cont.continuousOn) hden_ne
  have hg₂_cont : ContinuousOn g₂ S_cpct := by
    refine ContinuousOn.norm ?_
    simp_rw [bgkW2BranchPos_def]
    refine (hZ_cont.continuousOn.div
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp continuous_snd).continuousOn).sub
        hZ_cont.continuousOn) hden_ne).add ?_
    refine continuousOn_const.div
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp continuous_snd).continuousOn).mul
        hζ_cont.continuousOn) fun p hp ↦ ?_
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (hβ.trans_le hp.2.1).ne')) (hζ_ne p.1)
  obtain ⟨p₁, _, hp₁⟩ := hS_cpct.exists_isMaxOn hS_ne hg₁_cont
  obtain ⟨p₂, _, hp₂⟩ := hS_cpct.exists_isMaxOn hS_ne hg₂_cont
  let M₁ : ℝ := max (g₁ p₁) 0
  let M₂ : ℝ := max (g₂ p₂) 0
  let C'_unif : ℝ := max 1 (max (max M₁ M₂ * (1 + R_unif ^ 2)) (max (2 * C₁_unif) (2 * C₂_unif)))
  have hC'_pos : 0 < C'_unif := by positivity
  have htail_bd : ∀ β' ∈ Icc β (β + ε), ∀ x : ℝ, R_unif ≤ |x| →
      g₁ (x, β') ≤ C₁_unif * (|x| ^ 2)⁻¹ ∧ g₂ (x, β') ≤ C₂_unif * (|x| ^ 2)⁻¹ := by
    intro β' hβ' x hx
    set ζ : ℂ := (x : ℂ) - (Y : ℂ) * Complex.I
    have hβ'_pos : 0 < β' := hβ.trans_le hβ'.1
    have hnorm_x : |x| ≤ ‖ζ‖ := by simpa [ζ] using Complex.abs_re_le_norm ζ
    have hnorm_R : R_unif ≤ ‖ζ‖ := hx.trans hnorm_x
    have hnorm_1 : 1 ≤ ‖ζ‖ := hR1.trans hnorm_R
    have hζ0 : ζ ≠ 0 := hζ_ne x
    have hζn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have himY : |ζ.im| ≤ Y := by simp [ζ, abs_of_pos hY_pos]
    have hZ0_bd := hZ₀ ζ hζ0 himY
    have hZ1_bd := hZ₁ ζ hζ0 himY
    have hZ_half : ‖plasmaDispersionBranchPos ζ‖ ≤ β' / 2 := by
      refine hZ0_bd.trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ hζn]
      have hK_le : 2 * K₀ / β ≤ ‖ζ‖ := (le_max_right _ _).trans hnorm_R
      have hmul : 2 * K₀ ≤ β * ‖ζ‖ := by rwa [div_le_iff₀' hβ] at hK_le
      nlinarith [hβ'.1]
    have hnorm_Iβ' : ‖Complex.I * (β' : ℂ)‖ = β' := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hβ'_pos.le]
    have hden_ge : β / 2 ≤ ‖Complex.I * (β' : ℂ) - plasmaDispersionBranchPos ζ‖ := by
      have htri := norm_sub_norm_le (Complex.I * (β' : ℂ)) (plasmaDispersionBranchPos ζ)
      rw [hnorm_Iβ'] at htri; linarith [hβ'.1]
    have hden_ne' : Complex.I * (β' : ℂ) - plasmaDispersionBranchPos ζ ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith)
    have hnum1 : ‖ζ * plasmaDispersionBranchPos ζ + 1‖ ≤ K₁ * ‖ζ‖⁻¹ ^ 2 := by
      rw [show ζ * plasmaDispersionBranchPos ζ + 1 = ζ * (plasmaDispersionBranchPos ζ + 1 / ζ)
        by field_simp [hζ0], norm_mul]
      calc ‖ζ‖ * ‖plasmaDispersionBranchPos ζ + 1 / ζ‖
          ≤ ‖ζ‖ * (K₁ * ‖ζ‖⁻¹ ^ 3) := by gcongr
        _ = K₁ * ‖ζ‖⁻¹ ^ 2 := by simp only [inv_pow]; field_simp [hζn.ne']
    have hx_pos : 0 < |x| := lt_of_lt_of_le (by positivity) hx
    have hinv2 : ‖ζ‖⁻¹ ^ 2 ≤ (|x| ^ 2)⁻¹ := by
      simpa only [inv_pow] using
        inv_anti₀ (sq_pos_of_pos hx_pos) (sq_le_sq' (by linarith) hnorm_x)
    have hg1 : g₁ (x, β') ≤ C₁_unif * (|x| ^ 2)⁻¹ := by
      dsimp only [g₁]; rw [bgkW1BranchPos_apply, norm_div]
      calc ‖ζ * plasmaDispersionBranchPos ζ + 1‖ /
            ‖Complex.I * (β' : ℂ) - plasmaDispersionBranchPos ζ‖
          ≤ (K₁ * ‖ζ‖⁻¹ ^ 2) / (β / 2) := div_le_div₀ (by positivity) hnum1 (half_pos hβ) hden_ge
        _ = C₁_unif * ‖ζ‖⁻¹ ^ 2 := by dsimp only [C₁_unif]; ring
        _ ≤ C₁_unif * (|x| ^ 2)⁻¹ := by gcongr
    have hg2 : g₂ (x, β') ≤ C₂_unif * (|x| ^ 2)⁻¹ := by
      have hβ'c : (β' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ'_pos.ne'
      have hIβ' : Complex.I * (β' : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hβ'c
      have hid : bgkW2BranchPos β' ζ + 1 / (Complex.I * (β' : ℂ) * ζ) =
          (Complex.I * (β' : ℂ) * (ζ * plasmaDispersionBranchPos ζ + 1) -
            plasmaDispersionBranchPos ζ) /
          ((Complex.I * (β' : ℂ) - plasmaDispersionBranchPos ζ) *
            (Complex.I * (β' : ℂ) * ζ)) := by
        rw [bgkW2BranchPos_apply]; field_simp [hden_ne', hIβ', hζ0]; ring
      dsimp only [g₂]; rw [hid, norm_div, norm_mul, norm_mul, hnorm_Iβ']
      have hinv1 : ‖ζ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnorm_1
      have hnum2 : ‖Complex.I * (β' : ℂ) * (ζ * plasmaDispersionBranchPos ζ + 1) -
          plasmaDispersionBranchPos ζ‖ ≤ ((β + ε) * K₁ + K₀) * ‖ζ‖⁻¹ := by
        calc ‖_ - _‖ ≤ ‖Complex.I * (β' : ℂ) * (ζ * plasmaDispersionBranchPos ζ + 1)‖ +
              ‖plasmaDispersionBranchPos ζ‖ := norm_sub_le _ _
          _ ≤ β' * (K₁ * ‖ζ‖⁻¹ ^ 2) + K₀ * ‖ζ‖⁻¹ := by rw [norm_mul, hnorm_Iβ']; gcongr
          _ ≤ (β + ε) * (K₁ * (‖ζ‖⁻¹ * 1)) + K₀ * ‖ζ‖⁻¹ := by
              gcongr
              · exact hβ'.2
              · rw [sq]; exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ = ((β + ε) * K₁ + K₀) * ‖ζ‖⁻¹ := by ring
      have hlow : (β / 2) * (β * ‖ζ‖) ≤
          ‖Complex.I * (β' : ℂ) - plasmaDispersionBranchPos ζ‖ * (β' * ‖ζ‖) := by
        gcongr; exact hβ'.1
      calc ‖Complex.I * (β' : ℂ) * (ζ * plasmaDispersionBranchPos ζ + 1) -
              plasmaDispersionBranchPos ζ‖ /
            (‖Complex.I * (β' : ℂ) - plasmaDispersionBranchPos ζ‖ * (β' * ‖ζ‖))
          ≤ (((β + ε) * K₁ + K₀) * ‖ζ‖⁻¹) / ((β / 2) * (β * ‖ζ‖)) :=
            div_le_div₀ (by positivity) hnum2 (by positivity) hlow
        _ = C₂_unif * ‖ζ‖⁻¹ ^ 2 := by
            dsimp only [C₂_unif]; simp only [inv_pow]; field_simp [hβ.ne', hζn.ne']
        _ ≤ C₂_unif * (|x| ^ 2)⁻¹ := by gcongr
    exact ⟨hg1, hg2⟩
  have hpt_bd : ∀ β' ∈ Icc β (β + ε), ∀ x : ℝ,
      g₁ (x, β') ≤ C'_unif * (1 + x ^ 2)⁻¹ ∧ g₂ (x, β') ≤ C'_unif * (1 + x ^ 2)⁻¹ := by
    intro β' hβ' x
    by_cases hx : |x| ≤ R_unif
    · have hmem : (x, β') ∈ S_cpct := ⟨abs_le.mp hx, hβ'⟩
      have h1x : 1 + x ^ 2 ≤ 1 + R_unif ^ 2 := by
        linarith [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2]
      have hb1 : g₁ (x, β') ≤ C'_unif * (1 + x ^ 2)⁻¹ :=
        calc g₁ (x, β') ≤ M₁ := (hp₁ hmem).trans (le_max_left _ _)
          _ ≤ max M₁ M₂ := le_max_left _ _
          _ ≤ max M₁ M₂ * (1 + R_unif ^ 2) * (1 + x ^ 2)⁻¹ := by
              rw [le_mul_inv_iff₀ (by positivity)]
              exact mul_le_mul_of_nonneg_left h1x (le_max_of_le_left (le_max_right _ _))
          _ ≤ C'_unif * (1 + x ^ 2)⁻¹ := by
              gcongr; exact le_max_of_le_right (le_max_left _ _)
      have hb2 : g₂ (x, β') ≤ C'_unif * (1 + x ^ 2)⁻¹ :=
        calc g₂ (x, β') ≤ M₂ := (hp₂ hmem).trans (le_max_left _ _)
          _ ≤ max M₁ M₂ := le_max_right _ _
          _ ≤ max M₁ M₂ * (1 + R_unif ^ 2) * (1 + x ^ 2)⁻¹ := by
              rw [le_mul_inv_iff₀ (by positivity)]
              exact mul_le_mul_of_nonneg_left h1x (le_max_of_le_left (le_max_right _ _))
          _ ≤ C'_unif * (1 + x ^ 2)⁻¹ := by
              gcongr; exact le_max_of_le_right (le_max_left _ _)
      exact ⟨hb1, hb2⟩
    · push Not at hx
      have ⟨ht1, ht2⟩ := htail_bd β' hβ' x hx.le
      have hx_pos : 0 < |x| := by linarith
      have hx_sq_ge : 1 ≤ |x| ^ 2 := by
        simpa using sq_le_sq' (by linarith) (hR1.trans hx.le)
      have h1x : 1 + x ^ 2 ≤ 2 * |x| ^ 2 := by rw [sq_abs]; linarith [sq_abs x]
      have h1_inv : (|x| ^ 2)⁻¹ ≤ 2 * (1 + x ^ 2)⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (sq_pos_of_pos hx_pos)]
        linarith
      have hb1 : g₁ (x, β') ≤ C'_unif * (1 + x ^ 2)⁻¹ :=
        calc g₁ (x, β') ≤ C₁_unif * (|x| ^ 2)⁻¹ := ht1
          _ ≤ C₁_unif * (2 * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1_inv (by positivity)
          _ = (2 * C₁_unif) * (1 + x ^ 2)⁻¹ := by ring
          _ ≤ C'_unif * (1 + x ^ 2)⁻¹ := by
              gcongr; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      have hb2 : g₂ (x, β') ≤ C'_unif * (1 + x ^ 2)⁻¹ :=
        calc g₂ (x, β') ≤ C₂_unif * (|x| ^ 2)⁻¹ := ht2
          _ ≤ C₂_unif * (2 * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1_inv (by positivity)
          _ = (2 * C₂_unif) * (1 + x ^ 2)⁻¹ := by ring
          _ ≤ C'_unif * (1 + x ^ 2)⁻¹ := by
              gcongr; exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
      exact ⟨hb1, hb2⟩
  refine ⟨ε, hε, Y, hY_pos, Y_gap, hYg_pos, (Y - zetaImagCoord β) / 2, hδ₀_pos,
    C'_unif * Real.pi, by positivity, hY_lt, hiso, fun {r τ} hr hτ hβ' {t} ht ↦ ?_⟩
  have hY_low : zetaImagCoord (τ * r) < Y := by linarith [(hiso (τ * r) hβ').1]
  have hint1 :=
    (integrable_bgkQ1BranchPos_shifted hr hτ ht hY_low hY_lt (hiso (τ * r) hβ').2).norm
  have hint2 :=
    (integrable_bgkQ2StripRemainder hr hτ ht hY_pos hY_low hY_lt (hiso (τ * r) hβ').2).norm
  have hdom := integrable_inv_one_add_sq.const_mul C'_unif
  have hI1_le : (∫ x : ℝ, g₁ (x, τ * r)) ≤ C'_unif * Real.pi := by
    have hint_g1 : Integrable (fun x : ℝ ↦ g₁ (x, τ * r)) := by
      refine hdom.mono' ?_ (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hpt_bd (τ * r) hβ' x).1)
      have heq : (fun x : ℝ ↦ g₁ (x, τ * r)) = fun x : ℝ ↦
          ‖bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I)‖ *
            (Real.exp (-(1 + τ * r * Y) * t / τ))⁻¹ := funext fun x ↦ by
        dsimp only [g₁]
        rw [norm_bgkQ1BranchPos_shifted_eq, mul_inv_cancel_right₀ (Real.exp_ne_zero _)]
      rw [heq]; exact (hint1.mul_const _).aestronglyMeasurable
    have hle := integral_mono hint_g1 hdom (fun x ↦ (hpt_bd (τ * r) hβ' x).1)
    rwa [integral_const_mul, integral_univ_inv_one_add_sq] at hle
  have hI2_le : (∫ x : ℝ, g₂ (x, τ * r)) ≤ C'_unif * Real.pi := by
    have hint_g2 : Integrable (fun x : ℝ ↦ g₂ (x, τ * r)) := by
      refine hdom.mono' ?_ (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hpt_bd (τ * r) hβ' x).2)
      have heq : (fun x : ℝ ↦ g₂ (x, τ * r)) = fun x : ℝ ↦
          ‖bgkQ2StripRemainder r τ t Y x‖ * (Real.exp (-(1 + τ * r * Y) * t / τ))⁻¹ :=
        funext fun x ↦ by
          dsimp only [g₂]
          rw [norm_bgkQ2StripRemainder_eq, mul_inv_cancel_right₀ (Real.exp_ne_zero _)]
      rw [heq]; exact (hint2.mul_const _).aestronglyMeasurable
    have hle := integral_mono hint_g2 hdom (fun x ↦ (hpt_bd (τ * r) hβ' x).2)
    rwa [integral_const_mul, integral_univ_inv_one_add_sq] at hle
  refine ⟨(norm_integral_le_integral_norm _).trans ?_,
    (norm_integral_le_integral_norm _).trans ?_⟩
  · simp_rw [norm_bgkQ1BranchPos_shifted_eq, integral_mul_const]
    exact mul_le_mul_of_nonneg_right hI1_le (Real.exp_pos _).le
  · simp_rw [norm_bgkQ2StripRemainder_eq, integral_mul_const]
    exact mul_le_mul_of_nonneg_right hI2_le (Real.exp_pos _).le

/-! ### 2. Shifted-Strip Dissipation-Rate Identity and Knudsen-Limit Bridge -/

/-- Exact shifted-strip quotient identity for $\tau\,\Delta[\hat{\rho}](r, t, \tau)$ when
$t > 0$ and the strip $[-Y_{\mathrm{gap}}, (\tau r)^{-1}]$ contains no pole other than
$\hat{\zeta}_{\tau r}$. -/
theorem mul_dissipationRate_eq_shifted_strip_ratio {A r τ t Y Y_gap : ℝ}
    (hA : A ≠ 0) (hr : 0 < r) (hτ : 0 < τ) (ht : 0 < t) (hY_pos : 0 < Y)
    (hY_low : zetaImagCoord (τ * r) < Y) (hY_gap : Y < Y_gap)
    (huniq : ∀ ζ : ℂ, -Y_gap ≤ ζ.im → ζ.im ≤ (τ * r)⁻¹ →
      plasmaDispersionBranchPos ζ = Complex.I * ((τ * r : ℝ) : ℂ) →
      ζ = plasmaDispersionRoot (τ * r)) :
    (τ : ℂ) * dissipationRate (bgkDensityMode A τ r) t =
      (1 - (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ x : ℝ, bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I)) /
            (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ))) /
        (((1 + (τ * r) * zetaImagCoord (τ * r) : ℝ) : ℂ)⁻¹ +
          (2 * (Real.pi : ℂ) * ((τ * r : ℝ) : ℂ))⁻¹ *
            ((∫ x : ℝ, bgkQ2StripRemainder r τ t Y x) /
              (Real.exp (-(1 + (τ * r) * zetaImagCoord (τ * r)) * t / τ) : ℂ))) := by
  let β' : ℝ := τ * r
  let y' : ℝ := zetaImagCoord β'
  let E : ℂ := (Real.exp (-(1 + β' * y') * t / τ) : ℂ)
  let c : ℂ := (A : ℂ) * (β' : ℂ) ^ 2 * E
  have hβ' : 0 < β' := mul_pos hτ hr
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hA)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hβ'.ne')))
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  have hE_ne : E ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have h1pos : ((1 + β' * y' : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos hβ').ne'
  have hnum : -(τ : ℂ) * deriv (bgkDensityMode A τ r) t = c *
      (1 - (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ x : ℝ, bgkQ1BranchPos r τ t ((x : ℂ) - (Y : ℂ) * Complex.I)) / E)) := by
    rw [bgkDensityDeriv_eq_residue_add_shifted_strip A hr hτ ht hY_low hY_gap huniq]
    dsimp only [c, β', y', E]
    push_cast; field_simp [Complex.two_pi_I_ne_zero, hE_ne]; ring
  have hden : bgkDensityMode A τ r t = c *
      (((1 + β' * y' : ℝ) : ℂ)⁻¹ + (2 * (Real.pi : ℂ) * (β' : ℂ))⁻¹ *
        ((∫ x : ℝ, bgkQ2StripRemainder r τ t Y x) / E)) := by
    rw [bgkDensityMode_eq_residue_add_shifted_strip A hr hτ ht hY_pos hY_low hY_gap huniq]
    dsimp only [c, β', y', E]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    push_cast; field_simp [hpi, hτc, hrc, hE_ne, h1pos]
  rw [dissipationRate_apply, mul_div_assoc', show (τ : ℂ) * -deriv (bgkDensityMode A τ r) t =
    -(τ : ℂ) * deriv (bgkDensityMode A τ r) t by ring, hnum, hden]
  exact mul_div_mul_left _ _ hc_ne

/-- General non-hydrodynamic Knudsen limit $\tau\,\Delta[\hat{\rho}](r(\tau), t, \tau) \to
1 + \beta y_\beta$ as $\tau \to 0^+$ whenever $\tau\,r(\tau) \to \beta^+$ and
$\beta \ge \sqrt{\pi/2}$. -/
theorem tendsto_nonHydrodynamic_dissipationRate_of_tendsto
    {A β t : ℝ} (hA : A ≠ 0) (hβ_crit : Real.sqrt (Real.pi / 2) ≤ β) (ht : 0 < t)
    {r : ℝ → ℝ} (hr_ge : ∀ᶠ τ : ℝ in 𝓝[>] 0, β ≤ τ * r τ)
    (hr_lim : Tendsto (fun τ : ℝ ↦ τ * r τ) (𝓝[>] 0) (𝓝 β)) :
    Tendsto (fun τ : ℝ ↦ τ * dissipationRate (bgkDensityMode A τ (r τ)) t)
      (𝓝[>] 0) (𝓝 ((1 + β * zetaImagCoord β : ℝ) : ℂ)) := by
  have hβ : 0 < β := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hβ_crit
  obtain ⟨ε, hε, Y, hY_pos, Y_gap, hYg_pos, δ₀, hδ₀, K, hK, hY_lt, hiso, hrem⟩ :=
    exists_uniform_strip_nonhydro_bound hβ_crit
  have hev_mem : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ ∧ 0 < r τ ∧ τ * r τ ∈ Icc β (β + ε) := by
    filter_upwards [eventually_mem_nhdsWithin, hr_ge,
        hr_lim (Iio_mem_nhds (lt_add_of_pos_right β hε))]
      with τ (hτ : 0 < τ) hge hlt
    have hr_pos : 0 < r τ := pos_of_mul_pos_right (hβ.trans_le hge) hτ.le
    exact ⟨hτ, hr_pos, hge, hlt.le⟩
  have hexp_zero : Tendsto (fun τ : ℝ ↦ K * Real.exp (-(β * δ₀ * t) / τ)) (𝓝[>] 0) (𝓝 0) := by
    have hneg : Tendsto (fun τ : ℝ ↦ -(β * δ₀ * t) / τ) (𝓝[>] 0) atBot := by
      have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (mul_pos (mul_pos hβ hδ₀) ht))
      simpa [div_eq_mul_inv, neg_mul] using this
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul K
  have hI1_zero : Tendsto (fun τ : ℝ ↦
      (∫ x : ℝ, bgkQ1BranchPos (r τ) τ t ((x : ℂ) - (Y : ℂ) * Complex.I)) /
        (Real.exp (-(1 + (τ * r τ) * zetaImagCoord (τ * r τ)) * t / τ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hev_mem] with τ ⟨hτ, hr_pos, hβ'⟩
    have hbd := (hrem hr_pos hτ hβ' ht.le).1
    rw [exp_shifted_strip_factor (τ * r τ) (zetaImagCoord (τ * r τ)) Y t hτ.ne'] at hbd
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      div_le_iff₀ (Real.exp_pos _)]
    calc ‖∫ x : ℝ, bgkQ1BranchPos (r τ) τ t ((x : ℂ) - (Y : ℂ) * Complex.I)‖
        ≤ K * (Real.exp (-(1 + (τ * r τ) * zetaImagCoord (τ * r τ)) * t / τ) *
            Real.exp (-((τ * r τ) * (Y - zetaImagCoord (τ * r τ))) * t / τ)) := hbd
      _ ≤ (K * Real.exp (-(β * δ₀ * t) / τ)) *
            Real.exp (-(1 + (τ * r τ) * zetaImagCoord (τ * r τ)) * t / τ) := by
          have hsub : δ₀ ≤ Y - zetaImagCoord (τ * r τ) := by linarith [(hiso (τ * r τ) hβ').1]
          have hexp_le : Real.exp (-((τ * r τ) * (Y - zetaImagCoord (τ * r τ))) * t / τ) ≤
              Real.exp (-(β * δ₀ * t) / τ) := Real.exp_le_exp.mpr <|
            div_le_div_of_nonneg_right (by
              have := mul_le_mul hβ'.1 hsub hδ₀.le (hβ.trans_le hβ'.1).le
              nlinarith) hτ.le
          calc K * (Real.exp _ * Real.exp _)
              = (K * Real.exp (-((τ * r τ) * (Y - zetaImagCoord (τ * r τ))) * t / τ)) *
                  Real.exp _ := by ring
            _ ≤ (K * Real.exp (-(β * δ₀ * t) / τ)) * Real.exp _ := by gcongr
  have hI2_zero : Tendsto (fun τ : ℝ ↦
      (∫ x : ℝ, bgkQ2StripRemainder (r τ) τ t Y x) /
        (Real.exp (-(1 + (τ * r τ) * zetaImagCoord (τ * r τ)) * t / τ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hev_mem] with τ ⟨hτ, hr_pos, hβ'⟩
    have hbd := (hrem hr_pos hτ hβ' ht.le).2
    rw [exp_shifted_strip_factor (τ * r τ) (zetaImagCoord (τ * r τ)) Y t hτ.ne'] at hbd
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      div_le_iff₀ (Real.exp_pos _)]
    calc ‖∫ x : ℝ, bgkQ2StripRemainder (r τ) τ t Y x‖
        ≤ K * (Real.exp (-(1 + (τ * r τ) * zetaImagCoord (τ * r τ)) * t / τ) *
            Real.exp (-((τ * r τ) * (Y - zetaImagCoord (τ * r τ))) * t / τ)) := hbd
      _ ≤ (K * Real.exp (-(β * δ₀ * t) / τ)) *
            Real.exp (-(1 + (τ * r τ) * zetaImagCoord (τ * r τ)) * t / τ) := by
          have hsub : δ₀ ≤ Y - zetaImagCoord (τ * r τ) := by linarith [(hiso (τ * r τ) hβ').1]
          have hexp_le : Real.exp (-((τ * r τ) * (Y - zetaImagCoord (τ * r τ))) * t / τ) ≤
              Real.exp (-(β * δ₀ * t) / τ) := Real.exp_le_exp.mpr <|
            div_le_div_of_nonneg_right (by
              have := mul_le_mul hβ'.1 hsub hδ₀.le (hβ.trans_le hβ'.1).le
              nlinarith) hτ.le
          calc K * (Real.exp _ * Real.exp _)
              = (K * Real.exp (-((τ * r τ) * (Y - zetaImagCoord (τ * r τ))) * t / τ)) *
                  Real.exp _ := by ring
            _ ≤ (K * Real.exp (-(β * δ₀ * t) / τ)) * Real.exp _ := by gcongr
  have hy_lim : Tendsto (fun τ : ℝ ↦ zetaImagCoord (τ * r τ)) (𝓝[>] 0) (𝓝 (zetaImagCoord β)) :=
    (continuousAt_zetaImagCoord hβ).tendsto.comp hr_lim
  have hmain_den : Tendsto (fun τ : ℝ ↦ ((1 + (τ * r τ) * zetaImagCoord (τ * r τ) : ℝ) : ℂ)⁻¹)
      (𝓝[>] 0) (𝓝 (((1 + β * zetaImagCoord β : ℝ) : ℂ)⁻¹)) := by
    have h1 : Tendsto (fun τ : ℝ ↦ ((1 + (τ * r τ) * zetaImagCoord (τ * r τ) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((1 + β * zetaImagCoord β : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (hr_lim.mul hy_lim))
    exact h1.inv₀ (Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos hβ).ne')
  have hden_lim : Tendsto (fun τ : ℝ ↦
      ((1 + (τ * r τ) * zetaImagCoord (τ * r τ) : ℝ) : ℂ)⁻¹ +
        (2 * (Real.pi : ℂ) * ((τ * r τ : ℝ) : ℂ))⁻¹ *
          ((∫ x : ℝ, bgkQ2StripRemainder (r τ) τ t Y x) /
            (Real.exp (-(1 + (τ * r τ) * zetaImagCoord (τ * r τ)) * t / τ) : ℂ)))
      (𝓝[>] 0) (𝓝 (((1 + β * zetaImagCoord β : ℝ) : ℂ)⁻¹)) := by
    have hpref : Tendsto (fun τ : ℝ ↦ (2 * (Real.pi : ℂ) * ((τ * r τ : ℝ) : ℂ))⁻¹)
        (𝓝[>] 0) (𝓝 ((2 * (Real.pi : ℂ) * (β : ℂ))⁻¹)) :=
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim)).inv₀
        (mul_ne_zero (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne')
          (Complex.ofReal_ne_zero.mpr hβ.ne'))
    simpa only [mul_zero, add_zero] using hmain_den.add (hpref.mul hI2_zero)
  have hnum_lim : Tendsto (fun τ : ℝ ↦
      1 - (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ x : ℝ, bgkQ1BranchPos (r τ) τ t ((x : ℂ) - (Y : ℂ) * Complex.I)) /
          (Real.exp (-(1 + (τ * r τ) * zetaImagCoord (τ * r τ)) * t / τ) : ℂ)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_const_nhds.mul hI1_zero)
  have hquot := hnum_lim.div hden_lim
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (one_add_mul_zetaImagCoord_pos hβ).ne'))
  rw [one_div, inv_inv] at hquot
  refine hquot.congr' ?_
  filter_upwards [hev_mem] with τ ⟨hτ, hr_pos, hβ'⟩
  have hY_low : zetaImagCoord (τ * r τ) < Y := by linarith [(hiso (τ * r τ) hβ').1]
  exact (mul_dissipationRate_eq_shifted_strip_ratio hA hr_pos hτ ht hY_pos hY_low hY_lt
    (hiso (τ * r τ) hβ').2).symm

end Papers.arxiv_2601_15259
end
end
