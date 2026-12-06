module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Diaz, Pascal Normanyo, "Dirichlet
   Series and Asymptotics for Generalized Legendre Factorials", arXiv:2603.13720 (v2),
   https://arxiv.org/abs/2603.13720v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13720.ZeroFreeBounds
public import Papers.arxiv_2603_13720.StripBounds

/-!
# Shifted-Contour Bounds for `dirichletSeriesDCont`

This module combines the classical zero-free region and exceptional real zero extraction
(`ZeroFreeBounds`) with the logarithmic strip bounds (`StripBounds`) to establish complete
nonvanishing and uniform `O((log T)³)` bounds for `dirichletSeriesDCont K S f c` on the shifted
left vertical and horizontal contour segments needed for Section 1 (`thm:main`) of
Diaz–Normanyo, *Dirichlet Series and Stirling-Type Asymptotics for Generalized Legendre
Factorials* (`arXiv:2603.13720v2`), using standard Lean axioms.

## Main declarations

* `exists_intermediate_contour_bounds`: uniform `O((log T)³)` bounds on `1 ≤ |Im(u)| ≤ T`
  and identification of any zeros inside `[1 - η(T), b] × [-T, T]` away from `1` with `excZero K`,
  valid for all `T ≥ T_min`.
* `exists_contour_bounds_dirichletSeriesDCont`: uniform `O((log T)³)` bounds on the entire
  left vertical segment `Re(u) = 1 - η(T)` and horizontal segments `|Im(u)| = T`, together with
  complete nonvanishing of `dedekindZetaSC K S` away from `1` on `[1 - η(T), b] × [-T, T]`, valid
  for `T ≥ T_c` (once `β₁ < 1 - η(T)`).

## Source correspondence

* Analytic contour estimates supporting `MainTheorem.lean` (`thm:main`):
  `exists_intermediate_contour_bounds`, `exists_contour_bounds_dirichletSeriesDCont`.
-/

public section

namespace Papers.arxiv_2603_13720

open Complex Filter MeasureTheory Set
open scoped BigOperators NumberField Topology

private lemma dirichletSeriesDCont_continuousOn_midStrip (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ σ₀ T₁ c_W : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ)
    (hσ₀_max : max (1 - δ) 0 < σ₀) (_hcW : 0 < c_W)
    (hW_zfr : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → TauCeti.LFunctions.dedekindZetaC K ρ = 0 →
      (excZero K ≠ some ρ.re ∨ ρ.im ≠ 0) →
      c_W / Real.log (((NumberField.discr K).natAbs : ℝ) *
        (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re)
    (hσ₀_zfr : ∀ t : ℝ, 0 ≤ t → t ≤ T₁ →
      1 - σ₀ < c_W / Real.log (((NumberField.discr K).natAbs : ℝ) *
        (t + 3) ^ Module.finrank ℚ K)) :
    ContinuousOn (dirichletSeriesDCont K S f c)
      ((Icc σ₀ 2 ×ℂ Icc (-T₁) (-1)) ∪ (Icc σ₀ 2 ×ℂ Icc 1 T₁)) := by
  intro u hu
  have hu_re : σ₀ ≤ u.re := by rcases hu with hu | hu <;> exact hu.1.1
  have hu_im_abs : 1 ≤ |u.im| ∧ |u.im| ≤ T₁ := by
    rcases hu with ⟨_, him⟩ | ⟨_, him⟩
    · rw [abs_of_nonpos (by linarith [him.2])]; exact ⟨by linarith [him.2], by linarith [him.1]⟩
    · rw [abs_of_nonneg (by linarith [him.1])]; exact ⟨him.1, him.2⟩
  have hu_max : max (1 - δ) 0 < u.re := lt_of_lt_of_le hσ₀_max hu_re
  have hu1 : u ≠ 1 := fun h ↦ by subst h; simp at hu_im_abs; linarith
  have hzeta_ne : dedekindZetaSC K S u ≠ 0 := by
    rcases le_or_gt 1 u.re with hge1 | hlt1
    · exact dedekindZetaSC_ne_zero_of_one_le_re K S hge1 hu1
    · have hu_pos : 0 < u.re := lt_of_le_of_lt (le_max_right _ _) hu_max
      have him_ne : u.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at hu_im_abs; linarith
      intro hz
      rw [dedekindZetaSC_eq_zero_iff_of_re_pos K S hu_pos] at hz
      have hbd_W := hW_zfr u hu_pos hlt1 hz (Or.inr him_ne)
      have hbd_σ := hσ₀_zfr |u.im| (abs_nonneg _) hu_im_abs.2
      linarith
  exact (analyticAt_dirichletSeriesDCont K S f hf_pos hf_lin hu_max hu1
    hzeta_ne).continuousAt.continuousWithinAt

private lemma exists_bound_unitStrip (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ η_c : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ)
    (hη_c_max : max (1 - δ) (1 / 2) < 1 - η_c)
    (hK₀_nonvanish : ∀ u : ℂ, 1 - η_c ≤ u.re → u.re ≤ 2 → |u.im| ≤ 1 → u ≠ 1 →
      dedekindZetaSC K S u ≠ 0) :
    ∃ M₀ : ℝ, ∀ u ∈ (Icc (1 - η_c) 2 ×ℂ Icc (-1) 1),
      ‖if u = 1 then (c : ℂ)⁻¹ else (u - 1) ^ 2 * dirichletSeriesDCont K S f c u‖ ≤ M₀ := by
  obtain ⟨g, hg_ana, hg_ev⟩ := prop_polestructure_analyticAt K S f hf_pos hf_lin
  let Φ : ℂ → ℂ := fun u ↦ if u = 1 then (c : ℂ)⁻¹ else (u - 1) ^ 2 * dirichletSeriesDCont K S f c u
  let K₀ : Set ℂ := Icc (1 - η_c) 2 ×ℂ Icc (-1) 1
  have hK₀_compact : IsCompact K₀ := isCompact_Icc.reProdIm isCompact_Icc
  have hK₀_cont : ContinuousOn Φ K₀ := by
    intro u hu
    by_cases hu1 : u = 1
    · subst hu1
      have hev_Φ : Φ =ᶠ[𝓝[≠] (1 : ℂ)]
          fun z ↦ (c : ℂ)⁻¹ + constA_KFS K S f c * (z - 1) + (z - 1) ^ 2 * g z := by
        filter_upwards [hg_ev, self_mem_nhdsWithin] with z hz hz1
        have hz1' : z ≠ 1 := hz1
        have hzw : z - 1 ≠ 0 := sub_ne_zero.mpr hz1'
        have hD : dirichletSeriesDCont K S f c z =
            (c : ℂ)⁻¹ / (z - 1) ^ 2 + constA_KFS K S f c / (z - 1) + g z :=
          sub_eq_iff_eq_add'.mp hz
        dsimp only [Φ]
        rw [ite_eq_right hz1', hD]
        field_simp [hzw]
      have htend_rhs : Tendsto
          (fun z : ℂ ↦ (c : ℂ)⁻¹ + constA_KFS K S f c * (z - 1) + (z - 1) ^ 2 * g z)
          (𝓝[≠] (1 : ℂ)) (𝓝 (Φ 1)) := by
        have hcont : ContinuousAt
            (fun z : ℂ ↦ (c : ℂ)⁻¹ + constA_KFS K S f c * (z - 1) + (z - 1) ^ 2 * g z) 1 :=
          ((continuousAt_const.add (continuousAt_const.mul
            (continuousAt_id.sub continuousAt_const))).add
            (((continuousAt_id.sub continuousAt_const).pow 2).mul hg_ana.continuousAt))
        have hval : (c : ℂ)⁻¹ + constA_KFS K S f c * ((1 : ℂ) - 1) + ((1 : ℂ) - 1) ^ 2 * g 1 =
            Φ 1 := by simp [Φ]
        rw [← hval]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hcont1 : ContinuousAt Φ 1 := by
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
        exact htend_rhs.congr' hev_Φ.symm
      exact hcont1.continuousWithinAt
    · have hu_max : max (1 - δ) 0 < u.re := max_lt
        (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hη_c_max) hu.1.1)
        (by linarith [lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hη_c_max) hu.1.1])
      have hD_cont : ContinuousAt (dirichletSeriesDCont K S f c) u :=
        (analyticAt_dirichletSeriesDCont K S f hf_pos hf_lin hu_max hu1
          (hK₀_nonvanish u hu.1.1 hu.1.2 (abs_le.mpr hu.2) hu1)).continuousAt
      have hev_Φ : Φ =ᶠ[𝓝 u] fun z ↦ (z - 1) ^ 2 * dirichletSeriesDCont K S f c z := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hu1] with z hz
        have hz1 : z ≠ 1 := hz
        simp [Φ, hz1]
      exact ((((continuousAt_id.sub continuousAt_const).pow 2).mul hD_cont).congr
        hev_Φ.symm).continuousWithinAt
  exact hK₀_compact.exists_bound_of_continuousOn hK₀_cont

/-- Unified intermediate contour estimates valid for `T ≥ T_min` (before `1 - η T` necessarily
crosses a possible exceptional real zero `β₁`): inside the rectangle `[1 - η T, b] × [-T, T]`,
`dedekindZetaSC K S` has no zeros away from `1` and `excZero K`, and on `1 ≤ |u.im|` the
left vertical and horizontal edges satisfy `‖dirichletSeriesDCont K S f c u‖ ≤ C_min * (log T)³`.
-/
theorem exists_intermediate_contour_bounds (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ (a_c Q_c T_min C_min : ℝ), 0 < a_c ∧ 3 ≤ Q_c ∧ 4 ≤ T_min ∧ 0 < C_min ∧
      ∀ T : ℝ, T_min ≤ T → ∀ b : ℝ, 1 < b → b ≤ 2 →
        let η := a_c / Real.log (Q_c * (T + 3))
        max (1 - δ) (1 / 2) < 1 - η ∧ 0 < η ∧ η ≤ 1 / 4 ∧
        (∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ b → |u.im| ≤ T → u ≠ 1 →
          dedekindZetaSC K S u = 0 → ∃ β₁ : ℝ, excZero K = some β₁ ∧ u = (β₁ : ℂ)) ∧
        (∀ u : ℂ, u.re = 1 - η → 1 ≤ |u.im| → |u.im| ≤ T →
          ‖dirichletSeriesDCont K S f c u‖ ≤ C_min * (Real.log T) ^ 3) ∧
        (∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ b → |u.im| = T →
          ‖dirichletSeriesDCont K S f c u‖ ≤ C_min * (Real.log T) ^ 3) := by
  have hc : 0 < c := hf_lin.1
  have hδ : 0 < δ := hf_lin.2.1
  obtain ⟨A, B, C_ld, T₁, hA, hB, hC_ld, hT₁, _, _, hld⟩ :=
    dedekindZetaSC_zfr_and_logDeriv K S
  obtain ⟨_, c_W, hcW, hW_zfr⟩ := excZero_spec K
  set n : ℕ := Module.finrank ℚ K
  set D : ℕ := (NumberField.discr K).natAbs
  have hn_pos : 1 ≤ n := Module.finrank_pos
  have hD_pos : 1 ≤ D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  obtain ⟨Q_c, hQc_eq⟩ : ∃ x : ℝ, x = max (max B (D : ℝ)) 3 := ⟨_, rfl⟩
  have hQc3 : 3 ≤ Q_c := by rw [hQc_eq]; exact le_max_right _ _
  have hQcB : B ≤ Q_c := by rw [hQc_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hQcD : (D : ℝ) ≤ Q_c := by rw [hQc_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hlog3Qc : 1 ≤ Real.log (3 * Q_c) := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  obtain ⟨a_c, ha_c_eq⟩ : ∃ x : ℝ,
      x = min ((1 / 4 : ℝ) * A)
        (min ((1 / 2 : ℝ) * (c_W / n)) ((1 / 4 : ℝ) * Real.log (3 * Q_c))) :=
    ⟨_, rfl⟩
  have ha_c : 0 < a_c := by rw [ha_c_eq]; positivity
  obtain ⟨C_ζ, hC_ζ, hζ_bd⟩ := norm_riemannZeta_le_log_of_strip ha_c
  obtain ⟨T_J, C_J, hT_J4, hC_J, hJ_bd⟩ := norm_seriesJ_le_log_of_strip K S f hf_pos hf_lin ha_c
  obtain ⟨ε₀, hε₀_eq⟩ : ∃ x : ℝ, x = min (δ / 4) (1 / 4) := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := by rw [hε₀_eq]; exact lt_min (by linarith) (by norm_num)
  obtain ⟨T_min, hT_min_eq⟩ : ∃ x : ℝ, x = max (max T₁ T_J) (Real.exp (a_c / ε₀ + 1)) :=
    ⟨_, rfl⟩
  have hT_min_T₁ : T₁ ≤ T_min := by rw [hT_min_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hT_min_TJ : T_J ≤ T_min := by
    rw [hT_min_eq]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hT_min_exp : Real.exp (a_c / ε₀ + 1) ≤ T_min := by rw [hT_min_eq]; exact le_max_right _ _
  have hT_min4 : 4 ≤ T_min := hT_J4.trans hT_min_TJ
  have hη_le_quarter (T : ℝ) (hT : 0 ≤ T) : a_c / Real.log (Q_c * (T + 3)) ≤ 1 / 4 := by
    have hle : Real.log (3 * Q_c) ≤ Real.log (Q_c * (T + 3)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have ha_le : a_c ≤ (1 / 4 : ℝ) * Real.log (3 * Q_c) := by
      rw [ha_c_eq]; exact (min_le_right _ _).trans (min_le_right _ _)
    calc a_c / Real.log (Q_c * (T + 3))
        ≤ ((1 / 4 : ℝ) * Real.log (3 * Q_c)) / Real.log (3 * Q_c) :=
          div_le_div₀ (by positivity) ha_le (by linarith) hle
      _ = 1 / 4 := by field_simp [(by linarith : Real.log (3 * Q_c) ≠ 0)]
  have hη_lt_ε₀ (T : ℝ) (hT : T_min ≤ T) : a_c / Real.log (Q_c * (T + 3)) < ε₀ := by
    have hlog_gt : a_c / ε₀ < Real.log (Q_c * (T + 3)) := by
      have hexp : Real.exp (a_c / ε₀ + 1) ≤ Q_c * (T + 3) := by
        have h1 : Real.exp (a_c / ε₀ + 1) ≤ T := hT_min_exp.trans hT
        nlinarith
      have hlog1 := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog1
      linarith
    have hlog_pos : 0 < Real.log (Q_c * (T + 3)) := lt_trans (by positivity) hlog_gt
    rw [div_lt_iff₀ hlog_pos, mul_comm, ← div_lt_iff₀ hε₀]
    exact hlog_gt
  have hlogD_pos_fn (t : ℝ) (ht0 : 0 ≤ t) : 0 < Real.log ((D : ℝ) * (t + 3) ^ n) := by
    have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD_pos
    have hp : (3 : ℝ) ≤ (t + 3) ^ n :=
      (by linarith : (3 : ℝ) ≤ (t + 3) ^ 1).trans (pow_le_pow_right₀ (by linarith) hn_pos)
    exact Real.log_pos (by nlinarith)
  have hη_zfr (T t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
      a_c / Real.log (Q_c * (T + 3)) ≤ (1 / 4) * (A / Real.log (B * (t + 3))) ∧
      a_c / Real.log (Q_c * (T + 3)) ≤
        (1 / 2) * (c_W / Real.log ((D : ℝ) * (t + 3) ^ n)) := by
    have hlogB_pos : 0 < Real.log (B * (t + 3)) := Real.log_pos (by nlinarith)
    have hlogD_pos := hlogD_pos_fn t ht0
    have hlog_QT_B : Real.log (B * (t + 3)) ≤ Real.log (Q_c * (T + 3)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hlog_QT_D : Real.log ((D : ℝ) * (t + 3) ^ n) ≤ (n : ℝ) * Real.log (Q_c * (T + 3)) := by
      have hD_pow : (D : ℝ) * (t + 3) ^ n ≤ (Q_c * (T + 3)) ^ n := by
        have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD_pos
        have hDn : (D : ℝ) ≤ (D : ℝ) ^ n := le_self_pow₀ hD1 (Nat.pos_iff_ne_zero.mp hn_pos)
        have h1 : (D : ℝ) * (t + 3) ^ n ≤ (D : ℝ) ^ n * (T + 3) ^ n := by gcongr
        rw [← mul_pow] at h1
        have hD_le_Q : (D : ℝ) * (T + 3) ≤ Q_c * (T + 3) :=
          mul_le_mul_of_nonneg_right hQcD (by linarith)
        exact h1.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg D) (by linarith)) hD_le_Q n)
      calc Real.log ((D : ℝ) * (t + 3) ^ n)
          ≤ Real.log ((Q_c * (T + 3)) ^ n) := Real.log_le_log (by positivity) hD_pow
        _ = (n : ℝ) * Real.log (Q_c * (T + 3)) := Real.log_pow _ _
    constructor
    · have ha_le : a_c ≤ (1 / 4 : ℝ) * A := by rw [ha_c_eq]; exact min_le_left _ _
      calc a_c / Real.log (Q_c * (T + 3))
          ≤ ((1 / 4 : ℝ) * A) / Real.log (B * (t + 3)) :=
            div_le_div₀ (by positivity) ha_le hlogB_pos hlog_QT_B
        _ = (1 / 4) * (A / Real.log (B * (t + 3))) := by ring
    · have ha_cW : a_c ≤ (1 / 2 : ℝ) * (c_W / n) := by
        rw [ha_c_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
      have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hlogQT_pos : 0 < Real.log (Q_c * (T + 3)) := by
        have : Real.log (3 * Q_c) ≤ Real.log (Q_c * (T + 3)) :=
          Real.log_le_log (by linarith) (by nlinarith)
        linarith
      calc a_c / Real.log (Q_c * (T + 3))
          ≤ ((1 / 2 : ℝ) * (c_W / n)) / Real.log (Q_c * (T + 3)) :=
            div_le_div_of_nonneg_right ha_cW hlogQT_pos.le
        _ = ((1 / 2 : ℝ) * c_W) / ((n : ℝ) * Real.log (Q_c * (T + 3))) := by
            field_simp [hn_pos_real.ne']
        _ ≤ ((1 / 2 : ℝ) * c_W) / Real.log ((D : ℝ) * (t + 3) ^ n) :=
            div_le_div_of_nonneg_left (by positivity) hlogD_pos hlog_QT_D
        _ = (1 / 2) * (c_W / Real.log ((D : ℝ) * (t + 3) ^ n)) := by ring
  obtain ⟨σ₀, hσ₀_eq⟩ : ∃ x : ℝ, x = 1 - a_c / Real.log (Q_c * (T_min + 3)) := ⟨_, rfl⟩
  let K₁ : Set ℂ := (Icc σ₀ 2 ×ℂ Icc (-T₁) (-1)) ∪ (Icc σ₀ 2 ×ℂ Icc 1 T₁)
  have hK₁_compact : IsCompact K₁ :=
    (isCompact_Icc.reProdIm isCompact_Icc).union (isCompact_Icc.reProdIm isCompact_Icc)
  have hε₀_le1 : ε₀ ≤ δ / 4 := by rw [hε₀_eq]; exact min_le_left _ _
  have hε₀_le2 : ε₀ ≤ 1 / 4 := by rw [hε₀_eq]; exact min_le_right _ _
  have hσ₀_max : max (1 - δ) 0 < σ₀ := by
    have hη_min_lt := hη_lt_ε₀ T_min le_rfl
    rw [hσ₀_eq]
    exact max_lt (by linarith) (by linarith)
  have hσ₀_zfr : ∀ t : ℝ, 0 ≤ t → t ≤ T₁ →
      1 - σ₀ < c_W / Real.log (((NumberField.discr K).natAbs : ℝ) *
        (t + 3) ^ Module.finrank ℚ K) := by
    intro t ht0 htT₁
    have hW2 := (hη_zfr T_min t ht0 (htT₁.trans hT_min_T₁)).2
    have hcW_pos : 0 < c_W / Real.log ((D : ℝ) * (t + 3) ^ n) :=
      div_pos hcW (hlogD_pos_fn t ht0)
    have h1σ : 1 - σ₀ = a_c / Real.log (Q_c * (T_min + 3)) := by rw [hσ₀_eq]; ring
    rw [h1σ]
    change a_c / Real.log (Q_c * (T_min + 3)) < c_W / Real.log ((D : ℝ) * (t + 3) ^ n)
    linarith
  have hK₁_cont : ContinuousOn (dirichletSeriesDCont K S f c) K₁ :=
    dirichletSeriesDCont_continuousOn_midStrip K S f hf_pos hf_lin hσ₀_max hcW hW_zfr hσ₀_zfr
  obtain ⟨M₁, hM₁⟩ := hK₁_compact.exists_bound_of_continuousOn hK₁_cont
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨C_hi, hC_hi_eq⟩ : ∃ x : ℝ,
      x = C_ζ * (max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ)) * C_ld + C_J) := ⟨_, rfl⟩
  obtain ⟨C_min, hC_min_eq⟩ : ∃ x : ℝ, x = max C_hi (max M₁ 0 / (Real.log 4) ^ 3) + 1 := ⟨_, rfl⟩
  have hC_hi_nn : 0 ≤ C_hi := by rw [hC_hi_eq]; positivity
  have hC_min_pos : 0 < C_min := by rw [hC_min_eq]; positivity
  refine ⟨a_c, Q_c, T_min, C_min, ha_c, hQc3, hT_min4, hC_min_pos, ?_⟩
  intro T hT b _ hb2
  dsimp only
  set η : ℝ := a_c / Real.log (Q_c * (T + 3))
  have hT4 : 4 ≤ T := hT_min4.trans hT
  have hη_pos : 0 < η := div_pos ha_c (Real.log_pos (by nlinarith))
  have hη_le : η ≤ 1 / 4 := hη_le_quarter T (by linarith)
  have hη_lt : η < ε₀ := hη_lt_ε₀ T hT
  have h1η_max : max (1 - δ) (1 / 2) < 1 - η :=
    max_lt (by linarith) (by linarith)
  have hnonvanish : ∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ b → |u.im| ≤ T → u ≠ 1 →
      dedekindZetaSC K S u = 0 → ∃ β₁ : ℝ, excZero K = some β₁ ∧ u = (β₁ : ℂ) := by
    intro u hu_lo _ hu_im hu1 hzu
    rcases le_or_gt 1 u.re with hge1 | hlt1
    · exact absurd hzu (dedekindZetaSC_ne_zero_of_one_le_re K S hge1 hu1)
    · have hu_pos : 0 < u.re := by linarith [le_max_right (1 - δ) (1 / 2 : ℝ)]
      have hzC : TauCeti.LFunctions.dedekindZetaC K u = 0 :=
        (dedekindZetaSC_eq_zero_iff_of_re_pos K S hu_pos).mp hzu
      have hW2 := (hη_zfr T |u.im| (abs_nonneg _) hu_im).2
      have hcW_pos : 0 < c_W / Real.log ((D : ℝ) * (|u.im| + 3) ^ n) :=
        div_pos hcW (hlogD_pos_fn |u.im| (abs_nonneg _))
      have hcontra : ¬ (excZero K ≠ some u.re ∨ u.im ≠ 0) := by
        intro hnot
        have hbd_W := hW_zfr u hu_pos hlt1 hzC hnot
        linarith
      push Not at hcontra
      exact ⟨u.re, hcontra.1, Complex.ext rfl hcontra.2⟩
  have hbound_ge1 : ∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ 2 → 1 ≤ |u.im| → |u.im| ≤ T →
      ‖dirichletSeriesDCont K S f c u‖ ≤ C_min * (Real.log T) ^ 3 := by
    intro u hu_lo hu_hi him_lo him_T
    have hlogT_ge4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
    have hlogT_gt1 : 1 ≤ Real.log T := by
      have h1 : 1 ≤ Real.log 4 := by
        simpa [Real.log_exp] using
          Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
      linarith only [h1, hlogT_ge4]
    have hlogT_pos : 0 < Real.log T := by linarith only [hlogT_gt1]
    have him_pos : 0 < |u.im| := by linarith only [him_lo]
    by_cases him_T₁ : T₁ ≤ |u.im|
    · have hT_pos : 0 < T := by linarith only [hT4]
      have hT_le_QT : T ≤ Q_c * (T + 3) := by
        have h1 : 3 * (T + 3) ≤ Q_c * (T + 3) :=
          mul_le_mul_of_nonneg_right hQc3 (by linarith only [hT4])
        linarith only [h1, hT4]
      have hη_le_a : η ≤ a_c / Real.log T := by
        dsimp only [η]
        exact div_le_div_of_nonneg_left ha_c.le hlogT_pos (Real.log_le_log hT_pos hT_le_QT)
      have hu_half : (1 / 2 : ℝ) ≤ u.re := by linarith only [hu_lo, hη_le]
      have hu_a : 1 - a_c / Real.log T ≤ u.re := by linarith only [hu_lo, hη_le_a]
      have hζ_u : ‖riemannZeta u‖ ≤ C_ζ * Real.log T :=
        hζ_bd T (by linarith only [hT4]) u hu_half hu_a hu_hi him_lo him_T
      have hld_u : ‖logDeriv (dedekindZetaSC K S) u‖ ≤ C_ld * (Real.log T) ^ 2 := by
        have h1 := (hη_zfr T |u.im| (abs_nonneg _) him_T).1
        have hB_pos : 1 < B * (|u.im| + 3) := by
          have h1' : 1 * (0 + 3) ≤ B * (|u.im| + 3) :=
            mul_le_mul hB (by linarith only [abs_nonneg u.im]) (by norm_num) (by linarith only [hB])
          linarith only [h1']
        have hpos_A : 0 < A / Real.log (B * (|u.im| + 3)) := div_pos hA (Real.log_pos hB_pos)
        have hu_ld : 1 - (1 / 2) * (A / Real.log (B * (|u.im| + 3))) ≤ u.re := by
          have hη' : η ≤ (1 / 4) * (A / Real.log (B * (|u.im| + 3))) := h1
          linarith only [hu_lo, hη', hpos_A]
        exact (hld u him_T₁ hu_ld).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.log_nonneg him_lo) (Real.log_le_log him_pos him_T) 2)
          hC_ld.le)
      have hu_δ : 1 - δ / 4 ≤ u.re := by linarith only [hu_lo, hη_lt, hε₀_le1]
      have hu_34 : (3 / 4 : ℝ) ≤ u.re := by linarith only [hu_lo, hη_le]
      have hJ_u : ‖seriesJ K (S : Set _) f c u‖ ≤ C_J * Real.log T :=
        hJ_bd T (hT_min_TJ.trans hT) u (max_le hu_a (max_le hu_δ hu_34)) hu_hi him_T
      have hC_hi_le : C_hi ≤ C_min := by
        have h1 := le_max_left C_hi (max M₁ 0 / (Real.log 4) ^ 3)
        rw [hC_min_eq]
        linarith only [h1]
      have hc_u : ‖(c : ℂ) ^ (-u)‖ ≤ max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hc, Complex.neg_re]
        rcases le_total c 1 with hc1 | hc1
        · exact (Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith only [hu_hi])).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_le hc1 (by linarith only [hu_34])).trans
            (le_max_left _ _)
      have hlog_sq : Real.log T ≤ (Real.log T) ^ 2 := by nlinarith only [hlogT_gt1]
      have hJ_sq : ‖seriesJ K (S : Set _) f c u‖ ≤ C_J * (Real.log T) ^ 2 :=
        hJ_u.trans (mul_le_mul_of_nonneg_left hlog_sq hC_J.le)
      have hbd : ‖dirichletSeriesDCont K S f c u‖ ≤ C_hi * (Real.log T) ^ 3 := by
        rw [dirichletSeriesDCont_def, norm_mul, hC_hi_eq]
        calc ‖riemannZeta u‖ *
              ‖(c : ℂ) ^ (-u) * (-logDeriv (dedekindZetaSC K S) u) +
                  seriesJ K (S : Set _) f c u‖
            ≤ ‖riemannZeta u‖ *
                (‖(c : ℂ) ^ (-u)‖ * ‖logDeriv (dedekindZetaSC K S) u‖ +
                  ‖seriesJ K (S : Set _) f c u‖) := by
              gcongr
              exact (norm_add_le _ _).trans (by rw [norm_mul, norm_neg])
          _ ≤ (C_ζ * Real.log T) *
                (max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ)) * (C_ld * (Real.log T) ^ 2) +
                  C_J * (Real.log T) ^ 2) := by
              gcongr
          _ = C_ζ * (max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ)) * C_ld + C_J) *
                (Real.log T) ^ 3 := by
              ring
      exact hbd.trans (mul_le_mul_of_nonneg_right hC_hi_le (pow_nonneg hlogT_pos.le 3))
    · push Not at him_T₁
      have hQT_min_pos : 0 < Q_c * (T_min + 3) := by positivity
      have hQT_mono : Q_c * (T_min + 3) ≤ Q_c * (T + 3) :=
        mul_le_mul_of_nonneg_left (by linarith only [hT]) (by linarith only [hQc3])
      have hQT_min_gt1 : 1 < Q_c * (T_min + 3) := by
        have h1 : 3 * (4 + 3) ≤ Q_c * (T_min + 3) :=
          mul_le_mul hQc3 (by linarith only [hT_min4]) (by norm_num) (by linarith only [hQc3])
        linarith only [h1]
      have hlog_min_pos : 0 < Real.log (Q_c * (T_min + 3)) := Real.log_pos hQT_min_gt1
      have hη_le_min : η ≤ a_c / Real.log (Q_c * (T_min + 3)) := by
        dsimp only [η]
        exact div_le_div_of_nonneg_left ha_c.le hlog_min_pos (Real.log_le_log hQT_min_pos hQT_mono)
      have hu_K₁ : u ∈ K₁ := by
        have hu_σ₀ : σ₀ ≤ u.re := by rw [hσ₀_eq]; linarith only [hu_lo, hη_le_min]
        rcases le_total 0 u.im with him0 | him0
        · right
          rw [abs_of_nonneg him0] at him_lo him_T₁
          exact ⟨⟨hu_σ₀, hu_hi⟩, him_lo, him_T₁.le⟩
        · left
          rw [abs_of_nonpos him0] at him_lo him_T₁
          exact ⟨⟨hu_σ₀, hu_hi⟩, by linarith only [him_T₁], by linarith only [him_lo]⟩
      have hC_M1_le : max M₁ 0 / (Real.log 4) ^ 3 ≤ C_min := by
        have h1 := le_max_right C_hi (max M₁ 0 / (Real.log 4) ^ 3)
        rw [hC_min_eq]
        linarith only [h1]
      calc ‖dirichletSeriesDCont K S f c u‖ ≤ M₁ := hM₁ u hu_K₁
        _ ≤ max M₁ 0 := le_max_left _ _
        _ = (max M₁ 0 / (Real.log 4) ^ 3) * (Real.log 4) ^ 3 := by field_simp [hlog4_pos.ne']
        _ ≤ (max M₁ 0 / (Real.log 4) ^ 3) * (Real.log T) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog4_pos.le hlogT_ge4 3) (by positivity)
        _ ≤ C_min * (Real.log T) ^ 3 :=
            mul_le_mul_of_nonneg_right hC_M1_le (pow_nonneg hlogT_pos.le 3)
  refine ⟨h1η_max, hη_pos, hη_le, hnonvanish, ?_, ?_⟩
  · intro u hu_re him_lo him_T
    exact hbound_ge1 u (by linarith only [hu_re]) (by linarith only [hu_re, hη_pos]) him_lo him_T
  · intro u hu_lo hu_hi him_T
    exact hbound_ge1 u hu_lo (hu_hi.trans hb2) (by linarith only [him_T, hT4])
      (by linarith only [him_T])

/-- Full asymptotic contour bounds for `dirichletSeriesDCont K S f c` valid for `T ≥ T_c`, where
`1 - η(T_c)` strictly exceeds any exceptional real zero `β₁`, so `dedekindZetaSC K S` has no zeros
at all (other than `u ≠ 1` exclusion) on `[1 - η(T), b] × [-T, T]` and
`‖dirichletSeriesDCont K S f c u‖ ≤ C_c * (log T)³` on the entire left vertical and horizontal
contour edges. -/
theorem exists_contour_bounds_dirichletSeriesDCont (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ (a_c Q_c T_c C_c : ℝ), 0 < a_c ∧ 3 ≤ Q_c ∧ 4 ≤ T_c ∧ 0 < C_c ∧
      ∀ T : ℝ, T_c ≤ T → ∀ b : ℝ, 1 < b → b ≤ 2 →
        let η := a_c / Real.log (Q_c * (T + 3))
        max (1 - δ) (1 / 2) < 1 - η ∧ 0 < η ∧ η ≤ 1 / 4 ∧
        (∀ β₁ : ℝ, excZero K = some β₁ → β₁ < 1 - η) ∧
        (∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ b → |u.im| ≤ T → u ≠ 1 →
          dedekindZetaSC K S u ≠ 0) ∧
        (∀ u : ℂ, u.re = 1 - η → |u.im| ≤ T →
          ‖dirichletSeriesDCont K S f c u‖ ≤ C_c * (Real.log T) ^ 3) ∧
        (∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ b → |u.im| = T →
          ‖dirichletSeriesDCont K S f c u‖ ≤ C_c * (Real.log T) ^ 3) := by
  obtain ⟨a_c, Q_c, T_min, C_min, ha_c, hQc3, hT_min4, hC_min, hinterm⟩ :=
    exists_intermediate_contour_bounds K S f hf_pos hf_lin
  obtain ⟨ε₁, hε₁_eq⟩ : ∃ x : ℝ, x = (excZero K).elim 1 fun β₁ ↦ (1 - β₁) / 2 := ⟨_, rfl⟩
  have hε₁_pos : 0 < ε₁ := by
    rw [hε₁_eq]
    cases hexc : excZero K with
    | none => simp
    | some β₁ =>
      have hlt := ((excZero_spec K).1 β₁ hexc).2.1
      rw [Option.elim_some]
      linarith
  obtain ⟨T_c, hT_c_eq⟩ : ∃ x : ℝ, x = max T_min (Real.exp (a_c / ε₁ + 1)) := ⟨_, rfl⟩
  have hT_c_min : T_min ≤ T_c := by rw [hT_c_eq]; exact le_max_left _ _
  have hT_c_exp : Real.exp (a_c / ε₁ + 1) ≤ T_c := by rw [hT_c_eq]; exact le_max_right _ _
  have hT_c4 : 4 ≤ T_c := hT_min4.trans hT_c_min
  have hη_lt_ε₁ (T : ℝ) (hT : T_c ≤ T) : a_c / Real.log (Q_c * (T + 3)) < ε₁ := by
    have hlog_gt : a_c / ε₁ < Real.log (Q_c * (T + 3)) := by
      have hexp : Real.exp (a_c / ε₁ + 1) ≤ Q_c * (T + 3) := by
        have h1 : Real.exp (a_c / ε₁ + 1) ≤ T := hT_c_exp.trans hT
        nlinarith
      have hlog1 := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog1
      linarith
    have hlog_pos : 0 < Real.log (Q_c * (T + 3)) := lt_trans (by positivity) hlog_gt
    rw [div_lt_iff₀ hlog_pos, mul_comm, ← div_lt_iff₀ hε₁_pos]
    exact hlog_gt
  obtain ⟨η_c, hη_c_eq⟩ : ∃ x : ℝ, x = a_c / Real.log (Q_c * (T_c + 3)) := ⟨_, rfl⟩
  have hη_c_prop := hinterm T_c hT_c_min 2 one_lt_two le_rfl
  have hη_c_max : max (1 - δ) (1 / 2) < 1 - η_c := by rw [hη_c_eq]; exact hη_c_prop.1
  have hη_c_pos : 0 < η_c := by rw [hη_c_eq]; exact hη_c_prop.2.1
  have hη_c_exc : ∀ β₁ : ℝ, excZero K = some β₁ → β₁ < 1 - η_c := fun β₁ hβ₁ ↦ by
    have hlt := hη_lt_ε₁ T_c le_rfl
    rw [hε₁_eq, hβ₁, Option.elim_some] at hlt
    rw [hη_c_eq] at hη_c_pos ⊢
    linarith
  have hK₀_nonvanish : ∀ u : ℂ, 1 - η_c ≤ u.re → u.re ≤ 2 → |u.im| ≤ 1 → u ≠ 1 →
      dedekindZetaSC K S u ≠ 0 := by
    intro u hu_lo hu_hi hu_im hu1 hzu
    rw [hη_c_eq] at hu_lo
    obtain ⟨β₁, hβ₁, rfl⟩ := hη_c_prop.2.2.2.1 u hu_lo hu_hi (hu_im.trans (by linarith)) hu1 hzu
    have hlt := hη_c_exc β₁ hβ₁
    rw [hη_c_eq] at hlt
    simp at hu_lo
    linarith
  obtain ⟨M₀, hM₀⟩ := exists_bound_unitStrip K S f hf_pos hf_lin hη_c_max hK₀_nonvanish
  have hlogQc_pos : 0 < Real.log (Q_c * (T_c + 3)) := Real.log_pos (by nlinarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨K_η, hK_η_eq⟩ : ∃ x : ℝ, x = (Real.log Q_c + Real.log 2) / Real.log 4 + 1 := ⟨_, rfl⟩
  obtain ⟨C_low, hC_low_eq⟩ : ∃ x : ℝ, x = max M₀ 0 * (K_η / a_c) ^ 2 / Real.log 4 := ⟨_, rfl⟩
  obtain ⟨C_c, hC_c_eq⟩ : ∃ x : ℝ, x = max C_min C_low := ⟨_, rfl⟩
  have hC_c_pos : 0 < C_c := by rw [hC_c_eq]; exact lt_of_lt_of_le hC_min (le_max_left _ _)
  have hC_min_le_Cc : C_min ≤ C_c := by rw [hC_c_eq]; exact le_max_left _ _
  have hC_low_le_Cc : C_low ≤ C_c := by rw [hC_c_eq]; exact le_max_right _ _
  refine ⟨a_c, Q_c, T_c, C_c, ha_c, hQc3, hT_c4, hC_c_pos, fun T hT b hb1 hb2 ↦ ?_⟩
  dsimp only
  set η : ℝ := a_c / Real.log (Q_c * (T + 3))
  have hinterm_T := hinterm T (hT_c_min.trans hT) b hb1 hb2
  have hη_pos : 0 < η := hinterm_T.2.1
  have hη_exc : ∀ β₁ : ℝ, excZero K = some β₁ → β₁ < 1 - η := fun β₁ hβ₁ ↦ by
    have hlt := hη_lt_ε₁ T hT
    rw [hε₁_eq, hβ₁, Option.elim_some] at hlt
    dsimp only [η] at hη_pos ⊢
    linarith
  have hnonvanish : ∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ b → |u.im| ≤ T → u ≠ 1 →
      dedekindZetaSC K S u ≠ 0 := by
    intro u hu_lo hu_hi hu_im hu1 hzu
    obtain ⟨β₁, hβ₁, rfl⟩ := hinterm_T.2.2.2.1 u hu_lo hu_hi hu_im hu1 hzu
    have hlt := hη_exc β₁ hβ₁
    simp at hu_lo
    linarith
  refine ⟨hinterm_T.1, hη_pos, hinterm_T.2.2.1, hη_exc, hnonvanish, ?_, ?_⟩
  · intro u hu_re hu_im
    by_cases him1 : 1 ≤ |u.im|
    · exact (hinterm_T.2.2.2.2.1 u hu_re him1 hu_im).trans
        (mul_le_mul_of_nonneg_right hC_min_le_Cc
          (pow_nonneg (Real.log_nonneg (by linarith)) 3))
    · push Not at him1
      have hQTc_pos : 0 < Q_c * (T_c + 3) := by positivity
      have hQTc_mono : Q_c * (T_c + 3) ≤ Q_c * (T + 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hη_le_c : η ≤ η_c := by
        rw [hη_c_eq]
        dsimp only [η]
        exact div_le_div_of_nonneg_left ha_c.le hlogQc_pos (Real.log_le_log hQTc_pos hQTc_mono)
      have hu_K₀ : u ∈ Icc (1 - η_c) 2 ×ℂ Icc (-1) 1 :=
        ⟨⟨by linarith, by linarith⟩, abs_le.mp him1.le⟩
      have hu1 : u ≠ 1 := fun h ↦ by linarith [show u.re = 1 by simp [h]]
      have hΦ_bd := hM₀ u hu_K₀
      rw [ite_eq_right hu1, norm_mul, norm_pow] at hΦ_bd
      have hu_sub_ge : η ≤ ‖u - 1‖ := by
        have h1 : |u.re - 1| ≤ ‖u - 1‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (u - 1)
        have h2 : |u.re - 1| = η := by rw [hu_re, abs_of_neg (by linarith)]; ring
        linarith
      have hD_le : ‖dirichletSeriesDCont K S f c u‖ ≤ max M₀ 0 / η ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hη_pos)]
        calc ‖dirichletSeriesDCont K S f c u‖ * η ^ 2
            ≤ ‖dirichletSeriesDCont K S f c u‖ * ‖u - 1‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη_pos.le hu_sub_ge 2)
                (norm_nonneg _)
          _ = ‖u - 1‖ ^ 2 * ‖dirichletSeriesDCont K S f c u‖ := mul_comm _ _
          _ ≤ max M₀ 0 := hΦ_bd.trans (le_max_left _ _)
      have hT4 : 4 ≤ T := hT_c4.trans hT
      have hlogT_ge4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
      have hlog_bd : Real.log (Q_c * (T + 3)) ≤ K_η * Real.log T := by
        have h1 : Real.log (Q_c * (T + 3)) ≤ Real.log Q_c + Real.log 2 + Real.log T := by
          rw [Real.log_mul (by linarith) (by linarith)]
          have h2 : Real.log (T + 3) ≤ Real.log (2 * T) :=
            Real.log_le_log (by linarith) (by linarith)
          rw [Real.log_mul two_ne_zero (by linarith)] at h2
          linarith
        have hratio : 1 ≤ Real.log T / Real.log 4 := (one_le_div hlog4_pos).mpr hlogT_ge4
        have hnn : 0 ≤ Real.log Q_c + Real.log 2 :=
          add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg one_le_two)
        calc Real.log (Q_c * (T + 3))
            ≤ (Real.log Q_c + Real.log 2) * (Real.log T / Real.log 4) + Real.log T := by
              nlinarith
          _ = K_η * Real.log T := by rw [hK_η_eq]; ring
      have hη_inv : η⁻¹ ≤ (K_η / a_c) * Real.log T := by
        dsimp [η]
        rw [inv_div, div_le_iff₀ ha_c]
        calc Real.log (Q_c * (T + 3)) ≤ K_η * Real.log T := hlog_bd
          _ = (K_η / a_c) * Real.log T * a_c := by field_simp [ha_c.ne']
      have hη_sq_inv : η⁻¹ ^ 2 ≤ (K_η / a_c) ^ 2 * (Real.log T) ^ 2 :=
        (pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hη_inv 2).trans_eq (mul_pow _ _ 2)
      have hC_low_nn : 0 ≤ C_low := by
        have hK_nn : 0 ≤ K_η := by
          have h1 : 0 ≤ Real.log Q_c := Real.log_nonneg (by linarith)
          have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
          rw [hK_η_eq]; positivity
        rw [hC_low_eq]; positivity
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      calc ‖dirichletSeriesDCont K S f c u‖ ≤ max M₀ 0 * (η ^ 2)⁻¹ := by
            rwa [div_eq_mul_inv] at hD_le
        _ = max M₀ 0 * η⁻¹ ^ 2 := by rw [inv_pow]
        _ ≤ max M₀ 0 * ((K_η / a_c) ^ 2 * (Real.log T) ^ 2) :=
            mul_le_mul_of_nonneg_left hη_sq_inv (le_max_right _ _)
        _ = C_low * (Real.log 4 * (Real.log T) ^ 2) := by
            rw [hC_low_eq]; field_simp [hlog4_pos.ne']
        _ ≤ C_low * (Real.log T * (Real.log T) ^ 2) := by gcongr
        _ = C_low * (Real.log T) ^ 3 := by ring
        _ ≤ C_c * (Real.log T) ^ 3 :=
            mul_le_mul_of_nonneg_right hC_low_le_Cc (pow_nonneg hlogT_nn 3)
  · intro u hu_lo hu_hi him_T
    exact (hinterm_T.2.2.2.2.2 u hu_lo hu_hi him_T).trans
      (mul_le_mul_of_nonneg_right hC_min_le_Cc
        (pow_nonneg (Real.log_nonneg (by linarith)) 3))

end Papers.arxiv_2603_13720

end
