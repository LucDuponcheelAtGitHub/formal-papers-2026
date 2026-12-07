module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës,
"An Information Theoretic Proof of the Radon-Nikodym Theorem",
arXiv:2601.09308 (v2), https://arxiv.org/abs/2601.09308.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalPinsker
public import Papers.arxiv_2601_09308.MeasureLatticeKLDiv

/-!
# Information Projections, Setwise Convergence, and $L^1$ Radon–Nikodym Limits

Formalization of sub-$\sigma$-algebra and sublattice information projections, setwise convergence,
and finite-measure $L^1$ convergence in Section III ("Information divergences", `RadonArXiv.tex`
lines 506–582) of Peter Harremoës, *An Information Theoretic Proof of the Radon-Nikodym Theorem*
(`arXiv:2601.09308v2`).

We formalize:
1. **Scalar KL divergence convergence and unnormalized finite-measure $L^1$ Pinsker**:
   - `tendsto_of_ennrealScalarKLDiv_tendsto_zero`: convergence $b_n \to a$ (and $b_n = \infty$
     eventually when $a = \infty$) from $D(a \Vert b_n) \to 0$.
   - `sq_integral_abs_rnDeriv_sub_le_of_withDensity`: unnormalized Pinsker $L^1(\nu)$ bound
     between `μ.rnDeriv ν` and a density `f` in terms of `klDiv μ (ν.withDensity (ofReal ∘ f))`.
2. **Sub-$\sigma$-algebra information projections and Lemma 13 (`RadonArXiv.tex` lines 506–582)**:
   - `trim_restrict_eq_restrict_trim`, `trimDensity_restrict_ae_eq`, `infoProjMeasure`,
     `klDiv_infoProj_eq`, `klDiv_eq_add_klDiv_infoProj`, `klDiv_infoProj_le`.
   - `tendsto_lintegral_abs_trimDensity_sub`, `cauchySeq_trimDensity_L1`,
     `exists_L1_tendsto_radonNikodym`.
3. **General sublattice information projections (`RadonArXiv.tex` lines 506–532)**:
   - `sublatticeDensity`, `sublatticeInfoProj`, restriction identities
     `sublatticeInfoProj_restrict_top`, `sublatticeInfoProj_restrict_compl`, marginal consistency
     `sublatticeInfoProj_apply_mem`, divergence identity
     `measureLatticeKLDiv_sublatticeInfoProj_eq`, Pythagorean identity
     `measureLatticeKLDiv_eq_add_sublatticeInfoProj`, and projection optimality
     `measureLatticeKLDiv_sublatticeInfoProj_le`.
4. **Proposition 12 (`RadonArXiv.tex` lines 533–551)** (`tendsto_sublatticeInfoProj_apply`,
   `tendsto_infoProjMeasure_apply`): setwise convergence $\mu_n(A) \to \mu(A)$ for arbitrary
   measures when $D(\mu \Vert \nu) < \infty$ and sublattice/sub-$\sigma$-algebra divergences
   converge to $D(\mu \Vert \nu)$, together with `measureLatticeKLDiv_infoProj_eq` and
   `measureLatticeKLDiv_eq_add_klDiv_infoProj`.

## Main declarations

* `Papers.arxiv_2601_09308.tendsto_of_ennrealScalarKLDiv_tendsto_zero`,
  `Papers.arxiv_2601_09308.sq_integral_abs_rnDeriv_sub_le_of_withDensity`
* `Papers.arxiv_2601_09308.trim_restrict_eq_restrict_trim`,
  `Papers.arxiv_2601_09308.trimDensity_restrict_ae_eq`,
  `Papers.arxiv_2601_09308.infoProjMeasure`,
  `Papers.arxiv_2601_09308.klDiv_infoProj_eq`,
  `Papers.arxiv_2601_09308.klDiv_eq_add_klDiv_infoProj`,
  `Papers.arxiv_2601_09308.klDiv_infoProj_le`
* `Papers.arxiv_2601_09308.tendsto_lintegral_abs_trimDensity_sub`,
  `Papers.arxiv_2601_09308.cauchySeq_trimDensity_L1`,
  `Papers.arxiv_2601_09308.exists_L1_tendsto_radonNikodym`
* `Papers.arxiv_2601_09308.sublatticeDensity`,
  `Papers.arxiv_2601_09308.sublatticeInfoProj`,
  `Papers.arxiv_2601_09308.sublatticeInfoProj_restrict_top`,
  `Papers.arxiv_2601_09308.sublatticeInfoProj_restrict_compl`,
  `Papers.arxiv_2601_09308.sublatticeInfoProj_apply_mem`,
  `Papers.arxiv_2601_09308.measureLatticeKLDiv_sublatticeInfoProj_eq`,
  `Papers.arxiv_2601_09308.measureLatticeKLDiv_eq_add_sublatticeInfoProj`,
  `Papers.arxiv_2601_09308.measureLatticeKLDiv_sublatticeInfoProj_le`
* `Papers.arxiv_2601_09308.measureLatticeKLDiv_infoProj_eq`,
  `Papers.arxiv_2601_09308.measureLatticeKLDiv_eq_add_klDiv_infoProj`,
  `Papers.arxiv_2601_09308.tendsto_sublatticeInfoProj_apply`,
  `Papers.arxiv_2601_09308.tendsto_infoProjMeasure_apply`

## Source correspondence

* `RadonArXiv.tex` (`arXiv:2601.09308v2`, Section III,
  lines 506–582):
  - Lines 506–532: `infoProjMeasure`, `klDiv_infoProj_eq`, `klDiv_eq_add_klDiv_infoProj`,
    `klDiv_infoProj_le`, `sublatticeDensity`, `sublatticeInfoProj`,
    `measureLatticeKLDiv_sublatticeInfoProj_eq`, `measureLatticeKLDiv_eq_add_sublatticeInfoProj`,
    `measureLatticeKLDiv_sublatticeInfoProj_le`.
  - Proposition 12 (lines 533–551): `tendsto_sublatticeInfoProj_apply`,
    `tendsto_infoProjMeasure_apply`.
  - Lemma 13 (lines 555–582): `cauchySeq_trimDensity_L1`, `exists_L1_tendsto_radonNikodym`.
-/

public section

open MeasureTheory InformationTheory Real Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09308

/-! ### 1. Scalar `ennrealScalarKLDiv` convergence and unnormalized finite-measure $L^1$ Pinsker -/

section ScalarConvergenceAndPinsker

private lemma sq_integral_le_mul_of_sq_le_ae {α : Type*} {m₀ : MeasurableSpace α}
    {μ : @Measure α m₀} {w u v : α → ℝ}
    (hw : Integrable w μ) (hu : Integrable u μ) (hv : Integrable v μ)
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x) (hv_nn : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hsq : ∀ᵐ x ∂μ, (w x) ^ 2 ≤ u x * v x) :
    (∫ x, w x ∂μ) ^ 2 ≤ (∫ x, u x ∂μ) * (∫ x, v x ∂μ) := by
  have hdisc : discrim (∫ x, u x ∂μ) (-2 * ∫ x, w x ∂μ) (∫ x, v x ∂μ) ≤ 0 := by
    refine discrim_le_zero fun t ↦ ?_
    have hpt : ∀ᵐ x ∂μ, 0 ≤ (t * t) * u x + (-2 * t) * w x + v x := by
      filter_upwards [hu_nn, hv_nn, hsq] with x hux hvx hx
      rcases eq_or_lt_of_le hux with h0 | hpos
      · have hw0 : w x = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by rw [← h0, zero_mul] at hx; exact hx) (sq_nonneg _))
        simp [← h0, hw0, hvx]
      · exact nonneg_of_mul_nonneg_right
          (show 0 ≤ u x * ((t * t) * u x + (-2 * t) * w x + v x) by
            nlinarith [sq_nonneg (t * u x - w x)]) hpos
    have h1 : Integrable (fun x ↦ (t * t) * u x) μ := hu.const_mul (t * t)
    have h2 : Integrable (fun x ↦ (-2 * t) * w x) μ := hw.const_mul (-2 * t)
    have h12 : Integrable (fun x ↦ (t * t) * u x + (-2 * t) * w x) μ := h1.add h2
    have hint := integral_nonneg_of_ae hpt
    rw [integral_add h12 hv, integral_add h1 h2, integral_const_mul, integral_const_mul] at hint
    linarith
  rw [discrim] at hdisc; linarith

/-- **Scalar KL convergence**: if $D(a \Vert b_n) \to 0$ in `[0, ∞]`, then $b_n \to a$; moreover,
if $a = \infty$, then $b_n = \infty$ eventually. -/
theorem tendsto_of_ennrealScalarKLDiv_tendsto_zero {a : ℝ≥0∞} {b : ℕ → ℝ≥0∞}
    (h : Tendsto (fun n ↦ ennrealScalarKLDiv a (b n)) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 a) ∧ (a = ⊤ → ∀ᶠ n in atTop, b n = ⊤) := by
  by_cases ha_top : a = ⊤
  · subst ha_top
    have hev_top : ∀ᶠ n in atTop, b n = ⊤ := by
      have hlt : ∀ᶠ n in atTop, ennrealScalarKLDiv ⊤ (b n) < ⊤ :=
        (tendsto_order.mp h).2 ⊤ ENNReal.zero_lt_top
      refine hlt.mono fun n hn ↦ ?_
      rcases ennrealScalarKLDiv_ne_top_iff.mp hn.ne with h_eq | ⟨ht, _⟩
      · exact h_eq.symm
      · exact absurd rfl ht
    exact ⟨tendsto_const_nhds.congr' (hev_top.mono fun _ hn ↦ hn.symm), fun _ ↦ hev_top⟩
  · refine ⟨?_, fun h' ↦ absurd h' ha_top⟩
    by_cases ha0 : a = 0
    · subst ha0
      have h_eq : ∀ y : ℝ≥0∞, ennrealScalarKLDiv 0 y = y := fun y ↦ by
        rw [ennrealScalarKLDiv_def]
        split_ifs with h1 h2
        · exact h1
        · rcases h2 with h2 | h2 | h2
          · exact absurd h2 ENNReal.zero_ne_top
          · exact h2.symm
          · exact absurd h2.symm h1
        · have hy_top : y ≠ ⊤ := by tauto
          simp [klFun_zero, ENNReal.ofReal_toReal hy_top]
      simpa only [h_eq] using h
    · have hev_lt : ∀ᶠ n in atTop, ennrealScalarKLDiv a (b n) < ENNReal.ofReal (1 / 4) :=
        (tendsto_order.mp h).2 _ (ENNReal.ofReal_pos.mpr (by norm_num))
      have hev_b : ∀ᶠ n in atTop, b n ≠ ⊤ ∧ b n ≠ 0 ∧ (b n).toReal ≤ 2 * a.toReal + 1 :=
        hev_lt.mono fun n hn ↦ by
          have hne : ennrealScalarKLDiv a (b n) ≠ ⊤ :=
            ne_top_of_le_ne_top (by simp) hn.le
          have hb_top : b n ≠ ⊤ := by
            rcases ennrealScalarKLDiv_ne_top_iff.mp hne with h_eq | ⟨_, hb, _⟩
            · exact h_eq ▸ ha_top
            · exact hb
          have hb_0 : b n ≠ 0 := by
            rcases ennrealScalarKLDiv_ne_top_iff.mp hne with h_eq | ⟨_, _, hb⟩
            · exact h_eq ▸ ha0
            · exact hb
          refine ⟨hb_top, hb_0, ?_⟩
          by_cases hle : (b n).toReal ≤ a.toReal + 1
          · linarith [ENNReal.toReal_nonneg (a := a)]
          · have h0 : (b n).toReal = 0 → a.toReal = 0 := fun h0 ↦
              absurd ((ENNReal.toReal_eq_zero_iff (b n)).mp h0 |>.resolve_right hb_top) hb_0
            have hp := InformationTheory.three_mul_sq_sub_le_perspective_klFun
              ENNReal.toReal_nonneg ENNReal.toReal_nonneg h0
            have hval : (b n).toReal * klFun (a.toReal / (b n).toReal) =
                (ennrealScalarKLDiv a (b n)).toReal := by
              rw [ennrealScalarKLDiv_of_ne_top ha_top hb_top hb_0, ENNReal.toReal_ofReal
                (mul_nonneg ENNReal.toReal_nonneg
                  (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))]
            have hR_le : (ennrealScalarKLDiv a (b n)).toReal ≤ 1 / 4 := by
              simpa using ENNReal.toReal_mono (by simp) hn.le
            have hnn : 0 ≤ 2 * a.toReal + 4 * (b n).toReal := by
              have := ENNReal.toReal_nonneg (a := a)
              have := ENNReal.toReal_nonneg (a := b n)
              linarith
            have hsq_le : 3 * (a.toReal - (b n).toReal) ^ 2 ≤
                (2 * a.toReal + 4 * (b n).toReal) * (1 / 4) :=
              (hval ▸ hp).trans (mul_le_mul_of_nonneg_left hR_le hnn)
            have h1 : (b n).toReal - a.toReal ≤ (a.toReal - (b n).toReal) ^ 2 := by
              nlinarith
            linarith
      have ht_R : Tendsto (fun n ↦ (ennrealScalarKLDiv a (b n)).toReal) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuousAt_toReal (by simp)).tendsto.comp h
      have ht_sq : Tendsto (fun n ↦ (a.toReal - (b n).toReal) ^ 2) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using ht_R.const_mul ((10 * a.toReal + 4) / 3))
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hev_b.mono fun n ⟨hb_top, hb_0, hb_bdd⟩ ↦ ?_)
        have h0 : (b n).toReal = 0 → a.toReal = 0 := fun h0 ↦
          absurd ((ENNReal.toReal_eq_zero_iff (b n)).mp h0 |>.resolve_right hb_top) hb_0
        have hp := InformationTheory.three_mul_sq_sub_le_perspective_klFun
          ENNReal.toReal_nonneg ENNReal.toReal_nonneg h0
        have hval : (b n).toReal * klFun (a.toReal / (b n).toReal) =
            (ennrealScalarKLDiv a (b n)).toReal := by
          rw [ennrealScalarKLDiv_of_ne_top ha_top hb_top hb_0, ENNReal.toReal_ofReal
            (mul_nonneg ENNReal.toReal_nonneg
              (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))]
        have h_mul : (2 * a.toReal + 4 * (b n).toReal) * (ennrealScalarKLDiv a (b n)).toReal ≤
            (10 * a.toReal + 4) * (ennrealScalarKLDiv a (b n)).toReal :=
          mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
        have h_le : 3 * (a.toReal - (b n).toReal) ^ 2 ≤
            (10 * a.toReal + 4) * (ennrealScalarKLDiv a (b n)).toReal :=
          (hval ▸ hp).trans h_mul
        linarith
      have ht_abs : Tendsto (fun n ↦ |a.toReal - (b n).toReal|) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
          (Continuous.tendsto continuous_sqrt 0).comp ht_sq
      have ht_real : Tendsto (fun n ↦ (b n).toReal) atTop (𝓝 a.toReal) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simpa only [Real.norm_eq_abs, abs_sub_comm] using ht_abs
      have ht_ofReal : Tendsto (fun n ↦ ENNReal.ofReal (b n).toReal) atTop
          (𝓝 (ENNReal.ofReal a.toReal)) := ENNReal.tendsto_ofReal ht_real
      rw [ENNReal.ofReal_toReal ha_top] at ht_ofReal
      exact ht_ofReal.congr' (hev_b.mono fun n ⟨hb_top, _, _⟩ ↦ ENNReal.ofReal_toReal hb_top)

/-- **Unnormalized finite-measure $L^1(\nu)$ Pinsker bound**: for finite measures `μ, ν` and a
nonnegative `ν`-integrable density `f` with `klDiv μ (ν.withDensity (ofReal ∘ f)) ≠ ⊤`,
`(∫ x, |(μ.rnDeriv ν x).toReal - f x| ∂ν) ^ 2 ≤
  ((2 * μ.real Set.univ + 4 * θ.real Set.univ) / 3) * (klDiv μ θ).toReal`
where `θ = ν.withDensity (fun ω ↦ ENNReal.ofReal (f ω))`. -/
theorem sq_integral_abs_rnDeriv_sub_le_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f ν)
    (hfin : klDiv μ (ν.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) ≠ ⊤) :
    (∫ x, |(μ.rnDeriv ν x).toReal - f x| ∂ν) ^ 2 ≤
      ((2 * μ.real Set.univ +
        4 * (ν.withDensity (fun ω ↦ ENNReal.ofReal (f ω))).real Set.univ) / 3) *
        (klDiv μ (ν.withDensity (fun ω ↦ ENNReal.ofReal (f ω)))).toReal := by
  let θ := ν.withDensity fun ω ↦ ENNReal.ofReal (f ω)
  have hθ_univ : θ Set.univ = ENNReal.ofReal (∫ ω, f ω ∂ν) := by
    dsimp [θ]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
  have _ : IsFiniteMeasure θ := ⟨by rw [hθ_univ]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨hμθ, _⟩ := klDiv_ne_top_iff.mp hfin
  have hμν : μ ≪ ν := hμθ.trans (withDensity_absolutelyContinuous _ _)
  have hmul := Measure.rnDeriv_mul_rnDeriv (μ := μ) (ν := θ) (κ := ν) hμθ
  have hrn_θν : θ.rnDeriv ν =ᵐ[ν] fun ω ↦ ENNReal.ofReal (f ω) :=
    Measure.rnDeriv_withDensity ν hf_meas.ennreal_ofReal
  have h_supp : ∀ᵐ ω ∂ν, f ω = 0 → (μ.rnDeriv ν ω).toReal = 0 := by
    filter_upwards [hmul, hrn_θν] with ω hmulω hθνω hf0
    dsimp only [Pi.mul_apply] at hmulω
    have hzero : μ.rnDeriv ν ω = 0 := by
      rw [← hmulω, hθνω, hf0, ENNReal.ofReal_zero, mul_zero]
    simp [hzero]
  have hkl_eq : klDiv μ θ =
      ∫⁻ ω, ENNReal.ofReal (f ω * klFun ((μ.rnDeriv ν ω).toReal / f ω)) ∂ν := by
    have hg : AEMeasurable (fun x ↦ ENNReal.ofReal (klFun (μ.rnDeriv θ x).toReal)) ν :=
      (measurable_klFun.comp (μ.measurable_rnDeriv θ).ennreal_toReal).ennreal_ofReal.aemeasurable
    rw [klDiv_eq_lintegral_klFun_of_ac hμθ,
      lintegral_withDensity_eq_lintegral_mul₀ hf_meas.ennreal_ofReal.aemeasurable hg]
    refine lintegral_congr_ae ?_
    filter_upwards [hmul, hrn_θν, Measure.rnDeriv_ne_top μ ν] with ω hmulω hθνω hne_top
    dsimp only [Pi.mul_apply] at hmulω ⊢
    rw [← ENNReal.ofReal_mul (hf_nn ω)]
    congr 1
    by_cases hf0 : f ω = 0
    · simp [hf0]
    · have h_rn : (μ.rnDeriv ν ω).toReal = (μ.rnDeriv θ ω).toReal * f ω := by
        rw [← hmulω, hθνω, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf_nn ω)]
      rw [h_rn, mul_div_cancel_right₀ _ hf0]
  let w : Ω → ℝ := fun ω ↦ |(μ.rnDeriv ν ω).toReal - f ω|
  let u : Ω → ℝ := fun ω ↦ (2 * (μ.rnDeriv ν ω).toReal + 4 * f ω) / 3
  let v : Ω → ℝ := fun ω ↦ f ω * klFun ((μ.rnDeriv ν ω).toReal / f ω)
  have hrn_int : Integrable (fun ω ↦ (μ.rnDeriv ν ω).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hv_meas : Measurable v :=
    hf_meas.mul (measurable_klFun.comp ((μ.measurable_rnDeriv ν).ennreal_toReal.div hf_meas))
  have hv_nn : ∀ ω, 0 ≤ v ω := fun ω ↦
    mul_nonneg (hf_nn ω) (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg (hf_nn ω)))
  have hv_int : Integrable v ν := ⟨hv_meas.aestronglyMeasurable, by
    simp_rw [HasFiniteIntegral, Real.eNorm_of_nonneg (hv_nn _)]
    rw [← hkl_eq]; exact lt_top_iff_ne_top.mpr hfin⟩
  have hsq : ∀ᵐ ω ∂ν, (w ω) ^ 2 ≤ u ω * v ω := by
    filter_upwards [h_supp] with ω hω
    have hsc := InformationTheory.three_mul_sq_sub_le_perspective_klFun
      (a := (μ.rnDeriv ν ω).toReal) (b := f ω) ENNReal.toReal_nonneg (hf_nn ω) hω
    dsimp only [w, u, v]; rw [sq_abs]; linarith
  have hcs := sq_integral_le_mul_of_sq_le_ae (hrn_int.sub hf_int).abs
    (((hrn_int.const_mul 2).add (hf_int.const_mul 4)).div_const 3) hv_int
    (ae_of_all _ fun ω ↦ by
      change 0 ≤ (2 * (μ.rnDeriv ν ω).toReal + 4 * f ω) / 3
      linarith [ENNReal.toReal_nonneg (a := μ.rnDeriv ν ω), hf_nn ω])
    (ae_of_all _ hv_nn) hsq
  have hint_u : ∫ ω, u ω ∂ν = (2 * μ.real Set.univ + 4 * θ.real Set.univ) / 3 := by
    have hθ_real : θ.real Set.univ = ∫ ω, f ω ∂ν := by
      simp only [Measure.real, hθ_univ]
      exact ENNReal.toReal_ofReal (integral_nonneg hf_nn)
    change ∫ ω, (2 * (μ.rnDeriv ν ω).toReal + 4 * f ω) / 3 ∂ν = _
    rw [integral_div, integral_add (hrn_int.const_mul 2) (hf_int.const_mul 4),
      integral_const_mul, integral_const_mul, Measure.integral_toReal_rnDeriv hμν, hθ_real]
  have hint_v : ∫ ω, v ω ∂ν = (klDiv μ θ).toReal := by
    rw [hkl_eq, ← ofReal_integral_eq_lintegral_ofReal hv_int (ae_of_all _ hv_nn),
      ENNReal.toReal_ofReal (integral_nonneg hv_nn)]
  simpa only [w, u, Pi.add_apply, Pi.sub_apply, hint_u, hint_v] using hcs

end ScalarConvergenceAndPinsker

/-! ### 2. Sub-$\sigma$-algebra information projections and $L^1$ convergence (Lemma 13) -/

section InfoProjectionAndL1Convergence

/-- Trimming and restricting by a sub-$\sigma$-algebra measurable set `S` commute:
`(μ.restrict S).trim hm = (μ.trim hm).restrict S`. -/
theorem trim_restrict_eq_restrict_trim {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : @Measure Ω m₀) {S : Set Ω} (hS : MeasurableSet[m] S) :
    (μ.restrict S).trim hm = (μ.trim hm).restrict S := by
  ext A hA
  rw [trim_measurableSet_eq hm hA, Measure.restrict_apply (hm A hA),
    Measure.restrict_apply hA, trim_measurableSet_eq hm (hA.inter hS)]

private lemma trimDensity_restrict_ae_eq_of_trim_ac {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ ν : @Measure Ω m₀) (hac_m : μ.trim hm ≪ ν.trim hm)
    [h_sf_μm : @SigmaFinite Ω m (μ.trim hm)] [h_sf_νm : @SigmaFinite Ω m (ν.trim hm)]
    {S : Set Ω} (hS : MeasurableSet[m] S) (hμS : μ S ≠ ⊤) (hνS : ν S ≠ ⊤) :
    trimDensity hm (μ.restrict S) (ν.restrict S) =ᵐ[ν.restrict S] trimDensity hm μ ν := by
  have _ : @IsFiniteMeasure Ω m ((μ.restrict S).trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm .univ, Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.mpr hμS⟩
  have _ : @IsFiniteMeasure Ω m ((ν.restrict S).trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm .univ, Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.mpr hνS⟩
  have hac_Sm : (μ.restrict S).trim hm ≪ (ν.restrict S).trim hm := by
    rw [trim_restrict_eq_restrict_trim hm μ hS, trim_restrict_eq_restrict_trim hm ν hS]
    exact hac_m.restrict S
  have h_rn : ((μ.restrict S).trim hm).rnDeriv ((ν.restrict S).trim hm) =ᵐ[(ν.restrict S).trim hm]
      (μ.trim hm).rnDeriv (ν.trim hm) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (((μ.restrict S).trim hm).measurable_rnDeriv ((ν.restrict S).trim hm))
      ((μ.trim hm).measurable_rnDeriv (ν.trim hm)) (fun A hA _ ↦ ?_)
    have h_rr : ((ν.trim hm).restrict S).restrict A = (ν.trim hm).restrict (A ∩ S) :=
      Measure.restrict_restrict hA
    rw [@Measure.setLIntegral_rnDeriv Ω m ((μ.restrict S).trim hm) ((ν.restrict S).trim hm)
        _ _ hac_Sm A,
      trim_restrict_eq_restrict_trim hm μ hS, trim_restrict_eq_restrict_trim hm ν hS,
      Measure.restrict_apply hA, h_rr,
      @Measure.setLIntegral_rnDeriv Ω m (μ.trim hm) (ν.trim hm) _ _ hac_m (A ∩ S)]
  have h_ae_trim : trimDensity hm (μ.restrict S) (ν.restrict S) =ᵐ[(ν.restrict S).trim hm]
      trimDensity hm μ ν := by
    filter_upwards [h_rn] with x hx
    simp only [trimDensity_def, hx]
  exact ae_of_ae_trim hm h_ae_trim

/-- Restricting finite-measure `m`-measurable sets preserves `trimDensity` almost everywhere
wrt `ν.restrict S`. -/
theorem trimDensity_restrict_ae_eq {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ ν : @Measure Ω m₀) (hac : μ ≪ ν)
    [@SigmaFinite Ω m (μ.trim hm)] [@SigmaFinite Ω m (ν.trim hm)]
    {S : Set Ω} (hS : MeasurableSet[m] S) (hμS : μ S ≠ ⊤) (hνS : ν S ≠ ⊤) :
    trimDensity hm (μ.restrict S) (ν.restrict S) =ᵐ[ν.restrict S] trimDensity hm μ ν :=
  trimDensity_restrict_ae_eq_of_trim_ac hm μ ν (hac.trim hm) hS hμS hνS


/-- **Sub-$\sigma$-algebra information projection** (`RadonArXiv.tex` lines 506–520):
$\mu_m(A) = \int_A \frac{d(\mu|_m)}{d(\nu|_m)} \, d\nu$. -/
noncomputable def infoProjMeasure {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (μ ν : @Measure Ω m₀) : @Measure Ω m₀ :=
  ν.withDensity fun x ↦ ENNReal.ofReal (trimDensity hm μ ν x)

/-- Definitional unfolding of `infoProjMeasure`. -/
theorem infoProjMeasure_def {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (μ ν : @Measure Ω m₀) :
    infoProjMeasure hm μ ν = ν.withDensity fun x ↦ ENNReal.ofReal (trimDensity hm μ ν x) := by
  rfl

private lemma infoProjMeasure_trim_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (μ ν : @Measure Ω m₀)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hfin : klDiv (μ.trim hm) (ν.trim hm) ≠ ⊤) :
    (infoProjMeasure hm μ ν).trim hm = μ.trim hm := by
  have _ : @IsFiniteMeasure Ω m (μ.trim hm) := isFiniteMeasure_trim hm
  have _ : @IsFiniteMeasure Ω m (ν.trim hm) := isFiniteMeasure_trim hm
  have hac : μ.trim hm ≪ ν.trim hm := (klDiv_ne_top_iff.mp hfin).1
  refine Measure.ext fun A hA ↦ ?_
  rw [trim_measurableSet_eq hm hA, infoProjMeasure_def, withDensity_apply _ (hm A hA)]
  have hmeas_rn : Measurable[m] ((μ.trim hm).rnDeriv (ν.trim hm)) :=
    @Measure.measurable_rnDeriv Ω m _ _
  have h_eq : ∫⁻ x in A, ENNReal.ofReal (trimDensity hm μ ν x) ∂ν =
      ∫⁻ x in A, (μ.trim hm).rnDeriv (ν.trim hm) x ∂(ν.trim hm) := by
    simp only [trimDensity_def]
    rw [← setLIntegral_trim hm (hmeas_rn.ennreal_toReal.ennreal_ofReal) hA]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [@Measure.rnDeriv_ne_top Ω m (μ.trim hm) (ν.trim hm) _] with x hx _
    exact ENNReal.ofReal_toReal hx
  rw [h_eq, @Measure.setLIntegral_rnDeriv Ω m (μ.trim hm) (ν.trim hm) _ _ hac A]

private lemma isFiniteMeasure_infoProjMeasure {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (μ ν : @Measure Ω m₀)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hfin : klDiv (μ.trim hm) (ν.trim hm) ≠ ⊤) :
    IsFiniteMeasure (infoProjMeasure hm μ ν) := by
  refine ⟨?_⟩
  have h := congrArg (fun ρ : @Measure Ω m ↦ ρ Set.univ) (infoProjMeasure_trim_eq hm μ ν hfin)
  rw [trim_measurableSet_eq hm .univ, trim_measurableSet_eq hm .univ] at h
  rw [h]; exact measure_lt_top μ Set.univ

/-- **Divergence of an information projection** (`RadonArXiv.tex` line 521):
$D(\mu_m \Vert \nu) = D(\mu|_m \Vert \nu|_m)$. -/
theorem klDiv_infoProj_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (μ ν : @Measure Ω m₀)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hfin : klDiv (μ.trim hm) (ν.trim hm) ≠ ⊤) :
    klDiv (infoProjMeasure hm μ ν) ν = klDiv (μ.trim hm) (ν.trim hm) := by
  have _ : IsFiniteMeasure (infoProjMeasure hm μ ν) := isFiniteMeasure_infoProjMeasure hm μ ν hfin
  have hac_proj : infoProjMeasure hm μ ν ≪ ν := withDensity_absolutelyContinuous _ _
  have hmeas_rn : Measurable[m] ((μ.trim hm).rnDeriv (ν.trim hm)) :=
    @Measure.measurable_rnDeriv Ω m _ _
  have hd_meas : @Measurable Ω ℝ≥0∞ m₀ _ (fun x ↦ ENNReal.ofReal (trimDensity hm μ ν x)) := by
    simp only [trimDensity_def]
    exact Measurable.mono (ma := m) (ma' := m₀) (hmeas_rn.ennreal_toReal.ennreal_ofReal) hm le_rfl
  have hrn : (infoProjMeasure hm μ ν).rnDeriv ν =ᵐ[ν]
      fun x ↦ ENNReal.ofReal (trimDensity hm μ ν x) :=
    Measure.rnDeriv_withDensity ν hd_meas
  rw [klDiv_eq_lintegral_klFun_of_ac hac_proj]
  have hlint : ∫⁻ x, ENNReal.ofReal (klFun ((infoProjMeasure hm μ ν).rnDeriv ν x).toReal) ∂ν =
      ∫⁻ x, ENNReal.ofReal (klFun (trimDensity hm μ ν x)) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn] with x hx
    rw [hx, ENNReal.toReal_ofReal (trimDensity_nonneg hm μ ν x)]
  have htrim : ∫⁻ x, ENNReal.ofReal (klFun (trimDensity hm μ ν x)) ∂ν =
      ∫⁻ x, ENNReal.ofReal (klFun (((μ.trim hm).rnDeriv (ν.trim hm) x).toReal)) ∂(ν.trim hm) := by
    simp only [trimDensity_def]
    exact (lintegral_trim hm (measurable_klFun.comp hmeas_rn.ennreal_toReal).ennreal_ofReal).symm
  have hac_m : μ.trim hm ≪ ν.trim hm := (klDiv_ne_top_iff.mp hfin).1
  rw [hlint, htrim, @klDiv_eq_lintegral_klFun_of_ac Ω m (μ.trim hm) (ν.trim hm) _ _ hac_m]

/-- **Pythagorean identity for information projections** (`RadonArXiv.tex` lines 523–525):
for any finite measure $\theta$ agreeing with $\mu$ on $m$,
$D(\theta \Vert \nu) = D(\theta \Vert \mu_m) + D(\mu_m \Vert \nu)$. -/
theorem klDiv_eq_add_klDiv_infoProj {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (μ ν θ : @Measure Ω m₀)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure θ]
    (hfin : klDiv (μ.trim hm) (ν.trim hm) ≠ ⊤) (hθm : θ.trim hm = μ.trim hm) :
    klDiv θ ν = klDiv θ (infoProjMeasure hm μ ν) + klDiv (infoProjMeasure hm μ ν) ν := by
  let μm := infoProjMeasure hm μ ν
  have _ : IsFiniteMeasure μm := isFiniteMeasure_infoProjMeasure hm μ ν hfin
  have _ : @IsFiniteMeasure Ω m (μ.trim hm) := isFiniteMeasure_trim hm
  have _ : @IsFiniteMeasure Ω m (ν.trim hm) := isFiniteMeasure_trim hm
  have hproj_eq : klDiv μm ν = klDiv (μ.trim hm) (ν.trim hm) := klDiv_infoProj_eq hm μ ν hfin
  have hfin_μm_ν : klDiv μm ν ≠ ⊤ := hproj_eq ▸ hfin
  have hmeas_rn : Measurable[m] ((μ.trim hm).rnDeriv (ν.trim hm)) :=
    @Measure.measurable_rnDeriv Ω m _ _
  have hd_meas : @Measurable Ω ℝ≥0∞ m₀ _ (fun x ↦ ENNReal.ofReal (trimDensity hm μ ν x)) := by
    simp only [trimDensity_def]
    exact Measurable.mono (ma := m) (ma' := m₀) (hmeas_rn.ennreal_toReal.ennreal_ofReal) hm le_rfl
  by_cases hθ_ac_ν : θ ≪ ν
  · have hθ_ac_m : θ.trim hm ≪ ν.trim hm := by rw [hθm]; exact (klDiv_ne_top_iff.mp hfin).1
    have hd_pos : ∀ᵐ x ∂θ, 0 < trimDensity hm μ ν x := by
      let Z0 := {x | (μ.trim hm).rnDeriv (ν.trim hm) x = 0}
      have hZ0_m : MeasurableSet[m] Z0 := hmeas_rn (measurableSet_singleton 0)
      have hnull_m : (θ.trim hm) Z0 = 0 := by
        rw [hθm, ← @Measure.setLIntegral_rnDeriv Ω m (μ.trim hm) (ν.trim hm) _ _
          (klDiv_ne_top_iff.mp hfin).1 Z0]
        exact (setLIntegral_congr_fun hZ0_m fun _ hx ↦ hx).trans
          (by simp only [lintegral_const, Measure.restrict_apply_univ, zero_mul])
      let T0 := {x | (μ.trim hm).rnDeriv (ν.trim hm) x = ⊤}
      have hT0_m : MeasurableSet[m] T0 := hmeas_rn (measurableSet_singleton ⊤)
      have htop_νm : (ν.trim hm) T0 = 0 := by
        simpa only [T0, ne_eq, Decidable.not_not] using
          ae_iff.mp (@Measure.rnDeriv_ne_top Ω m (μ.trim hm) (ν.trim hm) _)
      have htop_m : (θ.trim hm) T0 = 0 := hθ_ac_m htop_νm
      rw [trim_measurableSet_eq hm hZ0_m] at hnull_m
      rw [trim_measurableSet_eq hm hT0_m] at htop_m
      have hnull' : ∀ᵐ x ∂θ, (μ.trim hm).rnDeriv (ν.trim hm) x ≠ 0 :=
        ae_iff.mpr (by simpa only [Z0, ne_eq, Decidable.not_not] using hnull_m)
      have htop' : ∀ᵐ x ∂θ, (μ.trim hm).rnDeriv (ν.trim hm) x ≠ ⊤ :=
        ae_iff.mpr (by simpa only [T0, ne_eq, Decidable.not_not] using htop_m)
      filter_upwards [hnull', htop'] with x hx0 hxtop
      simp only [trimDensity_def]
      exact ENNReal.toReal_pos hx0 hxtop
    have hθ_ac_μm : θ ≪ μm := by
      refine Measure.AbsolutelyContinuous.mk fun A hA hμmA ↦ ?_
      change infoProjMeasure hm μ ν A = 0 at hμmA
      rw [infoProjMeasure_def, withDensity_apply _ hA,
        setLIntegral_eq_zero_iff hA hd_meas] at hμmA
      have hν_null : ν (A ∩ {x | 0 < trimDensity hm μ ν x}) = 0 :=
        measure_mono_null (fun x ⟨hxA, hxpos⟩ ↦ by
          have hpos : 0 < trimDensity hm μ ν x := hxpos
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
          exact fun h ↦ (ENNReal.ofReal_pos.mpr hpos).ne' (h hxA)) hμmA
      have h0_1 : θ (A ∩ {x | 0 < trimDensity hm μ ν x}) = 0 := hθ_ac_ν hν_null
      have h0_2 : θ (A ∩ {x | 0 < trimDensity hm μ ν x}ᶜ) = 0 :=
        measure_mono_null Set.inter_subset_right hd_pos
      refine le_antisymm ?_ bot_le
      calc θ A = θ (A ∩ {x | 0 < trimDensity hm μ ν x} ∪
              A ∩ {x | 0 < trimDensity hm μ ν x}ᶜ) := by rw [Set.inter_union_compl]
        _ ≤ θ (A ∩ {x | 0 < trimDensity hm μ ν x}) +
              θ (A ∩ {x | 0 < trimDensity hm μ ν x}ᶜ) := measure_union_le _ _
        _ = 0 := by rw [h0_1, h0_2, add_zero]
    have hmul := Measure.rnDeriv_mul_rnDeriv (μ := θ) (ν := μm) (κ := ν) hθ_ac_μm
    have hrn_μm_ν : μm.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (trimDensity hm μ ν x) :=
      Measure.rnDeriv_withDensity ν hd_meas
    have hllr_eq : llr θ ν =ᵐ[θ] fun x ↦ llr θ μm x + log (trimDensity hm μ ν x) := by
      filter_upwards [hθ_ac_ν.ae_eq hmul, hθ_ac_ν.ae_eq hrn_μm_ν, hd_pos,
        hθ_ac_μm (Measure.rnDeriv_ne_top θ μm), Measure.rnDeriv_pos hθ_ac_μm] with
        x hmulx hμmx hpos htop_θ hpos_θ
      have hmul_x : θ.rnDeriv ν x = θ.rnDeriv μm x * ENNReal.ofReal (trimDensity hm μ ν x) := by
        simpa [hμmx] using hmulx.symm
      simp only [llr_def, hmul_x, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le]
      rw [Real.log_mul (ENNReal.toReal_pos hpos_θ.ne' htop_θ).ne' hpos.ne']
    have hint_log : Integrable (fun x ↦ log (trimDensity hm μ ν x)) θ := by
      have hint_m : Integrable (fun x ↦ log (trimDensity hm μ ν x)) (θ.trim hm) := by
        simp only [trimDensity_def]; rw [hθm]; exact (klDiv_ne_top_iff.mp hfin).2
      exact integrable_of_integrable_trim hm hint_m
    have hlint_log : ∫ x, log (trimDensity hm μ ν x) ∂θ =
        (klDiv μm ν).toReal - ν.real Set.univ + μm.real Set.univ := by
      have h1 : ∫ x, log (trimDensity hm μ ν x) ∂θ =
          ∫ x, log (trimDensity hm μ ν x) ∂(θ.trim hm) := by
        simp only [trimDensity_def]
        have htr := integral_trim (μ := θ) hm
          (measurable_log.comp hmeas_rn.ennreal_toReal).stronglyMeasurable
        dsimp only [Function.comp_def] at htr
        rw [htr]
      have hμm_univ : μm.real Set.univ = (μ.trim hm).real Set.univ := by
        have h := congrArg (fun ρ : @Measure Ω m ↦ ρ Set.univ) (infoProjMeasure_trim_eq hm μ ν hfin)
        simp only [Measure.real, trim_measurableSet_eq hm .univ] at h ⊢; rw [h]
      have hν_univ : (ν.trim hm).real Set.univ = ν.real Set.univ := by
        simp [Measure.real, trim_measurableSet_eq hm .univ]
      rw [h1, hθm, hproj_eq, hμm_univ, ← hν_univ,
        @toReal_klDiv Ω m (μ.trim hm) (ν.trim hm) _ _ (klDiv_ne_top_iff.mp hfin).1
          (klDiv_ne_top_iff.mp hfin).2]
      simp only [llr_def, trimDensity_def]; ring
    by_cases hint_θμm : Integrable (llr θ μm) θ
    · have hint_θν : Integrable (llr θ ν) θ := (hint_θμm.add hint_log).congr hllr_eq.symm
      have hfin_θν : klDiv θ ν ≠ ⊤ := klDiv_ne_top_iff.mpr ⟨hθ_ac_ν, hint_θν⟩
      have hfin_θμm : klDiv θ μm ≠ ⊤ := klDiv_ne_top_iff.mpr ⟨hθ_ac_μm, hint_θμm⟩
      rw [← ENNReal.ofReal_toReal hfin_θν, ← ENNReal.ofReal_toReal hfin_θμm,
        ← ENNReal.ofReal_toReal hfin_μm_ν,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      congr 1
      rw [toReal_klDiv hθ_ac_ν hint_θν, toReal_klDiv hθ_ac_μm hint_θμm,
        integral_congr_ae hllr_eq, integral_add hint_θμm hint_log, hlint_log]
      ring
    · have hnot_θν : ¬ Integrable (llr θ ν) θ := fun h ↦
        hint_θμm ((h.sub hint_log).congr (by
          filter_upwards [hllr_eq] with x hx
          change llr θ ν x - log (trimDensity hm μ ν x) = llr θ μm x; linarith))
      have htop_θν : klDiv θ ν = ⊤ :=
        Classical.byContradiction fun h ↦ hnot_θν (klDiv_ne_top_iff.mp h).2
      have htop_θμm : klDiv θ μm = ⊤ :=
        Classical.byContradiction fun h ↦ hint_θμm (klDiv_ne_top_iff.mp h).2
      rw [htop_θν, htop_θμm, top_add]
  · have hnot_θμm : ¬ θ ≪ μm := fun h ↦ hθ_ac_ν (h.trans (withDensity_absolutelyContinuous _ _))
    rw [klDiv_of_not_ac hθ_ac_ν, klDiv_of_not_ac hnot_θμm, top_add]

/-- **Information projection optimality** (`RadonArXiv.tex` lines 527–532):
$D(\mu_m \Vert \nu) \le D(\theta \Vert \nu)$ for all finite measures $\theta$ agreeing with
$\mu$ on $m$. -/
theorem klDiv_infoProj_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (μ ν θ : @Measure Ω m₀)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure θ]
    (hfin : klDiv (μ.trim hm) (ν.trim hm) ≠ ⊤) (hθm : θ.trim hm = μ.trim hm) :
    klDiv (infoProjMeasure hm μ ν) ν ≤ klDiv θ ν := by
  rw [klDiv_eq_add_klDiv_infoProj hm μ ν θ hfin hθm]; exact le_add_self

/-- $L^1(\nu)$ convergence of trimmed Radon–Nikodym densities when
$D(\mu|_{m_n} \Vert \nu|_{m_n}) \to D(\mu \Vert \nu) < \infty$ for finite measures. -/
theorem tendsto_lintegral_abs_trimDensity_sub {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ m₀)
    (htend : Tendsto (fun n ↦ klDiv (μ.trim (hm n)) (ν.trim (hm n))) atTop (𝓝 (klDiv μ ν))) :
    Tendsto (fun n ↦ ∫ x, |trimDensity le_rfl μ ν x - trimDensity (hm n) μ ν x| ∂ν)
      atTop (𝓝 0) := by
  have hfin_rfl : klDiv (μ.trim le_rfl) (ν.trim le_rfl) ≠ ⊤ := by simpa using hfin
  have hsq : Tendsto (fun n ↦ (∫ x, |trimDensity le_rfl μ ν x - trimDensity (hm n) μ ν x| ∂ν) ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ by
      simpa using sq_integral_abs_trimDensity_sub_le_mul (hm n) le_rfl hfin_rfl) ?_
    have htoReal : Tendsto (fun n ↦ (klDiv (μ.trim (hm n)) (ν.trim (hm n))).toReal)
        atTop (𝓝 (klDiv μ ν).toReal) :=
      (ENNReal.continuousAt_toReal hfin).tendsto.comp htend
    simpa using ((tendsto_const_nhds (x := (klDiv μ ν).toReal)).sub htoReal).const_mul
      (2 * μ.real Set.univ)
  have hsqrt := (Continuous.tendsto continuous_sqrt 0).comp hsq
  simpa [Function.comp_def, Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)] using hsqrt

/-- **Lemma 13 (`RadonArXiv.tex` lines 555–582), $L^1(\nu)$ Cauchy property**:
for finite measures $\mu, \nu$ with $D(\mu \Vert \nu) < \infty$ and
$D(\mu|_{m_n} \Vert \nu|_{m_n}) \to D(\mu \Vert \nu)$, the trimmed densities form a Cauchy
sequence in $L^1(\nu)$. -/
theorem cauchySeq_trimDensity_L1 {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ m₀)
    (htend : Tendsto (fun n ↦ klDiv (μ.trim (hm n)) (ν.trim (hm n))) atTop (𝓝 (klDiv μ ν))) :
    ∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N,
      ∫ x, |trimDensity (hm p) μ ν x - trimDensity (hm q) μ ν x| ∂ν < ε := by
  have hL1 := tendsto_lintegral_abs_trimDensity_sub μ ν hfin hm htend
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL1 (ε / 2) (half_pos hε)
  refine ⟨N, fun p hp q hq ↦ ?_⟩
  have hp_lt : ∫ x, |trimDensity le_rfl μ ν x - trimDensity (hm p) μ ν x| ∂ν < ε / 2 := by
    have := hN p hp
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
  have hq_lt : ∫ x, |trimDensity le_rfl μ ν x - trimDensity (hm q) μ ν x| ∂ν < ε / 2 := by
    have := hN q hq
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
  have hint_top : Integrable (trimDensity le_rfl μ ν) ν := integrable_trimDensity le_rfl μ ν
  have hint_k : ∀ k, Integrable (trimDensity (hm k) μ ν) ν := fun k ↦
    integrable_trimDensity (hm k) μ ν
  calc ∫ x, |trimDensity (hm p) μ ν x - trimDensity (hm q) μ ν x| ∂ν
      ≤ ∫ x, (|trimDensity le_rfl μ ν x - trimDensity (hm p) μ ν x| +
          |trimDensity le_rfl μ ν x - trimDensity (hm q) μ ν x|) ∂ν :=
        integral_mono ((hint_k p).sub (hint_k q)).abs
          ((hint_top.sub (hint_k p)).abs.add (hint_top.sub (hint_k q)).abs) (fun x ↦ by
            have h1 := abs_sub_le (trimDensity (hm p) μ ν x) (trimDensity le_rfl μ ν x)
              (trimDensity (hm q) μ ν x)
            have h2 := abs_sub_comm (trimDensity (hm p) μ ν x) (trimDensity le_rfl μ ν x); linarith)
    _ = (∫ x, |trimDensity le_rfl μ ν x - trimDensity (hm p) μ ν x| ∂ν) +
          (∫ x, |trimDensity le_rfl μ ν x - trimDensity (hm q) μ ν x| ∂ν) :=
        integral_add (hint_top.sub (hint_k p)).abs (hint_top.sub (hint_k q)).abs
    _ < ε / 2 + ε / 2 := add_lt_add hp_lt hq_lt
    _ = ε := add_halves ε

/-- **Lemma 13 (`RadonArXiv.tex` lines 555–582), $L^1(\nu)$ Radon–Nikodym limit**:
under the hypotheses of `cauchySeq_trimDensity_L1`, the trimmed densities converge in $L^1(\nu)$
to a nonnegative measurable density $\rho$ with $\mu(A) = \int_A \rho \, d\nu$ for all
measurable $A$. -/
theorem exists_L1_tendsto_radonNikodym {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ m₀)
    (htend : Tendsto (fun n ↦ klDiv (μ.trim (hm n)) (ν.trim (hm n))) atTop (𝓝 (klDiv μ ν))) :
    ∃ ρ : Ω → ℝ, Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ν ∧
      Tendsto (fun n ↦ ∫ x, |trimDensity (hm n) μ ν x - ρ x| ∂ν) atTop (𝓝 0) ∧
      ∀ A : Set Ω, MeasurableSet A → μ A = ∫⁻ x in A, ENNReal.ofReal (ρ x) ∂ν := by
  have hac : μ ≪ ν := (klDiv_ne_top_iff.mp hfin).1
  refine ⟨trimDensity le_rfl μ ν,
    by simp only [trimDensity_def]; exact (Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun _ ↦ trimDensity_nonneg le_rfl μ ν _, integrable_trimDensity le_rfl μ ν, ?_, ?_⟩
  · simpa only [abs_sub_comm] using tendsto_lintegral_abs_trimDensity_sub μ ν hfin hm htend
  · intro A hA
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hac, withDensity_apply _ hA]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [Measure.rnDeriv_ne_top μ ν] with x hx _
    simp only [trimDensity_def, trim_eq_self]
    exact (ENNReal.ofReal_toReal hx).symm

end InfoProjectionAndL1Convergence

/-! ### 3. General finite-sublattice information projections (`RadonArXiv.tex` lines 506–532) -/

section SublatticeInfoProjection

private lemma sublattice_sup_mem {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K] (hbot : ⊥ ∈ K) :
    let _ : Fintype K := Fintype.ofFinite K
    Finset.univ.sup (fun x : K ↦ x.1) ∈ K := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  suffices h : ∀ s : Finset K, s.sup (fun x : K ↦ x.1) ∈ K from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact hbot
  | @insert a s _ ih => rw [Finset.sup_insert]; exact K.supClosed a.2 ih

private lemma trim_restrict_eq_of_eq_on_sublattice {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ θ : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K]
    (hbot : ⊥ ∈ K) (hμK : ∀ x ∈ K, μ x.1 ≠ ⊤) (hθK : ∀ x ∈ K, θ x.1 = μ x.1) :
    let _ : Fintype K := Fintype.ofFinite K
    let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
    let hm_K : MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))) ≤ m₀ :=
      MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
    (θ.restrict S_K).trim hm_K = (μ.restrict S_K).trim hm_K := by
  let _ : Fintype K := Fintype.ofFinite K
  let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
  have hS_K_mem := sublattice_sup_mem K hbot
  have hS_K_meas : @MeasurableSet Ω m₀ S_K := (Finset.univ.sup (fun x : K ↦ x.1)).2
  let m_K := MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω)))
  let hm_K : m_K ≤ m₀ := MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  have hθS : θ S_K ≠ ⊤ := by rw [hθK _ hS_K_mem]; exact hμK _ hS_K_mem
  have _ : @IsFiniteMeasure Ω m_K ((θ.restrict S_K).trim hm_K) :=
    ⟨by rw [trim_measurableSet_eq hm_K .univ, Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.mpr hθS⟩
  let C : Set (Set Ω) := Set.range fun x : K ↦ (x.1 : Set Ω)
  have hPi : IsPiSystem C := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    exact ⟨⟨x.1 ⊓ y.1, K.infClosed x.2 y.2⟩, rfl⟩
  refine @ext_of_generate_finite Ω m_K ((θ.restrict S_K).trim hm_K) ((μ.restrict S_K).trim hm_K)
    C rfl hPi _ (fun s hs ↦ ?_) ?_
  · obtain ⟨x, rfl⟩ := hs
    have hx_mK : MeasurableSet[m_K] (x.1 : Set Ω) :=
      MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩
    have hx_sub : (x.1 : Set Ω) ⊆ S_K :=
      Finset.le_sup (f := fun y : K ↦ y.1) (Finset.mem_univ x)
    rw [trim_measurableSet_eq hm_K hx_mK, trim_measurableSet_eq hm_K hx_mK,
      Measure.restrict_apply' hS_K_meas, Measure.restrict_apply' hS_K_meas,
      Set.inter_eq_left.mpr hx_sub, hθK x.1 x.2]
  · rw [trim_measurableSet_eq hm_K .univ, trim_measurableSet_eq hm_K .univ,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ, hθK _ hS_K_mem]

/-- **Sublattice density function** (`RadonArXiv.tex` lines 511–516): on the union
$S_K = \bigvee_{A \in K} A$ equals the trimmed Radon–Nikodym density
`trimDensity hm_K (μ.restrict S_K) (ν.restrict S_K)`, and outside $S_K$ equals `1`. -/
noncomputable def sublatticeDensity {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    [Finite K] (ω : Ω) : ℝ :=
  let _ : Fintype K := Fintype.ofFinite K
  let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
  let hm_K : MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))) ≤ m₀ :=
    MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  @ite ℝ (ω ∈ S_K) (Classical.propDecidable _)
    (trimDensity hm_K (μ.restrict S_K) (ν.restrict S_K) ω) 1

/-- **Sublattice information projection** (`RadonArXiv.tex` lines 517–520):
for any finite sublattice `K` of measurable sets and arbitrary measures `μ, ν`,
$\mu_K(A) = \int_A f_K \, d\nu$. -/
noncomputable def sublatticeInfoProj {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    [Finite K] : @Measure Ω m₀ :=
  ν.withDensity fun ω ↦ ENNReal.ofReal (sublatticeDensity μ ν K ω)

/-- `sublatticeDensity` is nonnegative everywhere. -/
theorem sublatticeDensity_nonneg {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    [Finite K] (ω : Ω) :
    0 ≤ sublatticeDensity μ ν K ω := by
  dsimp only [sublatticeDensity]
  split_ifs
  · exact trimDensity_nonneg _ _ _ _
  · exact zero_le_one

/-- `sublatticeDensity` is measurable with respect to `m₀`. -/
theorem measurable_sublatticeDensity {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    [Finite K] :
    @Measurable Ω ℝ m₀ _ (sublatticeDensity μ ν K) := by
  classical
  let _ : MeasurableSpace Ω := m₀
  let _ : Fintype K := Fintype.ofFinite K
  let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
  have hS_K_meas : MeasurableSet S_K := (Finset.univ.sup (fun x : K ↦ x.1)).2
  let hm_K : MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))) ≤ m₀ :=
    MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  have hfun : sublatticeDensity μ ν K = fun ω ↦
      @ite ℝ (ω ∈ S_K) (Classical.propDecidable _)
        (trimDensity hm_K (μ.restrict S_K) (ν.restrict S_K) ω) 1 := rfl
  rw [hfun]
  convert Measurable.ite hS_K_meas (measurable_trimDensity hm_K (μ.restrict S_K) (ν.restrict S_K))
    measurable_const

/-- `sublatticeDensity` agrees with `trimDensity` on the top set $S_K$. -/
theorem sublatticeDensity_of_mem {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    [Finite K] {ω : Ω} :
    let _ : Fintype K := Fintype.ofFinite K
    let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
    let hm_K : MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))) ≤ m₀ :=
      MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
    ω ∈ S_K → sublatticeDensity μ ν K ω = trimDensity hm_K (μ.restrict S_K) (ν.restrict S_K) ω := by
  classical
  dsimp only
  intro hω
  dsimp only [sublatticeDensity]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hω h

/-- `sublatticeDensity` equals `1` outside $S_K$. -/
theorem sublatticeDensity_of_not_mem {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    [Finite K] {ω : Ω} :
    let _ : Fintype K := Fintype.ofFinite K
    let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
    ω ∉ S_K → sublatticeDensity μ ν K ω = 1 := by
  classical
  dsimp only
  intro hω
  dsimp only [sublatticeDensity]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hω

/-- Evaluation of `sublatticeInfoProj` on a measurable set. -/
theorem sublatticeInfoProj_apply {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    [Finite K] {A : Set Ω} (hA : @MeasurableSet Ω m₀ A) :
    sublatticeInfoProj μ ν K A = ∫⁻ ω in A, ENNReal.ofReal (sublatticeDensity μ ν K ω) ∂ν := by
  exact withDensity_apply _ hA

/-- `sublatticeInfoProj μ ν K` is absolutely continuous with respect to `ν`. -/
theorem sublatticeInfoProj_absolutelyContinuous {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    [Finite K] :
    sublatticeInfoProj μ ν K ≪ ν := by
  exact withDensity_absolutelyContinuous _ _

/-- On the top set $S_K = \bigvee_{A \in K} A$, `sublatticeInfoProj` restricts to
`infoProjMeasure hm_K (μ.restrict S_K) (ν.restrict S_K)`. -/
theorem sublatticeInfoProj_restrict_top {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    [Finite K] :
    let _ : Fintype K := Fintype.ofFinite K
    let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
    let hm_K : MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))) ≤ m₀ :=
      MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
    (sublatticeInfoProj μ ν K).restrict S_K =
      infoProjMeasure hm_K (μ.restrict S_K) (ν.restrict S_K) := by
  let _ : MeasurableSpace Ω := m₀
  let _ : Fintype K := Fintype.ofFinite K
  let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
  have hS_K_meas : MeasurableSet S_K := (Finset.univ.sup (fun x : K ↦ x.1)).2
  let hm_K : MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))) ≤ m₀ :=
    MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  dsimp only
  rw [sublatticeInfoProj, restrict_withDensity hS_K_meas, infoProjMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hS_K_meas] with ω hω
  rw [sublatticeDensity_of_mem μ ν K hω]

/-- Outside $S_K$, `sublatticeInfoProj` agrees with `ν`. -/
theorem sublatticeInfoProj_restrict_compl {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    [Finite K] :
    let _ : Fintype K := Fintype.ofFinite K
    let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
    (sublatticeInfoProj μ ν K).restrict S_Kᶜ = ν.restrict S_Kᶜ := by
  let _ : MeasurableSpace Ω := m₀
  let _ : Fintype K := Fintype.ofFinite K
  let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
  have hS_K_meas : MeasurableSet S_K := (Finset.univ.sup (fun x : K ↦ x.1)).2
  dsimp only
  rw [sublatticeInfoProj, restrict_withDensity hS_K_meas.compl]
  have h_ae : (fun ω ↦ ENNReal.ofReal (sublatticeDensity μ ν K ω)) =ᵐ[ν.restrict S_Kᶜ] 1 := by
    filter_upwards [ae_restrict_mem hS_K_meas.compl] with ω hω
    simp [sublatticeDensity_of_not_mem μ ν K hω]
  rw [withDensity_congr_ae h_ae, withDensity_one]

/-- **Marginal consistency on `K`** (`RadonArXiv.tex` lines 517–530):
if `K` contains `⊥`, `μ` and `ν` are finite on `K`, and `finDistribLatticeKLDiv` on `K` is
finite, then `sublatticeInfoProj μ ν K A = μ A` for every `A ∈ K`. -/
theorem sublatticeInfoProj_apply_mem {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K]
    (hbot : ⊥ ∈ K) (hμK : ∀ x ∈ K, μ x.1 ≠ ⊤) (hνK : ∀ x ∈ K, ν x.1 ≠ ⊤)
    (hfin : let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) ≠ ⊤)
    {A : Set Ω} (hA : @MeasurableSet Ω m₀ A)
    (hAK : (⟨A, hA⟩ : {s : Set Ω // @MeasurableSet Ω m₀ s}) ∈ K) :
    sublatticeInfoProj μ ν K A = μ A := by
  let _ : Fintype K := Fintype.ofFinite K
  let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
  have hS_K_mem := sublattice_sup_mem K hbot
  have hS_K_meas : @MeasurableSet Ω m₀ S_K := (Finset.univ.sup (fun x : K ↦ x.1)).2
  let m_K := MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω)))
  let hm_K : m_K ≤ m₀ := MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  have _ : @IsFiniteMeasure Ω m₀ (μ.restrict S_K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hμK _ hS_K_mem)⟩
  have _ : @IsFiniteMeasure Ω m₀ (ν.restrict S_K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hνK _ hS_K_mem)⟩
  have hfin_kl : klDiv ((μ.restrict S_K).trim hm_K) ((ν.restrict S_K).trim hm_K) ≠ ⊤ := by
    rw [← finDistribLatticeKLDiv_sublattice_eq_klDiv μ ν K hbot hμK hνK]
    exact hfin
  have hA_sub : A ⊆ S_K :=
    Finset.le_sup (f := fun x : K ↦ x.1) (Finset.mem_univ (⟨⟨A, hA⟩, hAK⟩ : K))
  have hA_mK : MeasurableSet[m_K] A :=
    MeasurableSpace.measurableSet_generateFrom ⟨⟨⟨A, hA⟩, hAK⟩, rfl⟩
  calc sublatticeInfoProj μ ν K A
      = (sublatticeInfoProj μ ν K).restrict S_K A := by
        rw [Measure.restrict_apply' hS_K_meas, Set.inter_eq_left.mpr hA_sub]
    _ = infoProjMeasure hm_K (μ.restrict S_K) (ν.restrict S_K) A := by
        rw [sublatticeInfoProj_restrict_top]
    _ = ((infoProjMeasure hm_K (μ.restrict S_K) (ν.restrict S_K)).trim hm_K) A :=
        (trim_measurableSet_eq hm_K hA_mK).symm
    _ = ((μ.restrict S_K).trim hm_K) A := by
        rw [infoProjMeasure_trim_eq hm_K (μ.restrict S_K) (ν.restrict S_K) hfin_kl]
    _ = (μ.restrict S_K) A := trim_measurableSet_eq hm_K hA_mK
    _ = μ A := by rw [Measure.restrict_apply' hS_K_meas, Set.inter_eq_left.mpr hA_sub]

/-- **Divergence of a sublattice information projection** (`RadonArXiv.tex` line 521):
for arbitrary measures `μ, ν` and a finite sublattice `K` containing `⊥` on which `μ, ν` and
the finite-lattice divergence are finite,
`measureLatticeKLDiv (sublatticeInfoProj μ ν K) ν = finDistribLatticeKLDiv (μ|_K) (ν|_K)`. -/
theorem measureLatticeKLDiv_sublatticeInfoProj_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K]
    (hbot : ⊥ ∈ K) (hμK : ∀ x ∈ K, μ x.1 ≠ ⊤) (hνK : ∀ x ∈ K, ν x.1 ≠ ⊤)
    (hfin : let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) ≠ ⊤) :
    let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    @measureLatticeKLDiv Ω m₀ (sublatticeInfoProj μ ν K) ν =
      finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) := by
  let _ : MeasurableSpace Ω := m₀
  let _ : Fintype K := Fintype.ofFinite K
  let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
  have hS_K_mem := sublattice_sup_mem K hbot
  have hS_K_meas : MeasurableSet S_K := (Finset.univ.sup (fun x : K ↦ x.1)).2
  let hm_K : MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))) ≤ m₀ :=
    MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  have _ : IsFiniteMeasure (μ.restrict S_K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hμK _ hS_K_mem)⟩
  have _ : IsFiniteMeasure (ν.restrict S_K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hνK _ hS_K_mem)⟩
  have hfin_kl : klDiv ((μ.restrict S_K).trim hm_K) ((ν.restrict S_K).trim hm_K) ≠ ⊤ := by
    rw [← finDistribLatticeKLDiv_sublattice_eq_klDiv μ ν K hbot hμK hνK]
    exact hfin
  have h_top := sublatticeInfoProj_restrict_top μ ν K
  have h_compl := sublatticeInfoProj_restrict_compl μ ν K
  have _ : IsFiniteMeasure ((sublatticeInfoProj μ ν K).restrict S_K) := by
    dsimp only at h_top; rw [h_top]
    exact isFiniteMeasure_infoProjMeasure hm_K (μ.restrict S_K) (ν.restrict S_K) hfin_kl
  rw [measureLatticeKLDiv_eq_restrict_of_compl_eq _ ν hS_K_meas h_compl,
    measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure]
  dsimp only at h_top; rw [h_top, klDiv_infoProj_eq hm_K _ _ hfin_kl,
    ← finDistribLatticeKLDiv_sublattice_eq_klDiv μ ν K hbot hμK hνK]

/-- **Pythagorean identity for sublattice information projections** (`RadonArXiv.tex`
lines 523–525): for arbitrary measures `μ, ν, θ` with `θ` agreeing with `μ` on `K`,
$D(\theta \Vert \nu) = D(\theta \Vert \mu_K) + D(\mu_K \Vert \nu)$. -/
theorem measureLatticeKLDiv_eq_add_sublatticeInfoProj {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν θ : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K]
    (hbot : ⊥ ∈ K) (hμK : ∀ x ∈ K, μ x.1 ≠ ⊤) (hνK : ∀ x ∈ K, ν x.1 ≠ ⊤)
    (hfin : let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) ≠ ⊤)
    (hθK : ∀ x ∈ K, θ x.1 = μ x.1) :
    @measureLatticeKLDiv Ω m₀ θ ν =
      @measureLatticeKLDiv Ω m₀ θ (sublatticeInfoProj μ ν K) +
        @measureLatticeKLDiv Ω m₀ (sublatticeInfoProj μ ν K) ν := by
  let _ : MeasurableSpace Ω := m₀
  let _ : Fintype K := Fintype.ofFinite K
  let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
  have hS_K_mem := sublattice_sup_mem K hbot
  have hS_K_meas : MeasurableSet S_K := (Finset.univ.sup (fun x : K ↦ x.1)).2
  let hm_K : MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))) ≤ m₀ :=
    MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  have hμS : μ S_K ≠ ⊤ := hμK _ hS_K_mem
  have hνS : ν S_K ≠ ⊤ := hνK _ hS_K_mem
  have hθS : θ S_K ≠ ⊤ := by rw [hθK _ hS_K_mem]; exact hμS
  have _ : IsFiniteMeasure (μ.restrict S_K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hμS⟩
  have _ : IsFiniteMeasure (ν.restrict S_K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hνS⟩
  have _ : IsFiniteMeasure (θ.restrict S_K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hθS⟩
  have hfin_kl : klDiv ((μ.restrict S_K).trim hm_K) ((ν.restrict S_K).trim hm_K) ≠ ⊤ := by
    rw [← finDistribLatticeKLDiv_sublattice_eq_klDiv μ ν K hbot hμK hνK]
    exact hfin
  let μK := sublatticeInfoProj μ ν K
  have h_top : μK.restrict S_K = infoProjMeasure hm_K (μ.restrict S_K) (ν.restrict S_K) :=
    sublatticeInfoProj_restrict_top μ ν K
  have h_compl : μK.restrict S_Kᶜ = ν.restrict S_Kᶜ :=
    sublatticeInfoProj_restrict_compl μ ν K
  have _ : IsFiniteMeasure (μK.restrict S_K) := by
    rw [h_top]
    exact isFiniteMeasure_infoProjMeasure hm_K (μ.restrict S_K) (ν.restrict S_K) hfin_kl
  have hθm : (θ.restrict S_K).trim hm_K = (μ.restrict S_K).trim hm_K :=
    trim_restrict_eq_of_eq_on_sublattice μ θ K hbot hμK hθK
  have h_pyth : measureLatticeKLDiv (θ.restrict S_K) (ν.restrict S_K) =
      measureLatticeKLDiv (θ.restrict S_K) (μK.restrict S_K) +
        measureLatticeKLDiv (μK.restrict S_K) (ν.restrict S_K) := by
    rw [measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure,
      measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure,
      measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure, h_top]
    exact klDiv_eq_add_klDiv_infoProj hm_K (μ.restrict S_K) (ν.restrict S_K) (θ.restrict S_K)
      hfin_kl hθm
  have h_proj : measureLatticeKLDiv μK ν =
      measureLatticeKLDiv (μK.restrict S_K) (ν.restrict S_K) :=
    measureLatticeKLDiv_eq_restrict_of_compl_eq μK ν hS_K_meas h_compl
  rw [measureLatticeKLDiv_restrict_add_compl θ ν hS_K_meas,
    measureLatticeKLDiv_restrict_add_compl θ μK hS_K_meas, h_pyth, h_compl, h_proj]
  ac_rfl

/-- **Sublattice information projection optimality** (`RadonArXiv.tex` lines 527–532):
$D(\mu_K \Vert \nu) \le D(\theta \Vert \nu)$ for all measures $\theta$ agreeing with $\mu$
on `K`. -/
theorem measureLatticeKLDiv_sublatticeInfoProj_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν θ : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K]
    (hbot : ⊥ ∈ K) (hμK : ∀ x ∈ K, μ x.1 ≠ ⊤) (hνK : ∀ x ∈ K, ν x.1 ≠ ⊤)
    (hfin : let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) ≠ ⊤)
    (hθK : ∀ x ∈ K, θ x.1 = μ x.1) :
    @measureLatticeKLDiv Ω m₀ (sublatticeInfoProj μ ν K) ν ≤ @measureLatticeKLDiv Ω m₀ θ ν := by
  rw [measureLatticeKLDiv_eq_add_sublatticeInfoProj μ ν θ K hbot hμK hνK hfin hθK]
  exact le_add_self

end SublatticeInfoProjection

/-! ### 4. $\sigma$-finite `infoProjMeasure` identities and Proposition 12
(`RadonArXiv.tex` lines 533–551) -/

section Proposition12

private lemma sigmaFinite_trim_of_measureLatticeKLDiv_ne_top {Ω : Type*}
    {m₀ m : MeasurableSpace Ω} (hm : m ≤ m₀) (μ ν : @Measure Ω m₀)
    [hν : @SigmaFinite Ω m (ν.trim hm)]
    (hfin : @measureLatticeKLDiv Ω m (μ.trim hm) (ν.trim hm) ≠ ⊤) :
    @SigmaFinite Ω m (μ.trim hm) := by
  let S : ℕ → Set Ω := @spanningSets Ω m (ν.trim hm) hν
  have hS_m : ∀ k, MeasurableSet[m] (S k) := @measurableSet_spanningSets Ω m (ν.trim hm) hν
  have hS_ν : ∀ k, (ν.trim hm) (S k) < ⊤ := @measure_spanningSets_lt_top Ω m (ν.trim hm) hν
  have hS_u : (⋃ k, S k) = Set.univ := @iUnion_spanningSets Ω m (ν.trim hm) hν
  have hS_μ : ∀ k, (μ.trim hm) (S k) < ⊤ := fun k ↦ by
    have htop := @measure_eq_top_iff_of_measureLatticeKLDiv_ne_top Ω m (μ.trim hm) (ν.trim hm)
      hfin (S k) (hS_m k)
    exact lt_top_iff_ne_top.mpr fun h ↦ (hS_ν k).ne (htop.mp h)
  exact ⟨⟨⟨S, fun _ ↦ trivial, hS_μ, hS_u⟩⟩⟩

private lemma infoProjMeasure_restrict_of_sigmaFinite_trim {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ ν : @Measure Ω m₀) [@SigmaFinite Ω m (ν.trim hm)]
    (hfin : @measureLatticeKLDiv Ω m (μ.trim hm) (ν.trim hm) ≠ ⊤)
    {E : Set Ω} (hE_m : MeasurableSet[m] E) (hμE : μ E ≠ ⊤) (hνE : ν E ≠ ⊤) :
    (infoProjMeasure hm μ ν).restrict E = infoProjMeasure hm (μ.restrict E) (ν.restrict E) := by
  have _ : @SigmaFinite Ω m (μ.trim hm) :=
    sigmaFinite_trim_of_measureLatticeKLDiv_ne_top hm μ ν hfin
  have hac_m : μ.trim hm ≪ ν.trim hm :=
    @absolutelyContinuous_of_measureLatticeKLDiv_ne_top Ω m (μ.trim hm) (ν.trim hm) hfin
  rw [infoProjMeasure_def, restrict_withDensity (hm E hE_m), infoProjMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [trimDensity_restrict_ae_eq_of_trim_ac hm μ ν hac_m hE_m hμE hνE] with ω hω
  rw [hω]

/-- **Divergence of a $\sigma$-finite sub-$\sigma$-algebra information projection**:
for arbitrary ambient measures `μ, ν` with `SigmaFinite (ν.trim hm)` and
`measureLatticeKLDiv (μ.trim hm) (ν.trim hm) ≠ ⊤`,
`measureLatticeKLDiv (infoProjMeasure hm μ ν) ν = measureLatticeKLDiv (μ.trim hm) (ν.trim hm)`. -/
theorem measureLatticeKLDiv_infoProj_eq {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ ν : @Measure Ω m₀) [hν : @SigmaFinite Ω m (ν.trim hm)]
    (hfin : @measureLatticeKLDiv Ω m (μ.trim hm) (ν.trim hm) ≠ ⊤) :
    @measureLatticeKLDiv Ω m₀ (infoProjMeasure hm μ ν) ν =
      @measureLatticeKLDiv Ω m (μ.trim hm) (ν.trim hm) := by
  let S : ℕ → Set Ω := @spanningSets Ω m (ν.trim hm) hν
  have hS_m : ∀ k, MeasurableSet[m] (S k) := @measurableSet_spanningSets Ω m (ν.trim hm) hν
  have hS_ν : ∀ k, (ν.trim hm) (S k) < ⊤ := @measure_spanningSets_lt_top Ω m (ν.trim hm) hν
  have hS_u : (⋃ k, S k) = Set.univ := @iUnion_spanningSets Ω m (ν.trim hm) hν
  let E : ℕ → Set Ω := disjointed S
  have hE_m : ∀ k, MeasurableSet[m] (E k) := @MeasurableSet.disjointed Ω m S hS_m
  have hE_meas : ∀ k, @MeasurableSet Ω m₀ (E k) := fun k ↦ hm _ (hE_m k)
  have hE_disj : Pairwise (Disjoint on E) := disjoint_disjointed S
  have hE_union : (⋃ k, E k) = Set.univ := (iUnion_disjointed).trans hS_u
  have hνE : ∀ k, ν (E k) ≠ ⊤ := fun k ↦ by
    have hle : (ν.trim hm) (E k) ≤ (ν.trim hm) (S k) :=
      measure_mono (μ := ν.trim hm) (disjointed_subset S k)
    rw [← trim_measurableSet_eq hm (hE_m k)]
    exact (hle.trans_lt (hS_ν k)).ne
  have hμE : ∀ k, μ (E k) ≠ ⊤ := fun k ↦ by
    have htop := @measure_eq_top_iff_of_measureLatticeKLDiv_ne_top Ω m (μ.trim hm) (ν.trim hm)
      hfin (E k) (hE_m k)
    rw [← trim_measurableSet_eq hm (hE_m k)]
    intro h
    exact hνE k (by rw [← trim_measurableSet_eq hm (hE_m k)]; exact htop.mp h)
  rw [@measureLatticeKLDiv_eq_tsum_restrict Ω m₀ (infoProjMeasure hm μ ν) ν E hE_meas hE_disj
      hE_union,
    @measureLatticeKLDiv_eq_tsum_restrict Ω m (μ.trim hm) (ν.trim hm) E hE_m hE_disj hE_union]
  refine tsum_congr fun k ↦ ?_
  have _ : @IsFiniteMeasure Ω m₀ (μ.restrict (E k)) :=
    ⟨by rw [@Measure.restrict_apply_univ Ω m₀]; exact lt_top_iff_ne_top.mpr (hμE k)⟩
  have _ : @IsFiniteMeasure Ω m₀ (ν.restrict (E k)) :=
    ⟨by rw [@Measure.restrict_apply_univ Ω m₀]; exact lt_top_iff_ne_top.mpr (hνE k)⟩
  have hfin_k : klDiv ((μ.restrict (E k)).trim hm) ((ν.restrict (E k)).trim hm) ≠ ⊤ := by
    have h_le : @measureLatticeKLDiv Ω m ((μ.trim hm).restrict (E k))
        ((ν.trim hm).restrict (E k)) ≤
        @measureLatticeKLDiv Ω m (μ.trim hm) (ν.trim hm) :=
      @measureLatticeKLDiv_restrict_le Ω m (μ.trim hm) (ν.trim hm) (E k) (hE_m k)
    rw [trim_restrict_eq_restrict_trim hm μ (hE_m k),
      trim_restrict_eq_restrict_trim hm ν (hE_m k)]
    have _ : @IsFiniteMeasure Ω m ((μ.trim hm).restrict (E k)) :=
      ⟨by rw [@Measure.restrict_apply_univ Ω m, trim_measurableSet_eq hm (hE_m k)]
          exact lt_top_iff_ne_top.mpr (hμE k)⟩
    have _ : @IsFiniteMeasure Ω m ((ν.trim hm).restrict (E k)) :=
      ⟨by rw [@Measure.restrict_apply_univ Ω m, trim_measurableSet_eq hm (hE_m k)]
          exact lt_top_iff_ne_top.mpr (hνE k)⟩
    rw [← @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω m]
    exact ne_top_of_le_ne_top hfin h_le
  have hres := infoProjMeasure_restrict_of_sigmaFinite_trim hm μ ν hfin (hE_m k) (hμE k) (hνE k)
  have _ : @IsFiniteMeasure Ω m₀ (infoProjMeasure hm (μ.restrict (E k)) (ν.restrict (E k))) :=
    isFiniteMeasure_infoProjMeasure hm (μ.restrict (E k)) (ν.restrict (E k)) hfin_k
  rw [hres, @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω m₀,
    klDiv_infoProj_eq hm (μ.restrict (E k)) (ν.restrict (E k)) hfin_k,
    ← trim_restrict_eq_restrict_trim hm μ (hE_m k),
    ← trim_restrict_eq_restrict_trim hm ν (hE_m k)]
  have _ : @IsFiniteMeasure Ω m ((μ.restrict (E k)).trim hm) := isFiniteMeasure_trim hm
  have _ : @IsFiniteMeasure Ω m ((ν.restrict (E k)).trim hm) := isFiniteMeasure_trim hm
  exact (@measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω m _ _ _ _).symm

/-- **Pythagorean identity for $\sigma$-finite sub-$\sigma$-algebra information projections**:
for arbitrary ambient measures `μ, ν, θ` with `SigmaFinite (ν.trim hm)`,
`measureLatticeKLDiv (μ.trim hm) (ν.trim hm) ≠ ⊤`, and `θ.trim hm = μ.trim hm`,
$D(\theta \Vert \nu) = D(\theta \Vert \mu_m) + D(\mu_m \Vert \nu)$. -/
theorem measureLatticeKLDiv_eq_add_klDiv_infoProj {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ ν θ : @Measure Ω m₀) [hν : @SigmaFinite Ω m (ν.trim hm)]
    (hfin : @measureLatticeKLDiv Ω m (μ.trim hm) (ν.trim hm) ≠ ⊤)
    (hθm : θ.trim hm = μ.trim hm) :
    @measureLatticeKLDiv Ω m₀ θ ν =
      @measureLatticeKLDiv Ω m₀ θ (infoProjMeasure hm μ ν) +
        @measureLatticeKLDiv Ω m₀ (infoProjMeasure hm μ ν) ν := by
  let S : ℕ → Set Ω := @spanningSets Ω m (ν.trim hm) hν
  have hS_m : ∀ k, MeasurableSet[m] (S k) := @measurableSet_spanningSets Ω m (ν.trim hm) hν
  have hS_ν : ∀ k, (ν.trim hm) (S k) < ⊤ := @measure_spanningSets_lt_top Ω m (ν.trim hm) hν
  have hS_u : (⋃ k, S k) = Set.univ := @iUnion_spanningSets Ω m (ν.trim hm) hν
  let E : ℕ → Set Ω := disjointed S
  have hE_m : ∀ k, MeasurableSet[m] (E k) := @MeasurableSet.disjointed Ω m S hS_m
  have hE_meas : ∀ k, @MeasurableSet Ω m₀ (E k) := fun k ↦ hm _ (hE_m k)
  have hE_disj : Pairwise (Disjoint on E) := disjoint_disjointed S
  have hE_union : (⋃ k, E k) = Set.univ := (iUnion_disjointed).trans hS_u
  have hνE : ∀ k, ν (E k) ≠ ⊤ := fun k ↦ by
    have hle : (ν.trim hm) (E k) ≤ (ν.trim hm) (S k) :=
      measure_mono (μ := ν.trim hm) (disjointed_subset S k)
    rw [← trim_measurableSet_eq hm (hE_m k)]
    exact (hle.trans_lt (hS_ν k)).ne
  have hμE : ∀ k, μ (E k) ≠ ⊤ := fun k ↦ by
    have htop := @measure_eq_top_iff_of_measureLatticeKLDiv_ne_top Ω m (μ.trim hm) (ν.trim hm)
      hfin (E k) (hE_m k)
    rw [← trim_measurableSet_eq hm (hE_m k)]
    intro h
    exact hνE k (by rw [← trim_measurableSet_eq hm (hE_m k)]; exact htop.mp h)
  have hθE : ∀ k, θ (E k) ≠ ⊤ := fun k ↦ by
    have h1 := congrArg (fun ρ : @Measure Ω m ↦ ρ (E k)) hθm
    rw [trim_measurableSet_eq hm (hE_m k), trim_measurableSet_eq hm (hE_m k)] at h1
    rw [h1]; exact hμE k
  rw [@measureLatticeKLDiv_eq_tsum_restrict Ω m₀ θ ν E hE_meas hE_disj hE_union,
    @measureLatticeKLDiv_eq_tsum_restrict Ω m₀ θ (infoProjMeasure hm μ ν) E hE_meas hE_disj
      hE_union,
    @measureLatticeKLDiv_eq_tsum_restrict Ω m₀ (infoProjMeasure hm μ ν) ν E hE_meas hE_disj
      hE_union,
    ← tsum_add]
  refine tsum_congr fun k ↦ ?_
  have _ : @IsFiniteMeasure Ω m₀ (μ.restrict (E k)) :=
    ⟨by rw [@Measure.restrict_apply_univ Ω m₀]; exact lt_top_iff_ne_top.mpr (hμE k)⟩
  have _ : @IsFiniteMeasure Ω m₀ (ν.restrict (E k)) :=
    ⟨by rw [@Measure.restrict_apply_univ Ω m₀]; exact lt_top_iff_ne_top.mpr (hνE k)⟩
  have _ : @IsFiniteMeasure Ω m₀ (θ.restrict (E k)) :=
    ⟨by rw [@Measure.restrict_apply_univ Ω m₀]; exact lt_top_iff_ne_top.mpr (hθE k)⟩
  have hfin_k : klDiv ((μ.restrict (E k)).trim hm) ((ν.restrict (E k)).trim hm) ≠ ⊤ := by
    have h_le : @measureLatticeKLDiv Ω m ((μ.trim hm).restrict (E k))
        ((ν.trim hm).restrict (E k)) ≤
        @measureLatticeKLDiv Ω m (μ.trim hm) (ν.trim hm) :=
      @measureLatticeKLDiv_restrict_le Ω m (μ.trim hm) (ν.trim hm) (E k) (hE_m k)
    rw [trim_restrict_eq_restrict_trim hm μ (hE_m k),
      trim_restrict_eq_restrict_trim hm ν (hE_m k)]
    have _ : @IsFiniteMeasure Ω m ((μ.trim hm).restrict (E k)) :=
      ⟨by rw [@Measure.restrict_apply_univ Ω m, trim_measurableSet_eq hm (hE_m k)]
          exact lt_top_iff_ne_top.mpr (hμE k)⟩
    have _ : @IsFiniteMeasure Ω m ((ν.trim hm).restrict (E k)) :=
      ⟨by rw [@Measure.restrict_apply_univ Ω m, trim_measurableSet_eq hm (hE_m k)]
          exact lt_top_iff_ne_top.mpr (hνE k)⟩
    rw [← @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω m]
    exact ne_top_of_le_ne_top hfin h_le
  have hres := infoProjMeasure_restrict_of_sigmaFinite_trim hm μ ν hfin (hE_m k) (hμE k) (hνE k)
  have _ : @IsFiniteMeasure Ω m₀ (infoProjMeasure hm (μ.restrict (E k)) (ν.restrict (E k))) :=
    isFiniteMeasure_infoProjMeasure hm (μ.restrict (E k)) (ν.restrict (E k)) hfin_k
  have hθm_k : (θ.restrict (E k)).trim hm = (μ.restrict (E k)).trim hm := by
    rw [trim_restrict_eq_restrict_trim hm θ (hE_m k),
      trim_restrict_eq_restrict_trim hm μ (hE_m k), hθm]
  rw [hres, @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω m₀,
    @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω m₀,
    @measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure Ω m₀]
  exact klDiv_eq_add_klDiv_infoProj hm (μ.restrict (E k)) (ν.restrict (E k)) (θ.restrict (E k))
    hfin_k hθm_k

private lemma tendsto_apply_of_pythagorean {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    (μn : ℕ → @Measure Ω m₀)
    (hpyth : ∀ n, @measureLatticeKLDiv Ω m₀ μ ν =
      @measureLatticeKLDiv Ω m₀ μ (μn n) + @measureLatticeKLDiv Ω m₀ (μn n) ν)
    (htend : Tendsto (fun n ↦ @measureLatticeKLDiv Ω m₀ (μn n) ν) atTop
      (𝓝 (@measureLatticeKLDiv Ω m₀ μ ν)))
    {A : Set Ω} (hA : @MeasurableSet Ω m₀ A) :
    Tendsto (fun n ↦ μn n A) atTop (𝓝 (μ A)) ∧ (μ A = ⊤ → ∀ᶠ n in atTop, μn n A = ⊤) := by
  have hfin_rem : ∀ n, @measureLatticeKLDiv Ω m₀ μ (μn n) ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top hfin (by rw [hpyth n]; exact le_self_add)
  have hfin_proj : ∀ n, @measureLatticeKLDiv Ω m₀ (μn n) ν ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top hfin (by rw [hpyth n]; exact le_add_self)
  have htoReal_eq : ∀ n, (@measureLatticeKLDiv Ω m₀ μ (μn n)).toReal =
      (@measureLatticeKLDiv Ω m₀ μ ν).toReal - (@measureLatticeKLDiv Ω m₀ (μn n) ν).toReal :=
    fun n ↦ by
      have hsum := congrArg ENNReal.toReal (hpyth n)
      rw [ENNReal.toReal_add (hfin_rem n) (hfin_proj n)] at hsum
      linarith
  have ht_toReal : Tendsto (fun n ↦ (@measureLatticeKLDiv Ω m₀ μ (μn n)).toReal) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n ↦ (@measureLatticeKLDiv Ω m₀ μ ν).toReal -
        (@measureLatticeKLDiv Ω m₀ (μn n) ν).toReal) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (@measureLatticeKLDiv Ω m₀ μ ν).toReal)).sub
        ((ENNReal.continuousAt_toReal hfin).tendsto.comp htend)
    exact ht1.congr fun n ↦ (htoReal_eq n).symm
  have ht_kl : Tendsto (fun n ↦ @measureLatticeKLDiv Ω m₀ μ (μn n)) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal ht_toReal
    rw [ENNReal.ofReal_zero] at h1
    exact h1.congr fun n ↦ ENNReal.ofReal_toReal (hfin_rem n)
  have ht_scalar : Tendsto (fun n ↦ ennrealScalarKLDiv (μ A) (μn n A)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_kl
      (fun _ ↦ zero_le) fun n ↦ @ennrealScalarKLDiv_apply_le_measureLatticeKLDiv Ω m₀ μ (μn n) A hA
  exact tendsto_of_ennrealScalarKLDiv_tendsto_zero ht_scalar

/-- **Proposition 12 (sublattice form, `RadonArXiv.tex` lines 533–551)**:
for arbitrary measures $\mu, \nu$ with $D(\mu \Vert \nu) < \infty$ and finite sublattices $K_n$
containing $\emptyset$ on which $\mu$ and $\nu$ are finite with
$D(\mu|_{K_n} \Vert \nu|_{K_n}) \to D(\mu \Vert \nu)$, the sublattice information projections
$\mu_{K_n}(A)$ converge to $\mu(A)$ for every measurable set $A$, and $\mu_{K_n}(A) = \infty$
eventually whenever $\mu(A) = \infty$. -/
theorem tendsto_sublatticeInfoProj_apply {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    (K : ℕ → Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    (hK : ∀ n, Finite (K n) ∧ ⊥ ∈ K n ∧ (∀ x ∈ K n, μ x.1 ≠ ⊤) ∧ (∀ x ∈ K n, ν x.1 ≠ ⊤))
    (htend : Tendsto (fun n ↦
      let _ : Finite (K n) := (hK n).1
      let _ : OrderBot (K n) := { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1))
      atTop (𝓝 (@measureLatticeKLDiv Ω m₀ μ ν)))
    {A : Set Ω} (hA : @MeasurableSet Ω m₀ A) :
    Tendsto (fun n ↦
      let _ : Finite (K n) := (hK n).1
      sublatticeInfoProj μ ν (K n) A) atTop (𝓝 (μ A)) ∧
      (μ A = ⊤ → ∀ᶠ n in atTop,
        let _ : Finite (K n) := (hK n).1
        sublatticeInfoProj μ ν (K n) A = ⊤) := by
  let μn : ℕ → @Measure Ω m₀ := fun n ↦
    let _ : Finite (K n) := (hK n).1
    sublatticeInfoProj μ ν (K n)
  have hfin_n : ∀ n,
      let _ : Finite (K n) := (hK n).1
      let _ : OrderBot (K n) := { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1) ≠ ⊤ := fun n ↦ by
    have _ : Finite (K n) := (hK n).1
    refine ne_top_of_le_ne_top hfin ?_
    rw [@measureLatticeKLDiv_def Ω m₀]
    exact le_iSup_of_le (K n) (le_iSup_of_le (hK n).1 (le_iSup_of_le (hK n).2.1 le_rfl))
  have heq_n : ∀ n,
      let _ : Finite (K n) := (hK n).1
      let _ : OrderBot (K n) := { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      @measureLatticeKLDiv Ω m₀ (μn n) ν =
        finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1) := fun n ↦ by
    have _ : Finite (K n) := (hK n).1
    exact measureLatticeKLDiv_sublatticeInfoProj_eq μ ν (K n) (hK n).2.1 (hK n).2.2.1
      (hK n).2.2.2 (hfin_n n)
  refine tendsto_apply_of_pythagorean μ ν hfin μn (fun n ↦ ?_) (htend.congr fun n ↦ ?_) hA
  · have _ : Finite (K n) := (hK n).1
    exact measureLatticeKLDiv_eq_add_sublatticeInfoProj μ ν μ (K n) (hK n).2.1 (hK n).2.2.1
      (hK n).2.2.2 (hfin_n n) (fun _ _ ↦ rfl)
  · exact (heq_n n).symm

/-- **Proposition 12 (sub-$\sigma$-algebra form, `RadonArXiv.tex` lines 533–551)**:
for arbitrary measures $\mu, \nu$ with $D(\mu \Vert \nu) < \infty$, sub-$\sigma$-algebras $m_n$ on
which $\nu|_{m_n}$ is $\sigma$-finite, and $D(\mu|_{m_n} \Vert \nu|_{m_n}) \to D(\mu \Vert \nu)$,
the information projections $\mu_{m_n}(A)$ converge to $\mu(A)$ for every measurable set $A$, and
$\mu_{m_n}(A) = \infty$ eventually whenever $\mu(A) = \infty$. -/
theorem tendsto_infoProjMeasure_apply {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ m₀)
    [∀ n, @SigmaFinite Ω (m n) (ν.trim (hm n))]
    (htend : Tendsto
      (fun n ↦ @measureLatticeKLDiv Ω (m n) (μ.trim (hm n)) (ν.trim (hm n)))
      atTop (𝓝 (@measureLatticeKLDiv Ω m₀ μ ν)))
    {A : Set Ω} (hA : @MeasurableSet Ω m₀ A) :
    Tendsto (fun n ↦ infoProjMeasure (hm n) μ ν A) atTop (𝓝 (μ A)) ∧
      (μ A = ⊤ → ∀ᶠ n in atTop, infoProjMeasure (hm n) μ ν A = ⊤) := by
  have hfin_n : ∀ n, @measureLatticeKLDiv Ω (m n) (μ.trim (hm n)) (ν.trim (hm n)) ≠ ⊤ :=
    fun n ↦ ne_top_of_le_ne_top hfin (measureLatticeKLDiv_trim_le_self (hm n) μ ν)
  refine tendsto_apply_of_pythagorean μ ν hfin (fun n ↦ infoProjMeasure (hm n) μ ν)
    (fun n ↦ measureLatticeKLDiv_eq_add_klDiv_infoProj (hm n) μ ν μ (hfin_n n) rfl)
    (htend.congr fun n ↦ (measureLatticeKLDiv_infoProj_eq (hm n) μ ν (hfin_n n)).symm) hA

end Proposition12

end Papers.arxiv_2601_09308
