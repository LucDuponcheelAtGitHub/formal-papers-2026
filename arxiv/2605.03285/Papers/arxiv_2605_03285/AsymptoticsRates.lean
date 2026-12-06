module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.AsymptoticsConvergence

/-!
# Empirical-Process Conditional Variance, $L^2$ Lipschitz, and Neyman-Orthogonality Bounds

Develops product-measure independence factorization, cross-fitted empirical-process conditional
variance bounds, survey-conditioned $L^2$ Lipschitz bounds for `drWeight₁` and `drScore`, and
the second-order Neyman-orthogonality bias bound used in Section 3.4 and Appendix S4 of
*Causal Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.map_prod_eq_of_indep_ident`,
  `Papers.arxiv_2605_03285.memLp_joint_of_indep_dom`,
  `Papers.arxiv_2605_03285.memLp_joint_of_indep_ae_bound`,
  `Papers.arxiv_2605_03285.integral_sq_eq_nested_of_indep`: out-of-fold product-measure
  factorization and joint $L^2$ integrability lemmas under `(SA3)`.
- `Papers.arxiv_2605_03285.variance_fold_empProc_le_of_iid`,
  `Papers.arxiv_2605_03285.cond_variance_fold_empProc_le`: fold-level empirical-process
  conditional variance bounds (`main.tex:1745-1779`).
- `Papers.arxiv_2605_03285.drScoreLipschitzConst`,
  `Papers.arxiv_2605_03285.integral_drWeight₁_sub_sq_le`,
  `Papers.arxiv_2605_03285.integral_drScore_sub_sq_le`: survey-$L^2$ Lipschitz bounds for the
  weighting and doubly robust estimating scores (`main.tex:1766-1769`).
- `Papers.arxiv_2605_03285.abs_popRem_le_quarter_prod`: second-order Neyman-orthogonality
  bias bound (`main.tex:1783-1805`).

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`), Appendix S4
(`main.tex:1745-1805`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

/-! ### Out-of-fold product-measure factorization and joint $L^2$ integrability -/

section ProductIntegrationHelpers
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Joint law of independent out-of-fold nuisance and identically distributed observation is the
product of the marginal laws. -/
theorem map_prod_eq_of_indep_ident {Θ 𝒲 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    {P : Measure Ω} [IsProbabilityMeasure P] {θHat : Ω → Θ} {W_i W_0 : Ω → 𝒲}
    (hθ : Measurable θHat) (hWi : Measurable W_i)
    (hind : IndepFun θHat W_i P) (hid : IdentDistrib W_i W_0 P P) :
    P.map (fun ω ↦ (θHat ω, W_i ω)) = (P.map θHat).prod (P.map W_0) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hθ.aemeasurable hWi.aemeasurable |>.mp hind,
    hid.map_eq]

/-- Joint `L²` integrability of `Δ (θHat ω) (W_i ω)` from an integrable uniform envelope
`G_dom` under independence and identical distribution. -/
theorem memLp_joint_of_indep_dom {Θ 𝒲 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    {P : Measure Ω} [IsProbabilityMeasure P] {θHat : Ω → Θ} {W_i W_0 : Ω → 𝒲}
    (hθ : Measurable θHat) (hWi : Measurable W_i) (hW0 : Measurable W_0)
    (hind : IndepFun θHat W_i P) (hid : IdentDistrib W_i W_0 P P)
    {Δ : Θ → 𝒲 → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    {G_dom : Ω → ℝ} (hG : Integrable G_dom P)
    (hdom : ∀ ω, ∀ᵐ ω' ∂P, Δ (θHat ω) (W_0 ω') ^ 2 ≤ G_dom ω') :
    MemLp (fun ω ↦ Δ (θHat ω) (W_i ω)) 2 P := by
  have hmap := map_prod_eq_of_indep_ident hθ hWi hind hid
  have : IsProbabilityMeasure (P.map θHat) :=
    ⟨by rw [Measure.map_apply hθ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map W_0) :=
    ⟨by rw [Measure.map_apply hW0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hω_int : ∀ ω, Integrable (fun ω' ↦ Δ (θHat ω) (W_0 ω') ^ 2) P := fun ω ↦
    hG.mono' ((hΔ.comp (measurable_const.prodMk hW0)).pow_const 2).aestronglyMeasurable
      ((hdom ω).mono fun ω' hω' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω')
  have hθ_int : ∀ ω, Integrable (fun w ↦ Δ (θHat ω) w ^ 2) (P.map W_0) := fun ω ↦
    (integrable_map_measure ((hΔ.comp
      (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
      hW0.aemeasurable).mpr (hω_int ω)
  have hlint_m : Measurable (fun θ ↦ ∫⁻ w, ‖Δ θ w ^ 2‖ₑ ∂(P.map W_0)) :=
    (hΔ.pow_const 2).eNorm.lintegral_prod_right'
  have hae_θ : ∀ᵐ θ ∂(P.map θHat), Integrable (fun w ↦ Δ θ w ^ 2) (P.map W_0) := by
    have hset : MeasurableSet {θ | ∫⁻ w, ‖Δ θ w ^ 2‖ₑ ∂(P.map W_0) = ⊤} :=
      hlint_m (measurableSet_singleton ⊤)
    have hpre : θHat ⁻¹' {θ | ∫⁻ w, ‖Δ θ w ^ 2‖ₑ ∂(P.map W_0) = ⊤} = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact (hθ_int ω).2.ne
    have h0 : (P.map θHat) {θ | ¬(∫⁻ w, ‖Δ θ w ^ 2‖ₑ ∂(P.map W_0) < ⊤)} = 0 := by
      simp only [not_lt, top_le_iff]
      rw [Measure.map_apply hθ hset, hpre, measure_empty]
    filter_upwards [ae_iff.mpr h0] with θ hθ_lt
    exact ⟨((hΔ.comp (measurable_const.prodMk measurable_id)).pow_const
      2).aestronglyMeasurable, hθ_lt⟩
  have hinner : ∀ θ, ∫ w, Δ θ w ^ 2 ∂(P.map W_0) = ∫ ω', Δ θ (W_0 ω') ^ 2 ∂P := fun θ ↦
    integral_map hW0.aemeasurable
      ((hΔ.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
  have hinner_fn : (fun θ ↦ ∫ w, Δ θ w ^ 2 ∂(P.map W_0)) =
      fun θ ↦ ∫ ω', Δ θ (W_0 ω') ^ 2 ∂P := funext hinner
  have hprod : Integrable (fun p : Θ × 𝒲 ↦ Δ p.1 p.2 ^ 2) ((P.map θHat).prod (P.map W_0)) := by
    rw [show (fun p : Θ × 𝒲 ↦ Δ p.1 p.2 ^ 2) = fun p ↦ Function.uncurry Δ p ^ 2 from rfl,
      integrable_prod_iff (hΔ.pow_const 2).aestronglyMeasurable]
    refine ⟨hae_θ, ?_⟩
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (_ : ℝ))]
    rw [hinner_fn]
    have hint_m : Measurable (fun θ ↦ ∫ ω', Δ θ (W_0 ω') ^ 2 ∂P) :=
      ((hΔ.comp (measurable_fst.prodMk (hW0.comp measurable_snd))).pow_const
        2).stronglyMeasurable.integral_prod_right'.measurable
    refine (integrable_map_measure hint_m.aestronglyMeasurable hθ.aemeasurable).mpr
      ((integrable_const (∫ ω', G_dom ω' ∂P)).mono' (hint_m.comp hθ).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_))
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact integral_mono_ae (hω_int ω) hG (hdom ω)
  rw [show (fun ω ↦ Δ (θHat ω) (W_i ω)) = Function.uncurry Δ ∘ fun ω ↦ (θHat ω, W_i ω) from rfl,
    ← memLp_map_measure_iff hΔ.aestronglyMeasurable (hθ.prodMk hWi).aemeasurable, hmap]
  exact (memLp_two_iff_integrable_sq hΔ.aestronglyMeasurable).mpr hprod

/-- Joint `L²` integrability of `Δ (θHat ω) (W_i ω)` from a uniform `W_0`-a.e. bound `B`. -/
theorem memLp_joint_of_indep_ae_bound {Θ 𝒲 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    {P : Measure Ω} [IsProbabilityMeasure P] {θHat : Ω → Θ} {W_i W_0 : Ω → 𝒲}
    (hθ : Measurable θHat) (hWi : Measurable W_i) (hW0 : Measurable W_0)
    (hind : IndepFun θHat W_i P) (hid : IdentDistrib W_i W_0 P P)
    {Δ : Θ → 𝒲 → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ ω, ∀ᵐ ω' ∂P, |Δ (θHat ω) (W_0 ω')| ≤ B) :
    MemLp (fun ω ↦ Δ (θHat ω) (W_i ω)) 2 P := by
  let Δ' : Θ → 𝒲 → ℝ := fun θ w ↦ max (-B) (min B (Δ θ w))
  have hΔ'_meas : Measurable (Function.uncurry Δ') := measurable_const.max (measurable_const.min hΔ)
  have hΔ'_bd : ∀ θ w, |Δ' θ w| ≤ B := fun θ w ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have h2' := memLp_joint_of_indep_dom hθ hWi hW0 hind hid hΔ'_meas
    (integrable_const (B ^ 2))
    (fun ω ↦ Eventually.of_forall fun ω' ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ'_bd _ _) 2)
  have hae_pair : ∀ᵐ ω ∂P, Δ' (θHat ω) (W_i ω) = Δ (θHat ω) (W_i ω) := by
    let S_ne : Set (Θ × 𝒲) := {p | Δ' p.1 p.2 ≠ Δ p.1 p.2}
    have hS_ne : MeasurableSet S_ne := (measurableSet_eq_fun hΔ'_meas hΔ).compl
    rw [ae_iff]
    have h0 : ∀ ω, (P.map W_0) (Prod.mk (θHat ω) ⁻¹' S_ne) = 0 := fun ω ↦ by
      rw [Measure.map_apply hW0 (hS_ne.preimage measurable_prodMk_left)]
      refine measure_mono_null (fun ω' hω' ↦ ?_) (ae_iff.mp (hbdd ω))
      simp only [S_ne, Set.mem_preimage, Set.mem_ofPred_eq, ne_eq] at hω'
      simp only [Set.mem_ofPred_eq, not_le]
      by_contra! hle
      have hle' := abs_le.mp hle
      exact hω' (by simp [Δ', min_eq_right hle'.2, max_eq_right hle'.1])
    calc P {ω | Δ' (θHat ω) (W_i ω) ≠ Δ (θHat ω) (W_i ω)}
        = (P.map (fun ω ↦ (θHat ω, W_i ω))) S_ne := (Measure.map_apply (hθ.prodMk hWi) hS_ne).symm
      _ = ((P.map θHat).prod (P.map W_0)) S_ne := by rw [map_prod_eq_of_indep_ident hθ hWi hind hid]
      _ = ∫⁻ θ, (P.map W_0) (Prod.mk θ ⁻¹' S_ne) ∂(P.map θHat) := Measure.prod_apply hS_ne
      _ = ∫⁻ ω, (P.map W_0) (Prod.mk (θHat ω) ⁻¹' S_ne) ∂P :=
            lintegral_map (measurable_measure_prodMk_left hS_ne) hθ
      _ = ∫⁻ _ : Ω, 0 ∂P := lintegral_congr h0
      _ = 0 := lintegral_zero
  exact h2'.ae_eq hae_pair

/-- Joint `L²` integrability of `Δ (θHat ω) (W_i ω)` from uniform $W_0$-second-moment
boundedness `∫ ω', Δ (θHat ω) (W_0 ω') ^ 2 ∂P ≤ B`. -/
theorem memLp_joint_of_indep_uniform_integral_sq {Θ 𝒲 : Type*}
    [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    {P : Measure Ω} [IsProbabilityMeasure P] {θHat : Ω → Θ} {W_i W_0 : Ω → 𝒲}
    (hθ : Measurable θHat) (hWi : Measurable W_i) (hW0 : Measurable W_0)
    (hind : IndepFun θHat W_i P) (hid : IdentDistrib W_i W_0 P P)
    {Δ : Θ → 𝒲 → ℝ} (hΔ : Measurable (Function.uncurry Δ)) {B : ℝ}
    (hint : ∀ ω, Integrable (fun ω' ↦ Δ (θHat ω) (W_0 ω') ^ 2) P)
    (hbdd : ∀ ω, ∫ ω', Δ (θHat ω) (W_0 ω') ^ 2 ∂P ≤ B) :
    MemLp (fun ω ↦ Δ (θHat ω) (W_i ω)) 2 P := by
  have hcomp_m : Measurable (fun ω ↦ Δ (θHat ω) (W_i ω)) := hΔ.comp (hθ.prodMk hWi)
  refine (memLp_two_iff_integrable_sq hcomp_m.aestronglyMeasurable).mpr
    ⟨(hcomp_m.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hΔ_sq_m : Measurable (fun p : Θ × 𝒲 ↦ ENNReal.ofReal (Δ p.1 p.2 ^ 2)) :=
    (hΔ.pow_const 2).ennreal_ofReal
  have hmap := map_prod_eq_of_indep_ident hθ hWi hind hid
  have : IsProbabilityMeasure (P.map W_0) :=
    ⟨by rw [Measure.map_apply hW0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlin : ∫⁻ ω, ENNReal.ofReal (Δ (θHat ω) (W_i ω) ^ 2) ∂P =
      ∫⁻ ω, (∫⁻ ω', ENNReal.ofReal (Δ (θHat ω) (W_0 ω') ^ 2) ∂P) ∂P := by
    calc ∫⁻ ω, ENNReal.ofReal (Δ (θHat ω) (W_i ω) ^ 2) ∂P
        = ∫⁻ p, ENNReal.ofReal (Δ p.1 p.2 ^ 2) ∂(P.map (fun ω ↦ (θHat ω, W_i ω))) :=
            (lintegral_map hΔ_sq_m (hθ.prodMk hWi)).symm
      _ = ∫⁻ p, ENNReal.ofReal (Δ p.1 p.2 ^ 2) ∂((P.map θHat).prod (P.map W_0)) := by rw [hmap]
      _ = ∫⁻ θ, (∫⁻ w, ENNReal.ofReal (Δ θ w ^ 2) ∂(P.map W_0)) ∂(P.map θHat) :=
            lintegral_prod _ hΔ_sq_m.aemeasurable
      _ = ∫⁻ ω, (∫⁻ w, ENNReal.ofReal (Δ (θHat ω) w ^ 2) ∂(P.map W_0)) ∂P :=
            lintegral_map hΔ_sq_m.lintegral_prod_right' hθ
      _ = ∫⁻ ω, (∫⁻ ω', ENNReal.ofReal (Δ (θHat ω) (W_0 ω') ^ 2) ∂P) ∂P := by
            refine lintegral_congr fun ω ↦ lintegral_map ?_ hW0
            exact hΔ_sq_m.comp (measurable_const.prodMk measurable_id)
  have hpt : ∀ ω, ∫⁻ ω', ENNReal.ofReal (Δ (θHat ω) (W_0 ω') ^ 2) ∂P ≤ ENNReal.ofReal B := by
    intro ω
    rw [← ofReal_integral_eq_lintegral_ofReal (hint ω) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbdd ω)
  rw [hlin]
  calc ∫⁻ ω, (∫⁻ ω', ENNReal.ofReal (Δ (θHat ω) (W_0 ω') ^ 2) ∂P) ∂P
      ≤ ∫⁻ _ : Ω, ENNReal.ofReal B ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal B := by simp [measure_univ]
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Fubini factorization of the squared second moment `E[Δ(θHat, W_i)^2]` under independence. -/
theorem integral_sq_eq_nested_of_indep {Θ 𝒲 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    {P : Measure Ω} [IsProbabilityMeasure P] {θHat : Ω → Θ} {W_i W_0 : Ω → 𝒲}
    (hθ : Measurable θHat) (hWi : Measurable W_i) (hW0 : Measurable W_0)
    (hind : IndepFun θHat W_i P) (hid : IdentDistrib W_i W_0 P P)
    {Δ : Θ → 𝒲 → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    (hjoint : MemLp (fun ω ↦ Δ (θHat ω) (W_i ω)) 2 P) :
    ∫ ω, Δ (θHat ω) (W_i ω) ^ 2 ∂P = ∫ ω, (∫ ω', Δ (θHat ω) (W_0 ω') ^ 2 ∂P) ∂P := by
  have hmap := map_prod_eq_of_indep_ident hθ hWi hind hid
  have hG_int : Integrable (fun p : Θ × 𝒲 ↦ Δ p.1 p.2 ^ 2) ((P.map θHat).prod (P.map W_0)) := by
    rw [← hmap]; exact (integrable_map_measure (hΔ.pow_const 2).aestronglyMeasurable
      (hθ.prodMk hWi).aemeasurable).mpr hjoint.integrable_sq
  have hinner : ∀ θ, ∫ w, Δ θ w ^ 2 ∂(P.map W_0) = ∫ ω', Δ θ (W_0 ω') ^ 2 ∂P := fun θ ↦
    integral_map hW0.aemeasurable
      ((hΔ.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
  have hint_m : Measurable (fun θ ↦ ∫ ω', Δ θ (W_0 ω') ^ 2 ∂P) :=
    ((hΔ.comp (measurable_fst.prodMk (hW0.comp measurable_snd))).pow_const
      2).stronglyMeasurable.integral_prod_right'.measurable
  calc ∫ ω, Δ (θHat ω) (W_i ω) ^ 2 ∂P
      = ∫ p, Δ p.1 p.2 ^ 2 ∂(P.map (fun ω ↦ (θHat ω, W_i ω))) :=
          (integral_map (hθ.prodMk hWi).aemeasurable (hΔ.pow_const 2).aestronglyMeasurable).symm
    _ = ∫ θ, (∫ w, Δ θ w ^ 2 ∂(P.map W_0)) ∂(P.map θHat) := by rw [hmap, integral_prod _ hG_int]
    _ = ∫ ω, (∫ ω', Δ (θHat ω) (W_0 ω') ^ 2 ∂P) ∂P := by
          simp_rw [hinner]; exact integral_map hθ.aemeasurable hint_m.aestronglyMeasurable

end ProductIntegrationHelpers

/-! ### Cross-fitted empirical process conditional variance bound (`main.tex:1745-1779`) -/

section EmpiricalProcessAndLipschitz
variable {Ω Θ 𝒲 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace Θ] [MeasurableSpace 𝒲] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- For a fixed nuisance parameter $\theta$ and i.i.d. observations $\{W_i\}_{i \in s}$, the
mean-square of the centered empirical sum is bounded by
$|s| \cdot \mathbb{E}[\Delta(\theta, W_{i_0})^2]$. -/
theorem variance_fold_empProc_le_of_iid {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ι → Ω → 𝒲} (hindep : iIndepFun W P) (i₀ : ι)
    (hident : ∀ i, IdentDistrib (W i) (W i₀) P P)
    {Δ : 𝒲 → ℝ} (hΔ_meas : Measurable Δ) (hΔ_2 : MemLp (fun ω ↦ Δ (W i₀ ω)) 2 P)
    (s : Finset ι) :
    ∫ ω, (∑ i ∈ s, (Δ (W i ω) - ∫ ω', Δ (W i₀ ω') ∂P)) ^ 2 ∂P ≤
      (s.card : ℝ) * ∫ ω, (Δ (W i₀ ω)) ^ 2 ∂P := by
  let ξ : ι → Ω → ℝ := fun i ω ↦ Δ (W i ω) - ∫ ω', Δ (W i₀ ω') ∂P
  have hξ_2 : ∀ i, MemLp (ξ i) 2 P := fun i ↦
    (((hident i).comp hΔ_meas).memLp_iff.mpr hΔ_2).sub (memLp_const _)
  have hξ_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0 := fun i ↦ by
    have hid_i : IdentDistrib (fun ω ↦ Δ (W i ω)) (fun ω ↦ Δ (W i₀ ω)) P P :=
      (hident i).comp hΔ_meas
    dsimp [ξ]; rw [integral_sub (hid_i.integrable_iff.mpr (hΔ_2.integrable one_le_two))
      (integrable_const _), integral_const, probReal_univ, one_smul, hid_i.integral_eq, sub_self]
  have hξ_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) ξ) := fun i j hij ↦
    (hindep.indepFun hij).comp (hΔ_meas.sub measurable_const) (hΔ_meas.sub measurable_const)
  have hvar_sum := IndepFun.variance_sum (s := s) (fun i _ ↦ hξ_2 i) (hξ_indep.set_pairwise _)
  have hsum_mean : ∫ ω, (∑ i ∈ s, ξ i) ω ∂P = 0 := by
    clear hvar_sum; rw [Finset.sum_fn]; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
        simp only [Finset.sum_insert ha]
        have hadd := integral_add ((hξ_2 a).integrable one_le_two)
          ((memLp_finsetSum' s' (fun i _ ↦ hξ_2 i)).integrable one_le_two)
        rw [Finset.sum_fn] at hadd; rw [hadd, hξ_mean a, ih, add_zero]
  have hvar_each : ∀ i ∈ s, Var[ξ i; P] ≤ ∫ ω, (Δ (W i₀ ω)) ^ 2 ∂P := fun i _ ↦ by
    have hid_i : IdentDistrib (fun ω ↦ Δ (W i ω)) (fun ω ↦ Δ (W i₀ ω)) P P :=
      (hident i).comp hΔ_meas
    have hv := variance_le_expectation_sq (X := fun ω ↦ Δ (W i ω))
      hid_i.aemeasurable_fst.aestronglyMeasurable
    rw [variance_sub_const hid_i.aemeasurable_fst.aestronglyMeasurable _]
    refine hv.trans ?_
    simpa [Pi.pow_apply] using
      (hid_i.comp (u := fun x : ℝ ↦ x ^ 2) (by fun_prop)).integral_eq.le
  calc ∫ ω, (∑ i ∈ s, ξ i ω) ^ 2 ∂P
      = ∫ ω, ((∑ i ∈ s, ξ i) ω) ^ 2 ∂P := by simp
    _ = Var[∑ i ∈ s, ξ i; P] :=
          (variance_of_integral_eq_zero (memLp_finsetSum' s (fun i _ ↦ hξ_2 i)).aemeasurable
            hsum_mean).symm
    _ = ∑ i ∈ s, Var[ξ i; P] := hvar_sum
    _ ≤ ∑ _ ∈ s, ∫ ω, (Δ (W i₀ ω)) ^ 2 ∂P := Finset.sum_le_sum hvar_each
    _ = (s.card : ℝ) * ∫ ω, (Δ (W i₀ ω)) ^ 2 ∂P := by simp

/-- **Cross-fitted empirical process variance bound (`main.tex:1749-1763`)**: under `(SA3)`, for
fold $k$ with indices $I_k = \{i : \mathrm{fold}(i) = k\}$ and out-of-fold estimator
$\widehat{\theta}^{(-k)}$ independent of $\{W_i : i \in I_k\}$,
$$\mathbb{E}\left[\left(|I_k|^{-1} \sum_{i \in I_k} \big(\Delta(\widehat{\theta}^{(-k)}, W_i) -
\mu_\Delta(\widehat{\theta}^{(-k)})\big)\right)^2\right]
\le |I_k|^{-1} \mathbb{E}\big[\Delta(\widehat{\theta}^{(-k)}, W_0)^2\big].$$ -/
theorem cond_variance_fold_empProc_le {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} (hW_meas : ∀ m, Measurable (W m))
    (hindep : iIndepFun W P) (hident : ∀ m, IdentDistrib (W m) (W 0) P P)
    {n K : ℕ} (fold : Fin n → Fin K) (k : Fin K)
    {θHat : Ω → Θ} (hθ_meas : Measurable θHat)
    (hSA3 : IndepFun θHat (fun ω (i : {i : Fin n // fold i = k}) ↦ W i.1.1 ω) P)
    {Δ : Θ → 𝒲 → ℝ} (hΔ_meas : Measurable (Function.uncurry Δ))
    (hΔ_joint_2 : ∀ i : {i : Fin n // fold i = k},
      MemLp (fun ω ↦ Δ (θHat ω) (W i.1.1 ω)) 2 P) :
    ∫ ω, (((Finset.univ.filter fun i : Fin n ↦ fold i = k).card : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ fold i = k),
          (Δ (θHat ω) (W i.1 ω) - ∫ ω', Δ (θHat ω) (W 0 ω') ∂P)) ^ 2 ∂P ≤
      ((Finset.univ.filter fun i : Fin n ↦ fold i = k).card : ℝ)⁻¹ *
        ∫ θ, (∫ w, (Δ θ w) ^ 2 ∂(P.map (W 0))) ∂(P.map θHat) := by
  let Ik := Finset.univ.filter (fun i : Fin n ↦ fold i = k)
  by_cases hIk : Ik = ∅
  · simp [Ik, hIk]
  · obtain ⟨i₀_val, hi₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hIk
    let i₀ : Ik := ⟨i₀_val, hi₀_mem⟩
    let i₀' : {i : Fin n // fold i = k} := ⟨i₀_val, (Finset.mem_filter.mp hi₀_mem).2⟩
    have hcard_pos : (0 : ℝ) < Ik.card :=
      Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIk).card_pos
    let ν : Measure 𝒲 := P.map (W 0); let μΘ : Measure Θ := P.map θHat
    have : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply (hW_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure μΘ :=
      ⟨by rw [Measure.map_apply hθ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let μΔ : Θ → ℝ := fun θ ↦ ∫ w, Δ θ w ∂ν
    have hμΔ_eq : ∀ θ, μΔ θ = ∫ ω', Δ θ (W 0 ω') ∂P := fun θ ↦
      integral_map (hW_meas 0).aemeasurable
        (hΔ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hμΔ_meas : Measurable μΔ := (hΔ_meas.stronglyMeasurable.integral_prod_right').measurable
    let F : Θ × (Ik → 𝒲) → ℝ := fun p ↦
      ((Ik.card : ℝ)⁻¹ * ∑ i : Ik, (Δ p.1 (p.2 i) - μΔ p.1)) ^ 2
    have hF_meas : Measurable F := (measurable_const.mul (Finset.measurable_sum Finset.univ
      fun i _ ↦ (hΔ_meas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp
        measurable_snd))).sub (hμΔ_meas.comp measurable_fst))).pow_const 2
    have hW_Ik_meas : Measurable (fun ω (i : Ik) ↦ W i.1.1 ω) :=
      Measurable.of_eval fun i ↦ hW_meas i.1.1
    have hSA3_Ik : IndepFun θHat (fun ω (i : Ik) ↦ W i.1.1 ω) P := by
      let e : Ik ≃ {i : Fin n // fold i = k} :=
        Equiv.subtypeEquivRight fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))
      exact hSA3.comp measurable_id (Measurable.of_eval fun i : Ik ↦ measurable_pi_apply (e i))
    have hmap_Ik : P.map (fun ω ↦ (θHat ω, fun i : Ik ↦ W i.1.1 ω)) =
        μΘ.prod (Measure.pi (fun _ : Ik ↦ ν)) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hθ_meas.aemeasurable hW_Ik_meas.aemeasurable
        |>.mp hSA3_Ik]; congr 1
      have hind_sub : iIndepFun (fun i : Ik ↦ W i.1.1) P :=
        hindep.precomp (g := fun i : Ik ↦ i.1.1) (fun a b h ↦ Subtype.ext (Fin.ext h))
      rw [hind_sub.map_fun_eq_pi_map (fun i : Ik ↦ (hW_meas i.1.1).aemeasurable)]
      congr 1; funext i; exact (hident i.1.1).map_eq
    let G : Θ × 𝒲 → ℝ := fun p ↦ (Δ p.1 p.2) ^ 2
    have hmap_Wi0 : P.map (fun ω ↦ (θHat ω, W i₀'.1.1 ω)) = μΘ.prod ν := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hθ_meas.aemeasurable
        (hW_meas i₀'.1.1).aemeasurable |>.mp (hSA3.comp measurable_id (measurable_pi_apply i₀'))]
      congr 1; exact (hident i₀'.1.1).map_eq
    have hG_int_prod : Integrable G (μΘ.prod ν) := by
      rw [← hmap_Wi0]; exact (integrable_map_measure (hΔ_meas.pow_const 2).aestronglyMeasurable
        (hθ_meas.prodMk (hW_meas i₀'.1.1)).aemeasurable).mpr (hΔ_joint_2 i₀').integrable_sq
    have hae_θ : ∀ᵐ θ ∂μΘ, MemLp (Δ θ) 2 ν := by
      have hprod_ae := ((integrable_prod_iff
        (hΔ_meas.pow_const 2).aestronglyMeasurable).mp hG_int_prod).1
      filter_upwards [hprod_ae] with θ hθ_int
      exact (memLp_two_iff_integrable_sq
        (hΔ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hθ_int
    have hF_int_prod : Integrable F (μΘ.prod (Measure.pi (fun _ : Ik ↦ ν))) := by
      have hae_p : ∀ᵐ p ∂(μΘ.prod (Measure.pi (fun _ : Ik ↦ ν))), MemLp (Δ p.1) 2 ν :=
        (MeasureTheory.measurePreserving_fst (μ := μΘ)
          (ν := Measure.pi (fun _ : Ik ↦ ν))).quasiMeasurePreserving.ae hae_θ
      have hμΔ_int : Integrable (fun p : Θ × (Ik → 𝒲) ↦ μΔ p.1 ^ 2)
          (μΘ.prod (Measure.pi (fun _ : Ik ↦ ν))) := by
        refine (hG_int_prod.integral_prod_left.comp_fst
          (ν := Measure.pi (fun _ : Ik ↦ ν))).mono'
          ((hμΔ_meas.pow_const 2).comp measurable_fst).aestronglyMeasurable
          (hae_p.mono fun p hΔθ_0 ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hnonneg := variance_nonneg (Δ p.1) ν
        rw [variance_eq_sub hΔθ_0] at hnonneg; dsimp [μΔ, G]; simp only [Pi.pow_apply] at hnonneg
        linarith
      have hterm_int : ∀ i : Ik, Integrable (fun p : Θ × (Ik → 𝒲) ↦ Δ p.1 (p.2 i) ^ 2)
          (μΘ.prod (Measure.pi (fun _ : Ik ↦ ν))) := fun i ↦
        ((MeasurePreserving.id μΘ).prod
          (measurePreserving_eval (fun _ : Ik ↦ ν) i)).integrable_comp_of_integrable hG_int_prod
      have hsum_fin_int : ∀ s' : Finset Ik,
          Integrable (fun p : Θ × (Ik → 𝒲) ↦ ∑ i ∈ s', (Δ p.1 (p.2 i) ^ 2 + μΔ p.1 ^ 2))
            (μΘ.prod (Measure.pi (fun _ : Ik ↦ ν))) := fun s' ↦
        integrable_finsetSum s' fun i _ ↦ (hterm_int i).add hμΔ_int
      refine (((hsum_fin_int Finset.univ).const_mul (Ik.card : ℝ)⁻¹).const_mul 2).mono'
        hF_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsq1 : (∑ i : Ik, (Δ p.1 (p.2 i) - μΔ p.1)) ^ 2 ≤
          (Ik.card : ℝ) * ∑ i : Ik, (Δ p.1 (p.2 i) - μΔ p.1) ^ 2 := by
        simpa only [Finset.card_univ, Fintype.card_coe] using
          abs_sum_finset_sq_le_card_mul_sum_sq Finset.univ (fun i : Ik ↦ Δ p.1 (p.2 i) - μΔ p.1)
      have hsq2 : ∑ i : Ik, (Δ p.1 (p.2 i) - μΔ p.1) ^ 2 ≤
          2 * ∑ i : Ik, (Δ p.1 (p.2 i) ^ 2 + μΔ p.1 ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
          nlinarith [sq_nonneg (Δ p.1 (p.2 i) + μΔ p.1)]
      dsimp [F]
      calc ((Ik.card : ℝ)⁻¹ * ∑ i : Ik, (Δ p.1 (p.2 i) - μΔ p.1)) ^ 2
          = ((Ik.card : ℝ)⁻¹) ^ 2 * (∑ i : Ik, (Δ p.1 (p.2 i) - μΔ p.1)) ^ 2 := by ring
        _ ≤ ((Ik.card : ℝ)⁻¹) ^ 2 *
              ((Ik.card : ℝ) * (2 * ∑ i : Ik, (Δ p.1 (p.2 i) ^ 2 + μΔ p.1 ^ 2))) :=
            mul_le_mul_of_nonneg_left (hsq1.trans (mul_le_mul_of_nonneg_left hsq2 (by positivity)))
              (sq_nonneg _)
        _ = 2 * ((Ik.card : ℝ)⁻¹ * ∑ i : Ik, (Δ p.1 (p.2 i) ^ 2 + μΔ p.1 ^ 2)) := by
            field_simp [hcard_pos.ne']
    have hLHS_eq : ∫ ω, (((Ik.card : ℝ)⁻¹ *
          ∑ i ∈ Ik, (Δ (θHat ω) (W i.1 ω) - ∫ ω', Δ (θHat ω) (W 0 ω') ∂P)) ^ 2) ∂P =
        ∫ θ, (∫ ws : Ik → 𝒲, F (θ, ws) ∂(Measure.pi (fun _ : Ik ↦ ν))) ∂μΘ := by
      have hrew : (fun ω ↦ ((Ik.card : ℝ)⁻¹ *
          ∑ i ∈ Ik, (Δ (θHat ω) (W i.1 ω) - ∫ ω', Δ (θHat ω) (W 0 ω') ∂P)) ^ 2) =
          fun ω ↦ F (θHat ω, fun i : Ik ↦ W i.1.1 ω) := by
        ext ω; dsimp [F]; simp_rw [hμΔ_eq]; congr 2
        exact (Finset.sum_coe_sort Ik
          (fun i ↦ Δ (θHat ω) (W i.1 ω) - ∫ ω', Δ (θHat ω) (W 0 ω') ∂P)).symm
      rw [hrew, ← integral_map (hθ_meas.prodMk hW_Ik_meas).aemeasurable
          hF_meas.aestronglyMeasurable, hmap_Ik, integral_prod F hF_int_prod]
    have hinner_le : ∀ᵐ θ ∂μΘ, ∫ ws : Ik → 𝒲, F (θ, ws) ∂(Measure.pi (fun _ : Ik ↦ ν)) ≤
        (Ik.card : ℝ)⁻¹ * ∫ w, G (θ, w) ∂ν := by
      filter_upwards [hae_θ] with θ hΔθ_0
      let P' : Measure (Ik → 𝒲) := Measure.pi (fun _ : Ik ↦ ν)
      let W' : Ik → (Ik → 𝒲) → 𝒲 := fun i ws ↦ ws i
      have hΔ_θ_meas : Measurable (Δ θ) := hΔ_meas.comp (measurable_const.prodMk measurable_id)
      have hbound := variance_fold_empProc_le_of_iid
        (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
        i₀ (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply i₀).aemeasurable,
          ((measurePreserving_eval (fun _ : Ik ↦ ν) i).map_eq).trans
            ((measurePreserving_eval (fun _ : Ik ↦ ν) i₀).map_eq).symm⟩) hΔ_θ_meas
        (hΔθ_0.comp_measurePreserving (measurePreserving_eval (fun _ : Ik ↦ ν) i₀)) Finset.univ
      have hint_W' : ∫ ws', Δ θ (W' i₀ ws') ∂P' = μΔ θ := by
        dsimp [W', μΔ]; rw [← (measurePreserving_eval (fun _ : Ik ↦ ν) i₀).map_eq,
          integral_map (measurable_pi_apply i₀).aemeasurable hΔ_θ_meas.aestronglyMeasurable]
      have hint_sq_W' : ∫ ws', (Δ θ (W' i₀ ws')) ^ 2 ∂P' = ∫ w, G (θ, w) ∂ν := by
        dsimp [W', G]; rw [← (measurePreserving_eval (fun _ : Ik ↦ ν) i₀).map_eq,
          integral_map (measurable_pi_apply i₀).aemeasurable
            (hΔ_θ_meas.pow_const 2).aestronglyMeasurable]
      have hF_rew : (fun ws : Ik → 𝒲 ↦ F (θ, ws)) = fun ws : Ik → 𝒲 ↦ ((Ik.card : ℝ)⁻¹) ^ 2 *
          (∑ i ∈ Finset.univ, (Δ θ (W' i ws) - ∫ ws', Δ θ (W' i₀ ws') ∂P')) ^ 2 := by
        ext ws; dsimp [F, W']; rw [hint_W']; ring
      rw [hF_rew, integral_const_mul]
      calc ((Ik.card : ℝ)⁻¹) ^ 2 *
            ∫ ws, (∑ i ∈ Finset.univ, (Δ θ (W' i ws) - ∫ ws', Δ θ (W' i₀ ws') ∂P')) ^ 2 ∂P'
          ≤ ((Ik.card : ℝ)⁻¹) ^ 2 * (((Finset.univ : Finset Ik).card : ℝ) *
              ∫ ws', (Δ θ (W' i₀ ws')) ^ 2 ∂P') :=
            mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
        _ = (Ik.card : ℝ)⁻¹ * ∫ w, G (θ, w) ∂ν := by
            rw [hint_sq_W', Finset.card_univ, Fintype.card_coe]; field_simp [hcard_pos.ne']
    rw [hLHS_eq, ← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (hG_int_prod.integral_prod_left.const_mul _) hinner_le

/-- Explicit $L^2$ Lipschitz constant for `drScore` under overlap and residual bounds. -/
@[expose] noncomputable def drScoreLipschitzConst (pS ε pJ δ C_π M_Y : ℝ) : ℝ :=
  let K0 := max (1 + C_π * δ⁻¹) (max (2 * C_π * M_Y * (δ * ε)⁻¹) (M_Y * ε⁻¹))
  pS * (4 * (ε * pJ)⁻¹ ^ 2 * K0 ^ 2)

/-- Definitional equality for `drScoreLipschitzConst`. -/
theorem drScoreLipschitzConst_def (pS ε pJ δ C_π M_Y : ℝ) :
    drScoreLipschitzConst pS ε pJ δ C_π M_Y =
      let K0 := max (1 + C_π * δ⁻¹) (max (2 * C_π * M_Y * (δ * ε)⁻¹) (M_Y * ε⁻¹))
      pS * (4 * (ε * pJ)⁻¹ ^ 2 * K0 ^ 2) := rfl

private lemma integrable_boolInd_mul_sq_of_memLp {P : Measure Ω} [IsFiniteMeasure P]
    {S : Ω → Bool} (hS : Measurable S) {f : Ω → ℝ} (hf : MemLp f 2 (sampledMeasure P S)) :
    Integrable (fun ω ↦ boolInd (S ω) * f ω ^ 2) P := by
  refine (memLp_boolInd_mul_of_memLp_sampled hS hf).integrable_sq.congr
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.pow_apply]; cases hSω : S ω <;> simp

/-- $L^2$ Lipschitz bound for `drWeight₁` in terms of the survey-conditioned $L^2$ error
$\|\widehat{\pi}_A - \pi_{A,0}\|_{L^2(P_{S=1})}$. -/
theorem integral_drWeight₁_sub_sq_le
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    {ε : ℝ} (hε : 0 < ε) (hπS_lb : ∀ x, ε ≤ πS x j)
    (hπA_diff : MemLp (fun ω ↦ πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) 2 (sampledMeasure P S)) :
    ∫ ω, (drWeight₁ πS (areaProb P A) πA j (X ω) (Z ω) (S ω) -
        drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω)) ^ 2 ∂P ≤
      P.real {ω | S ω = true} * (ε * areaProb P A j)⁻¹ ^ 2 *
        l2SurveyNorm P X Z S (πA j) (πA₀ j) ^ 2 := by
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  let C : ℝ := (ε * areaProb P A j)⁻¹ ^ 2
  have hpt : ∀ ω, (drWeight₁ πS (areaProb P A) πA j (X ω) (Z ω) (S ω) -
      drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω)) ^ 2 ≤
      boolInd (S ω) * (C * (πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) ^ 2) := fun ω ↦ by
    cases hSω : S ω
    · simp [drWeight₁_def]
    · simp only [boolInd_true, one_mul]
      have hdiff : drWeight₁ πS (areaProb P A) πA j (X ω) (Z ω) true -
          drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) true =
          (πS (X ω) j * areaProb P A j)⁻¹ * (πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) := by
        simp only [drWeight₁_def, boolInd_true]; ring
      rw [hdiff, mul_pow]
      have hden : 0 < πS (X ω) j * areaProb P A j := mul_pos (hε.trans_le (hπS_lb (X ω))) hp_pos
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hden.le)
        (inv_anti₀ (mul_pos hε hp_pos) (mul_le_mul_of_nonneg_right (hπS_lb (X ω)) hp_pos.le)) 2)
        (sq_nonneg _)
  have hint_maj : Integrable (fun ω ↦ boolInd (S ω) *
      (C * (πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) ^ 2)) P :=
    ((integrable_boolInd_mul_sq_of_memLp hS hπA_diff).const_mul C).congr
      (Eventually.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  have hint_eq : ∫ ω, boolInd (S ω) * (C * (πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) ^ 2) ∂P =
      P.real {ω | S ω = true} * C * l2SurveyNorm P X Z S (πA j) (πA₀ j) ^ 2 := by
    rw [integral_boolInd_mul_eq hS hS0, integral_const_mul, l2SurveyNorm_def,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; ring
  exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_maj
    (Eventually.of_forall hpt)).trans_eq hint_eq

private lemma abs_single_arm_sub_le (πA_v πA₀_v y m_v m₀_v e_v e₀_v ε δ C_π M_Y : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hC_π : 0 ≤ C_π) (hM_Y : 0 ≤ M_Y)
    (he₀ : ε ≤ e₀_v) (he : δ ≤ e_v) (hπA : |πA_v| ≤ C_π) (hres : |y - m₀_v| ≤ M_Y) :
    |πA_v * (y - m_v) / e_v - πA₀_v * (y - m₀_v) / e₀_v| ≤
      (C_π * δ⁻¹) * |m_v - m₀_v| + (C_π * M_Y * (δ * ε)⁻¹) * |e_v - e₀_v| +
        (M_Y * ε⁻¹) * |πA_v - πA₀_v| := by
  have he_pos : 0 < e_v := hδ.trans_le he; have he₀_pos : 0 < e₀_v := hε.trans_le he₀
  have hid : πA_v * (y - m_v) / e_v - πA₀_v * (y - m₀_v) / e₀_v =
      -(πA_v / e_v * (m_v - m₀_v)) + πA_v * (y - m₀_v) / (e_v * e₀_v) * (e₀_v - e_v) +
        (y - m₀_v) / e₀_v * (πA_v - πA₀_v) := by field_simp [he_pos.ne', he₀_pos.ne']; ring
  have hb1 : |πA_v / e_v * (m_v - m₀_v)| ≤ (C_π * δ⁻¹) * |m_v - m₀_v| := by
    rw [abs_mul, abs_div, abs_of_pos he_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hπA (inv_anti₀ hδ he) (inv_nonneg.mpr he_pos.le) hC_π) (abs_nonneg _)
  have hb2 : |πA_v * (y - m₀_v) / (e_v * e₀_v) * (e₀_v - e_v)| ≤
      (C_π * M_Y * (δ * ε)⁻¹) * |e_v - e₀_v| := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos he_pos, abs_of_pos he₀_pos,
      div_eq_mul_inv, abs_sub_comm e₀_v e_v]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hπA hres (abs_nonneg _) hC_π)
      (inv_anti₀ (mul_pos hδ hε) (mul_le_mul he he₀ hε.le he_pos.le))
      (inv_nonneg.mpr (mul_nonneg he_pos.le he₀_pos.le)) (by positivity)) (abs_nonneg _)
  have hb3 : |(y - m₀_v) / e₀_v * (πA_v - πA₀_v)| ≤ (M_Y * ε⁻¹) * |πA_v - πA₀_v| := by
    rw [abs_mul, abs_div, abs_of_pos he₀_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hres (inv_anti₀ hε he₀) (inv_nonneg.mpr he₀_pos.le) hM_Y) (abs_nonneg _)
  have htri1 := abs_add_le
    (-(πA_v / e_v * (m_v - m₀_v)) + πA_v * (y - m₀_v) / (e_v * e₀_v) * (e₀_v - e_v))
    ((y - m₀_v) / e₀_v * (πA_v - πA₀_v))
  have htri2 := abs_add_le
    (-(πA_v / e_v * (m_v - m₀_v))) (πA_v * (y - m₀_v) / (e_v * e₀_v) * (e₀_v - e_v))
  rw [abs_neg] at htri2; rw [hid]; linarith

private lemma abs_drScore_arm_combine {dm0 dm1 de dπA a_diff arm_diff ε δ C_π M_Y : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hC_π : 0 ≤ C_π) (hM_Y : 0 ≤ M_Y) (ha_diff : a_diff ≤ dm1 + dm0)
    (harm_diff : arm_diff ≤ (C_π * δ⁻¹) * dm0 + (C_π * M_Y * (δ * ε)⁻¹) * de + (M_Y * ε⁻¹) * dπA)
    (hdm0 : 0 ≤ dm0) (hdm1 : 0 ≤ dm1) (hde : 0 ≤ de) (hdπA : 0 ≤ dπA) :
    a_diff + arm_diff ≤ max (1 + C_π * δ⁻¹) (max (2 * C_π * M_Y * (δ * ε)⁻¹) (M_Y * ε⁻¹)) *
      (dm0 + dm1 + de + dπA) := by
  let K0 := max (1 + C_π * δ⁻¹) (max (2 * C_π * M_Y * (δ * ε)⁻¹) (M_Y * ε⁻¹))
  have hK0_1 : 1 + C_π * δ⁻¹ ≤ K0 := le_max_left _ _
  have hK0_2 : 2 * C_π * M_Y * (δ * ε)⁻¹ ≤ K0 := (le_max_left _ _).trans (le_max_right _ _)
  have hK0_3 : M_Y * ε⁻¹ ≤ K0 := (le_max_right _ _).trans (le_max_right _ _)
  have h1K0 : 1 ≤ K0 := by linarith [show 0 ≤ C_π * δ⁻¹ by positivity]
  have hhalf : C_π * M_Y * (δ * ε)⁻¹ ≤ 2 * C_π * M_Y * (δ * ε)⁻¹ := by
    have : 0 ≤ C_π * M_Y * (δ * ε)⁻¹ := by positivity
    linarith
  nlinarith

/-- Pointwise Lipschitz bound on `|drScore m e πA - drScore m₀ e₀ πA₀|` under overlap and
residual bounds. -/
theorem abs_drScore_sub_le_pointwise {𝒳 𝒵 𝒜 : Type*} (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (m m₀ : Bool → 𝒳 → 𝒵 → ℝ) (e e₀ : 𝒳 → 𝒵 → ℝ) (πA πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool)
    {ε pJ δ C_π M_Y : ℝ} (hε : 0 < ε) (hpJ : 0 < pJ) (hδ : 0 < δ)
    (hC_π : 0 ≤ C_π) (hM_Y : 0 ≤ M_Y) (hp_eq : p j = pJ)
    (hπS_lb : ε ≤ πS x j) (he₀_ov : ε ≤ e₀ x z ∧ e₀ x z ≤ 1 - ε)
    (he_ov : δ ≤ e x z ∧ e x z ≤ 1 - δ) (hπA_bd : |πA j x z| ≤ C_π)
    (hres_bd : |y - m₀ t x z| ≤ M_Y) :
    |drScore πS p m e πA j y x z t a s - drScore πS p m₀ e₀ πA₀ j y x z t a s| ≤
      boolInd s * ((ε * pJ)⁻¹ *
        max (1 + C_π * δ⁻¹) (max (2 * C_π * M_Y * (δ * ε)⁻¹) (M_Y * ε⁻¹)) *
        (|m false x z - m₀ false x z| + |m true x z - m₀ true x z| +
          |e x z - e₀ x z| + |πA j x z - πA₀ j x z|)) := by
  cases s
  · simp [drScore_def]
  · simp only [boolInd_true, one_mul]
    have hpj_pos : 0 < p j := hp_eq ▸ hpJ
    have hden_pos : 0 < πS x j * p j := mul_pos (hε.trans_le hπS_lb) hpj_pos
    have hinv_le : |(πS x j * p j)⁻¹| ≤ (ε * pJ)⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hden_pos)]
      exact inv_anti₀ (mul_pos hε hpJ) (hp_eq ▸ mul_le_mul_of_nonneg_right hπS_lb hpj_pos.le)
    have harea : |areaInd j a * ((m true x z - m₀ true x z) - (m false x z - m₀ false x z))| ≤
        |m true x z - m₀ true x z| + |m false x z - m₀ false x z| := by
      have ha_le : |areaInd j a| ≤ 1 := by
        rw [abs_of_nonneg (areaInd_nonneg j a)]; exact areaInd_le_one j a
      rw [abs_mul]; simpa using mul_le_mul ha_le (abs_sub _ _) (abs_nonneg _) zero_le_one
    rw [mul_assoc]
    cases t
    · have hid : drScore πS p m e πA j y x z false a true -
          drScore πS p m₀ e₀ πA₀ j y x z false a true = (πS x j * p j)⁻¹ *
            (areaInd j a * ((m true x z - m₀ true x z) - (m false x z - m₀ false x z)) -
              (πA j x z * (y - m false x z) / (1 - e x z) -
                πA₀ j x z * (y - m₀ false x z) / (1 - e₀ x z))) := by
        simp only [drScore_def, boolInd_true, boolInd_false, sub_zero, zero_mul, zero_div]; ring
      have harm := abs_single_arm_sub_le (πA j x z) (πA₀ j x z) y (m false x z) (m₀ false x z)
        (1 - e x z) (1 - e₀ x z) ε δ C_π M_Y hε hδ hC_π hM_Y (by linarith [he₀_ov.2])
        (by linarith [he_ov.2]) hπA_bd hres_bd
      rw [show |1 - e x z - (1 - e₀ x z)| = |e x z - e₀ x z| by
        rw [show 1 - e x z - (1 - e₀ x z) = -(e x z - e₀ x z) by ring, abs_neg]] at harm
      rw [hid, abs_mul]; refine mul_le_mul hinv_le ((abs_sub _ _).trans ?_) (abs_nonneg _)
        (inv_nonneg.mpr (mul_pos hε hpJ).le)
      exact abs_drScore_arm_combine hε hδ hC_π hM_Y harea harm (abs_nonneg _)
        (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    · have hid : drScore πS p m e πA j y x z true a true -
          drScore πS p m₀ e₀ πA₀ j y x z true a true = (πS x j * p j)⁻¹ *
            (areaInd j a * ((m true x z - m₀ true x z) - (m false x z - m₀ false x z)) +
              (πA j x z * (y - m true x z) / e x z -
                πA₀ j x z * (y - m₀ true x z) / e₀ x z)) := by
        simp only [drScore_def, boolInd_true, sub_self, zero_mul, zero_div]; ring
      have harm := abs_single_arm_sub_le (πA j x z) (πA₀ j x z) y (m true x z) (m₀ true x z)
        (e x z) (e₀ x z) ε δ C_π M_Y hε hδ hC_π hM_Y he₀_ov.1 he_ov.1 hπA_bd hres_bd
      rw [hid, abs_mul]; refine mul_le_mul hinv_le ((abs_add_le _ _).trans ?_) (abs_nonneg _)
        (inv_nonneg.mpr (mul_pos hε hpJ).le)
      refine (abs_drScore_arm_combine hε hδ hC_π hM_Y (harea.trans_eq (add_comm _ _)) harm
        (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)

/-- $L^2$ Lipschitz bound (`main.tex:1766-1769`) for `drScore` in terms of the survey-conditioned
$L^2(P_{S=1})$ error norms of $\widehat{m}_t - m_{t,0}$, $\widehat{e} - e_0$, and
$\widehat{\pi}_A - \pi_{A,0}$. -/
theorem integral_drScore_sub_sq_le
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜)
    {ε δ C_π M_Y : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hC_π : 0 ≤ C_π) (hM_Y : 0 ≤ M_Y)
    (hπS_lb : ∀ x, ε ≤ πS x j) (he₀_ov : ∀ x z, ε ≤ e₀ x z ∧ e₀ x z ≤ 1 - ε)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ C_π)
    (hres_bd : ∀ᵐ ω ∂(sampledMeasure P S),
      |realizedOutcome T Y ω - m₀ (T ω) (X ω) (Z ω)| ≤ M_Y)
    (hm_diff : ∀ t, MemLp (fun ω ↦ m t (X ω) (Z ω) - m₀ t (X ω) (Z ω)) 2 (sampledMeasure P S))
    (he_diff : MemLp (fun ω ↦ e (X ω) (Z ω) - e₀ (X ω) (Z ω)) 2 (sampledMeasure P S))
    (hπA_diff : MemLp (fun ω ↦ πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) 2 (sampledMeasure P S)) :
    ∫ ω, (drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) -
      drScore πS (areaProb P A) m₀ e₀ πA₀ j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) ^ 2 ∂P ≤
      drScoreLipschitzConst (P.real {ω | S ω = true}) ε (areaProb P A j) δ C_π M_Y *
        (l2SurveyNorm P X Z S (m false) (m₀ false) ^ 2 +
          l2SurveyNorm P X Z S (m true) (m₀ true) ^ 2 +
          l2SurveyNorm P X Z S e e₀ ^ 2 +
          l2SurveyNorm P X Z S (πA j) (πA₀ j) ^ 2) := by
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  let K0 := max (1 + C_π * δ⁻¹) (max (2 * C_π * M_Y * (δ * ε)⁻¹) (M_Y * ε⁻¹))
  let C : ℝ := 4 * (ε * areaProb P A j)⁻¹ ^ 2 * K0 ^ 2
  have hae_le : ∀ᵐ ω ∂P,
      (drScore πS (areaProb P A) m e πA j
          (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) -
        drScore πS (areaProb P A) m₀ e₀ πA₀ j
          (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) ^ 2 ≤
      boolInd (S ω) * (C *
        ((m false (X ω) (Z ω) - m₀ false (X ω) (Z ω)) ^ 2 +
          (m true (X ω) (Z ω) - m₀ true (X ω) (Z ω)) ^ 2 +
          (e (X ω) (Z ω) - e₀ (X ω) (Z ω)) ^ 2 +
          (πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) ^ 2)) := by
    filter_upwards [ae_imp_of_ae_sampledMeasure hS he_ov,
      ae_imp_of_ae_sampledMeasure hS hπA_bd,
      ae_imp_of_ae_sampledMeasure hS hres_bd] with ω heω hπAω hresω
    cases hSω : S ω
    · simp [drScore_def]
    · simp only [boolInd_true, one_mul]
      have hpt := abs_drScore_sub_le_pointwise πS (areaProb P A) m m₀ e e₀ πA πA₀ j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) true hε hp_pos hδ hC_π hM_Y rfl
        (hπS_lb (X ω)) (he₀_ov (X ω) (Z ω)) (heω hSω) (hπAω hSω) (hresω hSω)
      simp only [boolInd_true, one_mul] at hpt
      set a1 := m false (X ω) (Z ω) - m₀ false (X ω) (Z ω)
      set a2 := m true (X ω) (Z ω) - m₀ true (X ω) (Z ω)
      set a3 := e (X ω) (Z ω) - e₀ (X ω) (Z ω)
      set a4 := πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)
      have hsq4 : (|a1| + |a2| + |a3| + |a4|) ^ 2 ≤ 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by
        nlinarith [sq_nonneg (|a1| - |a2|), sq_nonneg (|a3| - |a4|),
          sq_nonneg ((|a1| + |a2|) - (|a3| + |a4|)), sq_abs a1, sq_abs a2, sq_abs a3, sq_abs a4]
      calc _ = |drScore πS (areaProb P A) m e πA j
              (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) true -
            drScore πS (areaProb P A) m₀ e₀ πA₀ j
              (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) true| ^ 2 := (sq_abs _).symm
        _ ≤ ((ε * areaProb P A j)⁻¹ * K0 * (|a1| + |a2| + |a3| + |a4|)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hpt 2
        _ ≤ C * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by
            dsimp [C]; calc ((ε * areaProb P A j)⁻¹ * K0 * (|a1| + |a2| + |a3| + |a4|)) ^ 2
                = (ε * areaProb P A j)⁻¹ ^ 2 * K0 ^ 2 * (|a1| + |a2| + |a3| + |a4|) ^ 2 := by ring
              _ ≤ (ε * areaProb P A j)⁻¹ ^ 2 * K0 ^ 2 *
                    (4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2)) :=
                  mul_le_mul_of_nonneg_left hsq4 (by positivity)
              _ = _ := by ring
  have hint_maj : Integrable (fun ω ↦ boolInd (S ω) * (C *
      ((m false (X ω) (Z ω) - m₀ false (X ω) (Z ω)) ^ 2 +
        (m true (X ω) (Z ω) - m₀ true (X ω) (Z ω)) ^ 2 +
        (e (X ω) (Z ω) - e₀ (X ω) (Z ω)) ^ 2 +
        (πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) ^ 2))) P :=
    ((((integrable_boolInd_mul_sq_of_memLp hS (hm_diff false)).add
      (integrable_boolInd_mul_sq_of_memLp hS (hm_diff true))).add
      (integrable_boolInd_mul_sq_of_memLp hS he_diff)).add
      (integrable_boolInd_mul_sq_of_memLp hS hπA_diff)).const_mul C |>.congr
      (Eventually.of_forall fun ω ↦ by dsimp only [Pi.add_apply]; ring)
  have hint_eq : ∫ ω, boolInd (S ω) * (C *
      ((m false (X ω) (Z ω) - m₀ false (X ω) (Z ω)) ^ 2 +
        (m true (X ω) (Z ω) - m₀ true (X ω) (Z ω)) ^ 2 +
        (e (X ω) (Z ω) - e₀ (X ω) (Z ω)) ^ 2 +
        (πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) ^ 2)) ∂P =
      drScoreLipschitzConst (P.real {ω | S ω = true}) ε (areaProb P A j) δ C_π M_Y *
        (l2SurveyNorm P X Z S (m false) (m₀ false) ^ 2 +
          l2SurveyNorm P X Z S (m true) (m₀ true) ^ 2 +
          l2SurveyNorm P X Z S e e₀ ^ 2 +
          l2SurveyNorm P X Z S (πA j) (πA₀ j) ^ 2) := by
    have hq_int : ∀ {f f₀ : 𝒳 → 𝒵 → ℝ},
        ∫ ω, (f (X ω) (Z ω) - f₀ (X ω) (Z ω)) ^ 2 ∂(sampledMeasure P S) =
          l2SurveyNorm P X Z S f f₀ ^ 2 := fun {_ _} ↦ by
      rw [l2SurveyNorm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hm0_q := (hm_diff false).integrable_sq; have hm1_q := (hm_diff true).integrable_sq
    have he_q := he_diff.integrable_sq; have hπA_q := hπA_diff.integrable_sq
    have hadd1 := integral_add ((hm0_q.add hm1_q).add he_q) hπA_q
    have hadd2 := integral_add (hm0_q.add hm1_q) he_q
    have hadd3 := integral_add hm0_q hm1_q
    simp only [Pi.add_apply] at hadd1 hadd2 hadd3
    rw [integral_boolInd_mul_eq hS hS0, integral_const_mul, hadd1, hadd2, hadd3,
      hq_int, hq_int, hq_int, hq_int]
    dsimp [drScoreLipschitzConst, C, K0]; ring
  exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint_maj hae_le).trans_eq hint_eq

end EmpiricalProcessAndLipschitz

/-! ### Second-order Neyman-orthogonality remainder bound (`main.tex:1783-1805`) -/

section NeymanOrthogonalityRemainder
variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- **Second-order Neyman-orthogonality remainder bound (`main.tex:1783-1805`)**:
$$\left|\mathbb{E}[\phi_{ij}(W; m, e, \pi_A)] - \tau_j\right|
\le \frac{\mathbb{P}(S = 1)}{\varepsilon \, p(j)}
\Big(\|\pi_A - \pi_{A,0}\|_{L^2(Q)} + C_\pi \delta^{-1} \|e - e_0\|_{L^2(Q)}\Big)
\Big(\|m_1 - m_{1,0}\|_{L^2(Q)} + \|m_0 - m_{0,0}\|_{L^2(Q)}\Big).$$ -/
theorem abs_popRem_le_quarter_prod
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    {m : Bool → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hm_meas : ∀ t, Measurable (Function.uncurry (m t)))
    (he_meas : Measurable (Function.uncurry e))
    (hπA_meas : Measurable (Function.uncurry (πA j)))
    {ε δ C_π : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hC_π : 0 ≤ C_π)
    (hπS_lb : ∀ x, ε ≤ πS x j)
    (he_ov : ∀ᵐ ω ∂(sampledMeasure P S), δ ≤ e (X ω) (Z ω) ∧ e (X ω) (Z ω) ≤ 1 - δ)
    (hπA_bd : ∀ᵐ ω ∂(sampledMeasure P S), |πA j (X ω) (Z ω)| ≤ C_π)
    (hm_2 : ∀ t, MemLp (fun ω ↦ m t (X ω) (Z ω)) 2 (sampledMeasure P S))
    (hπA_diff : MemLp (fun ω ↦ πA j (X ω) (Z ω) - πA₀ j (X ω) (Z ω)) 2 (sampledMeasure P S))
    (he_diff : MemLp (fun ω ↦ e (X ω) (Z ω) - e₀ (X ω) (Z ω)) 2 (sampledMeasure P S))
    (hm₀_diff : MemLp (fun ω ↦ m false (X ω) (Z ω) - m₀ false (X ω) (Z ω)) 2
      (sampledMeasure P S))
    (hm₁_diff : MemLp (fun ω ↦ m true (X ω) (Z ω) - m₀ true (X ω) (Z ω)) 2
      (sampledMeasure P S)) :
    |(∫ ω, drScore πS (areaProb P A) m e πA j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) ∂P) - areaATE P A Y j| ≤
      P.real {ω | S ω = true} * (ε * areaProb P A j)⁻¹ *
        ((l2SurveyNorm P X Z S (πA j) (πA₀ j) + C_π * δ⁻¹ * l2SurveyNorm P X Z S e e₀) *
          (l2SurveyNorm P X Z S (m true) (m₀ true) +
            l2SurveyNorm P X Z S (m false) (m₀ false))) := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have he_diff' : MemLp (fun ω ↦ e₀ (X ω) (Z ω) - e (X ω) (Z ω)) 2 Q :=
    he_diff.neg.ae_eq (Eventually.of_forall fun ω ↦ by dsimp; ring)
  have hm₀_diff' : MemLp (fun ω ↦ m₀ false (X ω) (Z ω) - m false (X ω) (Z ω)) 2 Q :=
    hm₀_diff.neg.ae_eq (Eventually.of_forall fun ω ↦ by dsimp; ring)
  have hm₁_diff' : MemLp (fun ω ↦ m₀ true (X ω) (Z ω) - m true (X ω) (Z ω)) 2 Q :=
    hm₁_diff.neg.ae_eq (Eventually.of_forall fun ω ↦ by dsimp; ring)
  have hbound := abs_drScore_expectation_sub_areaATE_le hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hm_meas he_meas hπA_meas
    hε hδ hC_π hπS_lb he_ov hπA_bd hm_2 hπA_diff he_diff' hm₀_diff' hm₁_diff'
  have hnorm_eq : ∀ {f f₀ : 𝒳 → 𝒵 → ℝ}
      (hf : MemLp (fun ω ↦ f (X ω) (Z ω) - f₀ (X ω) (Z ω)) 2 Q),
      ‖hf.toLp (fun ω ↦ f (X ω) (Z ω) - f₀ (X ω) (Z ω))‖ = l2SurveyNorm P X Z S f f₀ :=
    fun hf ↦ by rw [memLp_toLp_norm_eq_sqrt_integral_sq hf, l2SurveyNorm_def]
  have hnorm_neg : ∀ {f f₀ : 𝒳 → 𝒵 → ℝ}
      (hf' : MemLp (fun ω ↦ f₀ (X ω) (Z ω) - f (X ω) (Z ω)) 2 Q),
      ‖hf'.toLp (fun ω ↦ f₀ (X ω) (Z ω) - f (X ω) (Z ω))‖ = l2SurveyNorm P X Z S f f₀ :=
    fun hf' ↦ by
      rw [memLp_toLp_norm_eq_sqrt_integral_sq hf', l2SurveyNorm_def]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
  rw [hnorm_eq hπA_diff, hnorm_neg he_diff', hnorm_neg hm₁_diff', hnorm_neg hm₀_diff'] at hbound
  exact hbound

end NeymanOrthogonalityRemainder

end

end Papers.arxiv_2605_03285
