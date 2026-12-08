module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann

import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2606_01358.DenominatorMinusBounds
import Papers.arxiv_2606_01358.InhomogeneousDispersiveEstimates
import Papers.arxiv_2606_01358.InhomogeneousDispersivePicard
import Papers.arxiv_2606_01358.InhomogeneousDuhamelBounds
import Papers.arxiv_2606_01358.WeightedCollisionBounds

/-!
# Unconditional $\varepsilon^{-4}$-Lifespan Local Well-Posedness for Inhomogeneous Kinetic FPUT

Proves unconditional $\varepsilon^{-4}$-lifespan local well-posedness and weighted-$L^\infty$
uniqueness for the spatially inhomogeneous kinetic FPUT equation (Section 8.1, Theorem 9 of
Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review on the kinetic theory of oscillator
chains*, `arXiv:2606.01358v1`) under standard Lean axioms:

* `eq_ae_of_isInhomogeneousFputSolutionOn_of_weightedLinfty_bdd`: a.e. uniqueness of mild Duhamel
  solutions uniformly bounded in $\omega^{-1/2} L^\infty(\mathbb{R} \times \mathbb{T})$ on $[0, T]$.
* `exists_inhomogeneousFputSolutionOn_quartic_lifespan`: small-data existence on
  $[0, c_0 \varepsilon^{-4}]$ via Picard iteration in `InhomDispBound`, characteristic-ODE lift
  from the clean measurable representative $F_0 =^{\mathrm{a.e.}} F$ to $F$, and uniqueness.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_01358

private abbrev Torus := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosInhomLWP : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Weighted-$L^\infty$ Uniqueness on $[0, T]$ -/

section Uniqueness

private lemma abs_fputCollisionOp_sub_le_twelve_pi {M S : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S)
    {u v : Torus → ℝ} (hmu : Measurable u) (hmv : Measurable v)
    (hu : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u ξ| ≤ M)
    (hv : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |v ξ| ≤ M)
    (huv : ∀ ξ, fputDispersion ξ ^ (1 / 2 : ℝ) * |u ξ - v ξ| ≤ S) (ξ₀ : Torus) :
    |fputCollisionOp u ξ₀ - fputCollisionOp v ξ₀| ≤ 12 * Real.pi * M ^ 2 * S := by
  have hint_m : ∀ {a : Torus → ℝ}, Measurable a → Measurable (fputCollisionIntegrand a ξ₀) :=
    fun {a} ha ↦ by
      have h1 := measurable_fputResonantMap_fst ξ₀
      have h3 := measurable_uncurry_fputFourthFreq.comp
        ((measurable_const : Measurable fun _ : Torus ↦ ξ₀).prodMk measurable_id)
      have hW := measurable_fputResonantWeight_fst ξ₀
      have ha1 := ha.comp h1; have ha3 := ha.comp h3
      rw [show fputCollisionIntegrand a ξ₀ = fun ξ₂ ↦
          fputResonantWeight ξ₀ ξ₂ * (a (fputResonantMap ξ₀ ξ₂) * a ξ₂ * a (fputFourthFreq ξ₀ ξ₂) +
            a ξ₀ * a ξ₂ * a (fputFourthFreq ξ₀ ξ₂) - a ξ₀ * a (fputResonantMap ξ₀ ξ₂) * a ξ₂ -
            a ξ₀ * a (fputResonantMap ξ₀ ξ₂) * a (fputFourthFreq ξ₀ ξ₂)) from
        funext fun ξ₂ ↦ by rw [fputCollisionIntegrand_def, fputResonantWeight_def]]
      fun_prop
  have hi_u : Integrable (fputCollisionIntegrand u ξ₀) μB :=
    (integrable_const (2 * M * M * M)).mono' (hint_m hmu).aestronglyMeasurable
      (Eventually.of_forall fun ξ₂ ↦ by
        rw [Real.norm_eq_abs, ← fputCollisionTrilinearIntegrand_diag]
        exact abs_fputCollisionTrilinearIntegrand_le_two hM hM hu hu hu ξ₀ ξ₂)
  have hi_v : Integrable (fputCollisionIntegrand v ξ₀) μB :=
    (integrable_const (2 * M * M * M)).mono' (hint_m hmv).aestronglyMeasurable
      (Eventually.of_forall fun ξ₂ ↦ by
        rw [Real.norm_eq_abs, ← fputCollisionTrilinearIntegrand_diag]
        exact abs_fputCollisionTrilinearIntegrand_le_two hM hM hv hv hv ξ₀ ξ₂)
  rw [fputCollisionOp_def, fputCollisionOp_def, ← integral_sub hi_u hi_v, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 6 * M ^ 2 * S)
    (Eventually.of_forall fun ξ₂ ↦ ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    have htele : fputCollisionIntegrand u ξ₀ ξ₂ - fputCollisionIntegrand v ξ₀ ξ₂ =
        fputCollisionTrilinearIntegrand (u - v) u u ξ₀ ξ₂ +
          fputCollisionTrilinearIntegrand v (u - v) u ξ₀ ξ₂ +
          fputCollisionTrilinearIntegrand v v (u - v) ξ₀ ξ₂ := by
      simp only [fputCollisionIntegrand_def, fputCollisionTrilinearIntegrand_def,
        Pi.sub_apply]; ring
    rw [htele]
    have h1 := abs_fputCollisionTrilinearIntegrand_le_two (u := u - v) hS hM huv hu hu ξ₀ ξ₂
    have h2 := abs_fputCollisionTrilinearIntegrand_le_two (v := u - v) hM hS hv huv hu ξ₀ ξ₂
    have h3 := abs_fputCollisionTrilinearIntegrand_le_two (w := u - v) hM hM hv hv huv ξ₀ ξ₂
    have htri : |fputCollisionTrilinearIntegrand (u - v) u u ξ₀ ξ₂ +
        fputCollisionTrilinearIntegrand v (u - v) u ξ₀ ξ₂ +
        fputCollisionTrilinearIntegrand v v (u - v) ξ₀ ξ₂| ≤
        |fputCollisionTrilinearIntegrand (u - v) u u ξ₀ ξ₂| +
          |fputCollisionTrilinearIntegrand v (u - v) u ξ₀ ξ₂| +
          |fputCollisionTrilinearIntegrand v v (u - v) ξ₀ ξ₂| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hsum : 2 * S * M * M + 2 * M * S * M + 2 * M * M * S = 6 * M ^ 2 * S := by ring
    linarith
  · rw [Measure.real, brillouinMeasure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]; ring

private lemma ae_char_collision_congr {T : ℝ} {f fhat : ℝ → ℝ → Torus → ℝ}
    (hf_ae : (fun q : ℝ × ℝ × Torus ↦ f q.1 q.2.1 q.2.2)
      =ᵐ[(volume.restrict (Icc 0 T)).prod (volume.prod μB)]
      fun q : ℝ × ℝ × Torus ↦ fhat q.1 q.2.1 q.2.2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ p : ℝ × Torus ∂(volume.prod μB),
      ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
        fputCollisionOp (f s (p.1 - (t - s) * fputGroupVelocity p.2)) p.2 =
          fputCollisionOp (fhat s (p.1 - (t - s) * fputGroupVelocity p.2)) p.2 := by
  obtain ⟨N, hN_sub, hNm, hN0⟩ := exists_measurable_superset_of_null
    (show ((volume.restrict (Icc 0 T)).prod (volume.prod μB))
      {q : ℝ × ℝ × Torus | f q.1 q.2.1 q.2.2 ≠ fhat q.1 q.2.1 q.2.2} = 0 from ae_iff.mp hf_ae)
  have hN0_Ioc : ((volume.restrict (Ioc 0 t)).prod (volume.prod μB)) N = 0 :=
    le_antisymm ((Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right ht.2)) le_rfl) le_rfl N).trans_eq hN0) zero_le
  have hA : ∀ᵐ p : ℝ × Torus ∂(volume.prod μB),
      ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), (s, p.1 - (t - s) * fputGroupVelocity p.2, p.2) ∉ N := by
    set A : Set (ℝ × ℝ × Torus) :=
      {q | (q.1, q.2.1 - (t - q.1) * fputGroupVelocity q.2.2, q.2.2) ∈ N}
    have hAm : MeasurableSet A := hNm.preimage
      (measurable_fst.prodMk (((measurable_fst.comp measurable_snd).sub
        ((measurable_const.sub measurable_fst).mul
          (measurable_fputGroupVelocity.comp (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_snd.comp measurable_snd)))
    have hA0 : ((volume.restrict (Ioc 0 t)).prod (volume.prod μB)) A = 0 := by
      rw [← lintegral_indicator_one hAm,
        lintegral_prod (fun q : ℝ × ℝ × Torus ↦ A.indicator 1 q)
          (measurable_const.indicator hAm).aemeasurable]
      have h0 : ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ p : ℝ × Torus, N.indicator 1 (s, p) ∂(volume.prod μB)
          ∂volume = 0 := by
        rw [← lintegral_prod (fun q : ℝ × ℝ × Torus ↦ N.indicator 1 q)
          (measurable_const.indicator hNm).aemeasurable, lintegral_indicator_one hNm, hN0_Ioc]
      refine (lintegral_congr fun s ↦ ?_).trans h0
      have hm_s : Measurable (fun p : ℝ × Torus ↦ N.indicator (1 : ℝ × ℝ × Torus → ℝ≥0∞) (s, p)) :=
        (measurable_const.indicator hNm).comp (measurable_const.prodMk measurable_id)
      exact (lintegral_congr fun y ↦ by
        by_cases h : (s, y.1 - (t - s) * fputGroupVelocity y.2, y.2) ∈ N <;> simp [A, h]).trans
        ((measurePreserving_transportShear (t - s)).lintegral_comp hm_s)
    have h0 : ∫⁻ p : ℝ × Torus, ∫⁻ s in Ioc (0 : ℝ) t, A.indicator 1 (s, p) ∂volume
        ∂(volume.prod μB) = 0 := by
      rw [← lintegral_prod_symm (fun q : ℝ × ℝ × Torus ↦ A.indicator 1 q)
        (measurable_const.indicator hAm).aemeasurable, lintegral_indicator_one hAm, hA0]
    refine ((lintegral_eq_zero_iff
      ((measurable_const.indicator hAm).lintegral_prod_left')).mp h0).mono fun p hp ↦ ?_
    have hsm : MeasurableSet {s : ℝ | (s, p) ∈ A} :=
      hAm.preimage (measurable_id.prodMk measurable_const)
    refine ae_iff.mpr ?_
    have heq : {a : ℝ | ¬(a, p.1 - (t - a) * fputGroupVelocity p.2, p.2) ∉ N} =
        {s : ℝ | (s, p) ∈ A} := by ext; simp [A]
    rw [heq, ← lintegral_indicator_one hsm]
    exact (lintegral_congr fun s ↦ by by_cases h : (s, p) ∈ A <;> simp [h]).trans hp
  have hB : ∀ᵐ p : ℝ × Torus ∂(volume.prod μB),
      ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
        ∀ᵐ ζ : Torus ∂μB, (s, p.1 - (t - s) * fputGroupVelocity p.2, ζ) ∉ N := by
    set B : Set ((ℝ × Torus) × (ℝ × Torus)) :=
      {r | (r.2.1, r.1.1 - (t - r.2.1) * fputGroupVelocity r.1.2, r.2.2) ∈ N}
    have hBm : MeasurableSet B := hNm.preimage
      ((measurable_fst.comp measurable_snd).prodMk
        (((measurable_fst.comp measurable_fst).sub
          ((measurable_const.sub (measurable_fst.comp measurable_snd)).mul
            (measurable_fputGroupVelocity.comp (measurable_snd.comp measurable_fst)))).prodMk
          (measurable_snd.comp measurable_snd)))
    set ν := (volume.restrict (Ioc 0 t)).prod μB
    have hB0 : ((volume.prod μB).prod ν) B = 0 := by
      rw [← lintegral_indicator_one hBm,
        lintegral_prod_symm (fun r : (ℝ × Torus) × (ℝ × Torus) ↦ B.indicator 1 r)
          (measurable_const.indicator hBm).aemeasurable]
      have h_inner : ∀ q : ℝ × Torus,
          (∫⁻ p : ℝ × Torus, B.indicator (1 : ((ℝ × Torus) × (ℝ × Torus)) → ℝ≥0∞) (p, q)
            ∂(volume.prod μB)) =
          ENNReal.ofReal (2 * Real.pi) *
            ∫⁻ y : ℝ, N.indicator (1 : ℝ × ℝ × Torus → ℝ≥0∞) (q.1, y, q.2) ∂volume := fun q ↦ by
        have hm_q : Measurable (fun p : ℝ × Torus ↦
            B.indicator (1 : ((ℝ × Torus) × (ℝ × Torus)) → ℝ≥0∞) (p, q)) :=
          (measurable_const.indicator hBm).comp (measurable_id.prodMk measurable_const)
        rw [lintegral_prod_symm _ hm_q.aemeasurable]
        have h_const : ∀ ξ : Torus,
            (∫⁻ x : ℝ, B.indicator (1 : ((ℝ × Torus) × (ℝ × Torus)) → ℝ≥0∞) ((x, ξ), q)) =
            ∫⁻ y : ℝ, N.indicator (1 : ℝ × ℝ × Torus → ℝ≥0∞) (q.1, y, q.2) ∂volume := fun ξ ↦ by
          rw [show (fun x : ℝ ↦ B.indicator (1 : ((ℝ × Torus) × (ℝ × Torus)) → ℝ≥0∞) ((x, ξ), q)) =
              fun x ↦ N.indicator (1 : ℝ × ℝ × Torus → ℝ≥0∞)
                (q.1, x + (-(t - q.1) * fputGroupVelocity ξ), q.2) from funext fun x ↦ by
              have hring : x + (-(t - q.1) * fputGroupVelocity ξ) =
                  x - (t - q.1) * fputGroupVelocity ξ := by ring
              rw [hring]
              by_cases h : (q.1, x - (t - q.1) * fputGroupVelocity ξ, q.2) ∈ N <;> simp [B, h],
            lintegral_add_right_eq_self
              (fun y ↦ N.indicator (1 : ℝ × ℝ × Torus → ℝ≥0∞) (q.1, y, q.2))]
        simp_rw [h_const]; rw [lintegral_const, brillouinMeasure_univ, mul_comm]
      simp_rw [h_inner]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h0 : ∫⁻ q : ℝ × Torus, ∫⁻ y : ℝ,
          N.indicator (1 : ℝ × ℝ × Torus → ℝ≥0∞) (q.1, y, q.2) ∂volume ∂ν = 0 := by
        have hm_y : Measurable (fun q : ℝ × Torus ↦
            ∫⁻ y : ℝ, N.indicator (1 : ℝ × ℝ × Torus → ℝ≥0∞) (q.1, y, q.2) ∂volume) :=
          ((measurable_const.indicator hNm).comp
            (show Measurable fun r : (ℝ × Torus) × ℝ ↦ (r.1.1, r.2, r.1.2) by
              exact (measurable_fst.comp measurable_fst).prodMk
                (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).lintegral_prod_right'
        dsimp only [ν]
        rw [lintegral_prod _ hm_y.aemeasurable]
        have hswap : ∀ s : ℝ, (∫⁻ ζ : Torus, ∫⁻ y : ℝ,
              N.indicator (1 : ℝ × ℝ × Torus → ℝ≥0∞) (s, y, ζ) ∂volume ∂μB) =
            ∫⁻ p : ℝ × Torus, N.indicator (1 : ℝ × ℝ × Torus → ℝ≥0∞) (s, p)
              ∂(volume.prod μB) := fun s ↦
          (lintegral_prod_symm _ ((measurable_const.indicator hNm).comp
            (measurable_const.prodMk measurable_id)).aemeasurable).symm
        simp_rw [hswap]
        rw [← lintegral_prod (fun q : ℝ × ℝ × Torus ↦ N.indicator 1 q)
          (measurable_const.indicator hNm).aemeasurable, lintegral_indicator_one hNm, hN0_Ioc]
      rw [h0, mul_zero]
    have hB_ae : ∀ᵐ r : (ℝ × Torus) × (ℝ × Torus) ∂((volume.prod μB).prod ν), r ∉ B :=
      ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hB0)
    exact (Measure.ae_ae_of_ae_prod hB_ae).mono fun _ hp ↦ Measure.ae_ae_of_ae_prod hp
  filter_upwards [hA, hB, Measure.quasiMeasurePreserving_snd.ae ae_ne_zero_brillouinMeasure] with
    p hpA hpB hp_ne
  filter_upwards [hpA, hpB] with s hsA hsB
  set y := p.1 - (t - s) * fputGroupVelocity p.2
  have h_pt : f s y p.2 = fhat s y p.2 := by_contra fun hne ↦ hsA (hN_sub hne)
  have h_ae : f s y =ᵐ[μB] fhat s y := hsB.mono fun _ hζ ↦ by_contra fun hne ↦ hζ (hN_sub hne)
  have h1 := (quasiMeasurePreserving_fputResonantMap_fst hp_ne).ae_eq_comp h_ae
  have h3 := (quasiMeasurePreserving_fputFourthFreq_fst hp_ne).ae_eq_comp h_ae
  rw [fputCollisionOp_def, fputCollisionOp_def]
  refine integral_congr_ae ?_
  filter_upwards [h_ae, h1, h3] with ξ₂ h2 h1' h3'
  change f s y ξ₂ = fhat s y ξ₂ at h2
  change f s y (fputResonantMap p.2 ξ₂) = fhat s y (fputResonantMap p.2 ξ₂) at h1'
  change f s y (fputFourthFreq p.2 ξ₂) = fhat s y (fputFourthFreq p.2 ξ₂) at h3'
  simp only [fputCollisionIntegrand_def, h_pt, h1', h2, h3']

/-- **Uniqueness of inhomogeneous kinetic FPUT mild solutions** uniformly bounded in
$\omega^{-1/2} L^\infty(\mathbb{R} \times \mathbb{T})$ on $[0, T]$. -/
theorem eq_ae_of_isInhomogeneousFputSolutionOn_of_weightedLinfty_bdd
    {F : ℝ → AddCircle (2 * Real.pi) → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hf : IsInhomogeneousFputSolutionOn F f T) (hg : IsInhomogeneousFputSolutionOn F g T)
    (hf_bd : ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        fputDispersion p.2 ^ (1 / 2 : ℝ) * f t p.1 p.2)
        ⊤ (volume.prod brillouinMeasure) ≤ ENNReal.ofReal M)
    (hg_bd : ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        fputDispersion p.2 ^ (1 / 2 : ℝ) * g t p.1 p.2)
        ⊤ (volume.prod brillouinMeasure) ≤ ENNReal.ofReal M) :
    ∀ t ∈ Icc 0 T,
      Function.uncurry (g t) =ᵐ[volume.prod brillouinMeasure] Function.uncurry (f t) := by
  rcases (isInhomogeneousFputSolutionOn_def F f T).mp hf with ⟨hf_j, hf_s, hf_0, hf_d⟩
  rcases (isInhomogeneousFputSolutionOn_def F g T).mp hg with ⟨hg_j, hg_s, hg_0, hg_d⟩
  obtain ⟨Mf, hMf⟩ := hf_bd; obtain ⟨Mg, hMg⟩ := hg_bd
  set M : ℝ := max 0 (max Mf Mg); have hM : 0 ≤ M := le_max_left _ _
  have hfM : ∀ t ∈ Icc 0 T, eLpNorm (fun p : ℝ × Torus ↦
      fputDispersion p.2 ^ (1 / 2 : ℝ) * f t p.1 p.2) ⊤ (volume.prod μB) ≤ ENNReal.ofReal M :=
    fun t ht ↦ (hMf t ht).trans (ENNReal.ofReal_le_ofReal
      ((le_max_left Mf Mg).trans (le_max_right _ _)))
  have hgM : ∀ t ∈ Icc 0 T, eLpNorm (fun p : ℝ × Torus ↦
      fputDispersion p.2 ^ (1 / 2 : ℝ) * g t p.1 p.2) ⊤ (volume.prod μB) ≤ ENNReal.ofReal M :=
    fun t ht ↦ (hMg t ht).trans (ENNReal.ofReal_le_ofReal
      ((le_max_right Mf Mg).trans (le_max_right _ _)))
  set D : ℝ → ℝ := fun t ↦
    (eLpNorm (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * (g t p.1 p.2 - f t p.1 p.2))
      ⊤ (volume.prod μB)).toReal
  have hD_le_2M : ∀ t ∈ Icc 0 T,
      eLpNorm (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * (g t p.1 p.2 - f t p.1 p.2))
        ⊤ (volume.prod μB) ≤ ENNReal.ofReal (2 * M) := fun t ht ↦ by
    rw [show (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * (g t p.1 p.2 - f t p.1 p.2)) =
        (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * g t p.1 p.2) -
          (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * f t p.1 p.2) by
      ext p; simp [mul_sub]]
    exact (eLpNorm_sub_le le_top).trans
      ((add_le_add (hgM t ht) (hfM t ht)).trans_eq (by rw [← ENNReal.ofReal_add hM hM, two_mul]))
  have hD_bdd : ∀ t ∈ Icc 0 T, D t ≤ 2 * M := fun t ht ↦
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hD_le_2M t ht)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hD_ofReal : ∀ t ∈ Icc 0 T, ENNReal.ofReal (D t) = eLpNorm (fun p : ℝ × Torus ↦
      fputDispersion p.2 ^ (1 / 2 : ℝ) * (g t p.1 p.2 - f t p.1 p.2)) ⊤ (volume.prod μB) :=
    fun t ht ↦ ENNReal.ofReal_toReal ((hD_le_2M t ht).trans_lt ENNReal.ofReal_lt_top).ne
  set K : ℝ := 12 * Real.pi * M ^ 2; have hK : 0 ≤ K := by positivity
  set δ : ℝ := 1 / (2 * K + 1); have hδ : 0 < δ := by positivity
  set ftilde : ℝ → ℝ → Torus → ℝ := fun s y ζ ↦ hf_j.mk _ (s, y, ζ)
  set gtilde : ℝ → ℝ → Torus → ℝ := fun s y ζ ↦ hg_j.mk _ (s, y, ζ)
  have hft_m : Measurable (fun q : ℝ × ℝ × Torus ↦ ftilde q.1 q.2.1 q.2.2) :=
    hf_j.stronglyMeasurable_mk.measurable
  have hgt_m : Measurable (fun q : ℝ × ℝ × Torus ↦ gtilde q.1 q.2.1 q.2.2) :=
    hg_j.stronglyMeasurable_mk.measurable
  have hft_ae : (fun q : ℝ × ℝ × Torus ↦ f q.1 q.2.1 q.2.2)
      =ᵐ[(volume.restrict (Icc 0 T)).prod (volume.prod μB)]
      fun q : ℝ × ℝ × Torus ↦ ftilde q.1 q.2.1 q.2.2 := hf_j.ae_eq_mk
  have hgt_ae : (fun q : ℝ × ℝ × Torus ↦ g q.1 q.2.1 q.2.2)
      =ᵐ[(volume.restrict (Icc 0 T)).prod (volume.prod μB)]
      fun q : ℝ × ℝ × Torus ↦ gtilde q.1 q.2.1 q.2.2 := hg_j.ae_eq_mk
  have hstep : ∀ {t₀ t₁ : ℝ}, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ T → t₁ - t₀ ≤ δ →
      (∀ s ∈ Icc 0 t₀, D s = 0) → ∀ t ∈ Icc 0 t₁, D t = 0 := by
    intro t₀ t₁ ht₀ ht01 ht₁ hlen hzero
    set S : ℝ := sSup (D '' Icc t₀ t₁)
    have hne : (D '' Icc t₀ t₁).Nonempty := ⟨D t₀, t₀, ⟨le_rfl, ht01⟩, rfl⟩
    have hbdd : BddAbove (D '' Icc t₀ t₁) :=
      ⟨2 * M, by rintro _ ⟨s, hs, rfl⟩; exact hD_bdd s ⟨ht₀.trans hs.1, hs.2.trans ht₁⟩⟩
    have hD_le_S : ∀ s ∈ Icc t₀ t₁, D s ≤ S := fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩
    have hS_nn : 0 ≤ S := le_trans ENNReal.toReal_nonneg (hD_le_S t₀ ⟨le_rfl, ht01⟩)
    set G : Set (ℝ × ℝ × Torus) :=
      {q | fputDispersion q.2.2 ^ (1 / 2 : ℝ) * |ftilde q.1 q.2.1 q.2.2| ≤ M ∧
           fputDispersion q.2.2 ^ (1 / 2 : ℝ) * |gtilde q.1 q.2.1 q.2.2| ≤ M ∧
           (q.1 ≤ t₀ → gtilde q.1 q.2.1 q.2.2 = ftilde q.1 q.2.1 q.2.2) ∧
           (t₀ ≤ q.1 ∧ q.1 ≤ t₁ →
             fputDispersion q.2.2 ^ (1 / 2 : ℝ) * |gtilde q.1 q.2.1 q.2.2 -
               ftilde q.1 q.2.1 q.2.2| ≤ S)}
    have hGm : MeasurableSet G := by
      have hw : Measurable (fun q : ℝ × ℝ × Torus ↦ fputDispersion q.2.2 ^ (1 / 2 : ℝ)) :=
        (measurable_fputDispersion.comp (measurable_snd.comp measurable_snd)).pow_const _
      have h1 : MeasurableSet {q : ℝ × ℝ × Torus |
          fputDispersion q.2.2 ^ (1 / 2 : ℝ) * |ftilde q.1 q.2.1 q.2.2| ≤ M} :=
        measurableSet_le (hw.mul (continuous_abs.measurable.comp hft_m)) measurable_const
      have h2 : MeasurableSet {q : ℝ × ℝ × Torus |
          fputDispersion q.2.2 ^ (1 / 2 : ℝ) * |gtilde q.1 q.2.1 q.2.2| ≤ M} :=
        measurableSet_le (hw.mul (continuous_abs.measurable.comp hgt_m)) measurable_const
      have h3 : MeasurableSet {q : ℝ × ℝ × Torus |
          q.1 ≤ t₀ → gtilde q.1 q.2.1 q.2.2 = ftilde q.1 q.2.1 q.2.2} := by
        rw [show {q : ℝ × ℝ × Torus | q.1 ≤ t₀ → gtilde q.1 q.2.1 q.2.2 = ftilde q.1 q.2.1 q.2.2} =
            {q : ℝ × ℝ × Torus | q.1 ≤ t₀}ᶜ ∪
              {q : ℝ × ℝ × Torus | gtilde q.1 q.2.1 q.2.2 = ftilde q.1 q.2.1 q.2.2} by
          ext q; simp [imp_iff_not_or]]
        exact (measurableSet_le measurable_fst measurable_const).compl.union
          (measurableSet_eq_fun hgt_m hft_m)
      have h4 : MeasurableSet {q : ℝ × ℝ × Torus | t₀ ≤ q.1 ∧ q.1 ≤ t₁ →
            fputDispersion q.2.2 ^ (1 / 2 : ℝ) * |gtilde q.1 q.2.1 q.2.2 - ftilde q.1 q.2.1 q.2.2| ≤
              S} := by
        rw [show {q : ℝ × ℝ × Torus | t₀ ≤ q.1 ∧ q.1 ≤ t₁ →
              fputDispersion q.2.2 ^ (1 / 2 : ℝ) *
                |gtilde q.1 q.2.1 q.2.2 - ftilde q.1 q.2.1 q.2.2| ≤ S} =
            ({q : ℝ × ℝ × Torus | t₀ ≤ q.1} ∩ {q : ℝ × ℝ × Torus | q.1 ≤ t₁})ᶜ ∪
              {q : ℝ × ℝ × Torus | fputDispersion q.2.2 ^ (1 / 2 : ℝ) *
                |gtilde q.1 q.2.1 q.2.2 - ftilde q.1 q.2.1 q.2.2| ≤ S} by
          ext q; simp [imp_iff_not_or]]
        exact ((measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst measurable_const)).compl.union
          (measurableSet_le (hw.mul (continuous_abs.measurable.comp (hgt_m.sub hft_m)))
            measurable_const)
      exact h1.inter (h2.inter (h3.inter h4))
    have hG_ae : ∀ᵐ q : ℝ × ℝ × Torus ∂((volume.restrict (Icc 0 T)).prod (volume.prod μB)),
        q ∈ G := by
      rw [Measure.ae_prod_iff_ae_ae (p := (· ∈ G)) hGm]
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        Measure.ae_ae_of_ae_prod hft_ae, Measure.ae_ae_of_ae_prod hgt_ae] with s hs hfs hgs
      have hbd_ae : ∀ {u : ℝ × Torus → ℝ} {C : ℝ}, 0 ≤ C →
          eLpNorm (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * u p) ⊤ (volume.prod μB) ≤
            ENNReal.ofReal C →
          ∀ᵐ p : ℝ × Torus ∂(volume.prod μB), fputDispersion p.2 ^ (1 / 2 : ℝ) * |u p| ≤ C :=
        fun {u C} hC hu ↦
          (ae_le_eLpNormEssSup (f := fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * u p)
            (μ := volume.prod μB)).mono fun p hp ↦ by
            have hle := (hp.trans eLpNormEssSup_le_eLpNorm_top).trans hu
            rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hC, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg _) _)] at hle
      have hf_b := hbd_ae hM (hfM s hs)
      have hg_b := hbd_ae hM (hgM s hs)
      have hdiff_b := hbd_ae (C := D s) ENNReal.toReal_nonneg (hD_ofReal s hs).symm.le
      have hdisp_pos : ∀ᵐ p : ℝ × Torus ∂(volume.prod μB), 0 < fputDispersion p.2 ^ (1 / 2 : ℝ) :=
        (Measure.quasiMeasurePreserving_snd.ae ae_fputDispersion_pos).mono fun p hp ↦
          Real.rpow_pos_of_pos hp _
      filter_upwards [hfs, hgs, hf_b, hg_b, hdiff_b, hdisp_pos] with p hfp hgp h1 h2 h3 hpos
      change f s p.1 p.2 = ftilde s p.1 p.2 at hfp
      change g s p.1 p.2 = gtilde s p.1 p.2 at hgp
      refine ⟨by rwa [← hfp], by rwa [← hgp], fun hst₀ ↦ ?_, fun hst ↦ ?_⟩
      · rw [← hfp, ← hgp]; rw [hzero s ⟨hs.1, hst₀⟩] at h3
        exact sub_eq_zero.mp (abs_eq_zero.mp
          (le_antisymm (nonpos_of_mul_nonpos_right h3 hpos) (abs_nonneg _)))
      · rw [← hfp, ← hgp]; exact h3.trans (hD_le_S s hst)
    set fhat : ℝ → ℝ → Torus → ℝ := fun s y ζ ↦ if (s, y, ζ) ∈ G then ftilde s y ζ else 0
    set ghat : ℝ → ℝ → Torus → ℝ := fun s y ζ ↦ if (s, y, ζ) ∈ G then gtilde s y ζ else 0
    have hfh_m : Measurable (fun q : ℝ × ℝ × Torus ↦ fhat q.1 q.2.1 q.2.2) :=
      Measurable.ite hGm hft_m measurable_const
    have hgh_m : Measurable (fun q : ℝ × ℝ × Torus ↦ ghat q.1 q.2.1 q.2.2) :=
      Measurable.ite hGm hgt_m measurable_const
    have hfh_ae : (fun q : ℝ × ℝ × Torus ↦ f q.1 q.2.1 q.2.2)
        =ᵐ[(volume.restrict (Icc 0 T)).prod (volume.prod μB)]
        fun q : ℝ × ℝ × Torus ↦ fhat q.1 q.2.1 q.2.2 := by
      filter_upwards [hft_ae, hG_ae] with q hq hG; simp [fhat, hG, hq]
    have hgh_ae : (fun q : ℝ × ℝ × Torus ↦ g q.1 q.2.1 q.2.2)
        =ᵐ[(volume.restrict (Icc 0 T)).prod (volume.prod μB)]
        fun q : ℝ × ℝ × Torus ↦ ghat q.1 q.2.1 q.2.2 := by
      filter_upwards [hgt_ae, hG_ae] with q hq hG; simp [ghat, hG, hq]
    have hfh_bd : ∀ s y ζ, fputDispersion ζ ^ (1 / 2 : ℝ) * |fhat s y ζ| ≤ M := fun s y ζ ↦ by
      dsimp only [fhat]; split_ifs with hG
      · exact hG.1
      · simp [hM]
    have hgh_bd : ∀ s y ζ, fputDispersion ζ ^ (1 / 2 : ℝ) * |ghat s y ζ| ≤ M := fun s y ζ ↦ by
      dsimp only [ghat]; split_ifs with hG
      · exact hG.2.1
      · simp [hM]
    have h_eq_t0 : ∀ s ≤ t₀, ∀ y ζ, ghat s y ζ = fhat s y ζ := fun s hs y ζ ↦ by
      dsimp only [ghat, fhat]; split_ifs with hG
      · exact hG.2.2.1 hs
      · rfl
    have h_diff_S : ∀ s ∈ Icc t₀ t₁, ∀ y ζ,
        fputDispersion ζ ^ (1 / 2 : ℝ) * |ghat s y ζ - fhat s y ζ| ≤ S := fun s hs y ζ ↦ by
      dsimp only [ghat, fhat]; split_ifs with hG
      · exact hG.2.2.2 hs
      · simp [hS_nn]
    have hD_le_KS : ∀ t ∈ Icc t₀ t₁, D t ≤ K * (t₁ - t₀) * S := by
      intro t ht
      have htT : t ∈ Icc 0 T := ⟨ht₀.trans ht.1, ht.2.trans ht₁⟩
      have hpt_ae : ∀ᵐ p : ℝ × Torus ∂(volume.prod μB),
          ‖fputDispersion p.2 ^ (1 / 2 : ℝ) * (g t p.1 p.2 - f t p.1 p.2)‖ ≤
            K * (t₁ - t₀) * S := by
        filter_upwards [ae_char_collision_congr hfh_ae htT,
          ae_char_collision_congr hgh_ae htT] with p hp_f hp_g
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg _) _)]
        have hdiff_duh : g t p.1 p.2 - f t p.1 p.2 =
            (∫ s in Ioc (0 : ℝ) t,
                fputCollisionOp (ghat s (p.1 - (t - s) * fputGroupVelocity p.2)) p.2 ∂volume) -
              ∫ s in Ioc (0 : ℝ) t,
                fputCollisionOp (fhat s (p.1 - (t - s) * fputGroupVelocity p.2)) p.2 ∂volume := by
          rw [hg_d t htT p.1 p.2, hf_d t htT p.1 p.2, add_sub_add_left_eq_sub,
            intervalIntegral.integral_of_le htT.1, intervalIntegral.integral_of_le htT.1,
            integral_congr_ae hp_g, integral_congr_ae hp_f]
        have hi_g := integrableOn_fputCollisionOp_char (t := t) hM hgh_m
          (fun s _ y ζ ↦ hgh_bd s y ζ) p.1 p.2
        have hi_f := integrableOn_fputCollisionOp_char (t := t) hM hfh_m
          (fun s _ y ζ ↦ hfh_bd s y ζ) p.1 p.2
        have hi_sub : IntegrableOn (fun s ↦
            fputCollisionOp (ghat s (p.1 - (t - s) * fputGroupVelocity p.2)) p.2 -
              fputCollisionOp (fhat s (p.1 - (t - s) * fputGroupVelocity p.2)) p.2) (Ioc 0 t)
            volume := hi_g.sub hi_f
        have hsub_int : g t p.1 p.2 - f t p.1 p.2 =
            ∫ s in Ioc t₀ t,
              (fputCollisionOp (ghat s (p.1 - (t - s) * fputGroupVelocity p.2)) p.2 -
                fputCollisionOp (fhat s (p.1 - (t - s) * fputGroupVelocity p.2)) p.2) ∂volume := by
          rw [hdiff_duh, ← integral_sub hi_g hi_f]
          have hdisj : Disjoint (Ioc (0 : ℝ) t₀) (Ioc t₀ t) :=
            Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt_of_ge h1.2 h2.1
          rw [(Ioc_union_Ioc_eq_Ioc ht₀ ht.1).symm,
            setIntegral_union hdisj measurableSet_Ioc
              (hi_sub.mono_set (Ioc_subset_Ioc_right ht.1))
              (hi_sub.mono_set (Ioc_subset_Ioc_left ht₀)),
            setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              rw [show ghat s (p.1 - (t - s) * fputGroupVelocity p.2) =
                fhat s (p.1 - (t - s) * fputGroupVelocity p.2) from
                funext fun ζ ↦ h_eq_t0 s hs.2 _ ζ, sub_self], zero_add]
        have habs_le : |g t p.1 p.2 - f t p.1 p.2| ≤ K * (t₁ - t₀) * S := by
          rw [hsub_int, ← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le_const (C := K * S) ?_).trans ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_eq_abs]
            set y := p.1 - (t - s) * fputGroupVelocity p.2
            exact abs_fputCollisionOp_sub_le_twelve_pi hM hS_nn
              (hgh_m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
              (hfh_m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
              (hgh_bd s y) (hfh_bd s y) (h_diff_S s ⟨hs.1.le, hs.2.trans ht.2⟩ y) p.2
          · rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith [ht.1])]
            exact (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - t₀ ≤ t₁ - t₀)
              (mul_nonneg hK hS_nn)).trans_eq (by ring)
        have hw1 : fputDispersion p.2 ^ (1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one (fputDispersion_nonneg _) (fputDispersion_le_one _) (by norm_num)
        exact (mul_le_mul hw1 habs_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hgm : AEStronglyMeasurable
          (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * (g t p.1 p.2 - f t p.1 p.2))
          (volume.prod μB) :=
        ((measurable_fputDispersion.comp measurable_snd).pow_const _).aestronglyMeasurable.mul
          ((hg_s t htT).sub (hf_s t htT))
      have heLp : eLpNorm (fun p : ℝ × Torus ↦
          fputDispersion p.2 ^ (1 / 2 : ℝ) * (g t p.1 p.2 - f t p.1 p.2)) ⊤ (volume.prod μB) ≤
          ENNReal.ofReal (K * (t₁ - t₀) * S) := by
        simpa using eLpNorm_le_of_ae_bound (p := ⊤) hgm hpt_ae
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hK (by linarith)) hS_nn))
    have hS_le : S ≤ K * (t₁ - t₀) * S :=
      csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact hD_le_KS t ht)
    have hKδ : K * (t₁ - t₀) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hlen hK).trans (by
      dsimp only [δ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith)
    have hS0 : S = 0 := by
      linarith [mul_le_mul_of_nonneg_right hKδ hS_nn]
    intro t ht
    rcases le_or_gt t t₀ with hle | hgt
    · exact hzero t ⟨ht.1, hle⟩
    · exact le_antisymm ((hD_le_S t ⟨hgt.le, ht.2⟩).trans_eq hS0) ENNReal.toReal_nonneg
  have hind : ∀ k : ℕ, ∀ t ∈ Icc 0 (min T (k * δ)), D t = 0 := by
    intro k; induction k with
    | zero =>
      intro t ht
      have ht0 : t = 0 := le_antisymm (ht.2.trans (by simp [min_eq_right hT])) ht.1
      subst ht0
      dsimp only [D]
      rw [show (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * (g 0 p.1 p.2 -
        f 0 p.1 p.2)) =
        0 by ext p; simp [hf_0, hg_0], eLpNorm_zero, ENNReal.toReal_zero]
    | succ k ih =>
      refine hstep (le_min hT (by positivity))
        (min_le_min_left T (by push_cast; linarith [hδ])) (min_le_left _ _) ?_ ih
      rcases le_total T (k * δ) with h1 | h1
      · rw [min_eq_left h1, min_eq_left (h1.trans (by push_cast; linarith [hδ])), sub_self]
        exact hδ.le
      · rw [min_eq_right h1]
        have h2 : min T (((k + 1 : ℕ) : ℝ) * δ) ≤ ((k + 1 : ℕ) : ℝ) * δ := min_le_right _ _
        push_cast at h2 ⊢; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
  have hTk : T ≤ (k : ℝ) * δ := ((div_lt_iff₀ hδ).mp hk).le
  intro t ht
  have hDt0 : D t = 0 := hind k t ⟨ht.1, by rw [min_eq_left hTk]; exact ht.2⟩
  have heLp0 : eLpNorm (fun p : ℝ × Torus ↦
      fputDispersion p.2 ^ (1 / 2 : ℝ) * (g t p.1 p.2 - f t p.1 p.2)) ⊤ (volume.prod μB) = 0 := by
    rw [← hD_ofReal t ht, hDt0, ENNReal.ofReal_zero]
  have hdisp_pos : ∀ᵐ p : ℝ × Torus ∂(volume.prod μB), 0 < fputDispersion p.2 ^ (1 / 2 : ℝ) :=
    (Measure.quasiMeasurePreserving_snd.ae ae_fputDispersion_pos).mono fun _ hp ↦
      Real.rpow_pos_of_pos hp _
  filter_upwards [(eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp heLp0, hdisp_pos] with p hp hpos
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hpos.ne')

end Uniqueness

/-! ### 2. Main Unconditional $\varepsilon^{-4}$-Lifespan Theorem -/

section MainTheorem

/-- **Unconditional $\varepsilon^{-4}$-lifespan local well-posedness for the spatially inhomogeneous
kinetic FPUT equation** (Section 8.1, Theorem 9 of `arXiv:2606.01358v1`), proved under standard
Lean axioms via Picard iteration in `InhomDispBound`, characteristic-ODE lift from a clean
measurable initial representative, and weighted-$L^\infty$ uniqueness. -/
theorem exists_inhomogeneousFputSolutionOn_quartic_lifespan :
    ∃ ε₀ c₀ C₀ : ℝ, 0 < ε₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧
      ∀ (F : ℝ → AddCircle (2 * Real.pi) → ℝ) (ε : ℝ),
        AEStronglyMeasurable (Function.uncurry F) (volume.prod brillouinMeasure) →
        0 < ε → ε < ε₀ → inhomogeneousInitialENorm F ≤ ENNReal.ofReal ε →
        let T := c₀ * ε ^ (-4 : ℝ)
        0 < T ∧
          ∃ f : ℝ → ℝ → AddCircle (2 * Real.pi) → ℝ,
            IsInhomogeneousFputSolutionOn F f T ∧
            (∀ g, IsInhomogeneousFputSolutionOn F g T →
              (∃ M : ℝ, ∀ t ∈ Icc 0 T,
                eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦
                  fputDispersion p.2 ^ (1 / 2 : ℝ) * g t p.1 p.2)
                  ⊤ (volume.prod brillouinMeasure) ≤ ENNReal.ofReal M) →
              ∀ t ∈ Icc 0 T,
                Function.uncurry (g t) =ᵐ[volume.prod brillouinMeasure] Function.uncurry (f t)) ∧
            ∀ t ∈ Icc 0 T, inhomogeneousSolutionENorm f t ≤ ENNReal.ofReal (C₀ * ε) := by
  set A : ℝ := 6 * inhomTrilConst * (2 * inhomLinConst) ^ 2
  have hA : 0 < A := mul_pos (mul_pos (by norm_num) inhomTrilConst_pos)
    (pow_pos (mul_pos zero_lt_two inhomLinConst_pos) 2)
  set c₀ : ℝ := 1 / (2 * A ^ 2); have hc₀ : 0 < c₀ := by positivity
  set ε₀ : ℝ := min 1 (c₀ ^ (1 / 4 : ℝ))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos hc₀ _)
  set C₀ : ℝ := 6 * inhomLinConst; have hC₀ : 0 < C₀ := mul_pos (by norm_num) inhomLinConst_pos
  refine ⟨ε₀, c₀, C₀, hε₀, hc₀, hC₀, fun F ε hF hε hε_lt hnorm ↦ ?_⟩
  set T : ℝ := c₀ * ε ^ (-4 : ℝ)
  have hT_pos : 0 < T := mul_pos hc₀ (Real.rpow_pos_of_pos hε _)
  set R : ℝ := 2 * inhomLinConst * ε
  have hR_pos : 0 < R := mul_pos (mul_pos zero_lt_two inhomLinConst_pos) hε
  have hT_ge_one : 1 ≤ T := by
    have hpow4 : ε ^ (4 : ℝ) ≤ c₀ := by
      have h1 := Real.rpow_le_rpow hε.le (hε_lt.le.trans (min_le_right _ _))
        (by norm_num : (0 : ℝ) ≤ 4)
      rwa [← Real.rpow_mul hc₀.le, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one] at h1
    rw [show T = c₀ * (ε ^ (4 : ℝ))⁻¹ from by dsimp only [T]; rw [Real.rpow_neg hε.le]]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hε 4)).mpr (by simpa using hpow4)
  have hsqrt_le : Real.sqrt (1 + T) ≤ (1 / A) * ε ^ (-2 : ℝ) := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, (by linarith : 1 + T ≤ 2 * T).trans_eq ?_⟩
    have h2c : 2 * c₀ = 1 / A ^ 2 := by dsimp only [c₀]; field_simp [hA.ne']
    have hε4 : (ε ^ (-2 : ℝ)) ^ 2 = ε ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le]; norm_num
    calc 2 * T = (2 * c₀) * ε ^ (-4 : ℝ) := by dsimp only [T]; ring
      _ = (1 / A ^ 2) * (ε ^ (-2 : ℝ)) ^ 2 := by rw [h2c, hε4]
      _ = ((1 / A) * ε ^ (-2 : ℝ)) ^ 2 := by ring
  have hsmall : inhomTrilConst * Real.sqrt (1 + T) * R ^ 2 ≤ 1 / 6 := by
    have hε0 : ε ^ (-2 : ℝ) * ε ^ 2 = 1 := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε]; norm_num
    calc inhomTrilConst * Real.sqrt (1 + T) * R ^ 2
        ≤ inhomTrilConst * ((1 / A) * ε ^ (-2 : ℝ)) * R ^ 2 := by
          gcongr; exact inhomTrilConst_pos.le
      _ = (inhomTrilConst * (2 * inhomLinConst) ^ 2 / A) * (ε ^ (-2 : ℝ) * ε ^ 2) := by
          dsimp only [R]; ring
      _ = 1 / 6 := by
          rw [hε0, mul_one]; dsimp only [A]
          field_simp [inhomTrilConst_pos.ne', inhomLinConst_pos.ne']
  obtain ⟨F₀, _, hF₀_ae, hF₀_bd⟩ := exists_clean_initial_rep hF hε hnorm
  have hlin : InhomDispBound T (fun t ↦ freePhononTransport t F₀) (R / 2) := by
    simpa only [show R / 2 = inhomLinConst * ε by dsimp only [R]; ring] using hF₀_bd T hT_pos.le
  obtain ⟨f₀, hf₀_bd, hf₀_init, hf₀_duh⟩ :=
    exists_clean_picard_solution hT_pos.le hR_pos hlin hsmall
  obtain ⟨f, hf_sol, hf_enorm⟩ := lift_clean_solution hF₀_ae hf₀_bd hf₀_init hf₀_duh
  have hf_C₀ : ∀ t ∈ Icc 0 T, inhomogeneousSolutionENorm f t ≤ ENNReal.ofReal (C₀ * ε) :=
    fun t ht ↦ by simpa only [show 3 * R = C₀ * ε by dsimp only [R, C₀]; ring] using hf_enorm t ht
  have hf_linf : ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      eLpNorm (fun p : ℝ × Torus ↦ fputDispersion p.2 ^ (1 / 2 : ℝ) * f t p.1 p.2) ⊤
        (volume.prod μB) ≤ ENNReal.ofReal M :=
    ⟨C₀ * ε, fun t ht ↦ by
      have h1 := hf_C₀ t ht; rw [inhomogeneousSolutionENorm_def] at h1
      exact (le_self_add.trans le_self_add).trans h1⟩
  exact ⟨hT_pos, f, hf_sol, fun g hg hg_bd ↦
    eq_ae_of_isInhomogeneousFputSolutionOn_of_weightedLinfty_bdd hT_pos.le hf_sol hg hf_linf hg_bd,
    hf_C₀⟩

end MainTheorem

end Papers.arxiv_2606_01358

end
end
