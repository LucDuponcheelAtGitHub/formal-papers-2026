module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "Asymptotic Signal Subspace
   Recovery in Softmax Attention Models", arXiv:2606.22406 (v2),
   https://arxiv.org/abs/2606.22406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2606_22406.StochasticBounds

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic

/-!
# Martingale Array Convergence and Remainder Summability Bounds

Formalizes the stochastic approximation martingale and remainder estimates in Section 4.3
(Lemmas 8–9, `AttentionLearningv6.tex:273-284`) of Lan V. Truong, *Asymptotic Signal Subspace
Recovery in Softmax Attention Models* (`arXiv:2606.22406v2`), building on the moment bounds,
Taylor expansion, and drift regularity proved in `Papers/arxiv_2606_22406/StochasticBounds.lean`:

1. **Lemma 8**: Martingale-difference structure of projected gradient
   innovations (`isMartingaleDifference_sgaMartingaleDiff`), `O(d⁴)` second-moment bound
   (`memLp_and_integral_norm_sq_sgaMartingaleDiff_le`), almost sure convergence of
   `∑_{k < n} η_k • M_{k+1}` (`ae_tendsto_sgaMartingaleSum`), and the Kushner–Clark tail-window
   noise property (`ae_isKushnerClarkNoise_sgaMartingaleDiff`).
2. **Lemma 9**: Almost sure absolute summability of Taylor projection
   remainders (`ae_summable_norm_sgaRemainder`) and Kushner–Clark negligibility of
   `η_k⁻¹ • r_k` (`ae_isKushnerClarkNoise_inv_smul_sgaRemainder`).

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 4.3 & Section 7.8 (Lemma 8, lines 273–275, 1231–1268): `sgaMartingaleDiff`,
    `stronglyMeasurable_sgaIterate`, `isMartingaleDifference_sgaMartingaleDiff`,
    `memLp_and_integral_norm_sq_sgaMartingaleDiff_le`, `isRobbinsMonroStepSize_div_dim_sq`,
    `ae_tendsto_sgaMartingaleSum`, `ae_isKushnerClarkNoise_sgaMartingaleDiff`.
  - Section 4.3 & Section 7.9 (Lemma 9, lines 279–284, 1269–1294):
    `ae_summable_norm_sgaRemainder`, `ae_isKushnerClarkNoise_inv_smul_sgaRemainder`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Martingale Array Convergence Bounds (Lemma 8) -/

section Lemma8

private lemma IsTokenNoise.aemeasurable {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) :
    AEMeasurable z P :=
  aemeasurable_pi_iff.mpr fun i ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun c ↦ ((hz.1 i).1 c).aemeasurable)

private lemma continuous_maxTokenNorm {d L : ℕ} [NeZero L] :
    Continuous (maxTokenNorm : (Fin L → EuclideanSpace ℝ (Fin d)) → ℝ) := by
  rw [show (maxTokenNorm : (Fin L → EuclideanSpace ℝ (Fin d)) → ℝ) =
      fun X ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖X j‖) from
    funext fun X ↦ maxTokenNorm_def X]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
    continuous_norm.comp (continuous_apply j)

/-- Projected empirical gradient innovation at step `k`:
`M_{k+1} = (I_d - q_k q_kᵀ) g(q_k, X_{k+1}) - H_{d, X_{k+1}}(q_k)`. -/
@[expose] noncomputable def sgaMartingaleDiff {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (β : ℝ) (η : ℕ → ℝ) (Xseq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d))
    (q₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let qk := sgaIterate β η Xseq q₀ k ω
  tangentProj qk (empiricalGradient β qk (Xseq (k + 1) ω)) -
    driftField P β (Xseq (k + 1)) qk

lemma sgaMartingaleDiff_def {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (η : ℕ → ℝ) (Xseq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d))
    (q₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    sgaMartingaleDiff P β η Xseq q₀ k ω =
      tangentProj (sgaIterate β η Xseq q₀ k ω)
        (empiricalGradient β (sgaIterate β η Xseq q₀ k ω) (Xseq (k + 1) ω)) -
      driftField P β (Xseq (k + 1)) (sgaIterate β η Xseq q₀ k ω) := rfl

private lemma measurable_sphereProj {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      sphereProj p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ sphereProj p.1 p.2) =
      fun p ↦ if p.2 = 0 then p.1 else (‖p.2‖)⁻¹ • p.2 from
    funext fun p ↦ sphereProj_def p.1 p.2]
  exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_fst
    (((measurable_norm.comp measurable_snd).inv).smul measurable_snd)

private lemma measurable_sgaStep {d L : ℕ} [NeZero L] (β η : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d)) ↦
      sgaStep β η p.2 p.1) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d)) ↦
      sgaStep β η p.2 p.1) = fun p ↦ sphereProj p.1 (p.1 + η • empiricalGradient β p.1 p.2) from
    funext fun p ↦ sgaStep_def β η p.2 p.1]
  exact measurable_sphereProj.comp (measurable_fst.prodMk
    (measurable_fst.add
      ((continuous_empiricalGradient (d := d) (L := L) β).measurable.const_smul η)))

private lemma continuous_tangentProj_empiricalGradient {d L : ℕ} [NeZero L] (β : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d)) ↦
      tangentProj p.1 (empiricalGradient β p.1 p.2)) := by
  let P0 := EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d))
  rw [show (fun p : P0 ↦ tangentProj p.1 (empiricalGradient β p.1 p.2)) =
      fun p ↦ empiricalGradient β p.1 p.2 - inner ℝ p.1 (empiricalGradient β p.1 p.2) • p.1 from
    funext fun p ↦ tangentProj_def p.1 (empiricalGradient β p.1 p.2)]
  have hg := continuous_empiricalGradient (d := d) (L := L) β
  exact hg.sub ((Continuous.inner (𝕜 := ℝ) continuous_fst hg).smul continuous_fst)

/-- Each discrete iterate `q_k = sgaIterate β η Xseq q₀ k` is strongly `ℱ k`-measurable. -/
theorem stronglyMeasurable_sgaIterate {d L : ℕ} [NeZero L] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (β : ℝ) (η : ℕ → ℝ)
    {Xseq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Xseq (k + 1)))
    (q₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (sgaIterate β η Xseq q₀ k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have hqk : StronglyMeasurable[ℱ (k + 1)] (sgaIterate β η Xseq q₀ k) :=
      ih.mono (ℱ.mono (Nat.le_succ k))
    have hm : StronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d)) ↦
          sgaStep β (η k) p.2 p.1) :=
      (measurable_sgaStep (d := d) (L := L) β (η k)).stronglyMeasurable
    exact hm.comp_measurable (hqk.prodMk (hX_meas k)).measurable

private lemma condExp_comp_of_indep {Ω E₁ E₂ F : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E₁} (hX : Measurable[m] X)
    {Y : Ω → E₂} (hY : Measurable Y)
    (hind : Indep (MeasurableSpace.comap Y inferInstance) m P)
    {f : E₁ × E₂ → F} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    P[fun ω ↦ f (X ω, Y ω) | m] =ᵐ[P] fun ω ↦ ∫ ω', f (X ω, Y ω') ∂P := by
  have hY_map : ∀ x : E₁, ∫ ω', f (x, Y ω') ∂P = ∫ y, f (x, y) ∂(P.map Y) := fun x ↦
    (integral_map hY.aemeasurable
      (hf.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
  have h_uncurry : StronglyMeasurable (Function.uncurry fun x y ↦ f (x, y)) := by
    rwa [show (Function.uncurry fun x y ↦ f (x, y)) = f from Function.uncurry_curry f]
  have hg_meas : StronglyMeasurable[m] (fun ω ↦ ∫ ω', f (X ω, Y ω') ∂P) := by
    rw [show (fun ω ↦ ∫ ω', f (X ω, Y ω') ∂P) = (fun x : E₁ ↦ ∫ y, f (x, y) ∂(P.map Y)) ∘ X from
      funext fun ω ↦ hY_map (X ω)]
    exact h_uncurry.integral_prod_right.comp_measurable hX
  have hXm : Measurable X := hX.mono hm le_rfl
  have hXY_ind : IndepFun X Y P := (indep_of_indep_of_le_right hind hX.comap_le).symm
  have hXY_map : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hXY_ind.map_prod_eq_prod_map_map hXm.aemeasurable hY.aemeasurable
  have hf_prod_int : Integrable f ((P.map X).prod (P.map Y)) := by
    rw [← hXY_map]
    exact (integrable_map_measure hf.aestronglyMeasurable (hXm.prodMk hY).aemeasurable).mpr hf_int
  have hg_int : Integrable (fun ω ↦ ∫ ω', f (X ω, Y ω') ∂P) P := by
    rw [show (fun ω ↦ ∫ ω', f (X ω, Y ω') ∂P) = (fun x : E₁ ↦ ∫ y, f (x, y) ∂(P.map Y)) ∘ X from
      funext fun ω ↦ hY_map (X ω)]
    exact (integrable_map_measure h_uncurry.integral_prod_right.aestronglyMeasurable
      hXm.aemeasurable).mp hf_prod_int.integral_prod_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    hg_meas.aestronglyMeasurable).symm
  let Z : Ω → ℝ × E₁ := fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω, X ω)
  have hZ_m : Measurable[m] Z := (measurable_const.indicator hs).prodMk hX
  have hZm : Measurable Z := hZ_m.mono hm le_rfl
  have hZY_ind : IndepFun Z Y P := (indep_of_indep_of_le_right hind hZ_m.comap_le).symm
  have hZY_map : P.map (fun ω ↦ (Z ω, Y ω)) = (P.map Z).prod (P.map Y) :=
    hZY_ind.map_prod_eq_prod_map_map hZm.aemeasurable hY.aemeasurable
  let G : (ℝ × E₁) × E₂ → F := fun p ↦ p.1.1 • f (p.1.2, p.2)
  have hG_meas : StronglyMeasurable G :=
    (measurable_fst.comp measurable_fst).stronglyMeasurable.smul
      (hf.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hG_comp_int : Integrable (fun ω ↦ G (Z ω, Y ω)) P := by
    refine hf_int.norm.mono'
      (hG_meas.comp_measurable (hZm.prodMk hY)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    dsimp only [G, Z]; by_cases hω : ω ∈ s <;> simp [hω]
  have hG_prod_int : Integrable G ((P.map Z).prod (P.map Y)) := by
    rw [← hZY_map]
    exact (integrable_map_measure hG_meas.aestronglyMeasurable
      (hZm.prodMk hY).aemeasurable).mpr hG_comp_int
  have hLHS : ∫ ω in s, (∫ ω', f (X ω, Y ω') ∂P) ∂P =
      ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω • (∫ ω', f (X ω, Y ω') ∂P) ∂P := by
    rw [← integral_indicator (hm s hs)]
    congr 1; ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  have hRHS : ∫ ω in s, f (X ω, Y ω) ∂P = ∫ ω, G (Z ω, Y ω) ∂P := by
    rw [← integral_indicator (hm s hs)]
    congr 1; ext ω; dsimp only [G, Z]; by_cases hω : ω ∈ s <;> simp [hω]
  rw [hLHS, hRHS, show ∫ ω, G (Z ω, Y ω) ∂P = ∫ p, G p ∂((P.map Z).prod (P.map Y)) from by
    rw [← hZY_map, integral_map (hZm.prodMk hY).aemeasurable hG_meas.aestronglyMeasurable],
    integral_prod G hG_prod_int]
  simp_rw [show ∀ z : ℝ × E₁, ∫ y, G (z, y) ∂(P.map Y) = z.1 • ∫ y, f (z.2, y) ∂(P.map Y) from
    fun z ↦ integral_smul z.1 (fun y ↦ f (z.2, y))]
  have houter_meas : StronglyMeasurable (fun z : ℝ × E₁ ↦ z.1 • ∫ y, f (z.2, y) ∂(P.map Y)) :=
    measurable_fst.stronglyMeasurable.smul
      (h_uncurry.integral_prod_right.comp_measurable measurable_snd)
  rw [integral_map hZm.aemeasurable houter_meas.aestronglyMeasurable]
  congr 1; ext ω; dsimp only [Z]; rw [hY_map (X ω)]

private lemma driftField_eq_integral_tangentProj {d L : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (β : ℝ)
    {Y : Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ q : EuclideanSpace ℝ (Fin d),
      HasGradientAt (populationObjective P β Y) (∫ ω', empiricalGradient β q (Y ω') ∂P) q)
    (hint : ∀ q : EuclideanSpace ℝ (Fin d), Integrable (fun ω' ↦ empiricalGradient β q (Y ω')) P)
    (q : EuclideanSpace ℝ (Fin d)) :
    driftField P β Y q = ∫ ω', tangentProj q (empiricalGradient β q (Y ω')) ∂P := by
  rw [driftField_def, (hdiff q).gradient]
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ q).smulRight q
  have hT_apply : ∀ w : EuclideanSpace ℝ (Fin d), T w = tangentProj q w := fun w ↦ by
    rw [tangentProj_def]; simp [T]
  have hcomm := T.integral_comp_comm (hint q)
  simp only [hT_apply] at hcomm
  exact hcomm.symm

private lemma stronglyMeasurable_driftField {d L : ℕ} [NeZero L] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (β : ℝ)
    {Y : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hY : Measurable Y)
    (hdrift_eq : ∀ q : EuclideanSpace ℝ (Fin d),
      driftField P β Y q = ∫ ω', tangentProj q (empiricalGradient β q (Y ω')) ∂P) :
    StronglyMeasurable (driftField P β Y) := by
  let Φ : EuclideanSpace ℝ (Fin d) → (Fin L → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun q y ↦ tangentProj q (empiricalGradient β q y)
  have hΦ_cont : Continuous (Function.uncurry Φ) :=
    continuous_tangentProj_empiricalGradient (d := d) (L := L) β
  rw [show driftField P β Y = fun q ↦ ∫ y, Φ q y ∂(P.map Y) from funext fun q ↦ by
    rw [hdrift_eq q]
    exact (integral_map hY.aemeasurable
      (hΦ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).symm]
  exact hΦ_cont.stronglyMeasurable.integral_prod_right

private lemma condExp_tangentProj_sgaIterate {d L : ℕ} [NeZero L] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (β : ℝ) (η : ℕ → ℝ) {Xseq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_ind : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) P)
    (hdrift_eq : ∀ k q, driftField P β (Xseq (k + 1)) q =
      ∫ ω', tangentProj q (empiricalGradient β q (Xseq (k + 1) ω')) ∂P)
    (q₀ : EuclideanSpace ℝ (Fin d))
    (hint_M : ∀ k, Integrable (fun ω ↦
      tangentProj (sgaIterate β η Xseq q₀ k ω)
        (empiricalGradient β (sgaIterate β η Xseq q₀ k ω) (Xseq (k + 1) ω))) P)
    (k : ℕ) :
    P[fun ω ↦ tangentProj (sgaIterate β η Xseq q₀ k ω)
        (empiricalGradient β (sgaIterate β η Xseq q₀ k ω) (Xseq (k + 1) ω)) | ℱ k] =ᵐ[P]
      fun ω ↦ driftField P β (Xseq (k + 1)) (sgaIterate β η Xseq q₀ k ω) := by
  let Φ : EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun p ↦ tangentProj p.1 (empiricalGradient β p.1 p.2)
  have hΦ_sm : StronglyMeasurable Φ :=
    (continuous_tangentProj_empiricalGradient (d := d) (L := L) β).stronglyMeasurable
  have hX_top : Measurable[mΩ] (Xseq (k + 1)) :=
    ((hX_meas k).measurable).mono (ℱ.le (k + 1)) le_rfl
  have hqk_m : Measurable[ℱ k] (sgaIterate β η Xseq q₀ k) :=
    (stronglyMeasurable_sgaIterate β η hX_meas q₀ k).measurable
  have hcond := condExp_comp_of_indep (ℱ.le k) hqk_m hX_top
    (hX_ind k) hΦ_sm (hint_M k)
  filter_upwards [hcond] with ω hω
  dsimp only [Φ] at hω
  rw [hω, hdrift_eq k _]

/-- **Lemma 8 (martingale-difference property)**: if `Xseq (k + 1)` is
`ℱ (k + 1)`-measurable, independent of `ℱ k`, and has gradient equal to the expectation of the
empirical gradient, then `sgaMartingaleDiff P β η Xseq q₀` is a martingale-difference sequence
with respect to `(ℱ, P)`. -/
theorem isMartingaleDifference_sgaMartingaleDiff {d L : ℕ} [NeZero L] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (β : ℝ) (η : ℕ → ℝ) {Xseq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_ind : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) P)
    (hgrad : ∀ k q, HasGradientAt (populationObjective P β (Xseq (k + 1)))
      (∫ ω', empiricalGradient β q (Xseq (k + 1) ω') ∂P) q)
    (hint_g : ∀ k q, Integrable (fun ω' ↦ empiricalGradient β q (Xseq (k + 1) ω')) P)
    (q₀ : EuclideanSpace ℝ (Fin d))
    (hint_M : ∀ k, Integrable (fun ω ↦
      tangentProj (sgaIterate β η Xseq q₀ k ω)
        (empiricalGradient β (sgaIterate β η Xseq q₀ k ω) (Xseq (k + 1) ω))) P) :
    MeasureTheory.IsMartingaleDifference (sgaMartingaleDiff P β η Xseq q₀) ℱ P := by
  rw [MeasureTheory.isMartingaleDifference_iff]
  have hΦ_cont := continuous_tangentProj_empiricalGradient (d := d) (L := L) β
  have hdrift_eq : ∀ k q, driftField P β (Xseq (k + 1)) q =
      ∫ ω', tangentProj q (empiricalGradient β q (Xseq (k + 1) ω')) ∂P := fun k q ↦
    driftField_eq_integral_tangentProj β (hgrad k) (hint_g k) q
  have hsm_drift : ∀ k, StronglyMeasurable (driftField P β (Xseq (k + 1))) := fun k ↦
    stronglyMeasurable_driftField β (((hX_meas k).measurable).mono (ℱ.le (k + 1)) le_rfl)
      (hdrift_eq k)
  have hcond_step : ∀ k, P[fun ω ↦ tangentProj (sgaIterate β η Xseq q₀ k ω)
        (empiricalGradient β (sgaIterate β η Xseq q₀ k ω) (Xseq (k + 1) ω)) | ℱ k] =ᵐ[P]
      fun ω ↦ driftField P β (Xseq (k + 1)) (sgaIterate β η Xseq q₀ k ω) :=
    condExp_tangentProj_sgaIterate β η hX_meas hX_ind hdrift_eq q₀ hint_M
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hqk : StronglyMeasurable[ℱ (k + 1)] (sgaIterate β η Xseq q₀ k) :=
      (stronglyMeasurable_sgaIterate β η hX_meas q₀ k).mono (ℱ.mono (Nat.le_succ k))
    exact (hΦ_cont.stronglyMeasurable.comp_measurable (hqk.prodMk (hX_meas k)).measurable).sub
      ((hsm_drift k).comp_measurable hqk.measurable)
  · exact (hint_M k).sub (integrable_condExp.congr (hcond_step k))
  · have hdrift_int : Integrable (fun ω ↦
        driftField P β (Xseq (k + 1)) (sgaIterate β η Xseq q₀ k ω)) P :=
      integrable_condExp.congr (hcond_step k)
    have hdrift_meas : StronglyMeasurable[ℱ k] (fun ω ↦
        driftField P β (Xseq (k + 1)) (sgaIterate β η Xseq q₀ k ω)) :=
      (hsm_drift k).comp_measurable (stronglyMeasurable_sgaIterate β η hX_meas q₀ k).measurable
    change P[(fun ω ↦ tangentProj (sgaIterate β η Xseq q₀ k ω)
          (empiricalGradient β (sgaIterate β η Xseq q₀ k ω) (Xseq (k + 1) ω))) -
        (fun ω ↦ driftField P β (Xseq (k + 1)) (sgaIterate β η Xseq q₀ k ω)) | ℱ k] =ᵐ[P] 0
    filter_upwards [condExp_sub (hint_M k) hdrift_int (ℱ k), hcond_step k,
      (condExp_of_stronglyMeasurable (ℱ.le k) hdrift_meas hdrift_int).eventuallyEq]
      with ω hsub hc1 hc2
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub hc1 hc2 ⊢
    rw [hsub, hc1, hc2, sub_self]

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) P)
    (hf1 : Integrable f P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set m := ∫ ω, f ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hlin : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ f ω ^ 2 - (2 * m * f ω - m ^ 2) :=
    funext fun _ ↦ by ring
  have hsub_int : Integrable (fun ω ↦ 2 * m * f ω - m ^ 2) P :=
    (hf1.const_mul (2 * m)).sub (integrable_const (m ^ 2))
  rw [hlin, integral_sub hf2 hsub_int,
    integral_sub (hf1.const_mul (2 * m)) (integrable_const (m ^ 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  dsimp only [m] at hnonneg; linarith

private lemma integrable_cube_of_integrable_pow_six {d L : ℕ} [NeZero L] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) (θ : ℝ) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ ≤ 1) :
    Integrable (fun ω ↦ (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 3) P := by
  have hint6 := hz.integrable_maxTokenNorm_pow_six hv θ hξ
  have hX_ae : AEMeasurable (fun ω ↦ tokenMatrix v θ ξ (z ω)) P :=
    (continuous_pi fun i ↦ continuous_const.add (continuous_apply i)).measurable.comp_aemeasurable
      hz.aemeasurable
  have hmeas3 : AEStronglyMeasurable (fun ω ↦ (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 3) P :=
    ((continuous_maxTokenNorm.pow 3).measurable.comp_aemeasurable hX_ae).aestronglyMeasurable
  refine (hint6.add (integrable_const (1 : ℝ))).mono' hmeas3 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (maxTokenNorm_nonneg _) 3)]
  dsimp only [Pi.add_apply]
  have hx := pow_nonneg (maxTokenNorm_nonneg (tokenMatrix v θ ξ (z ω))) 3
  nlinarith [sq_nonneg ((maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 3 - 1),
    show ((maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 3) ^ 2 =
      (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 6 by ring]

/-- **Lemma 8 (`O(d⁴)` second-moment bound for `M_{k+1}`)**: under the token
noise model `X_{k+1} = tokenMatrix v θ ξ (z_{k+1})` with `‖q_0‖ = 1`, each martingale difference
`M_{k+1}` belongs to `L²(P)` with `𝔼[‖M_{k+1}‖²] ≤ 2048 B² (Θ⁶ + 15 L) d⁴`. -/
theorem memLp_and_integral_norm_sq_sgaMartingaleDiff_le {d L : ℕ} [NeZero L] (hd : 1 ≤ d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (β B θ Θ : ℝ) (hβ : |β| ≤ B) (hθ : |θ| ≤ Θ)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
    {zSeq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ k, IsTokenNoise P (zSeq (k + 1)))
    (η : ℕ → ℝ)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)))
    {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : ℕ) :
    let Xseq := fun n ω ↦ tokenMatrix v θ ξ (zSeq n ω)
    MeasureTheory.MemLp (sgaMartingaleDiff P β η Xseq q₀ k) 2 P ∧
      ∫ ω, ‖sgaMartingaleDiff P β η Xseq q₀ k ω‖ ^ 2 ∂P ≤
        2048 * B ^ 2 * (Θ ^ 6 + 15 * (L : ℝ)) * (d : ℝ) ^ 4 := by
  intro Xseq
  have hX_meas' : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Xseq (j + 1)) := hX_meas
  have hqk_meas := stronglyMeasurable_sgaIterate β η hX_meas' q₀ k
  have hqk_ae : AEStronglyMeasurable (sgaIterate β η Xseq q₀ k) P :=
    (hqk_meas.mono (ℱ.le k)).aestronglyMeasurable
  have hqk_sph := sgaIterate_mem_sphere β η Xseq hq₀ k
  have hX_top : Measurable (Xseq (k + 1)) := ((hX_meas' k).measurable).mono (ℱ.le (k + 1)) le_rfl
  have hX_ae : AEMeasurable (Xseq (k + 1)) P := hX_top.aemeasurable
  have hint6 := (hz k).integrable_maxTokenNorm_pow_six hv θ hξ
  have hint3 := integrable_cube_of_integrable_pow_six (hz k) hv θ hξ
  have hgrad := hasGradientAt_populationObjective_of_integrable β hX_ae hint3
  have hint_g := integrable_empiricalGradient_const β hX_ae hint3
  have hdrift_eq := driftField_eq_integral_tangentProj β hgrad hint_g
  have hsm_drift := stronglyMeasurable_driftField β hX_top hdrift_eq
  have hM_meas : AEStronglyMeasurable (sgaMartingaleDiff P β η Xseq q₀ k) P :=
    (((continuous_tangentProj_empiricalGradient β).measurable.comp_aemeasurable
      (hqk_ae.aemeasurable.prodMk hX_ae)).aestronglyMeasurable).sub
      (hsm_drift.aestronglyMeasurable.comp_aemeasurable hqk_ae.aemeasurable)
  let c : ℝ := ∫ ω', 4 * |β| * (maxTokenNorm (Xseq (k + 1) ω')) ^ 3 ∂P
  have hpt_norm : ∀ ω, ‖sgaMartingaleDiff P β η Xseq q₀ k ω‖ ≤
      4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3 + c := fun ω ↦ by
    rw [sgaMartingaleDiff_def]
    set qk := sgaIterate β η Xseq q₀ k ω
    have hq_norm : ‖qk‖ = 1 := mem_sphere_zero_iff_norm.mp (hqk_sph ω)
    have h1 : ‖tangentProj qk (empiricalGradient β qk (Xseq (k + 1) ω))‖ ≤
        4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3 :=
      (norm_tangentProj_le hq_norm _).trans (norm_empiricalGradient_le β qk _)
    have h2 : ‖driftField P β (Xseq (k + 1)) qk‖ ≤ c := by
      rw [hdrift_eq qk]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono ?_ (hint3.const_mul (4 * |β|)) fun ω' ↦ ?_
      · let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
          ContinuousLinearMap.id ℝ _ - (innerSL ℝ qk).smulRight qk
        have hint_tp : Integrable (fun ω' ↦ T (empiricalGradient β qk (Xseq (k + 1) ω'))) P :=
          T.integrable_comp (hint_g qk)
        have hT_eq : ∀ ω', tangentProj qk (empiricalGradient β qk (Xseq (k + 1) ω')) =
            T (empiricalGradient β qk (Xseq (k + 1) ω')) := fun _ ↦ by
          rw [tangentProj_def]; simp [T]
        simpa only [hT_eq] using hint_tp.norm
      · exact (norm_tangentProj_le hq_norm _).trans (norm_empiricalGradient_le β qk _)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hpt_sq : ∀ ω, ‖sgaMartingaleDiff P β η Xseq q₀ k ω‖ ^ 2 ≤
      2 * ((4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3) ^ 2 + c ^ 2) := fun ω ↦ by
    have h0 : 0 ≤ ‖sgaMartingaleDiff P β η Xseq q₀ k ω‖ := norm_nonneg _
    have hle := hpt_norm ω
    nlinarith [sq_nonneg (4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3 - c)]
  have hint1 : Integrable (fun ω ↦ (4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3) ^ 2) P := by
    rw [show (fun ω ↦ (4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3) ^ 2) =
        fun ω ↦ 16 * β ^ 2 * (maxTokenNorm (Xseq (k + 1) ω)) ^ 6 from
      funext fun _ ↦ by rw [mul_pow, mul_pow, sq_abs]; ring]
    exact hint6.const_mul (16 * β ^ 2)
  have hint_dom : Integrable (fun ω ↦
      2 * ((4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3) ^ 2 + c ^ 2)) P :=
    (hint1.add (integrable_const (c ^ 2))).const_mul 2
  have hint_sq : Integrable (fun ω ↦ ‖sgaMartingaleDiff P β η Xseq q₀ k ω‖ ^ 2) P :=
    hint_dom.mono' (hM_meas.norm.pow 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sq ω)
  refine ⟨(memLp_two_iff_integrable_sq_norm hM_meas).mpr hint_sq, ?_⟩
  have hc_sq : c ^ 2 ≤ ∫ ω, (4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3) ^ 2 ∂P :=
    sq_integral_le_integral_sq hint1 (hint3.const_mul (4 * |β|))
  have hint_step := integral_mono hint_sq hint_dom hpt_sq
  have hdom_eval :
      ∫ ω, 2 * ((4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3) ^ 2 + c ^ 2) ∂P ≤
        4 * ∫ ω, (4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3) ^ 2 ∂P := by
    rw [integral_const_mul, integral_add hint1 (integrable_const (c ^ 2)),
      integral_const, probReal_univ, one_smul]
    linarith
  have hB : 0 ≤ B := (abs_nonneg β).trans hβ
  have hβ_sq : β ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg β) hβ 2
  have hterm_eq : (∫ ω, (4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3) ^ 2 ∂P) =
      16 * β ^ 2 * ∫ ω, (maxTokenNorm (Xseq (k + 1) ω)) ^ 6 ∂P := by
    rw [show (fun ω ↦ (4 * |β| * (maxTokenNorm (Xseq (k + 1) ω)) ^ 3) ^ 2) =
        fun ω ↦ 16 * β ^ 2 * (maxTokenNorm (Xseq (k + 1) ω)) ^ 6 from
      funext fun _ ↦ by rw [mul_pow, mul_pow, sq_abs]; ring, integral_const_mul]
  have hmax := (hz k).integral_maxTokenNorm_pow_six_le hv hθ hξ
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pow : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by
    have : 0 ≤ (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) := by
      have : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr hd_ge
      positivity
    linarith [show (d : ℝ) ^ 4 - (d : ℝ) ^ 3 = (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) by ring]
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hΘ_le : Θ ^ 6 ≤ Θ ^ 6 * (d : ℝ) ^ 4 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd_ge)
  calc ∫ ω, ‖sgaMartingaleDiff P β η Xseq q₀ k ω‖ ^ 2 ∂P
      ≤ 4 * (16 * β ^ 2 * ∫ ω, (maxTokenNorm (Xseq (k + 1) ω)) ^ 6 ∂P) := by
        linarith [hint_step, hdom_eval, hterm_eq]
    _ ≤ 4 * (16 * B ^ 2 * (32 * (Θ ^ 6 + 15 * (L : ℝ) * (d : ℝ) ^ 3))) := by gcongr
    _ = 2048 * B ^ 2 * (Θ ^ 6 + 15 * (L : ℝ) * (d : ℝ) ^ 3) := by ring
    _ ≤ 2048 * B ^ 2 * (Θ ^ 6 * (d : ℝ) ^ 4 + 15 * (L : ℝ) * (d : ℝ) ^ 4) := by gcongr
    _ = 2048 * B ^ 2 * (Θ ^ 6 + 15 * (L : ℝ)) * (d : ℝ) ^ 4 := by ring

/-- Dimension-scaled step sizes `η_k = γ_k / d²` (`d ≥ 1`) inherit the Robbins–Monro conditions
from `γ`. -/
lemma isRobbinsMonroStepSize_div_dim_sq {d : ℕ} (hd : 1 ≤ d) {γ : ℕ → ℝ}
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ) :
    ProbabilityTheory.IsRobbinsMonroStepSize (fun k ↦ γ k / (d : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    positivity
  rw [show (fun k ↦ γ k / (d : ℝ) ^ 2) = fun k ↦ ((d : ℝ) ^ 2)⁻¹ * γ k from
    funext fun _ ↦ div_eq_inv_mul _ _]
  exact hγ.const_mul (inv_pos.mpr hd_pos)

/-- **Lemma 8 (almost sure convergence of martingale sum)**: for
`η_k = γ_k / d²` (`d ≥ 1`, `IsRobbinsMonroStepSize γ`), the weighted martingale series
`∑_{k < n} η_k • M_{k+1}` converges `P`-almost surely. -/
theorem ae_tendsto_sgaMartingaleSum {d L : ℕ} [NeZero L] (hd : 1 ≤ d) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (β B θ Θ : ℝ) (hβ : |β| ≤ B) (hθ : |θ| ≤ Θ)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
    {zSeq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ k, IsTokenNoise P (zSeq (k + 1)))
    {γ : ℕ → ℝ} (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)))
    (hX_ind : ∀ k, Indep
      (MeasurableSpace.comap (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)) inferInstance)
      (ℱ k) P)
    {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let η := fun k ↦ γ k / (d : ℝ) ^ 2
    let Xseq := fun n ω ↦ tokenMatrix v θ ξ (zSeq n ω)
    ∃ S_lim : Ω → EuclideanSpace ℝ (Fin d),
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, η k • sgaMartingaleDiff P β η Xseq q₀ k ω)
        atTop (𝓝 (S_lim ω)) := by
  intro η Xseq
  have hX_meas' : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Xseq (j + 1)) := hX_meas
  have hL2_bdd := fun k ↦ memLp_and_integral_norm_sq_sgaMartingaleDiff_le hd β B θ Θ
    hβ hθ hv hξ hz η hX_meas hq₀ k
  have hmd : MeasureTheory.IsMartingaleDifference (sgaMartingaleDiff P β η Xseq q₀) ℱ P := by
    refine isMartingaleDifference_sgaMartingaleDiff β η hX_meas' hX_ind ?_ ?_ q₀ ?_
    · intro k q
      have hX_ae : AEMeasurable (Xseq (k + 1)) P :=
        ((hX_meas' k).mono (ℱ.le (k + 1))).aemeasurable
      exact hasGradientAt_populationObjective_of_integrable β hX_ae
        (integrable_cube_of_integrable_pow_six (hz k) hv θ hξ) q
    · intro k q
      have hX_ae : AEMeasurable (Xseq (k + 1)) P :=
        ((hX_meas' k).mono (ℱ.le (k + 1))).aemeasurable
      exact integrable_empiricalGradient_const β hX_ae
        (integrable_cube_of_integrable_pow_six (hz k) hv θ hξ) q
    · intro k
      have hqk_ae : AEStronglyMeasurable (sgaIterate β η Xseq q₀ k) P :=
        ((stronglyMeasurable_sgaIterate β η hX_meas' q₀ k).mono
          (ℱ.le k)).aestronglyMeasurable
      have hX_ae : AEMeasurable (Xseq (k + 1)) P :=
        ((hX_meas' k).mono (ℱ.le (k + 1))).aemeasurable
      have hmeas_tp : AEStronglyMeasurable (fun ω ↦
          tangentProj (sgaIterate β η Xseq q₀ k ω)
            (empiricalGradient β (sgaIterate β η Xseq q₀ k ω) (Xseq (k + 1) ω))) P :=
        ((continuous_tangentProj_empiricalGradient β).measurable.comp_aemeasurable
          (hqk_ae.aemeasurable.prodMk hX_ae)).aestronglyMeasurable
      have hint_g2 := (hz k).integrable_norm_sq_empiricalGradient hv θ hξ β hqk_ae
      refine (hint_g2.add (integrable_const (1 : ℝ))).mono' hmeas_tp (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Pi.add_apply]
      have hq_norm := mem_sphere_zero_iff_norm.mp (sgaIterate_mem_sphere β η Xseq hq₀ k ω)
      have htp := norm_tangentProj_le hq_norm
        (empiricalGradient β (sgaIterate β η Xseq q₀ k ω) (Xseq (k + 1) ω))
      have htp_nn := norm_nonneg (tangentProj (sgaIterate β η Xseq q₀ k ω)
        (empiricalGradient β (sgaIterate β η Xseq q₀ k ω) (Xseq (k + 1) ω)))
      nlinarith [sq_nonneg (‖empiricalGradient β (sgaIterate β η Xseq q₀ k ω)
        (Xseq (k + 1) ω)‖ - 1)]
  let C : ℝ := 2048 * B ^ 2 * (Θ ^ 6 + 15 * (L : ℝ))
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hsum : Summable (fun k ↦ ∫ ω, (η k) ^ 2 * ‖sgaMartingaleDiff P β η Xseq q₀ k ω‖ ^ 2 ∂P) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k ↦ ?_) (hγ.summable_sq.mul_left C)
    rw [integral_const_mul]
    calc (η k) ^ 2 * ∫ ω, ‖sgaMartingaleDiff P β η Xseq q₀ k ω‖ ^ 2 ∂P
        ≤ (η k) ^ 2 * (C * (d : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (hL2_bdd k).2 (sq_nonneg _)
      _ = C * (γ k) ^ 2 := by dsimp only [η]; field_simp [hd_ne]
  obtain ⟨S_lim, _, _, hae⟩ := hmd.exists_memLp_two_and_ae_tendsto_weightedNoiseSum
    (fun _ ↦ stronglyMeasurable_const)
    (fun k ↦ (hL2_bdd k).1.const_smul (η k)) hsum
  refine ⟨S_lim, ?_⟩
  filter_upwards [hae] with ω hω
  simpa only [MeasureTheory.weightedNoiseSum_def] using hω

/-- **Lemma 8 (Kushner–Clark martingale noise condition)**: under the
hypotheses of `ae_tendsto_sgaMartingaleSum`, `P`-almost every trajectory of `M_{k+1}` satisfies
`ProbabilityTheory.IsKushnerClarkNoise η`. -/
theorem ae_isKushnerClarkNoise_sgaMartingaleDiff {d L : ℕ} [NeZero L] (hd : 1 ≤ d) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (β B θ Θ : ℝ) (hβ : |β| ≤ B) (hθ : |θ| ≤ Θ)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
    {zSeq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ k, IsTokenNoise P (zSeq (k + 1)))
    {γ : ℕ → ℝ} (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)))
    (hX_ind : ∀ k, Indep
      (MeasurableSpace.comap (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)) inferInstance)
      (ℱ k) P)
    {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let η := fun k ↦ γ k / (d : ℝ) ^ 2
    let Xseq := fun n ω ↦ tokenMatrix v θ ξ (zSeq n ω)
    ∀ᵐ ω ∂P, ProbabilityTheory.IsKushnerClarkNoise η
      (fun k ↦ sgaMartingaleDiff P β η Xseq q₀ k ω) := by
  intro η Xseq
  obtain ⟨S_lim, hae⟩ := ae_tendsto_sgaMartingaleSum hd β B θ Θ hβ hθ hv hξ hz hγ hX_meas hX_ind hq₀
  filter_upwards [hae] with ω hω
  exact ProbabilityTheory.isKushnerClarkNoise_of_tendsto hω

end Lemma8

/-! ### 2. Remainder Convergent Summability (Lemma 9) -/

section Lemma9

/-- **Lemma 9 (almost sure absolute summability of Taylor remainders)**:
for `η_k = γ_k / d²` (`d ≥ 1`, `IsRobbinsMonroStepSize γ`), the cumulative projection remainder
norms satisfy `∑_{k=0}^∞ ‖r_k‖ < ∞` `P`-almost surely. -/
theorem ae_summable_norm_sgaRemainder {d L : ℕ} [NeZero L] (hd : 1 ≤ d) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (β B θ Θ : ℝ) (hβ : |β| ≤ B) (hθ : |θ| ≤ Θ)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
    {zSeq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ k, IsTokenNoise P (zSeq (k + 1)))
    {γ : ℕ → ℝ} (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)))
    {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let η := fun k ↦ γ k / (d : ℝ) ^ 2
    let Xseq := fun n ω ↦ tokenMatrix v θ ξ (zSeq n ω)
    ∀ᵐ ω ∂P, Summable
      (fun k ↦ ‖sgaRemainder β (η k) (Xseq (k + 1) ω) (sgaIterate β η Xseq q₀ k ω)‖) := by
  intro η Xseq
  have hX_meas' : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Xseq (j + 1)) := hX_meas
  let C : ℝ := 512 * B ^ 2 * (Θ ^ 6 + 15 * (L : ℝ))
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  let rNorm : ℕ → Ω → ℝ := fun k ω ↦
    ‖sgaRemainder β (η k) (Xseq (k + 1) ω) (sgaIterate β η Xseq q₀ k ω)‖
  have hr_int : ∀ k, Integrable (rNorm k) P := fun k ↦ by
    have hqk_ae : AEStronglyMeasurable (sgaIterate β η Xseq q₀ k) P :=
      ((stronglyMeasurable_sgaIterate β η hX_meas' q₀ k).mono
        (ℱ.le k)).aestronglyMeasurable
    have hX_ae : AEMeasurable (Xseq (k + 1)) P :=
      ((hX_meas' k).mono (ℱ.le (k + 1))).aemeasurable
    have hrem_meas : AEStronglyMeasurable (rNorm k) P := by
      have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
          (Fin L → EuclideanSpace ℝ (Fin d)) ↦
          ‖sgaRemainder β (η k) p.2 p.1‖) := by
        rw [show (fun p : EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d)) ↦
            ‖sgaRemainder β (η k) p.2 p.1‖) = fun p ↦ ‖sgaStep β (η k) p.2 p.1 -
              (p.1 + η k • tangentProj p.1 (empiricalGradient β p.1 p.2))‖ from
          funext fun p ↦ congrArg norm (sgaRemainder_def β (η k) p.2 p.1)]
        exact ((measurable_sgaStep β (η k)).sub (measurable_fst.add
          (((continuous_tangentProj_empiricalGradient β).measurable).const_smul (η k)))).norm
      exact (hm.comp_aemeasurable (hqk_ae.aemeasurable.prodMk hX_ae)).aestronglyMeasurable
    refine ((hz k).integrable_norm_sq_empiricalGradient hv θ hξ β hqk_ae |>.const_mul
      (10 * (η k) ^ 2)).mono' hrem_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sgaRemainder_le (sgaIterate_mem_sphere β η Xseq hq₀ k ω) β (η k) (Xseq (k + 1) ω)
  have hr_nn : ∀ k, 0 ≤ᵐ[P] rNorm k := fun _ ↦ ae_of_all _ fun _ ↦ norm_nonneg _
  have hsum_int : Summable (fun k ↦ ∫ ω, rNorm k ω ∂P) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (hγ.summable_sq.mul_left (10 * C))
    have hqk_ae : AEStronglyMeasurable (sgaIterate β η Xseq q₀ k) P :=
      ((stronglyMeasurable_sgaIterate β η hX_meas' q₀ k).mono
        (ℱ.le k)).aestronglyMeasurable
    have hint_g2 := (hz k).integrable_norm_sq_empiricalGradient hv θ hξ β hqk_ae
    have hint_mono := integral_mono (hr_int k) (hint_g2.const_mul (10 * (η k) ^ 2)) fun ω ↦
      norm_sgaRemainder_le (sgaIterate_mem_sphere β η Xseq hq₀ k ω) β (η k) (Xseq (k + 1) ω)
    rw [integral_const_mul] at hint_mono
    have hlem5 := (hz k).integral_norm_sq_empiricalGradient_le hd hv hβ hθ hξ hqk_ae
    calc ∫ ω, rNorm k ω ∂P
        ≤ 10 * (η k) ^ 2 * ∫ ω, ‖empiricalGradient β (sgaIterate β η Xseq q₀ k ω)
            (Xseq (k + 1) ω)‖ ^ 2 ∂P := hint_mono
      _ ≤ 10 * (η k) ^ 2 * (C * (d : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hlem5 (by positivity)
      _ = 10 * C * (γ k) ^ 2 := by dsimp only [η]; field_simp [hd_ne]
  exact MeasureTheory.ae_summable_of_nonneg_of_summable_integral hr_int hr_nn hsum_int

/-- **Lemma 9 (Kushner–Clark negligibility of normalized remainders)**:
when `γ k ≠ 0` for all `k`, `P`-almost every trajectory satisfies
`ProbabilityTheory.IsKushnerClarkNoise η (fun k ↦ (η k)⁻¹ • r_k)`. -/
theorem ae_isKushnerClarkNoise_inv_smul_sgaRemainder {d L : ℕ} [NeZero L] (hd : 1 ≤ d) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (β B θ Θ : ℝ) (hβ : |β| ≤ B) (hθ : |θ| ≤ Θ)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
    {zSeq : ℕ → Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ k, IsTokenNoise P (zSeq (k + 1)))
    {γ : ℕ → ℝ} (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ) (hγ_ne : ∀ k, γ k ≠ 0)
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ tokenMatrix v θ ξ (zSeq (k + 1) ω)))
    {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let η := fun k ↦ γ k / (d : ℝ) ^ 2
    let Xseq := fun n ω ↦ tokenMatrix v θ ξ (zSeq n ω)
    ∀ᵐ ω ∂P, ProbabilityTheory.IsKushnerClarkNoise η
      (fun k ↦ (η k)⁻¹ •
        sgaRemainder β (η k) (Xseq (k + 1) ω) (sgaIterate β η Xseq q₀ k ω)) := by
  intro η Xseq
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hη_ne : ∀ k, η k ≠ 0 := fun k ↦ div_ne_zero (hγ_ne k) (pow_ne_zero 2 hd_ne)
  filter_upwards [ae_summable_norm_sgaRemainder hd β B θ Θ hβ hθ hv hξ hz hγ hX_meas hq₀]
    with ω hsum_norm
  have hcauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n,
      η k • ((η k)⁻¹ •
        sgaRemainder β (η k) (Xseq (k + 1) ω) (sgaIterate β η Xseq q₀ k ω))) := by
    have heq : (fun n ↦ ∑ k ∈ Finset.range n,
        η k • ((η k)⁻¹ •
          sgaRemainder β (η k) (Xseq (k + 1) ω) (sgaIterate β η Xseq q₀ k ω))) =
        fun n ↦ ∑ k ∈ Finset.range n,
          sgaRemainder β (η k) (Xseq (k + 1) ω) (sgaIterate β η Xseq q₀ k ω) := by
      funext n
      refine Finset.sum_congr (rfl : Finset.range n = Finset.range n) fun k _ ↦ ?_
      exact smul_inv_smul₀ (hη_ne k) _
    rw [heq]
    exact hsum_norm.of_norm.hasSum.tendsto_sum_nat.cauchySeq
  exact ProbabilityTheory.isKushnerClarkNoise_of_cauchySeq hcauchy

end Lemma9

end Papers.arxiv_2606_22406
