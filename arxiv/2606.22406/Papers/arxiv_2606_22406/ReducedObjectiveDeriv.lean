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

public import Papers.arxiv_2606_22406.ReducedObjective

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Stein Integration-by-Parts Identity and Exact Derivative of the 1D Reduced Objective

Formalizes the Gaussian Stein integration-by-parts identity eliminating noise projections `g_i`
from `reducedObjective1D`, proves `C^∞` smoothness and the exact first derivative `dΨ_d/dρ`,
and isolates the cross-term remainder bounded by informative and noise sub-partition squared norms
(Section 7.4 of Lan V. Truong, *Asymptotic Signal Subspace Recovery in Softmax Attention Models*,
`arXiv:2606.22406v2`).

## Main declarations

* `Papers.arxiv_2606_22406.gaussian_stein_ibp`,
  `Papers.arxiv_2606_22406.stdGaussianPi_stein_ibp`: 1D and product-Gaussian Stein identities.
* `Papers.arxiv_2606_22406.reducedObjective1D_eq_stein`: exact Stein representation of `Ψ_d(ρ)`.
* `Papers.arxiv_2606_22406.contDiff_reducedObjective1D`,
  `Papers.arxiv_2606_22406.hasDerivAt_reducedObjective1D`,
  `Papers.arxiv_2606_22406.deriv_reducedObjective1D_eq`: `C^∞` regularity and derivative formula.
* `Papers.arxiv_2606_22406.infSubNormSq1D`, `Papers.arxiv_2606_22406.noiseSubNormSq1D`,
  `Papers.arxiv_2606_22406.deriv_reducedObjective1D_partition_bound`: partition decomposition of
  `dΨ_d/dρ` and remainder envelope in terms of `𝔼[α (S_ℐ + S_{𝒩_o})]`.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 7.4 (Stein integration by parts and `dΨ_d/dρ` decomposition):
    `reducedObjective1D_eq_stein`, `contDiff_reducedObjective1D`, `deriv_reducedObjective1D_eq`,
    `deriv_reducedObjective1D_partition_bound`.

## Formalization Notes

See `README.md#formalization-notes` (the cross-term `2 θ ρ 𝔼[α W]` yields both
`2 β θ ρ 𝔼[α]` and the `∑ v_i a_i^2 - 2 α S_L` terms in `reducedObjective1D_eq_stein`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real ENNReal NNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. 1D and Product-Gaussian Stein Integration by Parts -/

section SteinIBP

private lemma tendsto_mul_gaussianPDFReal_of_linear_bound {f : ℝ → ℝ} {A B : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ A + B * |x|) :
    Tendsto (fun x : ℝ ↦ f x * gaussianPDFReal 0 1 x) (cocompact ℝ) (𝓝 0) := by
  have hlim := TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.norm.const_mul
    (|A| + |B|)
  simp only [norm_zero, mul_zero] at hlim
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [(isCompact_Icc (a := (-1 : ℝ)) (b := 1)).compl_mem_cocompact] with x hx
  have hx1 : 1 ≤ |x| := by
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hpdf : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
  calc ‖f x * gaussianPDFReal 0 1 x‖
      = |f x| * gaussianPDFReal 0 1 x := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf]
    _ ≤ (|A| + |B| * |x|) * gaussianPDFReal 0 1 x :=
        mul_le_mul_of_nonneg_right ((hf x).trans (add_le_add (le_abs_self A)
          (mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg x)))) hpdf
    _ ≤ ((|A| + |B|) * |x|) * gaussianPDFReal 0 1 x := by
        refine mul_le_mul_of_nonneg_right ?_ hpdf
        linarith [le_mul_of_one_le_right (abs_nonneg A) hx1]
    _ = (|A| + |B|) * ‖x * gaussianPDFReal 0 1 x‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf]; ring

/-- One-dimensional Gaussian Stein / integration-by-parts identity on `𝒩(0, 1)`. -/
lemma gaussian_stein_ibp {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf_int : Integrable (fun x ↦ x * f x) (gaussianReal 0 1))
    (hf'_int : Integrable f' (gaussianReal 0 1))
    (hf_lim : Tendsto (fun x ↦ f x * gaussianPDFReal 0 1 x) (cocompact ℝ) (𝓝 0)) :
    ∫ x, x * f x ∂(gaussianReal 0 1) = ∫ x, f' x ∂(gaussianReal 0 1) := by
  have hi_xf := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (v := 1) one_ne_zero).mp hf_int
  have hi_f' := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (v := 1) one_ne_zero).mp hf'_int
  have h1 : Integrable (fun x ↦ f' x * gaussianPDFReal 0 1 x) volume := by
    simpa [mul_comm] using hi_f'
  have h2 : Integrable (fun x ↦ x * f x * gaussianPDFReal 0 1 x) volume := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hi_xf
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ f t * gaussianPDFReal 0 1 t)
      (f' x * gaussianPDFReal 0 1 x - x * f x * gaussianPDFReal 0 1 x) x := fun x ↦ by
    refine ((hf_deriv x).mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x)).congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one]; ring
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (h1.sub h2)
    (hf_lim.mono_left atBot_le_cocompact) (hf_lim.mono_left atTop_le_cocompact)
  rw [sub_self, integral_sub h1 h2] at hftc
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using (sub_eq_zero.mp hftc).symm

/-- Coordinatewise Stein integration-by-parts identity on the product Gaussian `stdGaussianPi L`:
`𝔼[g_i F(g)] = 𝔼[∂_{g_i} F(g)]`. -/
lemma stdGaussianPi_stein_ibp {L : ℕ} (i : Fin L) {F F' : (Fin L → ℝ) → ℝ}
    (hderiv : ∀ g : Fin L → ℝ, HasDerivAt (fun x : ℝ ↦ F (Function.update g i x)) (F' g) (g i))
    (hF_int : Integrable (fun g ↦ g i * F g) (stdGaussianPi L))
    (hF'_int : Integrable F' (stdGaussianPi L))
    (hlim : ∀ g : Fin L → ℝ,
      Tendsto (fun x : ℝ ↦ F (Function.update g i x) * gaussianPDFReal 0 1 x)
        (cocompact ℝ) (𝓝 0)) :
    ∫ g, g i * F g ∂(stdGaussianPi L) = ∫ g, F' g ∂(stdGaussianPi L) := by
  let instU : Unique {j : Fin L // j = i} := ⟨⟨⟨i, rfl⟩⟩, fun ⟨j, hj⟩ ↦ Subtype.ext hj⟩
  let instF : Fintype {j : Fin L // j = i} := Subtype.fintype (fun j ↦ j = i)
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin L ↦ ℝ) (fun j ↦ j = i)
  let u := @MeasurableEquiv.piUnique {j : Fin L // j = i} (fun _ ↦ ℝ) _ instU
  let e : (Fin L → ℝ) ≃ᵐ ℝ × ({j : Fin L // j ≠ i} → ℝ) :=
    e₁.trans (u.prodCongr (MeasurableEquiv.refl _))
  let μ_i : Measure ({j : Fin L // j = i} → ℝ) := @Measure.pi _ _ instF _ fun _ ↦ gaussianReal 0 1
  let μ_rest : Measure ({j : Fin L // j ≠ i} → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have mp1 : MeasurePreserving e₁ (stdGaussianPi L) (μ_i.prod μ_rest) := by
    rw [stdGaussianPi_def]
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin L ↦ gaussianReal 0 1) (fun j ↦ j = i)
  have mp2 : MeasurePreserving (u.prodCongr (MeasurableEquiv.refl _))
      (μ_i.prod μ_rest) ((gaussianReal 0 1).prod μ_rest) :=
    (@measurePreserving_piUnique _ instF _ instU _ fun _ ↦ gaussianReal 0 1).prod
      (MeasurePreserving.id μ_rest)
  have mp : MeasurePreserving e (stdGaussianPi L) ((gaussianReal 0 1).prod μ_rest) := mp2.comp mp1
  have he_i : ∀ (x : ℝ) (h : {j : Fin L // j ≠ i} → ℝ), e.symm (x, h) i = x := fun x h ↦ by
    change e₁.symm (u.symm x, h) i = x
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.piUnique_symm_apply]
    simp [uniqueElim]
  have he_upd : ∀ (x y : ℝ) (h : {j : Fin L // j ≠ i} → ℝ),
      Function.update (e.symm (x, h)) i y = e.symm (y, h) := fun x y h ↦ by
    ext j; change Function.update (e₁.symm (u.symm x, h)) i y j = e₁.symm (u.symm y, h) j
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.piUnique_symm_apply]
    by_cases hj : j = i
    · subst hj; simp [uniqueElim]
    · simp [hj]
  have hΦ₁_int : Integrable (fun p : ℝ × ({j : Fin L // j ≠ i} → ℝ) ↦ p.1 * F (e.symm p))
      ((gaussianReal 0 1).prod μ_rest) := by
    rw [show (fun p : ℝ × ({j : Fin L // j ≠ i} → ℝ) ↦ p.1 * F (e.symm p)) =
        (fun g ↦ g i * F g) ∘ e.symm from funext fun ⟨x, h⟩ ↦ by simp [he_i]]
    exact (mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
  have hΦ₂_int : Integrable (fun p : ℝ × ({j : Fin L // j ≠ i} → ℝ) ↦ F' (e.symm p))
      ((gaussianReal 0 1).prod μ_rest) :=
    (mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF'_int
  rw [← mp.symm.integral_comp', ← mp.symm.integral_comp']
  simp_rw [show ∀ p : ℝ × ({j : Fin L // j ≠ i} → ℝ), e.symm p i * F (e.symm p) =
      p.1 * F (e.symm p) from fun ⟨x, h⟩ ↦ by rw [he_i]]
  rw [integral_prod_symm _ hΦ₁_int, integral_prod_symm _ hΦ₂_int]
  refine integral_congr_ae ?_
  filter_upwards [hΦ₁_int.prod_left_ae, hΦ₂_int.prod_left_ae] with h hh₁ hh₂
  refine gaussian_stein_ibp (fun x ↦ ?_) hh₁ hh₂ ?_
  · have hd := hderiv (e.symm (x, h)); rw [he_i] at hd
    rwa [show (fun y ↦ F (Function.update (e.symm (x, h)) i y)) = fun y ↦ F (e.symm (y, h)) from
      funext fun y ↦ congrArg F (he_upd x y h)] at hd
  · have hl := hlim (e.symm (0, h))
    rwa [show (fun x ↦ F (Function.update (e.symm (0, h)) i x) * gaussianPDFReal 0 1 x) =
        fun x ↦ F (e.symm (x, h)) * gaussianPDFReal 0 1 x from
      funext fun x ↦ by rw [he_upd]] at hl

end SteinIBP

/-! ### 2. Closed Bounded Smooth Algebra and Stein Elimination Identity -/

section SteinIdentity

private lemma integrable_bounded_stdGaussianPi {L : ℕ} {F : (Fin L → ℝ) → ℝ}
    (hcont : Continuous F) {C : ℝ} (hC : ∀ g, |F g| ≤ C) :
    Integrable F (stdGaussianPi L) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  exact Integrable.of_bound hcont.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hC g)

private lemma integrable_linear_stdGaussianPi {L : ℕ} {F : (Fin L → ℝ) → ℝ}
    (hcont : Continuous F) {A B : ℝ}
    (hbound : ∀ g : Fin L → ℝ, |F g| ≤ A + B * ∑ k : Fin L, |g k|) :
    Integrable F (stdGaussianPi L) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  have hsum : Integrable (fun g : Fin L → ℝ ↦ ∑ k : Fin L, |g k|) (stdGaussianPi L) :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (memLp_coord_stdGaussianPi L k (p := 1) (by simp)).norm.integrable le_rfl
  exact ((integrable_const A).add (hsum.const_mul B)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hbound g)

private inductive ClosedSmooth (L : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) :
    (ℝ → (Fin L → ℝ) → ℝ) → Prop
  | const (c : ℝ) : ClosedSmooth L β v θ (fun _ _ ↦ c)
  | weight (i : Fin L) : ClosedSmooth L β v θ (fun ρ g ↦ softmaxWeight1D L β v θ ρ g i)
  | add {F G} : ClosedSmooth L β v θ F → ClosedSmooth L β v θ G →
      ClosedSmooth L β v θ (fun ρ g ↦ F ρ g + G ρ g)
  | sub {F G} : ClosedSmooth L β v θ F → ClosedSmooth L β v θ G →
      ClosedSmooth L β v θ (fun ρ g ↦ F ρ g - G ρ g)
  | mul {F G} : ClosedSmooth L β v θ F → ClosedSmooth L β v θ G →
      ClosedSmooth L β v θ (fun ρ g ↦ F ρ g * G ρ g)

private lemma ClosedSmooth.const_mul {L : ℕ} {β : ℝ} {v : Fin L → ℝ} {θ : ℝ} (c : ℝ)
    {F : ℝ → (Fin L → ℝ) → ℝ} (hF : ClosedSmooth L β v θ F) :
    ClosedSmooth L β v θ (fun ρ g ↦ c * F ρ g) := (ClosedSmooth.const c).mul hF

private lemma ClosedSmooth.pow {L : ℕ} {β : ℝ} {v : Fin L → ℝ} {θ : ℝ}
    {F : ℝ → (Fin L → ℝ) → ℝ} (hF : ClosedSmooth L β v θ F) :
    ∀ n : ℕ, ClosedSmooth L β v θ (fun ρ g ↦ (F ρ g) ^ n)
  | 0 => by simpa only [pow_zero] using ClosedSmooth.const 1
  | n + 1 => by simpa only [pow_succ] using (hF.pow n).mul hF

private lemma ClosedSmooth.sum {L : ℕ} {β : ℝ} {v : Fin L → ℝ} {θ : ℝ} {ι : Type*}
    (s : Finset ι) {F : ι → ℝ → (Fin L → ℝ) → ℝ}
    (hF : ∀ k ∈ s, ClosedSmooth L β v θ (F k)) :
    ClosedSmooth L β v θ (fun ρ g ↦ ∑ k ∈ s, F k ρ g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ClosedSmooth.const 0
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

private lemma ClosedSmooth.continuous {L : ℕ} [NeZero L] {β : ℝ} {v : Fin L → ℝ} {θ : ℝ}
    {F : ℝ → (Fin L → ℝ) → ℝ} (hF : ClosedSmooth L β v θ F) (ρ : ℝ) : Continuous (F ρ) := by
  induction hF with
  | const _ => exact continuous_const
  | weight i => exact continuous_softmaxWeight1D β v θ ρ i
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | sub _ _ ih1 ih2 => exact ih1.sub ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2

private lemma ClosedSmooth.bounded {L : ℕ} [NeZero L] {β : ℝ} {v : Fin L → ℝ} {θ : ℝ}
    {F : ℝ → (Fin L → ℝ) → ℝ} (hF : ClosedSmooth L β v θ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ g, |F ρ g| ≤ C := by
  induction hF with
  | const c => exact ⟨|c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩
  | weight i =>
      refine ⟨1, zero_le_one, fun ρ g ↦ ?_⟩
      rw [abs_of_nonneg (softmaxWeight1D_nonneg β v θ ρ g i)]
      exact softmaxWeight1D_le_one β v θ ρ g i
  | add _ _ ih1 ih2 =>
      rcases ih1 with ⟨C₁, hC1, hb1⟩; rcases ih2 with ⟨C₂, hC2, hb2⟩
      exact ⟨C₁ + C₂, add_nonneg hC1 hC2,
        fun ρ g ↦ (abs_add_le _ _).trans (add_le_add (hb1 ρ g) (hb2 ρ g))⟩
  | sub _ _ ih1 ih2 =>
      rcases ih1 with ⟨C₁, hC1, hb1⟩; rcases ih2 with ⟨C₂, hC2, hb2⟩
      exact ⟨C₁ + C₂, add_nonneg hC1 hC2,
        fun ρ g ↦ (abs_sub _ _).trans (add_le_add (hb1 ρ g) (hb2 ρ g))⟩
  | mul _ _ ih1 ih2 =>
      rcases ih1 with ⟨C₁, hC1, hb1⟩; rcases ih2 with ⟨C₂, hC2, hb2⟩
      exact ⟨C₁ * C₂, mul_nonneg hC1 hC2,
        fun ρ g ↦ by rw [abs_mul]; exact mul_le_mul (hb1 ρ g) (hb2 ρ g) (abs_nonneg _) hC1⟩

private lemma ClosedSmooth.integrable {L : ℕ} [NeZero L] {β : ℝ} {v : Fin L → ℝ} {θ : ℝ}
    {F : ℝ → (Fin L → ℝ) → ℝ} (hF : ClosedSmooth L β v θ F) (ρ : ℝ) :
    Integrable (F ρ) (stdGaussianPi L) := by
  rcases hF.bounded with ⟨C, _, hC⟩
  exact integrable_bounded_stdGaussianPi (hF.continuous ρ) (hC ρ)

private lemma ClosedSmooth.integrable_coord_mul {L : ℕ} [NeZero L] {β : ℝ} {v : Fin L → ℝ}
    {θ : ℝ} {F : ℝ → (Fin L → ℝ) → ℝ} (hF : ClosedSmooth L β v θ F) (i : Fin L) (ρ : ℝ) :
    Integrable (fun g ↦ g i * F ρ g) (stdGaussianPi L) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  rcases hF.bounded with ⟨C, _, hC⟩
  have hi1 : Integrable (fun g : Fin L → ℝ ↦ |g i|) (stdGaussianPi L) :=
    (memLp_coord_stdGaussianPi L i (p := 1) (by simp)).norm.integrable le_rfl
  refine (hi1.const_mul C).mono' ((continuous_apply i).mul (hF.continuous ρ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC ρ g) (abs_nonneg _)

private lemma ClosedSmooth.stein_ibp {L : ℕ} [NeZero L] {β : ℝ} {v : Fin L → ℝ} {θ : ℝ}
    {F F' : ℝ → (Fin L → ℝ) → ℝ} (hF : ClosedSmooth L β v θ F) (hF' : ClosedSmooth L β v θ F')
    (i : Fin L) (ρ : ℝ)
    (hd : ∀ g : Fin L → ℝ, HasDerivAt (fun x ↦ F ρ (Function.update g i x)) (F' ρ g) (g i)) :
    ∫ g, g i * F ρ g ∂(stdGaussianPi L) = ∫ g, F' ρ g ∂(stdGaussianPi L) := by
  rcases hF.bounded with ⟨C, _, hC⟩
  exact stdGaussianPi_stein_ibp i hd (hF.integrable_coord_mul i ρ) (hF'.integrable ρ) fun g ↦
    tendsto_mul_gaussianPDFReal_of_linear_bound (A := C) (B := 0)
      fun x ↦ by simpa using hC ρ (Function.update g i x)

private lemma closedSmooth_alpha {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) :
    ClosedSmooth L β v θ (fun ρ g ↦ informativeMass1D L β v θ ρ g) := by
  simpa only [informativeMass1D_def] using
    ClosedSmooth.sum Finset.univ fun i _ ↦ (ClosedSmooth.weight i).const_mul (v i)

private lemma closedSmooth_SL {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) :
    ClosedSmooth L β v θ (fun ρ g ↦ softmaxNormSq1D L β v θ ρ g) := by
  simpa only [softmaxNormSq1D_def] using
    ClosedSmooth.sum Finset.univ fun i _ ↦ (ClosedSmooth.weight i).pow 2

private lemma sum_mul_ite_sub {L : ℕ} (c a : Fin L → ℝ) (i : Fin L) :
    ∑ k : Fin L, c k * ((if k = i then (1 : ℝ) else 0) - a k) = c i - ∑ k : Fin L, c k * a k := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

private lemma hasDerivAt_softmaxWeight1D_coord {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ)
    (θ ρ : ℝ) (g : Fin L → ℝ) (i k : Fin L) :
    HasDerivAt (fun x : ℝ ↦ softmaxWeight1D L β v θ ρ (Function.update g i x) k)
      (β * softmaxWeight1D L β v θ ρ g i *
        ((if k = i then (1 : ℝ) else 0) - softmaxWeight1D L β v θ ρ g k)) (g i) := by
  have hexp : ∀ j : Fin L,
      HasDerivAt (fun x : ℝ ↦ Real.exp (β * (θ * v j * ρ + Function.update g i x j)))
        ((if j = i then β else 0) * Real.exp (β * (θ * v j * ρ + g j))) (g i) := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      have hlin : HasDerivAt (fun x : ℝ ↦ β * (θ * v j * ρ + Function.update g j x j))
          β (g j) := by
        simpa using ((hasDerivAt_id' (g j)).const_add (θ * v j * ρ)).const_mul β
      refine hlin.exp.congr_deriv ?_; simp [mul_comm]
    · simp only [hj, ↓reduceIte, zero_mul, Function.update_of_ne hj]
      exact hasDerivAt_const (g i) _
  have hden : HasDerivAt (fun x : ℝ ↦ ∑ j : Fin L,
      Real.exp (β * (θ * v j * ρ + Function.update g i x j)))
      (β * Real.exp (β * (θ * v i * ρ + g i))) (g i) := by
    have hs := HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hexp j
    refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp)).congr_deriv ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  have hZ : ∑ j : Fin L, Real.exp (β * (θ * v j * ρ + Function.update g i (g i) j)) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  refine (((hexp k).div hden hZ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [softmaxWeight1D_def])).congr_deriv ?_
  simp only [Function.update_eq_self, softmaxWeight1D_def]
  set Z := ∑ j : Fin L, Real.exp (β * (θ * v j * ρ + g j))
  have hZ_ne : Z ≠ 0 := (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  by_cases hk : k = i
  · subst hk; simp only [↓reduceIte]; field_simp [hZ_ne]
  · simp only [hk, ↓reduceIte, zero_mul, zero_sub]; field_simp [hZ_ne]

private lemma hasDerivAt_informativeMass1D_coord {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ)
    (θ ρ : ℝ) (g : Fin L → ℝ) (i : Fin L) :
    HasDerivAt (fun x : ℝ ↦ informativeMass1D L β v θ ρ (Function.update g i x))
      (β * softmaxWeight1D L β v θ ρ g i * (v i - informativeMass1D L β v θ ρ g)) (g i) := by
  refine ((HasDerivAt.sum (u := Finset.univ) fun k _ ↦
    (hasDerivAt_softmaxWeight1D_coord β v θ ρ g i k).const_mul (v k)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [informativeMass1D_def])).congr_deriv ?_
  have hr : ∀ k : Fin L, v k * (β * softmaxWeight1D L β v θ ρ g i *
      ((if k = i then (1 : ℝ) else 0) - softmaxWeight1D L β v θ ρ g k)) =
      (v k * (β * softmaxWeight1D L β v θ ρ g i)) *
        ((if k = i then (1 : ℝ) else 0) - softmaxWeight1D L β v θ ρ g k) := fun k ↦ by ring
  simp_rw [hr, sum_mul_ite_sub, informativeMass1D_def]
  rw [mul_sub, Finset.mul_sum]; congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasDerivAt_softmaxNormSq1D_coord {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ)
    (θ ρ : ℝ) (g : Fin L → ℝ) (i : Fin L) :
    HasDerivAt (fun x : ℝ ↦ softmaxNormSq1D L β v θ ρ (Function.update g i x))
      (2 * β * softmaxWeight1D L β v θ ρ g i *
        (softmaxWeight1D L β v θ ρ g i - softmaxNormSq1D L β v θ ρ g)) (g i) := by
  refine ((HasDerivAt.sum (u := Finset.univ) fun k _ ↦
    (hasDerivAt_softmaxWeight1D_coord β v θ ρ g i k).pow 2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [softmaxNormSq1D_def])).congr_deriv ?_
  have hr : ∀ k : Fin L, 2 * softmaxWeight1D L β v θ ρ g k *
      (β * softmaxWeight1D L β v θ ρ g i *
        ((if k = i then (1 : ℝ) else 0) - softmaxWeight1D L β v θ ρ g k)) =
      (2 * softmaxWeight1D L β v θ ρ g k * (β * softmaxWeight1D L β v θ ρ g i)) *
        ((if k = i then (1 : ℝ) else 0) - softmaxWeight1D L β v θ ρ g k) := fun k ↦ by ring
  simp only [Function.update_eq_self, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  simp_rw [hr, sum_mul_ite_sub, softmaxNormSq1D_def]
  rw [mul_sub, Finset.mul_sum]; congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasDerivAt_noiseWeightedSum1D_coord {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ)
    (θ ρ : ℝ) (g : Fin L → ℝ) (i : Fin L) :
    HasDerivAt (fun x : ℝ ↦ noiseWeightedSum1D L β v θ ρ (Function.update g i x))
      (softmaxWeight1D L β v θ ρ g i + β * softmaxWeight1D L β v θ ρ g i *
        (g i - noiseWeightedSum1D L β v θ ρ g)) (g i) := by
  have hterm : ∀ k : Fin L, HasDerivAt
      (fun x : ℝ ↦ softmaxWeight1D L β v θ ρ (Function.update g i x) k * Function.update g i x k)
      (β * softmaxWeight1D L β v θ ρ g i *
          ((if k = i then (1 : ℝ) else 0) - softmaxWeight1D L β v θ ρ g k) * g k +
        softmaxWeight1D L β v θ ρ g k * (if k = i then (1 : ℝ) else 0)) (g i) := fun k ↦ by
    have hg : HasDerivAt (fun x : ℝ ↦ Function.update g i x k)
        (if k = i then (1 : ℝ) else 0) (g i) := by
      by_cases hk : k = i
      · subst hk; simp only [↓reduceIte]
        exact (hasDerivAt_id' (g k)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by simp)
      · simp only [hk, ↓reduceIte, Function.update_of_ne hk]; exact hasDerivAt_const _ _
    exact ((hasDerivAt_softmaxWeight1D_coord β v θ ρ g i k).mul hg).congr_deriv (by simp)
  refine ((HasDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [noiseWeightedSum1D_def])).congr_deriv ?_
  simp only [Finset.sum_add_distrib]
  have hr : ∀ k : Fin L, β * softmaxWeight1D L β v θ ρ g i *
      ((if k = i then (1 : ℝ) else 0) - softmaxWeight1D L β v θ ρ g k) * g k =
      (g k * (β * softmaxWeight1D L β v θ ρ g i)) *
        ((if k = i then (1 : ℝ) else 0) - softmaxWeight1D L β v θ ρ g k) := fun k ↦ by ring
  simp_rw [hr, sum_mul_ite_sub]
  have hs2 : ∑ k : Fin L, softmaxWeight1D L β v θ ρ g k * (if k = i then (1 : ℝ) else 0) =
      softmaxWeight1D L β v θ ρ g i := by
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  rw [hs2, noiseWeightedSum1D_def, add_comm, mul_sub, Finset.mul_sum]
  congr 1; congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma integral_stein_weight_apply {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    ∫ g, noiseWeightedSum1D L β v θ ρ g ∂(stdGaussianPi L) =
      β * (1 - reducedAttentionNormSqMean L β v θ ρ) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  let w : ∀ i : Fin L, ClosedSmooth L β v θ (fun r g ↦ softmaxWeight1D L β v θ r g i) :=
    ClosedSmooth.weight
  have hcoord : ∀ i : Fin L, ∫ g, g i * softmaxWeight1D L β v θ ρ g i ∂(stdGaussianPi L) =
      β * ∫ g, (softmaxWeight1D L β v θ ρ g i - (softmaxWeight1D L β v θ ρ g i) ^ 2)
        ∂(stdGaussianPi L) := fun i ↦ by
    rw [(w i).stein_ibp (((w i).sub ((w i).pow 2)).const_mul β) i ρ fun g ↦
      (hasDerivAt_softmaxWeight1D_coord β v θ ρ g i i).congr_deriv (by simp; ring),
      integral_const_mul]
  rw [show (fun g ↦ noiseWeightedSum1D L β v θ ρ g) =
      fun g ↦ ∑ i : Fin L, g i * softmaxWeight1D L β v θ ρ g i from funext fun g ↦ by
        rw [noiseWeightedSum1D_def]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _,
    integral_finsetSum Finset.univ fun i _ ↦ (w i).integrable_coord_mul i ρ,
    Finset.sum_congr rfl fun i _ ↦ hcoord i, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun i _ ↦ ((w i).sub ((w i).pow 2)).integrable ρ,
    show (fun g ↦ ∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i -
        (softmaxWeight1D L β v θ ρ g i) ^ 2)) =
      fun g ↦ 1 - softmaxNormSq1D L β v θ ρ g from funext fun g ↦ by
        simp only [Finset.sum_sub_distrib, sum_softmaxWeight1D_eq_one, softmaxNormSq1D_def],
    integral_sub (integrable_const 1) ((closedSmooth_SL β v θ).integrable ρ),
    integral_const, smul_eq_mul,
    show (stdGaussianPi L).real Set.univ = 1 by simp [MeasureTheory.measureReal_def],
    one_mul, reducedAttentionNormSqMean_def]

private lemma integral_stein_sum_sq_mul_coord {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ)
    (θ ρ : ℝ) :
    ∑ i : Fin L, ∫ g, (softmaxWeight1D L β v θ ρ g i) ^ 2 * g i ∂(stdGaussianPi L) =
      2 * β * ∫ g, (softmaxNormSq1D L β v θ ρ g -
        ∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 3) ∂(stdGaussianPi L) := by
  let w : ∀ i : Fin L, ClosedSmooth L β v θ (fun r g ↦ softmaxWeight1D L β v θ r g i) :=
    ClosedSmooth.weight
  have hterm : ∀ i : Fin L, ∫ g, g i * (softmaxWeight1D L β v θ ρ g i) ^ 2 ∂(stdGaussianPi L) =
      2 * β * ∫ g, ((softmaxWeight1D L β v θ ρ g i) ^ 2 -
        (softmaxWeight1D L β v θ ρ g i) ^ 3) ∂(stdGaussianPi L) := fun i ↦ by
    rw [((w i).pow 2).stein_ibp (((w i).pow 2).sub ((w i).pow 3) |>.const_mul (2 * β)) i ρ
      fun g ↦ ((hasDerivAt_softmaxWeight1D_coord β v θ ρ g i i).pow 2).congr_deriv
        (by simp; ring),
      integral_const_mul]
  simp_rw [mul_comm ((softmaxWeight1D L β v θ ρ _ _) ^ 2) _]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun i _ ↦ (((w i).pow 2).sub ((w i).pow 3)).integrable ρ]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp only [Finset.sum_sub_distrib, softmaxNormSq1D_def]

private lemma integral_stein_alpha_W {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    ∫ g, informativeMass1D L β v θ ρ g * noiseWeightedSum1D L β v θ ρ g ∂(stdGaussianPi L) =
      β * ∫ g, informativeMass1D L β v θ ρ g ∂(stdGaussianPi L) +
        β * ∫ g, ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
          2 * informativeMass1D L β v θ ρ g * softmaxNormSq1D L β v θ ρ g) ∂(stdGaussianPi L) := by
  have ha := closedSmooth_alpha β v θ
  let w : ∀ i : Fin L, ClosedSmooth L β v θ (fun r g ↦ softmaxWeight1D L β v θ r g i) :=
    ClosedSmooth.weight
  have hterm : ∀ i : Fin L,
      ∫ g, g i * (informativeMass1D L β v θ ρ g * softmaxWeight1D L β v θ ρ g i)
        ∂(stdGaussianPi L) =
      β * ∫ g, (informativeMass1D L β v θ ρ g * softmaxWeight1D L β v θ ρ g i +
        v i * (softmaxWeight1D L β v θ ρ g i) ^ 2 -
        2 * informativeMass1D L β v θ ρ g * (softmaxWeight1D L β v θ ρ g i) ^ 2)
        ∂(stdGaussianPi L) := fun i ↦ by
    have hF' := (((ha.mul (w i)).add (((w i).pow 2).const_mul (v i))).sub
      ((ha.const_mul 2).mul ((w i).pow 2))).const_mul β
    rw [(ha.mul (w i)).stein_ibp hF' i ρ fun g ↦
      ((hasDerivAt_informativeMass1D_coord β v θ ρ g i).mul
        (hasDerivAt_softmaxWeight1D_coord β v θ ρ g i i)).congr_deriv (by simp; ring),
      integral_const_mul]
  have hi_r : ∀ i : Fin L, Integrable (fun g ↦
      informativeMass1D L β v θ ρ g * softmaxWeight1D L β v θ ρ g i +
      v i * (softmaxWeight1D L β v θ ρ g i) ^ 2 -
      2 * informativeMass1D L β v θ ρ g * (softmaxWeight1D L β v θ ρ g i) ^ 2)
      (stdGaussianPi L) := fun i ↦
    (((ha.mul (w i)).add (((w i).pow 2).const_mul (v i))).sub
      ((ha.const_mul 2).mul ((w i).pow 2))).integrable ρ
  have hsum_eq : (fun g ↦ informativeMass1D L β v θ ρ g * noiseWeightedSum1D L β v θ ρ g) =
      fun g ↦ ∑ i : Fin L, g i * (informativeMass1D L β v θ ρ g * softmaxWeight1D L β v θ ρ g i) :=
    funext fun g ↦ by
      rw [noiseWeightedSum1D_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs_eq : (fun g ↦ ∑ i : Fin L, (informativeMass1D L β v θ ρ g *
      softmaxWeight1D L β v θ ρ g i + v i * (softmaxWeight1D L β v θ ρ g i) ^ 2 -
      2 * informativeMass1D L β v θ ρ g * (softmaxWeight1D L β v θ ρ g i) ^ 2)) =
      fun g ↦ informativeMass1D L β v θ ρ g +
        ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
          2 * informativeMass1D L β v θ ρ g * softmaxNormSq1D L β v θ ρ g) := funext fun g ↦ by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_softmaxWeight1D_eq_one, mul_one, softmaxNormSq1D_def]
    ring
  rw [hsum_eq, integral_finsetSum Finset.univ fun i _ ↦ (ha.mul (w i)).integrable_coord_mul i ρ,
    Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun i _ ↦ hi_r i, hrhs_eq]
  have hi_b := (ClosedSmooth.sum Finset.univ fun i _ ↦ ((w i).pow 2).const_mul (v i)).sub
    ((ha.const_mul 2).mul (closedSmooth_SL β v θ))
  rw [integral_add (ha.integrable ρ) (hi_b.integrable ρ), mul_add]

private lemma integral_stein_SL_W {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    ∫ g, softmaxNormSq1D L β v θ ρ g * noiseWeightedSum1D L β v θ ρ g ∂(stdGaussianPi L) =
      β * ∫ g, (2 * ∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 3 +
        softmaxNormSq1D L β v θ ρ g - 3 * (softmaxNormSq1D L β v θ ρ g) ^ 2)
        ∂(stdGaussianPi L) := by
  have hS := closedSmooth_SL β v θ
  let w : ∀ i : Fin L, ClosedSmooth L β v θ (fun r g ↦ softmaxWeight1D L β v θ r g i) :=
    ClosedSmooth.weight
  have hterm : ∀ i : Fin L,
      ∫ g, g i * (softmaxNormSq1D L β v θ ρ g * softmaxWeight1D L β v θ ρ g i)
        ∂(stdGaussianPi L) =
      β * ∫ g, (2 * (softmaxWeight1D L β v θ ρ g i) ^ 3 +
        softmaxNormSq1D L β v θ ρ g * softmaxWeight1D L β v θ ρ g i -
        3 * (softmaxNormSq1D L β v θ ρ g * (softmaxWeight1D L β v θ ρ g i) ^ 2))
        ∂(stdGaussianPi L) := fun i ↦ by
    have hF' := (((((w i).pow 3).const_mul 2).add (hS.mul (w i))).sub
      ((hS.mul ((w i).pow 2)).const_mul 3)).const_mul β
    rw [(hS.mul (w i)).stein_ibp hF' i ρ fun g ↦
      ((hasDerivAt_softmaxNormSq1D_coord β v θ ρ g i).mul
        (hasDerivAt_softmaxWeight1D_coord β v θ ρ g i i)).congr_deriv (by simp; ring),
      integral_const_mul]
  have hi_r : ∀ i : Fin L, Integrable (fun g ↦ 2 * (softmaxWeight1D L β v θ ρ g i) ^ 3 +
      softmaxNormSq1D L β v θ ρ g * softmaxWeight1D L β v θ ρ g i -
      3 * (softmaxNormSq1D L β v θ ρ g * (softmaxWeight1D L β v θ ρ g i) ^ 2))
      (stdGaussianPi L) := fun i ↦
    (((((w i).pow 3).const_mul 2).add (hS.mul (w i))).sub
      ((hS.mul ((w i).pow 2)).const_mul 3)).integrable ρ
  have hsum_eq : (fun g ↦ softmaxNormSq1D L β v θ ρ g * noiseWeightedSum1D L β v θ ρ g) =
      fun g ↦ ∑ i : Fin L, g i * (softmaxNormSq1D L β v θ ρ g * softmaxWeight1D L β v θ ρ g i) :=
    funext fun g ↦ by
      rw [noiseWeightedSum1D_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq, integral_finsetSum Finset.univ fun i _ ↦ (hS.mul (w i)).integrable_coord_mul i ρ,
    Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun i _ ↦ hi_r i]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_softmaxWeight1D_eq_one, ← softmaxNormSq1D_def]
  ring

private lemma integrable_closed_mul_W {L : ℕ} [NeZero L] {β : ℝ} {v : Fin L → ℝ} {θ : ℝ}
    {F : ℝ → (Fin L → ℝ) → ℝ} (hF : ClosedSmooth L β v θ F) (ρ : ℝ) :
    Integrable (fun g ↦ F ρ g * noiseWeightedSum1D L β v θ ρ g) (stdGaussianPi L) := by
  rcases hF.bounded with ⟨C, hC0, hC⟩
  exact integrable_linear_stdGaussianPi
    ((hF.continuous ρ).mul (continuous_noiseWeightedSum1D β v θ ρ)) (A := 0) (B := C)
    fun g ↦ by
      rw [zero_add, abs_mul]
      exact mul_le_mul (hC ρ g) (abs_noiseWeightedSum1D_le β v θ ρ g) (abs_nonneg _) hC0

private lemma integral_stein_W_sq {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    ∫ g, (noiseWeightedSum1D L β v θ ρ g) ^ 2 ∂(stdGaussianPi L) =
      β ^ 2 + (1 - β ^ 2) * reducedAttentionNormSqMean L β v θ ρ +
        6 * β ^ 2 * ∫ g, ((softmaxNormSq1D L β v θ ρ g) ^ 2 -
          ∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 3) ∂(stdGaussianPi L) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  let w : ∀ i : Fin L, ClosedSmooth L β v θ (fun r g ↦ softmaxWeight1D L β v θ r g i) :=
    ClosedSmooth.weight
  have hbF : ∀ i g, |softmaxWeight1D L β v θ ρ g i * noiseWeightedSum1D L β v θ ρ g| ≤
      ∑ k : Fin L, |g k| := fun i g ↦ by
    rw [abs_mul, abs_of_nonneg (softmaxWeight1D_nonneg β v θ ρ g i)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (softmaxWeight1D_le_one β v θ ρ g i)).trans
      (abs_noiseWeightedSum1D_le β v θ ρ g)
  have hi_l : ∀ i : Fin L, Integrable
      (fun g ↦ g i * (softmaxWeight1D L β v θ ρ g i * noiseWeightedSum1D L β v θ ρ g))
      (stdGaussianPi L) := fun i ↦ by
    have hdom : Integrable (fun g : Fin L → ℝ ↦ (∑ k : Fin L, |g k|) ^ 2) (stdGaussianPi L) :=
      (memLp_finsetSum Finset.univ fun k _ ↦
        (memLp_coord_stdGaussianPi L k (p := 2) (by simp)).norm).integrable_sq
    refine hdom.mono' ((continuous_apply i).mul
      ((continuous_softmaxWeight1D β v θ ρ i).mul
        (continuous_noiseWeightedSum1D β v θ ρ))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (Finset.single_le_sum (f := fun k ↦ |g k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)) (hbF i g) (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hi_a : ∀ i : Fin L, Integrable (fun g ↦ (softmaxWeight1D L β v θ ρ g i) ^ 2)
      (stdGaussianPi L) := fun i ↦ ((w i).pow 2).integrable ρ
  have hi_b : ∀ i : Fin L, Integrable
      (fun g ↦ β * softmaxWeight1D L β v θ ρ g i * noiseWeightedSum1D L β v θ ρ g)
      (stdGaussianPi L) := fun i ↦
    (integrable_closed_mul_W ((w i).const_mul β) ρ).congr
      (Filter.Eventually.of_forall fun g ↦ by ring)
  have hi_c : ∀ i : Fin L, Integrable
      (fun g ↦ β * (softmaxWeight1D L β v θ ρ g i) ^ 2 * g i) (stdGaussianPi L) := fun i ↦
    (((w i).pow 2).const_mul β).integrable_coord_mul i ρ |>.congr
      (Filter.Eventually.of_forall fun g ↦ by ring)
  have hi_d : ∀ i : Fin L, Integrable
      (fun g ↦ 2 * β * (softmaxWeight1D L β v θ ρ g i) ^ 2 * noiseWeightedSum1D L β v θ ρ g)
      (stdGaussianPi L) := fun i ↦
    (integrable_closed_mul_W (((w i).pow 2).const_mul (2 * β)) ρ).congr
      (Filter.Eventually.of_forall fun g ↦ by ring)
  have hterm : ∀ i : Fin L,
      ∫ g, g i * (softmaxWeight1D L β v θ ρ g i * noiseWeightedSum1D L β v θ ρ g)
        ∂(stdGaussianPi L) =
      ∫ g, (softmaxWeight1D L β v θ ρ g i) ^ 2 ∂(stdGaussianPi L) +
        ∫ g, β * softmaxWeight1D L β v θ ρ g i * noiseWeightedSum1D L β v θ ρ g ∂(stdGaussianPi L) +
        ∫ g, β * (softmaxWeight1D L β v θ ρ g i) ^ 2 * g i ∂(stdGaussianPi L) -
        ∫ g, 2 * β * (softmaxWeight1D L β v θ ρ g i) ^ 2 * noiseWeightedSum1D L β v θ ρ g
          ∂(stdGaussianPi L) := fun i ↦ by
    have hi_ab : Integrable (fun g ↦ (softmaxWeight1D L β v θ ρ g i) ^ 2 +
        β * softmaxWeight1D L β v θ ρ g i * noiseWeightedSum1D L β v θ ρ g)
        (stdGaussianPi L) := (hi_a i).add (hi_b i)
    have hi_abc : Integrable (fun g ↦ ((softmaxWeight1D L β v θ ρ g i) ^ 2 +
        β * softmaxWeight1D L β v θ ρ g i * noiseWeightedSum1D L β v θ ρ g) +
        β * (softmaxWeight1D L β v θ ρ g i) ^ 2 * g i) (stdGaussianPi L) := hi_ab.add (hi_c i)
    have hi_abcd : Integrable (fun g ↦ (((softmaxWeight1D L β v θ ρ g i) ^ 2 +
        β * softmaxWeight1D L β v θ ρ g i * noiseWeightedSum1D L β v θ ρ g) +
        β * (softmaxWeight1D L β v θ ρ g i) ^ 2 * g i) -
        2 * β * (softmaxWeight1D L β v θ ρ g i) ^ 2 * noiseWeightedSum1D L β v θ ρ g)
        (stdGaussianPi L) := hi_abc.sub (hi_d i)
    have hibp := stdGaussianPi_stein_ibp i (fun g ↦
      ((hasDerivAt_softmaxWeight1D_coord β v θ ρ g i i).mul
        (hasDerivAt_noiseWeightedSum1D_coord β v θ ρ g i)).congr_deriv (by simp; ring))
      (hi_l i) hi_abcd fun g ↦ by
      refine tendsto_mul_gaussianPDFReal_of_linear_bound (A := ∑ k : Fin L, |g k|) (B := 1)
        fun x ↦ ?_
      refine (hbF i (Function.update g i x)).trans ?_
      rw [one_mul, ← Finset.add_sum_erase Finset.univ (fun k ↦ |Function.update g i x k|)
        (Finset.mem_univ i), Function.update_self]
      have hs : ∑ k ∈ Finset.univ.erase i, |Function.update g i x k| ≤ ∑ k : Fin L, |g k| :=
        (Finset.sum_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]).trans_le
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
      linarith
    rw [hibp, integral_sub hi_abc (hi_d i), integral_add hi_ab (hi_c i),
      integral_add (hi_a i) (hi_b i)]
  have hsum_lhs : (fun g ↦ (noiseWeightedSum1D L β v θ ρ g) ^ 2) =
      fun g ↦ ∑ i : Fin L, g i * (softmaxWeight1D L β v θ ρ g i * noiseWeightedSum1D L β v θ ρ g) :=
    funext fun g ↦ by
      rw [sq, noiseWeightedSum1D_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_lhs, integral_finsetSum Finset.univ fun i _ ↦ hi_l i,
    Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s1 : ∑ i : Fin L, ∫ g, (softmaxWeight1D L β v θ ρ g i) ^ 2 ∂(stdGaussianPi L) =
      reducedAttentionNormSqMean L β v θ ρ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hi_a i, reducedAttentionNormSqMean_def]
    simp only [softmaxNormSq1D_def]
  have s2 : ∑ i : Fin L, ∫ g, β * softmaxWeight1D L β v θ ρ g i *
      noiseWeightedSum1D L β v θ ρ g ∂(stdGaussianPi L) =
      β * ∫ g, noiseWeightedSum1D L β v θ ρ g ∂(stdGaussianPi L) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hi_b i, ← integral_const_mul]
    congr 1; ext g
    simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_softmaxWeight1D_eq_one, one_mul]
  have s3 : ∑ i : Fin L, ∫ g, β * (softmaxWeight1D L β v θ ρ g i) ^ 2 * g i ∂(stdGaussianPi L) =
      β * ∑ i : Fin L, ∫ g, (softmaxWeight1D L β v θ ρ g i) ^ 2 * g i ∂(stdGaussianPi L) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← integral_const_mul]; congr 1; ext g; ring
  have s4 : ∑ i : Fin L, ∫ g, 2 * β * (softmaxWeight1D L β v θ ρ g i) ^ 2 *
      noiseWeightedSum1D L β v θ ρ g ∂(stdGaussianPi L) =
      2 * β * ∫ g, softmaxNormSq1D L β v θ ρ g *
        noiseWeightedSum1D L β v θ ρ g ∂(stdGaussianPi L) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hi_d i, ← integral_const_mul]
    congr 1; ext g
    simp only [softmaxNormSq1D_def, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [s1, s2, s3, s4, integral_stein_weight_apply, integral_stein_sum_sq_mul_coord,
    integral_stein_SL_W]
  have hS := closedSmooth_SL β v θ
  have ha3 : ClosedSmooth L β v θ (fun r g ↦ ∑ i : Fin L, (softmaxWeight1D L β v θ r g i) ^ 3) :=
    ClosedSmooth.sum Finset.univ fun i _ ↦ (w i).pow 3
  have hi_S := hS.integrable ρ
  have hi_S2 := (hS.pow 2).integrable ρ
  have hi_a3 := ha3.integrable ρ
  have hB2 : Integrable (fun g ↦ 2 * ∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 3 +
      softmaxNormSq1D L β v θ ρ g) (stdGaussianPi L) := (hi_a3.const_mul 2).add hi_S
  rw [integral_sub hi_S hi_a3, integral_sub hB2 (hi_S2.const_mul 3),
    integral_add (hi_a3.const_mul 2) hi_S, integral_sub hi_S2 hi_a3,
    integral_const_mul, integral_const_mul, ← reducedAttentionNormSqMean_def]
  ring

/-- Exact Stein integration-by-parts identity eliminating all Gaussian noise coordinates `g_i`
from `reducedObjective1D L d β v θ ρ` (Section 7.4 of `arXiv:2606.22406v2`). -/
theorem reducedObjective1D_eq_stein (L d : ℕ) [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    reducedObjective1D L d β v θ ρ =
      θ ^ 2 * ∫ g, (informativeMass1D L β v θ ρ g) ^ 2 ∂(stdGaussianPi L) +
        2 * β * θ * ρ * ∫ g, informativeMass1D L β v θ ρ g ∂(stdGaussianPi L) +
        β ^ 2 +
        2 * β * θ * ρ * ∫ g, ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
          2 * informativeMass1D L β v θ ρ g * softmaxNormSq1D L β v θ ρ g) ∂(stdGaussianPi L) +
        ((d : ℝ) - β ^ 2) * reducedAttentionNormSqMean L β v θ ρ +
        6 * β ^ 2 * ∫ g, ((softmaxNormSq1D L β v θ ρ g) ^ 2 -
          ∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 3) ∂(stdGaussianPi L) := by
  rw [reducedObjective1D_def, integral_stein_alpha_W, integral_stein_W_sq]; ring

end SteinIdentity

/-! ### 3. `C^∞` Smoothness and Exact Derivative of `reducedObjective1D` -/

section SmoothDeriv

private lemma hasDerivAt_softmaxWeight1D_rho {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ)
    (θ ρ : ℝ) (g : Fin L → ℝ) (i : Fin L) :
    HasDerivAt (fun r ↦ softmaxWeight1D L β v θ r g i)
      (β * θ * v i * softmaxWeight1D L β v θ ρ g i -
        β * θ * softmaxWeight1D L β v θ ρ g i * informativeMass1D L β v θ ρ g) ρ := by
  have hexp : ∀ j : Fin L, HasDerivAt (fun r ↦ Real.exp (β * (θ * v j * r + g j)))
      (β * θ * v j * Real.exp (β * (θ * v j * ρ + g j))) ρ := fun j ↦
    ((((hasDerivAt_id' ρ).const_mul (θ * v j)).add_const (g j)).const_mul β).exp.congr_deriv
      (by ring)
  have hden : HasDerivAt (fun r ↦ ∑ j : Fin L, Real.exp (β * (θ * v j * r + g j)))
      (∑ j : Fin L, β * θ * v j * Real.exp (β * (θ * v j * ρ + g j))) ρ := by
    refine (HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hexp j).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by simp)
  have hZ : ∑ j : Fin L, Real.exp (β * (θ * v j * ρ + g j)) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  refine (((hexp i).div hden hZ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ by simp [softmaxWeight1D_def])).congr_deriv ?_
  simp only [softmaxWeight1D_def, informativeMass1D_def]
  set Z := ∑ j : Fin L, Real.exp (β * (θ * v j * ρ + g j))
  have hnum : ∑ j : Fin L, β * θ * v j * Real.exp (β * (θ * v j * ρ + g j)) =
      β * θ * Z * ∑ j : Fin L, v j * (Real.exp (β * (θ * v j * ρ + g j)) / Z) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hZ]
  rw [hnum]; field_simp [hZ]

private lemma hasDerivAt_sum_weight_pow_rho {L : ℕ} [NeZero L] (β : ℝ) (v c : Fin L → ℝ)
    (θ ρ : ℝ) (g : Fin L → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    HasDerivAt (fun r ↦ ∑ i : Fin L, c i * (softmaxWeight1D L β v θ r g i) ^ m)
      ((m : ℝ) * β * θ * ((∑ i : Fin L, v i * c i * (softmaxWeight1D L β v θ ρ g i) ^ m) -
        informativeMass1D L β v θ ρ g *
          (∑ i : Fin L, c i * (softmaxWeight1D L β v θ ρ g i) ^ m))) ρ := by
  refine ((HasDerivAt.sum (u := Finset.univ) fun i _ ↦
    ((hasDerivAt_softmaxWeight1D_rho β v θ ρ g i).pow m).const_mul (c i)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ by simp)).congr_deriv ?_
  have hpow : ∀ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ (m - 1) *
      softmaxWeight1D L β v θ ρ g i = (softmaxWeight1D L β v θ ρ g i) ^ m := fun i ↦ by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun i _ ↦ ?_)
  · rw [← hpow i]; ring
  · rw [← hpow i]; ring

private lemma ClosedSmooth.exists_deriv {L : ℕ} [NeZero L] {β : ℝ} {v : Fin L → ℝ} {θ : ℝ}
    {F : ℝ → (Fin L → ℝ) → ℝ} (hF : ClosedSmooth L β v θ F) :
    ∃ F' : ℝ → (Fin L → ℝ) → ℝ, ClosedSmooth L β v θ F' ∧
      ∀ ρ g, HasDerivAt (fun r ↦ F r g) (F' ρ g) ρ := by
  induction hF with
  | const c => exact ⟨_, ClosedSmooth.const 0, fun ρ _ ↦ hasDerivAt_const ρ c⟩
  | weight i =>
      refine ⟨fun ρ g ↦ β * θ * v i * softmaxWeight1D L β v θ ρ g i -
          β * θ * softmaxWeight1D L β v θ ρ g i *
            ∑ k : Fin L, v k * softmaxWeight1D L β v θ ρ g k, ?_, fun ρ g ↦ ?_⟩
      · exact (((ClosedSmooth.weight i).const_mul _).sub
          (((ClosedSmooth.weight i).const_mul _).mul
            (ClosedSmooth.sum Finset.univ fun k _ ↦ (ClosedSmooth.weight k).const_mul _)))
      · simpa [informativeMass1D_def] using hasDerivAt_softmaxWeight1D_rho β v θ ρ g i
  | add _ _ ih1 ih2 =>
      rcases ih1 with ⟨F', hF', hd1⟩; rcases ih2 with ⟨G', hG', hd2⟩
      exact ⟨_, hF'.add hG', fun ρ g ↦ (hd1 ρ g).add (hd2 ρ g)⟩
  | sub _ _ ih1 ih2 =>
      rcases ih1 with ⟨F', hF', hd1⟩; rcases ih2 with ⟨G', hG', hd2⟩
      exact ⟨_, hF'.sub hG', fun ρ g ↦ (hd1 ρ g).sub (hd2 ρ g)⟩
  | mul h1 h2 ih1 ih2 =>
      rcases ih1 with ⟨F', hF', hd1⟩; rcases ih2 with ⟨G', hG', hd2⟩
      exact ⟨_, (hF'.mul h2).add (h1.mul hG'), fun ρ g ↦ (hd1 ρ g).mul (hd2 ρ g)⟩

private lemma ClosedSmooth.hasDerivAt_integral {L : ℕ} [NeZero L] {β : ℝ} {v : Fin L → ℝ} {θ : ℝ}
    {F F' : ℝ → (Fin L → ℝ) → ℝ} (hF : ClosedSmooth L β v θ F) (hF' : ClosedSmooth L β v θ F')
    (hderiv : ∀ ρ g, HasDerivAt (fun r ↦ F r g) (F' ρ g) ρ) (ρ : ℝ) :
    HasDerivAt (fun r ↦ ∫ g, F r g ∂(stdGaussianPi L))
      (∫ g, F' ρ g ∂(stdGaussianPi L)) ρ := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  rcases hF.bounded with ⟨C, _, hC⟩
  rcases hF'.bounded with ⟨C', _, hC'⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ρ zero_lt_one)
    (Filter.Eventually.of_forall fun r ↦ (hF.continuous r).aestronglyMeasurable)
    (integrable_bounded_stdGaussianPi (hF.continuous ρ) (hC ρ))
    (hF'.continuous ρ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g r _ ↦ by rw [Real.norm_eq_abs]; exact hC' r g)
    (integrable_const C')
    (Filter.Eventually.of_forall fun g r _ ↦ hderiv r g)).2

private lemma ClosedSmooth.contDiff_nat_integral {L : ℕ} [NeZero L] {β : ℝ} {v : Fin L → ℝ}
    {θ : ℝ} : ∀ (n : ℕ) {F : ℝ → (Fin L → ℝ) → ℝ}, ClosedSmooth L β v θ F →
      ContDiff ℝ (n : ℕ) (fun ρ ↦ ∫ g, F ρ g ∂(stdGaussianPi L))
  | 0, F, hF => by
      simp only [Nat.cast_zero, contDiff_zero]
      have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
      rcases hF.bounded with ⟨C, _, hC⟩
      exact continuous_of_dominated (fun r ↦ (hF.continuous r).aestronglyMeasurable)
        (fun r ↦ Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hC r g)
        (integrable_const C) (Filter.Eventually.of_forall fun g ↦ by
          rcases hF.exists_deriv with ⟨F', _, hd⟩
          exact continuous_iff_continuousAt.mpr fun ρ ↦ (hd ρ g).continuousAt)
  | n + 1, F, hF => by
      rcases hF.exists_deriv with ⟨F', hF', hd⟩
      have hhas : ∀ ρ, HasDerivAt (fun r ↦ ∫ g, F r g ∂(stdGaussianPi L))
          (∫ g, F' ρ g ∂(stdGaussianPi L)) ρ := hF.hasDerivAt_integral hF' hd
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun ρ ↦ (hhas ρ).differentiableAt, fun hω ↦ absurd hω (by simp), ?_⟩
      have hdeq : deriv (fun r ↦ ∫ g, F r g ∂(stdGaussianPi L)) =
          fun ρ ↦ ∫ g, F' ρ g ∂(stdGaussianPi L) := funext fun ρ ↦ (hhas ρ).deriv
      rw [hdeq]
      exact ClosedSmooth.contDiff_nat_integral n hF'

private lemma ClosedSmooth.contDiff_integral {L : ℕ} [NeZero L] {β : ℝ} {v : Fin L → ℝ} {θ : ℝ}
    {F : ℝ → (Fin L → ℝ) → ℝ} (hF : ClosedSmooth L β v θ F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ρ ↦ ∫ g, F ρ g ∂(stdGaussianPi L)) :=
  contDiff_infty.mpr fun n ↦ hF.contDiff_nat_integral n

/-- The 1D reduced objective `ρ ↦ reducedObjective1D L d β v θ ρ` is `C^∞` on `ℝ`. -/
theorem contDiff_reducedObjective1D (L d : ℕ) [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (reducedObjective1D L d β v θ) := by
  have ha := closedSmooth_alpha β v θ
  have hS := closedSmooth_SL β v θ
  let w : ∀ i : Fin L, ClosedSmooth L β v θ (fun r g ↦ softmaxWeight1D L β v θ r g i) :=
    ClosedSmooth.weight
  have hV2 := ClosedSmooth.sum Finset.univ fun i _ ↦ ((w i).pow 2).const_mul (v i)
  have ha3 := ClosedSmooth.sum Finset.univ fun i _ ↦ (w i).pow 3
  have heq : reducedObjective1D L d β v θ = fun ρ ↦
      θ ^ 2 * ∫ g, (informativeMass1D L β v θ ρ g) ^ 2 ∂(stdGaussianPi L) +
        2 * β * θ * ρ * ∫ g, informativeMass1D L β v θ ρ g ∂(stdGaussianPi L) + β ^ 2 +
        2 * β * θ * ρ * ∫ g, ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
          2 * informativeMass1D L β v θ ρ g * softmaxNormSq1D L β v θ ρ g) ∂(stdGaussianPi L) +
        ((d : ℝ) - β ^ 2) * ∫ g, softmaxNormSq1D L β v θ ρ g ∂(stdGaussianPi L) +
        6 * β ^ 2 * ∫ g, ((softmaxNormSq1D L β v θ ρ g) ^ 2 -
          ∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 3) ∂(stdGaussianPi L) := by
    ext ρ; rw [reducedObjective1D_eq_stein L d β v θ ρ, reducedAttentionNormSqMean_def]
  rw [heq]
  exact (((((contDiff_const.mul (ha.pow 2).contDiff_integral).add
    ((contDiff_const.mul contDiff_id).mul ha.contDiff_integral)).add contDiff_const).add
    ((contDiff_const.mul contDiff_id).mul
      (hV2.sub ((ha.const_mul 2).mul hS)).contDiff_integral)).add
    (contDiff_const.mul hS.contDiff_integral)).add
    (contDiff_const.mul ((hS.pow 2).sub ha3).contDiff_integral)

private lemma integral_sum_seven {L : ℕ} {f1 f2a f2b f3a f3b f4 f5 : (Fin L → ℝ) → ℝ}
    (h1 : Integrable f1 (stdGaussianPi L)) (h2a : Integrable f2a (stdGaussianPi L))
    (h2b : Integrable f2b (stdGaussianPi L)) (h3a : Integrable f3a (stdGaussianPi L))
    (h3b : Integrable f3b (stdGaussianPi L)) (h4 : Integrable f4 (stdGaussianPi L))
    (h5 : Integrable f5 (stdGaussianPi L)) :
    ∫ g, f1 g ∂(stdGaussianPi L) +
        (∫ g, f2a g ∂(stdGaussianPi L) + ∫ g, f2b g ∂(stdGaussianPi L)) +
        (∫ g, f3a g ∂(stdGaussianPi L) + ∫ g, f3b g ∂(stdGaussianPi L)) +
        ∫ g, f4 g ∂(stdGaussianPi L) + ∫ g, f5 g ∂(stdGaussianPi L) =
      ∫ g, (f1 g + (f2a g + f2b g) + (f3a g + f3b g) + f4 g + f5 g) ∂(stdGaussianPi L) := by
  have h2 : Integrable (fun g ↦ f2a g + f2b g) (stdGaussianPi L) := h2a.add h2b
  have h3 : Integrable (fun g ↦ f3a g + f3b g) (stdGaussianPi L) := h3a.add h3b
  have h12 : Integrable (fun g ↦ f1 g + (f2a g + f2b g)) (stdGaussianPi L) := h1.add h2
  have h123 : Integrable (fun g ↦ f1 g + (f2a g + f2b g) + (f3a g + f3b g))
      (stdGaussianPi L) := h12.add h3
  have h1234 : Integrable (fun g ↦ f1 g + (f2a g + f2b g) + (f3a g + f3b g) + f4 g)
      (stdGaussianPi L) := h123.add h4
  rw [← integral_add h2a h2b, ← integral_add h3a h3b, ← integral_add h1 h2,
    ← integral_add h12 h3, ← integral_add h123 h4, ← integral_add h1234 h5]

/-- Explicit `HasDerivAt` formula for `reducedObjective1D L d β v θ` at any `ρ : ℝ`. -/
theorem hasDerivAt_reducedObjective1D (L d : ℕ) [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    HasDerivAt (reducedObjective1D L d β v θ)
      (2 * β * θ * ∫ g, (θ ^ 2 * informativeMass1D L β v θ ρ g *
          (∑ i : Fin L, (v i) ^ 2 * softmaxWeight1D L β v θ ρ g i -
            (informativeMass1D L β v θ ρ g) ^ 2) +
          informativeMass1D L β v θ ρ g +
          β * θ * ρ * (∑ i : Fin L, (v i) ^ 2 * softmaxWeight1D L β v θ ρ g i -
            (informativeMass1D L β v θ ρ g) ^ 2) +
          ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
            2 * informativeMass1D L β v θ ρ g * softmaxNormSq1D L β v θ ρ g) +
          2 * β * θ * ρ * ((∑ i : Fin L, (v i) ^ 2 * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
            3 * informativeMass1D L β v θ ρ g *
              (∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
            (∑ i : Fin L, (v i) ^ 2 * softmaxWeight1D L β v θ ρ g i) *
              softmaxNormSq1D L β v θ ρ g +
            3 * (informativeMass1D L β v θ ρ g) ^ 2 * softmaxNormSq1D L β v θ ρ g) +
          ((d : ℝ) - β ^ 2) * ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
            informativeMass1D L β v θ ρ g * softmaxNormSq1D L β v θ ρ g) +
          3 * β ^ 2 * (4 * softmaxNormSq1D L β v θ ρ g *
              (∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
            4 * informativeMass1D L β v θ ρ g * (softmaxNormSq1D L β v θ ρ g) ^ 2 -
            3 * (∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 3) +
            3 * informativeMass1D L β v θ ρ g *
              (∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 3))) ∂(stdGaussianPi L)) ρ := by
  have hα_d : ∀ r g, HasDerivAt (fun x ↦ informativeMass1D L β v θ x g)
      (β * θ * (∑ i : Fin L, (v i) ^ 2 * softmaxWeight1D L β v θ r g i -
        (informativeMass1D L β v θ r g) ^ 2)) r := fun r g ↦ by
    refine ((hasDerivAt_sum_weight_pow_rho β v v θ r g 1 le_rfl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by rw [informativeMass1D_def]; simp)).congr_deriv ?_
    simp only [Nat.cast_one, one_mul, pow_one, sq]
    exact congrArg (β * θ * ·) (congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun i _ ↦ by ring) (by rw [informativeMass1D_def]))
  have hV2_d : ∀ r g, HasDerivAt
      (fun x ↦ ∑ i : Fin L, v i * (softmaxWeight1D L β v θ x g i) ^ 2)
      (2 * β * θ * ((∑ i : Fin L, (v i) ^ 2 * (softmaxWeight1D L β v θ r g i) ^ 2) -
        informativeMass1D L β v θ r g *
          (∑ i : Fin L, v i * (softmaxWeight1D L β v θ r g i) ^ 2))) r := fun r g ↦
    (hasDerivAt_sum_weight_pow_rho β v v θ r g 2 (by norm_num)).congr_deriv
      (congrArg (2 * β * θ * ·) (congrArg₂ (· - ·)
        (Finset.sum_congr rfl fun i _ ↦ by ring) rfl))
  have hS_d : ∀ r g, HasDerivAt (fun x ↦ softmaxNormSq1D L β v θ x g)
      (2 * β * θ * ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ r g i) ^ 2) -
        informativeMass1D L β v θ r g * softmaxNormSq1D L β v θ r g)) r := fun r g ↦ by
    simpa [softmaxNormSq1D_def] using hasDerivAt_sum_weight_pow_rho β v 1 θ r g 2 (by norm_num)
  have ha3_d : ∀ r g, HasDerivAt (fun x ↦ ∑ i : Fin L, (softmaxWeight1D L β v θ x g i) ^ 3)
      (3 * β * θ * ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ r g i) ^ 3) -
        informativeMass1D L β v θ r g *
          (∑ i : Fin L, (softmaxWeight1D L β v θ r g i) ^ 3))) r := fun r g ↦ by
    simpa using hasDerivAt_sum_weight_pow_rho β v 1 θ r g 3 (by norm_num)
  have ha := closedSmooth_alpha β v θ; have hS := closedSmooth_SL β v θ
  let w : ∀ i : Fin L, ClosedSmooth L β v θ (fun r g ↦ softmaxWeight1D L β v θ r g i) :=
    ClosedSmooth.weight
  have hV2 := ClosedSmooth.sum Finset.univ fun i _ ↦ ((w i).pow 2).const_mul (v i)
  have ha3 := ClosedSmooth.sum Finset.univ fun i _ ↦ (w i).pow 3
  have hM2 := ClosedSmooth.sum Finset.univ fun i _ ↦ (w i).const_mul ((v i) ^ 2)
  have hM2_2 := ClosedSmooth.sum Finset.univ fun i _ ↦ ((w i).pow 2).const_mul ((v i) ^ 2)
  have hV3 := ClosedSmooth.sum Finset.univ fun i _ ↦ ((w i).pow 3).const_mul (v i)
  let cG₃ := hV2.sub ((ha.const_mul 2).mul hS); let cG₅ := (hS.pow 2).sub ha3
  let cG₁' := (ha.const_mul (2 * β * θ)).mul (hM2.sub (ha.pow 2))
  let cG₂' := (hM2.sub (ha.pow 2)).const_mul (β * θ)
  let cG₃' := (((hM2_2.sub ((ha.const_mul 3).mul hV2)).sub (hM2.mul hS)).add
    (((ha.pow 2).const_mul 3).mul hS)).const_mul (2 * β * θ)
  let cG₄' := (hV2.sub (ha.mul hS)).const_mul (2 * β * θ)
  let cG₅' := (((((hS.const_mul 4).mul hV2).sub ((ha.const_mul 4).mul (hS.pow 2))).sub
    (hV3.const_mul 3)).add ((ha.const_mul 3).mul ha3)).const_mul (β * θ)
  have d₁ := (ha.pow 2).hasDerivAt_integral cG₁' (fun r g ↦
    ((hα_d r g).pow 2).congr_deriv (by simp; ring)) ρ
  have d₂ := ha.hasDerivAt_integral cG₂' hα_d ρ
  have d₃ := cG₃.hasDerivAt_integral cG₃' (fun r g ↦
    ((hV2_d r g).sub (((hα_d r g).const_mul 2).mul (hS_d r g))).congr_deriv (by ring)) ρ
  have d₄ := hS.hasDerivAt_integral cG₄' hS_d ρ
  have d₅ := cG₅.hasDerivAt_integral cG₅' (fun r g ↦
    (((hS_d r g).pow 2).sub (ha3_d r g)).congr_deriv (by simp; ring)) ρ
  have heq : reducedObjective1D L d β v θ = fun r ↦
      θ ^ 2 * ∫ g, (informativeMass1D L β v θ r g) ^ 2 ∂(stdGaussianPi L) +
        2 * β * θ * r * ∫ g, informativeMass1D L β v θ r g ∂(stdGaussianPi L) + β ^ 2 +
        2 * β * θ * r * ∫ g, ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ r g i) ^ 2) -
          2 * informativeMass1D L β v θ r g * softmaxNormSq1D L β v θ r g) ∂(stdGaussianPi L) +
        ((d : ℝ) - β ^ 2) * ∫ g, softmaxNormSq1D L β v θ r g ∂(stdGaussianPi L) +
        6 * β ^ 2 * ∫ g, ((softmaxNormSq1D L β v θ r g) ^ 2 -
          ∑ i : Fin L, (softmaxWeight1D L β v θ r g i) ^ 3) ∂(stdGaussianPi L) := by
    ext r; rw [reducedObjective1D_eq_stein L d β v θ r, reducedAttentionNormSqMean_def]
  rw [heq]
  have hcomb := (((((d₁.const_mul (θ ^ 2)).add
    (((hasDerivAt_id' ρ).const_mul (2 * β * θ)).mul d₂)).add_const (β ^ 2)).add
    (((hasDerivAt_id' ρ).const_mul (2 * β * θ)).mul d₃)).add
    (d₄.const_mul ((d : ℝ) - β ^ 2))).add (d₅.const_mul (6 * β ^ 2))
  refine hcomb.congr_deriv ?_
  have i1 := (cG₁'.const_mul (θ ^ 2)).integrable ρ
  have i2a := (ha.const_mul (2 * β * θ)).integrable ρ
  have i2b := (cG₂'.const_mul (2 * β * θ * ρ)).integrable ρ
  have i3a := (cG₃.const_mul (2 * β * θ)).integrable ρ
  have i3b := (cG₃'.const_mul (2 * β * θ * ρ)).integrable ρ
  have i4 := (cG₄'.const_mul ((d : ℝ) - β ^ 2)).integrable ρ
  have i5 := (cG₅'.const_mul (6 * β ^ 2)).integrable ρ
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  simp only [mul_one]
  rw [integral_sum_seven i1 i2a i2b i3a i3b i4 i5, ← integral_const_mul]
  congr 1; ext g; ring

/-- Exact derivative formula for `reducedObjective1D L d β v θ`. -/
theorem deriv_reducedObjective1D_eq (L d : ℕ) [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    deriv (reducedObjective1D L d β v θ) ρ =
      2 * β * θ * ∫ g, (θ ^ 2 * informativeMass1D L β v θ ρ g *
          (∑ i : Fin L, (v i) ^ 2 * softmaxWeight1D L β v θ ρ g i -
            (informativeMass1D L β v θ ρ g) ^ 2) +
          informativeMass1D L β v θ ρ g +
          β * θ * ρ * (∑ i : Fin L, (v i) ^ 2 * softmaxWeight1D L β v θ ρ g i -
            (informativeMass1D L β v θ ρ g) ^ 2) +
          ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
            2 * informativeMass1D L β v θ ρ g * softmaxNormSq1D L β v θ ρ g) +
          2 * β * θ * ρ * ((∑ i : Fin L, (v i) ^ 2 * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
            3 * informativeMass1D L β v θ ρ g *
              (∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
            (∑ i : Fin L, (v i) ^ 2 * softmaxWeight1D L β v θ ρ g i) *
              softmaxNormSq1D L β v θ ρ g +
            3 * (informativeMass1D L β v θ ρ g) ^ 2 * softmaxNormSq1D L β v θ ρ g) +
          ((d : ℝ) - β ^ 2) * ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
            informativeMass1D L β v θ ρ g * softmaxNormSq1D L β v θ ρ g) +
          3 * β ^ 2 * (4 * softmaxNormSq1D L β v θ ρ g *
              (∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
            4 * informativeMass1D L β v θ ρ g * (softmaxNormSq1D L β v θ ρ g) ^ 2 -
            3 * (∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 3) +
            3 * informativeMass1D L β v θ ρ g *
              (∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 3))) ∂(stdGaussianPi L) :=
  (hasDerivAt_reducedObjective1D L d β v θ ρ).deriv

end SmoothDeriv

/-! ### 4. Partition Sub-Weight Decomposition and Remainder Bound -/

section PartitionBound

/-- Sub-partition squared norm on the informative tokens:
`(∑_{i ∈ ℐ} exp(2 β g_i)) / (∑_{i ∈ ℐ} exp(β g_i))²`. -/
noncomputable def infSubNormSq1D {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) : ℝ :=
  (∑ i ∈ informativeSet v, Real.exp (2 * β * g i)) /
    (∑ i ∈ informativeSet v, Real.exp (β * g i)) ^ 2

lemma infSubNormSq1D_def {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) :
    infSubNormSq1D β v g = (∑ i ∈ informativeSet v, Real.exp (2 * β * g i)) /
      (∑ i ∈ informativeSet v, Real.exp (β * g i)) ^ 2 := by rfl

/-- Sub-partition squared norm on the noise tokens:
`(∑_{j ∈ 𝒩_o} exp(2 β g_j)) / (∑_{j ∈ 𝒩_o} exp(β g_j))²`. -/
noncomputable def noiseSubNormSq1D {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) : ℝ :=
  (∑ j ∈ noiseSet v, Real.exp (2 * β * g j)) /
    (∑ j ∈ noiseSet v, Real.exp (β * g j)) ^ 2

lemma noiseSubNormSq1D_def {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) :
    noiseSubNormSq1D β v g = (∑ j ∈ noiseSet v, Real.exp (2 * β * g j)) /
      (∑ j ∈ noiseSet v, Real.exp (β * g j)) ^ 2 := by rfl

private lemma finset_exp_ratio_le_one {L : ℕ} (s : Finset (Fin L)) (β : ℝ) (g : Fin L → ℝ) :
    (∑ i ∈ s, Real.exp (2 * β * g i)) / (∑ i ∈ s, Real.exp (β * g i)) ^ 2 ≤ 1 := by
  by_cases hs : s.Nonempty
  · rw [div_le_one (sq_pos_of_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs))]
    simp_rw [show ∀ i : Fin L, Real.exp (2 * β * g i) = (Real.exp (β * g i)) ^ 2 from
      fun i ↦ by rw [sq, ← Real.exp_add]; congr 1; ring]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

lemma infSubNormSq1D_nonneg {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) :
    0 ≤ infSubNormSq1D β v g := by
  rw [infSubNormSq1D_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) (sq_nonneg _)

lemma infSubNormSq1D_le_one {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) :
    infSubNormSq1D β v g ≤ 1 := by
  rw [infSubNormSq1D_def]; exact finset_exp_ratio_le_one (informativeSet v) β g

lemma noiseSubNormSq1D_nonneg {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) :
    0 ≤ noiseSubNormSq1D β v g := by
  rw [noiseSubNormSq1D_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) (sq_nonneg _)

lemma noiseSubNormSq1D_le_one {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) :
    noiseSubNormSq1D β v g ≤ 1 := by
  rw [noiseSubNormSq1D_def]; exact finset_exp_ratio_le_one (noiseSet v) β g

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_exp_ratio {L : ℕ} (s : Finset (Fin L)) (hs : s.Nonempty)
    (β : ℝ) : Continuous (fun g : Fin L → ℝ ↦
      (∑ i ∈ s, Real.exp (2 * β * g i)) / (∑ i ∈ s, Real.exp (β * g i)) ^ 2) :=
  Continuous.div
    (continuous_finset_sum_real s fun i _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply i)))
    ((continuous_finset_sum_real s fun i _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))).pow 2)
    fun _ ↦ (sq_pos_of_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs)).ne'

lemma continuous_infSubNormSq1D {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hR : (informativeSet v).Nonempty) : Continuous (infSubNormSq1D β v) := by
  have hfun : infSubNormSq1D β v = fun g ↦ (∑ i ∈ informativeSet v, Real.exp (2 * β * g i)) /
      (∑ i ∈ informativeSet v, Real.exp (β * g i)) ^ 2 := funext fun g ↦ infSubNormSq1D_def β v g
  rw [hfun]; exact continuous_finset_exp_ratio (informativeSet v) hR β

lemma continuous_noiseSubNormSq1D {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hN : (noiseSet v).Nonempty) : Continuous (noiseSubNormSq1D β v) := by
  have hfun : noiseSubNormSq1D β v = fun g ↦ (∑ j ∈ noiseSet v, Real.exp (2 * β * g j)) /
      (∑ j ∈ noiseSet v, Real.exp (β * g j)) ^ 2 := funext fun g ↦ noiseSubNormSq1D_def β v g
  rw [hfun]; exact continuous_finset_exp_ratio (noiseSet v) hN β

/-- Partition decomposition and remainder bound for `deriv (reducedObjective1D L d β v θ) ρ` on
`ρ ∈ [-1, 1]` when `v` is a binary partition indicator with nonempty informative and noise sets. -/
theorem deriv_reducedObjective1D_partition_bound {L d : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v) (hR : (informativeSet v).Nonempty)
    (hN : (noiseSet v).Nonempty) (θ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    |deriv (reducedObjective1D L d β v θ) ρ -
        2 * β * θ * ∫ g, informativeMass1D L β v θ ρ g *
          (1 + θ ^ 2 * informativeMass1D L β v θ ρ g * (1 - informativeMass1D L β v θ ρ g) +
            β * θ * ρ * (1 - informativeMass1D L β v θ ρ g)) ∂(stdGaussianPi L)| ≤
      (6 * |β| * |θ| + 32 * β ^ 2 * θ ^ 2 + 4 * ((d : ℝ) + β ^ 2) * |β| * |θ| +
          84 * |β| ^ 3 * |θ|) *
        ∫ g, informativeMass1D L β v θ ρ g * (infSubNormSq1D β v g + noiseSubNormSq1D β v g)
          ∂(stdGaussianPi L) := by
  have hL_ne : NeZero L := ⟨by
    have := card_informative_add_noise hv; have := Finset.card_pos.mpr hR; omega⟩
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr hρ
  rw [deriv_reducedObjective1D_eq]
  have ha := closedSmooth_alpha β v θ; have hS := closedSmooth_SL β v θ
  let w : ∀ i : Fin L, ClosedSmooth L β v θ (fun r g ↦ softmaxWeight1D L β v θ r g i) :=
    ClosedSmooth.weight
  have hV2 := ClosedSmooth.sum Finset.univ fun i _ ↦ ((w i).pow 2).const_mul (v i)
  have hV3 := ClosedSmooth.sum Finset.univ fun i _ ↦ ((w i).pow 3).const_mul (v i)
  have ha3 := ClosedSmooth.sum Finset.univ fun i _ ↦ (w i).pow 3
  have hM2 := ClosedSmooth.sum Finset.univ fun i _ ↦ (w i).const_mul ((v i) ^ 2)
  have hM2_2 := ClosedSmooth.sum Finset.univ fun i _ ↦ ((w i).pow 2).const_mul ((v i) ^ 2)
  let cM := (ha.mul (((ClosedSmooth.const 1).add ((ha.const_mul (θ ^ 2)).mul
    ((ClosedSmooth.const 1).sub ha))).add (((ClosedSmooth.const 1).sub ha).const_mul
    (β * θ * ρ)))).const_mul (2 * β * θ)
  let cF4 := ((((hS.const_mul 4).mul hV2).sub ((ha.const_mul 4).mul (hS.pow 2))).sub
    (hV3.const_mul 3)).add ((ha.const_mul 3).mul ha3)
  let cF2 := (((hM2_2.sub ((ha.const_mul 3).mul hV2)).sub (hM2.mul hS)).add
    (((ha.pow 2).const_mul 3).mul hS)).const_mul (2 * β * θ * ρ)
  let cF := ((((((((ha.const_mul (θ ^ 2)).mul (hM2.sub (ha.pow 2))).add ha).add
    ((hM2.sub (ha.pow 2)).const_mul (β * θ * ρ))).add (hV2.sub ((ha.const_mul 2).mul hS))).add
    cF2).add ((hV2.sub (ha.mul hS)).const_mul ((d : ℝ) - β ^ 2))).add
    (cF4.const_mul (3 * β ^ 2))).const_mul (2 * β * θ)
  have hv_sq : ∀ i : Fin L, (v i) ^ 2 = v i := fun i ↦ by rcases hv i with h | h <;> simp [h]
  have hv_nn : ∀ i : Fin L, 0 ≤ v i := fun i ↦ by rcases hv i with h | h <;> simp [h]
  have hv_le : ∀ i : Fin L, v i ≤ 1 := fun i ↦ by rcases hv i with h | h <;> simp [h]
  let cR1 := hV2.sub ((ha.const_mul 2).mul hS)
  let cR2 := (((hV2.sub ((ha.const_mul 3).mul hV2)).sub (ha.mul hS)).add
    (((ha.pow 2).const_mul 3).mul hS)).const_mul (2 * β * θ * ρ)
  let cR3 := (hV2.sub (ha.mul hS)).const_mul ((d : ℝ) - β ^ 2)
  let cR := (((cR1.add cR2).add cR3).add (cF4.const_mul (3 * β ^ 2))).const_mul (2 * β * θ)
  let Rfn : (Fin L → ℝ) → ℝ := fun g ↦ 2 * β * θ *
    (((∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
        2 * informativeMass1D L β v θ ρ g * softmaxNormSq1D L β v θ ρ g) +
      2 * β * θ * ρ * ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
        3 * informativeMass1D L β v θ ρ g *
          (∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
        informativeMass1D L β v θ ρ g * softmaxNormSq1D L β v θ ρ g +
        3 * (informativeMass1D L β v θ ρ g) ^ 2 * softmaxNormSq1D L β v θ ρ g) +
      ((d : ℝ) - β ^ 2) * ((∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
        informativeMass1D L β v θ ρ g * softmaxNormSq1D L β v θ ρ g) +
      3 * β ^ 2 * (4 * softmaxNormSq1D L β v θ ρ g *
          (∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2) -
        4 * informativeMass1D L β v θ ρ g * (softmaxNormSq1D L β v θ ρ g) ^ 2 -
        3 * (∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 3) +
        3 * informativeMass1D L β v θ ρ g *
          (∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 3)))
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (cF.integrable ρ) (cM.integrable ρ)]
  refine (congrArg abs (integral_congr_ae (Filter.Eventually.of_forall fun g ↦
    show _ = Rfn g from ?_))).trans_le ?_
  · have h1 : ∑ i : Fin L, (v i) ^ 2 * softmaxWeight1D L β v θ ρ g i =
        informativeMass1D L β v θ ρ g := by
      rw [informativeMass1D_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hv_sq i]
    have h2 : ∑ i : Fin L, (v i) ^ 2 * (softmaxWeight1D L β v θ ρ g i) ^ 2 =
        ∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hv_sq i]
    dsimp only [Pi.sub_apply, Rfn]; rw [h1, h2]; ring
  let K : ℝ := 6 * |β| * |θ| + 32 * β ^ 2 * θ ^ 2 + 4 * ((d : ℝ) + β ^ 2) * |β| * |θ| +
    84 * |β| ^ 3 * |θ|
  have hEnv_int : Integrable (fun g ↦ K * (informativeMass1D L β v θ ρ g *
      (infSubNormSq1D β v g + noiseSubNormSq1D β v g))) (stdGaussianPi L) :=
    integrable_bounded_stdGaussianPi
      (continuous_const.mul ((continuous_informativeMass1D β v θ ρ).mul
        ((continuous_infSubNormSq1D β hR).add (continuous_noiseSubNormSq1D β hN))))
      (C := |K| * 2) fun g ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (informativeMass1D_nonneg β hv_nn θ ρ g),
          abs_of_nonneg (add_nonneg (infSubNormSq1D_nonneg β v g) (noiseSubNormSq1D_nonneg β v g))]
        have h1 : informativeMass1D L β v θ ρ g * (infSubNormSq1D β v g + noiseSubNormSq1D β v g) ≤
            1 * (1 + 1) :=
          mul_le_mul (informativeMass1D_le_one β hv_le θ ρ g)
            (add_le_add (infSubNormSq1D_le_one β v g) (noiseSubNormSq1D_le_one β v g))
            (add_nonneg (infSubNormSq1D_nonneg β v g) (noiseSubNormSq1D_nonneg β v g)) zero_le_one
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (cR.integrable ρ).abs hEnv_int fun g ↦ ?_).trans_eq (integral_const_mul K _))
  set α := informativeMass1D L β v θ ρ g
  set S_L := softmaxNormSq1D L β v θ ρ g
  set V2 := ∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 2
  set V3 := ∑ i : Fin L, v i * (softmaxWeight1D L β v θ ρ g i) ^ 3
  set A3 := ∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 3
  set S_inf := infSubNormSq1D β v g
  set S_noise := noiseSubNormSq1D β v g
  set M₀ := α * (S_inf + S_noise)
  have hα0 : 0 ≤ α := informativeMass1D_nonneg β hv_nn θ ρ g
  have hα1 : α ≤ 1 := informativeMass1D_le_one β hv_le θ ρ g
  have hS0 : 0 ≤ S_L := softmaxNormSq1D_nonneg β v θ ρ g
  have hS1 : S_L ≤ 1 := softmaxNormSq1D_le_one β v θ ρ g
  have hSi0 : 0 ≤ S_inf := infSubNormSq1D_nonneg β v g
  have hSn0 : 0 ≤ S_noise := noiseSubNormSq1D_nonneg β v g
  have hM₀0 : 0 ≤ M₀ := mul_nonneg hα0 (add_nonneg hSi0 hSn0)
  let Z : ℝ := ∑ j : Fin L, Real.exp (β * (θ * v j * ρ + g j))
  let A₀ : ℝ := ∑ i ∈ informativeSet v, Real.exp (β * g i)
  let B₀ : ℝ := ∑ j ∈ noiseSet v, Real.exp (β * g j)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hA₀_pos : 0 < A₀ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hR
  have hB₀_pos : 0 < B₀ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hN
  have ha_inf : ∀ i ∈ informativeSet v,
      softmaxWeight1D L β v θ ρ g i = Real.exp (β * θ * ρ) * Real.exp (β * g i) / Z :=
    fun i hi ↦ by
      rw [softmaxWeight1D_def, mem_informativeSet_iff.mp hi]
      congr 1; rw [← Real.exp_add]; congr 1; ring
  have ha_noise : ∀ j ∈ noiseSet v,
      softmaxWeight1D L β v θ ρ g j = Real.exp (β * g j) / Z := fun j hj ↦ by
    rw [softmaxWeight1D_def, mem_noiseSet_iff.mp hj]; congr 1; congr 1; ring
  have hα_eq : α = Real.exp (β * θ * ρ) * A₀ / Z := by
    dsimp [α]
    rw [informativeMass1D_eq_sum_informativeSet β hv θ ρ g, Finset.sum_congr rfl ha_inf,
      ← Finset.sum_div, ← Finset.mul_sum]
  have h1α_eq : 1 - α = B₀ / Z := by
    have hsum : (∑ i ∈ informativeSet v, softmaxWeight1D L β v θ ρ g i) +
        (∑ j ∈ noiseSet v, softmaxWeight1D L β v θ ρ g j) = 1 := by
      rw [sum_informative_noise hv, sum_softmaxWeight1D_eq_one]
    rw [← informativeMass1D_eq_sum_informativeSet β hv θ ρ g] at hsum
    calc 1 - α = ∑ j ∈ noiseSet v, softmaxWeight1D L β v θ ρ g j := by linarith
      _ = B₀ / Z := by rw [Finset.sum_congr rfl ha_noise, ← Finset.sum_div]
  have hsum_inf_sq :
      ∑ i ∈ informativeSet v, (softmaxWeight1D L β v θ ρ g i) ^ 2 = α ^ 2 * S_inf := by
    have h1 : ∀ i ∈ informativeSet v, (softmaxWeight1D L β v θ ρ g i) ^ 2 =
        (Real.exp (β * θ * ρ) / Z) ^ 2 * Real.exp (2 * β * g i) := fun i hi ↦ by
      rw [ha_inf i hi, div_pow, mul_pow, ← Real.exp_nat_mul (β * g i) 2]
      have : Real.exp ((2 : ℕ) * (β * g i)) = Real.exp (2 * β * g i) := by
        congr 1; push_cast; ring
      rw [this]; ring
    dsimp [S_inf]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, show Real.exp (β * θ * ρ) / Z = α / A₀ from by
      rw [hα_eq]; field_simp [hZ_pos.ne', hA₀_pos.ne'], div_pow, infSubNormSq1D_def]
    ring
  have hsum_noise_sq : ∑ j ∈ noiseSet v, (softmaxWeight1D L β v θ ρ g j) ^ 2 =
      (1 - α) ^ 2 * S_noise := by
    have h1 : ∀ j ∈ noiseSet v, (softmaxWeight1D L β v θ ρ g j) ^ 2 =
        (1 / Z) ^ 2 * Real.exp (2 * β * g j) := fun j hj ↦ by
      rw [ha_noise j hj, div_pow, ← Real.exp_nat_mul (β * g j) 2]
      have : Real.exp ((2 : ℕ) * (β * g j)) = Real.exp (2 * β * g j) := by
        congr 1; push_cast; ring
      rw [this]; ring
    dsimp [S_noise]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, show (1 / Z : ℝ) = (1 - α) / B₀ from by
      rw [h1α_eq]; field_simp [hZ_pos.ne', hB₀_pos.ne'], div_pow, noiseSubNormSq1D_def]
    ring
  have hV2_eq : V2 = α ^ 2 * S_inf := by
    dsimp [V2]
    rw [← sum_informative_noise hv]
    rw [Finset.sum_congr (s₁ := informativeSet v) rfl fun i hi ↦ by
      rw [mem_informativeSet_iff.mp hi, one_mul]]
    rw [Finset.sum_eq_zero (s := noiseSet v) fun j hj ↦ by rw [mem_noiseSet_iff.mp hj, zero_mul],
      add_zero, hsum_inf_sq]
  have hS_eq : S_L = α ^ 2 * S_inf + (1 - α) ^ 2 * S_noise := by
    dsimp [S_L]; rw [softmaxNormSq1D_def, ← sum_informative_noise hv, hsum_inf_sq, hsum_noise_sq]
  have hV2_bd : V2 ≤ M₀ := by
    rw [hV2_eq]
    have h1 : α ^ 2 * S_inf ≤ α * S_inf := mul_le_mul_of_nonneg_right (by nlinarith) hSi0
    nlinarith [mul_nonneg hα0 hSn0]
  have hV2_0 : 0 ≤ V2 := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv_nn i) (sq_nonneg _)
  have hαS_bd : α * S_L ≤ M₀ := by
    rw [hS_eq, mul_add]
    have h1 : α * (α ^ 2 * S_inf) ≤ α * S_inf :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hSi0 (by nlinarith)) hα0
    have h2 : α * ((1 - α) ^ 2 * S_noise) ≤ α * S_noise :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hSn0 (by nlinarith)) hα0
    linarith [show M₀ = α * S_inf + α * S_noise from mul_add _ _ _]
  have hV3_0 : 0 ≤ V3 := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hv_nn i) (pow_nonneg (softmaxWeight1D_nonneg β v θ ρ g i) 3)
  have hV3_bd : V3 ≤ M₀ := le_trans (Finset.sum_le_sum fun i _ ↦ by
    have ha0 := softmaxWeight1D_nonneg β v θ ρ g i
    have ha1 := softmaxWeight1D_le_one β v θ ρ g i
    exact mul_le_mul_of_nonneg_left (by nlinarith) (hv_nn i)) hV2_bd
  have hA3_0 : 0 ≤ A3 :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (softmaxWeight1D_nonneg β v θ ρ g i) 3
  have hA3_bd : A3 ≤ S_L := Finset.sum_le_sum fun i _ ↦ by
    have ha0 := softmaxWeight1D_nonneg β v θ ρ g i
    have ha1 := softmaxWeight1D_le_one β v θ ρ g i
    nlinarith
  have hb1 : |V2 - 2 * α * S_L| ≤ 3 * M₀ := (abs_sub _ _).trans (by
    rw [abs_of_nonneg hV2_0, abs_of_nonneg (by positivity)]; linarith)
  have hb2 : |2 * β * θ * ρ * (V2 - 3 * α * V2 - α * S_L + 3 * α ^ 2 * S_L)| ≤
      16 * |β| * |θ| * M₀ := by
    rw [abs_mul]
    have hcoeff : |2 * β * θ * ρ| ≤ 2 * |β| * |θ| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (by positivity) hρ_abs
    have hαV2 : α * V2 ≤ M₀ := (mul_le_of_le_one_left hV2_0 hα1).trans hV2_bd
    have hα2S : α ^ 2 * S_L ≤ M₀ :=
      (by ring : α ^ 2 * S_L = α * (α * S_L)) ▸
        (mul_le_mul hα1 hαS_bd (mul_nonneg hα0 hS0) zero_le_one).trans_eq (one_mul _)
    have hinner : |V2 - 3 * α * V2 - α * S_L + 3 * α ^ 2 * S_L| ≤ 8 * M₀ := by
      have ha1 := abs_add_le (V2 - 3 * α * V2 - α * S_L) (3 * α ^ 2 * S_L)
      have ha2 := abs_sub (V2 - 3 * α * V2) (α * S_L)
      have ha3 := abs_sub V2 (3 * α * V2)
      rw [abs_of_nonneg (by positivity : 0 ≤ 3 * α ^ 2 * S_L)] at ha1
      rw [abs_of_nonneg (mul_nonneg hα0 hS0)] at ha2
      rw [abs_of_nonneg hV2_0, abs_of_nonneg (by positivity : 0 ≤ 3 * α * V2)] at ha3
      linarith
    exact (mul_le_mul hcoeff hinner (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hb3 : |((d : ℝ) - β ^ 2) * (V2 - α * S_L)| ≤ 2 * ((d : ℝ) + β ^ 2) * M₀ := by
    rw [abs_mul]
    have hcoeff : |(d : ℝ) - β ^ 2| ≤ (d : ℝ) + β ^ 2 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg d), abs_of_nonneg (sq_nonneg β)])
    have hinner : |V2 - α * S_L| ≤ 2 * M₀ := (abs_sub _ _).trans (by
      rw [abs_of_nonneg hV2_0, abs_of_nonneg (mul_nonneg hα0 hS0)]; linarith)
    exact (mul_le_mul hcoeff hinner (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hb4 : |3 * β ^ 2 * (4 * S_L * V2 - 4 * α * S_L ^ 2 - 3 * V3 + 3 * α * A3)| ≤
      42 * β ^ 2 * M₀ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * β ^ 2)]
    have hSV2 : S_L * V2 ≤ M₀ := (mul_le_of_le_one_left hV2_0 hS1).trans hV2_bd
    have hαS2 : α * S_L ^ 2 ≤ M₀ :=
      (by ring : α * S_L ^ 2 = (α * S_L) * S_L) ▸
        (mul_le_mul hαS_bd hS1 hS0 hM₀0).trans_eq (mul_one _)
    have hαA3 : α * A3 ≤ M₀ := (mul_le_mul_of_nonneg_left hA3_bd hα0).trans hαS_bd
    have hinner : |4 * S_L * V2 - 4 * α * S_L ^ 2 - 3 * V3 + 3 * α * A3| ≤ 14 * M₀ := by
      have ha1 := abs_add_le (4 * S_L * V2 - 4 * α * S_L ^ 2 - 3 * V3) (3 * α * A3)
      have ha2 := abs_sub (4 * S_L * V2 - 4 * α * S_L ^ 2) (3 * V3)
      have ha3 := abs_sub (4 * S_L * V2) (4 * α * S_L ^ 2)
      rw [abs_of_nonneg (by positivity : 0 ≤ 3 * α * A3)] at ha1
      rw [abs_of_nonneg (by positivity : 0 ≤ 3 * V3)] at ha2
      rw [abs_of_nonneg (by positivity : 0 ≤ 4 * S_L * V2),
        abs_of_nonneg (by positivity : 0 ≤ 4 * α * S_L ^ 2)] at ha3
      linarith
    exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
  dsimp only [Rfn]
  rw [abs_mul, show |2 * β * θ| = 2 * |β| * |θ| from by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
  have htot : |(V2 - 2 * α * S_L) +
      2 * β * θ * ρ * (V2 - 3 * α * V2 - α * S_L + 3 * α ^ 2 * S_L) +
      ((d : ℝ) - β ^ 2) * (V2 - α * S_L) +
      3 * β ^ 2 * (4 * S_L * V2 - 4 * α * S_L ^ 2 - 3 * V3 + 3 * α * A3)| ≤
      (3 + 16 * |β| * |θ| + 2 * ((d : ℝ) + β ^ 2) + 42 * β ^ 2) * M₀ := by
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hb1 hb2)) hb3)) hb4)
    linarith
  refine (mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 2 * |β| * |θ|)).trans_eq ?_
  have hsq1 : |β| * |β| = β ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
  have hsq2 : |θ| * |θ| = θ ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
  have h3 : |β| ^ 3 = |β| * β ^ 2 := by rw [pow_succ, sq_abs, mul_comm]
  calc 2 * |β| * |θ| * ((3 + 16 * |β| * |θ| + 2 * ((d : ℝ) + β ^ 2) + 42 * β ^ 2) * M₀)
      = (6 * |β| * |θ| + 32 * (|β| * |β|) * (|θ| * |θ|) + 4 * ((d : ℝ) + β ^ 2) * |β| * |θ| +
          84 * (|β| * β ^ 2) * |θ|) * M₀ := by ring
    _ = K * M₀ := by dsimp [K]; rw [hsq1, hsq2, h3]

end PartitionBound

end Papers.arxiv_2606_22406
