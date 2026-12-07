module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Piaseczny, Md Kamran Chowdhury
   Shisher, Shiqiang Wang, Christopher G. Brinton, "Distributed Learning with Selective State
   Space Models: Architecture-Aware Convergence Analysis", arXiv:2610.02659 (v2),
   https://arxiv.org/abs/2610.02659v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02659.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Polymorphic Hilbert-Space Stochastic Moments and FedProx / FedAvg Engine

General finite-dimensional real Hilbert-space stochastic-gradient moment bounds, mini-batch
variance identities, total-variation heterogeneity bounds, proximal iterate contractions, and
nonconvex full-participation FedProx / FedAvg stationarity theorems, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_02659.norm_integral_sub_le_two_mul_totalVariationDist`: vector-valued
  bounded integral difference bound under `totalVariationDist`.
- `Papers.arxiv_2610_02659.isProbabilityMeasure_mixtureMeasure`,
  `Papers.arxiv_2610_02659.integral_mixtureMeasure`,
  `Papers.arxiv_2610_02659.gradient_federatedGlobalObj`,
  `Papers.arxiv_2610_02659.heterogeneity_grad_diff_le_four_mul_tv`: client mixture distribution
  properties and total-variation gradient heterogeneity bound.
- `Papers.arxiv_2610_02659.second_moment_le_sq`,
  `Papers.arxiv_2610_02659.miniBatchGrad_integral_eq`,
  `Papers.arxiv_2610_02659.miniBatchGrad_variance_eq`,
  `Papers.arxiv_2610_02659.miniBatchGrad_variance_le`: stochastic second-moment and mini-batch
  variance bounds.
- `Papers.arxiv_2610_02659.lipschitz_smooth_descent`,
  `Papers.arxiv_2610_02659.fedProxRoundLocal_norm_sub_le`,
  `Papers.arxiv_2610_02659.fedProxRoundAgg_sub_norm_le`,
  `Papers.arxiv_2610_02659.aestronglyMeasurable_uncurry_on_separable`: smooth descent,
  proximal displacement contraction, and Carathéodory random-iterate measurability.

## Source correspondence

Formalizes `arXiv:2610.02659v2`, `appendix.tex`:
- `\label{lem:ssm_fedavg_g_constant}`,
  `\label{cor:fedprox_ssm_convergence}`.
- `\label{lem:multilayer_ssm_fedavg_g_constant}`,
  `\label{thm:multilayer_fedprox_ssm_convergence}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_02659

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Vector-Valued Total-Variation Integral Inequality -/

private theorem abs_measureReal_sub_le_totalVariationDist {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set α} (hs : MeasurableSet s) :
    |P.real s - Q.real s| ≤ totalVariationDist P Q :=
  le_csSup ⟨MeasureTheory.tvDist P Q, fun _ ⟨_, hA, hEq⟩ ↦
    hEq ▸ MeasureTheory.abs_measureReal_sub_le_tvDist hA⟩ ⟨s, hs, rfl⟩

/-- Vector-valued bounded expectation difference under `totalVariationDist`: if `g` is bounded
almost everywhere by `G` under probability measures `P` and `Q`, then
`‖𝔼_P[g] - 𝔼_Q[g]‖ ≤ 2 G TV(P, Q)`. -/
theorem norm_integral_sub_le_two_mul_totalVariationDist
    {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → H} {G : ℝ} (hG : 0 ≤ G)
    (hgP : Integrable g P) (hgQ : Integrable g Q)
    (hbP : ∀ᵐ ξ ∂P, ‖g ξ‖ ≤ G) (hbQ : ∀ᵐ ξ ∂Q, ‖g ξ‖ ≤ G) :
    ‖∫ ξ, g ξ ∂P - ∫ ξ, g ξ ∂Q‖ ≤ 2 * G * totalVariationDist P Q := by
  set v : H := ∫ ξ, g ξ ∂P - ∫ ξ, g ξ ∂Q
  by_cases hv : ‖v‖ = 0
  · rw [hv]; exact mul_nonneg (by linarith) (totalVariationDist_nonneg P Q)
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    let u : H := (‖v‖⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have huv : ⟪u, v⟫ = ‖v‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    let φ : α → ℝ := fun ξ ↦ ⟪u, g ξ⟫
    have hφP : Integrable φ P := (innerSL ℝ u).integrable_comp hgP
    have hφQ : Integrable φ Q := (innerSL ℝ u).integrable_comp hgQ
    have hφ_sub : ∫ ξ, φ ξ ∂P - ∫ ξ, φ ξ ∂Q = ‖v‖ := by
      rw [show (∫ ξ, φ ξ ∂P) = ⟪u, ∫ ξ, g ξ ∂P⟫ from integral_inner hgP u,
        show (∫ ξ, φ ξ ∂Q) = ⟪u, ∫ ξ, g ξ ∂Q⟫ from integral_inner hgQ u,
        ← inner_sub_right, huv]
    let ψ : α → ℝ := fun ξ ↦ φ ξ + G
    have hψP : Integrable ψ P := hφP.add (integrable_const G)
    have hψQ : Integrable ψ Q := hφQ.add (integrable_const G)
    have hψ_nn_Q : 0 ≤ᵐ[Q] ψ := by
      filter_upwards [hbQ] with ξ hξ
      have h1 : |φ ξ| ≤ G :=
        (abs_real_inner_le_norm u (g ξ)).trans (by rw [hu_norm, one_mul]; exact hξ)
      change 0 ≤ φ ξ + G; linarith [(abs_le.mp h1).1]
    have hψ_ub_P : 0 ≤ᵐ[P] fun ξ ↦ 2 * G - ψ ξ := by
      filter_upwards [hbP] with ξ hξ
      have h1 : |φ ξ| ≤ G :=
        (abs_real_inner_le_norm u (g ξ)).trans (by rw [hu_norm, one_mul]; exact hξ)
      change 0 ≤ 2 * G - (φ ξ + G); linarith [(abs_le.mp h1).2]
    obtain ⟨s, hs⟩ := exists_isHahnDecomposition Q P
    have h_compl : ∫ ξ in sᶜ, ψ ξ ∂P ≤ ∫ ξ in sᶜ, ψ ξ ∂Q :=
      integral_mono_measure hs.ge_on_compl (ae_restrict_of_ae hψ_nn_Q) hψQ.integrableOn
    have h_on_s : ∫ ξ in s, (2 * G - ψ ξ) ∂Q ≤ ∫ ξ in s, (2 * G - ψ ξ) ∂P :=
      integral_mono_measure hs.le_on (ae_restrict_of_ae hψ_ub_P)
        ((integrable_const (2 * G)).sub hψP).integrableOn
    rw [integral_sub integrableOn_const hψQ.integrableOn,
      integral_sub integrableOn_const hψP.integrableOn,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at h_on_s
    have hψ_diff : ∫ ξ, ψ ξ ∂P - ∫ ξ, ψ ξ ∂Q = ‖v‖ := by
      rw [integral_add hφP (integrable_const G), integral_add hφQ (integrable_const G),
        integral_const, integral_const]
      simp [Measure.real, hφ_sub]
    have hsplitP := (integral_add_compl hs.measurableSet hψP).symm
    have hsplitQ := (integral_add_compl hs.measurableSet hψQ).symm
    have htv := (le_abs_self (P.real s - Q.real s)).trans
      (abs_measureReal_sub_le_totalVariationDist P Q hs.measurableSet)
    nlinarith

/-! ### Mixture Distribution, Global Objective Gradient, and Client Heterogeneity -/

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (u : Finset ι) (μ : ι → Measure α) (s : Set α) :
    (∑ i ∈ u, μ i) s = ∑ i ∈ u, μ i s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => simp [Finset.sum_insert ha, ih]

private theorem integral_comp_measurePreserving {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → E}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map f) := by rwa [hf.map_eq]
  rw [← integral_map hf.measurable.aemeasurable hg', hf.map_eq]

/-- Weighted mixture `mixtureMeasure p P` of probability measures is a probability measure. -/
theorem isProbabilityMeasure_mixtureMeasure {α : Type*} [MeasurableSpace α] {K : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    {P : Fin K → Measure α} [∀ k, IsProbabilityMeasure (P k)] :
    IsProbabilityMeasure (mixtureMeasure p P) := by
  refine ⟨?_⟩
  rw [mixtureMeasure_def, finset_sum_measure_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hp_nn k), hp_sum, ENNReal.ofReal_one]

/-- Null sets shared across all client distributions remain null under `mixtureMeasure p P`. -/
theorem mixtureMeasure_null_of_forall_null {α : Type*} [MeasurableSpace α] {K : ℕ}
    (p : Fin K → ℝ) {P : Fin K → Measure α} {s : Set α}
    (hs : ∀ k, P k s = 0) : mixtureMeasure p P s = 0 := by
  rw [mixtureMeasure_def, finset_sum_measure_apply]; simp [hs]

/-- Integrability and linearity of expectation under `mixtureMeasure p P`. -/
theorem integral_mixtureMeasure {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {K : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k)
    {P : Fin K → Measure α} {g : α → H} (hg : ∀ k, Integrable g (P k)) :
    Integrable g (mixtureMeasure p P) ∧
      ∫ ξ, g ξ ∂mixtureMeasure p P = ∑ k : Fin K, p k • ∫ ξ, g ξ ∂P k := by
  have hk : ∀ k, Integrable g (ENNReal.ofReal (p k) • P k) := fun k ↦
    (hg k).smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr fun k _ ↦ hk k, ?_⟩
  rw [mixtureMeasure_def, integral_finsetSum_measure (fun k _ ↦ hk k)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hp_nn k)]

/-- Differentiability and Fréchet derivative of `federatedGlobalObj p L_client`. -/
theorem fderiv_federatedGlobalObj {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {K : ℕ}
    (p : Fin K → ℝ) {L_client : Fin K → H → ℝ} {W : H}
    (hd : ∀ k, DifferentiableAt ℝ (L_client k) W) :
    DifferentiableAt ℝ (federatedGlobalObj p L_client) W ∧
      fderiv ℝ (federatedGlobalObj p L_client) W =
        ∑ k : Fin K, p k • fderiv ℝ (L_client k) W := by
  have hhas : HasFDerivAt (federatedGlobalObj p L_client)
      (∑ k : Fin K, p k • fderiv ℝ (L_client k) W) W :=
    (HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
      (hd k).hasFDerivAt.const_smul (p k)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [federatedGlobalObj_def])
  exact ⟨hhas.differentiableAt, hhas.fderiv⟩

/-- Gradient formula `∇ f(W) = ∑_k p_k ∇ 𝓛_k(W)` for `federatedGlobalObj p L_client`. -/
theorem gradient_federatedGlobalObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : ℕ}
    (p : Fin K → ℝ) {L_client : Fin K → H → ℝ} {W : H}
    (hd : ∀ k, DifferentiableAt ℝ (L_client k) W) :
    DifferentiableAt ℝ (federatedGlobalObj p L_client) W ∧
      ∇ (federatedGlobalObj p L_client) W = ∑ k : Fin K, p k • ∇ (L_client k) W := by
  have hhas : HasGradientAt (federatedGlobalObj p L_client)
      (∑ k : Fin K, p k • ∇ (L_client k) W) W := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]; simp_rw [map_smul]
    exact (HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
      (hasGradientAt_iff_hasFDerivAt.mp (hd k).hasGradientAt).const_smul (p k))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [federatedGlobalObj_def])
  exact ⟨hhas.differentiableAt, hhas.gradient⟩

/-- Client gradient heterogeneity bound:
`∑_k p_k ‖∇ 𝓛_k(W) - ∇ f(W)‖² ≤ 4 G² 𝓗_TV`. -/
theorem heterogeneity_grad_diff_le_four_mul_tv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {D K : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {L_seq : H → SeqPair D → ℝ} {L_client : Fin K → H → ℝ} {S_nbhd : Set H}
    (hUnbiased : ∀ k, UnbiasedGradOn L_seq (P k) (L_client k) S_nbhd)
    {G : ℝ} (hG : 0 ≤ G)
    (hb : ∀ W ∈ S_nbhd, ∀ ξ ∈ Z, ‖∇ (fun V ↦ L_seq V ξ) W‖ ≤ G)
    {W : H} (hW : W ∈ S_nbhd) :
    ∑ k : Fin K, p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ^ 2 ≤
      4 * G ^ 2 * heterogeneityTV p P := by
  let Pbar := mixtureMeasure p P
  let _ : IsProbabilityMeasure Pbar := isProbabilityMeasure_mixtureMeasure hp_nn hp_sum
  let g : SeqPair D → H := fun ξ ↦ ∇ (fun V ↦ L_seq V ξ) W
  have hg_int : ∀ k, Integrable g (P k) := fun k ↦ (hUnbiased k W hW).2.1
  have hmix := integral_mixtureMeasure hp_nn hg_int
  have hf_eq : ∇ (federatedGlobalObj p L_client) W = ∫ ξ, g ξ ∂Pbar := by
    rw [(gradient_federatedGlobalObj p fun k ↦ (hUnbiased k W hW).1).2, hmix.2]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [(hUnbiased k W hW).2.2]
  have hb_k : ∀ k, ∀ᵐ ξ ∂P k, ‖g ξ‖ ≤ G := fun k ↦
    (show ∀ᵐ ξ ∂P k, ξ ∈ Z from mem_ae_iff.mpr (hZ k)).mono fun ξ hξ ↦ hb W hW ξ hξ
  have hb_bar : ∀ᵐ ξ ∂Pbar, ‖g ξ‖ ≤ G :=
    (show ∀ᵐ ξ ∂Pbar, ξ ∈ Z from
      mem_ae_iff.mpr (mixtureMeasure_null_of_forall_null p hZ)).mono fun ξ hξ ↦ hb W hW ξ hξ
  rw [heterogeneityTV_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hdiff : ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ≤
      2 * G * totalVariationDist (P k) Pbar := by
    rw [← (hUnbiased k W hW).2.2, hf_eq]
    exact norm_integral_sub_le_two_mul_totalVariationDist (P k) Pbar hG (hg_int k) hmix.1
      (hb_k k) hb_bar
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  have := mul_le_mul_of_nonneg_left hsq (hp_nn k)
  linarith

/-! ### Second Moment and Mini-Batch Variance Bounds -/

/-- Second-moment bound: if `‖g(ξ)‖ ≤ G` on a full-measure set `Z`,
then `‖g‖²` is integrable and `𝔼[‖g(ξ)‖²] ≤ G²`. -/
theorem second_moment_le_sq {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] {P_k : Measure α} [IsProbabilityMeasure P_k]
    {Z : Set α} (hZ : P_k Zᶜ = 0) {g : α → H} {G : ℝ}
    (hg : AEStronglyMeasurable g P_k) (hb : ∀ ξ ∈ Z, ‖g ξ‖ ≤ G) :
    Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) P_k ∧ (∫ ξ, ‖g ξ‖ ^ 2 ∂P_k) ≤ G ^ 2 := by
  have hae : ∀ᵐ ξ ∂P_k, ‖g ξ‖ ^ 2 ≤ G ^ 2 :=
    (show ∀ᵐ ξ ∂P_k, ξ ∈ Z from mem_ae_iff.mpr hZ).mono fun ξ hξ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hb ξ hξ) 2
  have hint : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) P_k :=
    Integrable.of_bound (hg.norm.pow 2) (G ^ 2)
      (hae.mono fun ξ hξ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hξ)
  exact ⟨hint, (integral_mono_ae hint (integrable_const _) hae).trans_eq (by simp [Measure.real])⟩

/-- Unbiasedness and integrability of the mini-batch gradient estimator `miniBatchGrad`. -/
theorem miniBatchGrad_integral_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {D Ξ : ℕ}
    (hΞ : 1 ≤ Ξ) {P_k : Measure (SeqPair D)} [IsProbabilityMeasure P_k]
    {L_seq : H → SeqPair D → ℝ} {L_k : H → ℝ} {S_nbhd : Set H}
    (hUnbiased : UnbiasedGradOn L_seq P_k L_k S_nbhd) {W : H} (hW : W ∈ S_nbhd) :
    Integrable (miniBatchGrad L_seq W) (miniBatchMeasure Ξ P_k) ∧
      (∫ batch, miniBatchGrad L_seq W batch ∂miniBatchMeasure Ξ P_k) = ∇ L_k W := by
  let g : SeqPair D → H := fun ξ ↦ ∇ (fun V ↦ L_seq V ξ) W
  have hg : Integrable g P_k := (hUnbiased W hW).2.1
  have hg_eval : ∀ i : Fin Ξ,
      Integrable (fun batch : MiniBatch D Ξ ↦ g (batch i)) (miniBatchMeasure Ξ P_k) := fun i ↦
    (measurePreserving_eval (fun _ : Fin Ξ ↦ P_k) i).integrable_comp_of_integrable hg
  refine ⟨(integrable_finsetSum _ fun i _ ↦ hg_eval i).smul (1 / (Ξ : ℝ)), ?_⟩
  change ∫ batch, (1 / (Ξ : ℝ)) • ∑ i : Fin Ξ, g (batch i) ∂miniBatchMeasure Ξ P_k = ∇ L_k W
  rw [integral_smul, integral_finsetSum _ fun i _ ↦ hg_eval i]
  have hi : ∀ i : Fin Ξ, (∫ batch, g (batch i) ∂miniBatchMeasure Ξ P_k) = ∇ L_k W := fun i ↦ by
    rw [show miniBatchMeasure Ξ P_k = Measure.pi (fun _ : Fin Ξ ↦ P_k) from rfl,
      integral_comp_measurePreserving (measurePreserving_eval (fun _ : Fin Ξ ↦ P_k) i)
        hg.aestronglyMeasurable, (hUnbiased W hW).2.2]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hΞ_ne : (Ξ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ hΞ_ne, one_smul]

/-- Exact mini-batch variance identity:
`𝔼[‖g_Ξ(W) - ∇ 𝓛_k(W)‖²] = (1 / Ξ) (𝔼[‖g(W; ξ)‖²] - ‖∇ 𝓛_k(W)‖²)`. -/
theorem miniBatchGrad_variance_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {D Ξ : ℕ}
    (hΞ : 1 ≤ Ξ) {P_k : Measure (SeqPair D)} [IsProbabilityMeasure P_k]
    {Z : Set (SeqPair D)} (hZ : P_k Zᶜ = 0)
    {L_seq : H → SeqPair D → ℝ} {L_k : H → ℝ} {S_nbhd : Set H}
    (hUnbiased : UnbiasedGradOn L_seq P_k L_k S_nbhd)
    {G : ℝ} {W : H} (hW : W ∈ S_nbhd)
    (hb : ∀ ξ ∈ Z, ‖∇ (fun V ↦ L_seq V ξ) W‖ ≤ G) :
    Integrable (fun batch ↦ ‖miniBatchGrad L_seq W batch - ∇ L_k W‖ ^ 2)
        (miniBatchMeasure Ξ P_k) ∧
      (∫ batch, ‖miniBatchGrad L_seq W batch - ∇ L_k W‖ ^ 2 ∂miniBatchMeasure Ξ P_k) =
        (1 / (Ξ : ℝ)) * ((∫ ξ, ‖∇ (fun V ↦ L_seq V ξ) W‖ ^ 2 ∂P_k) - ‖∇ L_k W‖ ^ 2) := by
  let ν := miniBatchMeasure Ξ P_k
  let g : SeqPair D → H := fun ξ ↦ ∇ (fun V ↦ L_seq V ξ) W
  let X : SeqPair D → H := fun ξ ↦ g ξ - ∇ L_k W
  have hg : Integrable g P_k := (hUnbiased W hW).2.1
  have hX_int : Integrable X P_k := hg.sub (integrable_const _)
  have hX_zero : ∫ ξ, X ξ ∂P_k = 0 := by
    rw [integral_sub hg (integrable_const _), (hUnbiased W hW).2.2, integral_const]
    simp [Measure.real]
  have hg2 := (second_moment_le_sq hZ hg.aestronglyMeasurable hb).1
  have hin_g : Integrable (fun ξ ↦ ⟪g ξ, ∇ L_k W⟫) P_k :=
    ((innerSL ℝ (∇ L_k W)).integrable_comp hg).congr (ae_of_all _ fun _ ↦ real_inner_comm _ _)
  have hX2_eq : ∀ ξ, ‖X ξ‖ ^ 2 = ‖g ξ‖ ^ 2 - 2 * ⟪g ξ, ∇ L_k W⟫ + ‖∇ L_k W‖ ^ 2 := fun ξ ↦ by
    simpa [X] using @norm_sub_sq_real H _ _ (g ξ) (∇ L_k W)
  have hX2_int : Integrable (fun ξ ↦ ‖X ξ‖ ^ 2) P_k :=
    ((hg2.sub (hin_g.const_mul 2)).add (integrable_const _)).congr
      (ae_of_all _ fun ξ ↦ (hX2_eq ξ).symm)
  have hX2_val : (∫ ξ, ‖X ξ‖ ^ 2 ∂P_k) = (∫ ξ, ‖g ξ‖ ^ 2 ∂P_k) - ‖∇ L_k W‖ ^ 2 := by
    have h1 := integral_add (f := fun ξ ↦ ‖g ξ‖ ^ 2 - 2 * ⟪g ξ, ∇ L_k W⟫)
      (g := fun _ ↦ ‖∇ L_k W‖ ^ 2) (hg2.sub (hin_g.const_mul 2)) (integrable_const _)
    have h2 := integral_sub (f := fun ξ ↦ ‖g ξ‖ ^ 2) (g := fun ξ ↦ 2 * ⟪g ξ, ∇ L_k W⟫)
      hg2 (hin_g.const_mul 2)
    rw [integral_congr_ae (ae_of_all _ hX2_eq), h1, h2, integral_const_mul, integral_const]
    have hin : (∫ ξ, ⟪g ξ, ∇ L_k W⟫ ∂P_k) = ‖∇ L_k W‖ ^ 2 := by
      rw [integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _), integral_inner hg,
        (hUnbiased W hW).2.2, real_inner_self_eq_norm_sq]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, hin]; ring
  have hΞ_ne : (Ξ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq_expand : ∀ batch : MiniBatch D Ξ,
      ‖miniBatchGrad L_seq W batch - ∇ L_k W‖ ^ 2 =
        (1 / (Ξ : ℝ)) ^ 2 * ∑ i : Fin Ξ, ∑ j : Fin Ξ, ⟪X (batch i), X (batch j)⟫ := fun batch ↦ by
    have hdiff : miniBatchGrad L_seq W batch - ∇ L_k W =
        (1 / (Ξ : ℝ)) • ∑ i : Fin Ξ, X (batch i) := by
      rw [miniBatchGrad_def, Finset.sum_sub_distrib, smul_sub]; congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ hΞ_ne, one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ inner_sum _ _ _
  have hprod : Integrable (fun p : SeqPair D × SeqPair D ↦ (innerSL ℝ) (X p.1) (X p.2))
      (P_k.prod P_k) :=
    hX_int.op_fst_snd (by fun_prop) ⟨‖(innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)‖, (innerSL ℝ).le_opNorm₂⟩
      hX_int
  have hij_int : ∀ i j : Fin Ξ,
      Integrable (fun batch : MiniBatch D Ξ ↦ ⟪X (batch i), X (batch j)⟫) ν := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      exact ((measurePreserving_eval (fun _ : Fin Ξ ↦ P_k) i).integrable_comp_of_integrable
        hX2_int).congr (ae_of_all _ fun _ ↦ (real_inner_self_eq_norm_sq _).symm)
    · exact (TauCeti.measurePreserving_eval_pair (fun _ : Fin Ξ ↦ P_k) hij)
        |>.integrable_comp_of_integrable hprod
  have htot_int : Integrable (fun batch ↦ ‖miniBatchGrad L_seq W batch - ∇ L_k W‖ ^ 2) ν :=
    ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij_int i j).const_mul _)
      |>.congr (ae_of_all _ fun b ↦ (hsq_expand b).symm)
  refine ⟨htot_int, ?_⟩
  change (∫ batch, ‖miniBatchGrad L_seq W batch - ∇ L_k W‖ ^ 2 ∂ν) = _
  rw [integral_congr_ae (ae_of_all _ hsq_expand), integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij_int i j]
  have hij_val : ∀ i : Fin Ξ,
      (∫ batch, ∑ j : Fin Ξ, ⟪X (batch i), X (batch j)⟫ ∂ν) = ∫ ξ, ‖X ξ‖ ^ 2 ∂P_k := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hij_int i j, Finset.sum_eq_single i]
    · exact (integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_self_eq_norm_sq _)).trans
        (integral_comp_measurePreserving (measurePreserving_eval (fun _ : Fin Ξ ↦ P_k) i)
          hX2_int.aestronglyMeasurable)
    · intro j _ hji
      rw [show (∫ batch, ⟪X (batch i), X (batch j)⟫ ∂ν) =
          ∫ p, (innerSL ℝ) (X p.1) (X p.2) ∂P_k.prod P_k from
        integral_comp_measurePreserving
          (TauCeti.measurePreserving_eval_pair (fun _ : Fin Ξ ↦ P_k) hji.symm)
          hprod.aestronglyMeasurable,
        integral_prod_bilin (innerSL ℝ) hX_int hX_int]
      simp [hX_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [hij_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hX2_val]
  change (1 / (Ξ : ℝ)) ^ 2 * ((Ξ : ℝ) * ((∫ ξ, ‖g ξ‖ ^ 2 ∂P_k) - ‖∇ L_k W‖ ^ 2)) =
    1 / (Ξ : ℝ) * ((∫ ξ, ‖g ξ‖ ^ 2 ∂P_k) - ‖∇ L_k W‖ ^ 2)
  field_simp [hΞ_ne]

/-- Mini-batch variance upper bound `𝔼[‖g_Ξ(W) - ∇ 𝓛_k(W)‖²] ≤ G² / Ξ`. -/
theorem miniBatchGrad_variance_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {D Ξ : ℕ}
    (hΞ : 1 ≤ Ξ) {P_k : Measure (SeqPair D)} [IsProbabilityMeasure P_k]
    {Z : Set (SeqPair D)} (hZ : P_k Zᶜ = 0)
    {L_seq : H → SeqPair D → ℝ} {L_k : H → ℝ} {S_nbhd : Set H}
    (hUnbiased : UnbiasedGradOn L_seq P_k L_k S_nbhd)
    {G : ℝ} {W : H} (hW : W ∈ S_nbhd)
    (hb : ∀ ξ ∈ Z, ‖∇ (fun V ↦ L_seq V ξ) W‖ ≤ G) :
    (∫ batch, ‖miniBatchGrad L_seq W batch - ∇ L_k W‖ ^ 2 ∂miniBatchMeasure Ξ P_k) ≤
      G ^ 2 / (Ξ : ℝ) := by
  rw [(miniBatchGrad_variance_eq hΞ hZ hUnbiased hW hb).2]
  have h2 := (second_moment_le_sq hZ (hUnbiased W hW).2.1.aestronglyMeasurable hb).2
  have hsub : (∫ ξ, ‖∇ (fun V ↦ L_seq V ξ) W‖ ^ 2 ∂P_k) - ‖∇ L_k W‖ ^ 2 ≤ G ^ 2 := by
    linarith [sq_nonneg ‖∇ L_k W‖]
  calc (1 / (Ξ : ℝ)) * ((∫ ξ, ‖∇ (fun V ↦ L_seq V ξ) W‖ ^ 2 ∂P_k) - ‖∇ L_k W‖ ^ 2)
    _ ≤ (1 / (Ξ : ℝ)) * G ^ 2 := mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = G ^ 2 / (Ξ : ℝ) := by ring

/-- Pointwise norm bound `‖miniBatchGrad L_seq W batch‖ ≤ G` when all sampled sequence gradients
have norm at most `G`. -/
theorem miniBatchGrad_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D Ξ : ℕ}
    (hΞ : 1 ≤ Ξ) {L_seq : H → SeqPair D → ℝ} {W : H} {batch : MiniBatch D Ξ} {G : ℝ}
    (hb : ∀ i : Fin Ξ, ‖∇ (fun V ↦ L_seq V (batch i)) W‖ ≤ G) :
    ‖miniBatchGrad L_seq W batch‖ ≤ G := by
  have hΞ_pos : (0 : ℝ) < Ξ := Nat.cast_pos.mpr (by omega)
  rw [miniBatchGrad_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / (Ξ : ℝ)) * ‖∑ i : Fin Ξ, ∇ (fun V ↦ L_seq V (batch i)) W‖
    _ ≤ (1 / (Ξ : ℝ)) * ∑ i : Fin Ξ, ‖∇ (fun V ↦ L_seq V (batch i)) W‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (Ξ : ℝ)) * ∑ _i : Fin Ξ, G :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hb i) (by positivity)
    _ = G := by simp [Finset.sum_const, nsmul_eq_mul, hΞ_pos.ne']

/-! ### Smooth Descent, Proximal Contraction, and Carathéodory Measurability -/

/-- Standard quadratic upper bound `f(V) ≤ f(W) + ⟪∇ f(W), V - W⟫ + (L / 2) ‖V - W‖²` for an
`L`-smooth function on a convex set `S`. -/
theorem lipschitz_smooth_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {S : Set H} (hConv : Convex ℝ S) {W V : H} (hW : W ∈ S) (hV : V ∈ S)
    {L : ℝ} (hd : ∀ U ∈ S, DifferentiableAt ℝ f U)
    (hSmooth : ∀ U₁ ∈ S, ∀ U₂ ∈ S, ‖∇ f U₁ - ∇ f U₂‖ ≤ L * ‖U₁ - U₂‖) :
    f V ≤ f W + ⟪∇ f W, V - W⟫ + (L / 2) * ‖V - W‖ ^ 2 := by
  let γ : ℝ → H := fun t ↦ W + t • (V - W)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
    rw [show γ t = (1 - t) • W + t • V by dsimp [γ]; module]
    exact hConv hW hV (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let ψ : ℝ → ℝ := fun t ↦ f (γ t) - t * ⟪∇ f W, V - W⟫ - (L / 2) * ‖V - W‖ ^ 2 * t ^ 2
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (⟪∇ f (γ t) - ∇ f W, V - W⟫ - L * ‖V - W‖ ^ 2 * t) t := fun t ht ↦ by
    have hγ' : HasDerivAt γ (V - W) t := by
      have h1 := ((hasDerivAt_id t).smul_const (V - W)).const_add W
      rwa [one_smul] at h1
    have hfγ' : HasDerivAt (fun s ↦ f (γ s)) ⟪∇ f (γ t), V - W⟫ t := by
      have hc := (hasGradientAt_iff_hasFDerivAt.mp (hd (γ t) (hγ_mem t ht)).hasGradientAt)
        |>.comp_hasDerivAt t hγ'
      rwa [InnerProductSpace.toDual_apply_apply] at hc
    have hlin' : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ f W, V - W⟫) ⟪∇ f W, V - W⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪∇ f W, V - W⟫
    have hquad' : HasDerivAt (fun s : ℝ ↦ (L / 2) * ‖V - W‖ ^ 2 * s ^ 2)
        (L * ‖V - W‖ ^ 2 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖V - W‖ ^ 2) using 1; ring
    convert (hfγ'.sub hlin').sub hquad' using 1; rw [inner_sub_left]
  have hanti : AntitoneOn ψ (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hψ_deriv t ht').deriv]
        have hcs : ⟪∇ f (γ t) - ∇ f W, V - W⟫ ≤ L * ‖V - W‖ ^ 2 * t :=
          (real_inner_le_norm _ _).trans <|
            (mul_le_mul_of_nonneg_right (hSmooth (γ t) (hγ_mem t ht') W hW)
              (norm_nonneg _)).trans_eq
              (by simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht'.1]; ring)
        linarith
  have h10 : ψ 1 ≤ ψ 0 := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [ψ, γ, zero_smul, add_zero, one_smul, add_sub_cancel, zero_mul, one_mul, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h10
  linarith

/-- Deterministic FedProx displacement contraction (`appendix.tex`): if `0 < η`, `0 < μ`, `η μ ≤
1`, and each mini-batch
gradient up to step `e ≤ E` has norm at most `G`, then
`‖W_k^{r,e} - W^r‖ ≤ (G / μ) (1 - (1 - η μ)^e)`. -/
theorem fedProxRoundLocal_norm_sub_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D E K Ξ : ℕ} {L_seq : H → SeqPair D → ℝ} {η μ G : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hημ : η * μ ≤ 1)
    {W_r : H} {ω : RoundSample D E K Ξ} {e : ℕ} (he : e ≤ E) {k : Fin K}
    (hb : ∀ e' (he' : e' < e),
      ‖miniBatchGrad L_seq (fedProxRoundLocal L_seq η μ W_r ω e' k)
        (ω ⟨e', he'.trans_le he⟩ k)‖ ≤ G) :
    ‖fedProxRoundLocal L_seq η μ W_r ω e k - W_r‖ ≤ (G / μ) * (1 - (1 - η * μ) ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have heE : e < E := Nat.lt_of_succ_le he
    have hprev := ih heE.le fun e' he' ↦ hb e' (Nat.lt_succ_of_lt he')
    have hstep : fedProxRoundLocal L_seq η μ W_r ω (e + 1) k - W_r =
        (1 - η * μ) • (fedProxRoundLocal L_seq η μ W_r ω e k - W_r) -
          η • miniBatchGrad L_seq (fedProxRoundLocal L_seq η μ W_r ω e k) (ω ⟨e, heE⟩ k) := by
      rw [fedProxRoundLocal_succ_of_lt L_seq η μ W_r ω heE k]; module
    rw [hstep]
    calc ‖(1 - η * μ) • (fedProxRoundLocal L_seq η μ W_r ω e k - W_r) -
          η • miniBatchGrad L_seq (fedProxRoundLocal L_seq η μ W_r ω e k) (ω ⟨e, heE⟩ k)‖
      _ ≤ (1 - η * μ) * ‖fedProxRoundLocal L_seq η μ W_r ω e k - W_r‖ +
          η * ‖miniBatchGrad L_seq (fedProxRoundLocal L_seq η μ W_r ω e k) (ω ⟨e, heE⟩ k)‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hη.le]
      _ ≤ (1 - η * μ) * ((G / μ) * (1 - (1 - η * μ) ^ e)) + η * G :=
        add_le_add (mul_le_mul_of_nonneg_left hprev (by linarith))
          (mul_le_mul_of_nonneg_left (hb e (Nat.lt_succ_self e)) hη.le)
      _ = (G / μ) * (1 - (1 - η * μ) ^ (e + 1)) := by field_simp [hμ.ne']; ring

/-- Aggregated FedProx displacement bound `‖W^{r+1} - W^r‖ ≤ R` from clientwise bounds. -/
theorem fedProxRoundAgg_sub_norm_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D E K Ξ : ℕ} {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    {L_seq : H → SeqPair D → ℝ} {η μ R : ℝ} {W_r : H} {ω : RoundSample D E K Ξ}
    (hb : ∀ k : Fin K, ‖fedProxRoundLocal L_seq η μ W_r ω E k - W_r‖ ≤ R) :
    ‖fedProxRoundAgg p L_seq η μ W_r ω - W_r‖ ≤ R := by
  have hEq : fedProxRoundAgg p L_seq η μ W_r ω - W_r =
      ∑ k : Fin K, p k • (fedProxRoundLocal L_seq η μ W_r ω E k - W_r) := by
    simp only [fedProxRoundAgg_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum,
      one_smul]
  rw [hEq]
  calc ‖∑ k : Fin K, p k • (fedProxRoundLocal L_seq η μ W_r ω E k - W_r)‖
    _ ≤ ∑ k : Fin K, p k * ‖fedProxRoundLocal L_seq η μ W_r ω E k - W_r‖ :=
      (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun k _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hp_nn k)]
    _ ≤ ∑ k : Fin K, p k * R :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hb k) (hp_nn k)
    _ = R := by rw [← Finset.sum_mul, hp_sum, one_mul]

private def approxMinIdx {H : Type*} [PseudoMetricSpace H] {A : Set H}
    (a : ℕ → A) : (m : ℕ) → H → Fin (m + 1)
  | 0, _ => 0
  | m + 1, V =>
    let prev := approxMinIdx a m V
    if dist V (a (m + 1)).1 < dist V (a prev.val).1 then Fin.last (m + 1) else prev.castSucc

private theorem measurable_approxMinIdx {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H] {A : Set H} (a : ℕ → A) : ∀ m : ℕ, Measurable (approxMinIdx a m)
  | 0 => measurable_const
  | m + 1 => by
    have ih := measurable_approxMinIdx a m
    have h2 : Measurable (fun V : H ↦ dist V (a (approxMinIdx a m V).val).1) := by
      have hsum : (fun V : H ↦ dist V (a (approxMinIdx a m V).val).1) =
          fun V ↦ ∑ j : Fin (m + 1), if approxMinIdx a m V = j then dist V (a j.val).1 else 0 :=
        funext fun _ ↦ by simp
      rw [hsum]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        Measurable.ite (ih (MeasurableSet.singleton j))
          (continuous_id.dist continuous_const).measurable measurable_const
    exact Measurable.ite (measurableSet_lt (continuous_id.dist continuous_const).measurable h2)
      measurable_const ((measurable_of_countable Fin.castSucc).comp ih)

private theorem approxMinIdx_dist_le {H : Type*} [PseudoMetricSpace H] {A : Set H}
    (a : ℕ → A) (m : ℕ) (V : H) (j : Fin (m + 1)) :
    dist V (a (approxMinIdx a m V).val).1 ≤ dist V (a j.val).1 := by
  induction m with
  | zero => fin_cases j; exact le_rfl
  | succ m ih =>
    let prev := approxMinIdx a m V
    change dist V (a (if dist V (a (m + 1)).1 < dist V (a prev.val).1 then
      Fin.last (m + 1) else prev.castSucc).val).1 ≤ dist V (a j.val).1
    split_ifs with hlt
    · exact Fin.lastCases le_rfl (fun j' ↦ by simpa using hlt.le.trans (ih j')) j
    · exact Fin.lastCases (by simpa using not_lt.mp hlt) (fun j' ↦ by simpa using ih j') j

/-- Joint product `AEStronglyMeasurable` for Carathéodory integrands `(ω, ξ) ↦ g (X ω) ξ` evaluated
along an `AEStronglyMeasurable` random vector `X : Ω → H` in a separable metric space. -/
theorem aestronglyMeasurable_uncurry_on_separable
    {Ω β H E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup E]
    {ν : Measure Ω} {P_k : Measure β}
    {Z : Set β} (hZ : P_k Zᶜ = 0)
    {g : H → β → E} (hCont : ∀ ξ ∈ Z, Continuous (fun V ↦ g V ξ))
    {X : Ω → H} (hX : AEStronglyMeasurable X ν)
    (hgX : ∀ᵐ ω ∂ν, AEStronglyMeasurable (g (X ω)) P_k) :
    AEStronglyMeasurable (fun p : Ω × β ↦ g (X p.1) p.2) (ν.prod P_k) := by
  classical
  let A : Set H := {V : H | AEStronglyMeasurable (g V) P_k}
  by_cases hA : A.Nonempty
  · let _ : Nonempty A := hA.to_subtype
    obtain ⟨a, ha_dense⟩ := TopologicalSpace.exists_dense_seq A
    have hidx := measurable_approxMinIdx a
    let approx : ℕ → Ω × β → E := fun m p ↦
      ∑ j : Fin (m + 1), if approxMinIdx a m (X p.1) = j then g (a j.val).1 p.2 else 0
    have happrox_meas : ∀ m, AEStronglyMeasurable (approx m) (ν.prod P_k) := fun m ↦
      Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin (m + 1))) fun j _ ↦ by
        have h1 : AEStronglyMeasurable (fun p : Ω × β ↦
            (approxMinIdx a m ⁻¹' {j}).indicator (fun _ ↦ (1 : ℕ)) (X p.1)) (ν.prod P_k) :=
          ((measurable_const.indicator ((hidx m) (MeasurableSet.singleton j))).comp_aemeasurable
            hX.aemeasurable).aestronglyMeasurable.comp_fst
        refine (h1.smul (a j.val).2.comp_snd).congr (ae_of_all _ fun p ↦ ?_)
        change ((approxMinIdx a m ⁻¹' {j}).indicator (fun _ ↦ (1 : ℕ)) (X p.1)) •
            g (a j.val).1 p.2 =
          if approxMinIdx a m (X p.1) = j then g (a j.val).1 p.2 else 0
        split_ifs with hij
        · rw [Set.indicator_of_mem hij, one_smul]
        · rw [Set.indicator_of_notMem hij, zero_smul]
    refine aestronglyMeasurable_of_tendsto_ae atTop happrox_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgX,
      Measure.quasiMeasurePreserving_snd.ae (mem_ae_iff.mpr hZ)] with p hpA hpZ
    simp_rw [show ∀ m, approx m p = g (a (approxMinIdx a m (X p.1)).val).1 p.2 from
      fun _ ↦ by simp [approx]]
    refine ((hCont p.2 hpZ).tendsto (X p.1)).comp (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
    obtain ⟨y, ⟨n₀, rfl⟩, hn₀⟩ := Metric.mem_closure_iff.mp (ha_dense ⟨X p.1, hpA⟩) ε hε
    exact ⟨n₀, fun m hm ↦ by
      rw [dist_comm]
      exact (approxMinIdx_dist_le a m (X p.1) ⟨n₀, Nat.lt_succ_of_le hm⟩).trans_lt hn₀⟩
  · have hν : ν = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      simpa using hgX.mono fun ω hω ↦ hA ⟨X ω, hω⟩
    simp [hν]

end Papers.arxiv_2610_02659
