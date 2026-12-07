module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.BrosExecution

import PaperLib.Probability.FiltrationEnlargement.Basic
import Mathlib.Tactic.Positivity

/-!
# Conditional Unbiasedness of BROS Lifted Stochastic Oracles (Lemma 4(i))

This module formalizes Lemma 4(i) and the multilayer
HVP unbiasedness identity for `BrosExecution` from
*BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel Optimization*
(`arXiv:2605.10288v2`):

* joint independence and product law of `(E.O_proj k, E.probe k)` given `ℱ k`
  (`indep_proj_prod_probe`, `map_proj_prod_probe`),
* conditional unbiasedness of $\widehat{\boldsymbol V}^{k+1}$ (`condExp_VHat_given_F`),
* conditional unbiasedness of $\widehat W^{k+1}$ (`condExp_WHat_given_F`),
* conditional unbiasedness of the multilayer bi-probe corrected HVP estimator
  $\widehat{\mathcal H[\boldsymbol Z]}^{k+1}$ (`condExp_HCorrHat_given_F`), and
* conditional unbiasedness of $\widehat{\boldsymbol S}^{k+1}$ (`condExp_SHat_given_F`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace Papers.arxiv_2605_10288

namespace Papers.arxiv_2605_10288

/-! ### 1. Continuity and Regularity Helpers -/

section ContinuityHelpers

private lemma continuous_of_prod_l2_lip_unb {A B C : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup C] {f : A → B → C} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ a₁ a₂ b₁ b₂, ‖f a₁ b₁ - f a₂ b₂‖ ≤ L * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2)) :
    Continuous (fun p : A × B ↦ f p.1 p.2) := by
  rw [Metric.continuous_iff]; intro ⟨a, b⟩ ε hε
  refine ⟨ε / (L * Real.sqrt 2), by positivity, fun ⟨a', b'⟩ hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
  rw [dist_eq_norm]
  have hsq : ‖a' - a‖ ^ 2 + ‖b' - b‖ ^ 2 < 2 * (ε / (L * Real.sqrt 2)) ^ 2 := by
    have ha2 : ‖a' - a‖ ^ 2 < (ε / (L * Real.sqrt 2)) ^ 2 :=
      pow_lt_pow_left₀ hp.1 (norm_nonneg _) two_ne_zero
    have hb2 : ‖b' - b‖ ^ 2 < (ε / (L * Real.sqrt 2)) ^ 2 :=
      pow_lt_pow_left₀ hp.2 (norm_nonneg _) two_ne_zero
    linarith
  have h2eq : 2 * (ε / (L * Real.sqrt 2)) ^ 2 = (ε / L) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; field_simp [hL.ne']
  have hrt : Real.sqrt (‖a' - a‖ ^ 2 + ‖b' - b‖ ^ 2) < ε / L := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / L), ← h2eq]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  exact (hlip a' a b' b).trans_lt
    ((mul_lt_mul_of_pos_left hrt hL).trans_eq (mul_div_cancel₀ ε hL.ne'))

private lemma continuous_gradFX_joint {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (M : BilevelSmoothModel X Y) : Continuous (fun p : X × Y ↦ M.gradFX p.1 p.2) :=
  continuous_of_prod_l2_lip_unb M.L_f1_pos M.norm_gradFX_sub_le

private lemma continuous_gradFY_joint {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (M : BilevelSmoothModel X Y) : Continuous (fun p : X × Y ↦ M.gradFY p.1 p.2) :=
  continuous_of_prod_l2_lip_unb M.L_f1_pos M.norm_gradFY_sub_le

private lemma continuous_projLift_pair_unb {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : LayerProjector m r × MatrixBlockSpace r n ↦ projLift q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun ℓ ↦ ((continuous_apply ℓ).comp continuous_fst).matrix_mul
      ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)

private lemma continuous_projCompress_pair_unb {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : LayerProjector m r × MatrixBlockSpace m n ↦ projCompress q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun ℓ ↦ ((continuous_apply ℓ).comp continuous_fst).matrix_transpose.matrix_mul
      ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)

private lemma continuous_projLiftedOp_pair {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : LayerProjector m r × MatrixBlockSpace m n ↦ projLiftedOp q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun ℓ ↦
      ((((continuous_apply ℓ).comp continuous_fst).matrix_mul
        ((continuous_apply ℓ).comp continuous_fst).matrix_transpose)).matrix_mul
        ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)

private lemma continuous_corrTermC_quad_unb {m₀ r₀ n₀ : ℕ} :
    Continuous fun q : ((Matrix (Fin m₀) (Fin n₀) ℝ × Matrix (Fin r₀) (Fin n₀) ℝ) ×
        (Fin n₀ → ℝ)) × (Fin r₀ → ℝ) ↦
      corrTermC q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  refine continuous_matrix fun a b ↦ ?_
  simp only [corrTermC_def, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  fun_prop

private lemma continuous_corrTermBSharp_quad_unb {m₀ r₀ n₀ : ℕ} :
    Continuous fun q : (((Matrix (Fin m₀) (Fin r₀) ℝ × Matrix (Fin m₀) (Fin n₀) ℝ) ×
        Matrix (Fin r₀) (Fin n₀) ℝ) × (Fin n₀ → ℝ)) × (Fin r₀ → ℝ) ↦
      corrTermBSharp q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 := by
  refine continuous_matrix fun a b ↦ ?_
  simp only [corrTermBSharp_def, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply]
  fun_prop

private lemma stronglyMeasurable_projLiftedOp_of {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {L : ℕ} {m r n : Fin L → ℕ} {P : Ω → LayerProjector m r} {G : Ω → MatrixBlockSpace m n}
    (hP : StronglyMeasurable[mΩ] P) (hG : StronglyMeasurable[mΩ] G) :
    StronglyMeasurable[mΩ] (fun ω ↦ projLiftedOp (P ω) (G ω)) := by
  have h := continuous_projLiftedOp_pair.comp_stronglyMeasurable (hP.prodMk hG)
  exact h

private lemma continuous_jacGXY_projLiftedOp {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {L : ℕ} {m r n : Fin L → ℕ} (hr : ∀ ℓ, r ℓ ≤ m ℓ)
    (M : BilevelSmoothModel X (MatrixBlockSpace m n)) :
    Continuous fun q : (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
        (∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) ↦
      M.jacGXY q.1.1 q.1.2.1 (projLiftedOp (scaledHaarLayerProj hr q.2) q.1.2.2) := by
  have hJ : Continuous fun q : (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
      (∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) ↦ M.jacGXY q.1.1 q.1.2.1 :=
    (continuous_of_prod_l2_lip_unb M.L_g2_pos M.lipschitz_jacGXY).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).comp continuous_fst))
  have hOp : Continuous fun q : (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
      (∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) ↦
      projLiftedOp (scaledHaarLayerProj hr q.2) q.1.2.2 :=
    continuous_projLiftedOp_pair.comp
      (((continuous_scaledHaarLayerProj hr).comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).comp continuous_fst))
  exact isBoundedBilinearMap_apply.continuous.comp (hJ.prodMk hOp)

private lemma continuous_detProjHess_apply_unb {A : Type*} [TopologicalSpace A]
    {L : ℕ} {m r n : Fin L → ℕ}
    {P : A → LayerProjector m r}
    {H : A → MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n}
    {W : A → MatrixBlockSpace r n}
    (hP : Continuous P) (hH : Continuous H) (hW : Continuous W) :
    Continuous fun a : A ↦ detProjHess (P a) (H a) (W a) := by
  have hLift : Continuous fun a : A ↦ projLift (P a) (W a) :=
    continuous_projLift_pair_unb.comp (hP.prodMk hW)
  have hEv : Continuous fun a : A ↦ H a (projLift (P a) (W a)) :=
    isBoundedBilinearMap_apply.continuous.comp (hH.prodMk hLift)
  exact continuous_projCompress_pair_unb.comp (hP.prodMk hEv)

private lemma continuous_maskedLiftedHVP_det {A : Type*} [TopologicalSpace A]
    {L : ℕ} {m r n : Fin L → ℕ}
    {P : A → LayerProjector m r} {Z : A → MatrixBlockSpace m n}
    {H : A → MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n}
    (hP : Continuous P) (hZ : Continuous Z) (hH : Continuous H) (t ℓ : Fin L) :
    Continuous fun a : A ↦ maskedLiftedHVP (P a) (Z a) (detProjHess (P a) (H a)) t ℓ := by
  have hWt : Continuous fun a : A ↦ blockInsert t ((P a t)ᵀ * Z a t) :=
    (blockInsert t).continuous.comp <|
      (((continuous_apply t).comp hP).matrix_transpose).matrix_mul
        ((blockExtract t).continuous.comp hZ)
  have hOut := continuous_detProjHess_apply_unb hP hH hWt
  exact ((continuous_apply ℓ).comp hP).matrix_mul ((blockExtract ℓ).continuous.comp hOut)

private lemma continuous_diagCorrHVPBlock_det {A : Type*} [TopologicalSpace A]
    {L : ℕ} {m r n : Fin L → ℕ}
    {P : A → LayerProjector m r} {Z : A → MatrixBlockSpace m n}
    {H : A → MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n}
    (hP : Continuous P) (hZ : Continuous Z) (hH : Continuous H)
    (p : LayerBiProbe r n) (ℓ : Fin L) :
    Continuous fun a : A ↦
      diagCorrHVPBlock (P a) (Z a) (detProjHess (P a) (H a))
        (layerProbeU p) (layerProbeXi p) ℓ := by
  have hA := (continuous_maskedLiftedHVP_det hP hZ hH ℓ ℓ).const_smul (corrCoeffA (m ℓ) (r ℓ))
  have hprobeOut := continuous_detProjHess_apply_unb hP hH
    (continuous_const : Continuous fun _ : A ↦
      globalProbeBlock (layerProbeU p) (layerProbeXi p))
  have hPℓ : Continuous fun a : A ↦ P a ℓ := (continuous_apply ℓ).comp hP
  have hZℓ : Continuous fun a : A ↦ Z a ℓ := (blockExtract ℓ).continuous.comp hZ
  have hMℓ : Continuous fun a : A ↦
      (detProjHess (P a) (H a) (globalProbeBlock (layerProbeU p) (layerProbeXi p))) ℓ :=
    (blockExtract ℓ).continuous.comp hprobeOut
  have hB : Continuous fun a : A ↦
      corrTermBSharp (P a ℓ) (Z a ℓ)
        ((detProjHess (P a) (H a) (globalProbeBlock (layerProbeU p) (layerProbeXi p))) ℓ)
        (layerProbeU p ℓ) (layerProbeXi p ℓ) :=
    continuous_corrTermBSharp_quad_unb.comp
      ((((hPℓ.prodMk hZℓ).prodMk hMℓ).prodMk continuous_const).prodMk continuous_const)
  have hC : Continuous fun a : A ↦
      corrTermC (Z a ℓ)
        ((detProjHess (P a) (H a) (globalProbeBlock (layerProbeU p) (layerProbeXi p))) ℓ)
        (layerProbeU p ℓ) (layerProbeXi p ℓ) :=
    continuous_corrTermC_quad_unb.comp
      (((hZℓ.prodMk hMℓ).prodMk continuous_const).prodMk continuous_const)
  exact (hA.sub (hB.const_smul (corrCoeffB (m ℓ) (r ℓ)))).sub
    (hC.const_smul (corrCoeffC (m ℓ) (r ℓ)))

private lemma continuous_finset_sum_unb {A E ι : Type*} [TopologicalSpace A]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → A → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_multilayerCorrHVP_detProjHess {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {L : ℕ} {m r n : Fin L → ℕ} (hr : ∀ ℓ, r ℓ ≤ m ℓ)
    (M : BilevelSmoothModel X (MatrixBlockSpace m n)) :
    Continuous fun q : (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
        ((∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) × LayerBiProbe r n) ↦
      multilayerCorrHVP (scaledHaarLayerProj hr q.2.1) q.1.2.2
        (detProjHess (scaledHaarLayerProj hr q.2.1) (M.hessGYY q.1.1 q.1.2.1))
        (layerProbeU q.2.2) (layerProbeXi q.2.2) := by
  rw [continuous_def]; intro s hs
  let A := (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
    (∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ)
  let Φ : LayerBiProbe r n → A → MatrixBlockSpace m n := fun p a ↦
    multilayerCorrHVP (scaledHaarLayerProj hr a.2) a.1.2.2
      (detProjHess (scaledHaarLayerProj hr a.2) (M.hessGYY a.1.1 a.1.2.1))
      (layerProbeU p) (layerProbeXi p)
  have hP : Continuous fun a : A ↦ scaledHaarLayerProj hr a.2 :=
    (continuous_scaledHaarLayerProj hr).comp continuous_snd
  have hZ : Continuous fun a : A ↦ a.1.2.2 :=
    (continuous_snd.comp continuous_snd).comp continuous_fst
  have hH : Continuous fun a : A ↦ M.hessGYY a.1.1 a.1.2.1 :=
    (continuous_of_prod_l2_lip_unb M.L_g2_pos M.lipschitz_hessGYY).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).comp continuous_fst))
  have hΦ : ∀ p : LayerBiProbe r n, Continuous (Φ p) := fun p ↦
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun ℓ ↦
      (continuous_diagCorrHVPBlock_det hP hZ hH p ℓ).add
        (continuous_finset_sum_unb (Finset.univ.erase ℓ) fun t _ ↦
          continuous_maskedLiftedHVP_det hP hZ hH t ℓ)
  have heq : (fun q : (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
        ((∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) × LayerBiProbe r n) ↦
      multilayerCorrHVP (scaledHaarLayerProj hr q.2.1) q.1.2.2
        (detProjHess (scaledHaarLayerProj hr q.2.1) (M.hessGYY q.1.1 q.1.2.1))
        (layerProbeU q.2.2) (layerProbeXi q.2.2)) ⁻¹' s =
      ⋃ p : LayerBiProbe r n,
        {q | (q.1, q.2.1) ∈ (Φ p) ⁻¹' s ∧ q.2.2 = p} := by
    ext ⟨a, b, p⟩; simp [Φ]
  rw [heq]
  refine isOpen_iUnion fun p ↦ ?_
  let Q := (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
    ((∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) × LayerBiProbe r n)
  have h1 : IsOpen {q : Q | (q.1, q.2.1) ∈ (Φ p) ⁻¹' s} :=
    ((hΦ p).isOpen_preimage s hs).preimage
      ((continuous_fst : Continuous (Prod.fst : Q → _)).prodMk
        (continuous_fst.comp continuous_snd : Continuous fun q : Q ↦ q.2.1))
  have h2 : IsOpen {q : Q | q.2.2 = p} :=
    (isOpen_discrete {p}).preimage
      (continuous_snd.comp continuous_snd : Continuous fun q : Q ↦ q.2.2)
  simpa only [Set.ofPred_and] using h1.inter h2

private lemma memLp_finset_sum_unb {Ω H ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] (s : Finset ι) {f : ι → Ω → H}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_le_of_prod_l2_lip_unb {A B C : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup C] {f : A → B → C} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ a₁ a₂ b₁ b₂, ‖f a₁ b₁ - f a₂ b₂‖ ≤ L * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2))
    (a : A) (b : B) : ‖f a b‖ ≤ ‖f 0 0‖ + L * (‖a‖ + ‖b‖) := by
  have h := hlip a 0 b 0; rw [sub_zero, sub_zero] at h
  have hrt : Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖a‖ + ‖b‖ :=
    (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg a, norm_nonneg b] :
        ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2)).trans_eq
      (Real.sqrt_sq (add_nonneg (norm_nonneg a) (norm_nonneg b)))
  have hmul := mul_le_mul_of_nonneg_left hrt hL
  linarith [norm_le_insert' (f a b) (f 0 0)]

end ContinuityHelpers

/-! ### 2. Lemma 4(i): Independence and Conditional Unbiasedness -/

namespace BrosExecution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [FiniteDimensional ℝ X]
  {L : ℕ} [NeZero L] {m r n : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
  {M : BilevelSmoothModel X (MatrixBlockSpace m n)} (E : BrosExecution P ℱ hr2 hr M)

theorem probe_indep_FPlus (k : ℕ) : Indep (E.ℱPlus k) (E.probeSigma k) P :=
  indep_of_indep_of_le_left (E.probe_indep k) le_sup_left

theorem probe_indep_F (k : ℕ) : Indep (ℱ k) (E.probeSigma k) P :=
  indep_of_indep_of_le_left (E.probe_indep_FPlus k) (E.ℱ_le_ℱPlus k)

theorem indep_proj_prod_probe (k : ℕ) :
    Indep (ℱ k) (MeasurableSpace.comap (fun ω ↦ (E.O_proj k ω, E.probe k ω)) inferInstance) P :=
  indep_prodMk_of_indep_sup (ℱ.le k) (E.O_meas k) (E.probe_meas k)
    (E.O_indep k) (E.probe_indep_FPlus k)

theorem map_proj_prod_probe (k : ℕ) :
    P.map (fun ω ↦ (E.O_proj k ω, E.probe k ω)) =
      (haarLayerMeasure m).prod (layerBiProbeMeasure r n) := by
  have hind : IndepFun (E.O_proj k) (E.probe k) P :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (E.probe_indep_FPlus k) le_sup_right)
  rw [hind.map_prod_eq_prod_map_map (E.O_meas k).aemeasurable (E.probe_meas k).aemeasurable,
    E.O_law k, E.probe_law k]

private lemma stronglyMeasurable_gradFX_F (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ M.gradFX (E.x k ω) (E.ySeq k ω)) :=
  (continuous_gradFX_joint M).comp_stronglyMeasurable ((E.x_meas k).prodMk (E.ySeq_meas k))

private lemma stronglyMeasurable_gradFY_F (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ M.gradFY (E.x k ω) (E.ySeq k ω)) :=
  (continuous_gradFY_joint M).comp_stronglyMeasurable ((E.x_meas k).prodMk (E.ySeq_meas k))

private lemma memLp_gradFX (k : ℕ) : MemLp (fun ω ↦ M.gradFX (E.x k ω) (E.ySeq k ω)) 2 P :=
  ((memLp_const ‖M.gradFX 0 0‖).add
    (((E.x_memLp k).norm.add (E.ySeq_memLp k).norm).const_mul M.L_f1)).mono'
    ((E.stronglyMeasurable_gradFX_F k).mono (ℱ.le k)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦
      norm_le_of_prod_l2_lip_unb M.L_f1_pos.le M.norm_gradFX_sub_le (E.x k ω) (E.ySeq k ω))

private lemma memLp_gradFY (k : ℕ) : MemLp (fun ω ↦ M.gradFY (E.x k ω) (E.ySeq k ω)) 2 P :=
  ((memLp_const ‖M.gradFY 0 0‖).add
    (((E.x_memLp k).norm.add (E.ySeq_memLp k).norm).const_mul M.L_f1)).mono'
    ((E.stronglyMeasurable_gradFY_F k).mono (ℱ.le k)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦
      norm_le_of_prod_l2_lip_unb M.L_f1_pos.le M.norm_gradFY_sub_le (E.x k ω) (E.ySeq k ω))

private lemma memLp_projLift_P_proj_of_memLp (k : ℕ) {U : Ω → MatrixBlockSpace r n}
    (hU_meas : StronglyMeasurable U) (hU_L2 : MemLp U 2 P) :
    MemLp (fun ω ↦ projLift (E.P_proj k ω) (U ω)) 2 P := by
  have hP_sm : StronglyMeasurable (E.P_proj k) :=
    (E.stronglyMeasurable_P_proj_FPlus k).mono (E.ℱPlus_le k)
  have hsm : StronglyMeasurable (fun ω ↦ projLift (E.P_proj k ω) (U ω)) :=
    continuous_projLift_pair_unb.comp_stronglyMeasurable (hP_sm.prodMk hU_meas)
  refine (hU_L2.norm.const_mul (Real.sqrt (projRatio m r))).mono'
    hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
    (norm_sq_projLift_scaledHaarProj_le hr (E.O_proj k ω) (U ω)).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (projRatio_pos m r).le])

private lemma memLp_projLiftedOp_P_proj_of_memLp (k : ℕ) {G : Ω → MatrixBlockSpace m n}
    (hG_meas : StronglyMeasurable G) (hG_L2 : MemLp G 2 P) :
    MemLp (fun ω ↦ projLiftedOp (E.P_proj k ω) (G ω)) 2 P := by
  have hP_sm : StronglyMeasurable (E.P_proj k) :=
    (E.stronglyMeasurable_P_proj_FPlus k).mono (E.ℱPlus_le k)
  have hsm : StronglyMeasurable (fun ω ↦ projLiftedOp (E.P_proj k ω) (G ω)) :=
    stronglyMeasurable_projLiftedOp_of hP_sm hG_meas
  refine (hG_L2.norm.const_mul (projRatio m r)).mono'
    hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖projLiftedOp (E.P_proj k ω) (G ω)‖ ^ 2 ≤
      projRatio m r * ‖projCompress (E.P_proj k ω) (G ω)‖ ^ 2 := by
    rw [← projLift_projCompress]
    exact norm_sq_projLift_scaledHaarProj_le hr (E.O_proj k ω) _
  have h2 := norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (G ω)
  have hω : 0 ≤ projRatio m r := (projRatio_pos m r).le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc ‖projLiftedOp (E.P_proj k ω) (G ω)‖ ^ 2
      ≤ projRatio m r * (projRatio m r * ‖G ω‖ ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hω)
    _ = (projRatio m r * ‖G ω‖) ^ 2 := by ring

private lemma condExp_projLift_of_condExp_projCompress (k : ℕ)
    {U_tilde : Ω → MatrixBlockSpace r n} {G : Ω → MatrixBlockSpace m n}
    (hU_L2 : MemLp U_tilde 2 P)
    (hG_meas : StronglyMeasurable[ℱ k] G) (hG_L2 : MemLp G 2 P)
    (hmean : P[U_tilde | E.ℱPlus k] =ᵐ[P] fun ω ↦ projCompress (E.P_proj k ω) (G ω)) :
    P[fun ω ↦ projLift (E.P_proj k ω) (U_tilde ω) | ℱ k] =ᵐ[P] G := by
  have hP_sm : StronglyMeasurable[E.ℱPlus k] (E.P_proj k) := E.stronglyMeasurable_P_proj_FPlus k
  have hG_sm : StronglyMeasurable[E.ℱPlus k] G := hG_meas.mono (E.ℱ_le_ℱPlus k)
  have hComp_meas : StronglyMeasurable[E.ℱPlus k]
      (fun ω ↦ projCompress (E.P_proj k ω) (G ω)) :=
    continuous_projCompress_pair_unb.comp_stronglyMeasurable (hP_sm.prodMk hG_sm)
  have hComp_L2 : MemLp (fun ω ↦ projCompress (E.P_proj k ω) (G ω)) 2 P := by
    refine (hG_L2.norm.const_mul (Real.sqrt (projRatio m r))).mono'
      (hComp_meas.mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
      (norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (G ω)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (projRatio_pos m r).le])
  have hL_meas : ∀ w : MatrixBlockSpace r n,
      StronglyMeasurable[E.ℱPlus k] (fun ω ↦ projLift (E.P_proj k ω) w) := fun w ↦
    continuous_projLift_pair_unb.comp_stronglyMeasurable (hP_sm.prodMk stronglyMeasurable_const)
  have hL_L2 : ∀ w : MatrixBlockSpace r n,
      MemLp (fun ω ↦ projLift (E.P_proj k ω) w) 2 P := fun w ↦
    ((memLp_const (Real.sqrt (projRatio m r) * ‖w‖)).mono'
      ((hL_meas w).mono (E.ℱPlus_le k)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
        (norm_sq_projLift_scaledHaarProj_le hr (E.O_proj k ω) w).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (projRatio_pos m r).le])))
  have hM_zero : P[fun ω ↦ U_tilde ω - projCompress (E.P_proj k ω) (G ω) | E.ℱPlus k] =ᵐ[P] 0 := by
    have hsub := condExp_sub (hU_L2.integrable one_le_two) (hComp_L2.integrable one_le_two)
      (E.ℱPlus k)
    have hc := condExp_of_stronglyMeasurable (E.ℱPlus_le k) hComp_meas
      (hComp_L2.integrable one_le_two)
    filter_upwards [hsub, hmean] with ω hs hm
    change P[fun ω' ↦ U_tilde ω' - projCompress (E.P_proj k ω') (G ω') | E.ℱPlus k] ω = 0
    rw [show (fun ω' ↦ U_tilde ω' - projCompress (E.P_proj k ω') (G ω')) =
        U_tilde - (fun ω' ↦ projCompress (E.P_proj k ω') (G ω')) from rfl,
      hs, Pi.sub_apply, hc, hm, sub_self]
  have ⟨hDiff_int, hDiff_zero⟩ := condExp_clm_apply_memLp_eq_zero (E.ℱPlus_le k)
    hL_meas hL_L2 (hU_L2.sub hComp_L2) hM_zero
  have hOp_L2 := E.memLp_projLiftedOp_P_proj_of_memLp k (hG_meas.mono (ℱ.le k)) hG_L2
  have hLift_int : Integrable (fun ω ↦ projLift (E.P_proj k ω) (U_tilde ω)) P := by
    have heq : (fun ω ↦ projLift (E.P_proj k ω) (U_tilde ω)) =
        fun ω ↦ projLift (E.P_proj k ω) (U_tilde ω - projCompress (E.P_proj k ω) (G ω)) +
          projLiftedOp (E.P_proj k ω) (G ω) :=
      funext fun ω ↦ by rw [map_sub, projLift_projCompress, sub_add_cancel]
    rw [heq]; exact hDiff_int.add (hOp_L2.integrable one_le_two)
  have hOp_meas : StronglyMeasurable[E.ℱPlus k] (fun ω ↦ projLiftedOp (E.P_proj k ω) (G ω)) :=
    stronglyMeasurable_projLiftedOp_of hP_sm hG_sm
  have hFPlus : P[fun ω ↦ projLift (E.P_proj k ω) (U_tilde ω) | E.ℱPlus k] =ᵐ[P]
      fun ω ↦ projLiftedOp (E.P_proj k ω) (G ω) := by
    have hsub := condExp_sub hLift_int (hOp_L2.integrable one_le_two) (E.ℱPlus k)
    have hc := condExp_of_stronglyMeasurable (E.ℱPlus_le k) hOp_meas (hOp_L2.integrable one_le_two)
    have heq : (fun ω ↦ projLift (E.P_proj k ω) (U_tilde ω) - projLiftedOp (E.P_proj k ω) (G ω)) =
        fun ω ↦ projLift (E.P_proj k ω) (U_tilde ω - projCompress (E.P_proj k ω) (G ω)) :=
      funext fun ω ↦ by rw [map_sub, projLift_projCompress]
    filter_upwards [hsub, hDiff_zero] with ω hs hd
    have hd' : P[fun ω' ↦ projLift (E.P_proj k ω') (U_tilde ω') -
        projLiftedOp (E.P_proj k ω') (G ω') | E.ℱPlus k] ω = 0 := by rwa [heq]
    change P[fun ω' ↦ projLift (E.P_proj k ω') (U_tilde ω') -
        projLiftedOp (E.P_proj k ω') (G ω') | E.ℱPlus k] ω =
      P[fun ω' ↦ projLift (E.P_proj k ω') (U_tilde ω') | E.ℱPlus k] ω -
        P[fun ω' ↦ projLiftedOp (E.P_proj k ω') (G ω') | E.ℱPlus k] ω at hs
    rw [hc] at hs
    exact sub_eq_zero.mp (hs.symm.trans hd')
  have htower := condExp_condExp_of_le (E.ℱ_le_ℱPlus k) (E.ℱPlus_le k)
    (μ := P) (f := fun ω ↦ projLift (E.P_proj k ω) (U_tilde ω))
  have hFPlus_down : P[P[fun ω ↦ projLift (E.P_proj k ω) (U_tilde ω) | E.ℱPlus k] | ℱ k] =ᵐ[P]
      P[fun ω ↦ projLiftedOp (E.P_proj k ω) (G ω) | ℱ k] := condExp_congr_ae hFPlus
  have hφ_cont : Continuous fun q : MatrixBlockSpace m n ×
      (∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) ↦
      projLiftedOp (scaledHaarLayerProj hr q.2) q.1 :=
    continuous_projLiftedOp_pair.comp
      (((continuous_scaledHaarLayerProj hr).comp continuous_snd).prodMk continuous_fst)
  have hind := condExp_comp_indep_eq_integral (ℱ.le k) hG_meas (E.O_meas k) (E.O_indep k)
    (E.O_law k) hφ_cont (hOp_L2.integrable one_le_two)
  have hint_eq : (fun ω ↦ ∫ O, projLiftedOp (scaledHaarLayerProj hr O) (G ω) ∂haarLayerMeasure m) =
      G := funext fun ω ↦ integral_haarLayerMeasure_projLiftedOp (hr0 hr2) hr (G ω)
  exact htower.symm.trans (hFPlus_down.trans (hind.trans (by rw [hint_eq])))

/-- Lemma 4(i): conditional unbiasedness $\mathbb E[\widehat{\boldsymbol V}^{k+1} \mid
\mathcal F_k] = \nabla_{\boldsymbol Y} g(x^k, \boldsymbol Y^k)$. -/
theorem condExp_VHat_given_F (k : ℕ) :
    P[E.VHat k | ℱ k] =ᵐ[P] fun ω ↦ M.gradGY (E.x k ω) (E.ySeq k ω) := by
  have hF : E.ℱPlus k = brosFPlus ℱ E.O_proj k := rfl
  have hmean : P[E.VTilde k | E.ℱPlus k] =ᵐ[P]
      fun ω ↦ projCompress (E.P_proj k ω) (M.gradGY (E.x k ω) (E.ySeq k ω)) := by
    have h0 := E.VTilde_mean k
    rw [← hF] at h0
    filter_upwards [h0] with ω hω
    simpa only [P_proj_def, M.gradY_projectedObj_g_zero] using hω
  exact E.condExp_projLift_of_condExp_projCompress k (E.VTilde_memLp k)
    (M.stronglyMeasurable_gradGY (E.x_meas k) (E.ySeq_meas k))
    (M.memLp_gradGY (E.x_memLp k) (E.ySeq_memLp k)) hmean

theorem condExp_VHat_sub_eq_zero (k : ℕ) :
    P[fun ω ↦ E.VHat k ω - M.gradGY (E.x k ω) (E.ySeq k ω) | ℱ k] =ᵐ[P] 0 := by
  have hG_meas := M.stronglyMeasurable_gradGY (E.x_meas k) (E.ySeq_meas k)
  have hG_int := (M.memLp_gradGY (E.x_memLp k) (E.ySeq_memLp k)).integrable one_le_two
  have hsub := condExp_sub ((E.VHat_memLp k).integrable one_le_two) hG_int (ℱ k)
  have hc := condExp_of_stronglyMeasurable (ℱ.le k) hG_meas hG_int
  filter_upwards [hsub, E.condExp_VHat_given_F k] with ω hs hm
  change P[fun ω' ↦ E.VHat k ω' - M.gradGY (E.x k ω') (E.ySeq k ω') | ℱ k] ω = 0
  rw [show (fun ω' ↦ E.VHat k ω' - M.gradGY (E.x k ω') (E.ySeq k ω')) =
    E.VHat k - (fun ω' ↦ M.gradGY (E.x k ω') (E.ySeq k ω')) from rfl, hs, Pi.sub_apply, hc, hm,
    sub_self]

/-- Lemma 4(i): conditional unbiasedness $\mathbb E[\widehat W^{k+1} \mid \mathcal F_k] =
\nabla_x f(x^k, \boldsymbol Y^k) - \mathcal J(x^k, \boldsymbol Y^k)[\boldsymbol Z^k]$. -/
theorem condExp_WHat_given_F (k : ℕ) :
    P[E.WHat k | ℱ k] =ᵐ[P] fun ω ↦ M.fullSpaceDirX (E.x k ω) (E.ySeq k ω) (E.zSeq k ω) := by
  have hF : E.ℱPlus k = brosFPlus ℱ E.O_proj k := rfl
  have hU_FPlus : P[E.UTildeX k | E.ℱPlus k] =ᵐ[P] fun ω ↦ M.gradFX (E.x k ω) (E.ySeq k ω) := by
    have h0 := E.UTildeX_mean k
    rw [← hF] at h0
    filter_upwards [h0] with ω hω
    simpa only [P_proj_def, M.gradX_projectedObj_f_zero] using hω
  have hU_F : P[E.UTildeX k | ℱ k] =ᵐ[P] fun ω ↦ M.gradFX (E.x k ω) (E.ySeq k ω) := by
    have htw := (condExp_condExp_of_le (E.ℱ_le_ℱPlus k) (E.ℱPlus_le k)
      (μ := P) (f := E.UTildeX k)).symm
    have hc := condExp_of_stronglyMeasurable (ℱ.le k) (E.stronglyMeasurable_gradFX_F k)
      ((E.memLp_gradFX k).integrable one_le_two)
    exact htw.trans ((condExp_congr_ae hU_FPlus).trans (by rw [hc]))
  let W : Ω → MatrixBlockSpace r n := fun ω ↦ projCompress (E.P_proj k ω) (E.zSeq k ω)
  have hW_meas : StronglyMeasurable[E.ℱPlus k] W :=
    continuous_projCompress_pair_unb.comp_stronglyMeasurable
      ((E.stronglyMeasurable_P_proj_FPlus k).prodMk ((E.zSeq_meas k).mono (E.ℱ_le_ℱPlus k)))
  have hW_L2 : MemLp W 2 P := by
    refine ((E.zSeq_memLp k).norm.const_mul (Real.sqrt (projRatio m r))).mono'
      (hW_meas.mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
      (norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (E.zSeq k ω)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (projRatio_pos m r).le])
  have hJNoise_W_L2 : MemLp (fun ω ↦ E.JNoise k ω (W ω)) 2 P :=
    clm_apply_memLp_two (E.ℱPlus_le k) (sq_nonneg _) (E.JNoise_meas k) (E.JNoise_memLp k)
      (E.JNoise_condVar_FPlus k) hW_meas hW_L2
  have hJNoise_W_zero : P[fun ω ↦ E.JNoise k ω (W ω) | E.ℱPlus k] =ᵐ[P] 0 :=
    clm_condExp_apply_eq_zero (E.ℱPlus_le k) (sq_nonneg _) (E.JNoise_meas k) (E.JNoise_memLp k)
      (E.JNoise_condExp_FPlus k) (E.JNoise_condVar_FPlus k) hW_meas hW_L2
  have hdetJ_W_meas : StronglyMeasurable[E.ℱPlus k] (fun ω ↦ E.detJ k ω (W ω)) :=
    stronglyMeasurable_clm_apply (E.stronglyMeasurable_detJ_apply_FPlus k) hW_meas
  have hdetJ_eq : (fun ω ↦ E.detJ k ω (W ω)) =
      fun ω ↦ M.jacGXY (E.x k ω) (E.ySeq k ω)
        (projLiftedOp (scaledHaarLayerProj hr (E.O_proj k ω)) (E.zSeq k ω)) :=
    funext fun ω ↦ by
      change (M.jacGXY (E.x k ω) (E.ySeq k ω))
        (projLift (scaledHaarLayerProj hr (E.O_proj k ω))
          (projCompress (scaledHaarLayerProj hr (E.O_proj k ω)) (E.zSeq k ω))) = _
      rw [projLift_projCompress]
  have hdetJ_W_L2 : MemLp (fun ω ↦ E.detJ k ω (W ω)) 2 P := by
    have hOp_L2 := E.memLp_projLiftedOp_P_proj_of_memLp k
      ((E.zSeq_meas k).mono (ℱ.le k)) (E.zSeq_memLp k)
    refine (hOp_L2.norm.const_mul M.L_g1).mono'
      (hdetJ_W_meas.mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have heqω : E.detJ k ω (W ω) =
        M.jacGXY (E.x k ω) (E.ySeq k ω) (projLiftedOp (E.P_proj k ω) (E.zSeq k ω)) := by
      change (M.jacGXY (E.x k ω) (E.ySeq k ω))
        (projLift (E.P_proj k ω) (projCompress (E.P_proj k ω) (E.zSeq k ω))) = _
      rw [projLift_projCompress]
    rw [heqω]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (M.norm_jacGXY_le _ _) (norm_nonneg _))
  have hJT_W_L2 : MemLp (fun ω ↦ E.JTilde k ω (W ω)) 2 P := by
    have heq : (fun ω ↦ E.JTilde k ω (W ω)) = fun ω ↦ E.detJ k ω (W ω) + E.JNoise k ω (W ω) :=
      funext fun ω ↦ by simp [JNoise_def]
    rw [heq]; exact hdetJ_W_L2.add hJNoise_W_L2
  have hJT_FPlus : P[fun ω ↦ E.JTilde k ω (W ω) | E.ℱPlus k] =ᵐ[P]
      fun ω ↦ E.detJ k ω (W ω) := by
    have hsub := condExp_sub (hJT_W_L2.integrable one_le_two)
      (hdetJ_W_L2.integrable one_le_two) (E.ℱPlus k)
    have hc := condExp_of_stronglyMeasurable (E.ℱPlus_le k) hdetJ_W_meas
      (hdetJ_W_L2.integrable one_le_two)
    have heq : (fun ω ↦ E.JTilde k ω (W ω) - E.detJ k ω (W ω)) =
        fun ω ↦ E.JNoise k ω (W ω) := funext fun ω ↦ rfl
    filter_upwards [hsub, hJNoise_W_zero] with ω hs hz
    have hz' : P[fun ω' ↦ E.JTilde k ω' (W ω') - E.detJ k ω' (W ω') | E.ℱPlus k] ω = 0 := by
      rwa [heq]
    change P[fun ω' ↦ E.JTilde k ω' (W ω') - E.detJ k ω' (W ω') | E.ℱPlus k] ω =
      P[fun ω' ↦ E.JTilde k ω' (W ω') | E.ℱPlus k] ω -
        P[fun ω' ↦ E.detJ k ω' (W ω') | E.ℱPlus k] ω at hs
    rw [hc] at hs
    exact sub_eq_zero.mp (hs.symm.trans hz')
  have hJT_F : P[fun ω ↦ E.JTilde k ω (W ω) | ℱ k] =ᵐ[P]
      fun ω ↦ M.jacGXY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω) := by
    have htw := (condExp_condExp_of_le (E.ℱ_le_ℱPlus k) (E.ℱPlus_le k)
      (μ := P) (f := fun ω ↦ E.JTilde k ω (W ω))).symm
    have hdown := condExp_congr_ae hJT_FPlus (m := ℱ k)
    have hdet_int : Integrable (fun ω ↦ M.jacGXY (E.x k ω) (E.ySeq k ω)
        (projLiftedOp (scaledHaarLayerProj hr (E.O_proj k ω)) (E.zSeq k ω))) P :=
      hdetJ_eq ▸ hdetJ_W_L2.integrable one_le_two
    have hind := condExp_comp_indep_eq_integral (ℱ.le k)
      ((E.x_meas k).prodMk ((E.ySeq_meas k).prodMk (E.zSeq_meas k)))
      (E.O_meas k) (E.O_indep k) (E.O_law k) (continuous_jacGXY_projLiftedOp hr M) hdet_int
    have hint_id : (fun ω ↦ ∫ O, M.jacGXY (E.x k ω) (E.ySeq k ω)
        (projLiftedOp (scaledHaarLayerProj hr O) (E.zSeq k ω)) ∂haarLayerMeasure m) =
        fun ω ↦ M.jacGXY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω) := by
      ext ω
      have hint_op : Integrable
          (fun O ↦ projLiftedOp (scaledHaarLayerProj hr O) (E.zSeq k ω))
          (haarLayerMeasure m) :=
        integrable_of_continuous_on_compact <|
          continuous_projLiftedOp_pair.comp
            ((continuous_scaledHaarLayerProj hr).prodMk continuous_const)
      rw [(M.jacGXY (E.x k ω) (E.ySeq k ω)).integral_comp_comm hint_op,
        integral_haarLayerMeasure_projLiftedOp (hr0 hr2) hr (E.zSeq k ω)]
    have hdetJ_down : P[fun ω ↦ E.detJ k ω (W ω) | ℱ k] =ᵐ[P]
        fun ω ↦ M.jacGXY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω) := by
      rw [hdetJ_eq]; exact hind.trans (by rw [hint_id])
    exact htw.trans (hdown.trans hdetJ_down)
  have heq_W : E.WHat k = (E.UTildeX k) - fun ω ↦ E.JTilde k ω (W ω) := rfl
  rw [heq_W]
  filter_upwards [condExp_sub ((E.UTildeX_memLp k).integrable one_le_two)
    (hJT_W_L2.integrable one_le_two) (ℱ k), hU_F, hJT_F] with ω hsub hU hJ
  simp only [Pi.sub_apply] at hsub; rw [hsub, hU, hJ]; rfl

theorem condExp_WHat_sub_eq_zero (k : ℕ) :
    P[fun ω ↦ E.WHat k ω - M.fullSpaceDirX (E.x k ω) (E.ySeq k ω) (E.zSeq k ω) | ℱ k] =ᵐ[P]
      0 := by
  have hD_meas := M.stronglyMeasurable_fullSpaceDirX (E.x_meas k) (E.ySeq_meas k) (E.zSeq_meas k)
  have hD_int := (M.memLp_fullSpaceDirX (E.x_memLp k) (E.ySeq_memLp k)
    (E.zSeq_memLp k)).integrable one_le_two
  have hsub := condExp_sub ((E.WHat_memLp k).integrable one_le_two) hD_int (ℱ k)
  have hc := condExp_of_stronglyMeasurable (ℱ.le k) hD_meas hD_int
  filter_upwards [hsub, E.condExp_WHat_given_F k] with ω hs hm
  change P[fun ω' ↦ E.WHat k ω' - M.fullSpaceDirX (E.x k ω') (E.ySeq k ω') (E.zSeq k ω') | ℱ k] ω
    = 0
  rw [show (fun ω' ↦ E.WHat k ω' - M.fullSpaceDirX (E.x k ω') (E.ySeq k ω') (E.zSeq k ω')) =
    E.WHat k - (fun ω' ↦ M.fullSpaceDirX (E.x k ω') (E.ySeq k ω') (E.zSeq k ω')) from rfl,
    hs, Pi.sub_apply, hc, hm, sub_self]

private lemma detH_probe_bound (k : ℕ) (ω : Ω) :
    ‖E.detH k ω (globalProbeBlock (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω)))‖ ^ 2 ≤
      projRatio m r ^ 2 * M.L_g1 ^ 2 * dimSumRN r n := by
  let ΔB : MatrixBlockSpace r n :=
    globalProbeBlock (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))
  have hsq := norm_detProjHess_apply_sq_le hr (E.O_proj k ω)
    (M.hessGYY (E.x k ω) (E.ySeq k ω)) M.L_g1_pos.le
    (fun U ↦ (ContinuousLinearMap.le_opNorm _ U).trans
      (mul_le_mul_of_nonneg_right (M.norm_hessGYY_le _ _) (norm_nonneg _))) ΔB
  have hΔB : ‖ΔB‖ ^ 2 = dimSumRN r n := by
    dsimp only [ΔB]
    rw [norm_globalProbeBlock_sq (isRademacherVec_layerProbeU _) (isRademacherVec_layerProbeXi _),
      dimSumRN_def]
  rwa [hΔB] at hsq

private lemma memLp_maskedLiftedHVP_det (k : ℕ) (t ℓ : Fin L) :
    MemLp (fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω) t ℓ) 2 P := by
  have hω : 0 ≤ projRatio m r := (projRatio_pos m r).le
  have hP_sm : StronglyMeasurable[E.ℱPlus k] (E.P_proj k) := E.stronglyMeasurable_P_proj_FPlus k
  let Wt : Ω → MatrixBlockSpace r n := fun ω ↦
    blockInsert t ((E.P_proj k ω t)ᵀ * E.zSeq k ω t)
  have hWt_m : StronglyMeasurable[E.ℱPlus k] Wt :=
    (blockInsert t).continuous.comp_stronglyMeasurable <|
      (continuous_fst.matrix_transpose.matrix_mul continuous_snd).comp_stronglyMeasurable
        (((continuous_apply t).comp_stronglyMeasurable hP_sm).prodMk
          ((blockExtract t).continuous.comp_stronglyMeasurable
            ((E.zSeq_meas k).mono (E.ℱ_le_ℱPlus k))))
  have hdet_m : StronglyMeasurable (fun ω ↦ E.detH k ω (Wt ω)) :=
    stronglyMeasurable_clm_apply
      (fun w ↦ (E.stronglyMeasurable_detH_apply_FPlus k w).mono (E.ℱPlus_le k))
      (hWt_m.mono (E.ℱPlus_le k))
  have hsm : StronglyMeasurable
      (fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω) t ℓ) :=
    (continuous_fst.matrix_mul continuous_snd).comp_stronglyMeasurable
      (((continuous_apply ℓ).comp_stronglyMeasurable (hP_sm.mono (E.ℱPlus_le k))).prodMk
        ((blockExtract ℓ).continuous.comp_stronglyMeasurable hdet_m))
  refine ((E.zSeq_memLp k).norm.const_mul (projRatio m r ^ 2 * M.L_g1)).mono'
    hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by have := M.L_g1_pos; positivity) ?_
  rw [maskedLiftedHVP_def, P_proj_def, scaledHaarLayerProj_apply,
    norm_sq_scaledHaarProj_mul (hr ℓ) (E.O_proj k ω ℓ)]
  have hblk : ‖(E.detH k ω (Wt ω)) ℓ‖ ^ 2 ≤ ‖E.detH k ω (Wt ω)‖ ^ 2 := by
    rw [matrixBlockSpace_norm_sq]
    exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖(E.detH k ω (Wt ω)) i‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
  have hdet := norm_detProjHess_apply_sq_le hr (E.O_proj k ω)
    (M.hessGYY (E.x k ω) (E.ySeq k ω)) M.L_g1_pos.le
    (fun U ↦ (ContinuousLinearMap.le_opNorm _ U).trans
      (mul_le_mul_of_nonneg_right (M.norm_hessGYY_le _ _) (norm_nonneg _))) (Wt ω)
  have hWt : ‖Wt ω‖ ^ 2 ≤ projRatio m r * ‖E.zSeq k ω‖ ^ 2 := by
    dsimp only [Wt]; rw [norm_blockInsert]
    have h1 : ‖(scaledHaarProj (hr t) (E.O_proj k ω t))ᵀ * E.zSeq k ω t‖ ^ 2 ≤
        ‖projCompress (E.P_proj k ω) (E.zSeq k ω)‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum
        (f := fun i : Fin L ↦ ‖projCompress (E.P_proj k ω) (E.zSeq k ω) i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ t)
    exact h1.trans (norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (E.zSeq k ω))
  have hmr := div_le_projRatio m r ℓ
  calc ((m ℓ : ℝ) / (r ℓ : ℝ)) * ‖(E.detH k ω (Wt ω)) ℓ‖ ^ 2
      ≤ projRatio m r * (projRatio m r ^ 2 * M.L_g1 ^ 2 * ‖Wt ω‖ ^ 2) :=
        mul_le_mul hmr (hblk.trans hdet) (sq_nonneg _) hω
    _ ≤ projRatio m r * (projRatio m r ^ 2 * M.L_g1 ^ 2 * (projRatio m r * ‖E.zSeq k ω‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWt (by positivity)) hω
    _ = (projRatio m r ^ 2 * M.L_g1 * ‖E.zSeq k ω‖) ^ 2 := by ring

private lemma memLp_corrTermBSharp_det (k : ℕ) (ℓ : Fin L) :
    let ΔB : Ω → MatrixBlockSpace r n := fun ω ↦
      globalProbeBlock (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))
    MemLp (fun ω ↦ corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
      (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)) 2 P := by
  intro ΔB
  have hω_pos := projRatio_pos m r
  have hP_sm : StronglyMeasurable (E.P_proj k) :=
    (E.stronglyMeasurable_P_proj_FPlus k).mono (E.ℱPlus_le k)
  have hz_sm : StronglyMeasurable (E.zSeq k) := (E.zSeq_meas k).mono (ℱ.le k)
  have hM_sm : StronglyMeasurable (fun ω ↦ E.detH k ω (ΔB ω)) :=
    stronglyMeasurable_clm_apply
      (fun w ↦ (E.stronglyMeasurable_detH_apply_FPlus k w).mono (E.ℱPlus_le k))
      ((E.stronglyMeasurable_globalProbe_FPlusPlus k).mono (E.ℱPlusPlus_le k))
  have hu_sm : StronglyMeasurable (fun ω ↦ layerProbeU (E.probe k ω)) :=
    (E.stronglyMeasurable_probeU_FPlusPlus k).mono (E.ℱPlusPlus_le k)
  have hξ_sm : StronglyMeasurable (fun ω ↦ layerProbeXi (E.probe k ω)) :=
    (E.stronglyMeasurable_probeXi_FPlusPlus k).mono (E.ℱPlusPlus_le k)
  have hsm_b : StronglyMeasurable (fun ω ↦ corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ)
      ((E.detH k ω (ΔB ω)) ℓ) (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)) :=
    continuous_corrTermBSharp_quad_unb.comp_stronglyMeasurable
      ((((((continuous_apply ℓ).comp_stronglyMeasurable hP_sm).prodMk
        ((blockExtract ℓ).continuous.comp_stronglyMeasurable hz_sm)).prodMk
        ((blockExtract ℓ).continuous.comp_stronglyMeasurable hM_sm)).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hu_sm)).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hξ_sm))
  refine ((E.zSeq_memLp k).norm.const_mul
      (projRatio m r ^ 2 * M.L_g1 * Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ) * dimSumRN r n))).mono'
    hsm_b.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by have := M.L_g1_pos; positivity) ?_
  have hb := norm_corrTermBSharp_scaledHaarProj_sq_le (hr ℓ) (E.O_proj k ω ℓ) (E.zSeq k ω ℓ)
    ((E.detH k ω (ΔB ω)) ℓ) (isRademacherVec_layerProbeU (E.probe k ω) ℓ)
    (isRademacherVec_layerProbeXi (E.probe k ω) ℓ)
  have hM : ‖(E.detH k ω (ΔB ω)) ℓ‖ ^ 2 ≤ ‖E.detH k ω (ΔB ω)‖ ^ 2 := by
    rw [matrixBlockSpace_norm_sq]
    exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖(E.detH k ω (ΔB ω)) i‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
  have hPz : ‖(scaledHaarProj (hr ℓ) (E.O_proj k ω ℓ))ᵀ * E.zSeq k ω ℓ‖ ^ 2 ≤
      projRatio m r * ‖E.zSeq k ω‖ ^ 2 := by
    have h1 : ‖(scaledHaarProj (hr ℓ) (E.O_proj k ω ℓ))ᵀ * E.zSeq k ω ℓ‖ ^ 2 ≤
        ‖projCompress (E.P_proj k ω) (E.zSeq k ω)‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum
        (f := fun i : Fin L ↦ ‖projCompress (E.P_proj k ω) (E.zSeq k ω) i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    exact h1.trans (norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (E.zSeq k ω))
  have hM_b := hM.trans (E.detH_probe_bound k ω)
  have hmr := div_le_projRatio m r ℓ
  have hsq_rn : Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ) * dimSumRN r n) ^ 2 =
      (r ℓ : ℝ) * (n ℓ : ℝ) * dimSumRN r n :=
    Real.sq_sqrt (mul_nonneg (by positivity) (dimSumRN_nonneg r n))
  calc ‖corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)‖ ^ 2
      ≤ ((m ℓ : ℝ) / (r ℓ : ℝ)) * ((r ℓ : ℝ) * (n ℓ : ℝ)) * ‖(E.detH k ω (ΔB ω)) ℓ‖ ^ 2 *
          ‖(scaledHaarProj (hr ℓ) (E.O_proj k ω ℓ))ᵀ * E.zSeq k ω ℓ‖ ^ 2 := hb
    _ ≤ projRatio m r * ((r ℓ : ℝ) * (n ℓ : ℝ)) *
          (projRatio m r ^ 2 * M.L_g1 ^ 2 * dimSumRN r n) * (projRatio m r * ‖E.zSeq k ω‖ ^ 2) := by
        have hdim_nn := dimSumRN_nonneg r n
        have h1 := mul_le_mul_of_nonneg_right hmr (by positivity : 0 ≤ (r ℓ : ℝ) * (n ℓ : ℝ))
        have h2 := mul_le_mul h1 hM_b (sq_nonneg _) (by positivity)
        exact mul_le_mul h2 hPz (sq_nonneg _) (by positivity)
    _ = (projRatio m r ^ 2 * M.L_g1 *
          Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ) * dimSumRN r n) * ‖E.zSeq k ω‖) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hsq_rn]; ring

private lemma memLp_corrTermC_det (k : ℕ) (ℓ : Fin L) :
    let ΔB : Ω → MatrixBlockSpace r n := fun ω ↦
      globalProbeBlock (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))
    MemLp (fun ω ↦ corrTermC (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
      (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)) 2 P := by
  intro ΔB
  have hω_pos := projRatio_pos m r
  have hz_sm : StronglyMeasurable (E.zSeq k) := (E.zSeq_meas k).mono (ℱ.le k)
  have hM_sm : StronglyMeasurable (fun ω ↦ E.detH k ω (ΔB ω)) :=
    stronglyMeasurable_clm_apply
      (fun w ↦ (E.stronglyMeasurable_detH_apply_FPlus k w).mono (E.ℱPlus_le k))
      ((E.stronglyMeasurable_globalProbe_FPlusPlus k).mono (E.ℱPlusPlus_le k))
  have hu_sm : StronglyMeasurable (fun ω ↦ layerProbeU (E.probe k ω)) :=
    (E.stronglyMeasurable_probeU_FPlusPlus k).mono (E.ℱPlusPlus_le k)
  have hξ_sm : StronglyMeasurable (fun ω ↦ layerProbeXi (E.probe k ω)) :=
    (E.stronglyMeasurable_probeXi_FPlusPlus k).mono (E.ℱPlusPlus_le k)
  have hsm_c : StronglyMeasurable (fun ω ↦ corrTermC (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
      (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)) :=
    continuous_corrTermC_quad_unb.comp_stronglyMeasurable
      (((((blockExtract ℓ).continuous.comp_stronglyMeasurable hz_sm).prodMk
        ((blockExtract ℓ).continuous.comp_stronglyMeasurable hM_sm)).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hu_sm)).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hξ_sm))
  refine ((E.zSeq_memLp k).norm.const_mul
      (projRatio m r * M.L_g1 * Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ) * dimSumRN r n))).mono'
    hsm_c.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by have := M.L_g1_pos; positivity) ?_
  have hc := norm_corrTermC_sq_le (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
    (isRademacherVec_layerProbeU (E.probe k ω) ℓ)
    (isRademacherVec_layerProbeXi (E.probe k ω) ℓ)
  have hZ : ‖E.zSeq k ω ℓ‖ ^ 2 ≤ ‖E.zSeq k ω‖ ^ 2 := by
    rw [matrixBlockSpace_norm_sq]
    exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖E.zSeq k ω i‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
  have hM : ‖(E.detH k ω (ΔB ω)) ℓ‖ ^ 2 ≤ ‖E.detH k ω (ΔB ω)‖ ^ 2 := by
    rw [matrixBlockSpace_norm_sq]
    exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖(E.detH k ω (ΔB ω)) i‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
  have hM_b := hM.trans (E.detH_probe_bound k ω)
  have hsq_rn : Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ) * dimSumRN r n) ^ 2 =
      (r ℓ : ℝ) * (n ℓ : ℝ) * dimSumRN r n :=
    Real.sq_sqrt (mul_nonneg (by positivity) (dimSumRN_nonneg r n))
  calc ‖corrTermC (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)‖ ^ 2
      ≤ (r ℓ : ℝ) * (n ℓ : ℝ) * ‖E.zSeq k ω ℓ‖ ^ 2 * ‖(E.detH k ω (ΔB ω)) ℓ‖ ^ 2 := hc
    _ = (r ℓ : ℝ) * (n ℓ : ℝ) * (‖E.zSeq k ω ℓ‖ ^ 2 * ‖(E.detH k ω (ΔB ω)) ℓ‖ ^ 2) := by ring
    _ ≤ (r ℓ : ℝ) * (n ℓ : ℝ) * (‖E.zSeq k ω‖ ^ 2 *
          (projRatio m r ^ 2 * M.L_g1 ^ 2 * dimSumRN r n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hZ hM_b (sq_nonneg _) (sq_nonneg _))
          (by positivity : 0 ≤ (r ℓ : ℝ) * (n ℓ : ℝ))
    _ = (projRatio m r * M.L_g1 *
          Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ) * dimSumRN r n) * ‖E.zSeq k ω‖) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hsq_rn]; ring

private lemma memLp_detHCorrHat (k : ℕ) :
    MemLp (fun ω ↦ multilayerCorrHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω)
      (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))) 2 P := by
  have hblk_L2 : ∀ ℓ : Fin L, MemLp (fun ω ↦
      multilayerCorrHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω)
        (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω)) ℓ) 2 P := fun ℓ ↦ by
    have hA := (E.memLp_maskedLiftedHVP_det k ℓ ℓ).const_smul (corrCoeffA (m ℓ) (r ℓ))
    have hB := (E.memLp_corrTermBSharp_det k ℓ).const_smul (corrCoeffB (m ℓ) (r ℓ))
    have hC := (E.memLp_corrTermC_det k ℓ).const_smul (corrCoeffC (m ℓ) (r ℓ))
    have hD := memLp_finset_sum_unb (Finset.univ.erase ℓ) fun t _ ↦
      E.memLp_maskedLiftedHVP_det k t ℓ
    refine (((hA.sub hB).sub hC).add hD).ae_eq (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    rfl
  have hall : (fun ω ↦ multilayerCorrHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω)
      (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))) =
      fun ω ↦ ∑ ℓ : Fin L, blockInsert ℓ (multilayerCorrHVP (E.P_proj k ω) (E.zSeq k ω)
        (E.detH k ω) (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω)) ℓ) :=
    funext fun ω ↦ (sum_blockInsert_apply _).symm
  rw [hall]
  exact memLp_finset_sum_unb Finset.univ fun ℓ _ ↦ (blockInsert ℓ).comp_memLp' (hblk_L2 ℓ)

private lemma condExp_maskedLiftedHVP_sub_det_zero (k : ℕ) (t ℓ : Fin L) :
    Integrable (fun ω ↦
        maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ -
        maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω) t ℓ) P ∧
      P[fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ -
        maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω) t ℓ | E.ℱPlusPlus k] =ᵐ[P] 0 := by
  have hω_pos := projRatio_pos m r
  have hP_sm : StronglyMeasurable[E.ℱPlusPlus k] (E.P_proj k) :=
    (E.stronglyMeasurable_P_proj_FPlus k).mono (E.ℱPlus_le_ℱPlusPlus k)
  let Wt : Ω → MatrixBlockSpace r n := fun ω ↦
    blockInsert t ((E.P_proj k ω t)ᵀ * E.zSeq k ω t)
  have hWt_meas : StronglyMeasurable[E.ℱPlusPlus k] Wt :=
    (blockInsert t).continuous.comp_stronglyMeasurable <|
      (continuous_fst.matrix_transpose.matrix_mul continuous_snd).comp_stronglyMeasurable
        (((continuous_apply t).comp_stronglyMeasurable hP_sm).prodMk
          ((blockExtract t).continuous.comp_stronglyMeasurable
            ((E.zSeq_meas k).mono (E.ℱ_le_ℱPlusPlus k))))
  have hWt_L2 : MemLp Wt 2 P := by
    refine ((E.zSeq_memLp k).norm.const_mul (Real.sqrt (projRatio m r))).mono'
      (hWt_meas.mono (E.ℱPlusPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have h1 : ‖Wt ω‖ ^ 2 ≤ ‖projCompress (E.P_proj k ω) (E.zSeq k ω)‖ ^ 2 := by
      dsimp only [Wt]; rw [norm_blockInsert, matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum
        (f := fun i : Fin L ↦ ‖projCompress (E.P_proj k ω) (E.zSeq k ω) i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ t)
    exact h1.trans ((norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (E.zSeq k ω)).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hω_pos.le]))
  have hMWt_L2 : MemLp (fun ω ↦ E.HNoise k ω (Wt ω)) 2 P :=
    clm_apply_memLp_two (E.ℱPlusPlus_le k) (sq_nonneg _) (E.HNoise_meas k) (E.HNoise_memLp k)
      (E.HNoise_condVar_FPlusPlus k) hWt_meas hWt_L2
  have hMWt_zero : P[fun ω ↦ E.HNoise k ω (Wt ω) | E.ℱPlusPlus k] =ᵐ[P] 0 :=
    clm_condExp_apply_eq_zero (E.ℱPlusPlus_le k) (sq_nonneg _) (E.HNoise_meas k) (E.HNoise_memLp k)
      (E.HNoise_condExp_FPlusPlus k) (E.HNoise_condVar_FPlusPlus k) hWt_meas hWt_L2
  let LP : Ω → (MatrixBlockSpace r n →L[ℝ] Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) := fun ω ↦
    (matrixMulLeftCLM (E.P_proj k ω ℓ)).comp (blockExtract ℓ)
  have hLP_meas : ∀ w : MatrixBlockSpace r n,
      StronglyMeasurable[E.ℱPlusPlus k] (fun ω ↦ LP ω w) := fun w ↦ by
    have heq : (fun ω ↦ LP ω w) = fun ω ↦ E.P_proj k ω ℓ * w ℓ := rfl
    rw [heq]
    exact (continuous_fst.matrix_mul continuous_const).comp_stronglyMeasurable
      (((continuous_apply ℓ).comp_stronglyMeasurable hP_sm).prodMk
        (stronglyMeasurable_const : StronglyMeasurable[E.ℱPlusPlus k] fun _ : Ω ↦ w ℓ))
  have hLP_L2 : ∀ w : MatrixBlockSpace r n, MemLp (fun ω ↦ LP ω w) 2 P := fun w ↦ by
    refine (memLp_const (Real.sqrt (projRatio m r) * ‖w‖)).mono'
      ((hLP_meas w).mono (E.ℱPlusPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have h1 : ‖E.P_proj k ω ℓ * w ℓ‖ ^ 2 = ((m ℓ : ℝ) / (r ℓ : ℝ)) * ‖w ℓ‖ ^ 2 := by
      rw [P_proj_def, scaledHaarLayerProj_apply, norm_sq_scaledHaarProj_mul]
    have hblk : ‖w ℓ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖w i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    change ‖E.P_proj k ω ℓ * w ℓ‖ ^ 2 ≤ _
    rw [h1]
    calc ((m ℓ : ℝ) / (r ℓ : ℝ)) * ‖w ℓ‖ ^ 2
        ≤ projRatio m r * ‖w‖ ^ 2 :=
          mul_le_mul (div_le_projRatio m r ℓ) hblk (sq_nonneg _) hω_pos.le
      _ = (Real.sqrt (projRatio m r) * ‖w‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hω_pos.le]
  have heq : (fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ -
      maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω) t ℓ) =
      fun ω ↦ LP ω (E.HNoise k ω (Wt ω)) := funext fun ω ↦ by
    simp only [LP, maskedLiftedHVP_def, ContinuousLinearMap.comp_apply, blockExtract_apply,
      matrixMulLeftCLM_apply, HNoise_def, sub_apply, PiLp.sub_apply, Wt, ← Matrix.mul_sub]
  rw [heq]
  exact condExp_clm_apply_memLp_eq_zero (E.ℱPlusPlus_le k) hLP_meas hLP_L2 hMWt_L2 hMWt_zero

private lemma condExp_corrTermBSharp_sub_det_zero (k : ℕ) (ℓ : Fin L) :
    let ΔB : Ω → MatrixBlockSpace r n := fun ω ↦
      globalProbeBlock (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))
    Integrable (fun ω ↦
        corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) ((E.HTilde k ω (ΔB ω)) ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) -
        corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)) P ∧
      P[fun ω ↦
        corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) ((E.HTilde k ω (ΔB ω)) ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) -
        corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) | E.ℱPlusPlus k] =ᵐ[P]
        0 := by
  intro ΔB
  have hω_pos := projRatio_pos m r
  have hΔB_meas : StronglyMeasurable[E.ℱPlusPlus k] ΔB :=
    E.stronglyMeasurable_globalProbe_FPlusPlus k
  have hMprobe_L2 : MemLp (fun ω ↦ E.HNoise k ω (ΔB ω)) 2 P :=
    clm_apply_memLp_two (E.ℱPlusPlus_le k) (sq_nonneg _) (E.HNoise_meas k) (E.HNoise_memLp k)
      (E.HNoise_condVar_FPlusPlus k) hΔB_meas (E.memLp_globalProbe k)
  have hMprobe_zero : P[fun ω ↦ E.HNoise k ω (ΔB ω) | E.ℱPlusPlus k] =ᵐ[P] 0 :=
    clm_condExp_apply_eq_zero (E.ℱPlusPlus_le k) (sq_nonneg _) (E.HNoise_meas k) (E.HNoise_memLp k)
      (E.HNoise_condExp_FPlusPlus k) (E.HNoise_condVar_FPlusPlus k) hΔB_meas
      (E.memLp_globalProbe k)
  have hP_sm : StronglyMeasurable[E.ℱPlusPlus k] (E.P_proj k) :=
    (E.stronglyMeasurable_P_proj_FPlus k).mono (E.ℱPlus_le_ℱPlusPlus k)
  have hz_sm : StronglyMeasurable[E.ℱPlusPlus k] (E.zSeq k) :=
    (E.zSeq_meas k).mono (E.ℱ_le_ℱPlusPlus k)
  have hu_sm := E.stronglyMeasurable_probeU_FPlusPlus k
  have hξ_sm := E.stronglyMeasurable_probeXi_FPlusPlus k
  let LB : Ω → (MatrixBlockSpace r n →L[ℝ] Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) := fun ω ↦
    (corrTermBSharpCLM (E.P_proj k ω ℓ) (E.zSeq k ω ℓ)
      (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)).comp (blockExtract ℓ)
  have hLB_meas : ∀ w : MatrixBlockSpace r n,
      StronglyMeasurable[E.ℱPlusPlus k] (fun ω ↦ LB ω w) := fun w ↦ by
    have heq : (fun ω ↦ LB ω w) = fun ω ↦
        corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) (w ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) := rfl
    rw [heq]
    exact continuous_corrTermBSharp_quad_unb.comp_stronglyMeasurable
      ((((((continuous_apply ℓ).comp_stronglyMeasurable hP_sm).prodMk
        ((blockExtract ℓ).continuous.comp_stronglyMeasurable hz_sm)).prodMk
        stronglyMeasurable_const).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hu_sm)).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hξ_sm))
  have hLB_L2 : ∀ w : MatrixBlockSpace r n, MemLp (fun ω ↦ LB ω w) 2 P := fun w ↦ by
    refine ((E.zSeq_memLp k).norm.const_mul
        (projRatio m r * Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ)) * ‖w‖)).mono'
      ((hLB_meas w).mono (E.ℱPlusPlus_le k)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have hb := norm_corrTermBSharp_scaledHaarProj_sq_le (hr ℓ) (E.O_proj k ω ℓ) (E.zSeq k ω ℓ)
      (w ℓ) (isRademacherVec_layerProbeU (E.probe k ω) ℓ)
      (isRademacherVec_layerProbeXi (E.probe k ω) ℓ)
    have hM : ‖w ℓ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖w i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have hPz : ‖(scaledHaarProj (hr ℓ) (E.O_proj k ω ℓ))ᵀ * E.zSeq k ω ℓ‖ ^ 2 ≤
        projRatio m r * ‖E.zSeq k ω‖ ^ 2 := by
      have h1 : ‖(scaledHaarProj (hr ℓ) (E.O_proj k ω ℓ))ᵀ * E.zSeq k ω ℓ‖ ^ 2 ≤
          ‖projCompress (E.P_proj k ω) (E.zSeq k ω)‖ ^ 2 := by
        rw [matrixBlockSpace_norm_sq]
        exact Finset.single_le_sum
          (f := fun i : Fin L ↦ ‖projCompress (E.P_proj k ω) (E.zSeq k ω) i‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
      exact h1.trans (norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (E.zSeq k ω))
    have hmr := div_le_projRatio m r ℓ
    have hsq_rn : Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ)) ^ 2 = (r ℓ : ℝ) * (n ℓ : ℝ) :=
      Real.sq_sqrt (by positivity)
    change ‖corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) (w ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)‖ ^ 2 ≤ _
    calc ‖corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) (w ℓ)
            (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)‖ ^ 2
        ≤ ((m ℓ : ℝ) / (r ℓ : ℝ)) * ((r ℓ : ℝ) * (n ℓ : ℝ)) *
            ‖w ℓ‖ ^ 2 * ‖(scaledHaarProj (hr ℓ) (E.O_proj k ω ℓ))ᵀ * E.zSeq k ω ℓ‖ ^ 2 := hb
      _ ≤ projRatio m r * ((r ℓ : ℝ) * (n ℓ : ℝ)) * ‖w‖ ^ 2 *
            (projRatio m r * ‖E.zSeq k ω‖ ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_right hmr (by positivity : 0 ≤ (r ℓ : ℝ) * (n ℓ : ℝ))
          have h2 := mul_le_mul h1 hM (sq_nonneg _) (by positivity)
          exact mul_le_mul h2 hPz (sq_nonneg _) (by positivity)
      _ = (projRatio m r * Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ)) * ‖w‖ * ‖E.zSeq k ω‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, hsq_rn]; ring
  have heq : (fun ω ↦
      corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) ((E.HTilde k ω (ΔB ω)) ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) -
      corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)) =
      fun ω ↦ LB ω (E.HNoise k ω (ΔB ω)) := funext fun ω ↦ by
    simp only [LB, ContinuousLinearMap.comp_apply, blockExtract_apply, corrTermBSharpCLM_apply,
      ← corrTermBSharp_sub, HNoise_def, sub_apply, PiLp.sub_apply]
  rw [heq]
  exact condExp_clm_apply_memLp_eq_zero (E.ℱPlusPlus_le k) hLB_meas hLB_L2 hMprobe_L2 hMprobe_zero

private lemma condExp_corrTermC_sub_det_zero (k : ℕ) (ℓ : Fin L) :
    let ΔB : Ω → MatrixBlockSpace r n := fun ω ↦
      globalProbeBlock (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))
    Integrable (fun ω ↦
        corrTermC (E.zSeq k ω ℓ) ((E.HTilde k ω (ΔB ω)) ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) -
        corrTermC (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)) P ∧
      P[fun ω ↦
        corrTermC (E.zSeq k ω ℓ) ((E.HTilde k ω (ΔB ω)) ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) -
        corrTermC (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) | E.ℱPlusPlus k] =ᵐ[P]
        0 := by
  intro ΔB
  have hΔB_meas : StronglyMeasurable[E.ℱPlusPlus k] ΔB :=
    E.stronglyMeasurable_globalProbe_FPlusPlus k
  have hMprobe_L2 : MemLp (fun ω ↦ E.HNoise k ω (ΔB ω)) 2 P :=
    clm_apply_memLp_two (E.ℱPlusPlus_le k) (sq_nonneg _) (E.HNoise_meas k) (E.HNoise_memLp k)
      (E.HNoise_condVar_FPlusPlus k) hΔB_meas (E.memLp_globalProbe k)
  have hMprobe_zero : P[fun ω ↦ E.HNoise k ω (ΔB ω) | E.ℱPlusPlus k] =ᵐ[P] 0 :=
    clm_condExp_apply_eq_zero (E.ℱPlusPlus_le k) (sq_nonneg _) (E.HNoise_meas k) (E.HNoise_memLp k)
      (E.HNoise_condExp_FPlusPlus k) (E.HNoise_condVar_FPlusPlus k) hΔB_meas
      (E.memLp_globalProbe k)
  have hz_sm : StronglyMeasurable[E.ℱPlusPlus k] (E.zSeq k) :=
    (E.zSeq_meas k).mono (E.ℱ_le_ℱPlusPlus k)
  have hu_sm := E.stronglyMeasurable_probeU_FPlusPlus k
  have hξ_sm := E.stronglyMeasurable_probeXi_FPlusPlus k
  let LC : Ω → (MatrixBlockSpace r n →L[ℝ] Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) := fun ω ↦
    (corrTermCCLM (E.zSeq k ω ℓ)
      (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)).comp (blockExtract ℓ)
  have hLC_meas : ∀ w : MatrixBlockSpace r n,
      StronglyMeasurable[E.ℱPlusPlus k] (fun ω ↦ LC ω w) := fun w ↦ by
    have heq : (fun ω ↦ LC ω w) = fun ω ↦
        corrTermC (E.zSeq k ω ℓ) (w ℓ)
          (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) := rfl
    rw [heq]
    exact continuous_corrTermC_quad_unb.comp_stronglyMeasurable
      (((((blockExtract ℓ).continuous.comp_stronglyMeasurable hz_sm).prodMk
        stronglyMeasurable_const).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hu_sm)).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hξ_sm))
  have hLC_L2 : ∀ w : MatrixBlockSpace r n, MemLp (fun ω ↦ LC ω w) 2 P := fun w ↦ by
    refine ((E.zSeq_memLp k).norm.const_mul
        (Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ)) * ‖w‖)).mono'
      ((hLC_meas w).mono (E.ℱPlusPlus_le k)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have hc := norm_corrTermC_sq_le (E.zSeq k ω ℓ) (w ℓ)
      (isRademacherVec_layerProbeU (E.probe k ω) ℓ)
      (isRademacherVec_layerProbeXi (E.probe k ω) ℓ)
    have hZ : ‖E.zSeq k ω ℓ‖ ^ 2 ≤ ‖E.zSeq k ω‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖E.zSeq k ω i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have hM : ‖w ℓ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖w i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have hsq_rn : Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ)) ^ 2 = (r ℓ : ℝ) * (n ℓ : ℝ) :=
      Real.sq_sqrt (by positivity)
    change ‖corrTermC (E.zSeq k ω ℓ) (w ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)‖ ^ 2 ≤ _
    calc ‖corrTermC (E.zSeq k ω ℓ) (w ℓ)
            (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)‖ ^ 2
        ≤ (r ℓ : ℝ) * (n ℓ : ℝ) * ‖E.zSeq k ω ℓ‖ ^ 2 * ‖w ℓ‖ ^ 2 := hc
      _ = (r ℓ : ℝ) * (n ℓ : ℝ) * (‖E.zSeq k ω ℓ‖ ^ 2 * ‖w ℓ‖ ^ 2) := by ring
      _ ≤ (r ℓ : ℝ) * (n ℓ : ℝ) * (‖E.zSeq k ω‖ ^ 2 * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hZ hM (sq_nonneg _) (sq_nonneg _))
            (by positivity : 0 ≤ (r ℓ : ℝ) * (n ℓ : ℝ))
      _ = (Real.sqrt ((r ℓ : ℝ) * (n ℓ : ℝ)) * ‖w‖ * ‖E.zSeq k ω‖) ^ 2 := by
          rw [mul_pow, mul_pow, hsq_rn]; ring
  have heq : (fun ω ↦
      corrTermC (E.zSeq k ω ℓ) ((E.HTilde k ω (ΔB ω)) ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) -
      corrTermC (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)) =
      fun ω ↦ LC ω (E.HNoise k ω (ΔB ω)) := funext fun ω ↦ by
    simp only [LC, ContinuousLinearMap.comp_apply, blockExtract_apply, corrTermCCLM_apply,
      ← corrTermC_sub, HNoise_def, sub_apply, PiLp.sub_apply]
  rw [heq]
  exact condExp_clm_apply_memLp_eq_zero (E.ℱPlusPlus_le k) hLC_meas hLC_L2 hMprobe_L2 hMprobe_zero

private lemma condExp_blockInsert_HCorrHat_sub_det_zero (k : ℕ) (ℓ : Fin L) :
    P[fun ω ↦ blockInsert ℓ (E.HCorrHat k ω ℓ -
      multilayerCorrHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω)
        (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω)) ℓ) | E.ℱPlusPlus k] =ᵐ[P]
      0 := by
  let ΔB : Ω → MatrixBlockSpace r n := fun ω ↦
    globalProbeBlock (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))
  have hA_d := E.condExp_maskedLiftedHVP_sub_det_zero k ℓ ℓ
  have hB_d := E.condExp_corrTermBSharp_sub_det_zero k ℓ
  have hC_d := E.condExp_corrTermC_sub_det_zero k ℓ
  have hM_d : ∀ t : Fin L, _ := fun t ↦ E.condExp_maskedLiftedHVP_sub_det_zero k t ℓ
  let dT_mat : Fin L → Ω → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := fun t ω ↦
    maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ -
      maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω) t ℓ
  let bT_mat : Ω → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := fun ω ↦
    corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) ((E.HTilde k ω (ΔB ω)) ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) -
      corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)
  let cT_mat : Ω → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := fun ω ↦
    corrTermC (E.zSeq k ω ℓ) ((E.HTilde k ω (ΔB ω)) ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ) -
      corrTermC (E.zSeq k ω ℓ) ((E.detH k ω (ΔB ω)) ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)
  let dT : Fin L → Ω → MatrixBlockSpace m n := fun t ω ↦ blockInsert ℓ (dT_mat t ω)
  let bT : Ω → MatrixBlockSpace m n := fun ω ↦ blockInsert ℓ (bT_mat ω)
  let cT : Ω → MatrixBlockSpace m n := fun ω ↦ blockInsert ℓ (cT_mat ω)
  let dA : Ω → MatrixBlockSpace m n := fun ω ↦ corrCoeffA (m ℓ) (r ℓ) • dT ℓ ω
  let dB : Ω → MatrixBlockSpace m n := fun ω ↦ corrCoeffB (m ℓ) (r ℓ) • bT ω
  let dC : Ω → MatrixBlockSpace m n := fun ω ↦ corrCoeffC (m ℓ) (r ℓ) • cT ω
  have hT_int : ∀ t : Fin L, Integrable (dT t) P :=
    fun t ↦ (blockInsert ℓ).integrable_comp (hM_d t).1
  have hbT_int : Integrable bT P := (blockInsert ℓ).integrable_comp hB_d.1
  have hcT_int : Integrable cT P := (blockInsert ℓ).integrable_comp hC_d.1
  have hT_zero : ∀ t : Fin L, P[dT t | E.ℱPlusPlus k] =ᵐ[P] 0 := fun t ↦ by
    have hc := (blockInsert ℓ).comp_condExp_comm (m := E.ℱPlusPlus k) (hM_d t).1
    have hM0 : P[dT_mat t | E.ℱPlusPlus k] =ᵐ[P] 0 := (hM_d t).2
    have hc' : (fun ω ↦ blockInsert ℓ (P[dT_mat t | E.ℱPlusPlus k] ω)) =ᵐ[P]
        P[dT t | E.ℱPlusPlus k] := hc
    filter_upwards [hc', hM0] with ω h1 h2
    change P[dT t | E.ℱPlusPlus k] ω = 0
    rw [← h1, h2, Pi.zero_apply, map_zero]
  have hbT_zero : P[bT | E.ℱPlusPlus k] =ᵐ[P] 0 := by
    have hc := (blockInsert ℓ).comp_condExp_comm (m := E.ℱPlusPlus k) hB_d.1
    have hB0 : P[bT_mat | E.ℱPlusPlus k] =ᵐ[P] 0 := hB_d.2
    have hc' : (fun ω ↦ blockInsert ℓ (P[bT_mat | E.ℱPlusPlus k] ω)) =ᵐ[P]
        P[bT | E.ℱPlusPlus k] := hc
    filter_upwards [hc', hB0] with ω h1 h2
    change P[bT | E.ℱPlusPlus k] ω = 0
    rw [← h1, h2, Pi.zero_apply, map_zero]
  have hcT_zero : P[cT | E.ℱPlusPlus k] =ᵐ[P] 0 := by
    have hc := (blockInsert ℓ).comp_condExp_comm (m := E.ℱPlusPlus k) hC_d.1
    have hC0 : P[cT_mat | E.ℱPlusPlus k] =ᵐ[P] 0 := hC_d.2
    have hc' : (fun ω ↦ blockInsert ℓ (P[cT_mat | E.ℱPlusPlus k] ω)) =ᵐ[P]
        P[cT | E.ℱPlusPlus k] := hc
    filter_upwards [hc', hC0] with ω h1 h2
    change P[cT | E.ℱPlusPlus k] ω = 0
    rw [← h1, h2, Pi.zero_apply, map_zero]
  have heq : (fun ω ↦ blockInsert ℓ (E.HCorrHat k ω ℓ -
      multilayerCorrHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω)
        (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω)) ℓ)) =
      ((dA - dB) - dC) + (fun ω ↦ ∑ t ∈ Finset.univ.erase ℓ, dT t ω) := by
    funext ω
    have hpt : E.HCorrHat k ω ℓ - multilayerCorrHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω)
          (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω)) ℓ =
        ((corrCoeffA (m ℓ) (r ℓ) • dT_mat ℓ ω - corrCoeffB (m ℓ) (r ℓ) • bT_mat ω) -
          corrCoeffC (m ℓ) (r ℓ) • cT_mat ω) + ∑ t ∈ Finset.univ.erase ℓ, dT_mat t ω := by
      ext i j
      simp only [dT_mat, bT_mat, cT_mat, ΔB, HCorrHat_def, multilayerCorrHVP_apply,
        diagCorrHVPBlock_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul, Finset.sum_sub_distrib]
      ring
    rw [hpt, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, map_sum]
    rfl
  have hA_i : Integrable dA P := (hT_int ℓ).smul (corrCoeffA (m ℓ) (r ℓ))
  have hB_i : Integrable dB P := hbT_int.smul (corrCoeffB (m ℓ) (r ℓ))
  have hC_i : Integrable dC P := hcT_int.smul (corrCoeffC (m ℓ) (r ℓ))
  have hD_i : Integrable (fun ω ↦ ∑ t ∈ Finset.univ.erase ℓ, dT t ω) P := by
    have hsum_int : ∀ s : Finset (Fin L), Integrable (fun ω ↦ ∑ t ∈ s, dT t ω) P := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω (MatrixBlockSpace m n) P
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hT_int a).add ih
    exact hsum_int (Finset.univ.erase ℓ)
  have hzA : P[dA | E.ℱPlusPlus k] =ᵐ[P] 0 := by
    filter_upwards [condExp_smul (corrCoeffA (m ℓ) (r ℓ)) (dT ℓ) (E.ℱPlusPlus k), hT_zero ℓ]
      with ω hs hz
    change P[(corrCoeffA (m ℓ) (r ℓ)) • dT ℓ | E.ℱPlusPlus k] ω = 0
    rw [hs, Pi.smul_apply, hz, Pi.zero_apply, smul_zero]
  have hzB : P[dB | E.ℱPlusPlus k] =ᵐ[P] 0 := by
    filter_upwards [condExp_smul (corrCoeffB (m ℓ) (r ℓ)) bT (E.ℱPlusPlus k), hbT_zero]
      with ω h1 h2
    change P[(corrCoeffB (m ℓ) (r ℓ)) • bT | E.ℱPlusPlus k] ω = 0
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  have hzC : P[dC | E.ℱPlusPlus k] =ᵐ[P] 0 := by
    filter_upwards [condExp_smul (corrCoeffC (m ℓ) (r ℓ)) cT (E.ℱPlusPlus k), hcT_zero]
      with ω h1 h2
    change P[(corrCoeffC (m ℓ) (r ℓ)) • cT | E.ℱPlusPlus k] ω = 0
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  have hzD : P[fun ω ↦ ∑ t ∈ Finset.univ.erase ℓ, dT t ω | E.ℱPlusPlus k] =ᵐ[P] 0 := by
    have hsum_eq : (fun ω ↦ ∑ t ∈ Finset.univ.erase ℓ, dT t ω) =
        ∑ t ∈ Finset.univ.erase ℓ, dT t := funext fun ω ↦ (Finset.sum_apply _ _ _).symm
    have hcD := condExp_finsetSum (s := Finset.univ.erase ℓ) (fun t _ ↦ hT_int t) (E.ℱPlusPlus k)
    have hD_all : ∀ᵐ ω ∂P, ∀ t : Fin L, P[dT t | E.ℱPlusPlus k] ω = 0 :=
      ae_all_iff.mpr hT_zero
    rw [hsum_eq]
    filter_upwards [hcD, hD_all] with ω hs hz
    rw [hs, Finset.sum_apply, Finset.sum_eq_zero fun t _ ↦ hz t]; rfl
  rw [heq]
  filter_upwards [condExp_add ((hA_i.sub hB_i).sub hC_i) hD_i (E.ℱPlusPlus k),
    condExp_sub (hA_i.sub hB_i) hC_i (E.ℱPlusPlus k),
    condExp_sub hA_i hB_i (E.ℱPlusPlus k), hzA, hzB, hzC, hzD]
    with ω ha hs1 hs2 sA sB sC sD
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at *
  rw [ha, hs1, hs2, sA, sB, sC, sD, sub_zero, sub_zero, add_zero]

theorem condExp_HCorrHat_given_FPlusPlus (k : ℕ) :
    P[E.HCorrHat k | E.ℱPlusPlus k] =ᵐ[P] fun ω ↦
      multilayerCorrHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω)
        (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω)) := by
  let err : Ω → MatrixBlockSpace m n := fun ω ↦ E.HCorrHat k ω -
    multilayerCorrHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω)
      (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))
  have hall : err = ∑ ℓ : Fin L, fun ω ↦ blockInsert ℓ (err ω ℓ) := by
    ext ω ℓ i j
    simp only [Finset.sum_apply]
    exact ((congrArg (fun M : MatrixBlockSpace m n ↦ M ℓ i j)
      (sum_blockInsert_apply (err ω))).trans rfl).symm
  have hdiff_int : Integrable err P :=
    ((E.HCorrHat_memLp k).sub (E.memLp_detHCorrHat k)).integrable one_le_two
  have hblk_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ err ω ℓ) P :=
    fun ℓ ↦ (blockExtract ℓ).integrable_comp hdiff_int
  have hterm_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ blockInsert ℓ (err ω ℓ)) P :=
    fun ℓ ↦ (blockInsert ℓ).integrable_comp (hblk_int ℓ)
  have hterm_zero : ∀ ℓ : Fin L, P[fun ω ↦ blockInsert ℓ (err ω ℓ) | E.ℱPlusPlus k] =ᵐ[P] 0 :=
    fun ℓ ↦ E.condExp_blockInsert_HCorrHat_sub_det_zero k ℓ
  have hdiff_zero : P[err | E.ℱPlusPlus k] =ᵐ[P] 0 := by
    rw [hall]
    have hsum := condExp_finsetSum (μ := P) (s := Finset.univ)
      (fun ℓ _ ↦ hterm_int ℓ) (E.ℱPlusPlus k)
    have hall_z : ∀ᵐ ω ∂P, ∀ ℓ : Fin L,
        P[fun ω' ↦ blockInsert ℓ (err ω' ℓ) | E.ℱPlusPlus k] ω = 0 := ae_all_iff.mpr hterm_zero
    filter_upwards [hsum, hall_z] with ω hs hz
    rw [hs, Finset.sum_apply, Finset.sum_eq_zero fun ℓ _ ↦ hz ℓ]; rfl
  have hO_measFPP : StronglyMeasurable[E.ℱPlusPlus k] (E.O_proj k) :=
    (Measurable.of_comap_le (le_sup_right.trans le_sup_left :
      MeasurableSpace.comap (E.O_proj k) inferInstance ≤ E.ℱPlusPlus k)).stronglyMeasurable
  have hdet_meas := (continuous_multilayerCorrHVP_detProjHess hr M).comp_stronglyMeasurable
      ((((E.x_meas k).mono (E.ℱ_le_ℱPlusPlus k)).prodMk
        (((E.ySeq_meas k).mono (E.ℱ_le_ℱPlusPlus k)).prodMk
          ((E.zSeq_meas k).mono (E.ℱ_le_ℱPlusPlus k)))).prodMk
        (hO_measFPP.prodMk (E.stronglyMeasurable_probe_FPlusPlus k)))
  have hsub := condExp_sub ((E.HCorrHat_memLp k).integrable one_le_two)
    ((E.memLp_detHCorrHat k).integrable one_le_two) (E.ℱPlusPlus k)
  have hc : P[fun ω' ↦ multilayerCorrHVP (E.P_proj k ω') (E.zSeq k ω') (E.detH k ω')
        (layerProbeU (E.probe k ω')) (layerProbeXi (E.probe k ω')) | E.ℱPlusPlus k] =
      fun ω ↦ multilayerCorrHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω)
        (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω)) :=
    condExp_of_stronglyMeasurable (E.ℱPlusPlus_le k) hdet_meas
      ((E.memLp_detHCorrHat k).integrable one_le_two)
  filter_upwards [hsub, hdiff_zero] with ω hs hz
  change P[err | E.ℱPlusPlus k] ω =
    P[E.HCorrHat k | E.ℱPlusPlus k] ω -
      P[fun ω' ↦ multilayerCorrHVP (E.P_proj k ω') (E.zSeq k ω') (E.detH k ω')
        (layerProbeU (E.probe k ω')) (layerProbeXi (E.probe k ω')) | E.ℱPlusPlus k] ω at hs
  rw [hc] at hs
  exact sub_eq_zero.mp (hs.symm.trans hz)

/-- Multilayer bias-corrected HVP conditional unbiasedness:
$\mathbb E[\widehat{\mathcal H[\boldsymbol Z]}^{k+1} \mid \mathcal F_k] =
\mathcal H(x^k, \boldsymbol Y^k)[\boldsymbol Z^k]$. -/
theorem condExp_HCorrHat_given_F (k : ℕ) :
    P[E.HCorrHat k | ℱ k] =ᵐ[P] fun ω ↦ M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω) := by
  have htw := (condExp_condExp_of_le (E.ℱ_le_ℱPlusPlus k) (E.ℱPlusPlus_le k)
    (μ := P) (f := E.HCorrHat k)).symm
  have hdown := condExp_congr_ae (E.condExp_HCorrHat_given_FPlusPlus k) (m := ℱ k)
  have hcont := continuous_multilayerCorrHVP_detProjHess hr M
  let φ : (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
      ((∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) × LayerBiProbe r n) →
      MatrixBlockSpace m n := fun q ↦
    multilayerCorrHVP (scaledHaarLayerProj hr q.2.1) q.1.2.2
      (detProjHess (scaledHaarLayerProj hr q.2.1) (M.hessGYY q.1.1 q.1.2.1))
      (layerProbeU q.2.2) (layerProbeXi q.2.2)
  have hind := condExp_comp_indep_eq_integral (ℱ.le k)
    (Y := fun ω ↦ (E.x k ω, E.ySeq k ω, E.zSeq k ω))
    (Z := fun ω ↦ (E.O_proj k ω, E.probe k ω))
    (φ := φ)
    ((E.x_meas k).prodMk ((E.ySeq_meas k).prodMk (E.zSeq_meas k)))
    ((E.O_meas k).prodMk (E.probe_meas k)) (E.indep_proj_prod_probe k)
    (E.map_proj_prod_probe k) hcont ((E.memLp_detHCorrHat k).integrable one_le_two)
  have hint_eq : (fun ω ↦ ∫ q, φ ((E.x k ω, E.ySeq k ω, E.zSeq k ω), q)
      ∂((haarLayerMeasure m).prod (layerBiProbeMeasure r n))) =
      fun ω ↦ M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω) := by
    funext ω
    have hcont_fix : Continuous fun q : (∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) ×
        LayerBiProbe r n ↦ φ ((E.x k ω, E.ySeq k ω, E.zSeq k ω), q) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    rw [integral_prod _ (integrable_of_continuous_on_compact hcont_fix)]
    exact integral_haar_rademacher_multilayerCorrHVP hr2 hr
      (M.hessGYY_selfAdjoint (E.x k ω) (E.ySeq k ω)) (E.zSeq k ω)
  exact htw.trans (hdown.trans (hind.trans (by rw [hint_eq])))

/-- Lemma 4(i): conditional unbiasedness $\mathbb E[\widehat{\boldsymbol S}^{k+1} \mid
\mathcal F_k] = \mathcal H(x^k, \boldsymbol Y^k)[\boldsymbol Z^k] -
\nabla_{\boldsymbol Y} f(x^k, \boldsymbol Y^k)$. -/
theorem condExp_SHat_given_F (k : ℕ) :
    P[E.SHat k | ℱ k] =ᵐ[P] fun ω ↦ M.fullSpaceDirZ (E.x k ω) (E.ySeq k ω) (E.zSeq k ω) := by
  have hF : E.ℱPlus k = brosFPlus ℱ E.O_proj k := rfl
  have hPU_mean : P[E.UTildeY k | E.ℱPlus k] =ᵐ[P]
      fun ω ↦ projCompress (E.P_proj k ω) (M.gradFY (E.x k ω) (E.ySeq k ω)) := by
    have h0 := E.UTildeY_mean k
    rw [← hF] at h0
    filter_upwards [h0] with ω hω
    simpa only [P_proj_def, M.gradY_projectedObj_f_zero] using hω
  have hPU_F := E.condExp_projLift_of_condExp_projCompress k (E.UTildeY_memLp k)
    (E.stronglyMeasurable_gradFY_F k) (E.memLp_gradFY k) hPU_mean
  have hPU_L2 := E.memLp_projLift_P_proj_of_memLp k (E.UTildeY_meas k) (E.UTildeY_memLp k)
  have heq : E.SHat k = E.HCorrHat k - fun ω ↦ projLift (E.P_proj k ω) (E.UTildeY k ω) := rfl
  rw [heq]
  filter_upwards [condExp_sub ((E.HCorrHat_memLp k).integrable one_le_two)
    (hPU_L2.integrable one_le_two) (ℱ k), E.condExp_HCorrHat_given_F k, hPU_F] with ω hsub hH hU
  simp only [Pi.sub_apply] at hsub; rw [hsub, hH, hU]; rfl

theorem condExp_SHat_sub_eq_zero (k : ℕ) :
    P[fun ω ↦ E.SHat k ω - M.fullSpaceDirZ (E.x k ω) (E.ySeq k ω) (E.zSeq k ω) | ℱ k] =ᵐ[P]
      0 := by
  have hD_meas := M.stronglyMeasurable_fullSpaceDirZ (E.x_meas k) (E.ySeq_meas k) (E.zSeq_meas k)
  have hD_int := (M.memLp_fullSpaceDirZ (E.x_memLp k) (E.ySeq_memLp k)
    (E.zSeq_memLp k)).integrable one_le_two
  have hsub := condExp_sub ((E.SHat_memLp k).integrable one_le_two) hD_int (ℱ k)
  have hc := condExp_of_stronglyMeasurable (ℱ.le k) hD_meas hD_int
  filter_upwards [hsub, E.condExp_SHat_given_F k] with ω hs hm
  change P[fun ω' ↦ E.SHat k ω' - M.fullSpaceDirZ (E.x k ω') (E.ySeq k ω') (E.zSeq k ω') | ℱ k] ω
    = 0
  rw [show (fun ω' ↦ E.SHat k ω' - M.fullSpaceDirZ (E.x k ω') (E.ySeq k ω') (E.zSeq k ω')) =
    E.SHat k - (fun ω' ↦ M.fullSpaceDirZ (E.x k ω') (E.ySeq k ω') (E.zSeq k ω')) from rfl,
    hs, Pi.sub_apply, hc, hm, sub_self]

end BrosExecution

end Papers.arxiv_2605_10288

end
