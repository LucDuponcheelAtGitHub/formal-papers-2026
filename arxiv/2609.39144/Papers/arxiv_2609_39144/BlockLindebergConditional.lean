module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39144.BlockLindebergSetup
public import Papers.arxiv_2609_39144.BlockLindebergWeights
public import Papers.arxiv_2609_39144.BlockLinearization
public import Papers.arxiv_2609_39144.GaussianSmoothingBounds
public import Papers.arxiv_2609_39144.Setup
public import Papers.arxiv_2609_39144.UniformErgodicity

import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Analysis.Matrix.NuclearNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Process.MarkovChain

/-!
# Conditional Markov Identities for the Lindeberg Argument (`arxiv-2609.39144`)

Conditional centering and second-moment Markov identities in Appendices D.4--D.5
(`main.tex` L952--1005) of Junghoon Seo, *Sharp Stationary Gaussian Approximation for
Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- `integral_fderiv_gaussianSmoothTarget_martingaleDiff_eq_zero`: `𝔼[Dψ(U_r)(B_r D_r)] = 0`.
- `integral_sndFDeriv_gaussianSmoothTarget_martingaleDiff_eq`:
  `𝔼[D²ψ(U_r)(B_r D_r, B_r D_r)] = 𝔼[tr(K_rᵀ 𝒞(Z_{r-1}))]`.
- `integral_trace_lindebergHessWeight_covCorrector_succ_eq`:
  `𝔼[tr(K_rᵀ W(Z_r))] = 𝔼[tr(K_rᵀ (PW)(Z_{r-1}))]`.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_39144

section ConditionalMarkov

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private lemma measurable_toEuclideanLin_local (M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin x :=
  (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin).measurable

private lemma norm_toEuclideanLin_le_local (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec M x

private lemma measurable_clm_apply {α E G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    {F : α → (E →L[ℝ] G)} {g : α → E} (hF : Measurable F) (hg : Measurable g) :
    Measurable fun a ↦ F a (g a) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hF.prodMk hg)

private lemma opNorm_transpose_eq (A : Matrix (Fin d) (Fin d) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

private def traceMulRightCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (Mᵀ * X).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl }

private lemma measurable_trace_transpose_mul {d : ℕ} {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun a ↦ ((A a)ᵀ * B a).trace := by
  have hsum : (fun a ↦ ((A a)ᵀ * B a).trace) =
      fun a ↦ ∑ i : Fin d, ∑ j : Fin d, A a j i * B a j i := by
    ext a
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hsum]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hA)).mul
    ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hB))

private lemma integrable_of_meas_bdd_b {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {g : α → E} (hg : Measurable g) {C : ℝ}
    (hb : ∀ a, ‖g a‖ ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall hb)

private def prefixExt {Z : Type*} (k : ℕ) (w : Fin (k + 1) → Z) (m : ℕ) : Z :=
  if hm : m < k + 1 then w ⟨m, hm⟩ else w 0

private lemma measurable_prefixExt (k : ℕ) :
    Measurable (prefixExt (Z := Z) k) :=
  measurable_pi_iff.mpr fun m ↦ by
    by_cases hm : m < k + 1 <;> simp [prefixExt, hm, measurable_pi_apply]

private lemma lindebergHybrid_prefixExt (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n k : ℕ) (ω : ℕ → Z)
    (ν : ℕ → EuclideanSpace ℝ (Fin d)) :
    lindebergHybrid f P ξ α n (k + 1) (prefixExt k fun i : Fin (k + 1) ↦ ω i.1) ν =
      lindebergHybrid f P ξ α n (k + 1) ω ν := by
  rw [lindebergHybrid_def, lindebergHybrid_def]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  have hm1 : i - 1 < k + 1 := by omega
  have hm2 : i < k + 1 := Nat.lt_succ_of_le hik
  simp only [martingaleDiff_apply, Nat.sub_add_cancel hi1, prefixExt, hm1, hm2, ↓reduceDIte]

private lemma integral_markov_prefix_compProd {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    (k : ℕ) {Φ : (Fin (k + 1) → Z) → Z → E'}
    (hΦ_meas : Measurable (fun p : (Fin (k + 1) → Z) × Z ↦ Φ p.1 p.2))
    (hΦ_int : Integrable (fun p : (Fin (k + 1) → Z) × Z ↦ Φ p.1 p.2)
      ((TauCeti.Probability.markovChainLaw π P).map
        (fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))))) :
    ∫ ω : ℕ → Z, Φ (fun i : Fin (k + 1) ↦ ω i.1) (ω (k + 1))
        ∂(TauCeti.Probability.markovChainLaw π P) =
      ∫ ω : ℕ → Z, (∫ z' : Z, Φ (fun i : Fin (k + 1) ↦ ω i.1) z' ∂P (ω k))
        ∂(TauCeti.Probability.markovChainLaw π P) := by
  let μZ := TauCeti.Probability.markovChainLaw π P
  let pref : (ℕ → Z) → (Fin (k + 1) → Z) := fun ω i ↦ ω i.1
  let step : (ℕ → Z) → (Fin (k + 1) → Z) × Z := fun ω ↦ (pref ω, ω (k + 1))
  have hpref : Measurable pref := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hstep : Measurable step := hpref.prodMk (measurable_pi_apply (k + 1))
  have hcomp := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd π P k
  have hΦ_cp : Integrable (fun p : (Fin (k + 1) → Z) × Z ↦ Φ p.1 p.2)
      ((μZ.map pref) ⊗ₘ P.comap (fun w : Fin (k + 1) → Z ↦ w (Fin.last k))
        (measurable_pi_apply (Fin.last k))) := by rwa [← hcomp]
  have hinner_meas : Measurable (fun w : Fin (k + 1) → Z ↦
      ∫ z' : Z, Φ w z' ∂P (w (Fin.last k))) := by
    have hsm : StronglyMeasurable (fun p : (Fin (k + 1) → Z) × Z ↦ Φ p.1 p.2) :=
      hΦ_meas.stronglyMeasurable
    simpa [Kernel.comap_apply] using (hsm.integral_kernel_prod_right' (κ := P.comap
      (fun w : Fin (k + 1) → Z ↦ w (Fin.last k)) (measurable_pi_apply (Fin.last k)))).measurable
  calc ∫ ω : ℕ → Z, Φ (pref ω) (ω (k + 1)) ∂μZ
      = ∫ p : (Fin (k + 1) → Z) × Z, Φ p.1 p.2 ∂(μZ.map step) :=
        (integral_map hstep.aemeasurable hΦ_meas.stronglyMeasurable.aestronglyMeasurable).symm
    _ = ∫ p : (Fin (k + 1) → Z) × Z, Φ p.1 p.2
          ∂((μZ.map pref) ⊗ₘ P.comap (fun w : Fin (k + 1) → Z ↦ w (Fin.last k))
            (measurable_pi_apply (Fin.last k))) := by rw [hcomp]
    _ = ∫ w : Fin (k + 1) → Z, (∫ z' : Z, Φ w z' ∂P (w (Fin.last k))) ∂(μZ.map pref) := by
        rw [MeasureTheory.Measure.integral_compProd hΦ_cp]; simp [Kernel.comap_apply]
    _ = ∫ ω : ℕ → Z, (∫ z' : Z, Φ (pref ω) z' ∂P (ω k)) ∂μZ := by
        rw [integral_map hpref.aemeasurable hinner_meas.stronglyMeasurable.aestronglyMeasurable]
        simp only [pref, Fin.val_last]

/-- Conditional centering cancels first-order martingale terms: `𝔼[Dψ(U_r)(B_r D_r)] = 0`. -/
theorem integral_fderiv_gaussianSmoothTarget_martingaleDiff_eq_zero
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) {n r : ℕ} (hr : 1 ≤ r) :
    ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (gaussianSmoothTarget S h) (lindebergHybrid f P ξ α n r q.1 q.2)
          ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1)))
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) = 0 := by
  let μZ := TauCeti.Probability.markovChainLaw π P
  let μN := lindebergGaussLaw P π ξ
  let ψ := gaussianSmoothTarget S h
  let k := r - 1
  have hkr : k + 1 = r := Nat.sub_add_cancel hr
  have hψ_lip : LipschitzWith 1 ψ := lipschitzWith_gaussianSmoothTarget S hh
  have hψ_c2 : ContDiff ℝ 2 ψ := contDiff_gaussianSmoothTarget hS hh
  have hm_deriv : Measurable (fderiv ℝ ψ) := (hψ_c2.continuous_fderiv (by norm_num)).measurable
  let C_bnd : ℝ := Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ)
  have hF_meas : Measurable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      fderiv ℝ ψ (lindebergHybrid f P ξ α n r q.1 q.2)
        ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k))) :=
    measurable_clm_apply (hm_deriv.comp (measurable_lindebergHybrid f hnoise α n r))
      ((measurable_toEuclideanLin_local _).comp
        ((measurable_martingaleDiff hnoise k).comp measurable_fst))
  have hF_bound (q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d))) :
      ‖fderiv ℝ ψ (lindebergHybrid f P ξ α n r q.1 q.2)
        ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k))‖ ≤ C_bnd := by
    rw [Real.norm_eq_abs]
    have hD : ‖fderiv ℝ ψ (lindebergHybrid f P ξ α n r q.1 q.2)‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ hψ_lip
    calc |fderiv ℝ ψ _ _| ≤ ‖fderiv ℝ ψ (lindebergHybrid f P ξ α n r q.1 q.2)‖ *
            ‖(blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k)‖ :=
          (fderiv ℝ ψ _).le_opNorm _
      _ ≤ 1 * (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ)) :=
          mul_le_mul hD ((norm_toEuclideanLin_le_local _ _).trans
            (mul_le_mul (norm_blockWeight_le hf hα0 hαL n r) (norm_martingaleDiff_le hnoise q.1 k)
              (norm_nonneg _) (Real.sqrt_nonneg α))) (norm_nonneg _) zero_le_one
      _ = C_bnd := one_mul _
  have hF_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      fderiv ℝ ψ (lindebergHybrid f P ξ α n r q.1 q.2)
        ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k))) (μZ.prod μN) :=
    integrable_of_meas_bdd_b hF_meas hF_bound
  rw [MeasureTheory.integral_prod_symm _ hF_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ν ↦ ?_)
  dsimp only
  have hV_meas := measurable_noiseCorrector hnoise
  have hPV_meas : Measurable fun z : Z ↦
      (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d)) :=
    hV_meas.stronglyMeasurable.integral_kernel.measurable
  let Φ : (Fin (k + 1) → Z) → Z → ℝ := fun w z' ↦
    fderiv ℝ ψ (lindebergHybrid f P ξ α n (k + 1) (prefixExt k w) ν)
      ((blockWeight f α n r).toEuclideanLin
        (noiseCorrector P ξ z' - ∫ u, noiseCorrector P ξ u ∂P (w (Fin.last k))))
  have hΦ_meas : Measurable (fun p : (Fin (k + 1) → Z) × Z ↦ Φ p.1 p.2) := by
    have hU : Measurable fun w : Fin (k + 1) → Z ↦
        lindebergHybrid f P ξ α n (k + 1) (prefixExt k w) ν :=
      (measurable_lindebergHybrid f hnoise α n (k + 1)).comp
        ((measurable_prefixExt k).prodMk measurable_const)
    exact measurable_clm_apply (hm_deriv.comp (hU.comp measurable_fst))
      ((measurable_toEuclideanLin_local _).comp
        ((hV_meas.comp measurable_snd).sub
          (hPV_meas.comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst))))
  have hΦ_bdd (p : (Fin (k + 1) → Z) × Z) : ‖Φ p.1 p.2‖ ≤ C_bnd := by
    rw [Real.norm_eq_abs]
    have hD : ‖fderiv ℝ ψ (lindebergHybrid f P ξ α n (k + 1) (prefixExt k p.1) ν)‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ hψ_lip
    have hdiff : ‖noiseCorrector P ξ p.2 -
        ∫ u, noiseCorrector P ξ u ∂P (p.1 (Fin.last k))‖ ≤ 2 * noiseCorrectorBound b C_Z ρ :=
      (norm_sub_le _ _).trans (by
        have h1 := norm_noiseCorrector_le hnoise p.2
        have h2 : ‖∫ u, noiseCorrector P ξ u ∂P (p.1 (Fin.last k))‖ ≤
            noiseCorrectorBound b C_Z ρ :=
          (norm_integral_le_of_norm_le_const (Eventually.of_forall
            (norm_noiseCorrector_le hnoise))).trans_eq (by simp)
        linarith)
    calc |Φ p.1 p.2|
        = ‖fderiv ℝ ψ (lindebergHybrid f P ξ α n (k + 1) (prefixExt k p.1) ν)
            ((blockWeight f α n r).toEuclideanLin
              (noiseCorrector P ξ p.2 - ∫ u, noiseCorrector P ξ u ∂P (p.1 (Fin.last k))))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ ψ (lindebergHybrid f P ξ α n (k + 1) (prefixExt k p.1) ν)‖ *
            ‖(blockWeight f α n r).toEuclideanLin
              (noiseCorrector P ξ p.2 - ∫ u, noiseCorrector P ξ u ∂P (p.1 (Fin.last k)))‖ :=
          (fderiv ℝ ψ _).le_opNorm _
      _ ≤ 1 * (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ)) :=
          mul_le_mul hD ((norm_toEuclideanLin_le_local _ _).trans (mul_le_mul
            (norm_blockWeight_le hf hα0 hαL n r) hdiff (norm_nonneg _) (Real.sqrt_nonneg α)))
            (norm_nonneg _) zero_le_one
      _ = C_bnd := one_mul _
  have hΦ_int : Integrable (fun p : (Fin (k + 1) → Z) × Z ↦ Φ p.1 p.2)
      (μZ.map fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))) :=
    integrable_of_meas_bdd_b hΦ_meas hΦ_bdd
  have hrew : (fun ω : ℕ → Z ↦ fderiv ℝ ψ (lindebergHybrid f P ξ α n r ω ν)
        ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ ω k))) =
      fun ω ↦ Φ (fun i : Fin (k + 1) ↦ ω i.1) (ω (k + 1)) := by
    ext ω
    dsimp only [Φ]
    rw [← hkr, lindebergHybrid_prefixExt f P ξ α n k ω ν, martingaleDiff_apply]
    rfl
  rw [hrew, integral_markov_prefix_compProd k hΦ_meas hΦ_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  let L_ω : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (fderiv ℝ ψ (lindebergHybrid f P ξ α n (k + 1) (prefixExt k fun i ↦ ω i.1) ν)).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockWeight f α n r))
  have hV_int : Integrable (noiseCorrector P ξ) (P (ω k)) :=
    integrable_of_meas_bdd_b hV_meas (norm_noiseCorrector_le hnoise)
  have hdiff_int : Integrable (fun z' : Z ↦
      noiseCorrector P ξ z' - ∫ u, noiseCorrector P ξ u ∂P (ω k)) (P (ω k)) :=
    hV_int.sub (integrable_const _)
  have hm_eq : (fun z' : Z ↦ Φ (fun i : Fin (k + 1) ↦ ω i.1) z') =
      fun z' ↦ L_ω (noiseCorrector P ξ z' - ∫ u, noiseCorrector P ξ u ∂P (ω k)) := rfl
  rw [hm_eq, L_ω.integral_comp_comm hdiff_int,
    integral_sub hV_int (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_self, map_zero, Pi.zero_apply]

/-- Conditional covariance identity for second-order martingale increments:
`𝔼[D²ψ(U_r)(B_r D_r, B_r D_r)] = 𝔼[tr(K_rᵀ 𝒞(Z_{r-1}))]`. -/
theorem integral_sndFDeriv_gaussianSmoothTarget_martingaleDiff_eq
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hS : S.PosDef) (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h) {n r : ℕ} (hr : 1 ≤ r) :
    ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r q.1 q.2)
          ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1)))
          ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1)))
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) =
      ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          condCovMatrix P ξ (q.1 (r - 1))).trace
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  let μZ := TauCeti.Probability.markovChainLaw π P
  let μN := lindebergGaussLaw P π ξ
  let ψ := gaussianSmoothTarget S h
  let k := r - 1
  have hkr : k + 1 = r := Nat.sub_add_cancel hr
  have ha2 : 0 ≤ gaussianSmoothBoundTwo c := gaussianSmoothBoundTwo_nonneg hc.le
  have hv0 : 0 ≤ noiseCorrectorBound b C_Z ρ := noiseCorrectorBound_nonneg hnoise
  have hψ_c2 : ContDiff ℝ 2 ψ := contDiff_gaussianSmoothTarget hS hh
  have hm_deriv2 : Measurable (fderiv ℝ (fderiv ℝ ψ)) :=
    ((hψ_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).measurable
  let C_bnd : ℝ := gaussianSmoothBoundTwo c * α * (2 * noiseCorrectorBound b C_Z ρ) ^ 2
  have hF_meas : Measurable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      fderiv ℝ (fderiv ℝ ψ) (lindebergHybrid f P ξ α n r q.1 q.2)
        ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k))
        ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k))) :=
    measurable_clm_apply
      (measurable_clm_apply (hm_deriv2.comp (measurable_lindebergHybrid f hnoise α n r))
        ((measurable_toEuclideanLin_local _).comp
          ((measurable_martingaleDiff hnoise k).comp measurable_fst)))
      ((measurable_toEuclideanLin_local _).comp
        ((measurable_martingaleDiff hnoise k).comp measurable_fst))
  have hK_meas := (measurable_lindebergHessWeight f α hS hh n r).comp
    (measurable_lindebergHybrid f hnoise α n r)
  have hG_meas : Measurable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
        condCovMatrix P ξ (q.1 k)).trace) :=
    measurable_trace_transpose_mul hK_meas
      ((measurable_condCovMatrix hnoise).comp ((measurable_pi_apply k).comp measurable_fst))
  have hF_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      fderiv ℝ (fderiv ℝ ψ) (lindebergHybrid f P ξ α n r q.1 q.2)
        ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k))
        ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k))) (μZ.prod μN) := by
    refine integrable_of_meas_bdd_b hF_meas (C := C_bnd) fun q ↦ ?_
    rw [Real.norm_eq_abs]
    have hD2 := norm_fderiv_fderiv_gaussianSmoothTarget_le hc hS hlo hh
      (lindebergHybrid f P ξ α n r q.1 q.2)
    have hBD : ‖(blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k)‖ ≤
        Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ) :=
      (norm_toEuclideanLin_le_local _ _).trans
        (mul_le_mul (norm_blockWeight_le hf hα0 hαL n r)
          (norm_martingaleDiff_le hnoise q.1 k) (norm_nonneg _) (Real.sqrt_nonneg α))
    calc |fderiv ℝ (fderiv ℝ ψ) _ _ _| ≤ ‖fderiv ℝ (fderiv ℝ ψ) _ _‖ *
            ‖(blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k)‖ :=
          (fderiv ℝ (fderiv ℝ ψ) _ _).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) (lindebergHybrid f P ξ α n r q.1 q.2)‖ *
              ‖(blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k)‖) *
            ‖(blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 k)‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ ψ) _).le_opNorm _) (norm_nonneg _)
      _ ≤ (gaussianSmoothBoundTwo c * (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ))) *
            (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ)) :=
          mul_le_mul (mul_le_mul hD2 hBD (norm_nonneg _) ha2) hBD (norm_nonneg _) (by positivity)
      _ = gaussianSmoothBoundTwo c * (Real.sqrt α * Real.sqrt α) *
            (2 * noiseCorrectorBound b C_Z ρ) ^ 2 := by ring
      _ = C_bnd := by rw [Real.mul_self_sqrt hα0]
  have hG_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
        condCovMatrix P ξ (q.1 k)).trace) (μZ.prod μN) := by
    refine integrable_of_meas_bdd_b hG_meas
      (C := gaussianSmoothBoundTwo c * α * (4 * noiseCorrectorBound b C_Z ρ ^ 2)) fun q ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _).trans
      (mul_le_mul (opNorm_lindebergHessWeight_le hf hα0 hαL hc hS hlo hh n r _)
        (nuclearNorm_condCovMatrix_le hnoise (q.1 k)) (Matrix.nuclearNorm_nonneg _)
        (mul_nonneg ha2 hα0))
  rw [MeasureTheory.integral_prod_symm _ hF_int, MeasureTheory.integral_prod_symm _ hG_int]
  refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
  dsimp only
  have hV_meas := measurable_noiseCorrector hnoise
  have hPV_meas : Measurable fun z : Z ↦
      (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d)) :=
    hV_meas.stronglyMeasurable.integral_kernel.measurable
  let Φ : (Fin (k + 1) → Z) → Z → ℝ := fun w z' ↦
    fderiv ℝ (fderiv ℝ ψ) (lindebergHybrid f P ξ α n (k + 1) (prefixExt k w) ν)
      ((blockWeight f α n r).toEuclideanLin
        (noiseCorrector P ξ z' - ∫ u, noiseCorrector P ξ u ∂P (w (Fin.last k))))
      ((blockWeight f α n r).toEuclideanLin
        (noiseCorrector P ξ z' - ∫ u, noiseCorrector P ξ u ∂P (w (Fin.last k))))
  have hΦ_meas : Measurable (fun p : (Fin (k + 1) → Z) × Z ↦ Φ p.1 p.2) := by
    have hU : Measurable fun w : Fin (k + 1) → Z ↦
        lindebergHybrid f P ξ α n (k + 1) (prefixExt k w) ν :=
      (measurable_lindebergHybrid f hnoise α n (k + 1)).comp
        ((measurable_prefixExt k).prodMk measurable_const)
    have hD : Measurable fun p : (Fin (k + 1) → Z) × Z ↦
        (blockWeight f α n r).toEuclideanLin
          (noiseCorrector P ξ p.2 - ∫ u, noiseCorrector P ξ u ∂P (p.1 (Fin.last k))) :=
      (measurable_toEuclideanLin_local _).comp ((hV_meas.comp measurable_snd).sub
        (hPV_meas.comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst)))
    exact measurable_clm_apply (measurable_clm_apply (hm_deriv2.comp (hU.comp measurable_fst)) hD)
      hD
  have hΦ_int : Integrable (fun p : (Fin (k + 1) → Z) × Z ↦ Φ p.1 p.2)
      (μZ.map fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))) := by
    refine integrable_of_meas_bdd_b hΦ_meas (C := C_bnd) fun p ↦ ?_
    rw [Real.norm_eq_abs]
    have hD2 := norm_fderiv_fderiv_gaussianSmoothTarget_le hc hS hlo hh
      (lindebergHybrid f P ξ α n (k + 1) (prefixExt k p.1) ν)
    have hdiff : ‖noiseCorrector P ξ p.2 -
        ∫ u, noiseCorrector P ξ u ∂P (p.1 (Fin.last k))‖ ≤ 2 * noiseCorrectorBound b C_Z ρ :=
      (norm_sub_le _ _).trans (by
        have h1 := norm_noiseCorrector_le hnoise p.2
        have h2 : ‖∫ u, noiseCorrector P ξ u ∂P (p.1 (Fin.last k))‖ ≤
            noiseCorrectorBound b C_Z ρ :=
          (norm_integral_le_of_norm_le_const (Eventually.of_forall
            (norm_noiseCorrector_le hnoise))).trans_eq (by simp)
        linarith)
    have hBD : ‖(blockWeight f α n r).toEuclideanLin
        (noiseCorrector P ξ p.2 - ∫ u, noiseCorrector P ξ u ∂P (p.1 (Fin.last k)))‖ ≤
        Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ) :=
      (norm_toEuclideanLin_le_local _ _).trans
        (mul_le_mul (norm_blockWeight_le hf hα0 hαL n r) hdiff
          (norm_nonneg _) (Real.sqrt_nonneg α))
    calc |Φ p.1 p.2|
        = ‖fderiv ℝ (fderiv ℝ ψ) (lindebergHybrid f P ξ α n (k + 1) (prefixExt k p.1) ν)
            ((blockWeight f α n r).toEuclideanLin
              (noiseCorrector P ξ p.2 - ∫ u, noiseCorrector P ξ u ∂P (p.1 (Fin.last k))))
            ((blockWeight f α n r).toEuclideanLin
              (noiseCorrector P ξ p.2 - ∫ u, noiseCorrector P ξ u ∂P (p.1 (Fin.last k))))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ ψ) _ _‖ *
            ‖(blockWeight f α n r).toEuclideanLin _‖ := (fderiv ℝ (fderiv ℝ ψ) _ _).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) _‖ * ‖(blockWeight f α n r).toEuclideanLin _‖) *
            ‖(blockWeight f α n r).toEuclideanLin _‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ ψ) _).le_opNorm _) (norm_nonneg _)
      _ ≤ (gaussianSmoothBoundTwo c * (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ))) *
            (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ)) :=
          mul_le_mul (mul_le_mul hD2 hBD (norm_nonneg _) ha2) hBD
            (norm_nonneg _) (by positivity)
      _ = C_bnd := by
          calc _ = gaussianSmoothBoundTwo c * (Real.sqrt α * Real.sqrt α) *
                (2 * noiseCorrectorBound b C_Z ρ) ^ 2 := by ring
            _ = C_bnd := by rw [Real.mul_self_sqrt hα0]
  have hrew : (fun ω : ℕ → Z ↦ fderiv ℝ (fderiv ℝ ψ) (lindebergHybrid f P ξ α n r ω ν)
        ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ ω k))
        ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ ω k))) =
      fun ω ↦ Φ (fun i : Fin (k + 1) ↦ ω i.1) (ω (k + 1)) := by
    ext ω; dsimp only [Φ]
    rw [← hkr, lindebergHybrid_prefixExt f P ξ α n k ω ν, martingaleDiff_apply]; rfl
  rw [hrew, integral_markov_prefix_compProd k hΦ_meas hΦ_int]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  let Kω := lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r ω ν)
  have hKω : lindebergHessWeight f α S h n r
      (lindebergHybrid f P ξ α n (k + 1) (prefixExt k fun i : Fin (k + 1) ↦ ω i.1) ν) = Kω := by
    dsimp only [Kω]; rw [← hkr, lindebergHybrid_prefixExt f P ξ α n k ω ν]
  let mω : EuclideanSpace ℝ (Fin d) := ∫ u, noiseCorrector P ξ u ∂P (ω k)
  have hdiff_m : Measurable fun z' : Z ↦ noiseCorrector P ξ z' - mω :=
    hV_meas.sub measurable_const
  have hdiff_b : ∀ z' : Z, ‖noiseCorrector P ξ z' - mω‖ ≤ 2 * noiseCorrectorBound b C_Z ρ :=
    fun z' ↦ (norm_sub_le _ _).trans (by
      have h1 := norm_noiseCorrector_le hnoise z'
      have h2 : ‖mω‖ ≤ noiseCorrectorBound b C_Z ρ :=
        (norm_integral_le_of_norm_le_const (Eventually.of_forall
          (norm_noiseCorrector_le hnoise))).trans_eq (by simp)
      linarith)
  have hmat_meas : Measurable fun z' : Z ↦
      Matrix.vecMulVec (noiseCorrector P ξ z' - mω) (noiseCorrector P ξ z' - mω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hdiff_m).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hdiff_m)
  have hmat_int : Integrable (fun z' : Z ↦
      Matrix.vecMulVec (noiseCorrector P ξ z' - mω) (noiseCorrector P ξ z' - mω)) (P (ω k)) :=
    integrable_of_meas_bdd_b hmat_meas
      (C := (2 * noiseCorrectorBound b C_Z ρ) * (2 * noiseCorrectorBound b C_Z ρ)) fun z' ↦
      (Matrix.l2_opNorm_le_nuclearNorm _).trans <| by
        rw [Matrix.nuclearNorm_vecMulVec]
        exact mul_le_mul (hdiff_b z') (hdiff_b z') (norm_nonneg _) (by positivity)
  have hpt : (fun z' : Z ↦ Φ (fun i : Fin (k + 1) ↦ ω i.1) z') =
      fun z' ↦ traceMulRightCLM Kω
        (Matrix.vecMulVec (noiseCorrector P ξ z' - mω) (noiseCorrector P ξ z' - mω)) := by
    ext z'; dsimp only [Φ]
    rw [sndFDeriv_gaussianSmoothTarget_toEuclideanLin f α n r _ _, hKω,
      inner_toEuclideanLin_eq_trace_vecMulVec]
    rfl
  have hmat_int' : Integrable (fun z' : Z ↦
      Matrix.vecMulVec ((noiseCorrector P ξ z').ofLp - mω.ofLp)
        ((noiseCorrector P ξ z').ofLp - mω.ofLp)) (P (ω k)) := hmat_int
  have hmat_eq : (∫ z', Matrix.vecMulVec ((noiseCorrector P ξ z').ofLp - mω.ofLp)
      ((noiseCorrector P ξ z').ofLp - mω.ofLp) ∂P (ω k)) = condCovMatrix P ξ (ω k) :=
    (condCovMatrix_eq_integral_sub hnoise (ω k)).symm
  rw [hpt, (traceMulRightCLM Kω).integral_comp_comm hmat_int', hmat_eq]
  rfl

/-- Conditional Markov shift for the covariance Poisson corrector:
`𝔼[tr(K_rᵀ W(Z_r))] = 𝔼[tr(K_rᵀ (PW)(Z_{r-1}))]`. -/
theorem integral_trace_lindebergHessWeight_covCorrector_succ_eq
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) {n r : ℕ} (hr : 1 ≤ r) :
    ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          covCorrector P π ξ (q.1 r)).trace
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) =
      ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          ∫ u, covCorrector P π ξ u ∂P (q.1 (r - 1))).trace
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  let μZ := TauCeti.Probability.markovChainLaw π P
  let μN := lindebergGaussLaw P π ξ
  let k := r - 1
  have hkr : k + 1 = r := Nat.sub_add_cancel hr
  have ha2 : 0 ≤ gaussianSmoothBoundTwo c := gaussianSmoothBoundTwo_nonneg hc.le
  have hW_meas := measurable_covCorrector hnoise
  have hW_bdd : ∀ z, Matrix.nuclearNorm (covCorrector P π ξ z) ≤
      16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2 / (1 - ρ) := nuclearNorm_covCorrector_le hnoise
  have hW_op (z : Z) : ‖covCorrector P π ξ z‖ ≤
      16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2 / (1 - ρ) :=
    (Matrix.l2_opNorm_le_nuclearNorm _).trans (hW_bdd z)
  have hPW_meas : Measurable fun z : Z ↦ ∫ u, covCorrector P π ξ u ∂P z :=
    hW_meas.stronglyMeasurable.integral_kernel.measurable
  have hPW_op (z : Z) : ‖∫ u, covCorrector P π ξ u ∂P z‖ ≤
      16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2 / (1 - ρ) :=
    (norm_integral_le_of_norm_le_const (Eventually.of_forall hW_op)).trans_eq (by simp)
  have hCZ0 : 0 ≤ C_Z := C_Z_nonneg hnoise
  have hv0 : 0 ≤ noiseCorrectorBound b C_Z ρ := noiseCorrectorBound_nonneg hnoise
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hnoise.hρ.2
  let wB : ℝ := 16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2 / (1 - ρ)
  have hwB0 : 0 ≤ wB := by dsimp only [wB]; positivity
  have hK_meas := (measurable_lindebergHessWeight f α hS hh n r).comp
    (measurable_lindebergHybrid f hnoise α n r)
  have hL_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
        covCorrector P π ξ (q.1 r)).trace) (μZ.prod μN) := by
    refine integrable_of_meas_bdd_b (measurable_trace_transpose_mul hK_meas
      (hW_meas.comp ((measurable_pi_apply r).comp measurable_fst)))
      (C := gaussianSmoothBoundTwo c * α * wB) fun q ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _).trans
      (mul_le_mul (opNorm_lindebergHessWeight_le hf hα0 hαL hc hS hlo hh n r _)
        (hW_bdd (q.1 r)) (Matrix.nuclearNorm_nonneg _) (mul_nonneg ha2 hα0))
  have hR_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
        ∫ u, covCorrector P π ξ u ∂P (q.1 k)).trace) (μZ.prod μN) := by
    refine integrable_of_meas_bdd_b (measurable_trace_transpose_mul hK_meas
      (hPW_meas.comp ((measurable_pi_apply k).comp measurable_fst)))
      (C := (d : ℝ) * (gaussianSmoothBoundTwo c * α * wB)) fun q ↦ ?_
    have hK_tr : ‖(lindebergHessWeight f α S h n r
        (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ‖ ≤ gaussianSmoothBoundTwo c * α :=
      (opNorm_transpose_eq _).trans_le
        (opNorm_lindebergHessWeight_le hf hα0 hαL hc hS hlo hh n r _)
    have hprod_le : ‖(lindebergHessWeight f α S h n r
          (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
        ∫ u, covCorrector P π ξ u ∂P (q.1 k)‖ ≤ gaussianSmoothBoundTwo c * α * wB :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hK_tr (hPW_op (q.1 k)) (norm_nonneg _) (mul_nonneg ha2 hα0))
    calc ‖((lindebergHessWeight f α S h n r
            (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          ∫ u, covCorrector P π ξ u ∂P (q.1 k)).trace‖
        ≤ (Fintype.card (Fin d) : ℝ) *
            ‖(lindebergHessWeight f α S h n r
              (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
            ∫ u, covCorrector P π ξ u ∂P (q.1 k)‖ :=
          Matrix.norm_trace_le_card_mul_l2_opNorm _
      _ ≤ (d : ℝ) * (gaussianSmoothBoundTwo c * α * wB) := by
          rw [Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg d)
  rw [MeasureTheory.integral_prod_symm _ hL_int, MeasureTheory.integral_prod_symm _ hR_int]
  refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
  dsimp only
  let Φ : (Fin (k + 1) → Z) → Z → ℝ := fun w z' ↦
    ((lindebergHessWeight f α S h n r
        (lindebergHybrid f P ξ α n (k + 1) (prefixExt k w) ν))ᵀ *
      covCorrector P π ξ z').trace
  have hU_w : Measurable fun w : Fin (k + 1) → Z ↦
      lindebergHybrid f P ξ α n (k + 1) (prefixExt k w) ν :=
    (measurable_lindebergHybrid f hnoise α n (k + 1)).comp
      ((measurable_prefixExt k).prodMk measurable_const)
  have hKw_meas : Measurable fun w : Fin (k + 1) → Z ↦
      lindebergHessWeight f α S h n r
        (lindebergHybrid f P ξ α n (k + 1) (prefixExt k w) ν) :=
    (measurable_lindebergHessWeight f α hS hh n r).comp hU_w
  have hΦ_meas : Measurable (fun p : (Fin (k + 1) → Z) × Z ↦ Φ p.1 p.2) :=
    measurable_trace_transpose_mul (hKw_meas.comp measurable_fst) (hW_meas.comp measurable_snd)
  have hΦ_int : Integrable (fun p : (Fin (k + 1) → Z) × Z ↦ Φ p.1 p.2)
      (μZ.map fun ω ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))) := by
    refine integrable_of_meas_bdd_b hΦ_meas
      (C := gaussianSmoothBoundTwo c * α * wB) fun p ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _).trans
      (mul_le_mul (opNorm_lindebergHessWeight_le hf hα0 hαL hc hS hlo hh n r _)
        (hW_bdd p.2) (Matrix.nuclearNorm_nonneg _) (mul_nonneg ha2 hα0))
  have hrew : (fun ω : ℕ → Z ↦
      ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r ω ν))ᵀ *
        covCorrector P π ξ (ω r)).trace) =
      fun ω ↦ Φ (fun i : Fin (k + 1) ↦ ω i.1) (ω (k + 1)) := by
    ext ω; dsimp only [Φ]
    rw [← hkr, lindebergHybrid_prefixExt f P ξ α n k ω ν]
  rw [hrew, integral_markov_prefix_compProd k hΦ_meas hΦ_int]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  let Kω := lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r ω ν)
  have hKω : lindebergHessWeight f α S h n r
      (lindebergHybrid f P ξ α n (k + 1) (prefixExt k fun i : Fin (k + 1) ↦ ω i.1) ν) = Kω := by
    dsimp only [Kω]; rw [← hkr, lindebergHybrid_prefixExt f P ξ α n k ω ν]
  have hW_int : Integrable (covCorrector P π ξ) (P (ω k)) :=
    integrable_of_meas_bdd_b hW_meas hW_op
  have hpt : (fun z' : Z ↦ Φ (fun i : Fin (k + 1) ↦ ω i.1) z') =
      fun z' ↦ traceMulRightCLM Kω (covCorrector P π ξ z') := by
    ext z'; dsimp only [Φ]; rw [hKω]; rfl
  rw [hpt, (traceMulRightCLM Kω).integral_comp_comm hW_int]
  rfl

end ConditionalMarkov

end Papers.arxiv_2609_39144
