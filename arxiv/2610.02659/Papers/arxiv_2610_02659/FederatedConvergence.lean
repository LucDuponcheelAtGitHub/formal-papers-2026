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
public import Papers.arxiv_2610_02659.SingleLayerGradient
public import Papers.arxiv_2610_02659.StochasticOptimization
public import Papers.arxiv_2610_02659.SingleLayerSmoothness
public import Papers.arxiv_2610_02659.FederatedEngine

/-!
# Architecture-Aware FedAvg and FedProx Convergence for Single-Layer Selective SSMs

Full-participation nonconvex stationarity guarantees for federated optimization of single-layer
selective state space models under FedAvg and FedProx, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_02659.fedProxEffectiveRadius`: effective proximal drift radius
  `R_μ = min(R, (G / μ) (1 - (1 - η μ)^E))` and geometric-sum equivalence.
- `Papers.arxiv_2610_02659.fedProxReducedEnv`: reduced parameter-block envelope
  `M_X^μ = M_X - R + R_μ` and block-norm bounds on `𝓝_{R_μ}(W^r)`.
- `Papers.arxiv_2610_02659.ssmProxSmoothConst`: proximal-augmented smoothness constant
  `L_{prox,R_μ} = L_{SSM,R_μ} + μ`.
- `Papers.arxiv_2610_02659.ae_trajectoryMeasure_mem`: almost-sure admissibility of all sampled
  mini-batch sequences across rounds, local steps, and clients under `trajectoryMeasure`.
- `Papers.arxiv_2610_02659.fedavg_ssm_convergence`: architecture-aware FedAvg stationarity bound
  for single-layer selective SSMs.
- `Papers.arxiv_2610_02659.fedprox_ssm_trajectory_contraction`,
  `Papers.arxiv_2610_02659.fedprox_ssm_convergence`: almost-sure proximal iterate contraction,
  reduced-neighborhood containment, and architecture-aware FedProx stationarity bound for
  single-layer selective SSMs.

## Source correspondence

Formalizes `arXiv:2610.02659v2`, `appendix.tex` lines 881–1120:
- `\label{thm:fedavg_ssm_convergence}` (`appendix.tex`, lines 883–976).
- `\label{cor:fedprox_ssm_convergence}` and `\label{eq:fedprox_L_prox_R}`
  (`appendix.tex`, lines 987–1120).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_02659

open Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### FedProx Effective Radius, Reduced Envelopes, and Proximal Smoothness Constant -/

/-- Effective FedProx neighborhood radius `R_μ = min(R, (G / μ) (1 - (1 - η μ)^E))`
(`appendix.tex`, line 1010). -/
def fedProxEffectiveRadius (R G μ η : ℝ) (E : ℕ) : ℝ :=
  min R ((G / μ) * (1 - (1 - η * μ) ^ E))

/-- Definitional unfolding of `fedProxEffectiveRadius`. -/
theorem fedProxEffectiveRadius_def (R G μ η : ℝ) (E : ℕ) :
    fedProxEffectiveRadius R G μ η E = min R ((G / μ) * (1 - (1 - η * μ) ^ E)) := rfl

/-- Geometric-sum representation `min(R, η G ∑_{j=0}^{E-1} (1 - η μ)^j) = R_μ` for `μ ≠ 0`
(`appendix.tex`, line 1010). -/
theorem fedProxEffectiveRadius_eq_min_geom_sum (R G : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (η : ℝ) (E : ℕ) :
    min R (η * G * ∑ j ∈ Finset.range E, (1 - η * μ) ^ j) = fedProxEffectiveRadius R G μ η E := by
  rw [fedProxEffectiveRadius_def]; congr 1
  induction E with
  | zero => simp
  | succ E ih => rw [Finset.sum_range_succ, mul_add, ih]; field_simp [hμ]; ring

/-- The FedProx effective radius never exceeds the original neighborhood radius `R`. -/
theorem fedProxEffectiveRadius_le_left (R G μ η : ℝ) (E : ℕ) :
    fedProxEffectiveRadius R G μ η E ≤ R := min_le_left _ _

/-- The FedProx effective radius is bounded above by `(G / μ) (1 - (1 - η μ)^E)`. -/
theorem fedProxEffectiveRadius_le_right (R G μ η : ℝ) (E : ℕ) :
    fedProxEffectiveRadius R G μ η E ≤ (G / μ) * (1 - (1 - η * μ) ^ E) := min_le_right _ _

/-- Monotonicity of `fedProxEffectiveRadius` in local steps `e ≤ E` when `0 ≤ G`, `0 < μ`,
`0 ≤ η`, and `η μ ≤ 1` (`appendix.tex`, line 1090). -/
theorem fedProxEffectiveRadius_mono_steps {R G μ η : ℝ}
    (hG : 0 ≤ G) (hμ : 0 < μ) (hη : 0 ≤ η) (hημ : η * μ ≤ 1) {e E : ℕ} (he : e ≤ E) :
    fedProxEffectiveRadius R G μ η e ≤ fedProxEffectiveRadius R G μ η E := by
  rw [fedProxEffectiveRadius_def, fedProxEffectiveRadius_def]
  refine min_le_min_left R (mul_le_mul_of_nonneg_left ?_ (div_nonneg hG hμ.le))
  linarith [pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - η * μ) (by nlinarith : 1 - η * μ ≤ 1) he]

/-- Nonnegativity of `fedProxEffectiveRadius` when `0 ≤ R`, `0 ≤ G`, `0 < μ`, `0 ≤ η`, `η μ ≤ 1`. -/
theorem fedProxEffectiveRadius_nonneg {R G μ η : ℝ}
    (hR : 0 ≤ R) (hG : 0 ≤ G) (hμ : 0 < μ) (hη : 0 ≤ η) (hημ : η * μ ≤ 1) (E : ℕ) :
    0 ≤ fedProxEffectiveRadius R G μ η E := by
  have h := fedProxEffectiveRadius_mono_steps (R := R) hG hμ hη hημ (Nat.zero_le E)
  rwa [fedProxEffectiveRadius_def, pow_zero, sub_self, mul_zero, min_eq_right hR] at h

/-- Reduced FedProx parameter-block envelope `M_X^μ = M_X - R + R_μ`
(`appendix.tex`, line 1014). -/
def fedProxReducedEnv (M_X R R_mu : ℝ) : ℝ := M_X - R + R_mu

/-- Definitional unfolding of `fedProxReducedEnv`. -/
theorem fedProxReducedEnv_def (M_X R R_mu : ℝ) :
    fedProxReducedEnv M_X R R_mu = M_X - R + R_mu := rfl

/-- When `R_μ ≤ R`, the reduced FedProx envelope `M_X^μ` is at most `M_X`. -/
theorem fedProxReducedEnv_le (M_X : ℝ) {R R_mu : ℝ} (h : R_mu ≤ R) :
    fedProxReducedEnv M_X R R_mu ≤ M_X := by rw [fedProxReducedEnv_def]; linarith

/-- Nonnegativity of `fedProxReducedEnv M_X R R_mu` whenever `R ≤ M_X` and `0 ≤ R_mu`. -/
theorem fedProxReducedEnv_nonneg {M_X R R_mu : ℝ} (hR : R ≤ M_X) (hRmu : 0 ≤ R_mu) :
    0 ≤ fedProxReducedEnv M_X R R_mu := by rw [fedProxReducedEnv_def]; linarith

/-- Local neighborhood monotonicity `𝓝_{R₁}(W_ref) ⊆ 𝓝_{R₂}(W_ref)` for `R₁ ≤ R₂`. -/
theorem localNeighborhood_subset_of_le {N D : ℕ} (W_ref : SSMWeights N D) {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) : localNeighborhood W_ref R₁ ⊆ localNeighborhood W_ref R₂ := fun _ hW ↦
  mem_localNeighborhood_iff.mpr ((mem_localNeighborhood_iff.mp hW).trans hR)

/-- Reduced-neighborhood spectral-norm bound `‖W_Δ‖_2 ≤ M_Δ^μ` (`appendix.tex`, line 1100). -/
theorem l2OpNorm_wDelta_le_fedProxReducedEnv {N D : ℕ} {W_ref W : SSMWeights N D}
    {M_Delta R R_mu : ℝ} (hEnv : (wDelta W_ref).l2OpNorm + R ≤ M_Delta)
    (hW : W ∈ localNeighborhood W_ref R_mu) :
    (wDelta W).l2OpNorm ≤ fedProxReducedEnv M_Delta R R_mu := by
  rw [fedProxReducedEnv_def]; linarith [l2OpNorm_wDelta_le_of_mem_localNeighborhood hW]

/-- Reduced-neighborhood spectral-norm bound `‖W_B‖_2 ≤ M_B^μ` (`appendix.tex`, line 1100). -/
theorem l2OpNorm_wB_le_fedProxReducedEnv {N D : ℕ} {W_ref W : SSMWeights N D}
    {M_B R R_mu : ℝ} (hEnv : (wB W_ref).l2OpNorm + R ≤ M_B)
    (hW : W ∈ localNeighborhood W_ref R_mu) :
    (wB W).l2OpNorm ≤ fedProxReducedEnv M_B R R_mu := by
  rw [fedProxReducedEnv_def]; linarith [l2OpNorm_wB_le_of_mem_localNeighborhood hW]

/-- Reduced-neighborhood spectral-norm bound `‖W_C‖_2 ≤ M_C^μ` (`appendix.tex`, line 1100). -/
theorem l2OpNorm_wC_le_fedProxReducedEnv {N D : ℕ} {W_ref W : SSMWeights N D}
    {M_C R R_mu : ℝ} (hEnv : (wC W_ref).l2OpNorm + R ≤ M_C)
    (hW : W ∈ localNeighborhood W_ref R_mu) :
    (wC W).l2OpNorm ≤ fedProxReducedEnv M_C R R_mu := by
  rw [fedProxReducedEnv_def]; linarith [l2OpNorm_wC_le_of_mem_localNeighborhood hW]

/-- Reduced-neighborhood Euclidean-norm bound `‖A‖_2 ≤ M_A^μ` (`appendix.tex`, line 1100). -/
theorem norm_vecA_le_fedProxReducedEnv {N D : ℕ} {W_ref W : SSMWeights N D}
    {M_A R R_mu : ℝ} (hEnv : ‖vecA W_ref‖ + R ≤ M_A) (hW : W ∈ localNeighborhood W_ref R_mu) :
    ‖vecA W‖ ≤ fedProxReducedEnv M_A R R_mu := by
  rw [fedProxReducedEnv_def]; linarith [norm_vecA_le_of_mem_localNeighborhood hW]

/-- Proximal-augmented single-layer selective SSM smoothness constant
`L_{prox,R_μ} = L_{SSM,R_μ} + μ` (`\label{eq:fedprox_L_prox_R}`, `appendix.tex` lines 1033,
1117). -/
def ssmProxSmoothConst (N D : ℕ) (M_Delta M_B M_C M_A L_ell H_ell L_x ρ μ : ℝ) : ℝ :=
  ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ + μ

/-- Definitional unfolding of `ssmProxSmoothConst`. -/
theorem ssmProxSmoothConst_def (N D : ℕ) (M_Delta M_B M_C M_A L_ell H_ell L_x ρ μ : ℝ) :
    ssmProxSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ μ =
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ + μ := rfl

/-- Nonnegativity of `ssmProxSmoothConst` for nonnegative envelopes, `0 ≤ ρ < 1`, and `0 ≤ μ`. -/
theorem ssmProxSmoothConst_nonneg (N D : ℕ) {M_Delta M_B M_C M_A L_ell H_ell L_x ρ μ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A)
    (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : 0 ≤ L_x)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hμ : 0 ≤ μ) :
    0 ≤ ssmProxSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ μ := by
  rw [ssmProxSmoothConst_def]
  exact add_nonneg (ssmSmoothConst_nonneg N D hMD hMB hMC hMA hLell hHell hLx hρ0 hρ1) hμ

/-- Envelope monotonicity of `ssmProxSmoothConst` in `(M_Delta, M_B, M_C, M_A)` and `μ`. -/
theorem ssmProxSmoothConst_mono (N D : ℕ) {M_Delta M_Delta' M_B M_B' M_C M_C' M_A M_A'
    L_ell H_ell L_x ρ μ μ' : ℝ}
    (hMD0 : 0 ≤ M_Delta) (hMD : M_Delta ≤ M_Delta') (hMB0 : 0 ≤ M_B) (hMB : M_B ≤ M_B')
    (hMC0 : 0 ≤ M_C) (hMC : M_C ≤ M_C') (hMA0 : 0 ≤ M_A) (hMA : M_A ≤ M_A')
    (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : 0 ≤ L_x)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hμ : μ ≤ μ') :
    ssmProxSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ μ ≤
      ssmProxSmoothConst N D M_Delta' M_B' M_C' M_A' L_ell H_ell L_x ρ μ' := by
  rw [ssmProxSmoothConst_def, ssmProxSmoothConst_def]
  exact add_le_add
    (ssmSmoothConst_mono N D hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLell hHell hLx hρ0 hρ1) hμ

/-- Reduced FedProx envelopes yield `G_{SSM,R_μ} ≤ G_{SSM,R}` when `0 ≤ R_μ ≤ R`. -/
theorem ssmGradMomentConst_fedProxReducedEnv_le (N D : ℕ)
    {M_Delta M_B M_C M_A R R_mu L_ell L_x ρ : ℝ}
    (hMD : R ≤ M_Delta) (hMB : R ≤ M_B) (hMC : R ≤ M_C) (hMA : R ≤ M_A)
    (hRmu0 : 0 ≤ R_mu) (hRmu : R_mu ≤ R)
    (hLell : 0 ≤ L_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ssmGradMomentConst N D (fedProxReducedEnv M_Delta R R_mu) (fedProxReducedEnv M_B R R_mu)
        (fedProxReducedEnv M_C R R_mu) (fedProxReducedEnv M_A R R_mu) L_ell L_x ρ ≤
      ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ :=
  ssmGradMomentConst_mono N D
    (fedProxReducedEnv_nonneg hMD hRmu0) (fedProxReducedEnv_le M_Delta hRmu)
    (fedProxReducedEnv_nonneg hMB hRmu0) (fedProxReducedEnv_le M_B hRmu)
    (fedProxReducedEnv_nonneg hMC hRmu0) (fedProxReducedEnv_le M_C hRmu)
    (fedProxReducedEnv_nonneg hMA hRmu0) (fedProxReducedEnv_le M_A hRmu) hLell hLx hρ0 hρ1

/-- Reduced FedProx envelopes yield `L_{SSM,R_μ} ≤ L_{SSM,R}` when `0 ≤ R_μ ≤ R`. -/
theorem ssmSmoothConst_fedProxReducedEnv_le (N D : ℕ)
    {M_Delta M_B M_C M_A R R_mu L_ell H_ell L_x ρ : ℝ}
    (hMD : R ≤ M_Delta) (hMB : R ≤ M_B) (hMC : R ≤ M_C) (hMA : R ≤ M_A)
    (hRmu0 : 0 ≤ R_mu) (hRmu : R_mu ≤ R)
    (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ssmSmoothConst N D (fedProxReducedEnv M_Delta R R_mu) (fedProxReducedEnv M_B R R_mu)
        (fedProxReducedEnv M_C R R_mu) (fedProxReducedEnv M_A R R_mu) L_ell H_ell L_x ρ ≤
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ :=
  ssmSmoothConst_mono N D
    (fedProxReducedEnv_nonneg hMD hRmu0) (fedProxReducedEnv_le M_Delta hRmu)
    (fedProxReducedEnv_nonneg hMB hRmu0) (fedProxReducedEnv_le M_B hRmu)
    (fedProxReducedEnv_nonneg hMC hRmu0) (fedProxReducedEnv_le M_C hRmu)
    (fedProxReducedEnv_nonneg hMA hRmu0) (fedProxReducedEnv_le M_A hRmu) hLell hHell hLx hρ0 hρ1

/-! ### Product Trajectory Probability Measure and Almost-Sure Admissible Sampling -/

/-- The mini-batch product measure `miniBatchMeasure Ξ P_k` is a probability measure. -/
theorem isProbabilityMeasure_miniBatchMeasure {D : ℕ} (Ξ : ℕ)
    (P_k : Measure (SeqPair D)) [IsProbabilityMeasure P_k] :
    IsProbabilityMeasure (miniBatchMeasure Ξ P_k) := by
  rw [miniBatchMeasure_def]; infer_instance

/-- The single-step client product measure `stepMeasure Ξ P` is a probability measure. -/
theorem isProbabilityMeasure_stepMeasure {D K : ℕ} (Ξ : ℕ)
    (P : Fin K → Measure (SeqPair D)) [∀ k, IsProbabilityMeasure (P k)] :
    IsProbabilityMeasure (stepMeasure Ξ P) := by
  have _ : ∀ k, IsProbabilityMeasure (miniBatchMeasure Ξ (P k)) := fun k ↦
    isProbabilityMeasure_miniBatchMeasure Ξ (P k)
  rw [stepMeasure_def]; infer_instance

/-- The within-round product measure `roundMeasure E Ξ P` is a probability measure. -/
theorem isProbabilityMeasure_roundMeasure {D K : ℕ} (E Ξ : ℕ)
    (P : Fin K → Measure (SeqPair D)) [∀ k, IsProbabilityMeasure (P k)] :
    IsProbabilityMeasure (roundMeasure E Ξ P) := by
  have _ : IsProbabilityMeasure (stepMeasure Ξ P) := isProbabilityMeasure_stepMeasure Ξ P
  rw [roundMeasure_def]; infer_instance

/-- The `T`-round distributed-training product measure `trajectoryMeasure T E Ξ P` is a
probability measure. -/
theorem isProbabilityMeasure_trajectoryMeasure {D K : ℕ} (T E Ξ : ℕ)
    (P : Fin K → Measure (SeqPair D)) [∀ k, IsProbabilityMeasure (P k)] :
    IsProbabilityMeasure (trajectoryMeasure T E Ξ P) := by
  have _ : IsProbabilityMeasure (roundMeasure E Ξ P) := isProbabilityMeasure_roundMeasure E Ξ P
  rw [trajectoryMeasure_def]; infer_instance

/-- If `P k Zᶜ = 0` for every client `k`, then under `trajectoryMeasure T E Ξ P` almost surely
every sampled sequence `ω r e k i` across all rounds `r : Fin T`, local steps `e : Fin E`,
clients `k : Fin K`, and batch slots `i : Fin Ξ` lies in the admissible set `Z`. -/
theorem ae_trajectoryMeasure_mem {D T E K Ξ : ℕ}
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0) :
    ∀ᵐ ω ∂trajectoryMeasure T E Ξ P,
      ∀ (r : Fin T) (e : Fin E) (k : Fin K) (i : Fin Ξ), ω r e k i ∈ Z := by
  have _ : ∀ k, IsProbabilityMeasure (miniBatchMeasure Ξ (P k)) := fun k ↦
    isProbabilityMeasure_miniBatchMeasure Ξ (P k)
  have _ : IsProbabilityMeasure (stepMeasure Ξ P) := isProbabilityMeasure_stepMeasure Ξ P
  have _ : IsProbabilityMeasure (roundMeasure E Ξ P) := isProbabilityMeasure_roundMeasure E Ξ P
  refine eventually_all.mpr fun r ↦ eventually_all.mpr fun e ↦
    eventually_all.mpr fun k ↦ eventually_all.mpr fun i ↦ ?_
  have h1 : MeasurePreserving (fun ω : TrajectorySample D T E K Ξ ↦ ω r)
      (trajectoryMeasure T E Ξ P) (roundMeasure E Ξ P) := by
    rw [trajectoryMeasure_def]; exact measurePreserving_eval _ r
  have h2 : MeasurePreserving (fun ω_r : RoundSample D E K Ξ ↦ ω_r e)
      (roundMeasure E Ξ P) (stepMeasure Ξ P) := by
    rw [roundMeasure_def]; exact measurePreserving_eval _ e
  have h3 : MeasurePreserving (fun s : StepSample D K Ξ ↦ s k)
      (stepMeasure Ξ P) (miniBatchMeasure Ξ (P k)) := by
    rw [stepMeasure_def]; exact measurePreserving_eval _ k
  have h4 : MeasurePreserving (fun b : MiniBatch D Ξ ↦ b i)
      (miniBatchMeasure Ξ (P k)) (P k) := by
    rw [miniBatchMeasure_def]; exact measurePreserving_eval _ i
  exact (((h4.comp h3).comp h2).comp h1).quasiMeasurePreserving.ae (mem_ae_iff.mpr (hZ k))

/-! ### Single-Layer FedAvg and FedProx Selective SSM Convergence Theorems -/

/-- Broadcast-weight regularity set for a round reference model `W_r` whose `R`-neighborhood lies in
`ssmStabilitySet N D γ δ Z`, satisfies uniform block-norm envelopes `(M_Δ, M_B, M_C, M_A)`, and
satisfies uniform output-loss regularity and stochastic-gradient unbiasedness. -/
private def ssmBroadcastSet {N D K : ℕ} (P : Fin K → Measure (SeqPair D)) (Z : Set (SeqPair D))
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (L_client : Fin K → SSMWeights N D → ℝ)
    (R γ δ M_Delta M_B M_C M_A L_ell H_ell : ℝ) : Set (SSMWeights N D) :=
  {W_r | localNeighborhood W_r R ⊆ ssmStabilitySet N D γ δ Z ∧
    (wDelta W_r).l2OpNorm + R ≤ M_Delta ∧ (wB W_r).l2OpNorm + R ≤ M_B ∧
    (wC W_r).l2OpNorm + R ≤ M_C ∧ ‖vecA W_r‖ + R ≤ M_A ∧
    (∀ W ∈ localNeighborhood W_r R, SingleLayerLossRegularity ell Z W L_ell H_ell) ∧
    (∀ k : Fin K, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k) (localNeighborhood W_r R))}

private theorem ssmBroadcastSet_props {N D K : ℕ} {P : Fin K → Measure (SeqPair D)}
    {Z : Set (SeqPair D)} {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → SSMWeights N D → ℝ} {R γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ}
    (hR : 0 ≤ R) (hγ : 0 < γ) (hδ : 0 < δ) (hIn : SeqTokenNormLe Z L_x) {W_ref : SSMWeights N D}
    (hB : W_ref ∈ ssmBroadcastSet P Z ell L_client R γ δ M_Delta M_B M_C M_A L_ell H_ell) :
    (∀ ξ ∈ Z, Continuous (fun V : SSMWeights N D ↦ ∇ (fun U ↦ ssmSeqLoss ell U ξ) V)) ∧
      R ≤ M_Delta ∧ R ≤ M_B ∧ R ≤ M_C ∧ R ≤ M_A ∧ 0 ≤ L_ell ∧ 0 ≤ H_ell ∧
      0 ≤ ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) ∧
      0 ≤ ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ)) := by
  rcases hB with ⟨_, hMD, hMB, hMC, hMA, hLoss, _⟩
  have hW_mem : W_ref ∈ localNeighborhood W_ref R := mem_localNeighborhood_iff.mpr (by simp [hR])
  rcases hLoss W_ref hW_mem with ⟨hLell, hHell, hellC2, _⟩
  have hR_MD : R ≤ M_Delta := by linarith [Matrix.l2OpNorm_nonneg (wDelta W_ref)]
  have hR_MB : R ≤ M_B := by linarith [Matrix.l2OpNorm_nonneg (wB W_ref)]
  have hR_MC : R ≤ M_C := by linarith [Matrix.l2OpNorm_nonneg (wC W_ref)]
  have hR_MA : R ≤ M_A := by linarith [norm_nonneg (vecA W_ref)]
  have hρ0 : 0 ≤ Real.exp (-γ * δ) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-γ * δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact ⟨fun ξ hξ ↦ continuous_grad_ssmSeqLoss (hellC2 ξ hξ),
    hR_MD, hR_MB, hR_MC, hR_MA, hLell.le, hHell.le,
    ssmSmoothConst_nonneg N D (hR.trans hR_MD) (hR.trans hR_MB) (hR.trans hR_MC) (hR.trans hR_MA)
      hLell.le hHell.le hIn.1.le hρ0 hρ1,
    ssmGradMomentConst_nonneg N D (hR.trans hR_MD) (hR.trans hR_MB) (hR.trans hR_MC)
      (hR.trans hR_MA) hLell.le hIn.1.le hρ0 hρ1⟩

/-- Architecture-aware nonconvex full-participation FedAvg stationarity bound for single-layer
selective state space models (`\label{thm:fedavg_ssm_convergence}`, `appendix.tex`
lines 883–938). -/
theorem fedavg_ssm_convergence {N D T E K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → SSMWeights N D → ℝ}
    {W0 : SSMWeights N D} {f_star η R γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ}
    (hT : 1 ≤ T) (hE : 1 ≤ E) (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hR : 0 < R) (hγ : 0 < γ) (hδ : 0 < δ)
    (hf_low : ∀ W : SSMWeights N D, f_star ≤ federatedGlobalObj p L_client W)
    (hIn : SeqTokenNormLe Z L_x)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedAvgLocal p (ssmSeqLoss ell) η W0 ω r e k ∈ localNeighborhood W_r R) ∧
      localNeighborhood W_r R ⊆ ssmStabilitySet N D γ δ Z ∧
      (wDelta W_r).l2OpNorm + R ≤ M_Delta ∧ (wB W_r).l2OpNorm + R ≤ M_B ∧
      (wC W_r).l2OpNorm + R ≤ M_C ∧ ‖vecA W_r‖ + R ≤ M_A ∧
      (∀ W ∈ localNeighborhood W_r R, SingleLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k) (localNeighborhood W_r R)))
    (hη_step1 : η * (E : ℝ) *
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) ≤ 1 / 2)
    (hη_step2 : 12 * η ^ 2 *
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) ^ 2 *
      (E : ℝ) * ((E : ℝ) - 1) ≤ 1) :
    let ρ := Real.exp (-γ * δ)
    let L_ssm := ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ
    let G_ssm := ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ
    (∀ r : Fin T, Integrable
      (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
        (fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val)‖ ^ 2)
      (trajectoryMeasure T E Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω,
      ‖∇ (federatedGlobalObj p L_client) (fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val)‖ ^ 2
      ∂trajectoryMeasure T E Ξ P ≤
      4 * (federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) +
      4 * η * L_ssm * G_ssm ^ 2 / (Ξ : ℝ) * (∑ k : Fin K, p k ^ 2) +
      6 * η ^ 2 * L_ssm ^ 2 * ((E : ℝ) - 1) * G_ssm ^ 2 / (Ξ : ℝ) +
      48 * η ^ 2 * L_ssm ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G_ssm ^ 2 * heterogeneityTV p P := by
  have _ : IsProbabilityMeasure (trajectoryMeasure T E Ξ P) :=
    isProbabilityMeasure_trajectoryMeasure T E Ξ P
  let B_set := ssmBroadcastSet P Z ell L_client R γ δ M_Delta M_B M_C M_A L_ell H_ell
  let S_nbhd : SSMWeights N D → Set (SSMWeights N D) := fun W_r ↦ localNeighborhood W_r R
  obtain ⟨ω₀, hω₀⟩ := hTraj.exists
  obtain ⟨hContGrad, _, _, _, _, _, _, hL_nn, hG_nn⟩ :=
    ssmBroadcastSet_props hR.le hγ hδ hIn (W_ref := fedAvgGlobal p (ssmSeqLoss ell) η W0 ω₀ 0)
      (hω₀ ⟨0, hT⟩).2
  exact hilbert_fedavg_ssm_stationarity_bound S_nbhd B_set W0 f_star hT hE hΞ hp_nn hp_sum hZ
    hContGrad (fun _ ↦ mem_localNeighborhood_iff.mpr (by simp [hR.le]))
    (fun W_r ↦ convex_localNeighborhood W_r R) (fun _ _ hV ↦ mem_localNeighborhood_iff.mp hV)
    hf_low hL_nn hη (fun _ hB ↦ hB.2.2.2.2.2.2)
    (fun _ ⟨hStab, hMD, hMB, hMC, hMA, hLoss, hUnb⟩ k _ hU₁ _ hU₂ ↦
      ssm_local_smoothness hγ hδ hStab hLoss hIn
        (fun _ hW ↦ (l2OpNorm_wDelta_le_of_mem_localNeighborhood hW).trans hMD)
        (fun _ hW ↦ (l2OpNorm_wB_le_of_mem_localNeighborhood hW).trans hMB)
        (fun _ hW ↦ (l2OpNorm_wC_le_of_mem_localNeighborhood hW).trans hMC)
        (fun _ hW ↦ (norm_vecA_le_of_mem_localNeighborhood hW).trans hMA)
        (hZ k) (hUnb k) hU₁ hU₂)
    hG_nn
    (fun _ ⟨hStab, hMD, hMB, hMC, hMA, hLoss, _⟩ _ hU _ hξ ↦
      ssm_seq_grad_le_ssmGradMomentConst hγ hδ hStab hLoss hIn
        (fun _ hW ↦ (l2OpNorm_wDelta_le_of_mem_localNeighborhood hW).trans hMD)
        (fun _ hW ↦ (l2OpNorm_wB_le_of_mem_localNeighborhood hW).trans hMB)
        (fun _ hW ↦ (l2OpNorm_wC_le_of_mem_localNeighborhood hW).trans hMC)
        (fun _ hW ↦ (norm_vecA_le_of_mem_localNeighborhood hW).trans hMA) hU hξ)
    hη_step1 hη_step2 (hTraj.mono fun _ hω r ↦ ⟨(hω r).2, (hω r).1⟩)

/-- Almost-sure proximal iterate contraction and reduced-neighborhood containment for single-layer
selective SSM FedProx trajectories (`\label{cor:fedprox_ssm_convergence}`, `appendix.tex` lines
1054–1060 and 1062–1096). -/
theorem fedprox_ssm_trajectory_contraction {N D T E K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {W0 : SSMWeights N D} {η μ R γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ}
    (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hμ : 0 < μ) (hημ : η * μ ≤ 1)
    (hR : 0 < R) (hγ : 0 < γ) (hδ : 0 < δ) (hIn : SeqTokenNormLe Z L_x)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedProxLocal p (ssmSeqLoss ell) η μ W0 ω r e k ∈ localNeighborhood W_r R) ∧
      localNeighborhood W_r R ⊆ ssmStabilitySet N D γ δ Z ∧
      (wDelta W_r).l2OpNorm + R ≤ M_Delta ∧ (wB W_r).l2OpNorm + R ≤ M_B ∧
      (wC W_r).l2OpNorm + R ≤ M_C ∧ ‖vecA W_r‖ + R ≤ M_A ∧
      (∀ W ∈ localNeighborhood W_r R, SingleLayerLossRegularity ell Z W L_ell H_ell)) :
    let G_R := ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ))
    let R_mu := fedProxEffectiveRadius R G_R μ η E
    ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      (∀ e ≤ E, ∀ k : Fin K,
        ‖fedProxLocal p (ssmSeqLoss ell) η μ W0 ω r e k -
          fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val‖ ≤
          min R ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ∧
        min R ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ≤ R_mu) ∧
      fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω (r.val + 1) ∈
        localNeighborhood (fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val) R_mu ∧
      localNeighborhood (fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val) R_mu ⊆
        ssmStabilitySet N D γ δ Z := by
  intro G_R R_mu
  filter_upwards [hTraj, ae_trajectoryMeasure_mem hZ] with ω hω hωZ r
  rcases hω r with ⟨hLocR, hStab, hMD, hMB, hMC, hMA, hLoss⟩
  set W_r := fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val
  have hWr_mem : W_r ∈ localNeighborhood W_r R := mem_localNeighborhood_iff.mpr (by simp [hR.le])
  have hGR_nn : 0 ≤ G_R := ssmGradMomentConst_nonneg N D
    (by linarith [Matrix.l2OpNorm_nonneg (wDelta W_r)])
    (by linarith [Matrix.l2OpNorm_nonneg (wB W_r)])
    (by linarith [Matrix.l2OpNorm_nonneg (wC W_r)])
    (by linarith [norm_nonneg (vecA W_r)])
    (hLoss W_r hWr_mem).1.le hIn.1.le (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hSeqBdd : ∀ W ∈ localNeighborhood W_r R, ∀ ξ ∈ Z,
      ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ≤ G_R := fun _ hW _ hξ ↦
    ssm_seq_grad_le_ssmGradMomentConst hγ hδ hStab hLoss hIn
      (fun _ hU ↦ (l2OpNorm_wDelta_le_of_mem_localNeighborhood hU).trans hMD)
      (fun _ hU ↦ (l2OpNorm_wB_le_of_mem_localNeighborhood hU).trans hMB)
      (fun _ hU ↦ (l2OpNorm_wC_le_of_mem_localNeighborhood hU).trans hMC)
      (fun _ hU ↦ (norm_vecA_le_of_mem_localNeighborhood hU).trans hMA) hW hξ
  have hStep : ∀ e ≤ E, ∀ k : Fin K,
      ‖fedProxLocal p (ssmSeqLoss ell) η μ W0 ω r e k - W_r‖ ≤
        min R ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ∧
      min R ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ≤ R_mu := fun e he k ↦ by
    refine ⟨le_min (mem_localNeighborhood_iff.mp (hLocR e he k)) ?_, ?_⟩
    · rw [fedProxLocal_def]
      refine fedProxRoundLocal_norm_sub_le hη hμ hημ he fun e' he' ↦
        miniBatchGrad_norm_le hΞ fun i ↦ hSeqBdd _ ?_ _ (hωZ r ⟨e', he'.trans_le he⟩ k i)
      rw [← fedProxLocal_def]; exact hLocR e' (he'.le.trans he) k
    · rw [← fedProxEffectiveRadius_def]
      exact fedProxEffectiveRadius_mono_steps hGR_nn hμ hη.le hημ he
  refine ⟨hStep, ?_, (localNeighborhood_subset_of_le W_r
    (fedProxEffectiveRadius_le_left R G_R μ η E)).trans hStab⟩
  rw [mem_localNeighborhood_iff, fedProxGlobal_succ_of_lt p (ssmSeqLoss ell) η μ W0 ω r.isLt]
  exact fedProxRoundAgg_sub_norm_le hp_nn hp_sum fun k ↦ by
    rw [← fedProxLocal_def]; exact (hStep E le_rfl k).1.trans (hStep E le_rfl k).2

/-- Architecture-aware nonconvex full-participation FedProx stationarity and iterate-contraction
theorem for single-layer selective state space models (`\label{cor:fedprox_ssm_convergence}`,
`appendix.tex` lines 987–1060). -/
theorem fedprox_ssm_convergence {N D T E K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → SSMWeights N D → ℝ}
    {W0 : SSMWeights N D} {f_star η μ R γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ}
    (hT : 1 ≤ T) (hE : 1 ≤ E) (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hμ : 0 < μ) (hημ : η * μ ≤ 1)
    (hR : 0 < R) (hγ : 0 < γ) (hδ : 0 < δ)
    (hf_low : ∀ W : SSMWeights N D, f_star ≤ federatedGlobalObj p L_client W)
    (hIn : SeqTokenNormLe Z L_x)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedProxLocal p (ssmSeqLoss ell) η μ W0 ω r e k ∈ localNeighborhood W_r R) ∧
      localNeighborhood W_r R ⊆ ssmStabilitySet N D γ δ Z ∧
      (wDelta W_r).l2OpNorm + R ≤ M_Delta ∧ (wB W_r).l2OpNorm + R ≤ M_B ∧
      (wC W_r).l2OpNorm + R ≤ M_C ∧ ‖vecA W_r‖ + R ≤ M_A ∧
      (∀ W ∈ localNeighborhood W_r R, SingleLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k) (localNeighborhood W_r R))) :
    let ρ := Real.exp (-γ * δ)
    let G_R := ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ
    let R_mu := fedProxEffectiveRadius R G_R μ η E
    let M_Delta_mu := fedProxReducedEnv M_Delta R R_mu
    let M_B_mu := fedProxReducedEnv M_B R R_mu
    let M_C_mu := fedProxReducedEnv M_C R R_mu
    let M_A_mu := fedProxReducedEnv M_A R R_mu
    let L_ssm_mu := ssmSmoothConst N D M_Delta_mu M_B_mu M_C_mu M_A_mu L_ell H_ell L_x ρ
    let L_prox_mu := ssmProxSmoothConst N D M_Delta_mu M_B_mu M_C_mu M_A_mu L_ell H_ell L_x ρ μ
    let G_ssm_mu := ssmGradMomentConst N D M_Delta_mu M_B_mu M_C_mu M_A_mu L_ell L_x ρ
    η * (E : ℝ) * L_ssm_mu ≤ 1 / 2 →
    12 * η ^ 2 * L_prox_mu ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1 →
    (∀ r : Fin T, Integrable
      (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
        (fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val)‖ ^ 2)
      (trajectoryMeasure T E Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω,
      ‖∇ (federatedGlobalObj p L_client) (fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val)‖ ^ 2
      ∂trajectoryMeasure T E Ξ P ≤
      3 * (federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) +
      3 * η * L_ssm_mu * G_ssm_mu ^ 2 / (Ξ : ℝ) * (∑ k : Fin K, p k ^ 2) +
      3 * η ^ 2 * L_prox_mu ^ 2 * ((E : ℝ) - 1) * G_ssm_mu ^ 2 / (Ξ : ℝ) +
      24 * η ^ 2 * L_prox_mu ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G_ssm_mu ^ 2 *
        heterogeneityTV p P ∧
    (∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      (∀ e ≤ E, ∀ k : Fin K,
        ‖fedProxLocal p (ssmSeqLoss ell) η μ W0 ω r e k -
          fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val‖ ≤
          min R ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ∧
        min R ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ≤ R_mu) ∧
      fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω (r.val + 1) ∈
        localNeighborhood (fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val) R_mu ∧
      localNeighborhood (fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val) R_mu ⊆
        ssmStabilitySet N D γ δ Z) := by
  intro ρ G_R R_mu M_Delta_mu M_B_mu M_C_mu M_A_mu L_ssm_mu L_prox_mu G_ssm_mu hη_step1 hη_step2
  have _ : IsProbabilityMeasure (trajectoryMeasure T E Ξ P) :=
    isProbabilityMeasure_trajectoryMeasure T E Ξ P
  have hContr := fedprox_ssm_trajectory_contraction hp_nn hp_sum hZ hΞ hη hμ hημ hR hγ hδ hIn
    (hTraj.mono fun _ hω r ↦ ⟨(hω r).1, (hω r).2.1, (hω r).2.2.1, (hω r).2.2.2.1,
      (hω r).2.2.2.2.1, (hω r).2.2.2.2.2.1, (hω r).2.2.2.2.2.2.1⟩)
  let B_set := ssmBroadcastSet P Z ell L_client R γ δ M_Delta M_B M_C M_A L_ell H_ell
  let S_nbhd : SSMWeights N D → Set (SSMWeights N D) := fun W_r ↦ localNeighborhood W_r R_mu
  obtain ⟨ω₀, hω₀⟩ := hTraj.exists
  obtain ⟨hContGrad, hR_MD, hR_MB, hR_MC, hR_MA, hLell0, hHell0, _, hGR_nn⟩ :=
    ssmBroadcastSet_props hR.le hγ hδ hIn
      (W_ref := fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω₀ 0) (hω₀ ⟨0, hT⟩).2
  have hRmu_nn : 0 ≤ R_mu := fedProxEffectiveRadius_nonneg hR.le hGR_nn hμ hη.le hημ E
  have hRmu_le : R_mu ≤ R := fedProxEffectiveRadius_le_left R G_R μ η E
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hLmu_nn : 0 ≤ L_ssm_mu := ssmSmoothConst_nonneg N D
    (fedProxReducedEnv_nonneg hR_MD hRmu_nn) (fedProxReducedEnv_nonneg hR_MB hRmu_nn)
    (fedProxReducedEnv_nonneg hR_MC hRmu_nn) (fedProxReducedEnv_nonneg hR_MA hRmu_nn)
    hLell0 hHell0 hIn.1.le hρ0 hρ1
  have hGmu_nn : 0 ≤ G_ssm_mu := ssmGradMomentConst_nonneg N D
    (fedProxReducedEnv_nonneg hR_MD hRmu_nn) (fedProxReducedEnv_nonneg hR_MB hRmu_nn)
    (fedProxReducedEnv_nonneg hR_MC hRmu_nn) (fedProxReducedEnv_nonneg hR_MA hRmu_nn)
    hLell0 hIn.1.le hρ0 hρ1
  have hSub : ∀ W_r : SSMWeights N D, localNeighborhood W_r R_mu ⊆ localNeighborhood W_r R :=
    fun W_r ↦ localNeighborhood_subset_of_le W_r hRmu_le
  have hTraj_mu : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val ∈ B_set ∧
      ∀ e ≤ E, ∀ k : Fin K,
        fedProxLocal p (ssmSeqLoss ell) η μ W0 ω r e k ∈
          S_nbhd (fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val) := by
    filter_upwards [hTraj, hContr] with ω hω hc r
    exact ⟨(hω r).2, fun e he k ↦
      mem_localNeighborhood_iff.mpr (((hc r).1 e he k).1.trans ((hc r).1 e he k).2)⟩
  have hLprox_eq : L_ssm_mu + μ = L_prox_mu :=
    (ssmProxSmoothConst_def N D M_Delta_mu M_B_mu M_C_mu M_A_mu L_ell H_ell L_x ρ μ).symm
  have hEngine := hilbert_fedprox_ssm_stationarity_bound S_nbhd B_set W0 f_star
    hT hE hΞ hp_nn hp_sum hZ hContGrad
    (fun _ ↦ mem_localNeighborhood_iff.mpr (by simp [hRmu_nn]))
    (fun W_r ↦ convex_localNeighborhood W_r R_mu) (fun _ _ hV ↦ mem_localNeighborhood_iff.mp hV)
    hf_low hLmu_nn hη (fun W_r hB k _ hU ↦ hB.2.2.2.2.2.2 k _ (hSub W_r hU))
    (fun W_r ⟨hStab, hMD, hMB, hMC, hMA, hLoss, hUnb⟩ k _ hU₁ _ hU₂ ↦
      ssm_local_smoothness hγ hδ ((hSub W_r).trans hStab)
        (fun _ hW ↦ hLoss _ (hSub W_r hW)) hIn
        (fun _ hW ↦ l2OpNorm_wDelta_le_fedProxReducedEnv hMD hW)
        (fun _ hW ↦ l2OpNorm_wB_le_fedProxReducedEnv hMB hW)
        (fun _ hW ↦ l2OpNorm_wC_le_fedProxReducedEnv hMC hW)
        (fun _ hW ↦ norm_vecA_le_fedProxReducedEnv hMA hW)
        (hZ k) (fun _ hW ↦ hUnb k _ (hSub W_r hW)) hU₁ hU₂)
    hGmu_nn hμ.le
    (fun W_r ⟨hStab, hMD, hMB, hMC, hMA, hLoss, _⟩ _ hU _ hξ ↦
      ssm_seq_grad_le_ssmGradMomentConst hγ hδ ((hSub W_r).trans hStab)
        (fun _ hW ↦ hLoss _ (hSub W_r hW)) hIn
        (fun _ hW ↦ l2OpNorm_wDelta_le_fedProxReducedEnv hMD hW)
        (fun _ hW ↦ l2OpNorm_wB_le_fedProxReducedEnv hMB hW)
        (fun _ hW ↦ l2OpNorm_wC_le_fedProxReducedEnv hMC hW)
        (fun _ hW ↦ norm_vecA_le_fedProxReducedEnv hMA hW) hU hξ)
    hη_step1 (by rwa [hLprox_eq]) hTraj_mu
  rw [hLprox_eq] at hEngine
  exact ⟨hEngine.1, hEngine.2, hContr⟩

end Papers.arxiv_2610_02659
