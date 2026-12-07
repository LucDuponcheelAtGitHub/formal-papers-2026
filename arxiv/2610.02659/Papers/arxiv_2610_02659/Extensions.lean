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
public import Papers.arxiv_2610_02659.FederatedConvergence
public import Papers.arxiv_2610_02659.MultiLayerSmoothness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.Analysis.Calculus.Gradient
/-!
# Federated Baseline Extensions, Model Merging, and Intended-Domain Non-Vacuity

Quantitative update rules, drift radii, server displacement bounds, and heterogeneity quantities for
additional distributed learning frameworks
(`\label{appendix:additonal_distributed_learning_frameworks}`: SCAFFOLD, FedAdam, FedAlign, FedDyn,
FedSAM, FedExP, and DiLoCo-style outer momentum), local loss control and neighborhood preservation
for single-layer and multi-layer selective SSM model merging, and a concrete heterogeneous
intended-domain joint
non-vacuity witness simultaneously instantiating `fedavg_ssm_convergence` and
`fedprox_ssm_convergence`, proved under standard Lean axioms.

## Main declarations
`scaffoldDirection`, `scaffoldLocal`, `scaffoldGradBound`, `scaffoldGammaSq`, `fedAdamPseudoGrad`,
`fedAdamFirstMoment`, `fedAdamSecondMoment`, `fedAdamServerStep`, `permAlign`, `fedAlignAgg`,
`fedDynLocalObj`, `fedDynDualUpdate`, `fedDynLocal`, `fedDynServerUpdate`, `fedDynRadius`,
`fedDynGammaSq`, `fedSAMPerturbation`, `fedSAMLocal`, `fedExPScale`, `fedExPServerUpdate`,
`diLoCoMomentum`, `diLoCoServerStep`, `taskVector`, `weightedMerge`, `taskArithmeticMerge`,
`ssm_merging_local_loss_control`, `multilayer_ssm_merging_local_loss_control`, and
`nonvacuous_single_layer_ssm_convergence` in `Papers.arxiv_2610_02659`.

## Source correspondence
Formalizes `arXiv:2610.02659v2`, `appendix.tex` lines 2888–3121:
`\label{appendix:additonal_distributed_learning_frameworks}`,
`\label{eq:ssm_merging_task_arithmetic}`.

## Formalization Notes
None.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_02659
open Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

private theorem weighted_sub_norm_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {K : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1) {W_local : Fin K → H}
    {W_r : H} {B : ℝ} (hLoc : ∀ k : Fin K, ‖W_local k - W_r‖ ≤ B) :
    ‖∑ k : Fin K, p k • (W_local k - W_r)‖ ≤ B := by
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)).trans_eq
    (by rw [← Finset.sum_mul, hp_sum, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (hp_nn k)]; exact mul_le_mul_of_nonneg_left (hLoc k) (hp_nn k)
private theorem iter_drift_le {H : Type*} [NormedAddCommGroup H] {W_r : H} {f : ℕ → H} {η B : ℝ}
    (h0 : f 0 = W_r) {e : ℕ} (hstep : ∀ e' < e, ‖f e' - f (e' + 1)‖ ≤ η * B) :
    ‖f e - W_r‖ ≤ η * (e : ℝ) * B := by
  induction e with
  | zero => simp [h0]
  | succ e ih =>
    rw [show f (e + 1) - W_r = (f e - W_r) - (f e - f (e + 1)) by abel]
    exact ((norm_sub_le _ _).trans (add_le_add (ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
      (hstep e (Nat.lt_succ_self e)))).trans_eq (by push_cast; ring)

/-! ### Appendix E: Additional Distributed Learning Frameworks -/
section AlgebraicBaselines
variable {H : Type*} [AddCommGroup H] [Module ℝ H] {K : ℕ}
/-- Corrected SCAFFOLD local update direction `d_k^{r,e} = g + λ_c (c^r - c_k^r)`. -/
def scaffoldDirection (g c_r c_k : H) (lam_c : ℝ) : H := g + lam_c • (c_r - c_k)
/-- Corrected SCAFFOLD gradient bound `G_{SCAF,R} = G_{SSM,R} + λ_c C_R`. -/
def scaffoldGradBound (G_ssm lam_c C_R : ℝ) : ℝ := G_ssm + lam_c * C_R
/-- FedAdam server pseudo-gradient `Δ^r = (∑_k p_k W_k^{r,E}) - W^r`. -/
def fedAdamPseudoGrad (p : Fin K → ℝ) (W_local : Fin K → H) (W_r : H) : H :=
  (∑ k : Fin K, p k • W_local k) - W_r
/-- FedAdam first-moment moving average `m^r = β_1 m^{r-1} + (1 - β_1) Δ^r`. -/
def fedAdamFirstMoment (β_1 : ℝ) (m_0 : H) (Δ_seq : ℕ → H) : ℕ → H
  | 0 => m_0 | r + 1 => β_1 • fedAdamFirstMoment β_1 m_0 Δ_seq r + (1 - β_1) • Δ_seq r
/-- FedDyn client dual state update `ν_k^{r+1} = ν_k^r - α (W_k^{r,E} - W^r)`. -/
def fedDynDualUpdate (ν_k W_local_k W_r : H) (α : ℝ) : H := ν_k - α • (W_local_k - W_r)
/-- FedDyn server update `W^{r+1} = (∑_k p_k W_k^{r,E}) - (1 / α) ∑_k p_k ν_k^{r+1}`. -/
def fedDynServerUpdate (p : Fin K → ℝ) (W_local ν_next : Fin K → H) (α : ℝ) : H :=
  (∑ k : Fin K, p k • W_local k) - (1 / α) • ∑ k : Fin K, p k • ν_next k
/-- FedDyn damped local displacement radius `R_{dyn}`. -/
def fedDynRadius (R G_ssm C_nu α η : ℝ) (E : ℕ) : ℝ :=
  min R (((G_ssm + C_nu) / α) * (1 - (1 - η * α) ^ E))
/-- DiLoCo-style server outer momentum recursion `m_o^r = β_o m_o^{r-1} + Δ^r` (`m_o^{-1} = 0`). -/
def diLoCoMomentum (β_o : ℝ) (Δ_seq : ℕ → H) : ℕ → H
  | 0 => Δ_seq 0 | r + 1 => β_o • diLoCoMomentum β_o Δ_seq r + Δ_seq (r + 1)
/-- DiLoCo-style Nesterov server update `W^{r+1} = W^r + α_o (β_o m_o^r + ∑_k p_k (W_k - W^r))`. -/
def diLoCoServerStep (p : Fin K → ℝ) (W_local : Fin K → H) (W_r m_r : H) (α_o β_o : ℝ) : H :=
  W_r + α_o • (β_o • m_r + ∑ k : Fin K, p k • (W_local k - W_r))
end AlgebraicBaselines

section NormedBaselines
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {K : ℕ}
/-- Norm bound `‖scaffoldDirection g c_r c_k lam_c‖ ≤ G_ssm + lam_c * C_R`. -/
theorem norm_scaffoldDirection_le {g c_r c_k : H} {G_ssm lam_c C_R : ℝ} (hlam : 0 ≤ lam_c)
    (hg : ‖g‖ ≤ G_ssm) (hc : ‖c_r - c_k‖ ≤ C_R) :
    ‖scaffoldDirection g c_r c_k lam_c‖ ≤ scaffoldGradBound G_ssm lam_c C_R := by
  rw [scaffoldDirection, scaffoldGradBound]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hlam]; exact add_le_add hg (mul_le_mul_of_nonneg_left hc hlam)
/-- FedDyn server displacement bound `‖W^{r+1} - W^r‖ ≤ R_{dyn} + ‖∑_k p_k ν_k^{r+1}‖ / α`. -/
theorem norm_fedDynServerUpdate_sub_le {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin K, p k = 1) {W_local ν_next : Fin K → H} {W_r : H} {R G_ssm C_nu α η : ℝ}
    {E : ℕ} (hα : 0 < α) (hLoc : ∀ k : Fin K, ‖W_local k - W_r‖ ≤ fedDynRadius R G_ssm C_nu α η E) :
    ‖fedDynServerUpdate p W_local ν_next α - W_r‖ ≤
      fedDynRadius R G_ssm C_nu α η E + ‖∑ k : Fin K, p k • ν_next k‖ / α := by
  rw [show fedDynServerUpdate p W_local ν_next α - W_r = (∑ k : Fin K, p k • (W_local k - W_r)) -
      (1 / α) • ∑ k : Fin K, p k • ν_next k by rw [fedDynServerUpdate, sub_right_comm]; simp only
        [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum, one_smul]]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hα.le), one_div_mul_eq_div]
  exact add_le_add (weighted_sub_norm_le hp_nn hp_sum hLoc) le_rfl
/-- Sharpness-aware gradient perturbation `u = (r_{SAM} / ‖g‖) • g` (`0` when `g = 0`). -/
def fedSAMPerturbation (r_sam : ℝ) (g : H) : H :=
  @ite H (g = 0) (Classical.dec _) 0 ((r_sam / ‖g‖) • g)
/-- Norm bound `‖fedSAMPerturbation r_sam g‖ ≤ r_sam` for `0 ≤ r_sam`. -/
theorem norm_fedSAMPerturbation_le {r_sam : ℝ} (hr : 0 ≤ r_sam) (g : H) :
    ‖fedSAMPerturbation r_sam g‖ ≤ r_sam := by
  by_cases hg : g = 0; · subst hg; simp [fedSAMPerturbation, hr]
  · simp [fedSAMPerturbation, hg, norm_smul, Real.norm_of_nonneg hr,
      div_mul_cancel₀ _ (norm_pos_iff.mpr hg).ne']
/-- FedExP server extrapolation factor `η_g^r`. -/
def fedExPScale (p : Fin K → ℝ) (W_local : Fin K → H) (W_r : H) (ε_g : ℝ) : ℝ :=
  max 1 ((∑ k : Fin K, p k * ‖W_local k - W_r‖ ^ 2) /
    (2 * ‖∑ k : Fin K, p k • (W_local k - W_r)‖ ^ 2 + ε_g))
/-- FedExP extrapolated server update `W^{r+1} = W^r + η_g^r ∑_k p_k (W_k - W^r)`. -/
def fedExPServerUpdate (p : Fin K → ℝ) (W_local : Fin K → H) (W_r : H) (ε_g : ℝ) : H :=
  W_r + fedExPScale p W_local W_r ε_g • ∑ k : Fin K, p k • (W_local k - W_r)
/-- The FedExP server scale factor satisfies `1 ≤ fedExPScale p W_local W_r ε_g`. -/
theorem one_le_fedExPScale (p : Fin K → ℝ) (W_local : Fin K → H) (W_r : H) (ε_g : ℝ) :
    1 ≤ fedExPScale p W_local W_r ε_g := le_max_left 1 _
/-- Exact norm identity and `η_g^r η E G_ssm` upper bound for FedExP server displacement. -/
theorem norm_fedExPServerUpdate_sub_le {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin K, p k = 1) {W_local : Fin K → H} {W_r : H} {ε_g η G_ssm : ℝ} {E : ℕ}
    (hLoc : ∀ k : Fin K, ‖W_local k - W_r‖ ≤ η * (E : ℝ) * G_ssm) :
    ‖fedExPServerUpdate p W_local W_r ε_g - W_r‖ =
        fedExPScale p W_local W_r ε_g * ‖∑ k : Fin K, p k • (W_local k - W_r)‖ ∧
      ‖fedExPServerUpdate p W_local W_r ε_g - W_r‖ ≤
        fedExPScale p W_local W_r ε_g * (η * (E : ℝ) * G_ssm) := by
  have hsc := zero_le_one.trans (one_le_fedExPScale p W_local W_r ε_g)
  have hEq : ‖fedExPServerUpdate p W_local W_r ε_g - W_r‖ =
      fedExPScale p W_local W_r ε_g * ‖∑ k : Fin K, p k • (W_local k - W_r)‖ := by
    rw [fedExPServerUpdate, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsc]
  exact ⟨hEq, hEq.trans_le (mul_le_mul_of_nonneg_left (weighted_sub_norm_le hp_nn hp_sum hLoc) hsc)⟩
/-- Unrolled outer momentum bound `‖diLoCoMomentum β_o Δ_seq r‖ ≤ B / (1 - β_o)`. -/
theorem norm_diLoCoMomentum_le {β_o B : ℝ} (hβ0 : 0 ≤ β_o) (hβ1 : β_o < 1) {Δ_seq : ℕ → H} {r : ℕ}
    (hΔ : ∀ j ≤ r, ‖Δ_seq j‖ ≤ B) : ‖diLoCoMomentum β_o Δ_seq r‖ ≤ B / (1 - β_o) := by
  have h1β : 0 < 1 - β_o := sub_pos.mpr hβ1
  have hB0 : 0 ≤ B := (norm_nonneg (Δ_seq 0)).trans (hΔ 0 (Nat.zero_le r))
  induction r with
  | zero => exact (hΔ 0 le_rfl).trans ((le_div_iff₀ h1β).mpr (by nlinarith))
  | succ r ih =>
    change ‖β_o • diLoCoMomentum β_o Δ_seq r + Δ_seq (r + 1)‖ ≤ B / (1 - β_o)
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hβ0]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih fun j hj ↦ hΔ j (Nat.le_succ_of_le hj)) hβ0)
      (hΔ (r + 1) le_rfl)).trans_eq (by field_simp [h1β.ne']; ring)
/-- DiLoCo-style server displacement bound `‖W^{r+1} - W^r‖ ≤ (α_o / (1 - β_o)) (η E G_ssm)`. -/
theorem norm_diLoCoServerStep_sub_le {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin K, p k = 1) {W_local : Fin K → H} {W_r : H} {Δ_seq : ℕ → H}
    {α_o β_o η G_ssm : ℝ} {E r : ℕ} (hα : 0 < α_o) (hβ0 : 0 ≤ β_o) (hβ1 : β_o < 1)
    (hΔ : ∀ j ≤ r, ‖Δ_seq j‖ ≤ η * (E : ℝ) * G_ssm)
    (hLoc : ∀ k : Fin K, ‖W_local k - W_r‖ ≤ η * (E : ℝ) * G_ssm) :
    ‖diLoCoServerStep p W_local W_r (diLoCoMomentum β_o Δ_seq r) α_o β_o - W_r‖ ≤
      (α_o / (1 - β_o)) * (η * (E : ℝ) * G_ssm) := by
  have h1β : 0 < 1 - β_o := sub_pos.mpr hβ1
  rw [diLoCoServerStep, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα.le]
  have hsum : ‖β_o • diLoCoMomentum β_o Δ_seq r + ∑ k : Fin K, p k • (W_local k - W_r)‖ ≤
      β_o * ((η * (E : ℝ) * G_ssm) / (1 - β_o)) + η * (E : ℝ) * G_ssm := by
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hβ0]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_diLoCoMomentum_le hβ0 hβ1 hΔ) hβ0)
      (weighted_sub_norm_le hp_nn hp_sum hLoc)
  exact (mul_le_mul_of_nonneg_left hsum hα.le).trans_eq (by field_simp [h1β.ne']; ring)
end NormedBaselines

section HilbertBaselines
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {D E K Ξ : ℕ}
/-- Within-round SCAFFOLD local SGD iterates with control variate `λ_c • (c_r - c k)`. -/
def scaffoldLocal (L_seq : H → SeqPair D → ℝ) (η lam_c : ℝ) (W_r c_r : H) (c : Fin K → H)
    (ω : RoundSample D E K Ξ) : ℕ → Fin K → H
  | 0 => fun _ ↦ W_r | e + 1 => fun k ↦ if he : e < E then
    let W_cur := scaffoldLocal L_seq η lam_c W_r c_r c ω e k
    W_cur - η • scaffoldDirection (miniBatchGrad L_seq W_cur (ω ⟨e, he⟩ k)) c_r (c k) lam_c
  else scaffoldLocal L_seq η lam_c W_r c_r c ω e k
/-- Local drift bound `‖scaffoldLocal ... - W_r‖ ≤ η * e * scaffoldGradBound G_ssm lam_c C_R`. -/
theorem scaffoldLocal_drift_le {L_seq : H → SeqPair D → ℝ} {η lam_c G_ssm C_R : ℝ} (hη : 0 ≤ η)
    (hlam : 0 ≤ lam_c) {W_r c_r : H} {c : Fin K → H} {ω : RoundSample D E K Ξ} {e : ℕ} (he : e ≤ E)
    {k : Fin K} (hc : ‖c_r - c k‖ ≤ C_R) (hg : ∀ e' (he' : e' < e), ‖miniBatchGrad L_seq
      (scaffoldLocal L_seq η lam_c W_r c_r c ω e' k) (ω ⟨e', he'.trans_le he⟩ k)‖ ≤ G_ssm) :
    ‖scaffoldLocal L_seq η lam_c W_r c_r c ω e k - W_r‖ ≤
      η * (e : ℝ) * scaffoldGradBound G_ssm lam_c C_R := by
  refine iter_drift_le (f := fun m ↦ scaffoldLocal L_seq η lam_c W_r c_r c ω m k) rfl
    fun e' he' ↦ ?_; have heE : e' < E := he'.trans_le he; dsimp only [scaffoldLocal]
  rw [dite_eq_left_of_eq_true (eq_true heE), sub_sub_cancel, norm_smul, Real.norm_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left (norm_scaffoldDirection_le hlam (hg e' he') hc) hη
/-- Local client drift bound `‖fedAvgRoundLocal ... e k - W_r‖ ≤ η * e * G_ssm` for FedAdam. -/
theorem fedAdam_local_drift_le {L_seq : H → SeqPair D → ℝ} {η G_ssm : ℝ} (hη : 0 ≤ η) {W_r : H}
    {ω : RoundSample D E K Ξ} {e : ℕ} (he : e ≤ E) {k : Fin K} (hg : ∀ e' (he' : e' < e),
      ‖miniBatchGrad L_seq (fedAvgRoundLocal L_seq η W_r ω e' k)
        (ω ⟨e', he'.trans_le he⟩ k)‖ ≤ G_ssm) :
    ‖fedAvgRoundLocal L_seq η W_r ω e k - W_r‖ ≤ η * (e : ℝ) * G_ssm := by
  refine iter_drift_le (f := fun m ↦ fedAvgRoundLocal L_seq η W_r ω m k)
    (by rw [fedAvgRoundLocal_eq_fedProx_zero]; rfl) fun e' he' ↦ ?_
  have heE : e' < E := he'.trans_le he
  rw [fedAvgRoundLocal_eq_fedProx_zero, fedAvgRoundLocal_eq_fedProx_zero,
    fedProxRoundLocal_succ_of_lt L_seq η 0 W_r ω heE k, zero_smul, add_zero, sub_sub_cancel,
    norm_smul, Real.norm_of_nonneg hη, ← fedAvgRoundLocal_eq_fedProx_zero]
  exact mul_le_mul_of_nonneg_left (hg e' he') hη
/-- FedDyn dynamically regularized local objective `L_k(W) - ⟪ν_k, W⟫ + (α / 2) ‖W - W_r‖²`. -/
def fedDynLocalObj {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L_k : V → ℝ) (ν_k W_r : V) (α : ℝ) (W : V) : ℝ := L_k W - ⟪ν_k, W⟫ + (α / 2) * ‖W - W_r‖ ^ 2
/-- Within-round FedDyn local SGD iterates on the dynamically regularized client objective. -/
def fedDynLocal (L_seq : H → SeqPair D → ℝ) (η α : ℝ) (W_r : H) (ν : Fin K → H)
    (ω : RoundSample D E K Ξ) : ℕ → Fin K → H
  | 0 => fun _ ↦ W_r | e + 1 => fun k ↦ if he : e < E then
    let W_cur := fedDynLocal L_seq η α W_r ν ω e k
    W_cur - η • (miniBatchGrad L_seq W_cur (ω ⟨e, he⟩ k) - ν k + α • (W_cur - W_r))
  else fedDynLocal L_seq η α W_r ν ω e k
/-- Within-round sharpness-aware FedSAM local SGD iterates. -/
def fedSAMLocal (L_seq : H → SeqPair D → ℝ) (η r_sam : ℝ) (W_r : H)
    (ω : RoundSample D E K Ξ) : ℕ → Fin K → H
  | 0 => fun _ ↦ W_r | e + 1 => fun k ↦ if he : e < E then
    let W_cur := fedSAMLocal L_seq η r_sam W_r ω e k
    W_cur - η • miniBatchGrad L_seq
      (W_cur + fedSAMPerturbation r_sam (miniBatchGrad L_seq W_cur (ω ⟨e, he⟩ k))) (ω ⟨e, he⟩ k)
  else fedSAMLocal L_seq η r_sam W_r ω e k
/-- Hilbert-space weighted variance decomposition when `∑_k p_k = 1`. -/
theorem weighted_variance_identity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : Fin K → ℝ} (hp_sum : ∑ k : Fin K, p k = 1) (W_local : Fin K → V) (W_r : V) :
    ∑ k : Fin K, p k * ‖W_local k - W_r‖ ^ 2 =
      ∑ k : Fin K, p k * ‖W_local k - ∑ j : Fin K, p j • W_local j‖ ^ 2 +
        ‖∑ k : Fin K, p k • (W_local k - W_r)‖ ^ 2 := by
  set W_bar : V := ∑ j : Fin K, p j • W_local j
  have hbar_sub : ∑ k : Fin K, p k • (W_local k - W_r) = W_bar - W_r := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum, one_smul, W_bar]
  have hcenter : ∑ k : Fin K, p k • (W_local k - W_bar) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum, one_smul, W_bar,
      sub_self]
  have hexp : ∀ k : Fin K, ‖W_local k - W_r‖ ^ 2 = ‖W_local k - W_bar‖ ^ 2 +
      2 * ⟪W_local k - W_bar, W_bar - W_r⟫ + ‖W_bar - W_r‖ ^ 2 := fun k ↦ by
    rw [show W_local k - W_r = (W_local k - W_bar) + (W_bar - W_r) by abel]
    simpa [add_assoc] using @norm_add_sq_real V _ _ (W_local k - W_bar) (W_bar - W_r)
  simp_rw [hexp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul, hbar_sub]
  have hcross : ∑ k : Fin K, p k * (2 * ⟪W_local k - W_bar, W_bar - W_r⟫) = 0 := by
    rw [show (∑ k : Fin K, p k * (2 * ⟪W_local k - W_bar, W_bar - W_r⟫)) =
        2 * ∑ k : Fin K, ⟪p k • (W_local k - W_bar), W_bar - W_r⟫ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left]; ring,
      ← sum_inner, hcenter, inner_zero_left, mul_zero]
  linarith
/-- Activation characterization `1 < fedExPScale p W_local W_r ε_g` when `∑ p = 1` and `0 < ε_g`. -/
theorem one_lt_fedExPScale_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : Fin K → ℝ} (hp_sum : ∑ k : Fin K, p k = 1) (W_local : Fin K → V) (W_r : V) {ε_g : ℝ}
    (hε : 0 < ε_g) : 1 < fedExPScale p W_local W_r ε_g ↔
      ∑ k : Fin K, p k * ‖W_local k - ∑ j : Fin K, p j • W_local j‖ ^ 2 >
        ‖∑ k : Fin K, p k • (W_local k - W_r)‖ ^ 2 + ε_g := by
  have hden : 0 < 2 * ‖∑ k : Fin K, p k • (W_local k - W_r)‖ ^ 2 + ε_g := by positivity
  rw [fedExPScale, lt_max_iff, lt_self_iff_false, false_or, one_lt_div hden,
    weighted_variance_identity hp_sum W_local W_r]; constructor <;> intro h <;> linarith
/-- At `β_o = 0` and `α_o = 1`, `diLoCoServerStep` equals `fedAvgRoundAgg` when `∑_k p_k = 1`. -/
theorem diLoCoServerStep_zero_one_eq_fedAvgRoundAgg {p : Fin K → ℝ} (hp_sum : ∑ k : Fin K, p k = 1)
    (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W_r m_r : H) (ω : RoundSample D E K Ξ) :
    diLoCoServerStep p (fedAvgRoundLocal L_seq η W_r ω E) W_r m_r 1 0 =
      fedAvgRoundAgg p L_seq η W_r ω := by
  rw [diLoCoServerStep, fedAvgRoundAgg_def, zero_smul, zero_add, one_smul]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum, one_smul, add_sub_cancel]
end HilbertBaselines

section SSMBaselines
variable {N D E K Ξ : ℕ}
/-- Corrected SCAFFOLD client-disagreement supremum `Γ_{SCAF,R}²` over `𝓝_R(W_ref)`. -/
def scaffoldGammaSq (p : Fin K → ℝ) (L_client : Fin K → SSMWeights N D → ℝ) (lam_c : ℝ)
    (c_r : SSMWeights N D) (c : Fin K → SSMWeights N D) (W_ref : SSMWeights N D) (R : ℝ) : ℝ :=
  sSup ((fun W ↦ ∑ k : Fin K, p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W +
    lam_c • (c_r - c k)‖ ^ 2) '' localNeighborhood W_ref R)
/-- Under exact control `c_r - c_k = -(1 / λ_c) • (∇ L_k W - ∇ f W)`, `scaffoldGammaSq = 0`. -/
theorem scaffoldGammaSq_eq_zero_of_exact_control {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k)
    {L_client : Fin K → SSMWeights N D → ℝ} {lam_c : ℝ} (hlam : lam_c ≠ 0)
    {c_r : SSMWeights N D} {c : Fin K → SSMWeights N D} {W_ref : SSMWeights N D} {R : ℝ}
    (hR : 0 ≤ R) (hExact : ∀ W ∈ localNeighborhood W_ref R, ∀ k : Fin K,
      c_r - c k = -(1 / lam_c) • (∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W)) :
    scaffoldGammaSq p L_client lam_c c_r c W_ref R = 0 ∧
      scaffoldGammaSq p L_client lam_c c_r c W_ref R ≤ ssmGammaSq p L_client W_ref R := by
  have hterm : ∀ W ∈ localNeighborhood W_ref R, ∑ k : Fin K, p k *
      ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W + lam_c • (c_r - c k)‖ ^ 2 = 0 :=
    fun W hW ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [hExact W hW k, smul_smul, mul_neg, mul_one_div_cancel hlam, neg_one_smul, add_neg_cancel,
        norm_zero, zero_pow two_ne_zero, mul_zero]
  have h0 : scaffoldGammaSq p L_client lam_c c_r c W_ref R = 0 := by
    rw [scaffoldGammaSq, show ((fun W ↦ ∑ k : Fin K, p k * ‖∇ (L_client k) W -
        ∇ (federatedGlobalObj p L_client) W + lam_c • (c_r - c k)‖ ^ 2) ''
        localNeighborhood W_ref R) = {0} from Set.ext fun y ↦ ⟨(by
      rintro ⟨W, hW, rfl⟩; exact hterm W hW), (by
      rintro rfl; exact ⟨W_ref, by simp [hR], hterm W_ref (by simp [hR])⟩)⟩, csSup_singleton]
  exact ⟨h0, h0.symm ▸ ssmGammaSq_nonneg hp_nn L_client W_ref hR⟩
/-- FedAdam coordinatewise second-moment moving average `v^r` on `SSMWeights N D`. -/
def fedAdamSecondMoment (β_2 : ℝ) (v_0 : SSMWeights N D) (Δ_seq : ℕ → SSMWeights N D) :
    ℕ → SSMWeights N D
  | 0 => v_0 | r + 1 => WithLp.toLp 2 fun i ↦
      β_2 * (fedAdamSecondMoment β_2 v_0 Δ_seq r).ofLp i + (1 - β_2) * (Δ_seq r).ofLp i ^ 2
/-- Coordinatewise adaptive FedAdam server update `W_i^r + α_s m_i^r / (√v_i^r + τ_s)`. -/
def fedAdamServerStep (W_r m_r v_r : SSMWeights N D) (α_s τ_s : ℝ) : SSMWeights N D :=
  WithLp.toLp 2 fun i ↦ (W_r).ofLp i + α_s * (m_r.ofLp i) / (Real.sqrt (v_r.ofLp i) + τ_s)
/-- Coordinatewise nonnegativity of `fedAdamSecondMoment` for `0 ≤ β_2 ≤ 1` and `0 ≤ v_0`. -/
theorem fedAdamSecondMoment_nonneg {β_2 : ℝ} (hβ0 : 0 ≤ β_2) (hβ1 : β_2 ≤ 1)
    {v_0 : SSMWeights N D} (hv0 : ∀ i, 0 ≤ v_0.ofLp i) (Δ_seq : ℕ → SSMWeights N D)
    (r : ℕ) (i : SSMBlockIdx N D) : 0 ≤ (fedAdamSecondMoment β_2 v_0 Δ_seq r).ofLp i := by
  induction r with
  | zero => exact hv0 i
  | succ r ih =>
    exact add_nonneg (mul_nonneg hβ0 ih) (mul_nonneg (sub_nonneg.mpr hβ1) (sq_nonneg _))
/-- Coarse FedAdam server step bound `‖fedAdamServerStep ... - W_r‖ ≤ (|α_s| / τ_s) * ‖m_r‖`. -/
theorem norm_fedAdamServerStep_sub_le (W_r m_r v_r : SSMWeights N D) (α_s : ℝ) {τ_s : ℝ}
    (hτ : 0 < τ_s) : ‖fedAdamServerStep W_r m_r v_r α_s τ_s - W_r‖ ≤ (|α_s| / τ_s) * ‖m_r‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg (abs_nonneg _) hτ.le)
    (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hden : τ_s ≤ Real.sqrt (v_r.ofLp i) + τ_s := by linarith [Real.sqrt_nonneg (v_r.ofLp i)]
  have hcoord : ‖(fedAdamServerStep W_r m_r v_r α_s τ_s - W_r).ofLp i‖ ≤
      (|α_s| / τ_s) * ‖m_r.ofLp i‖ := by
    change |W_r.ofLp i + α_s * m_r.ofLp i / (Real.sqrt (v_r.ofLp i) + τ_s) - W_r.ofLp i| ≤
      (|α_s| / τ_s) * |m_r.ofLp i|
    rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos (hτ.trans_le hden), mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (abs_nonneg _) hτ hden)
      (abs_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hcoord 2).trans_eq (mul_pow _ _ 2)
/-- Norm-preserving coordinate-permutation alignment map on `SSMWeights N D`. -/
def permAlign (σ : Equiv.Perm (SSMBlockIdx N D)) : SSMWeights N D ≃ₗᵢ[ℝ] SSMWeights N D where
  toFun W := WithLp.toLp 2 fun i ↦ W.ofLp (σ.symm i); map_add' _ _ := (by ext i; rfl)
  map_smul' _ _ := (by ext i; rfl); invFun W := WithLp.toLp 2 fun i ↦ W.ofLp (σ i)
  left_inv W := (by ext i; simp); right_inv W := (by ext i; simp)
  norm_map' W := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp σ.symm fun j ↦ ‖W.ofLp j‖ ^ 2
/-- FedAlign server aggregation `∑_{k=1}^K p_k • Align k (W_local k)` on `SSMWeights N D`. -/
def fedAlignAgg (p : Fin K → ℝ) (Align : Fin K → (SSMWeights N D ≃ₗᵢ[ℝ] SSMWeights N D))
    (W_local : Fin K → SSMWeights N D) : SSMWeights N D := ∑ k : Fin K, p k • Align k (W_local k)
/-- Distance preservation `‖Align k W_k - Align k W_r‖ = ‖W_k - W_r‖` under norm-preserving maps. -/
theorem norm_fedAlign_sub_eq (Align : Fin K → (SSMWeights N D ≃ₗᵢ[ℝ] SSMWeights N D))
    (k : Fin K) (W_k W_r : SSMWeights N D) :
    ‖Align k W_k - Align k W_r‖ = ‖W_k - W_r‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
/-- FedDyn dynamically corrected client-disagreement supremum `Γ_{dyn,R}²` over `𝓝_R(W_ref)`. -/
def fedDynGammaSq (p : Fin K → ℝ) (L_client : Fin K → SSMWeights N D → ℝ)
    (ν : Fin K → SSMWeights N D) (W_ref : SSMWeights N D) (R : ℝ) : ℝ :=
  let ν_bar := ∑ j : Fin K, p j • ν j
  sSup ((fun W ↦ ∑ k : Fin K, p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W -
    (ν k - ν_bar)‖ ^ 2) '' localNeighborhood W_ref R)
/-- Damped local displacement bound `‖fedDynLocal ... e k - W_r‖ ≤ fedDynRadius` on `𝓝_R(W_r)`. -/
theorem fedDynLocal_norm_sub_le {L_seq : SSMWeights N D → SeqPair D → ℝ} {η α R G_ssm C_nu : ℝ}
    (hη : 0 < η) (hα : 0 < α) (hηα : η * α ≤ 1) {W_r : SSMWeights N D}
    {ν : Fin K → SSMWeights N D} {ω : RoundSample D E K Ξ} {e : ℕ} (he : e ≤ E) {k : Fin K}
    (hν : ‖ν k‖ ≤ C_nu)
    (hNbhd : ∀ e' ≤ e, fedDynLocal L_seq η α W_r ν ω e' k ∈ localNeighborhood W_r R)
    (hg : ∀ W ∈ localNeighborhood W_r R, ∀ e' : Fin E, ‖miniBatchGrad L_seq W (ω e' k)‖ ≤ G_ssm) :
    ‖fedDynLocal L_seq η α W_r ν ω e k - W_r‖ ≤ fedDynRadius R G_ssm C_nu α η E := by
  have hgeom : ∀ m ≤ e, ‖fedDynLocal L_seq η α W_r ν ω m k - W_r‖ ≤
      ((G_ssm + C_nu) / α) * (1 - (1 - η * α) ^ m) := fun m hm ↦ by
    induction m with
    | zero => simp [fedDynLocal]
    | succ m ih =>
      have hmE : m < E := Nat.lt_of_succ_le (hm.trans he)
      have hg_m := (norm_sub_le _ _).trans
        (add_le_add (hg _ (hNbhd m (Nat.le_of_succ_le hm)) ⟨m, hmE⟩) hν)
      rw [show fedDynLocal L_seq η α W_r ν ω (m + 1) k - W_r = (1 - η * α) •
          (fedDynLocal L_seq η α W_r ν ω m k - W_r) - η • (miniBatchGrad L_seq
          (fedDynLocal L_seq η α W_r ν ω m k) (ω ⟨m, hmE⟩ k) - ν k) by
        dsimp only [fedDynLocal]; rw [dite_eq_left_of_eq_true (eq_true hmE)]; module]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hη.le]
      exact (add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) (by linarith))
        (mul_le_mul_of_nonneg_left hg_m hη.le)).trans_eq (by field_simp [hα.ne']; ring)
  rw [fedDynRadius]; refine le_min (mem_localNeighborhood_iff.mp (hNbhd e le_rfl)) ?_
  by_cases hE0 : E = 0; · subst hE0; rw [Nat.eq_zero_of_le_zero he]; simp [fedDynLocal]
  · have h0E : 0 < E := Nat.pos_of_ne_zero hE0
    have hGC : 0 ≤ G_ssm + C_nu := by
      linarith [hg W_r (hNbhd 0 (Nat.zero_le e)) ⟨0, h0E⟩,
        norm_nonneg (miniBatchGrad L_seq W_r (ω ⟨0, h0E⟩ k)), norm_nonneg (ν k)]
    refine (hgeom e le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hGC hα.le))
    linarith [pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - η * α) (by nlinarith : 1 - η * α ≤ 1) he]
/-- Perturbed evaluation point `W + fedSAMPerturbation r_sam g` lies in `𝓝_{R + r_sam}(W_r)`. -/
theorem fedSAMPerturbation_mem_localNeighborhood {W_r W g : SSMWeights N D} {R r_sam : ℝ}
    (hr : 0 ≤ r_sam) (hW : W ∈ localNeighborhood W_r R) :
    W + fedSAMPerturbation r_sam g ∈ localNeighborhood W_r (R + r_sam) := by
  rw [mem_localNeighborhood_iff, add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add (mem_localNeighborhood_iff.mp hW)
    (norm_fedSAMPerturbation_le hr g))
end SSMBaselines

section FedSAMBounds
variable {N D E K Ξ : ℕ} {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
  {Z : Set (SeqPair D)} {W_r : SSMWeights N D}
  {η R r_sam γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ} (hr : 0 ≤ r_sam) (hγ : 0 < γ) (hδ : 0 < δ)
  (hStab : localNeighborhood W_r (R + r_sam) ⊆ ssmStabilitySet N D γ δ Z)
  (hLoss : ∀ U ∈ localNeighborhood W_r (R + r_sam), SingleLayerLossRegularity ell Z U L_ell H_ell)
  (hIn : SeqTokenNormLe Z L_x)
  (hMD : ∀ U ∈ localNeighborhood W_r (R + r_sam), (wDelta U).l2OpNorm ≤ M_Delta)
  (hMB : ∀ U ∈ localNeighborhood W_r (R + r_sam), (wB U).l2OpNorm ≤ M_B)
  (hMC : ∀ U ∈ localNeighborhood W_r (R + r_sam), (wC U).l2OpNorm ≤ M_C)
  (hMA : ∀ U ∈ localNeighborhood W_r (R + r_sam), ‖vecA U‖ ≤ M_A)
include hr hγ hδ hStab hLoss hIn hMD hMB hMC hMA
/-- Local displacement bound `‖fedSAMLocal ... e k - W_r‖ ≤ η * e * G_{SSM,R+r_sam}`. -/
theorem fedSAMLocal_drift_le (hΞ : 1 ≤ Ξ) (hη : 0 ≤ η) {ω : RoundSample D E K Ξ} {e : ℕ}
    (he : e ≤ E) {k : Fin K} (hBatch : ∀ e' : Fin E, ∀ i : Fin Ξ, ω e' k i ∈ Z)
    (hLoc : ∀ e' < e, fedSAMLocal (ssmSeqLoss ell) η r_sam W_r ω e' k ∈ localNeighborhood W_r R) :
    ‖fedSAMLocal (ssmSeqLoss ell) η r_sam W_r ω e k - W_r‖ ≤
      η * (e : ℝ) * ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ)) := by
  refine iter_drift_le (f := fun m ↦ fedSAMLocal (ssmSeqLoss ell) η r_sam W_r ω m k) rfl
    fun e' he' ↦ ?_; have heE : e' < E := he'.trans_le he
  have hpert := fedSAMPerturbation_mem_localNeighborhood (g := miniBatchGrad (ssmSeqLoss ell)
    (fedSAMLocal (ssmSeqLoss ell) η r_sam W_r ω e' k) (ω ⟨e', heE⟩ k)) hr (hLoc e' he')
  dsimp only [fedSAMLocal]
  rw [dite_eq_left_of_eq_true (eq_true heE), sub_sub_cancel, norm_smul, Real.norm_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left (miniBatchGrad_norm_le (L_seq := ssmSeqLoss ell) hΞ fun i ↦
    ssm_seq_grad_le_ssmGradMomentConst hγ hδ hStab hLoss hIn hMD hMB hMC hMA hpert
      (hBatch ⟨e', heE⟩ i)) hη
/-- Sequence-gradient perturbation bound `‖∇ 𝓛^S(W + u; ξ) - ∇ 𝓛^S(W; ξ)‖ ≤ L_{SSM,R+r} * r`. -/
theorem fedSAM_seq_grad_perturbation_le {W g : SSMWeights N D} {ξ : SeqPair D} (hξ : ξ ∈ Z)
    (hW : W ∈ localNeighborhood W_r R) :
    ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) (W + fedSAMPerturbation r_sam g) -
        ∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ≤
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) * r_sam := by
  have hW_exp := localNeighborhood_subset_of_le W_r (by linarith : R ≤ R + r_sam) hW
  have hL0 := ssmSmoothConst_nonneg (ρ := Real.exp (-γ * δ)) N D
    ((Matrix.l2OpNorm_nonneg _).trans (hMD W hW_exp)) ((Matrix.l2OpNorm_nonneg _).trans
    (hMB W hW_exp)) ((Matrix.l2OpNorm_nonneg _).trans (hMC W hW_exp)) ((norm_nonneg _).trans
    (hMA W hW_exp)) (hLoss W hW_exp).1.le (hLoss W hW_exp).2.1.le hIn.1.le (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by nlinarith))
  refine (ssmSeqLoss_grad_lipschitz hγ hδ hStab hLoss hIn hMD hMB hMC hMA hξ
    (fedSAMPerturbation_mem_localNeighborhood (g := g) hr hW) hW_exp).trans ?_
  rw [add_sub_cancel_left]; exact mul_le_mul_of_nonneg_left (norm_fedSAMPerturbation_le hr g) hL0
/-- Single-step difference between FedSAM and standard SGD is at most `η * L_{SSM,R+r} * r`. -/
theorem fedSAM_single_step_diff_le {W : SSMWeights N D} {batch : MiniBatch D Ξ} (hΞ : 1 ≤ Ξ)
    (hη : 0 ≤ η) (hBatch : ∀ i : Fin Ξ, batch i ∈ Z) (hW : W ∈ localNeighborhood W_r R) :
    let u := fedSAMPerturbation r_sam (miniBatchGrad (ssmSeqLoss ell) W batch)
    ‖(W - η • miniBatchGrad (ssmSeqLoss ell) (W + u) batch) -
        (W - η • miniBatchGrad (ssmSeqLoss ell) W batch)‖ ≤
      η * ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) * r_sam := by
  intro u; have hΞ_pos : (0 : ℝ) < Ξ := Nat.cast_pos.mpr (by omega)
  rw [show (W - η • miniBatchGrad (ssmSeqLoss ell) (W + u) batch) -
      (W - η • miniBatchGrad (ssmSeqLoss ell) W batch) = -(η • (miniBatchGrad (ssmSeqLoss ell)
      (W + u) batch - miniBatchGrad (ssmSeqLoss ell) W batch)) by module,
    norm_neg, norm_smul, Real.norm_of_nonneg hη, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hη
  rw [miniBatchGrad_def, miniBatchGrad_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    fedSAM_seq_grad_perturbation_le hr hγ hδ hStab hLoss hIn hMD hMB hMC hMA (hBatch i) hW))
    (by positivity)).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul, hΞ_pos.ne']
end FedSAMBounds

/-! ### Appendix F: Model Merging with Selective SSMs -/
/-- Expert task vector `T_m = W_m - W0`. -/
def taskVector {H : Type*} [AddCommGroup H] (W_m W0 : H) : H := W_m - W0
section MergingOperators
variable {H : Type*} [AddCommGroup H] [Module ℝ H] {M : ℕ}
/-- Weighted parameter-averaging merge operator `W_{avg} = ∑_{m=1}^M p_m W_m`. -/
def weightedMerge (p : Fin M → ℝ) (W_exp : Fin M → H) : H := ∑ m : Fin M, p m • W_exp m
/-- Normalized Task Arithmetic merge operator. -/
def taskArithmeticMerge (p : Fin M → ℝ) (W0 : H) (W_exp : Fin M → H) (lam_ta : ℝ) : H :=
  W0 + lam_ta • ∑ m : Fin M, p m • taskVector (W_exp m) W0
/-- At `lam_ta = 1` with `∑_m p_m = 1`, `weightedMerge` equals `taskArithmeticMerge`. -/
theorem weightedMerge_eq_taskArithmeticMerge_one {p : Fin M → ℝ} (hp_sum : ∑ m : Fin M, p m = 1)
    (W0 : H) (W_exp : Fin M → H) : weightedMerge p W_exp = taskArithmeticMerge p W0 W_exp 1 := by
  rw [weightedMerge, taskArithmeticMerge, one_smul]
  simp only [taskVector, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum,
    one_smul, add_sub_cancel]
end MergingOperators

/-- Weighted parameter merging of `E`-step SGD experts equals 1-round (`T = 1`) `fedAvgGlobal`. -/
theorem weightedMerge_eq_one_round_fedAvgGlobal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D E M Ξ : ℕ} (p : Fin M → ℝ)
    (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W0 : H) (ω : TrajectorySample D 1 E M Ξ) :
    weightedMerge p (fun m ↦ fedAvgLocal p L_seq η W0 ω ⟨0, Nat.zero_lt_one⟩ E m) =
      fedAvgGlobal p L_seq η W0 ω 1 := by
  rw [weightedMerge, fedAvgGlobal_eq_fedProx_zero,
    fedProxGlobal_succ_of_lt p L_seq η 0 W0 ω Nat.zero_lt_one, fedProxRoundAgg_def]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [fedAvgLocal_eq_fedProx_zero, fedProxLocal_def, fedProxGlobal_zero]

/-- Displacement bound and `localNeighborhood` preservation for `weightedMerge` and
`taskArithmeticMerge` when `0 ≤ lam_ta ≤ 1`. -/
theorem taskArithmeticMerge_mem_localNeighborhood {N D M : ℕ} {p : Fin M → ℝ}
    (hp_nn : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin M, p m = 1) {W0 : SSMWeights N D}
    {W_exp : Fin M → SSMWeights N D} {R lam_ta : ℝ} (hlam0 : 0 ≤ lam_ta) (hlam1 : lam_ta ≤ 1)
    (hExp : ∀ m : Fin M, W_exp m ∈ localNeighborhood W0 R) :
    ‖weightedMerge p W_exp - W0‖ ≤ ∑ m : Fin M, p m * ‖W_exp m - W0‖ ∧
      weightedMerge p W_exp ∈ localNeighborhood W0 R ∧
      taskArithmeticMerge p W0 W_exp lam_ta ∈ localNeighborhood W0 R := by
  have havg : ‖weightedMerge p W_exp - W0‖ ≤ ∑ m : Fin M, p m * ‖W_exp m - W0‖ := by
    rw [weightedMerge_eq_taskArithmeticMerge_one hp_sum W0 W_exp, taskArithmeticMerge, one_smul,
      add_sub_cancel_left]
    exact (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun m _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hp_nn m), taskVector]
  have hsumR : ∑ m : Fin M, p m * ‖W_exp m - W0‖ ≤ R :=
    (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hExp m) (hp_nn m)).trans_eq
      (by rw [← Finset.sum_mul, hp_sum, one_mul])
  have hTbar : ‖∑ m : Fin M, p m • taskVector (W_exp m) W0‖ ≤ R :=
    weighted_sub_norm_le hp_nn hp_sum hExp
  refine ⟨havg, havg.trans hsumR, mem_localNeighborhood_iff.mpr ?_⟩
  rw [taskArithmeticMerge, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam0]
  have h0R : 0 ≤ R := (norm_nonneg _).trans hTbar
  exact (mul_le_mul_of_nonneg_left hTbar hlam0).trans (by nlinarith)

/-- Product-neighborhood preservation for `weightedMerge` and `taskArithmeticMerge`
(`0 ≤ lam_ta ≤ 1`) in `multiLayerNeighborhood W0 R_vec`. -/
theorem taskArithmeticMerge_mem_multiLayerNeighborhood {Q N D M : ℕ} {p : Fin M → ℝ}
    (hp_nn : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin M, p m = 1) {W0 : MultiLayerSSMWeights Q N D}
    {W_exp : Fin M → MultiLayerSSMWeights Q N D} {R_vec : Fin Q → ℝ} {lam_ta : ℝ}
    (hR : ∀ q, 0 ≤ R_vec q) (hlam0 : 0 ≤ lam_ta) (hlam1 : lam_ta ≤ 1)
    (hExp : ∀ m : Fin M, W_exp m ∈ multiLayerNeighborhood W0 R_vec) :
    weightedMerge p W_exp ∈ multiLayerNeighborhood W0 R_vec ∧
      taskArithmeticMerge p W0 W_exp lam_ta ∈ multiLayerNeighborhood W0 R_vec := by
  have hw : weightedMerge p W_exp ∈ multiLayerNeighborhood W0 R_vec := fun q ↦ by
    rw [show (weightedMerge p W_exp).ofLp q = weightedMerge p (fun m ↦ (W_exp m).ofLp q) by
      ext idx; simp [weightedMerge]]
    exact (taskArithmeticMerge_mem_localNeighborhood hp_nn hp_sum zero_le_one le_rfl
      fun m ↦ hExp m q).2.1
  refine ⟨hw, ?_⟩
  rw [show taskArithmeticMerge p W0 W_exp lam_ta = (1 - lam_ta) • W0 + lam_ta •
      weightedMerge p W_exp by rw [weightedMerge_eq_taskArithmeticMerge_one hp_sum W0 W_exp,
        taskArithmeticMerge, taskArithmeticMerge, one_smul]; module]
  exact convex_multiLayerNeighborhood W0 R_vec (mem_multiLayerNeighborhood_iff.mpr fun q ↦
    by simp [hR q]) hw (sub_nonneg.mpr hlam1) hlam0 (by ring)

section SingleLayerMerging
variable {N D M : ℕ} {p : Fin M → ℝ} (hp_nn : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin M, p m = 1)
  {P : Fin M → Measure (SeqPair D)} [∀ m, IsProbabilityMeasure (P m)]
  {Z : Set (SeqPair D)} (hZ : ∀ m, P m Zᶜ = 0)
  {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
  {L_client : Fin M → SSMWeights N D → ℝ} {W0 : SSMWeights N D}
  {R γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ} (hR : 0 ≤ R) (hγ : 0 < γ) (hδ : 0 < δ)
  (hNbhd : localNeighborhood W0 R ⊆ ssmStabilitySet N D γ δ Z)
  (hLoss : ∀ W ∈ localNeighborhood W0 R, SingleLayerLossRegularity ell Z W L_ell H_ell)
  (hIn : SeqTokenNormLe Z L_x) (hMD : ∀ W ∈ localNeighborhood W0 R, (wDelta W).l2OpNorm ≤ M_Delta)
  (hMB : ∀ W ∈ localNeighborhood W0 R, (wB W).l2OpNorm ≤ M_B)
  (hMC : ∀ W ∈ localNeighborhood W0 R, (wC W).l2OpNorm ≤ M_C)
  (hMA : ∀ W ∈ localNeighborhood W0 R, ‖vecA W‖ ≤ M_A)
  (hUnbiased : ∀ m, UnbiasedGradOn (ssmSeqLoss ell) (P m) (L_client m) (localNeighborhood W0 R))
include hp_nn hp_sum hZ hR hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hUnbiased
/-- Single-layer SSM local merged-loss bound. -/
theorem ssm_merging_local_loss_control {W_merge : SSMWeights N D}
    (hMerge : W_merge ∈ localNeighborhood W0 R) :
    federatedGlobalObj p L_client W_merge ≤ federatedGlobalObj p L_client W0 +
      ⟪∇ (federatedGlobalObj p L_client) W0, W_merge - W0⟫ +
      (ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) / 2) *
        ‖W_merge - W0‖ ^ 2 :=
  lipschitz_smooth_descent (convex_localNeighborhood W0 R)
    (mem_localNeighborhood_iff.mpr (by simp [hR])) hMerge
    (fun U hU ↦ (gradient_federatedGlobalObj p fun m ↦ (hUnbiased m U hU).1).1)
    fun _ hU₁ _ hU₂ ↦ federatedGlobalObj_ssm_smoothness hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA
      hp_nn hp_sum hZ hUnbiased hU₁ hU₂
/-- Explicit `lam_ta` / `lam_ta ^ 2` quadratic Task Arithmetic local loss upper bound. -/
theorem taskArithmeticMerge_loss_bound {W_exp : Fin M → SSMWeights N D} {lam_ta : ℝ}
    (hlam0 : 0 ≤ lam_ta) (hlam1 : lam_ta ≤ 1)
    (hExp : ∀ m : Fin M, W_exp m ∈ localNeighborhood W0 R) :
    let T_bar := ∑ m : Fin M, p m • taskVector (W_exp m) W0
    federatedGlobalObj p L_client (taskArithmeticMerge p W0 W_exp lam_ta) ≤
      federatedGlobalObj p L_client W0 +
        lam_ta * ⟪∇ (federatedGlobalObj p L_client) W0, T_bar⟫ +
        (ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) / 2) *
          lam_ta ^ 2 * ‖T_bar‖ ^ 2 := by
  intro T_bar
  have hb := ssm_merging_local_loss_control hp_nn hp_sum hZ hR hγ hδ hNbhd hLoss hIn hMD hMB hMC
    hMA hUnbiased (taskArithmeticMerge_mem_localNeighborhood hp_nn hp_sum hlam0 hlam1 hExp).2.2
  rw [show taskArithmeticMerge p W0 W_exp lam_ta - W0 = lam_ta • T_bar by
      rw [taskArithmeticMerge, add_sub_cancel_left],
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg hlam0, mul_pow] at hb
  linarith
end SingleLayerMerging

/-- Multi-layer SSM local merged-loss bound. -/
theorem multilayer_ssm_merging_local_loss_control {Q N D M : ℕ} {p : Fin M → ℝ}
    (hp_nn : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin M, p m = 1)
    {P : Fin M → Measure (SeqPair D)} [∀ m, IsProbabilityMeasure (P m)]
    {Z : Set (SeqPair D)} (hZ : ∀ m, P m Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin M → MultiLayerSSMWeights Q N D → ℝ} {W0 W_merge : MultiLayerSSMWeights Q N D}
    {R_vec M_Delta M_B M_C M_A L_x γ δ : Fin Q → ℝ} {L_ell H_ell : ℝ}
    (hR : ∀ q, 0 ≤ R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    (hNbhd : multiLayerNeighborhood W0 R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z)
    (hLoss : ∀ W ∈ multiLayerNeighborhood W0 R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell)
    (hIn : ∀ W ∈ multiLayerNeighborhood W0 R_vec, LayerTokenNormLe Z W L_x)
    (hMD : ∀ W ∈ multiLayerNeighborhood W0 R_vec, ∀ q, (wDelta (W.ofLp q)).l2OpNorm ≤ M_Delta q)
    (hMB : ∀ W ∈ multiLayerNeighborhood W0 R_vec, ∀ q, (wB (W.ofLp q)).l2OpNorm ≤ M_B q)
    (hMC : ∀ W ∈ multiLayerNeighborhood W0 R_vec, ∀ q, (wC (W.ofLp q)).l2OpNorm ≤ M_C q)
    (hMA : ∀ W ∈ multiLayerNeighborhood W0 R_vec, ∀ q, ‖vecA (W.ofLp q)‖ ≤ M_A q)
    (hUnbiased : ∀ m, UnbiasedGradOn (multiLayerSeqLoss ell) (P m) (L_client m)
      (multiLayerNeighborhood W0 R_vec)) (hMerge : W_merge ∈ multiLayerNeighborhood W0 R_vec) :
    federatedGlobalObj p L_client W_merge ≤ federatedGlobalObj p L_client W0 +
      ⟪∇ (federatedGlobalObj p L_client) W0, W_merge - W0⟫ +
      (multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ / 2) *
        ‖W_merge - W0‖ ^ 2 :=
  lipschitz_smooth_descent (convex_multiLayerNeighborhood W0 R_vec)
    (mem_multiLayerNeighborhood_iff.mpr fun q ↦ by simp [hR q]) hMerge
    (fun U hU ↦ (gradient_federatedGlobalObj p fun m ↦ (hUnbiased m U hU).1).1)
    fun _ hU₁ _ hU₂ ↦ federatedGlobalObj_multilayer_smoothness hγ hδ hNbhd hLoss hIn hMD hMB hMC
      hMA hp_nn hp_sum hZ hUnbiased hU₁ hU₂

/-! ### Intended-Domain Joint Non-Vacuity Witness -/
section NonVacuity
private local instance instMeasurableSingletonClassSeqPair {D : ℕ} :
    MeasurableSingletonClass (SeqPair D) :=
  ⟨fun ξ ↦ ⟨{seqPairEquivSigma D ξ}, MeasurableSpace.measurableSet_iInf.mpr fun S ↦ by
      change MeasurableSet (Sigma.mk S ⁻¹' {seqPairEquivSigma D ξ})
      by_cases hS : S = ξ.len
      · subst hS; rw [show Sigma.mk ξ.len ⁻¹' {seqPairEquivSigma D ξ} = {(ξ.inputs, ξ.targets)} by
          ext p; simp [seqPairEquivSigma]]; exact measurableSet_singleton _
      · rw [show Sigma.mk S ⁻¹' {seqPairEquivSigma D ξ} = ∅ by ext p; simp [seqPairEquivSigma, hS]]
        exact MeasurableSet.empty,
    by ext ξ'; simp [(seqPairEquivSigma D).injective.eq_iff]⟩⟩
/-- First standard basis token `(1, 0) ∈ ℝ²` for the non-vacuity instance. -/
def nvVec0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
/-- Second standard basis token `(0, 1) ∈ ℝ²` for the non-vacuity instance. -/
def nvVec1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 0 else 1
/-- First client sequence pair (`S = 2`, non-zero inputs `nvVec0`). -/
def nvSeq0 : SeqPair 2 := ⟨2, fun _ ↦ nvVec0, fun _ ↦ nvVec0⟩
/-- Second distinct client sequence pair (`S = 2`, non-zero inputs `nvVec1`). -/
def nvSeq1 : SeqPair 2 := ⟨2, fun _ ↦ nvVec1, fun _ ↦ 0⟩
/-- Admissible sequence set `Z = {nvSeq0, nvSeq1}`. -/
def nvZ : Set (SeqPair 2) := {nvSeq0, nvSeq1}
/-- Uniform two-client aggregation weights `p_k = 1 / 2` (`K = 2`). -/
def nvWeights : Fin 2 → ℝ := fun _ ↦ 1 / 2
/-- Heterogeneous two-client Dirac distributions `P_0 = δ_{nvSeq0}`, `P_1 = δ_{nvSeq1}`. -/
def nvClientMeasure (k : Fin 2) : Measure (SeqPair 2) :=
  Measure.dirac (if k = 0 then nvSeq0 else nvSeq1)
/-- Quadratic token loss `ℓ_t(y, y*) = (1 / 2) ‖y - y*‖²` on `ℝ²`. -/
def nvEll : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ y y_star ↦ (1 / 2) * ‖y - y_star‖ ^ 2
/-- Non-degenerate initial SSM weight `W0` (`N = 2, D = 2`, `W_B = W_C = I_2`, `A = (-2, -2)`). -/
def nvW0 : SSMWeights 2 2 := mkSSMWeights 0 1 1 (WithLp.toLp 2 fun _ ↦ (-2 : ℝ))
/-- Positive Softplus stability margin `δ = log(1 + exp(-1)) > 0`. -/
def nvDelta : ℝ := Real.log (1 + Real.exp (-1))
/-- Definitional unfolding of `nvVec0`. -/
theorem nvVec0_def : nvVec0 = WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else 0 := rfl
/-- Definitional unfolding of `nvVec1`. -/
theorem nvVec1_def : nvVec1 = WithLp.toLp 2 fun i ↦ if i = 0 then (0 : ℝ) else 1 := rfl
/-- Definitional unfolding of `nvSeq0`. -/
theorem nvSeq0_def : nvSeq0 = ⟨2, fun _ ↦ nvVec0, fun _ ↦ nvVec0⟩ := rfl
/-- Definitional unfolding of `nvSeq1`. -/
theorem nvSeq1_def : nvSeq1 = ⟨2, fun _ ↦ nvVec1, fun _ ↦ 0⟩ := rfl
/-- Definitional unfolding of `nvZ`. -/
theorem nvZ_def : nvZ = {nvSeq0, nvSeq1} := rfl
/-- Definitional unfolding of `nvWeights`. -/
theorem nvWeights_def : nvWeights = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := rfl
/-- Definitional unfolding of `nvClientMeasure`. -/
theorem nvClientMeasure_def (k : Fin 2) :
    nvClientMeasure k = Measure.dirac (if k = 0 then nvSeq0 else nvSeq1) := rfl
/-- Definitional unfolding of `nvEll`. -/
theorem nvEll_def (t : ℕ) (y y_star : EuclideanSpace ℝ (Fin 2)) :
    nvEll t y y_star = (1 / 2) * ‖y - y_star‖ ^ 2 := rfl
/-- Definitional unfolding of `nvW0`. -/
theorem nvW0_def : nvW0 = mkSSMWeights 0 1 1 (WithLp.toLp 2 fun _ ↦ (-2 : ℝ)) := rfl
/-- Definitional unfolding of `nvDelta`. -/
theorem nvDelta_def : nvDelta = Real.log (1 + Real.exp (-1)) := rfl
private local instance instProbNvClient (k : Fin 2) : IsProbabilityMeasure (nvClientMeasure k) := by
  dsimp [nvClientMeasure]; infer_instance
/-- Gradient of the quadratic token loss `nvEll t · y*`. -/
theorem nv_grad_ell (t : ℕ) (y y_star : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun u ↦ nvEll t u y_star) y = y - y_star :=
  (hasGradientAt_iff_hasFDerivAt.mpr (((((hasFDerivAt_id y).sub_const y_star).norm_sq).const_mul
    (1 / 2 : ℝ)).congr_fderiv (by ext v; simp))).gradient
/-- Strict positivity of the total-variation client heterogeneity `heterogeneityTV` on
`(nvWeights, nvClientMeasure)`. -/
theorem nv_heterogeneity_pos : 0 < heterogeneityTV nvWeights nvClientMeasure := by
  let Pbar := mixtureMeasure nvWeights nvClientMeasure
  have _ : IsProbabilityMeasure Pbar := isProbabilityMeasure_mixtureMeasure
    (fun _ ↦ by norm_num [nvWeights]) (by norm_num [Fin.sum_univ_two, nvWeights])
  have hne : nvSeq0 ≠ nvSeq1 := fun h ↦ by
    have h0 := congrArg (fun ξ ↦ if h' : 0 < ξ.len then (ξ.inputs ⟨0, h'⟩).ofLp 0 else 0) h
    simp [nvSeq0, nvSeq1, nvVec0, nvVec1] at h0
  have hP0 : (nvClientMeasure 0).real {nvSeq0} = 1 := by simp [Measure.real, nvClientMeasure]
  have hPbar : Pbar.real {nvSeq0} = 1 / 2 := by
    have hm : Pbar {nvSeq0} = ENNReal.ofReal (1 / 2) := by
      simp [Pbar, mixtureMeasure_def, Fin.sum_univ_two, nvWeights, nvClientMeasure, hne.symm]
    rw [Measure.real_def, hm, ENNReal.toReal_ofReal (by norm_num)]
  have hbdd : BddAbove ((fun A : Set (SeqPair 2) ↦ |(nvClientMeasure 0).real A - Pbar.real A|) ''
      {A | MeasurableSet A}) := ⟨MeasureTheory.tvDist (nvClientMeasure 0) Pbar,
    fun _ ⟨_, hA, hEq⟩ ↦ hEq ▸ MeasureTheory.abs_measureReal_sub_le_tvDist hA⟩
  have htv : 1 / 2 ≤ totalVariationDist (nvClientMeasure 0) Pbar := by
    have hm := le_csSup hbdd ⟨{nvSeq0}, measurableSet_singleton nvSeq0, rfl⟩
    dsimp only at hm
    rw [hP0, hPbar, show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num] at hm; exact hm
  rw [heterogeneityTV_def, Fin.sum_univ_two]
  have h1 := mul_nonneg (by norm_num [nvWeights] : 0 ≤ nvWeights 1)
    (sq_nonneg (totalVariationDist (nvClientMeasure 1) Pbar))
  have h0 : 1 / 8 ≤ nvWeights 0 * totalVariationDist (nvClientMeasure 0) Pbar ^ 2 := by
    rw [show nvWeights 0 = 1 / 2 from rfl]
    nlinarith [totalVariationDist_nonneg (nvClientMeasure 0) Pbar]
  linarith
private theorem nv_master_props : 0 < nvDelta ∧ SeqTokenNormLe nvZ 1 ∧
    localNeighborhood nvW0 1 ⊆ ssmStabilitySet 2 2 1 nvDelta nvZ ∧ (wDelta nvW0).l2OpNorm = 0 ∧
    (wB nvW0).l2OpNorm ≤ 2 ∧ (wC nvW0).l2OpNorm ≤ 2 ∧ ‖vecA nvW0‖ ≤ 3 := by
  have hδ : 0 < nvDelta := Real.log_pos (by linarith [Real.exp_pos (-1)])
  have hn0 : ‖nvVec0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [nvVec0]
  have hn1 : ‖nvVec1‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [nvVec1]
  have hIn : SeqTokenNormLe nvZ 1 := ⟨by norm_num, fun ξ hξ ↦ by
    rcases hξ with rfl | rfl
    · exact ⟨by decide, fun _ ↦ hn0.le⟩
    · exact ⟨by decide, fun _ ↦ hn1.le⟩⟩
  have hfrob1 : frobeniusNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 2 :=
    (sq_le_sq₀ (frobeniusNorm_nonneg _) (by norm_num)).mp <| by
      rw [frobeniusNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  have hwD0 : (wDelta nvW0).l2OpNorm = 0 :=
    le_antisymm ((l2OpNorm_le_frobeniusNorm _).trans (by simp [nvW0])) (Matrix.l2OpNorm_nonneg _)
  refine ⟨hδ, hIn, fun W hW ↦ ⟨fun n ↦ ?_, fun ξ hξ t d ↦ ?_⟩, hwD0,
    (l2OpNorm_le_frobeniusNorm _).trans (by simpa [nvW0] using hfrob1),
    (l2OpNorm_le_frobeniusNorm _).trans (by simpa [nvW0] using hfrob1),
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [nvW0]; norm_num)⟩
  · have hdiff := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (vecA (W - nvW0)) n :
      |(vecA (W - nvW0)).ofLp n| ≤ ‖vecA (W - nvW0)‖).trans ((norm_vecA_le _).trans hW)
    rw [show (vecA W).ofLp n = -2 + (vecA (W - nvW0)).ofLp n by
      rw [show vecA W = vecA nvW0 + vecA (W - nvW0) by simp]
      change (vecA nvW0).ofLp n + (vecA (W - nvW0)).ofLp n = _; simp [nvW0]]
    linarith [(abs_le.mp hdiff).2]
  · have hwDW : (wDelta W).l2OpNorm ≤ 1 := by
      linarith [l2OpNorm_wDelta_le_of_mem_localNeighborhood hW]
    set v := Matrix.toEuclideanRectCLM (wDelta W) (ξ.inputs t)
    have hv : |v.ofLp d| ≤ 1 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v d : |v.ofLp d| ≤ ‖v‖).trans <|
      ((Matrix.toEuclideanRectCLM (wDelta W)).le_opNorm _).trans
      ((mul_le_mul hwDW ((hIn.2 ξ hξ).2 t) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    change nvDelta ≤ Real.softplus (v.ofLp d); rw [nvDelta, Real.softplus_def]
    exact Real.log_le_log (by positivity)
      (add_le_add_right (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hv).1])) 1)
private abbrev nvRho : ℝ := Real.exp (-1 * nvDelta)
private def nvLEll : ℝ := envHR 2 2 1 3 1 nvRho * 3 + 1
private def nvLSSM : ℝ := ssmSmoothConst 2 2 1 3 3 4 nvLEll 1 1 nvRho
private def nvGR : ℝ := ssmGradMomentConst 2 2 1 3 3 4 nvLEll 1 nvRho
private def nvEta : ℝ := min (1 / 2) (min (1 / (4 * nvGR + 1)) (1 / (5 * (nvLSSM + 1))))
private theorem nv_loss_reg {W : SSMWeights 2 2} (hW : W ∈ localNeighborhood nvW0 1) :
    SingleLayerLossRegularity nvEll nvZ W nvLEll 1 := by
  obtain ⟨hδ, hIn, hStab1, _⟩ := nv_master_props
  have hρ1 : nvRho < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hHR0 := envHR_nonneg 2 2 zero_le_one (by norm_num : (0 : ℝ) ≤ 3) zero_le_one hρ1
  refine ⟨by rw [nvLEll]; linarith, zero_lt_one,
    fun _ _ _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ),
    fun ξ hξ t ↦ ⟨?_, ?_⟩⟩
  · rw [nv_grad_ell]
    have hwDW : (wDelta W).l2OpNorm ≤ 1 := by
      linarith [l2OpNorm_wDelta_le_of_mem_localNeighborhood hW]
    have hwBW : (wB W).l2OpNorm ≤ 3 := by linarith [l2OpNorm_wB_le_of_mem_localNeighborhood hW]
    have hwCW : (wC W).l2OpNorm ≤ 3 := by linarith [l2OpNorm_wC_le_of_mem_localNeighborhood hW]
    have hH : frobeniusNorm (ssmHiddenState W ξ.inputs t) ≤ envHR 2 2 1 3 1 nvRho := by
      refine (frobeniusNorm_ssmStatePrefix_le zero_lt_one hδ (hStab1 hW) hIn hξ
        (t.val + 1)).trans ?_; rw [envHR_def]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (ssmKB_le_envMKB hwBW 1) (ssmKDelta_le_envMKDelta hwDW zero_le_one)
          (ssmKDelta_nonneg W zero_le_one) ((ssmKB_nonneg W 1).trans (ssmKB_le_envMKB hwBW 1)))
        (Real.sqrt_nonneg _)) (sub_pos.mpr hρ1).le
    have hC : ‖ssmVecC W (ξ.inputs t)‖ ≤ 3 := ((Matrix.toEuclideanRectCLM (wC W)).le_opNorm _).trans
      ((mul_le_mul hwCW ((hIn.2 ξ hξ).2 t) (norm_nonneg _) (by norm_num)).trans_eq (mul_one 3))
    have hop : (Matrix.toEuclideanRectCLM (ssmHiddenState W ξ.inputs t)ᵀ).opNorm ≤
        frobeniusNorm (ssmHiddenState W ξ.inputs t) := by
      change ((ssmHiddenState W ξ.inputs t)ᵀ).l2OpNorm ≤ _
      rw [Matrix.l2OpNorm_transpose]; exact l2OpNorm_le_frobeniusNorm _
    have hout : ‖ssmOutput W ξ.inputs t‖ ≤ envHR 2 2 1 3 1 nvRho * 3 := by
      rw [ssmOutput_def]
      exact ((Matrix.toEuclideanRectCLM (ssmHiddenState W ξ.inputs t)ᵀ).le_opNorm _).trans
        ((mul_le_mul hop hC (norm_nonneg _) (frobeniusNorm_nonneg _)).trans
          (mul_le_mul hH le_rfl (by norm_num) hHR0))
    have htarg : ‖ξ.targets t‖ ≤ 1 := by
      rcases hξ with rfl | rfl
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [nvSeq0, nvVec0]
      · simp [nvSeq1]
    exact (norm_sub_le _ _).trans (by rw [nvLEll]; linarith)
  · have hge : ∇ (fun u ↦ nvEll t.val u (ξ.targets t)) = fun y ↦ y - ξ.targets t :=
      funext fun y ↦ nv_grad_ell t.val y (ξ.targets t)
    have hf : HasFDerivAt (fun y ↦ y - ξ.targets t) (ContinuousLinearMap.id ℝ _)
        (ssmOutput W ξ.inputs t) := (hasFDerivAt_id (ssmOutput W ξ.inputs t)).sub_const _
    dsimp only; rw [hge, hf.fderiv]; exact ContinuousLinearMap.norm_id_le
private theorem nv_unbiased (k : Fin 2) (S : Set (SSMWeights 2 2)) :
    UnbiasedGradOn (ssmSeqLoss nvEll) (nvClientMeasure k)
      (ssmClientLoss nvEll (nvClientMeasure k)) S := fun W _ ↦ by
  set ξ_k := if k = 0 then nvSeq0 else nvSeq1
  have hLk : (ssmClientLoss nvEll (nvClientMeasure k) : SSMWeights 2 2 → ℝ) =
      fun V ↦ ssmSeqLoss nvEll V ξ_k :=
    funext fun V ↦ by dsimp [nvClientMeasure, ξ_k]; rw [ssmClientLoss_def, integral_dirac]
  have hc2 : ContDiff ℝ 2 (fun (V : SSMWeights 2 2) ↦ ssmSeqLoss nvEll V ξ_k) :=
    contDiff_ssmSeqLoss fun _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  refine ⟨by rw [hLk]; exact hc2.contDiffAt.differentiableAt (by simp), integrable_dirac (by simp),
    ?_⟩; rw [hLk]; dsimp [nvClientMeasure, ξ_k]; rw [integral_dirac]
private theorem nv_constants : (0 ≤ nvRho ∧ nvRho < 1) ∧ 0 ≤ nvLEll ∧ 0 ≤ nvLSSM ∧ 0 ≤ nvGR ∧
    0 < nvEta ∧ nvEta ≤ 1 / 2 ∧ 2 * nvEta * nvGR ≤ 1 / 2 ∧ nvEta * (nvLSSM + 1) ≤ 1 / 5 := by
  obtain ⟨hδ, _⟩ := nv_master_props; have hρ0 : 0 ≤ nvRho := (Real.exp_pos _).le
  have hρ1 : nvRho < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hLell0 : 0 ≤ nvLEll := (nv_loss_reg (W := nvW0) (by simp)).1.le
  have hL0 : 0 ≤ nvLSSM := ssmSmoothConst_nonneg 2 2 zero_le_one (by norm_num) (by norm_num)
    (by norm_num) hLell0 zero_le_one zero_le_one hρ0 hρ1
  have hG0 : 0 ≤ nvGR := ssmGradMomentConst_nonneg 2 2 zero_le_one (by norm_num) (by norm_num)
    (by norm_num) hLell0 zero_le_one hρ0 hρ1
  have hη0 : 0 < nvEta := lt_min (by norm_num)
    (lt_min (div_pos zero_lt_one (by linarith)) (div_pos zero_lt_one (by linarith)))
  refine ⟨⟨hρ0, hρ1⟩, hLell0, hL0, hG0, hη0, min_le_left _ _, ?_, ?_⟩
  · have h1 : nvEta ≤ 1 / (4 * nvGR + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at h1; nlinarith
  · have h2 : nvEta ≤ 1 / (5 * (nvLSSM + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h2; linarith
private theorem nv_traj_prox (μ_p : ℝ) (hμ0 : μ_p = 0 ∨ μ_p = 1) :
    ∀ᵐ ω ∂trajectoryMeasure 2 2 2 nvClientMeasure, ∀ r : Fin 2,
      let W_r := fedProxGlobal nvWeights (ssmSeqLoss nvEll) nvEta μ_p nvW0 ω r.val
      (∀ e ≤ 2, ∀ k : Fin 2, fedProxLocal nvWeights (ssmSeqLoss nvEll) nvEta μ_p nvW0 ω r e k ∈
        localNeighborhood W_r (1 / 2)) ∧
      localNeighborhood W_r (1 / 2) ⊆ ssmStabilitySet 2 2 1 nvDelta nvZ ∧
      (wDelta W_r).l2OpNorm + 1 / 2 ≤ 1 ∧ (wB W_r).l2OpNorm + 1 / 2 ≤ 3 ∧
      (wC W_r).l2OpNorm + 1 / 2 ≤ 3 ∧ ‖vecA W_r‖ + 1 / 2 ≤ 4 ∧
      (∀ W ∈ localNeighborhood W_r (1 / 2), SingleLayerLossRegularity nvEll nvZ W nvLEll 1) ∧
      (∀ k : Fin 2, UnbiasedGradOn (ssmSeqLoss nvEll) (nvClientMeasure k)
        (ssmClientLoss nvEll (nvClientMeasure k)) (localNeighborhood W_r (1 / 2))) := by
  obtain ⟨hδ, hIn, hStab1, _⟩ := nv_master_props
  obtain ⟨_, _, _, hG_nn, hη_pos, _, hη_drift, _⟩ := nv_constants
  have hZ : ∀ k : Fin 2, nvClientMeasure k nvZᶜ = 0 := fun k ↦ by
    have hmem : (if k = 0 then nvSeq0 else nvSeq1) ∈ nvZ := by split_ifs <;> simp [nvZ]
    simp [nvClientMeasure, hmem]
  have hSubBall : ∀ {W_r : SSMWeights 2 2}, W_r ∈ localNeighborhood nvW0 (1 / 2) →
      localNeighborhood W_r (1 / 2) ⊆ localNeighborhood nvW0 1 := fun {W_r} hWr U hU ↦
    mem_localNeighborhood_iff.mpr <| by
      rw [show U - nvW0 = (U - W_r) + (W_r - nvW0) by abel]
      linarith [norm_add_le (U - W_r) (W_r - nvW0), mem_localNeighborhood_iff.mp hU,
        mem_localNeighborhood_iff.mp hWr]
  have hGrad1 : ∀ W ∈ localNeighborhood nvW0 1, ∀ ξ ∈ nvZ,
      ‖∇ (fun V ↦ ssmSeqLoss nvEll V ξ) W‖ ≤ nvGR := fun W hW ξ hξ ↦
    ssm_seq_grad_le_ssmGradMomentConst zero_lt_one hδ hStab1 (fun _ ↦ nv_loss_reg) hIn
      (fun _ hU ↦ by linarith [l2OpNorm_wDelta_le_of_mem_localNeighborhood hU])
      (fun _ hU ↦ by linarith [l2OpNorm_wB_le_of_mem_localNeighborhood hU])
      (fun _ hU ↦ by linarith [l2OpNorm_wC_le_of_mem_localNeighborhood hU])
      (fun _ hU ↦ by linarith [norm_vecA_le_of_mem_localNeighborhood hU]) hW hξ
  have hRound : ∀ {W_r : SSMWeights 2 2}, W_r ∈ localNeighborhood nvW0 (1 / 2) →
      ∀ {ω_r : RoundSample 2 2 2 2}, (∀ e k i, ω_r e k i ∈ nvZ) →
      (∀ e ≤ 2, ∀ k : Fin 2, fedProxRoundLocal (ssmSeqLoss nvEll) nvEta μ_p W_r ω_r e k ∈
        localNeighborhood W_r (1 / 2)) ∧ fedProxRoundAgg nvWeights (ssmSeqLoss nvEll) nvEta μ_p W_r
        ω_r ∈ localNeighborhood W_r (1 / 2) := fun {W_r} hWr {ω_r} hωr ↦ by
    set loc := fedProxRoundLocal (ssmSeqLoss nvEll) nvEta μ_p W_r ω_r
    have hLoc : ∀ e ≤ 2, ∀ k : Fin 2, ‖loc e k - W_r‖ ≤ (e : ℝ) * nvEta * nvGR ∧
        loc e k ∈ localNeighborhood W_r (1 / 2) := fun e he k ↦ by
      induction e with
      | zero => simp [loc]
      | succ e ih =>
        have he2 : e < 2 := Nat.lt_of_succ_le he; obtain ⟨hdist, hmem⟩ := ih he2.le
        have hg := miniBatchGrad_norm_le (L_seq := ssmSeqLoss nvEll) (by decide) fun i ↦
          hGrad1 _ (hSubBall hWr hmem) _ (hωr ⟨e, he2⟩ k i)
        have h1μ : 0 ≤ 1 - nvEta * μ_p ∧ 1 - nvEta * μ_p ≤ 1 := by
          rcases hμ0 with rfl | rfl <;> constructor <;> linarith
        have hstep : ‖loc (e + 1) k - W_r‖ ≤ ((e + 1 : ℕ) : ℝ) * nvEta * nvGR := by
          rw [show loc (e + 1) k - W_r = (1 - nvEta * μ_p) • (loc e k - W_r) -
              nvEta • miniBatchGrad (ssmSeqLoss nvEll) (loc e k) (ω_r ⟨e, he2⟩ k) by
            dsimp [loc]; rw [fedProxRoundLocal_succ_of_lt _ _ _ _ _ he2 k]; module]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1μ.1, Real.norm_of_nonneg hη_pos.le]
          exact (add_le_add ((mul_le_mul h1μ.2 hdist (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)) (mul_le_mul_of_nonneg_left hg hη_pos.le)).trans_eq (by push_cast; ring)
        exact ⟨hstep, mem_localNeighborhood_iff.mpr (hstep.trans (by
          have : ((e + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast he
          nlinarith [mul_nonneg hη_pos.le hG_nn]))⟩
    exact ⟨fun e he k ↦ (hLoc e he k).2, fedProxRoundAgg_sub_norm_le
      (fun _ ↦ by norm_num [nvWeights]) (by norm_num [Fin.sum_univ_two, nvWeights])
      fun k ↦ (hLoc 2 le_rfl k).2⟩
  filter_upwards [ae_trajectoryMeasure_mem hZ] with ω hω r
  have hWr : fedProxGlobal nvWeights (ssmSeqLoss nvEll) nvEta μ_p nvW0 ω r.val ∈
      localNeighborhood nvW0 (1 / 2) := by
    fin_cases r; · simp
    · change fedProxGlobal nvWeights (ssmSeqLoss nvEll) nvEta μ_p nvW0 ω 1 ∈ _
      rw [fedProxGlobal_succ_of_lt _ _ _ _ _ _ (by decide : 0 < 2), fedProxGlobal_zero]
      exact (hRound (by simp) (hω 0)).2
  exact ⟨(hRound hWr (hω r)).1, (hSubBall hWr).trans hStab1,
    by linarith [l2OpNorm_wDelta_le_of_mem_localNeighborhood hWr],
    by linarith [l2OpNorm_wB_le_of_mem_localNeighborhood hWr],
    by linarith [l2OpNorm_wC_le_of_mem_localNeighborhood hWr],
    by linarith [norm_vecA_le_of_mem_localNeighborhood hWr],
    fun _ hW ↦ nv_loss_reg (hSubBall hWr hW), fun k ↦ nv_unbiased k _⟩
/-- Concrete non-degenerate (`N = 2, D = 2, K = 2, T = 2, E = 2, Ξ = 2`, sequence length `S = 2`,
`0 < heterogeneityTV`) intended-domain joint non-vacuity witness simultaneously instantiating all
hypotheses of both `fedavg_ssm_convergence` and `fedprox_ssm_convergence`. -/
theorem nonvacuous_single_layer_ssm_convergence :
    let L_client : Fin 2 → SSMWeights 2 2 → ℝ := fun k ↦ ssmClientLoss nvEll (nvClientMeasure k)
    let ρ := Real.exp (-1 * nvDelta); let L_ell := envHR 2 2 1 3 1 ρ * 3 + 1
    let L_ssm := ssmSmoothConst 2 2 1 3 3 4 L_ell 1 1 ρ
    let G_R := ssmGradMomentConst 2 2 1 3 3 4 L_ell 1 ρ
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < heterogeneityTV nvWeights nvClientMeasure ∧
      ((1 / (2 : ℝ)) * ∑ r : Fin 2, ∫ ω, ‖∇ (federatedGlobalObj nvWeights L_client)
          (fedAvgGlobal nvWeights (ssmSeqLoss nvEll) η nvW0 ω r.val)‖ ^ 2
        ∂trajectoryMeasure 2 2 2 nvClientMeasure ≤
        4 * (federatedGlobalObj nvWeights L_client nvW0 - 0) / (η * 2 * 2) +
        4 * η * L_ssm * G_R ^ 2 / 2 * (∑ k : Fin 2, nvWeights k ^ 2) +
        6 * η ^ 2 * L_ssm ^ 2 * (2 - 1) * G_R ^ 2 / 2 +
        48 * η ^ 2 * L_ssm ^ 2 * 2 * (2 - 1) * G_R ^ 2 *
          heterogeneityTV nvWeights nvClientMeasure) ∧
      (let R_mu := fedProxEffectiveRadius (1 / 2) G_R 1 η 2
       let M_D := fedProxReducedEnv 1 (1 / 2) R_mu; let M_B := fedProxReducedEnv 3 (1 / 2) R_mu
       let M_C := fedProxReducedEnv 3 (1 / 2) R_mu; let M_A := fedProxReducedEnv 4 (1 / 2) R_mu
       let L_mu := ssmSmoothConst 2 2 M_D M_B M_C M_A L_ell 1 1 ρ
       let L_p := ssmProxSmoothConst 2 2 M_D M_B M_C M_A L_ell 1 1 ρ 1
       let G_mu := ssmGradMomentConst 2 2 M_D M_B M_C M_A L_ell 1 ρ
       (1 / (2 : ℝ)) * ∑ r : Fin 2, ∫ ω, ‖∇ (federatedGlobalObj nvWeights L_client)
          (fedProxGlobal nvWeights (ssmSeqLoss nvEll) η 1 nvW0 ω r.val)‖ ^ 2
        ∂trajectoryMeasure 2 2 2 nvClientMeasure ≤
        3 * (federatedGlobalObj nvWeights L_client nvW0 - 0) / (η * 2 * 2) +
        3 * η * L_mu * G_mu ^ 2 / 2 * (∑ k : Fin 2, nvWeights k ^ 2) +
        3 * η ^ 2 * L_p ^ 2 * (2 - 1) * G_mu ^ 2 / 2 +
        24 * η ^ 2 * L_p ^ 2 * 2 * (2 - 1) * G_mu ^ 2 *
          heterogeneityTV nvWeights nvClientMeasure) := by
  intro L_client ρ L_ell L_ssm G_R; obtain ⟨hδ, hIn, _, _, _, _, _⟩ := nv_master_props
  obtain ⟨⟨hρ0, hρ1⟩, hLell0, hL_nn, hG_nn, hη_pos, _, _, hη_L⟩ := nv_constants
  have hp_nn : ∀ k : Fin 2, 0 ≤ nvWeights k := fun _ ↦ by norm_num [nvWeights]
  have hp_sum : ∑ k : Fin 2, nvWeights k = 1 := by norm_num [Fin.sum_univ_two, nvWeights]
  have hZ : ∀ k : Fin 2, nvClientMeasure k nvZᶜ = 0 := fun k ↦ by
    have hmem : (if k = 0 then nvSeq0 else nvSeq1) ∈ nvZ := by split_ifs <;> simp [nvZ]
    simp [nvClientMeasure, hmem]
  have hf_low : ∀ W : SSMWeights 2 2, 0 ≤ federatedGlobalObj nvWeights L_client W := fun W ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nn k) <| by
      dsimp [L_client, nvClientMeasure]; rw [ssmClientLoss_def, integral_dirac, ssmSeqLoss_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by dsimp [nvEll]; positivity)
  have hAvg_sq : (nvEta * nvLSSM) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hη_pos.le hL_nn) (by nlinarith) 2
  have hAvg := fedavg_ssm_convergence (N := 2) (D := 2) (T := 2) (E := 2) (Ξ := 2)
    (M_Delta := 1) (M_B := 3) (M_C := 3) (M_A := 4) (L_ell := nvLEll) (H_ell := 1) (L_x := 1)
    hp_nn hp_sum hZ (by decide) (by decide) (by decide) hη_pos (by norm_num : (0 : ℝ) < 1 / 2)
    zero_lt_one hδ hf_low hIn ((nv_traj_prox 0 (Or.inl rfl)).mono fun _ hω r ↦ by
      simpa only [fedAvgGlobal_eq_fedProx_zero, fedAvgLocal_eq_fedProx_zero] using hω r)
    (by change nvEta * ((2 : ℕ) : ℝ) * nvLSSM ≤ 1 / 2; push_cast; nlinarith)
    (by change 12 * nvEta ^ 2 * nvLSSM ^ 2 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) ≤ 1
        push_cast; linarith [show nvEta ^ 2 * nvLSSM ^ 2 = (nvEta * nvLSSM) ^ 2 by ring])
  set R_mu := fedProxEffectiveRadius (1 / 2) nvGR 1 nvEta 2
  have hRmu0 : 0 ≤ R_mu :=
    fedProxEffectiveRadius_nonneg (by norm_num) hG_nn zero_lt_one hη_pos.le (by linarith) 2
  set L_mu := ssmSmoothConst 2 2 (fedProxReducedEnv 1 (1 / 2) R_mu)
    (fedProxReducedEnv 3 (1 / 2) R_mu) (fedProxReducedEnv 3 (1 / 2) R_mu)
    (fedProxReducedEnv 4 (1 / 2) R_mu) nvLEll 1 1 nvRho
  have hLmu_le : L_mu ≤ nvLSSM := ssmSmoothConst_fedProxReducedEnv_le 2 2 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hRmu0 (fedProxEffectiveRadius_le_left _ _ _ _ _)
    hLell0 zero_le_one zero_le_one hρ0 hρ1
  have hLmu_nn : 0 ≤ L_mu := ssmSmoothConst_nonneg 2 2 (fedProxReducedEnv_nonneg (by norm_num)
    hRmu0) (fedProxReducedEnv_nonneg (by norm_num) hRmu0)
    (fedProxReducedEnv_nonneg (by norm_num) hRmu0) (fedProxReducedEnv_nonneg (by norm_num) hRmu0)
    hLell0 zero_le_one zero_le_one hρ0 hρ1
  have hProx_sq : (nvEta * (L_mu + 1)) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hProx := fedprox_ssm_convergence (N := 2) (D := 2) (T := 2) (E := 2) (Ξ := 2)
    (M_Delta := 1) (M_B := 3) (M_C := 3) (M_A := 4) (L_ell := nvLEll) (H_ell := 1) (L_x := 1)
    hp_nn hp_sum hZ (by decide) (by decide) (by decide) hη_pos zero_lt_one (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one hδ hf_low hIn (nv_traj_prox 1 (Or.inr rfl))
    (by change nvEta * ((2 : ℕ) : ℝ) * L_mu ≤ 1 / 2; push_cast; nlinarith)
    (by change 12 * nvEta ^ 2 * (ssmProxSmoothConst 2 2 _ _ _ _ nvLEll 1 1 nvRho 1) ^ 2 *
          ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) ≤ 1
        rw [ssmProxSmoothConst_def]; change 12 * nvEta ^ 2 * (L_mu + 1) ^ 2 * _ * _ ≤ 1
        push_cast; linarith [show nvEta ^ 2 * (L_mu + 1) ^ 2 = (nvEta * (L_mu + 1)) ^ 2 by ring])
  exact ⟨nvEta, hη_pos, by linarith, nv_heterogeneity_pos, hAvg.2, hProx.2.1⟩
end NonVacuity
end Papers.arxiv_2610_02659
