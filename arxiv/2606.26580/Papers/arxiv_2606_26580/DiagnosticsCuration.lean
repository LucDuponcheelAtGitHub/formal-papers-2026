module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjun Yoo, "Graph-Based ECG Synthesis
   with Activation-Consistency Certification and Diagnostics-Aware Morphology Curation",
   arXiv:2606.26580, https://arxiv.org/abs/2606.26580v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Knob Taxonomy, Mechanism-Aware Diagnostic Intervals, and Morphology Curation

This module formalizes the simulator parameter taxonomy, local sensitivity block-disentanglement
index, order-statistic empirical quantiles, mechanism-aware activation and recovery interval
metrics, recovery plausibility scoring, two-stage policy-based morphology curation, and
feature-space coverage under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_26580.ActivationControls` and `Papers.arxiv_2606_26580.RecoveryControls`:
  conduction-pathway activation parameters $\Theta_{\mathrm{act}}$ and repolarization recovery
  parameters $\Theta_{\mathrm{rep}}$, together with `endoEpiGradient` and `scaleGlobalEps0`.
* `Papers.arxiv_2606_26580.normalizedSensitivity`,
  `Papers.arxiv_2606_26580.featureNormalizedSensitivity`, and
  `Papers.arxiv_2606_26580.blockDisentanglementIndex`: normalized knob-feature sensitivity maps
  and diagonal-block energy fraction on $(K_{\mathrm{act}} \oplus K_{\mathrm{rep}}) \times
  (F_{\mathrm{act}} \oplus F_{\mathrm{rep}})$, with $[0, 1]$ bounds and exact characterizations
  `blockDisentanglementIndex_eq_one_iff` and `blockDisentanglementIndex_eq_zero_iff`.
* `Papers.arxiv_2606_26580.empiricalQuantile`: order-statistic quantile over a nonempty finite
  node set via sorted multisets, proved to satisfy attainment, `[inf', sup']` bounds, endpoint
  identities (`0` and `1`), constant-field invariance, level monotonicity, pointwise field
  monotonicity, $\ell^\infty$ Lipschitz stability, and positive affine equivariance.
* `Papers.arxiv_2606_26580.ventActivationOnset`,
  `Papers.arxiv_2606_26580.ventActivationOffset`,
  `Papers.arxiv_2606_26580.atrialActivationOnset`,
  `Papers.arxiv_2606_26580.qrsDurationProxy`, `Papers.arxiv_2606_26580.prDelayProxy`, and
  `Papers.arxiv_2606_26580.qtRecoveryProxy`: mechanism-aware interval summaries, nonnegativity,
  atrial-before-ventricular positivity, affine calibration equivariance, and uniform $2B$
  perturbation stability bounds.
* `Papers.arxiv_2606_26580.recoveryPlausibilityScore`: weighted component plausibility score
  $s_{\mathrm{rep}}$, sharp interval bounds (`[0, 100]` and general `[lo, hi]`), and monotonicity.
* `Papers.arxiv_2606_26580.DiagnosticsRecord`, `Papers.arxiv_2606_26580.AcceptancePolicy`,
  `Papers.arxiv_2606_26580.acceptedFinset`, `Papers.arxiv_2606_26580.e2ThroughputPolicy`, and
  `Papers.arxiv_2606_26580.e6CurationPolicy`: two-stage curation pipeline, policy-refinement
  monotonicity, and concrete mutual non-monotonicity between throughput screening and Lead-II
  T-polarity morphology curation.
* `Papers.arxiv_2606_26580.occupiedAdmissibleBins` and
  `Papers.arxiv_2606_26580.featureSpaceCoverage`: discretized admissible feature-space coverage
  $C \in [0, 1]$, subset monotonicity, and pooled versus per-model union bounds.

## Source correspondence

* Section 2.4, Equations (5)–(6): `ActivationControls`, `RecoveryControls`, `endoEpiGradient`,
  `scaleGlobalEps0`.
* Section 3.4: `normalizedSensitivity`,
  `featureNormalizedSensitivity`, `blockDisentanglementIndex`,
  `blockDisentanglementIndex_mem_Icc`, `blockDisentanglementIndex_eq_one_iff`,
  `blockDisentanglementIndex_eq_zero_iff`.
* Supplementary Section S2.1 (`\label{sec:supp_metrics}`, Equations (S1)–(S6)):
  `empiricalQuantile`, `ventActivationOnset`, `ventActivationOffset`, `atrialActivationOnset`,
  `qrsDurationProxy`, `prDelayProxy`, `qtRecoveryProxy`, and their monotonicity, equivariance,
  and uniform perturbation theorems.
* Supplementary Section S2.3 (`\label{sec:supp_metrics}`, Equation (S7)):
  `recoveryPlausibilityScore`, `recoveryPlausibilityScore_mem_Icc`,
  `recoveryPlausibilityScore_mono`.
* Section 2.5, Section 3.5, and
  Supplementary Sections S2.2 & S2.4 (`\label{sec:supp_metrics}`, Equation (S8)):
  `DiagnosticsRecord`, `AcceptancePolicy`, `acceptedFinset`, `e2ThroughputPolicy`,
  `e6CurationPolicy`, `exists_nonmonotone_e2_e6_sample_batch`, `occupiedAdmissibleBins`,
  `featureSpaceCoverage`, `max_featureSpaceCoverage_le_union`,
  `featureSpaceCoverage_union_le_min`.

## Formalization Notes

None. Standard well-posedness preconditions for normalized ratios (strictly positive total
sensitivity energy, strictly positive policy weight sum, and nonempty node or admissible-bin sets)
are stated explicitly as hypotheses to guard totalized division by zero.
-/

public section

namespace Papers.arxiv_2606_26580

/-! ### Activation and recovery parameter taxonomy -/

/-- Conduction-pathway activation control vector
$\Theta_{\mathrm{act}} = \{\sigma_{\mathrm{purk,L}}, \sigma_{\mathrm{purk,R}}, \sigma_{\mathrm{AV}},
\sigma_{\mathrm{LA/RA}}, \sigma_{\mathrm{annulus}}\}$ governing depolarization timing on the
cardiac graph. -/
@[ext]
structure ActivationControls where
  /-- Left Purkinje network conductivity $\sigma_{\mathrm{purk,L}}$. -/
  sigmaPurkL : ℝ
  /-- Right Purkinje network conductivity $\sigma_{\mathrm{purk,R}}$. -/
  sigmaPurkR : ℝ
  /-- Atrioventricular nodal conductivity $\sigma_{\mathrm{AV}}$. -/
  sigmaAV : ℝ
  /-- Atrial transmural conductivity parameter $\sigma_{\mathrm{LA/RA}}$. -/
  sigmaLARA : ℝ
  /-- Fibrous-ring annulus leak conductivity $\sigma_{\mathrm{annulus}}$. -/
  sigmaAnnulus : ℝ

/-- Strict positivity of all five conduction-pathway parameters in $\Theta_{\mathrm{act}}$. -/
def ActivationControls.IsPositive (θ : ActivationControls) : Prop :=
  0 < θ.sigmaPurkL ∧ 0 < θ.sigmaPurkR ∧ 0 < θ.sigmaAV ∧ 0 < θ.sigmaLARA ∧ 0 < θ.sigmaAnnulus

theorem ActivationControls.isPositive_def (θ : ActivationControls) :
    θ.IsPositive = (0 < θ.sigmaPurkL ∧ 0 < θ.sigmaPurkR ∧ 0 < θ.sigmaAV ∧
      0 < θ.sigmaLARA ∧ 0 < θ.sigmaAnnulus) := by rfl

@[simp, grind =]
theorem ActivationControls.isPositive_iff (θ : ActivationControls) :
    θ.IsPositive ↔ 0 < θ.sigmaPurkL ∧ 0 < θ.sigmaPurkR ∧ 0 < θ.sigmaAV ∧
      0 < θ.sigmaLARA ∧ 0 < θ.sigmaAnnulus := by rfl

/-- Non-degenerate strictly positive activation control configuration. -/
noncomputable def baselineActivationControls : ActivationControls := ⟨2, 2, 1 / 5, 1, 1 / 100⟩

theorem baselineActivationControls_isPositive : baselineActivationControls.IsPositive := by
  norm_num [baselineActivationControls, ActivationControls.IsPositive]

/-- Repolarization and recovery control vector
$\Theta_{\mathrm{rep}} = \{\varepsilon_{0,\mathrm{endo}}, \varepsilon_{0,\mathrm{epi}}, \kappa\}$
governing post-activation action potential duration and spatial recovery smoothing. -/
@[ext]
structure RecoveryControls where
  /-- Endocardial recovery rate parameter $\varepsilon_{0,\mathrm{endo}}$. -/
  eps0Endo : ℝ
  /-- Epicardial recovery rate parameter $\varepsilon_{0,\mathrm{epi}}$. -/
  eps0Epi : ℝ
  /-- Myocardial graph-Laplacian pseudo-diffusion coupling strength $\kappa$. -/
  kappa : ℝ

/-- Physiological admissibility of recovery controls: positive recovery rates and nonnegative
pseudo-diffusion strength $\kappa \ge 0$. -/
def RecoveryControls.IsAdmissible (θ : RecoveryControls) : Prop :=
  0 < θ.eps0Endo ∧ 0 < θ.eps0Epi ∧ 0 ≤ θ.kappa

@[simp, grind =]
theorem RecoveryControls.isAdmissible_iff (θ : RecoveryControls) :
    θ.IsAdmissible ↔ 0 < θ.eps0Endo ∧ 0 < θ.eps0Epi ∧ 0 ≤ θ.kappa := by rfl

/-- Transmural recovery-rate gradient
$\varepsilon_{0,\mathrm{epi}} - \varepsilon_{0,\mathrm{endo}}$ parameterizing the endo-epicardial
action-potential-duration difference. -/
def endoEpiGradient (θ : RecoveryControls) : ℝ := θ.eps0Epi - θ.eps0Endo

theorem endoEpiGradient_def (θ : RecoveryControls) :
    endoEpiGradient θ = θ.eps0Epi - θ.eps0Endo := by rfl

@[simp, grind =]
theorem endoEpiGradient_mk (eps0Endo eps0Epi kappa : ℝ) :
    endoEpiGradient ⟨eps0Endo, eps0Epi, kappa⟩ = eps0Epi - eps0Endo := by rfl

/-- Global multiplicative scaling of $\varepsilon_0$ across endocardium and epicardium while
preserving the pseudo-diffusion smoothing strength $\kappa$. -/
def scaleGlobalEps0 (c : ℝ) (θ : RecoveryControls) : RecoveryControls :=
  ⟨c * θ.eps0Endo, c * θ.eps0Epi, θ.kappa⟩

theorem scaleGlobalEps0_def (c : ℝ) (θ : RecoveryControls) :
    scaleGlobalEps0 c θ = ⟨c * θ.eps0Endo, c * θ.eps0Epi, θ.kappa⟩ := by rfl

@[simp, grind =]
theorem scaleGlobalEps0_eps0Endo (c : ℝ) (θ : RecoveryControls) :
    (scaleGlobalEps0 c θ).eps0Endo = c * θ.eps0Endo := by rfl

@[simp, grind =]
theorem scaleGlobalEps0_eps0Epi (c : ℝ) (θ : RecoveryControls) :
    (scaleGlobalEps0 c θ).eps0Epi = c * θ.eps0Epi := by rfl

@[simp, grind =]
theorem scaleGlobalEps0_kappa (c : ℝ) (θ : RecoveryControls) :
    (scaleGlobalEps0 c θ).kappa = θ.kappa := by rfl

@[simp, grind =]
theorem scaleGlobalEps0_one (θ : RecoveryControls) : scaleGlobalEps0 1 θ = θ := by ext <;> simp

theorem scaleGlobalEps0_mul (c₁ c₂ : ℝ) (θ : RecoveryControls) :
    scaleGlobalEps0 (c₁ * c₂) θ = scaleGlobalEps0 c₁ (scaleGlobalEps0 c₂ θ) := by
  ext <;> simp [mul_assoc]

@[simp, grind =]
theorem endoEpiGradient_scaleGlobalEps0 (c : ℝ) (θ : RecoveryControls) :
    endoEpiGradient (scaleGlobalEps0 c θ) = c * endoEpiGradient θ := by
  simp [endoEpiGradient, scaleGlobalEps0, mul_sub]

/-- Non-degenerate admissible recovery control configuration with positive transmural gradient. -/
noncomputable def baselineRecoveryControls : RecoveryControls := ⟨2 / 100, 33 / 1000, 1 / 8⟩

theorem baselineRecoveryControls_isAdmissible : baselineRecoveryControls.IsAdmissible := by
  norm_num [baselineRecoveryControls, RecoveryControls.IsAdmissible]

theorem baselineRecoveryControls_gradient_pos :
    0 < endoEpiGradient baselineRecoveryControls := by
  norm_num [baselineRecoveryControls, endoEpiGradient]

/-! ### Normalized knob-feature sensitivity and block disentanglement -/

section SensitivityDisentanglement

variable {K_act K_rep F_act F_rep : Type*} [Fintype K_act] [Fintype K_rep]

/-- Feature-column-normalized sensitivity entry $S_{k,f} / \sum_{k'} S_{k',f}$ measuring the
relative contribution of knob $k$ to feature $f$. -/
noncomputable def featureNormalizedSensitivity (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ)
    (k : K_act ⊕ K_rep) (f : F_act ⊕ F_rep) : ℝ :=
  S k f / ∑ k' : K_act ⊕ K_rep, S k' f

theorem featureNormalizedSensitivity_def (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ)
    (k : K_act ⊕ K_rep) (f : F_act ⊕ F_rep) :
    featureNormalizedSensitivity S k f = S k f / ∑ k' : K_act ⊕ K_rep, S k' f := by rfl

theorem sum_featureNormalizedSensitivity {S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ}
    {f : F_act ⊕ F_rep} (hf_pos : 0 < ∑ k' : K_act ⊕ K_rep, S k' f) :
    (∑ k : K_act ⊕ K_rep, featureNormalizedSensitivity S k f) = 1 := by
  simp only [featureNormalizedSensitivity, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hf_pos.ne'

theorem featureNormalizedSensitivity_mem_Icc {S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ}
    {f : F_act ⊕ F_rep} (hf_nonneg : ∀ k, 0 ≤ S k f)
    (hf_pos : 0 < ∑ k' : K_act ⊕ K_rep, S k' f) (k : K_act ⊕ K_rep) :
    featureNormalizedSensitivity S k f ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (hf_nonneg k) hf_pos.le,
    (div_le_one hf_pos).mpr (Finset.single_le_sum (fun k' _ ↦ hf_nonneg k') (Finset.mem_univ k))⟩

variable [Fintype F_act] [Fintype F_rep]

/-- Total sensitivity mass in the activation diagonal block
$K_{\mathrm{act}} \times F_{\mathrm{act}}$. -/
def actActSensitivitySum (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ) : ℝ :=
  ∑ k : K_act, ∑ f : F_act, S (Sum.inl k) (Sum.inl f)

/-- Total sensitivity mass in the recovery diagonal block
$K_{\mathrm{rep}} \times F_{\mathrm{rep}}$. -/
def repRepSensitivitySum (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ) : ℝ :=
  ∑ k : K_rep, ∑ f : F_rep, S (Sum.inr k) (Sum.inr f)

/-- Cross-block sensitivity mass on $K_{\mathrm{act}} \times F_{\mathrm{rep}}$. -/
def actRepSensitivitySum (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ) : ℝ :=
  ∑ k : K_act, ∑ f : F_rep, S (Sum.inl k) (Sum.inr f)

/-- Cross-block sensitivity mass on $K_{\mathrm{rep}} \times F_{\mathrm{act}}$. -/
def repActSensitivitySum (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ) : ℝ :=
  ∑ k : K_rep, ∑ f : F_act, S (Sum.inr k) (Sum.inl f)

/-- Combined diagonal-block sensitivity mass $E_{\mathrm{act,act}} + E_{\mathrm{rep,rep}}$. -/
def diagonalSensitivitySum (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ) : ℝ :=
  actActSensitivitySum S + repRepSensitivitySum S

/-- Combined off-diagonal cross-block sensitivity mass
$E_{\mathrm{act,rep}} + E_{\mathrm{rep,act}}$. -/
def offDiagonalSensitivitySum (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ) : ℝ :=
  actRepSensitivitySum S + repActSensitivitySum S

/-- Total sensitivity mass $E_{\mathrm{total}}$ summed over all knobs and features. -/
def totalSensitivitySum (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ) : ℝ :=
  ∑ k : K_act ⊕ K_rep, ∑ f : F_act ⊕ F_rep, S k f

/-- Exact partition of total sensitivity mass into diagonal and off-diagonal block sums. -/
theorem totalSensitivitySum_eq_diag_add_offDiag (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ) :
    totalSensitivitySum S = diagonalSensitivitySum S + offDiagonalSensitivitySum S := by
  simp only [totalSensitivitySum, diagonalSensitivitySum, offDiagonalSensitivitySum,
    actActSensitivitySum, repRepSensitivitySum, actRepSensitivitySum, repActSensitivitySum,
    Fintype.sum_sum_type, Finset.sum_add_distrib]
  ring

/-- Total-normalized sensitivity matrix entry $S_{k,f} / E_{\mathrm{total}}$. -/
noncomputable def normalizedSensitivity (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ)
    (k : K_act ⊕ K_rep) (f : F_act ⊕ F_rep) : ℝ :=
  S k f / totalSensitivitySum S

theorem normalizedSensitivity_def (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ)
    (k : K_act ⊕ K_rep) (f : F_act ⊕ F_rep) :
    normalizedSensitivity S k f = S k f / totalSensitivitySum S := by rfl

theorem sum_normalizedSensitivity {S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ}
    (hS_pos : 0 < totalSensitivitySum S) :
    (∑ k : K_act ⊕ K_rep, ∑ f : F_act ⊕ F_rep, normalizedSensitivity S k f) = 1 := by
  simp only [normalizedSensitivity, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hS_pos.ne'

theorem normalizedSensitivity_mem_Icc {S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ}
    (hS_nonneg : ∀ k f, 0 ≤ S k f) (hS_pos : 0 < totalSensitivitySum S)
    (k : K_act ⊕ K_rep) (f : F_act ⊕ F_rep) :
    normalizedSensitivity S k f ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (hS_nonneg k f) hS_pos.le, (div_le_one hS_pos).mpr ?_⟩
  exact (Finset.single_le_sum (fun f' _ ↦ hS_nonneg k f') (Finset.mem_univ f)).trans
    (Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun f' _ ↦ hS_nonneg k' f')
      (Finset.mem_univ k))

/-- Block disentanglement index $D = (E_{\mathrm{act,act}} + E_{\mathrm{rep,rep}}) /
E_{\mathrm{total}}$ quantifying diagonal-block concentration of knob-feature sensitivity. -/
noncomputable def blockDisentanglementIndex (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ) : ℝ :=
  diagonalSensitivitySum S / totalSensitivitySum S

theorem blockDisentanglementIndex_def (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ) :
    blockDisentanglementIndex S =
      (actActSensitivitySum S + repRepSensitivitySum S) / totalSensitivitySum S := by rfl

/-- The block disentanglement index equals the sum of total-normalized sensitivities over the two
diagonal blocks. -/
theorem blockDisentanglementIndex_eq_sum_normalized (S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ) :
    blockDisentanglementIndex S =
      (∑ k : K_act, ∑ f : F_act, normalizedSensitivity S (Sum.inl k) (Sum.inl f)) +
        (∑ k : K_rep, ∑ f : F_rep, normalizedSensitivity S (Sum.inr k) (Sum.inr f)) := by
  simp only [blockDisentanglementIndex, diagonalSensitivitySum, actActSensitivitySum,
    repRepSensitivitySum, normalizedSensitivity, div_eq_mul_inv, ← Finset.sum_mul, add_mul]

/-- Nonzero multiplicative rescaling of the sensitivity matrix leaves `blockDisentanglementIndex`
invariant. -/
theorem blockDisentanglementIndex_scale {S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ} {c : ℝ}
    (hc : c ≠ 0) :
    blockDisentanglementIndex (fun k f ↦ c * S k f) = blockDisentanglementIndex S := by
  simp only [blockDisentanglementIndex, diagonalSensitivitySum, actActSensitivitySum,
    repRepSensitivitySum, totalSensitivitySum, ← Finset.mul_sum, ← mul_add]
  exact mul_div_mul_left _ _ hc

private theorem doubleSum_nonneg {α β : Type*} [Fintype α] [Fintype β] {g : α → β → ℝ}
    (hg : ∀ a b, 0 ≤ g a b) : 0 ≤ ∑ a : α, ∑ b : β, g a b :=
  Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hg a b

private theorem doubleSum_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] {g : α → β → ℝ}
    (hg : ∀ a b, 0 ≤ g a b) : (∑ a : α, ∑ b : β, g a b) = 0 ↔ ∀ a b, g a b = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hg a b)]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun a ↦ by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ hg a b)]; simp

/-- For any nonnegative sensitivity matrix with positive total sensitivity mass, the block
disentanglement index lies in $[0, 1]$. -/
theorem blockDisentanglementIndex_mem_Icc {S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ}
    (hS_nonneg : ∀ k f, 0 ≤ S k f) (hS_pos : 0 < totalSensitivitySum S) :
    blockDisentanglementIndex S ∈ Set.Icc 0 1 := by
  have hdiag : 0 ≤ diagonalSensitivitySum S :=
    add_nonneg (doubleSum_nonneg fun _ _ ↦ hS_nonneg _ _)
      (doubleSum_nonneg fun _ _ ↦ hS_nonneg _ _)
  have hoff : 0 ≤ offDiagonalSensitivitySum S :=
    add_nonneg (doubleSum_nonneg fun _ _ ↦ hS_nonneg _ _)
      (doubleSum_nonneg fun _ _ ↦ hS_nonneg _ _)
  refine ⟨div_nonneg hdiag hS_pos.le, ?_⟩
  rw [blockDisentanglementIndex, div_le_one hS_pos, totalSensitivitySum_eq_diag_add_offDiag]
  linarith

/-- Exact characterization of complete block disentanglement ($D = 1$): all cross-block
sensitivities on $K_{\mathrm{act}} \times F_{\mathrm{rep}}$ and
$K_{\mathrm{rep}} \times F_{\mathrm{act}}$ vanish identically. -/
theorem blockDisentanglementIndex_eq_one_iff {S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ}
    (hS_nonneg : ∀ k f, 0 ≤ S k f) (hS_pos : 0 < totalSensitivitySum S) :
    blockDisentanglementIndex S = 1 ↔
      (∀ (k : K_act) (f : F_rep), S (Sum.inl k) (Sum.inr f) = 0) ∧
        (∀ (k : K_rep) (f : F_act), S (Sum.inr k) (Sum.inl f) = 0) := by
  rw [blockDisentanglementIndex, div_eq_one_iff_eq hS_pos.ne',
    totalSensitivitySum_eq_diag_add_offDiag]
  have h1 : 0 ≤ actRepSensitivitySum S := doubleSum_nonneg fun _ _ ↦ hS_nonneg _ _
  have h2 : 0 ≤ repActSensitivitySum S := doubleSum_nonneg fun _ _ ↦ hS_nonneg _ _
  have hoff : diagonalSensitivitySum S = diagonalSensitivitySum S + offDiagonalSensitivitySum S ↔
      actRepSensitivitySum S = 0 ∧ repActSensitivitySum S = 0 := by
    unfold offDiagonalSensitivitySum
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hr⟩ ↦ by linarith⟩
  rw [hoff]
  exact and_congr (doubleSum_eq_zero_iff fun _ _ ↦ hS_nonneg _ _)
    (doubleSum_eq_zero_iff fun _ _ ↦ hS_nonneg _ _)

/-- Exact characterization of complete block entanglement ($D = 0$): all diagonal-block
sensitivities on $K_{\mathrm{act}} \times F_{\mathrm{act}}$ and
$K_{\mathrm{rep}} \times F_{\mathrm{rep}}$ vanish identically. -/
theorem blockDisentanglementIndex_eq_zero_iff {S : (K_act ⊕ K_rep) → (F_act ⊕ F_rep) → ℝ}
    (hS_nonneg : ∀ k f, 0 ≤ S k f) (hS_pos : 0 < totalSensitivitySum S) :
    blockDisentanglementIndex S = 0 ↔
      (∀ (k : K_act) (f : F_act), S (Sum.inl k) (Sum.inl f) = 0) ∧
        (∀ (k : K_rep) (f : F_rep), S (Sum.inr k) (Sum.inr f) = 0) := by
  rw [blockDisentanglementIndex, div_eq_zero_iff, or_iff_left hS_pos.ne']
  have h1 : 0 ≤ actActSensitivitySum S := doubleSum_nonneg fun _ _ ↦ hS_nonneg _ _
  have h2 : 0 ≤ repRepSensitivitySum S := doubleSum_nonneg fun _ _ ↦ hS_nonneg _ _
  have hdiag : diagonalSensitivitySum S = 0 ↔
      actActSensitivitySum S = 0 ∧ repRepSensitivitySum S = 0 := by
    unfold diagonalSensitivitySum
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hr⟩ ↦ by linarith⟩
  rw [hdiag]
  exact and_congr (doubleSum_eq_zero_iff fun _ _ ↦ hS_nonneg _ _)
    (doubleSum_eq_zero_iff fun _ _ ↦ hS_nonneg _ _)

end SensitivityDisentanglement

/-! ### Empirical quantiles on finite node sets -/

section EmpiricalQuantile

variable {V : Type*}

/-- Order-statistic rank index
$\min(n - 1, \lfloor \mathrm{clamp}_{[0,1]}(q) \cdot (n - 1) \rfloor)$
used to evaluate empirical quantiles on a finite set of cardinality $n$. -/
noncomputable def quantileRankIndex (n : ℕ) (q : ℝ) : ℕ :=
  min (n - 1) ⌊max 0 (min 1 q) * (n - 1 : ℝ)⌋₊

theorem quantileRankIndex_def (n : ℕ) (q : ℝ) :
    quantileRankIndex n q = min (n - 1) ⌊max 0 (min 1 q) * (n - 1 : ℝ)⌋₊ := by rfl

theorem quantileRankIndex_lt {n : ℕ} (hn : 0 < n) (q : ℝ) :
    quantileRankIndex n q < n := by
  unfold quantileRankIndex
  have hle : min (n - 1) ⌊max 0 (min 1 q) * (n - 1 : ℝ)⌋₊ ≤ n - 1 := Nat.min_le_left _ _
  omega

@[simp, grind =]
theorem quantileRankIndex_zero (n : ℕ) : quantileRankIndex n 0 = 0 := by simp [quantileRankIndex]

@[simp, grind =]
theorem quantileRankIndex_one {n : ℕ} (hn : 0 < n) : quantileRankIndex n 1 = n - 1 := by
  have hn1 : 1 ≤ n := hn
  have hcast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn1, Nat.cast_one]
  simp [quantileRankIndex, hcast]

theorem quantileRankIndex_mono {n : ℕ} (hn : 0 < n) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    quantileRankIndex n q₁ ≤ quantileRankIndex n q₂ := by
  unfold quantileRankIndex
  refine min_le_min_left (n - 1) (Nat.floor_mono ?_)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_right (max_le_max_left 0 (min_le_min_left 1 hq)) (by linarith)

/-- Order-statistic empirical quantile on a finite nonempty node set $U$ for a real scalar field
$f : V \to \mathbb{R}$ and quantile level $q \in \mathbb{R}$ (clamped to $[0, 1]$), obtained by
sorting the multiset $\{f(i) : i \in U\}$ in nondecreasing order and indexing at
`quantileRankIndex U.card q`. -/
noncomputable def empiricalQuantile (U : Finset V) (hU : U.Nonempty) (q : ℝ) (f : V → ℝ) : ℝ :=
  let L := (U.val.map f).sort (· ≤ ·)
  have hk : quantileRankIndex U.card q < L.length := by
    simpa [L] using quantileRankIndex_lt hU.card_pos q
  L[quantileRankIndex U.card q]'hk

theorem empiricalQuantile_def (U : Finset V) (hU : U.Nonempty) (q : ℝ) (f : V → ℝ) :
    empiricalQuantile U hU q f =
      ((U.val.map f).sort (· ≤ ·))[quantileRankIndex U.card q]'(by
        simpa using quantileRankIndex_lt hU.card_pos q) := by rfl

private theorem sortedValues_sortedLE (U : Finset V) (f : V → ℝ) :
    ((U.val.map f).sort (· ≤ ·)).SortedLE :=
  (Multiset.pairwise_sort (U.val.map f) (· ≤ ·)).sortedLE

/-- Every empirical quantile on a nonempty finite set $U$ is attained at some node $i \in U$. -/
theorem exists_mem_eq_empiricalQuantile (U : Finset V) (hU : U.Nonempty) (q : ℝ) (f : V → ℝ) :
    ∃ i ∈ U, empiricalQuantile U hU q f = f i := by
  let L := (U.val.map f).sort (· ≤ ·)
  have hk : quantileRankIndex U.card q < L.length := by
    simpa [L] using quantileRankIndex_lt hU.card_pos q
  have hmem : L[quantileRankIndex U.card q]'hk ∈ L := List.getElem_mem hk
  rw [Multiset.mem_sort, Multiset.mem_map] at hmem
  obtain ⟨i, hi, hfi⟩ := hmem
  exact ⟨i, hi, hfi.symm⟩

/-- Every empirical quantile lies between the minimum and maximum of $f$ on $U$. -/
theorem empiricalQuantile_bounds (U : Finset V) (hU : U.Nonempty) (q : ℝ) (f : V → ℝ) :
    U.inf' hU f ≤ empiricalQuantile U hU q f ∧ empiricalQuantile U hU q f ≤ U.sup' hU f := by
  obtain ⟨i, hi, hEq⟩ := exists_mem_eq_empiricalQuantile U hU q f
  rw [hEq]
  exact ⟨Finset.inf'_le f hi, Finset.le_sup' f hi⟩

/-- At quantile level $q = 0$, the empirical quantile equals the minimum of $f$ over $U$. -/
@[simp, grind =]
theorem empiricalQuantile_zero (U : Finset V) (hU : U.Nonempty) (f : V → ℝ) :
    empiricalQuantile U hU 0 f = U.inf' hU f := by
  refine le_antisymm ?_ (empiricalQuantile_bounds U hU 0 f).1
  refine Finset.le_inf' hU _ fun i hi ↦ ?_
  let L := (U.val.map f).sort (· ≤ ·)
  have hmem : f i ∈ L := by rw [Multiset.mem_sort, Multiset.mem_map]; exact ⟨i, hi, rfl⟩
  obtain ⟨j, hj, hfj⟩ := List.mem_iff_getElem.mp hmem
  have h0 : 0 < L.length := by simpa [L] using hU.card_pos
  have hle : L[0]'h0 ≤ L[j]'hj := (sortedValues_sortedLE U f).getElem_le_getElem_of_le j.zero_le
  simpa [empiricalQuantile, L, hfj] using hle

/-- At quantile level $q = 1$, the empirical quantile equals the maximum of $f$ over $U$. -/
@[simp, grind =]
theorem empiricalQuantile_one (U : Finset V) (hU : U.Nonempty) (f : V → ℝ) :
    empiricalQuantile U hU 1 f = U.sup' hU f := by
  refine le_antisymm (empiricalQuantile_bounds U hU 1 f).2 ?_
  refine Finset.sup'_le hU _ fun i hi ↦ ?_
  let L := (U.val.map f).sort (· ≤ ·)
  have hlen : L.length = U.card := by simp [L]
  have hmem : f i ∈ L := by rw [Multiset.mem_sort, Multiset.mem_map]; exact ⟨i, hi, rfl⟩
  obtain ⟨j, hj, hfj⟩ := List.mem_iff_getElem.mp hmem
  have hlast : U.card - 1 < L.length := by rw [hlen]; exact Nat.sub_lt hU.card_pos Nat.one_pos
  have hle : L[j]'hj ≤ L[U.card - 1]'hlast :=
    (sortedValues_sortedLE U f).getElem_le_getElem_of_le (by omega)
  have hk1 : quantileRankIndex U.card 1 = U.card - 1 := quantileRankIndex_one hU.card_pos
  rw [← hfj]
  exact hle.trans_eq (by simp [empiricalQuantile, L, hk1])

/-- Empirical quantile of a constant field equals that constant. -/
@[simp]
theorem empiricalQuantile_const (U : Finset V) (hU : U.Nonempty) (q c : ℝ) :
    empiricalQuantile U hU q (fun _ ↦ c) = c :=
  (exists_mem_eq_empiricalQuantile U hU q (fun _ ↦ c)).choose_spec.2

/-- Monotonicity of the empirical quantile with respect to the quantile level $q$. -/
theorem empiricalQuantile_mono_level (U : Finset V) (hU : U.Nonempty) {q₁ q₂ : ℝ}
    (hq : q₁ ≤ q₂) (f : V → ℝ) :
    empiricalQuantile U hU q₁ f ≤ empiricalQuantile U hU q₂ f :=
  (sortedValues_sortedLE U f).getElem_le_getElem_of_le (quantileRankIndex_mono hU.card_pos hq)

/-- Pigeonhole monotonicity of order statistics: if $f(i) \le g(i)$ for all $i \in U$, then every
sorted order statistic of $f$ on $U$ is bounded above by that of $g$. -/
private theorem sortedValues_getElem_mono (U : Finset V) {f g : V → ℝ}
    (hfg : ∀ i ∈ U, f i ≤ g i) (k : ℕ) (hk : k < U.card) :
    ((U.val.map f).sort (· ≤ ·))[k]'(by simpa using hk) ≤
      ((U.val.map g).sort (· ≤ ·))[k]'(by simpa using hk) := by
  let L₁ := (U.val.map f).sort (· ≤ ·)
  let L₂ := (U.val.map g).sort (· ≤ ·)
  have hlen₁ : L₁.length = U.card := by simp [L₁]
  have hlen₂ : L₂.length = U.card := by simp [L₂]
  have hk₁ : k < L₁.length := by omega
  have hk₂ : k < L₂.length := by omega
  change L₁[k]'hk₁ ≤ L₂[k]'hk₂
  by_contra hlt
  replace hlt : L₂[k]'hk₂ < L₁[k]'hk₁ := lt_of_not_ge hlt
  let p : ℝ → Bool := fun x ↦ decide (x ≤ L₂[k]'hk₂)
  obtain ⟨l, hl⟩ := Quot.exists_rep U.val
  have hl' : U.val = (l : Multiset V) := hl.symm
  have hperm₁ : List.Perm L₁ (l.map f) := Multiset.coe_eq_coe.mp <|
    (Multiset.sort_eq _ _).trans (by rw [hl']; rfl)
  have hperm₂ : List.Perm L₂ (l.map g) := Multiset.coe_eq_coe.mp <|
    (Multiset.sort_eq _ _).trans (by rw [hl']; rfl)
  have hcount_le : L₂.countP p ≤ L₁.countP p := by
    rw [hperm₂.countP_eq, hperm₁.countP_eq, List.countP_map, List.countP_map]
    refine List.countP_mono_left fun i hi ↦ ?_
    have hiU : i ∈ U := by change i ∈ U.val; rw [hl']; exact hi
    simp only [Function.comp_apply, p, decide_eq_true_eq]
    exact fun hgi ↦ (hfg i hiU).trans hgi
  have htake₂_all : ∀ x ∈ L₂.take (k + 1), p x = true := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take]
    have hj_len : k + 1 ≤ L₂.length := by omega
    have hj_lt : j < k + 1 := by simpa [List.length_take, Nat.min_eq_left hj_len] using hj
    simp only [p, decide_eq_true_eq]
    exact (sortedValues_sortedLE U g).getElem_le_getElem_of_le (Nat.lt_succ_iff.mp hj_lt)
  have hlower : k + 1 ≤ L₂.countP p := by
    have hcnt : L₂.countP p = (L₂.take (k + 1)).countP p + (L₂.drop (k + 1)).countP p := by
      conv_lhs => rw [← List.take_append_drop (k + 1) L₂]
      exact List.countP_append
    have htake_eq : (L₂.take (k + 1)).countP p = (L₂.take (k + 1)).length :=
      List.countP_eq_length.mpr htake₂_all
    have htake_len : (L₂.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
    omega
  have hdrop₁_zero : (L₁.drop k).countP p = 0 := by
    refine List.countP_eq_zero.mpr fun x hx ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop]
    have hle : L₁[k]'hk₁ ≤ L₁[k + j]'(by rw [List.length_drop] at hj; omega) :=
      (sortedValues_sortedLE U f).getElem_le_getElem_of_le (Nat.le_add_right k j)
    simp only [p, decide_eq_true_eq, not_le]
    exact hlt.trans_le hle
  have hupper : L₁.countP p ≤ k := by
    have hcnt : L₁.countP p = (L₁.take k).countP p + (L₁.drop k).countP p := by
      conv_lhs => rw [← List.take_append_drop k L₁]
      exact List.countP_append
    have htake_le : (L₁.take k).countP p ≤ (L₁.take k).length := List.countP_le_length
    have htake_len : (L₁.take k).length = k := by rw [List.length_take]; omega
    omega
  omega

/-- Pointwise monotonicity of the empirical quantile with respect to the scalar field on $U$. -/
theorem empiricalQuantile_mono_field (U : Finset V) (hU : U.Nonempty) (q : ℝ) {f g : V → ℝ}
    (hfg : ∀ i ∈ U, f i ≤ g i) :
    empiricalQuantile U hU q f ≤ empiricalQuantile U hU q g :=
  sortedValues_getElem_mono U hfg (quantileRankIndex U.card q)
    (quantileRankIndex_lt hU.card_pos q)

/-- Positive affine equivariance of the empirical quantile: for any $\alpha \ge 0$ and
$\beta \in \mathbb{R}$, scaling $f$ by $\alpha$ and shifting by $\beta$ scales and shifts every
empirical quantile identically. -/
theorem empiricalQuantile_affine (U : Finset V) (hU : U.Nonempty) (q : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (β : ℝ) (f : V → ℝ) :
    empiricalQuantile U hU q (fun i ↦ α * f i + β) = α * empiricalQuantile U hU q f + β := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [empiricalQuantile_const]
  · let φ : ℝ → ℝ := fun x ↦ α * x + β
    have hmap_val : U.val.map (fun i ↦ α * f i + β) = (U.val.map f).map φ :=
      (Multiset.map_map φ f U.val).symm
    have hmap_sort :
        ((U.val.map f).sort (· ≤ ·)).map φ = ((U.val.map f).map φ).sort (· ≤ ·) := by
      refine Multiset.map_sort φ (U.val.map f) (· ≤ ·) (· ≤ ·) fun a _ b _ ↦ ?_
      dsimp [φ]; rw [add_le_add_iff_right, mul_le_mul_iff_right₀ hα_pos]
    unfold empiricalQuantile; dsimp only
    have hk : quantileRankIndex U.card q < ((U.val.map f).sort (· ≤ ·)).length := by
      simpa using quantileRankIndex_lt hU.card_pos q
    have hEq_list : (U.val.map (fun i ↦ α * f i + β)).sort (· ≤ ·) =
        ((U.val.map f).sort (· ≤ ·)).map φ := by rw [hmap_val, ← hmap_sort]
    have hget :
        ((U.val.map (fun i ↦ α * f i + β)).sort (· ≤ ·))[quantileRankIndex U.card q]'(by
          rw [hEq_list, List.length_map]; exact hk) =
          (((U.val.map f).sort (· ≤ ·)).map φ)[quantileRankIndex U.card q]'(by
            rw [List.length_map]; exact hk) := by congr 1
    rw [hget, List.getElem_map]

/-- Translation equivariance of the empirical quantile under an additive offset $\beta$. -/
theorem empiricalQuantile_add_const (U : Finset V) (hU : U.Nonempty) (q β : ℝ) (f : V → ℝ) :
    empiricalQuantile U hU q (fun i ↦ f i + β) = empiricalQuantile U hU q f + β := by
  simpa using empiricalQuantile_affine U hU q zero_le_one β f

/-- Non-expansive ($\ell^\infty$-Lipschitz with constant $1$) stability of the empirical quantile:
uniform pointwise error at most $B$ on $U$ perturbs any quantile by at most $B$. -/
theorem abs_empiricalQuantile_sub_le (U : Finset V) (hU : U.Nonempty) (q : ℝ) {f g : V → ℝ}
    {B : ℝ} (hB : ∀ i ∈ U, |f i - g i| ≤ B) :
    |empiricalQuantile U hU q f - empiricalQuantile U hU q g| ≤ B := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hle := empiricalQuantile_mono_field U hU q (f := f) (g := fun i ↦ g i + B) fun i hi ↦ by
      linarith [(abs_sub_le_iff.mp (hB i hi)).1]
    rw [empiricalQuantile_add_const] at hle; linarith
  · have hle := empiricalQuantile_mono_field U hU q (f := g) (g := fun i ↦ f i + B) fun i hi ↦ by
      linarith [(abs_sub_le_iff.mp (hB i hi)).2]
    rw [empiricalQuantile_add_const] at hle; linarith

/-! ### Mechanism-aware activation and recovery interval metrics -/

/-- Ventricular activation onset time $T_{\mathrm{vent,on}}$ ($0.05$ ventricular quantile). -/
noncomputable def ventActivationOnset (V_vent : Finset V) (hVent : V_vent.Nonempty)
    (T : V → ℝ) : ℝ :=
  empiricalQuantile V_vent hVent (5 / 100) T

theorem ventActivationOnset_def (V_vent : Finset V) (hVent : V_vent.Nonempty) (T : V → ℝ) :
    ventActivationOnset V_vent hVent T = empiricalQuantile V_vent hVent (5 / 100) T := by rfl

/-- Ventricular activation offset time $T_{\mathrm{vent,off}}$ ($0.95$ ventricular quantile). -/
noncomputable def ventActivationOffset (V_vent : Finset V) (hVent : V_vent.Nonempty)
    (T : V → ℝ) : ℝ :=
  empiricalQuantile V_vent hVent (95 / 100) T

theorem ventActivationOffset_def (V_vent : Finset V) (hVent : V_vent.Nonempty) (T : V → ℝ) :
    ventActivationOffset V_vent hVent T = empiricalQuantile V_vent hVent (95 / 100) T := by rfl

/-- Atrial activation onset time $T_{\mathrm{atr,on}}$ ($0.05$ atrial quantile). -/
noncomputable def atrialActivationOnset (V_atr : Finset V) (hAtr : V_atr.Nonempty)
    (T : V → ℝ) : ℝ :=
  empiricalQuantile V_atr hAtr (5 / 100) T

theorem atrialActivationOnset_def (V_atr : Finset V) (hAtr : V_atr.Nonempty) (T : V → ℝ) :
    atrialActivationOnset V_atr hAtr T = empiricalQuantile V_atr hAtr (5 / 100) T := by rfl

/-- Mechanism-aware QRS duration proxy $d_{\mathrm{QRS}} = T_{\mathrm{vent,off}} -
T_{\mathrm{vent,on}}$ measuring ventricular activation spread. -/
noncomputable def qrsDurationProxy (V_vent : Finset V) (hVent : V_vent.Nonempty) (T : V → ℝ) : ℝ :=
  ventActivationOffset V_vent hVent T - ventActivationOnset V_vent hVent T

theorem qrsDurationProxy_def (V_vent : Finset V) (hVent : V_vent.Nonempty) (T : V → ℝ) :
    qrsDurationProxy V_vent hVent T =
      ventActivationOffset V_vent hVent T - ventActivationOnset V_vent hVent T := by rfl

/-- Mechanism-aware PR delay proxy $d_{\mathrm{PR}} = T_{\mathrm{vent,on}} - T_{\mathrm{atr,on}}$
measuring atrial-to-ventricular activation delay. -/
noncomputable def prDelayProxy (V_vent : Finset V) (hVent : V_vent.Nonempty)
    (V_atr : Finset V) (hAtr : V_atr.Nonempty) (T : V → ℝ) : ℝ :=
  ventActivationOnset V_vent hVent T - atrialActivationOnset V_atr hAtr T

theorem prDelayProxy_def (V_vent : Finset V) (hVent : V_vent.Nonempty)
    (V_atr : Finset V) (hAtr : V_atr.Nonempty) (T : V → ℝ) :
    prDelayProxy V_vent hVent V_atr hAtr T =
      ventActivationOnset V_vent hVent T - atrialActivationOnset V_atr hAtr T := by rfl

/-- Mechanism-aware recovery-based QT proxy $d_{\mathrm{QT,rec}} =
\mathrm{quantile}_{0.95}\{R_i : i \in V_{\mathrm{vent}}\} - T_{\mathrm{vent,on}}$. -/
noncomputable def qtRecoveryProxy (V_vent : Finset V) (hVent : V_vent.Nonempty)
    (T R : V → ℝ) : ℝ :=
  empiricalQuantile V_vent hVent (95 / 100) R - ventActivationOnset V_vent hVent T

theorem qtRecoveryProxy_def (V_vent : Finset V) (hVent : V_vent.Nonempty) (T R : V → ℝ) :
    qtRecoveryProxy V_vent hVent T R =
      empiricalQuantile V_vent hVent (95 / 100) R - ventActivationOnset V_vent hVent T := by rfl

/-- The QRS duration proxy is always nonnegative for any activation field $T$. -/
theorem qrsDurationProxy_nonneg (V_vent : Finset V) (hVent : V_vent.Nonempty) (T : V → ℝ) :
    0 ≤ qrsDurationProxy V_vent hVent T := by
  unfold qrsDurationProxy ventActivationOffset ventActivationOnset
  exact sub_nonneg.mpr (empiricalQuantile_mono_level V_vent hVent (by norm_num) T)

/-- Whenever every ventricular node repolarizes at or after its activation time ($T_i \le R_i$ on
$V_{\mathrm{vent}}$), the recovery-based QT proxy dominates the QRS duration proxy. -/
theorem qrsDurationProxy_le_qtRecoveryProxy (V_vent : Finset V) (hVent : V_vent.Nonempty)
    {T R : V → ℝ} (hTR : ∀ i ∈ V_vent, T i ≤ R i) :
    qrsDurationProxy V_vent hVent T ≤ qtRecoveryProxy V_vent hVent T R := by
  unfold qrsDurationProxy qtRecoveryProxy ventActivationOffset
  exact sub_le_sub_right (empiricalQuantile_mono_field V_vent hVent (95 / 100) hTR) _

/-- Under physiological post-activation recovery ($T_i \le R_i$ on $V_{\mathrm{vent}}$), the
recovery-based QT proxy is nonnegative. -/
theorem qtRecoveryProxy_nonneg (V_vent : Finset V) (hVent : V_vent.Nonempty)
    {T R : V → ℝ} (hTR : ∀ i ∈ V_vent, T i ≤ R i) :
    0 ≤ qtRecoveryProxy V_vent hVent T R :=
  (qrsDurationProxy_nonneg V_vent hVent T).trans
    (qrsDurationProxy_le_qtRecoveryProxy V_vent hVent hTR)

/-- If every atrial node activates strictly before every ventricular node, the PR delay proxy is
strictly positive. -/
theorem prDelayProxy_pos_of_atrial_before_vent (V_vent : Finset V) (hVent : V_vent.Nonempty)
    (V_atr : Finset V) (hAtr : V_atr.Nonempty) {T : V → ℝ}
    (hOrder : ∀ i ∈ V_atr, ∀ j ∈ V_vent, T i < T j) :
    0 < prDelayProxy V_vent hVent V_atr hAtr T := by
  unfold prDelayProxy ventActivationOnset atrialActivationOnset
  obtain ⟨i, hi, hEqAtr⟩ := exists_mem_eq_empiricalQuantile V_atr hAtr (5 / 100) T
  obtain ⟨j, hj, hEqVent⟩ := exists_mem_eq_empiricalQuantile V_vent hVent (5 / 100) T
  rw [hEqAtr, hEqVent]
  exact sub_pos.mpr (hOrder i hi j hj)

/-- Affine time-calibration equivariance of `qrsDurationProxy`: scaling activation times by
$\alpha \ge 0$ scales QRS duration by $\alpha$, and any global time offset $\beta$ cancels. -/
theorem qrsDurationProxy_affine (V_vent : Finset V) (hVent : V_vent.Nonempty) {α : ℝ}
    (hα : 0 ≤ α) (β : ℝ) (T : V → ℝ) :
    qrsDurationProxy V_vent hVent (fun i ↦ α * T i + β) = α * qrsDurationProxy V_vent hVent T := by
  unfold qrsDurationProxy ventActivationOffset ventActivationOnset
  rw [empiricalQuantile_affine V_vent hVent (95 / 100) hα β T,
    empiricalQuantile_affine V_vent hVent (5 / 100) hα β T]
  ring

@[simp]
theorem qrsDurationProxy_add_const (V_vent : Finset V) (hVent : V_vent.Nonempty) (β : ℝ)
    (T : V → ℝ) :
    qrsDurationProxy V_vent hVent (fun i ↦ T i + β) = qrsDurationProxy V_vent hVent T := by
  simpa using qrsDurationProxy_affine V_vent hVent zero_le_one β T

/-- Affine time-calibration equivariance of `prDelayProxy`: scaling activation times by
$\alpha \ge 0$ scales PR delay by $\alpha$, and any global time offset $\beta$ cancels. -/
theorem prDelayProxy_affine (V_vent : Finset V) (hVent : V_vent.Nonempty)
    (V_atr : Finset V) (hAtr : V_atr.Nonempty) {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (T : V → ℝ) :
    prDelayProxy V_vent hVent V_atr hAtr (fun i ↦ α * T i + β) =
      α * prDelayProxy V_vent hVent V_atr hAtr T := by
  unfold prDelayProxy ventActivationOnset atrialActivationOnset
  rw [empiricalQuantile_affine V_vent hVent (5 / 100) hα β T,
    empiricalQuantile_affine V_atr hAtr (5 / 100) hα β T]
  ring

@[simp]
theorem prDelayProxy_add_const (V_vent : Finset V) (hVent : V_vent.Nonempty)
    (V_atr : Finset V) (hAtr : V_atr.Nonempty) (β : ℝ) (T : V → ℝ) :
    prDelayProxy V_vent hVent V_atr hAtr (fun i ↦ T i + β) =
      prDelayProxy V_vent hVent V_atr hAtr T := by
  simpa using prDelayProxy_affine V_vent hVent V_atr hAtr zero_le_one β T

/-- Joint affine time-calibration equivariance of `qtRecoveryProxy`. -/
theorem qtRecoveryProxy_affine (V_vent : Finset V) (hVent : V_vent.Nonempty) {α : ℝ}
    (hα : 0 ≤ α) (β : ℝ) (T R : V → ℝ) :
    qtRecoveryProxy V_vent hVent (fun i ↦ α * T i + β) (fun i ↦ α * R i + β) =
      α * qtRecoveryProxy V_vent hVent T R := by
  unfold qtRecoveryProxy ventActivationOnset
  rw [empiricalQuantile_affine V_vent hVent (95 / 100) hα β R,
    empiricalQuantile_affine V_vent hVent (5 / 100) hα β T]
  ring

private theorem abs_sub_sub_le (a b c d : ℝ) : |(a - b) - (c - d)| ≤ |a - c| + |b - d| := by
  have hEq : (a - b) - (c - d) = (a - c) + (d - b) := by ring
  rw [hEq]
  exact (abs_add_le (a - c) (d - b)).trans_eq (by rw [abs_sub_comm d b])

/-- Uniform perturbation stability of `qrsDurationProxy`: if $x$ approximates $T$ within $B$
across $V_{\mathrm{vent}}$, their QRS duration proxies differ by at most $2B$. -/
theorem abs_qrsDurationProxy_sub_le (V_vent : Finset V) (hVent : V_vent.Nonempty)
    {x T : V → ℝ} {B : ℝ} (hB : ∀ i ∈ V_vent, |x i - T i| ≤ B) :
    |qrsDurationProxy V_vent hVent x - qrsDurationProxy V_vent hVent T| ≤ 2 * B := by
  unfold qrsDurationProxy ventActivationOffset ventActivationOnset
  have hOff := abs_empiricalQuantile_sub_le V_vent hVent (95 / 100) hB
  have hOn := abs_empiricalQuantile_sub_le V_vent hVent (5 / 100) hB
  have htri := abs_sub_sub_le (empiricalQuantile V_vent hVent (95 / 100) x)
    (empiricalQuantile V_vent hVent (5 / 100) x)
    (empiricalQuantile V_vent hVent (95 / 100) T)
    (empiricalQuantile V_vent hVent (5 / 100) T)
  linarith

/-- Chamber-wise perturbation stability of `prDelayProxy` under separate atrial and ventricular
timing error bounds $B_{\mathrm{atr}}$ and $B_{\mathrm{vent}}$. -/
theorem abs_prDelayProxy_sub_le_of_chamber_bounds (V_vent : Finset V) (hVent : V_vent.Nonempty)
    (V_atr : Finset V) (hAtr : V_atr.Nonempty) {x T : V → ℝ} {B_vent B_atr : ℝ}
    (hB_vent : ∀ i ∈ V_vent, |x i - T i| ≤ B_vent)
    (hB_atr : ∀ i ∈ V_atr, |x i - T i| ≤ B_atr) :
    |prDelayProxy V_vent hVent V_atr hAtr x - prDelayProxy V_vent hVent V_atr hAtr T| ≤
      B_vent + B_atr := by
  unfold prDelayProxy ventActivationOnset atrialActivationOnset
  have hV := abs_empiricalQuantile_sub_le V_vent hVent (5 / 100) hB_vent
  have hA := abs_empiricalQuantile_sub_le V_atr hAtr (5 / 100) hB_atr
  have htri := abs_sub_sub_le (empiricalQuantile V_vent hVent (5 / 100) x)
    (empiricalQuantile V_atr hAtr (5 / 100) x)
    (empiricalQuantile V_vent hVent (5 / 100) T)
    (empiricalQuantile V_atr hAtr (5 / 100) T)
  linarith

/-- Global uniform perturbation stability of `prDelayProxy`: if $\|x - T\|_\infty \le B$ on $V$,
then $|d_{\mathrm{PR}}(x) - d_{\mathrm{PR}}(T)| \le 2B$. -/
theorem abs_prDelayProxy_sub_le (V_vent : Finset V) (hVent : V_vent.Nonempty)
    (V_atr : Finset V) (hAtr : V_atr.Nonempty) {x T : V → ℝ} {B : ℝ}
    (hB : ∀ i, |x i - T i| ≤ B) :
    |prDelayProxy V_vent hVent V_atr hAtr x - prDelayProxy V_vent hVent V_atr hAtr T| ≤ 2 * B := by
  have h := abs_prDelayProxy_sub_le_of_chamber_bounds V_vent hVent V_atr hAtr
    (fun i _ ↦ hB i) (fun i _ ↦ hB i)
  linarith

/-- Perturbation stability of `qtRecoveryProxy` under ventricular activation error $B_T$ and
ventricular recovery error $B_R$. -/
theorem abs_qtRecoveryProxy_sub_le (V_vent : Finset V) (hVent : V_vent.Nonempty)
    {x T R' R : V → ℝ} {B_T B_R : ℝ}
    (hB_T : ∀ i ∈ V_vent, |x i - T i| ≤ B_T)
    (hB_R : ∀ i ∈ V_vent, |R' i - R i| ≤ B_R) :
    |qtRecoveryProxy V_vent hVent x R' - qtRecoveryProxy V_vent hVent T R| ≤ B_R + B_T := by
  unfold qtRecoveryProxy ventActivationOnset
  have hR := abs_empiricalQuantile_sub_le V_vent hVent (95 / 100) hB_R
  have hT := abs_empiricalQuantile_sub_le V_vent hVent (5 / 100) hB_T
  have htri := abs_sub_sub_le (empiricalQuantile V_vent hVent (95 / 100) R')
    (empiricalQuantile V_vent hVent (5 / 100) x)
    (empiricalQuantile V_vent hVent (95 / 100) R)
    (empiricalQuantile V_vent hVent (5 / 100) T)
  linarith

end EmpiricalQuantile

/-! ### Recovery plausibility score -/

section RecoveryScore

/-- Policy-weighted recovery plausibility score
$s_{\mathrm{rep}} = \bigl(\sum_m w_m q_m\bigr) / \bigl(\sum_m w_m\bigr)$ aggregating normalized
repolarization quality components. -/
noncomputable def recoveryPlausibilityScore {M : Type*} [Fintype M] (w q : M → ℝ) : ℝ :=
  (∑ m, w m * q m) / (∑ m, w m)

theorem recoveryPlausibilityScore_def {M : Type*} [Fintype M] (w q : M → ℝ) :
    recoveryPlausibilityScore w q = (∑ m, w m * q m) / (∑ m, w m) := by rfl

/-- Sharp convex-combination bounds on `recoveryPlausibilityScore`: if every component score lies
in $[\mathrm{lo}, \mathrm{hi}]$, then $s_{\mathrm{rep}} \in [\mathrm{lo}, \mathrm{hi}]$. -/
theorem recoveryPlausibilityScore_bounds {M : Type*} [Fintype M] {w q : M → ℝ} {lo hi : ℝ}
    (hw_nonneg : ∀ m, 0 ≤ w m) (hw_pos : 0 < ∑ m, w m)
    (hq : ∀ m, lo ≤ q m ∧ q m ≤ hi) :
    lo ≤ recoveryPlausibilityScore w q ∧ recoveryPlausibilityScore w q ≤ hi := by
  unfold recoveryPlausibilityScore
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hw_pos, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hq m).1 (hw_nonneg m)
  · rw [div_le_iff₀ hw_pos, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hq m).2 (hw_nonneg m)

/-- When every normalized component score satisfies $q_m \in [0, 100]$, the aggregate recovery
plausibility score satisfies $s_{\mathrm{rep}} \in [0, 100]$. -/
theorem recoveryPlausibilityScore_mem_Icc {M : Type*} [Fintype M] {w q : M → ℝ}
    (hw_nonneg : ∀ m, 0 ≤ w m) (hw_pos : 0 < ∑ m, w m)
    (hq : ∀ m, q m ∈ Set.Icc 0 100) :
    recoveryPlausibilityScore w q ∈ Set.Icc 0 100 :=
  recoveryPlausibilityScore_bounds hw_nonneg hw_pos hq

/-- Pointwise monotonicity of `recoveryPlausibilityScore` in the component scores $q$. -/
theorem recoveryPlausibilityScore_mono {M : Type*} [Fintype M] {w q₁ q₂ : M → ℝ}
    (hw_nonneg : ∀ m, 0 ≤ w m) (hw_pos : 0 < ∑ m, w m)
    (hq : ∀ m, q₁ m ≤ q₂ m) :
    recoveryPlausibilityScore w q₁ ≤ recoveryPlausibilityScore w q₂ := by
  unfold recoveryPlausibilityScore
  rw [div_le_div_iff_of_pos_right hw_pos]
  exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hq m) (hw_nonneg m)

theorem recoveryPlausibilityScore_const {M : Type*} [Fintype M] {w : M → ℝ}
    (hw_pos : 0 < ∑ m, w m) (c : ℝ) :
    recoveryPlausibilityScore w (fun _ ↦ c) = c := by
  unfold recoveryPlausibilityScore
  rw [← Finset.sum_mul, mul_div_cancel_left₀ c hw_pos.ne']

end RecoveryScore

/-! ### Two-stage morphology curation policies and feature-space coverage -/

section CurationAndCoverage

/-- Stage-1 per-sample diagnostic summary bundling unconditional hard-failure flags, recovery
plausibility score $s_{\mathrm{rep}}$, signed Lead-II T-wave amplitude, and extracted timing
intervals. -/
@[ext]
structure DiagnosticsRecord where
  /-- Flag for gross conduction sequence reversal, gap, or causal predecessor violation. -/
  grossActivationOrderFailure : Bool
  /-- Flag for flatline-like simulated ECG traces across leads. -/
  flatlineTrace : Bool
  /-- Flag for missing simulated QRS complexes. -/
  missingQRS : Bool
  /-- Flag for global QRS polarity inversion across leads. -/
  globalQRSInversion : Bool
  /-- Flag for implausible P-QRS-T wave ordering. -/
  implausibleWaveOrdering : Bool
  /-- Aggregate recovery plausibility score $s_{\mathrm{rep}}$. -/
  sRep : ℝ
  /-- Signed Lead-II T-wave amplitude (positive for upright Lead-II T polarity). -/
  leadIITAmplitude : ℝ
  /-- Extracted QRS duration diagnostic. -/
  qrsDuration : ℝ
  /-- Extracted PR delay diagnostic. -/
  prDelay : ℝ
  /-- Extracted QT duration diagnostic. -/
  qtDuration : ℝ

/-- Disjunction of all Stage-1 gross failure flags triggering unconditional Stage-2 rejection. -/
def DiagnosticsRecord.hasHardFailure (d : DiagnosticsRecord) : Bool :=
  d.grossActivationOrderFailure || d.flatlineTrace || d.missingQRS ||
    d.globalQRSInversion || d.implausibleWaveOrdering

theorem DiagnosticsRecord.hasHardFailure_def (d : DiagnosticsRecord) :
    d.hasHardFailure =
      (d.grossActivationOrderFailure || d.flatlineTrace || d.missingQRS ||
        d.globalQRSInversion || d.implausibleWaveOrdering) := by rfl

@[simp, grind =]
theorem DiagnosticsRecord.hasHardFailure_eq_false_iff (d : DiagnosticsRecord) :
    d.hasHardFailure = false ↔
      d.grossActivationOrderFailure = false ∧ d.flatlineTrace = false ∧
        d.missingQRS = false ∧ d.globalQRSInversion = false ∧
        d.implausibleWaveOrdering = false := by
  simp [DiagnosticsRecord.hasHardFailure, Bool.or_eq_false_iff, and_assoc]

/-- Construct a `DiagnosticsRecord` directly from latent activation and recovery fields $T, R$,
component recovery weights and scores $w, q$, Lead-II T-wave amplitude, and hard-failure flags. -/
noncomputable def DiagnosticsRecord.ofLatentFields {V M : Type*} [Fintype M]
    (V_vent : Finset V) (hVent : V_vent.Nonempty) (V_atr : Finset V) (hAtr : V_atr.Nonempty)
    (T R : V → ℝ) (w q : M → ℝ) (leadIITAmplitude : ℝ)
    (grossActivationOrderFailure flatlineTrace missingQRS globalQRSInversion
      implausibleWaveOrdering : Bool := false) : DiagnosticsRecord :=
  ⟨grossActivationOrderFailure, flatlineTrace, missingQRS, globalQRSInversion,
    implausibleWaveOrdering, recoveryPlausibilityScore w q, leadIITAmplitude,
    qrsDurationProxy V_vent hVent T, prDelayProxy V_vent hVent V_atr hAtr T,
    qtRecoveryProxy V_vent hVent T R⟩

theorem DiagnosticsRecord.ofLatentFields_def {V M : Type*} [Fintype M]
    (V_vent : Finset V) (hVent : V_vent.Nonempty) (V_atr : Finset V) (hAtr : V_atr.Nonempty)
    (T R : V → ℝ) (w q : M → ℝ) (leadIITAmplitude : ℝ)
    (grossActivationOrderFailure flatlineTrace missingQRS globalQRSInversion
      implausibleWaveOrdering : Bool := false) :
    DiagnosticsRecord.ofLatentFields V_vent hVent V_atr hAtr T R w q leadIITAmplitude
        grossActivationOrderFailure flatlineTrace missingQRS globalQRSInversion
        implausibleWaveOrdering =
      ⟨grossActivationOrderFailure, flatlineTrace, missingQRS, globalQRSInversion,
        implausibleWaveOrdering, recoveryPlausibilityScore w q, leadIITAmplitude,
        qrsDurationProxy V_vent hVent T, prDelayProxy V_vent hVent V_atr hAtr T,
        qtRecoveryProxy V_vent hVent T R⟩ := by rfl

/-- Discretize a `DiagnosticsRecord` into an integer-indexed multi-feature bin tuple. -/
noncomputable def DiagnosticsRecord.featureBin (hQRS hQT hT : ℝ) (d : DiagnosticsRecord) :
    ℤ × ℤ × ℤ × Bool :=
  (⌊d.qrsDuration / hQRS⌋, ⌊d.qtDuration / hQT⌋, ⌊d.leadIITAmplitude / hT⌋,
    decide (0 < d.leadIITAmplitude))

/-- Stage-2 experiment-specific acceptance policy combining unconditional hard-failure exclusion
with a recovery-score threshold, optional positive Lead-II T-wave polarity gate, and admissible
interval windows. -/
@[ext]
structure AcceptancePolicy where
  /-- Minimum acceptable recovery plausibility score $s_{\mathrm{rep}}$. -/
  sRepThreshold : ℝ
  /-- Whether strictly positive Lead-II T-wave polarity is required. -/
  requirePositiveLeadIIT : Bool
  /-- Lower bound on admissible QRS duration. -/
  qrsMin : ℝ
  /-- Upper bound on admissible QRS duration. -/
  qrsMax : ℝ
  /-- Lower bound on admissible PR delay. -/
  prMin : ℝ
  /-- Upper bound on admissible PR delay. -/
  prMax : ℝ
  /-- Lower bound on admissible QT duration. -/
  qtMin : ℝ
  /-- Upper bound on admissible QT duration. -/
  qtMax : ℝ

/-- Stage-2 acceptance predicate: a sample is accepted iff no hard-failure flag is raised, its
recovery plausibility score meets `sRepThreshold`, the Lead-II T-polarity gate holds if enabled,
and its QRS, PR, and QT intervals lie within the policy windows. -/
def AcceptancePolicy.Accepts (P : AcceptancePolicy) (d : DiagnosticsRecord) : Prop :=
  d.hasHardFailure = false ∧
    P.sRepThreshold ≤ d.sRep ∧
    (P.requirePositiveLeadIIT = true → 0 < d.leadIITAmplitude) ∧
    d.qrsDuration ∈ Set.Icc P.qrsMin P.qrsMax ∧
    d.prDelay ∈ Set.Icc P.prMin P.prMax ∧
    d.qtDuration ∈ Set.Icc P.qtMin P.qtMax

theorem AcceptancePolicy.accepts_def (P : AcceptancePolicy) (d : DiagnosticsRecord) :
    P.Accepts d =
      (d.hasHardFailure = false ∧ P.sRepThreshold ≤ d.sRep ∧
        (P.requirePositiveLeadIIT = true → 0 < d.leadIITAmplitude) ∧
        d.qrsDuration ∈ Set.Icc P.qrsMin P.qrsMax ∧
        d.prDelay ∈ Set.Icc P.prMin P.prMax ∧
        d.qtDuration ∈ Set.Icc P.qtMin P.qtMax) := by rfl

noncomputable instance (P : AcceptancePolicy) : DecidablePred P.Accepts :=
  fun _ ↦ Classical.propDecidable _

/-- Any sample with a hard-failure flag is unconditionally rejected under every Stage-2 policy. -/
theorem AcceptancePolicy.not_accepts_of_hasHardFailure (P : AcceptancePolicy)
    {d : DiagnosticsRecord} (hfail : d.hasHardFailure = true) : ¬ P.Accepts d :=
  fun hacc ↦ Bool.noConfusion (hfail.symm.trans hacc.1)

/-- Policy refinement preorder: `P₁.Refines P₂` means every threshold and gate of `P₁` is at least
as strict as the corresponding requirement of `P₂`. -/
def AcceptancePolicy.Refines (P₁ P₂ : AcceptancePolicy) : Prop :=
  P₂.sRepThreshold ≤ P₁.sRepThreshold ∧
    (P₂.requirePositiveLeadIIT = true → P₁.requirePositiveLeadIIT = true) ∧
    P₂.qrsMin ≤ P₁.qrsMin ∧ P₁.qrsMax ≤ P₂.qrsMax ∧
    P₂.prMin ≤ P₁.prMin ∧ P₁.prMax ≤ P₂.prMax ∧
    P₂.qtMin ≤ P₁.qtMin ∧ P₁.qtMax ≤ P₂.qtMax

theorem AcceptancePolicy.Refines.refl (P : AcceptancePolicy) : P.Refines P :=
  ⟨le_rfl, id, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem AcceptancePolicy.Refines.trans {P₁ P₂ P₃ : AcceptancePolicy}
    (h₁₂ : P₁.Refines P₂) (h₂₃ : P₂.Refines P₃) : P₁.Refines P₃ :=
  ⟨h₂₃.1.trans h₁₂.1, fun h ↦ h₁₂.2.1 (h₂₃.2.1 h),
    h₂₃.2.2.1.trans h₁₂.2.2.1, h₁₂.2.2.2.1.trans h₂₃.2.2.2.1,
    h₂₃.2.2.2.2.1.trans h₁₂.2.2.2.2.1, h₁₂.2.2.2.2.2.1.trans h₂₃.2.2.2.2.2.1,
    h₂₃.2.2.2.2.2.2.1.trans h₁₂.2.2.2.2.2.2.1, h₁₂.2.2.2.2.2.2.2.trans h₂₃.2.2.2.2.2.2.2⟩

theorem AcceptancePolicy.Accepts.mono_of_refines {P₁ P₂ : AcceptancePolicy}
    (href : P₁.Refines P₂) {d : DiagnosticsRecord} (hacc : P₁.Accepts d) :
    P₂.Accepts d := by
  rcases href with ⟨hs, hpol, hqrs1, hqrs2, hpr1, hpr2, hqt1, hqt2⟩
  rcases hacc with ⟨hhard, hs1, hpol1, hqrs, hpr, hqt⟩
  exact ⟨hhard, hs.trans hs1, fun hp2 ↦ hpol1 (hpol hp2),
    ⟨hqrs1.trans hqrs.1, hqrs.2.trans hqrs2⟩,
    ⟨hpr1.trans hpr.1, hpr.2.trans hpr2⟩,
    ⟨hqt1.trans hqt.1, hqt.2.trans hqt2⟩⟩

/-- Finite subset of diagnostic records accepted under Stage-2 policy `P`. -/
noncomputable def acceptedFinset (P : AcceptancePolicy) (samples : Finset DiagnosticsRecord) :
    Finset DiagnosticsRecord :=
  samples.filter P.Accepts

theorem acceptedFinset_def (P : AcceptancePolicy) (samples : Finset DiagnosticsRecord) :
    acceptedFinset P samples = samples.filter P.Accepts := by rfl

@[simp, grind =]
theorem mem_acceptedFinset {P : AcceptancePolicy} {samples : Finset DiagnosticsRecord}
    {d : DiagnosticsRecord} :
    d ∈ acceptedFinset P samples ↔ d ∈ samples ∧ P.Accepts d :=
  Finset.mem_filter

/-- Policy-refinement monotonicity: if `P₁` refines `P₂`, every sample accepted by `P₁` is also
accepted by `P₂`. -/
theorem acceptedFinset_mono_of_refines {P₁ P₂ : AcceptancePolicy} (href : P₁.Refines P₂)
    (samples : Finset DiagnosticsRecord) :
    acceptedFinset P₁ samples ⊆ acceptedFinset P₂ samples := by
  intro d hd
  rw [mem_acceptedFinset] at hd ⊢
  exact ⟨hd.1, hd.2.mono_of_refines href⟩

/-- Broad recovery-score throughput-screening policy (`requirePositiveLeadIIT = false` with
higher `sRepThreshold`). -/
def e2ThroughputPolicy (sRepHigh qrsMin qrsMax prMin prMax qtMin qtMax : ℝ) : AcceptancePolicy :=
  ⟨sRepHigh, false, qrsMin, qrsMax, prMin, prMax, qtMin, qtMax⟩

/-- Balanced multi-lead morphology-curation policy (`requirePositiveLeadIIT = true` with
moderate `sRepThreshold`), enforcing upright Lead-II T-wave polarity. -/
def e6CurationPolicy (sRepBalanced qrsMin qrsMax prMin prMax qtMin qtMax : ℝ) : AcceptancePolicy :=
  ⟨sRepBalanced, true, qrsMin, qrsMax, prMin, prMax, qtMin, qtMax⟩

theorem e6CurationPolicy_def (sRepBalanced qrsMin qrsMax prMin prMax qtMin qtMax : ℝ) :
    e6CurationPolicy sRepBalanced qrsMin qrsMax prMin prMax qtMin qtMax =
      ⟨sRepBalanced, true, qrsMin, qrsMax, prMin, prMax, qtMin, qtMax⟩ := by rfl

/-- Whenever the throughput-screening threshold exceeds the balanced curation threshold
($s_{\mathrm{rep,bal}} < s_{\mathrm{rep,high}}$), `e2ThroughputPolicy` and `e6CurationPolicy`
are incomparable in the policy refinement order. -/
theorem e2_e6_incomparable {sRepBalanced sRepHigh qrsMin qrsMax prMin prMax qtMin qtMax : ℝ}
    (hstrict : sRepBalanced < sRepHigh) :
    ¬ (e2ThroughputPolicy sRepHigh qrsMin qrsMax prMin prMax qtMin qtMax).Refines
        (e6CurationPolicy sRepBalanced qrsMin qrsMax prMin prMax qtMin qtMax) ∧
      ¬ (e6CurationPolicy sRepBalanced qrsMin qrsMax prMin prMax qtMin qtMax).Refines
        (e2ThroughputPolicy sRepHigh qrsMin qrsMax prMin prMax qtMin qtMax) :=
  ⟨fun href ↦ Bool.noConfusion (href.2.1 rfl),
    fun href ↦ by have hs : sRepHigh ≤ sRepBalanced := href.1; linarith⟩

/-- Concrete three-sample batch illustrating the non-monotone trade-off between throughput
screening (`e2ThroughputPolicy`) and balanced morphology curation (`e6CurationPolicy`): the
throughput screen accepts a high-$s_{\mathrm{rep}}$ negative-Lead-II-T sample rejected by final
curation, while rejecting two upright-Lead-II-T samples with moderate $s_{\mathrm{rep}}$ accepted
by final curation, resulting in strictly lower throughput yield ($1 < 2$). -/
theorem exists_nonmonotone_e2_e6_sample_batch :
    let P_E2 := e2ThroughputPolicy 80 60 120 120 220 300 440
    let P_E6 := e6CurationPolicy 65 60 120 120 220 300 440
    ∃ (samples : Finset DiagnosticsRecord) (dNegT dModA dModB : DiagnosticsRecord),
      dNegT ∈ acceptedFinset P_E2 samples ∧ dNegT ∉ acceptedFinset P_E6 samples ∧
        dModA ∈ acceptedFinset P_E6 samples ∧ dModA ∉ acceptedFinset P_E2 samples ∧
        dModB ∈ acceptedFinset P_E6 samples ∧ dModB ∉ acceptedFinset P_E2 samples ∧
        (acceptedFinset P_E2 samples).card < (acceptedFinset P_E6 samples).card := by
  classical
  let P_E2 := e2ThroughputPolicy 80 60 120 120 220 300 440
  let P_E6 := e6CurationPolicy 65 60 120 120 220 300 440
  let dNegT : DiagnosticsRecord :=
    ⟨false, false, false, false, false, 85, -(1 / 10), 85, 160, 360⟩
  let dModA : DiagnosticsRecord := ⟨false, false, false, false, false, 72, 2 / 10, 84, 155, 355⟩
  let dModB : DiagnosticsRecord := ⟨false, false, false, false, false, 75, 3 / 10, 88, 165, 365⟩
  let samples : Finset DiagnosticsRecord := {dNegT, dModA, dModB}
  have hne_AB : dModA ≠ dModB := fun h ↦ by
    have hs := congrArg DiagnosticsRecord.sRep h; norm_num [dModA, dModB] at hs
  have hdNegT_E2 : P_E2.Accepts dNegT := by
    norm_num [P_E2, e2ThroughputPolicy, AcceptancePolicy.Accepts,
      DiagnosticsRecord.hasHardFailure, dNegT]
  have hdNegT_not_E6 : ¬ P_E6.Accepts dNegT := fun h ↦ by
    have hpos := h.2.2.1 rfl; norm_num [dNegT] at hpos
  have hdModA_E6 : P_E6.Accepts dModA := by
    norm_num [P_E6, e6CurationPolicy, AcceptancePolicy.Accepts,
      DiagnosticsRecord.hasHardFailure, dModA]
  have hdModA_not_E2 : ¬ P_E2.Accepts dModA := fun h ↦ by
    have hs := h.2.1; norm_num [P_E2, e2ThroughputPolicy, dModA] at hs
  have hdModB_E6 : P_E6.Accepts dModB := by
    norm_num [P_E6, e6CurationPolicy, AcceptancePolicy.Accepts,
      DiagnosticsRecord.hasHardFailure, dModB]
  have hdModB_not_E2 : ¬ P_E2.Accepts dModB := fun h ↦ by
    have hs := h.2.1; norm_num [P_E2, e2ThroughputPolicy, dModB] at hs
  have hmem_neg : dNegT ∈ samples := Finset.mem_insert_self _ _
  have hmem_A : dModA ∈ samples := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmem_B : dModB ∈ samples :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hSetE2 : acceptedFinset P_E2 samples = {dNegT} := by
    ext d; simp only [mem_acceptedFinset, samples, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      · rfl
      · exact (hdModA_not_E2 h).elim
      · exact (hdModB_not_E2 h).elim
    · rintro rfl; exact ⟨Or.inl rfl, hdNegT_E2⟩
  have hSetE6 : acceptedFinset P_E6 samples = {dModA, dModB} := by
    ext d; simp only [mem_acceptedFinset, samples, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      · exact (hdNegT_not_E6 h).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hdModA_E6⟩
      · exact ⟨Or.inr (Or.inr rfl), hdModB_E6⟩
  refine ⟨samples, dNegT, dModA, dModB,
    mem_acceptedFinset.mpr ⟨hmem_neg, hdNegT_E2⟩,
    fun h ↦ hdNegT_not_E6 (mem_acceptedFinset.mp h).2,
    mem_acceptedFinset.mpr ⟨hmem_A, hdModA_E6⟩,
    fun h ↦ hdModA_not_E2 (mem_acceptedFinset.mp h).2,
    mem_acceptedFinset.mpr ⟨hmem_B, hdModB_E6⟩,
    fun h ↦ hdModB_not_E2 (mem_acceptedFinset.mp h).2, ?_⟩
  rw [hSetE2, hSetE6, Finset.card_singleton, Finset.card_pair hne_AB]
  omega

/-- Occupied admissible feature bins `(A.image binOf) ∩ admBins` realized by an accepted sample
set `A`. -/
def occupiedAdmissibleBins {Sample Bin : Type*} [DecidableEq Bin] (A : Finset Sample)
    (binOf : Sample → Bin) (admBins : Finset Bin) : Finset Bin :=
  A.image binOf ∩ admBins

theorem occupiedAdmissibleBins_def {Sample Bin : Type*} [DecidableEq Bin] (A : Finset Sample)
    (binOf : Sample → Bin) (admBins : Finset Bin) :
    occupiedAdmissibleBins A binOf admBins = A.image binOf ∩ admBins := by rfl

@[simp, grind =]
theorem mem_occupiedAdmissibleBins {Sample Bin : Type*} [DecidableEq Bin] {A : Finset Sample}
    {binOf : Sample → Bin} {admBins : Finset Bin} {b : Bin} :
    b ∈ occupiedAdmissibleBins A binOf admBins ↔ (∃ a ∈ A, binOf a = b) ∧ b ∈ admBins := by
  simp [occupiedAdmissibleBins]

theorem occupiedAdmissibleBins_eq_filter {Sample Bin : Type*} [DecidableEq Bin] (A : Finset Sample)
    (binOf : Sample → Bin) (admBins : Finset Bin) :
    occupiedAdmissibleBins A binOf admBins = admBins.filter (fun b ↦ ∃ a ∈ A, binOf a = b) := by
  ext b; simp [and_comm]

theorem occupiedAdmissibleBins_subset {Sample Bin : Type*} [DecidableEq Bin] (A : Finset Sample)
    (binOf : Sample → Bin) (admBins : Finset Bin) :
    occupiedAdmissibleBins A binOf admBins ⊆ admBins :=
  Finset.inter_subset_right

theorem occupiedAdmissibleBins_mono {Sample Bin : Type*} [DecidableEq Bin] {A₁ A₂ : Finset Sample}
    (hsub : A₁ ⊆ A₂) (binOf : Sample → Bin) (admBins : Finset Bin) :
    occupiedAdmissibleBins A₁ binOf admBins ⊆ occupiedAdmissibleBins A₂ binOf admBins :=
  Finset.inter_subset_inter_right (Finset.image_subset_image hsub)

theorem occupiedAdmissibleBins_union {Sample Bin : Type*} [DecidableEq Sample] [DecidableEq Bin]
    (A₁ A₂ : Finset Sample) (binOf : Sample → Bin) (admBins : Finset Bin) :
    occupiedAdmissibleBins (A₁ ∪ A₂) binOf admBins =
      occupiedAdmissibleBins A₁ binOf admBins ∪ occupiedAdmissibleBins A₂ binOf admBins := by
  rw [occupiedAdmissibleBins, Finset.image_union, Finset.union_inter_distrib_right]
  rfl

/-- Feature-space coverage $C = \#\{\text{occupied admissible bins}\} /
\#\{\text{admissible bins}\}$ quantifying discretized morphology diversity among accepted
samples. -/
noncomputable def featureSpaceCoverage {Sample Bin : Type*} [DecidableEq Bin] (A : Finset Sample)
    (binOf : Sample → Bin) (admBins : Finset Bin) : ℝ :=
  ((occupiedAdmissibleBins A binOf admBins).card : ℝ) / (admBins.card : ℝ)

theorem featureSpaceCoverage_def {Sample Bin : Type*} [DecidableEq Bin] (A : Finset Sample)
    (binOf : Sample → Bin) (admBins : Finset Bin) :
    featureSpaceCoverage A binOf admBins =
      (((A.image binOf ∩ admBins).card : ℝ) / (admBins.card : ℝ)) := by rfl

@[simp, grind =]
theorem featureSpaceCoverage_empty {Sample Bin : Type*} [DecidableEq Bin]
    (binOf : Sample → Bin) (admBins : Finset Bin) :
    featureSpaceCoverage (∅ : Finset Sample) binOf admBins = 0 := by
  simp [featureSpaceCoverage, occupiedAdmissibleBins]

/-- Feature-space coverage always lies in $[0, 1]$ whenever the admissible bin set is nonempty. -/
theorem featureSpaceCoverage_mem_Icc {Sample Bin : Type*} [DecidableEq Bin] (A : Finset Sample)
    (binOf : Sample → Bin) {admBins : Finset Bin} (hadm : admBins.Nonempty) :
    featureSpaceCoverage A binOf admBins ∈ Set.Icc 0 1 := by
  have hpos : 0 < (admBins.card : ℝ) := Nat.cast_pos.mpr hadm.card_pos
  exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
    (div_le_one hpos).mpr
      (Nat.cast_le.mpr (Finset.card_le_card (occupiedAdmissibleBins_subset A binOf admBins)))⟩

/-- Subset monotonicity of feature-space coverage: enlarging the accepted sample set cannot
decrease coverage. -/
theorem featureSpaceCoverage_mono {Sample Bin : Type*} [DecidableEq Bin] {A₁ A₂ : Finset Sample}
    (hsub : A₁ ⊆ A₂) (binOf : Sample → Bin) (admBins : Finset Bin) :
    featureSpaceCoverage A₁ binOf admBins ≤ featureSpaceCoverage A₂ binOf admBins := by
  unfold featureSpaceCoverage
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (occupiedAdmissibleBins_mono hsub binOf admBins)))
    (Nat.cast_nonneg _)

/-- Policy-refinement monotonicity for feature-space coverage. -/
theorem featureSpaceCoverage_acceptedFinset_le_of_refines {Bin : Type*} [DecidableEq Bin]
    {P₁ P₂ : AcceptancePolicy} (href : P₁.Refines P₂) (samples : Finset DiagnosticsRecord)
    (binOf : DiagnosticsRecord → Bin) (admBins : Finset Bin) :
    featureSpaceCoverage (acceptedFinset P₁ samples) binOf admBins ≤
      featureSpaceCoverage (acceptedFinset P₂ samples) binOf admBins :=
  featureSpaceCoverage_mono (acceptedFinset_mono_of_refines href samples) binOf admBins

/-- Full feature-space coverage ($C = 1$) holds if and only if every admissible bin is occupied by
at least one accepted sample. -/
theorem featureSpaceCoverage_eq_one_iff {Sample Bin : Type*} [DecidableEq Bin] (A : Finset Sample)
    (binOf : Sample → Bin) {admBins : Finset Bin} (hadm : admBins.Nonempty) :
    featureSpaceCoverage A binOf admBins = 1 ↔ ∀ b ∈ admBins, ∃ a ∈ A, binOf a = b := by
  have hpos : 0 < (admBins.card : ℝ) := Nat.cast_pos.mpr hadm.card_pos
  rw [featureSpaceCoverage, div_eq_one_iff_eq hpos.ne', Nat.cast_inj]
  have hsub : occupiedAdmissibleBins A binOf admBins ⊆ admBins :=
    occupiedAdmissibleBins_subset A binOf admBins
  constructor
  · intro hcard b hb
    have hEq : occupiedAdmissibleBins A binOf admBins = admBins :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← hEq, mem_occupiedAdmissibleBins] at hb
    exact hb.1
  · intro hall
    rw [Finset.Subset.antisymm hsub fun b hb ↦ mem_occupiedAdmissibleBins.mpr ⟨hall b hb, hb⟩]

/-- Pooled feature-space coverage across two model batches dominates each individual per-model
coverage. -/
theorem max_featureSpaceCoverage_le_union {Sample Bin : Type*} [DecidableEq Sample]
    [DecidableEq Bin] (A_ET A_RE : Finset Sample) (binOf : Sample → Bin)
    (admBins : Finset Bin) :
    max (featureSpaceCoverage A_ET binOf admBins) (featureSpaceCoverage A_RE binOf admBins) ≤
      featureSpaceCoverage (A_ET ∪ A_RE) binOf admBins :=
  max_le
    (featureSpaceCoverage_mono Finset.subset_union_left binOf admBins)
    (featureSpaceCoverage_mono Finset.subset_union_right binOf admBins)

/-- Pooled feature-space coverage across two model batches is bounded above by both $1$ and the
sum of the per-model coverages. -/
theorem featureSpaceCoverage_union_le_min {Sample Bin : Type*} [DecidableEq Sample]
    [DecidableEq Bin] (A_ET A_RE : Finset Sample) (binOf : Sample → Bin)
    {admBins : Finset Bin} (hadm : admBins.Nonempty) :
    featureSpaceCoverage (A_ET ∪ A_RE) binOf admBins ≤
      min 1 (featureSpaceCoverage A_ET binOf admBins +
        featureSpaceCoverage A_RE binOf admBins) := by
  refine le_min (featureSpaceCoverage_mem_Icc (A_ET ∪ A_RE) binOf hadm).2 ?_
  unfold featureSpaceCoverage
  rw [occupiedAdmissibleBins_union, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_union_le
    (occupiedAdmissibleBins A_ET binOf admBins) (occupiedAdmissibleBins A_RE binOf admBins)

end CurationAndCoverage

end Papers.arxiv_2606_26580
