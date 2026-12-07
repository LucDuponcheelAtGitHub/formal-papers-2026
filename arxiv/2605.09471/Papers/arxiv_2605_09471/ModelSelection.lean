module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.Setup

import PaperLib.Probability.Moments.SubgaussianTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Model Selection Estimator and General Adaptation Cost Upper Bounds

Formalizes Section 3.2.2, and Corollary 12
(`adapt-temp.tex`,
`supp-sec-3.tex`), plus the gated unsplit `intrinsicCost` bound on `unitCubeBiasClass m`.

## Main declarations
- `unitCubeBiasClass`, `mem_unitCubeBiasClass_iff`, `modelSelectionIndex`, `modelSelectionIndex_le`,
  `measurable_modelSelectionIndex`, `modelSelectionPick`, `measurable_modelSelectionPick`,
  `modelSelectionCandidate`, `measurable_modelSelectionCandidate`, `modelSelectionEstimator`,
  `measurable_modelSelectionEstimator`.
- `msCalibConst`, `modelSelection_fixed_mse_le`, `modelSelection_fixed_mse_le_of_sampleSize`,
  `msTheoremConst`, `modelSelectionEstimator_mse_le`, `msAdaptationCostConst`,
  `modelSelectionEstimator_adaptationCost_le`.
- `nonemptySourceCandidate`, `unsplitGateConst`, `unsplitModelSelectionPick`,
  `unsplitModelSelectionEstimator`, `measurable_unsplitModelSelectionEstimator`, `unsplitCostConst`,
  `unsplitModelSelectionEstimator_transferRiskReal_le`,
  `unsplitModelSelectionEstimator_adaptationCost_le`, `intrinsicCost_unitCubeBiasClass_le`.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2605_09471
/-! ### 1. Unit-Cube Bias Class and Measurable Model Selection -/
section BiasAndSelection

/-- Full unit-cube bias configuration class $[0, 1]^m \subseteq \mathbb{R}^m$. -/
def unitCubeBiasClass (m : ℕ) : Set (Fin m → ℝ) := {h | ∀ k : Fin m, 0 ≤ h k ∧ h k ≤ 1}
lemma unitCubeBiasClass_def (m : ℕ) :
    unitCubeBiasClass m = {h | ∀ k : Fin m, 0 ≤ h k ∧ h k ≤ 1} := by rfl
@[simp, grind =] theorem mem_unitCubeBiasClass_iff (m : ℕ) (h : Fin m → ℝ) :
    h ∈ unitCubeBiasClass m ↔ ∀ k : Fin m, 0 ≤ h k ∧ h k ≤ 1 := by rfl
/-- Smallest index `j : Fin M` minimizing `‖β j - y‖ ^ 2` for `1 ≤ M`. -/
def modelSelectionIndex {d M : ℕ} (hM : 1 ≤ M)
    (β : Fin M → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) : Fin M :=
  let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let mval : ℝ := Finset.univ.inf' hne fun j : Fin M ↦ ‖β j - y‖ ^ 2
  (@Finset.filter (Fin M) (fun j ↦ ‖β j - y‖ ^ 2 ≤ mval) (fun _ ↦ Classical.propDecidable _)
    Finset.univ).min' (by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin M ↦ ‖β j - y‖ ^ 2)
      exact ⟨j, (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) Finset.univ j).mpr
        ⟨Finset.mem_univ j, hj.symm.le⟩⟩)
lemma modelSelectionIndex_def {d M : ℕ} (hM : 1 ≤ M) (β : Fin M → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : modelSelectionIndex hM β y =
      let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      let mval : ℝ := Finset.univ.inf' hne fun j : Fin M ↦ ‖β j - y‖ ^ 2
      (@Finset.filter (Fin M) (fun j ↦ ‖β j - y‖ ^ 2 ≤ mval) (fun _ ↦ Classical.propDecidable _)
        Finset.univ).min' (by
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin M ↦ ‖β j - y‖ ^ 2)
          exact ⟨j, (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)
            Finset.univ j).mpr ⟨Finset.mem_univ j, hj.symm.le⟩⟩) := by rfl
/-- Optimality of `modelSelectionIndex hM β y` for squared distance to `y`. -/
theorem modelSelectionIndex_le {d M : ℕ} (hM : 1 ≤ M) (β : Fin M → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    ‖β (modelSelectionIndex hM β y) - y‖ ^ 2 ≤ ‖β j - y‖ ^ 2 := by
  let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let F := @Finset.filter (Fin M) (fun k ↦ ‖β k - y‖ ^ 2 ≤ Finset.univ.inf' hne
    fun j ↦ ‖β j - y‖ ^ 2) (fun _ ↦ Classical.propDecidable _) Finset.univ
  have hle := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) Finset.univ
    (modelSelectionIndex hM β y)).mp (Finset.min'_mem F _)
  exact hle.2.trans (Finset.inf'_le (fun k : Fin M ↦ ‖β k - y‖ ^ 2) (Finset.mem_univ j))
/-- Distance-level optimality of `modelSelectionIndex hM β y`. -/
theorem modelSelectionIndex_norm_le {d M : ℕ} (hM : 1 ≤ M)
    (β : Fin M → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    ‖β (modelSelectionIndex hM β y) - y‖ ≤ ‖β j - y‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (modelSelectionIndex_le hM β y j)
private lemma modelSelectionIndex_eq_iff {d M : ℕ} (hM : 1 ≤ M)
    (β : Fin M → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    modelSelectionIndex hM β y = j ↔ (∀ k : Fin M, ‖β j - y‖ ^ 2 ≤ ‖β k - y‖ ^ 2) ∧
      (∀ k : Fin M, k < j → ‖β j - y‖ ^ 2 < ‖β k - y‖ ^ 2) := by
  let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let F := @Finset.filter (Fin M) (fun k ↦ ‖β k - y‖ ^ 2 ≤ Finset.univ.inf' hne
    fun k : Fin M ↦ ‖β k - y‖ ^ 2) (fun _ ↦ Classical.propDecidable _) Finset.univ
  have hle0 : ‖β (modelSelectionIndex hM β y) - y‖ ^ 2 ≤
      Finset.univ.inf' hne fun k : Fin M ↦ ‖β k - y‖ ^ 2 :=
    (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) Finset.univ _).mp
      (Finset.min'_mem F _) |>.2
  constructor
  · rintro rfl; refine ⟨modelSelectionIndex_le hM β y, fun k hlt ↦ ?_⟩; by_contra! hn
    exact (Finset.min'_le F k ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)
      Finset.univ k).mpr ⟨Finset.mem_univ k, hn.trans hle0⟩)).not_gt hlt
  · rintro ⟨hle, hlt⟩; refine le_antisymm (Finset.min'_le F j ((@Finset.mem_filter _ _
      (fun _ ↦ Classical.propDecidable _) Finset.univ j).mpr
      ⟨Finset.mem_univ j, (Finset.le_inf'_iff hne _).mpr fun k _ ↦ hle k⟩)) ?_
    by_contra! hn; exact (hlt _ hn).not_ge
      (hle0.trans (Finset.inf'_le (fun k : Fin M ↦ ‖β k - y‖ ^ 2) (Finset.mem_univ j)))
/-- Composition measurability for `modelSelectionIndex`. -/
theorem measurable_modelSelectionIndex_comp {α : Type*} [MeasurableSpace α] {d M : ℕ}
    (hM : 1 ≤ M) {β : α → Fin M → EuclideanSpace ℝ (Fin d)} {y : α → EuclideanSpace ℝ (Fin d)}
    (hβ : Measurable β) (hy : Measurable y) :
    Measurable (fun ω ↦ modelSelectionIndex hM (β ω) (y ω)) := by
  classical
  refine measurable_to_countable' fun j ↦ ?_
  have hf : ∀ k : Fin M, Measurable (fun ω ↦ ‖β ω k - y ω‖ ^ 2) := fun k ↦
    (((measurable_pi_apply k).comp hβ).sub hy).norm.pow_const 2
  rw [show (fun ω ↦ modelSelectionIndex hM (β ω) (y ω)) ⁻¹' {j} =
      (⋂ k : Fin M, {ω | ‖β ω j - y ω‖ ^ 2 ≤ ‖β ω k - y ω‖ ^ 2}) ∩
        ⋂ k ∈ Finset.univ.filter (· < j), {ω | ‖β ω j - y ω‖ ^ 2 < ‖β ω k - y ω‖ ^ 2} from by
    ext ω; simp [modelSelectionIndex_eq_iff hM (β ω) (y ω) j]]
  exact (MeasurableSet.iInter fun k ↦ measurableSet_le (hf j) (hf k)).inter
    (Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_lt (hf j) (hf k))
/-- Joint Borel measurability of `modelSelectionIndex hM` as a function of `(β, y)`. -/
theorem measurable_modelSelectionIndex {d M : ℕ} (hM : 1 ≤ M) :
    Measurable (fun p : (Fin M → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      modelSelectionIndex hM p.1 p.2) :=
  measurable_modelSelectionIndex_comp hM measurable_fst measurable_snd
/-- Measurability of `modelSelectionIndex hM β` in `y` for fixed `β`. -/
theorem measurable_modelSelectionIndex_fixed {d M : ℕ} (hM : 1 ≤ M)
    (β : Fin M → EuclideanSpace ℝ (Fin d)) : Measurable (fun y ↦ modelSelectionIndex hM β y) :=
  measurable_modelSelectionIndex_comp hM measurable_const measurable_id
/-- Selected candidate vector `β (modelSelectionIndex hM β y)` minimizing `‖β j - y‖ ^ 2`. -/
def modelSelectionPick {d M : ℕ} (hM : 1 ≤ M) (β : Fin M → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := β (modelSelectionIndex hM β y)
lemma modelSelectionPick_def {d M : ℕ} (hM : 1 ≤ M) (β : Fin M → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    modelSelectionPick hM β y = β (modelSelectionIndex hM β y) := by rfl
@[simp, grind =] theorem modelSelectionPick_apply {d M : ℕ} (hM : 1 ≤ M)
    (β : Fin M → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    modelSelectionPick hM β y = β (modelSelectionIndex hM β y) := by rfl
/-- Distance optimality of `modelSelectionPick hM β y`. -/
theorem modelSelectionPick_norm_sub_le {d M : ℕ} (hM : 1 ≤ M)
    (β : Fin M → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    ‖modelSelectionPick hM β y - y‖ ≤ ‖β j - y‖ := modelSelectionIndex_norm_le hM β y j
/-- Composition measurability for `modelSelectionPick`. -/
theorem measurable_modelSelectionPick_comp {α : Type*} [MeasurableSpace α] {d M : ℕ} (hM : 1 ≤ M)
    {β : α → Fin M → EuclideanSpace ℝ (Fin d)} {y : α → EuclideanSpace ℝ (Fin d)}
    (hβ : Measurable β) (hy : Measurable y) :
    Measurable (fun ω ↦ modelSelectionPick hM (β ω) (y ω)) := by
  rw [show (fun ω ↦ modelSelectionPick hM (β ω) (y ω)) =
      fun ω ↦ ∑ j : Fin M, if modelSelectionIndex hM (β ω) (y ω) = j then β ω j else 0 from by
    ext ω; rw [modelSelectionPick_def, Finset.sum_eq_single (modelSelectionIndex hM (β ω) (y ω))
      (fun j _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp]
  exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite ((measurable_modelSelectionIndex_comp
    hM hβ hy) (MeasurableSet.singleton j)) ((measurable_pi_apply j).comp hβ) measurable_const
/-- Joint Borel measurability of `modelSelectionPick hM` as a function of `(β, y)`. -/
@[fun_prop] theorem measurable_modelSelectionPick {d M : ℕ} (hM : 1 ≤ M) :
    Measurable (fun p : (Fin M → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      modelSelectionPick hM p.1 p.2) :=
  measurable_modelSelectionPick_comp hM measurable_fst measurable_snd
/-- Slice measurability of `modelSelectionPick hM β` in `y` for fixed `β`. -/
@[fun_prop] theorem measurable_modelSelectionPick_fixed {d M : ℕ} (hM : 1 ≤ M)
    (β : Fin M → EuclideanSpace ℝ (Fin d)) : Measurable (fun y ↦ modelSelectionPick hM β y) :=
  measurable_modelSelectionPick_comp hM measurable_const measurable_id
/-- Pooled candidate transfer estimator $\xi_S(\omega)$. -/
def modelSelectionCandidate {d m : ℕ} (n_train : Fin (m + 1) → ℝ) (S : Finset (Fin m))
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∑ k ∈ S, n_train k.succ + n_train 0)⁻¹ •
    (∑ k ∈ S, n_train k.succ • ω k.succ + n_train 0 • ω 0)
lemma modelSelectionCandidate_def {d m : ℕ} (n_train : Fin (m + 1) → ℝ) (S : Finset (Fin m))
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    modelSelectionCandidate n_train S ω = (∑ k ∈ S, n_train k.succ + n_train 0)⁻¹ •
      (∑ k ∈ S, n_train k.succ • ω k.succ + n_train 0 • ω 0) := by rfl
@[simp, grind =] theorem modelSelectionCandidate_apply {d m : ℕ} (n_train : Fin (m + 1) → ℝ)
    (S : Finset (Fin m)) (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    modelSelectionCandidate n_train S ω = (∑ k ∈ S, n_train k.succ + n_train 0)⁻¹ •
      (∑ k ∈ S, n_train k.succ • ω k.succ + n_train 0 • ω 0) := by rfl
/-- Continuity of `modelSelectionCandidate n_train S` in `ω`. -/
@[fun_prop] theorem continuous_modelSelectionCandidate {d m : ℕ} (n_train : Fin (m + 1) → ℝ)
    (S : Finset (Fin m)) : Continuous (fun ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      modelSelectionCandidate n_train S ω) := by simp only [modelSelectionCandidate_def]; fun_prop
/-- Borel measurability of `modelSelectionCandidate n_train S`. -/
@[fun_prop] theorem measurable_modelSelectionCandidate {d m : ℕ} (n_train : Fin (m + 1) → ℝ)
    (S : Finset (Fin m)) : Measurable (fun ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      modelSelectionCandidate n_train S ω) :=
  (continuous_modelSelectionCandidate n_train S).measurable
/-- Expectation linearity for `modelSelectionCandidate`. -/
theorem integral_modelSelectionCandidate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d m : ℕ} (n_train : Fin (m + 1) → ℝ) (S : Finset (Fin m))
    {X : Ω → Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hint : ∀ k : Fin (m + 1), Integrable (fun ω ↦ X ω k) μ) :
    ∫ ω, modelSelectionCandidate n_train S (X ω) ∂μ =
      modelSelectionCandidate n_train S (fun k ↦ ∫ ω, X ω k ∂μ) := by
  simp_rw [modelSelectionCandidate_def]
  rw [integral_smul, integral_add (f := fun ω ↦ ∑ k ∈ S, n_train k.succ • X ω k.succ)
      (g := fun ω ↦ n_train 0 • X ω 0)
      (integrable_finsetSum S fun k _ ↦ (hint k.succ).smul (n_train k.succ))
      ((hint 0).smul (n_train 0))]
  congr 1; rw [show ∫ ω, ∑ k ∈ S, n_train k.succ • X ω k.succ ∂μ = ∑ k ∈ S,
      ∫ ω, n_train k.succ • X ω k.succ ∂μ from
    integral_finsetSum S fun k _ ↦ (hint k.succ).smul (n_train k.succ), integral_smul]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_smul _ (fun ω ↦ X ω k.succ)
/-- Sample-split model-selection estimator. -/
def modelSelectionEstimator {d m M : ℕ} (hM : 1 ≤ M) (n_train : Fin (m + 1) → ℝ)
    (fam : Fin M → Finset (Fin m)) (θtilde_train : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (θtilde_val : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  modelSelectionPick hM (fun j ↦ modelSelectionCandidate n_train (fam j) θtilde_train) θtilde_val
lemma modelSelectionEstimator_def {d m M : ℕ} (hM : 1 ≤ M) (n_train : Fin (m + 1) → ℝ)
    (fam : Fin M → Finset (Fin m)) (θtilde_train : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (θtilde_val : EuclideanSpace ℝ (Fin d)) :
    modelSelectionEstimator hM n_train fam θtilde_train θtilde_val = modelSelectionPick hM
      (fun j ↦ modelSelectionCandidate n_train (fam j) θtilde_train) θtilde_val := by rfl
@[simp, grind =] theorem modelSelectionEstimator_apply {d m M : ℕ} (hM : 1 ≤ M)
    (n_train : Fin (m + 1) → ℝ) (fam : Fin M → Finset (Fin m))
    (θtilde_train : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (θtilde_val : EuclideanSpace ℝ (Fin d)) :
    modelSelectionEstimator hM n_train fam θtilde_train θtilde_val = modelSelectionPick hM
      (fun j ↦ modelSelectionCandidate n_train (fam j) θtilde_train) θtilde_val := by rfl
/-- Joint Borel measurability of `modelSelectionEstimator hM n_train fam`. -/
@[fun_prop] theorem measurable_modelSelectionEstimator {d m M : ℕ} (hM : 1 ≤ M)
    (n_train : Fin (m + 1) → ℝ) (fam : Fin M → Finset (Fin m)) :
    Measurable (fun p : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      modelSelectionEstimator hM n_train fam p.1 p.2) :=
  measurable_modelSelectionPick_comp hM ((measurable_pi_iff.mpr fun j ↦
    measurable_modelSelectionCandidate n_train (fam j)).comp measurable_fst) measurable_snd
/-- Slice measurability of `modelSelectionEstimator` in `θtilde_val` for fixed `θtilde_train`. -/
theorem measurable_modelSelectionEstimator_fixed {d m M : ℕ} (hM : 1 ≤ M)
    (n_train : Fin (m + 1) → ℝ) (fam : Fin M → Finset (Fin m))
    (θtilde_train : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun v ↦ modelSelectionEstimator hM n_train fam θtilde_train v) :=
  measurable_modelSelectionPick_comp hM measurable_const measurable_id
end BiasAndSelection
/-! ### 2. Fixed-Candidate Oracle Inequality -/
section FixedCandidateOracle
/-- Calibration constant $C_{\mathrm{ms}}(C_\tau) := \sqrt{8 (2 + \log(2 \max(C_\tau, 1)))}$. -/
def msCalibConst (Cτ : ℝ) : ℝ := Real.sqrt (8 * (2 + Real.log (2 * max Cτ 1)))
lemma msCalibConst_def (Cτ : ℝ) : msCalibConst Cτ = Real.sqrt (8 * (2 + Real.log (2 * max Cτ 1))) :=
  by rfl
/-- `4 ≤ msCalibConst Cτ` for every `Cτ : ℝ`. -/
theorem four_le_msCalibConst (Cτ : ℝ) : 4 ≤ msCalibConst Cτ := by
  have := Real.log_nonneg (by linarith [le_max_right Cτ 1] : (1 : ℝ) ≤ 2 * max Cτ 1)
  rw [msCalibConst_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_le_sqrt (by linarith)
/-- `1 ≤ msCalibConst Cτ` for every `Cτ : ℝ`. -/
theorem one_le_msCalibConst (Cτ : ℝ) : 1 ≤ msCalibConst Cτ :=
  (by norm_num : (1 : ℝ) ≤ 4).trans (four_le_msCalibConst Cτ)
/-- Strict positivity of `msCalibConst Cτ` for every `Cτ : ℝ`. -/
theorem msCalibConst_pos (Cτ : ℝ) : 0 < msCalibConst Cτ :=
  lt_of_lt_of_le zero_lt_one (one_le_msCalibConst Cτ)
private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 :=
  (Real.log_exp (1 / 2 : ℝ)).symm.le.trans (Real.log_le_log (Real.exp_pos _) <| by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_three.le.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)])
private lemma log_two_le_one : Real.log 2 ≤ 1 :=
  (Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])).trans_eq (Real.log_exp 1)
private lemma five_pow_le_exp_two_mul (d : ℕ) : (5 : ℝ) ^ d ≤ Real.exp (2 * (d : ℝ)) := by
  have h5 : (5 : ℝ) ≤ Real.exp 2 := by
    have h := Real.exp_one_gt_d9
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
  rw [show Real.exp (2 * (d : ℝ)) = (Real.exp 2) ^ d by rw [← Real.exp_nat_mul]; congr 1; ring]
  exact pow_le_pow_left₀ (by norm_num) h5 d
private lemma exp_neg_nat_le_half {d : ℕ} (hd : 1 ≤ d) : Real.exp (-(d : ℝ)) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
  linarith [(by exact_mod_cast hd : (1 : ℝ) ≤ d), Real.add_one_le_exp (d : ℝ)]
private lemma integrable_and_integral_le_of_lintegral_ofReal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX_ae : AEMeasurable X μ) (hX_nn : ∀ ω, 0 ≤ X ω)
    {B : ℝ} (hB_nn : 0 ≤ B) (hlint : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ ENNReal.ofReal B) :
    Integrable X μ ∧ ∫ ω, X ω ∂μ ≤ B := by
  have hint : Integrable X μ := (lintegral_ofReal_ne_top_iff_integrable
    hX_ae.aestronglyMeasurable (ae_of_all _ hX_nn)).mp (hlint.trans_lt ENNReal.ofReal_lt_top).ne
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hX_nn)).trans_le hlint)
  exact ⟨hint, by rwa [ENNReal.toReal_ofReal (integral_nonneg hX_nn), ENNReal.toReal_ofReal hB_nn]
    at hreal⟩
private lemma modelSelectionPick_goodEvent_sq_le {d M : ℕ} (hM : 1 ≤ M)
    (β : Fin M → EuclideanSpace ℝ (Fin d)) (y θ₀ : EuclideanSpace ℝ (Fin d)) {κ : ℝ}
    (hκ_nn : 0 ≤ κ) (hκ : ∀ j : Fin M, |⟪β j - θ₀, y - θ₀⟫_ℝ| ≤ κ * ‖β j - θ₀‖) :
    ‖modelSelectionPick hM β y - θ₀‖ ^ 2 ≤ 16 * κ ^ 2 +
      2 * (Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun j ↦ ‖β j - θ₀‖ ^ 2) := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    (fun j : Fin M ↦ ‖β j - θ₀‖ ^ 2); let jhat := modelSelectionIndex hM β y
  have hjhat : ‖(β jhat - θ₀) - (y - θ₀)‖ ^ 2 ≤ ‖(β j₀ - θ₀) - (y - θ₀)‖ ^ 2 := by
    simpa only [sub_sub_sub_cancel_right] using modelSelectionIndex_le hM β y j₀
  rw [norm_sub_sq_real (β jhat - θ₀) (y - θ₀), norm_sub_sq_real (β j₀ - θ₀) (y - θ₀)] at hjhat
  have h1 := abs_le.mp (hκ jhat); have h2 := abs_le.mp (hκ j₀); rw [modelSelectionPick_def, hj₀]
  rcases le_total ‖β jhat - θ₀‖ ‖β j₀ - θ₀‖ with hle | hge
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, sq_nonneg κ, sq_nonneg ‖β j₀ - θ₀‖]
  · nlinarith [sq_nonneg (‖β jhat - θ₀‖ - 4 * κ)]
private lemma modelSelection_fixed_tail_le {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (β : Fin M → EuclideanSpace ℝ (Fin d)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θtilde₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (htail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
      μ.real {ω | t < ⟪a, θtilde₀ ω - θ₀⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
    {u : ℝ} (hu : 0 < u) :
    let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    let A₁ : ℝ := 2 * (Finset.univ.inf' hne fun j ↦ ‖β j - θ₀‖ ^ 2) +
      16 * (msCalibConst Cτ) ^ 2 * σ ^ 2 * (2 * min (Real.log M) (d : ℝ) + 1)
    let B₁ : ℝ := 16 * (msCalibConst Cτ) ^ 2 * σ ^ 2
    μ.real {ω | A₁ + B₁ * u < ‖modelSelectionPick hM β (θtilde₀ ω) - θ₀‖ ^ 2} ≤ Real.exp (-u) := by
  intro hne A₁ B₁; have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have harg_pos : 0 < 2 * min (Real.log M) (d : ℝ) + 1 + u := by
    linarith [le_min hlogM_nn (Nat.cast_nonneg d)]
  let κ : ℝ := msCalibConst Cτ * σ * Real.sqrt (2 * min (Real.log M) (d : ℝ) + 1 + u)
  have hκ_pos : 0 < κ := mul_pos (mul_pos (msCalibConst_pos Cτ) hσ) (Real.sqrt_pos.mpr harg_pos)
  have hL_nn : 0 ≤ Real.log (2 * max Cτ 1) := Real.log_nonneg (by linarith [le_max_right Cτ 1])
  have hmax_pos : (0 : ℝ) < 2 * max Cτ 1 := by linarith [le_max_right Cτ 1]
  have hC_sq : (msCalibConst Cτ) ^ 2 = 8 * (2 + Real.log (2 * max Cτ 1)) := by
    rw [msCalibConst_def, Real.sq_sqrt (by positivity)]
  have hκ_sq : κ ^ 2 = (msCalibConst Cτ) ^ 2 * σ ^ 2 * (2 * min (Real.log M) (d : ℝ) + 1 + u) :=
    by dsimp only [κ]; rw [mul_pow, mul_pow, Real.sq_sqrt harg_pos.le]
  have hAB : A₁ + B₁ * u = 16 * κ ^ 2 + 2 * (Finset.univ.inf' hne fun j ↦ ‖β j - θ₀‖ ^ 2) := by
    dsimp only [A₁, B₁]; rw [hκ_sq]; ring
  by_cases hcase : Real.log M ≤ (d : ℝ)
  · have hsub : {ω | A₁ + B₁ * u < ‖modelSelectionPick hM β (θtilde₀ ω) - θ₀‖ ^ 2} ⊆
        ⋃ j ∈ (Finset.univ : Finset (Fin M)),
          {ω | κ * ‖β j - θ₀‖ < |⟪β j - θ₀, θtilde₀ ω - θ₀⟫_ℝ|} := fun ω hω ↦ by
      by_contra hnot; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left,
        Set.mem_ofPred_eq, not_exists, not_lt] at hnot
      exact (Set.mem_ofPred_eq.mp hω).not_ge
        (hAB ▸ modelSelectionPick_goodEvent_sq_le hM β (θtilde₀ ω) θ₀ hκ_pos.le hnot)
    have hterm : ∀ j : Fin M, μ.real {ω | κ * ‖β j - θ₀‖ < |⟪β j - θ₀, θtilde₀ ω - θ₀⟫_ℝ|} ≤
          2 * Cτ * Real.exp (-κ ^ 2 / (2 * σ ^ 2)) := fun j ↦ by
      by_cases hμ0 : β j - θ₀ = 0
      · rw [show {ω | κ * ‖β j - θ₀‖ < |⟪β j - θ₀, θtilde₀ ω - θ₀⟫_ℝ|} = ∅ from by
          ext ω; simp [hμ0], measureReal_empty]; positivity
      · have hnp : 0 < ‖β j - θ₀‖ := norm_pos_iff.mpr hμ0
        let a : EuclideanSpace ℝ (Fin d) := ‖β j - θ₀‖⁻¹ • (β j - θ₀)
        have ha : ‖a‖ = 1 := by simp [a, norm_smul, hnp.ne']
        have hset : {ω | κ * ‖β j - θ₀‖ < |⟪β j - θ₀, θtilde₀ ω - θ₀⟫_ℝ|} ⊆
            {ω | κ < ⟪a, θtilde₀ ω - θ₀⟫_ℝ} ∪ {ω | κ < ⟪-a, θtilde₀ ω - θ₀⟫_ℝ} := fun ω hω ↦ by
          have hin : ⟪β j - θ₀, θtilde₀ ω - θ₀⟫_ℝ = ‖β j - θ₀‖ * ⟪a, θtilde₀ ω - θ₀⟫_ℝ := by
            simp [a, real_inner_smul_left, hnp.ne']
          simp only [Set.mem_ofPred_eq, Set.mem_union, hin, abs_mul, abs_of_pos hnp] at hω ⊢
          simpa only [lt_abs, inner_neg_left] using (by nlinarith : κ < |⟪a, θtilde₀ ω - θ₀⟫_ℝ|)
        exact ((measureReal_mono hset (measure_ne_top μ _)).trans (measureReal_union_le _ _)).trans
          (by linarith [htail a ha κ hκ_pos, htail (-a) (by simpa using ha) κ hκ_pos])
    refine ((measureReal_mono hsub (measure_ne_top μ _)).trans
      (measureReal_biUnion_finset_le _ _)).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hM2 : (M : ℝ) * (2 * Cτ) ≤ Real.exp (Real.log M + Real.log (2 * max Cτ 1)) := by
      rw [Real.exp_add, Real.exp_log (by exact_mod_cast hM), Real.exp_log hmax_pos]; gcongr
      exact le_max_left _ _
    refine (mul_le_mul_of_nonneg_right hM2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [show -κ ^ 2 / (2 * σ ^ 2) = -(κ ^ 2 / (2 * σ ^ 2)) by ring, hκ_sq, hC_sq,
      min_eq_left hcase, show 8 * (2 + Real.log (2 * max Cτ 1)) * σ ^ 2 *
        (2 * Real.log M + 1 + u) / (2 * σ ^ 2) = 4 * (2 + Real.log (2 * max Cτ 1)) *
          (2 * Real.log M + 1 + u) by field_simp [hσ.ne']; ring]
    nlinarith [mul_nonneg hL_nn hlogM_nn, mul_nonneg hL_nn hu.le]
  · push Not at hcase
    have hsub : {ω | A₁ + B₁ * u < ‖modelSelectionPick hM β (θtilde₀ ω) - θ₀‖ ^ 2} ⊆
        {ω | κ < ‖θtilde₀ ω - θ₀‖} := fun ω hω ↦ by
      by_contra hnot; simp only [Set.mem_ofPred_eq, not_lt] at hnot
      exact (Set.mem_ofPred_eq.mp hω).not_ge
        (hAB ▸ modelSelectionPick_goodEvent_sq_le hM β (θtilde₀ ω) θ₀ hκ_pos.le fun j ↦
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left hnot (norm_nonneg _)).trans_eq (mul_comm _ _)))
    have hnorm := measureReal_norm_gt_le_euclideanSpace hd hCτ htail (ε := 1 / 2)
      (by norm_num) (by norm_num) hκ_pos
    rw [show (1 + 2 / (1 / 2 : ℝ)) ^ d = (5 : ℝ) ^ d by norm_num,
      show -(1 - 1 / 2 : ℝ) ^ 2 * κ ^ 2 / (2 * σ ^ 2) = -κ ^ 2 / (8 * σ ^ 2) by ring] at hnorm
    refine ((measureReal_mono hsub (measure_ne_top μ _)).trans hnorm).trans ?_
    have hC5 : Cτ * (5 : ℝ) ^ d ≤ Real.exp (Real.log (2 * max Cτ 1) + 2 * (d : ℝ)) := by
      rw [Real.exp_add, Real.exp_log hmax_pos]
      exact mul_le_mul (by linarith [le_max_left Cτ 1, le_max_right Cτ 1])
        (five_pow_le_exp_two_mul d) (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_right hC5 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [show -κ ^ 2 / (8 * σ ^ 2) = -(κ ^ 2 / (8 * σ ^ 2)) by ring, hκ_sq, hC_sq,
      min_eq_right hcase.le, show 8 * (2 + Real.log (2 * max Cτ 1)) * σ ^ 2 *
        (2 * (d : ℝ) + 1 + u) / (8 * σ ^ 2) = (2 + Real.log (2 * max Cτ 1)) *
          (2 * (d : ℝ) + 1 + u) by field_simp [hσ.ne']]
    nlinarith [mul_nonneg hL_nn (Nat.cast_nonneg d), mul_nonneg hL_nn hu.le]
private lemma lintegral_Ioi_exp_neg_shift (A B : ℝ) (hB : 0 < B) :
    ∫⁻ t in Set.Ioi A, ENNReal.ofReal (Real.exp (-(t - A) / B)) = ENNReal.ofReal B := by
  let F : ℝ → ℝ := fun t ↦ -B * Real.exp (-(t - A) / B)
  have hderiv : ∀ t : ℝ, HasDerivAt F (Real.exp (-(t - A) / B)) t := fun t ↦
    ((by simpa using ((hasDerivAt_id t).sub_const A).neg.div_const B :
      HasDerivAt (fun x : ℝ ↦ -(x - A) / B) (-1 / B) t).exp.const_mul (-B)).congr_deriv
      (by field_simp [hB.ne'])
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ -(t - A) / B) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp ((tendsto_id.atTop_add
        (tendsto_const_nhds (x := -A))).atTop_div_const hB)).congr fun t ↦ by dsimp; ring
    simpa [F] using (Real.tendsto_exp_atBot.comp ht).const_mul (-B)
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t - A) / B)) (Set.Ioi A) :=
    integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousWithinAt (by fun_prop))
      (fun t _ ↦ hderiv t) (fun t _ ↦ Real.exp_nonneg _) htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ Real.exp_nonneg _)]
  simpa [F] using congrArg ENNReal.ofReal
    (integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint htend)
/-- **Fixed-candidate model-selection oracle inequality**:
expectation bound for `modelSelectionPick hM β (θtilde₀ ω)` under directional sub-Gaussian
tails. -/
theorem modelSelection_fixed_mse_le {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (β : Fin M → EuclideanSpace ℝ (Fin d)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θtilde₀ : Ω → EuclideanSpace ℝ (Fin d)} (hθ : Measurable θtilde₀)
    {θ₀ : EuclideanSpace ℝ (Fin d)} {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (htail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
      μ.real {ω | t < ⟪a, θtilde₀ ω - θ₀⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :
    Integrable (fun ω ↦ ‖modelSelectionPick hM β (θtilde₀ ω) - θ₀‖ ^ 2) μ ∧
      ∫ ω, ‖modelSelectionPick hM β (θtilde₀ ω) - θ₀‖ ^ 2 ∂μ ≤
        2 * (Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun j ↦ ‖β j - θ₀‖ ^ 2) +
          32 * (msCalibConst Cτ) ^ 2 * σ ^ 2 * (min (Real.log M) (d : ℝ) + 1) := by
  let X : Ω → ℝ := fun ω ↦ ‖modelSelectionPick hM β (θtilde₀ ω) - θ₀‖ ^ 2
  have hX_meas : Measurable X :=
    ((measurable_modelSelectionPick_fixed hM β).comp hθ).sub measurable_const |>.norm.pow_const 2
  let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let A₁ : ℝ := 2 * (Finset.univ.inf' hne fun j ↦ ‖β j - θ₀‖ ^ 2) +
    16 * (msCalibConst Cτ) ^ 2 * σ ^ 2 * (2 * min (Real.log M) (d : ℝ) + 1)
  let B₁ : ℝ := 16 * (msCalibConst Cτ) ^ 2 * σ ^ 2
  have hA₁_nn : 0 ≤ A₁ := by
    have := (Finset.le_inf'_iff hne _).mpr fun j _ ↦ sq_nonneg ‖β j - θ₀‖
    have := le_min (Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M)) (Nat.cast_nonneg d)
    have := (msCalibConst_pos Cτ).le; positivity
  have hB₁_pos : 0 < B₁ := by have := msCalibConst_pos Cτ; positivity
  have hlint : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≤ ENNReal.ofReal (A₁ + B₁) := by
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun ω ↦ sq_nonneg _) hX_meas.aemeasurable]
    have hpart1 : ∫⁻ t in Set.Ioc 0 A₁, μ {ω | t < X ω} ≤ ENNReal.ofReal A₁ :=
      (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans_eq
        (by rw [setLIntegral_one, Real.volume_Ioc, sub_zero])
    have hpart2 : ∫⁻ t in Set.Ioi A₁, μ {ω | t < X ω} ≤ ENNReal.ofReal B₁ := by
      refine (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans_eq
        (lintegral_Ioi_exp_neg_shift A₁ B₁ hB₁_pos)
      have hu : 0 < (t - A₁) / B₁ := div_pos (sub_pos.mpr (Set.mem_Ioi.mp ht)) hB₁_pos
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      refine ENNReal.ofReal_le_ofReal ((modelSelection_fixed_tail_le hd hM β hCτ hσ htail hu
        |>.trans_eq (by congr 1; ring)).trans_eq' ?_)
      rw [show A₁ + B₁ * ((t - A₁) / B₁) = t by field_simp [hB₁_pos.ne']; ring]
    exact ((lintegral_mono_set fun t ht ↦ (le_or_gt t A₁).imp (fun hle ↦ ⟨Set.mem_Ioi.mp ht, hle⟩)
      id).trans (lintegral_union_le _ _ _)).trans ((add_le_add hpart1 hpart2).trans_eq
        (ENNReal.ofReal_add hA₁_nn hB₁_pos.le).symm)
  obtain ⟨hint, hreal⟩ := integrable_and_integral_le_of_lintegral_ofReal_le
    hX_meas.aemeasurable (fun _ ↦ sq_nonneg _) (by positivity) hlint
  exact ⟨hint, hreal.trans_eq (by dsimp only [A₁, B₁]; ring)⟩
/-- Sample-size specialization of `modelSelection_fixed_mse_le`
with $\sigma = \sqrt{2} \tau / \sqrt{n_0}$. -/
theorem modelSelection_fixed_mse_le_of_sampleSize {d M n₀ : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (hn₀ : 1 ≤ n₀) (β : Fin M → EuclideanSpace ℝ (Fin d)) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θtilde₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : Measurable θtilde₀) {θ₀ : EuclideanSpace ℝ (Fin d)} {τ Cτ : ℝ} (hτ : 0 < τ)
    (hCτ : 0 < Cτ) (htail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
      μ.real {ω | t < ⟪a, θtilde₀ ω - θ₀⟫_ℝ} ≤ Cτ * Real.exp (-(n₀ : ℝ) * t ^ 2 / (4 * τ ^ 2))) :
    Integrable (fun ω ↦ ‖modelSelectionPick hM β (θtilde₀ ω) - θ₀‖ ^ 2) μ ∧
      ∫ ω, ‖modelSelectionPick hM β (θtilde₀ ω) - θ₀‖ ^ 2 ∂μ ≤
        2 * (Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun j ↦ ‖β j - θ₀‖ ^ 2) +
          64 * (msCalibConst Cτ) ^ 2 * τ ^ 2 * (min (Real.log M) (d : ℝ) + 1) / (n₀ : ℝ) := by
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  let σ : ℝ := Real.sqrt 2 * τ / Real.sqrt n₀; have hσ_sq : σ ^ 2 = 2 * τ ^ 2 / (n₀ : ℝ) := by
    dsimp only [σ]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hn₀_pos.le]
  obtain ⟨hint, hbound⟩ := modelSelection_fixed_mse_le hd hM β hθ hCτ (by positivity)
    fun a ha t ht ↦ (show -t ^ 2 / (2 * σ ^ 2) = -(n₀ : ℝ) * t ^ 2 / (4 * τ ^ 2) by
      rw [hσ_sq]; field_simp [hn₀_pos.ne', hτ.ne']; ring) ▸ htail a ha t ht
  exact ⟨hint, hbound.trans_eq (by rw [hσ_sq]; ring)⟩
end FixedCandidateOracle
/-! ### 3. Split-Target Model Selection Theorem and Adaptation Cost -/
section SplitModelSelection
private lemma aemeasurable_of_hasCenteredSubgaussianTail_inner {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    {C σ : ℝ} (htail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, X ω - v⟫_ℝ) C σ μ) : AEMeasurable X μ := by
  rw [show X = fun ω ↦ (∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), X ω - v⟫_ℝ •
      EuclideanSpace.single i (1 : ℝ)) + v from by
    ext ω j; simp [EuclideanSpace.inner_single_left, Finset.sum_apply, Pi.single_apply]]
  exact ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (htail _ (EuclideanSpace.orthonormal_single.1 i)).aestronglyMeasurable.smul_const
      _).aemeasurable).add aemeasurable_const
private lemma lintegral_comp_prod_le {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hind : IndepFun X Y μ)
    (F : α × β → ℝ≥0∞) (hF : Measurable F) {g : β → ℝ≥0∞}
    (hslice : ∀ y, ∫⁻ x, F (x, y) ∂(μ.map X) ≤ g y) :
    ∫⁻ ω, F (X ω, Y ω) ∂μ ≤ ∫⁻ y, g y ∂(μ.map Y) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹IsProbabilityMeasure μ›
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹IsProbabilityMeasure μ›
  rw [show ∫⁻ ω, F (X ω, Y ω) ∂μ = ∫⁻ p, F p ∂((μ.map X).prod (μ.map Y)) from by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hind, lintegral_map' hF.aemeasurable
      (hX.prodMk hY)], lintegral_prod_symm F hF.aemeasurable]; exact lintegral_mono hslice
private lemma modelSelectionPick_fubini_mse_le {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → α}
    (hX_ae : AEMeasurable X μ) (hY_ae : AEMeasurable Y μ) (hind : IndepFun X Y μ)
    {β : α → Fin M → EuclideanSpace ℝ (Fin d)} (hβ : Measurable β)
    {θ₀ : EuclideanSpace ℝ (Fin d)} {Cτ σ : ℝ} (hCτ : 0 < Cτ) (hσ : 0 < σ)
    (htail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
      μ.real {ω | t < ⟪a, X ω - θ₀⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
    {j₀ : Fin M} {B₀ : ℝ} (hB₀_nn : 0 ≤ B₀)
    (hY_int : Integrable (fun ω ↦ ‖β (Y ω) j₀ - θ₀‖ ^ 2) μ)
    (hY_le : ∫ ω, ‖β (Y ω) j₀ - θ₀‖ ^ 2 ∂μ ≤ B₀) :
    Integrable (fun ω ↦ ‖modelSelectionPick hM (β (Y ω)) (X ω) - θ₀‖ ^ 2) μ ∧
      ∫ ω, ‖modelSelectionPick hM (β (Y ω)) (X ω) - θ₀‖ ^ 2 ∂μ ≤
        2 * B₀ + 32 * (msCalibConst Cτ) ^ 2 * σ ^ 2 * (min (Real.log M) (d : ℝ) + 1) := by
  let μX := μ.map X; let μY := μ.map Y
  have _ := (Measure.isProbabilityMeasure_map_iff hX_ae).mpr ‹IsProbabilityMeasure μ›
  have _ := (Measure.isProbabilityMeasure_map_iff hY_ae).mpr ‹IsProbabilityMeasure μ›
  have hX_tail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
      μX.real {x | t < ⟪a, x - θ₀⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    fun a ha t ht ↦ by
      rw [Measure.real, Measure.map_apply_of_aemeasurable hX_ae
        (measurableSet_lt measurable_const (by fun_prop))]; exact htail a ha t ht
  let pen : ℝ := 32 * (msCalibConst Cτ) ^ 2 * σ ^ 2 * (min (Real.log M) (d : ℝ) + 1)
  have hpen_nn : 0 ≤ pen := by
    have := le_min (Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M)) (Nat.cast_nonneg d)
    have := (msCalibConst_pos Cτ).le; positivity
  have hslice : ∀ y : α, ∫⁻ x, ENNReal.ofReal (‖modelSelectionPick hM (β y) x - θ₀‖ ^ 2) ∂μX ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (‖β y j₀ - θ₀‖ ^ 2) + ENNReal.ofReal pen := fun y ↦ by
    obtain ⟨hint_y, hmse_y⟩ := modelSelection_fixed_mse_le hd hM (β y) measurable_id hCτ hσ hX_tail
    have hinf_le := Finset.inf'_le (fun j : Fin M ↦ ‖β y j - θ₀‖ ^ 2) (Finset.mem_univ j₀)
    simp only [id_eq] at hint_y hmse_y
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) hpen_nn]
    exact ENNReal.ofReal_le_ofReal (hmse_y.trans (by dsimp only [pen]; linarith))
  have hg_meas : Measurable (fun y : α ↦ ENNReal.ofReal (‖β y j₀ - θ₀‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((((measurable_pi_apply j₀).comp hβ).sub measurable_const).norm.pow_const 2)
  have hY_lint : ∫⁻ y, ENNReal.ofReal (‖β y j₀ - θ₀‖ ^ 2) ∂μY ≤ ENNReal.ofReal B₀ := by
    rw [lintegral_map' hg_meas.aemeasurable hY_ae,
      ← ofReal_integral_eq_lintegral_ofReal hY_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hY_le
  have hlint : ∫⁻ ω, ENNReal.ofReal (‖modelSelectionPick hM (β (Y ω)) (X ω) - θ₀‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * B₀ + pen) := by
    refine (lintegral_comp_prod_le hX_ae hY_ae hind _ (ENNReal.measurable_ofReal.comp
      (((measurable_modelSelectionPick_comp hM (hβ.comp measurable_snd) measurable_fst).sub
        measurable_const).norm.pow_const 2)) hslice).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hg_meas,
      lintegral_const, measure_univ, mul_one]
    refine (add_le_add (mul_le_mul' le_rfl hY_lint) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) hpen_nn]
  exact integrable_and_integral_le_of_lintegral_ofReal_le ((((measurable_modelSelectionPick hM)
    |>.comp_aemeasurable ((hβ.comp_aemeasurable hY_ae).prodMk hX_ae)).sub
      (aemeasurable_const (b := θ₀))).norm.pow_const 2) (fun _ ↦ sq_nonneg _) (by positivity) hlint
private lemma weighted_sum_directional_tail {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X : ι → Ω → EuclideanSpace ℝ (Fin d)}
    {m_vec : ι → EuclideanSpace ℝ (Fin d)} {Cτ : ℝ} (hCτ : 0 < Cτ) {σ_vec : ι → ℝ}
    (hindep : iIndepFun X μ)
    (htail : ∀ (k : ι) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, X k ω - m_vec k⟫_ℝ) Cτ (σ_vec k) μ)
    (s : Finset ι) {w : ι → ℝ} {V : ℝ} (hV_pos : 0 < V)
    (hV_eq : ∑ k ∈ s, (w k) ^ 2 * (36 * (1 + 2 * Cτ) * (σ_vec k) ^ 2) = V) :
    let Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ k ∈ s, w k • (X k ω - m_vec k)
    AEStronglyMeasurable Z μ ∧ ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      (∫ ω, ⟪a, Z ω⟫_ℝ ∂μ = 0) ∧
        ∀ t > 0, μ.real {ω | t < ⟪a, Z ω⟫_ℝ} ≤ (1 : ℝ) * Real.exp (-t ^ 2 / (2 * (√V) ^ 2)) := by
  intro Z; refine ⟨Finset.aestronglyMeasurable_fun_sum s fun k _ ↦
    (((aemeasurable_of_hasCenteredSubgaussianTail_inner (htail k)).sub
      aemeasurable_const).aestronglyMeasurable).const_smul (w k), fun a ha ↦ ?_⟩
  let w_nn : ι → ℝ≥0 := fun k ↦ ⟨(w k) ^ 2, sq_nonneg _⟩
  let c_nn : ι → ℝ≥0 := fun k ↦ ⟨36 * (1 + 2 * Cτ) * (σ_vec k) ^ 2, by positivity⟩
  have hsum_mgf : HasSubgaussianMGF (fun ω ↦ ⟪a, Z ω⟫_ℝ) (∑ i ∈ s, w_nn i * c_nn i) μ := by
    rw [show (fun ω ↦ ⟪a, Z ω⟫_ℝ) = fun ω ↦ ∑ k ∈ s, w k * ⟪a, X k ω - m_vec k⟫_ℝ from by
      ext ω; dsimp only [Z]; rw [inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [real_inner_smul_right]]
    exact HasSubgaussianMGF.sum_of_iIndepFun
      (hindep.comp (fun k x ↦ w k * ⟪a, x - m_vec k⟫_ℝ) fun k ↦ by fun_prop) fun k _ ↦ by
        have hmgf := (htail k a ha).hasSubgaussianMGF
        rw [show (⟨18 * (1 + 2 * Cτ) * (2 * (σ_vec k) ^ 2), by positivity⟩ : ℝ≥0) = c_nn k from
          by ext; simp [c_nn]; ring] at hmgf; exact hmgf.const_mul (w k)
  refine ⟨hsum_mgf.integral_eq_zero, fun t ht ↦ ?_⟩
  have htail_le := hsum_mgf.measure_ge_le ht.le
  rw [show ((∑ k ∈ s, w_nn k * c_nn k : ℝ≥0) : ℝ) = V from by push_cast; exact hV_eq] at htail_le
  rw [Real.sq_sqrt hV_pos.le, one_mul]
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)
    (measure_ne_top μ _)).trans htail_le
private lemma sq_norm_sub_mse_le_of_centered_dir {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {est : Ω → EuclideanSpace ℝ (Fin d)}
    {m_est θ₀ : EuclideanSpace ℝ (Fin d)} {V : ℝ} (hV_pos : 0 < V)
    (hZ_meas : AEStronglyMeasurable (fun ω ↦ est ω - m_est) μ)
    (hZ_dir : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      (∫ ω, ⟪a, est ω - m_est⟫_ℝ ∂μ = 0) ∧ ∀ t > 0,
        μ.real {ω | t < ⟪a, est ω - m_est⟫_ℝ} ≤ (1 : ℝ) * Real.exp (-t ^ 2 / (2 * (√V) ^ 2))) :
    Integrable (fun ω ↦ ‖est ω - θ₀‖ ^ 2) μ ∧
      ∫ ω, ‖est ω - θ₀‖ ^ 2 ∂μ ≤ 2 * ‖m_est - θ₀‖ ^ 2 + 8 * (d : ℝ) * V := by
  have hint_var :=
    integrable_norm_sq_of_directional_tail hZ_meas zero_lt_one (Real.sqrt_pos.mpr hV_pos) hZ_dir
  have hbound_var :=
    integral_norm_sq_le_of_directional_tail hZ_meas zero_lt_one (Real.sqrt_pos.mpr hV_pos) hZ_dir
  rw [Real.sq_sqrt hV_pos.le] at hbound_var
  have hpt : ∀ ω, ‖est ω - θ₀‖ ^ 2 ≤ 2 * ‖est ω - m_est‖ ^ 2 + 2 * ‖m_est - θ₀‖ ^ 2 := fun ω ↦ by
    have htri : ‖est ω - θ₀‖ ≤ ‖est ω - m_est‖ + ‖m_est - θ₀‖ := by
      rw [show est ω - θ₀ = (est ω - m_est) + (m_est - θ₀) by abel]; exact norm_add_le _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖est ω - m_est‖ - ‖m_est - θ₀‖)]
  have hint_tot : Integrable (fun ω ↦ ‖est ω - θ₀‖ ^ 2) μ :=
    ((hint_var.const_mul 2).add (integrable_const (2 * ‖m_est - θ₀‖ ^ 2))).mono'
      ((((hZ_meas.aemeasurable.add (aemeasurable_const (b := m_est - θ₀))).congr
        (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, sub_add_sub_cancel])).norm.pow_const
          2).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hint_tot, (integral_mono hint_tot ((hint_var.const_mul 2).add
    (integrable_const _)) hpt).trans ?_⟩
  simp only [Pi.add_apply]; rw [integral_add (hint_var.const_mul 2) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith
private lemma modelSelectionCandidate_mse_le {d m n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {n_src : Fin m → ℕ} (hn_src : ∀ k, 1 ≤ n_src k) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θtilde_train : Ω → Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hindep_train : iIndepFun (fun k ω ↦ θtilde_train ω k) μ)
    (htail_train0 : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde_train ω 0 - θ₀⟫_ℝ) Cτ
        (τ * Real.sqrt (2 / (n₀ : ℝ))) μ)
    (htail_src : ∀ (k : Fin m) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde_train ω k.succ - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_src k : ℝ)) μ) (S : Finset (Fin m)) :
    let n_train : Fin (m + 1) → ℝ := Fin.cases ((n₀ : ℝ) / 2) (fun k : Fin m ↦ (n_src k : ℝ))
    let N_S : ℝ := ∑ k ∈ S, (n_src k : ℝ) + (n₀ : ℝ) / 2
    Integrable (fun ω ↦ ‖modelSelectionCandidate n_train S (θtilde_train ω) - θ₀‖ ^ 2) μ ∧
      ∫ ω, ‖modelSelectionCandidate n_train S (θtilde_train ω) - θ₀‖ ^ 2 ∂μ ≤
        2 * (N_S⁻¹ ^ 2 * ‖∑ k ∈ S, (n_src k : ℝ) • (θ k - θ₀)‖ ^ 2) +
          288 * (1 + 2 * Cτ) * (d : ℝ) * τ ^ 2 / N_S := by
  intro n_train N_S; have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hNS_pos : 0 < N_S := by
    have : 0 ≤ ∑ k ∈ S, (n_src k : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    dsimp only [N_S]; linarith
  let θ_ext : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.cases θ₀ θ
  let μ_S : EuclideanSpace ℝ (Fin d) := modelSelectionCandidate n_train S θ_ext
  have hbias_sq : ‖μ_S - θ₀‖ ^ 2 = N_S⁻¹ ^ 2 * ‖∑ k ∈ S, (n_src k : ℝ) • (θ k - θ₀)‖ ^ 2 := by
    have hθ₀ : N_S⁻¹ • (∑ k ∈ S, (n_src k : ℝ) • θ₀ + ((n₀ : ℝ) / 2) • θ₀) = θ₀ := by
      rw [← Finset.sum_smul, ← add_smul]; change N_S⁻¹ • N_S • θ₀ = θ₀
      rw [smul_smul, inv_mul_cancel₀ hNS_pos.ne', one_smul]
    have hvec : μ_S - θ₀ = N_S⁻¹ • ∑ k ∈ S, (n_src k : ℝ) • (θ k - θ₀) := by
      rw [show μ_S - θ₀ = N_S⁻¹ • (∑ k ∈ S, (n_src k : ℝ) • θ k + ((n₀ : ℝ) / 2) • θ₀) -
          N_S⁻¹ • (∑ k ∈ S, (n_src k : ℝ) • θ₀ + ((n₀ : ℝ) / 2) • θ₀) from by rw [hθ₀]; rfl,
        ← smul_sub, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact congrArg (N_S⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm)
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNS_pos.le), mul_pow]
  let idxSet : Finset (Fin (m + 1)) := insert 0 (S.image Fin.succ)
  let σ_vec : Fin (m + 1) → ℝ := Fin.cases (τ * Real.sqrt (2 / (n₀ : ℝ)))
    (fun k : Fin m ↦ τ / Real.sqrt (n_src k : ℝ))
  let w : Fin (m + 1) → ℝ := fun k ↦ n_train k / N_S
  let V : ℝ := 36 * (1 + 2 * Cτ) * τ ^ 2 / N_S; have hV_pos : 0 < V := by positivity
  have hV_eq : ∑ k ∈ idxSet, (w k) ^ 2 * (36 * (1 + 2 * Cτ) * (σ_vec k) ^ 2) = V := by
    have hV_term : ∀ k : Fin (m + 1), (w k) ^ 2 * (36 * (1 + 2 * Cτ) * (σ_vec k) ^ 2) =
        36 * (1 + 2 * Cτ) * τ ^ 2 * n_train k / N_S ^ 2 := fun k ↦ by
      cases k using Fin.cases with
      | zero => dsimp only [w, n_train, σ_vec]
                rw [Fin.cases_zero, Fin.cases_zero, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
                field_simp [hn₀_pos.ne', hNS_pos.ne']
      | succ k => have hnk : (0 : ℝ) < n_src k := by exact_mod_cast hn_src k
                  dsimp only [w, n_train, σ_vec]; rw [Fin.cases_succ, Fin.cases_succ, div_pow,
                    div_pow, Real.sq_sqrt hnk.le]; field_simp [hnk.ne', hNS_pos.ne']
    have hsum : ∑ k ∈ idxSet, n_train k = N_S := by
      rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
      change n_train 0 + ∑ k ∈ S, n_train k.succ = N_S; rw [add_comm]; rfl
    rw [Finset.sum_congr rfl fun k _ ↦ hV_term k, ← Finset.sum_div, ← Finset.mul_sum, hsum]
    dsimp only [V]; field_simp [hNS_pos.ne']
  have htail_ext : ∀ (k : Fin (m + 1)) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde_train ω k - θ_ext k⟫_ℝ) Cτ (σ_vec k) μ :=
    fun k ↦ Fin.cases htail_train0 htail_src k
  obtain ⟨hZ_meas, hZ_dir⟩ :=
    weighted_sum_directional_tail hCτ hindep_train htail_ext idxSet hV_pos hV_eq
  have hZ_eq : (fun ω ↦ ∑ k ∈ idxSet, w k • (θtilde_train ω k - θ_ext k)) =
      fun ω ↦ modelSelectionCandidate n_train S (θtilde_train ω) - μ_S := by
    ext ω
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
    simp only [μ_S, modelSelectionCandidate_def, show ∑ k ∈ S, n_train k.succ + n_train 0 = N_S
      from rfl, w, div_eq_inv_mul, smul_sub, smul_add, Finset.smul_sum, Finset.sum_sub_distrib,
      smul_smul]; abel_nf
  rw [hZ_eq] at hZ_meas hZ_dir; obtain ⟨hint_tot, hmse_tot⟩ :=
    sq_norm_sub_mse_le_of_centered_dir hV_pos hZ_meas hZ_dir
  exact ⟨hint_tot, hmse_tot.trans_eq (by rw [hbias_sq]; dsimp only [V]; ring)⟩
/-- Universal constant $C_{\mathrm{thm}}(C_\tau)$ in `modelSelectionEstimator_mse_le`. -/
def msTheoremConst (Cτ : ℝ) : ℝ := 576 * (1 + 2 * Cτ) + 192 * (msCalibConst Cτ) ^ 2
lemma msTheoremConst_def (Cτ : ℝ) :
    msTheoremConst Cτ = 576 * (1 + 2 * Cτ) + 192 * (msCalibConst Cτ) ^ 2 := by rfl
/-- Strict positivity of `msTheoremConst Cτ` for `0 < Cτ`. -/
theorem msTheoremConst_pos {Cτ : ℝ} (hCτ : 0 < Cτ) : 0 < msTheoremConst Cτ := by
  rw [msTheoremConst_def]; have := msCalibConst_pos Cτ; positivity
/-- **Split-target model-selection oracle inequality**:
under independent training and validation estimators with directional centered sub-Gaussian tails,
`modelSelectionEstimator` satisfies the oracle MSE bound. -/
theorem modelSelectionEstimator_mse_le {d m M n₀ : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hn₀ : 1 ≤ n₀)
    {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) {n_src : Fin m → ℕ} (hn_src : ∀ k, 1 ≤ n_src k)
    (fam : Fin M → Finset (Fin m)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θtilde_train : Ω → Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    {θtilde_val : Ω → EuclideanSpace ℝ (Fin d)} (hindep_split : IndepFun θtilde_val θtilde_train μ)
    (hindep_train : iIndepFun (fun k ω ↦ θtilde_train ω k) μ)
    (htail_val : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde_val ω - θ₀⟫_ℝ) Cτ
        (τ * Real.sqrt (2 / (n₀ : ℝ))) μ)
    (htail_train0 : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde_train ω 0 - θ₀⟫_ℝ) Cτ
        (τ * Real.sqrt (2 / (n₀ : ℝ))) μ)
    (htail_src : ∀ (k : Fin m) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde_train ω k.succ - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_src k : ℝ)) μ) :
    let n_train : Fin (m + 1) → ℝ := Fin.cases ((n₀ : ℝ) / 2) (fun k : Fin m ↦ (n_src k : ℝ))
    let N : Fin M → ℝ := fun j ↦ ∑ k ∈ fam j, (n_src k : ℝ) + (n₀ : ℝ) / 2
    Integrable (fun ω ↦
      ‖modelSelectionEstimator hM n_train fam (θtilde_train ω) (θtilde_val ω) - θ₀‖ ^ 2) μ ∧
      ∫ ω, ‖modelSelectionEstimator hM n_train fam (θtilde_train ω) (θtilde_val ω) - θ₀‖ ^ 2 ∂μ ≤
        msTheoremConst Cτ *
          ((Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun j ↦
              (N j)⁻¹ ^ 2 * ‖∑ k ∈ fam j, (n_src k : ℝ) • (θ k - θ₀)‖ ^ 2 +
                (d : ℝ) * τ ^ 2 / N j) +
            τ ^ 2 * (min (Real.log M) (d : ℝ) / (n₀ : ℝ))) := by
  intro n_train N
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hC_ge4 : 4 ≤ msTheoremConst Cτ := by
    rw [msTheoremConst_def]; have := sq_nonneg (msCalibConst Cτ); linarith
  have hC_ge576 : 576 * (1 + 2 * Cτ) ≤ msTheoremConst Cτ := by
    rw [msTheoremConst_def]; have := sq_nonneg (msCalibConst Cτ); linarith
  have hcand_all : ∀ j : Fin M,
      Integrable (fun ω ↦ ‖modelSelectionCandidate n_train (fam j) (θtilde_train ω) - θ₀‖ ^ 2) μ ∧
      ∫ ω, ‖modelSelectionCandidate n_train (fam j) (θtilde_train ω) - θ₀‖ ^ 2 ∂μ ≤
        2 * ((N j)⁻¹ ^ 2 * ‖∑ k ∈ fam j, (n_src k : ℝ) • (θ k - θ₀)‖ ^ 2) +
          288 * (1 + 2 * Cτ) * (d : ℝ) * τ ^ 2 / N j := fun j ↦
    modelSelectionCandidate_mse_le hn₀ hn_src hτ hCτ θ₀ θ hindep_train htail_train0
      htail_src (fam j)
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp_rw [show ∀ ω, modelSelectionEstimator (le_refl 1) n_train fam (θtilde_train ω)
        (θtilde_val ω) = modelSelectionCandidate n_train (fam 0) (θtilde_train ω) from fun ω ↦
      congrArg (fun j ↦ modelSelectionCandidate n_train (fam j) (θtilde_train ω))
        (Subsingleton.elim _ 0)]
    obtain ⟨hint0, hmse0⟩ := hcand_all 0; refine ⟨hint0, hmse0.trans ?_⟩
    have hinf_eq : Finset.univ.inf' hne (fun j : Fin 1 ↦
        (N j)⁻¹ ^ 2 * ‖∑ k ∈ fam j, (n_src k : ℝ) • (θ k - θ₀)‖ ^ 2 + (d : ℝ) * τ ^ 2 / N j) =
        (N 0)⁻¹ ^ 2 * ‖∑ k ∈ fam 0, (n_src k : ℝ) • (θ k - θ₀)‖ ^ 2 + (d : ℝ) * τ ^ 2 / N 0 :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
        ((Finset.le_inf'_iff hne _).mpr fun j _ ↦ by rw [Subsingleton.elim j 0])
    have hNS_pos : 0 < N 0 := by
      have : 0 ≤ ∑ k ∈ fam 0, (n_src k : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      dsimp only [N]; linarith
    rw [hinf_eq, Nat.cast_one, Real.log_one, min_eq_left (Nat.cast_nonneg d), zero_div, mul_zero,
      add_zero, mul_add (msTheoremConst Cτ), show 288 * (1 + 2 * Cτ) * (d : ℝ) * τ ^ 2 / N 0 =
        288 * (1 + 2 * Cτ) * ((d : ℝ) * τ ^ 2 / N 0) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hval_ae := aemeasurable_of_hasCenteredSubgaussianTail_inner htail_val
    have htrain_ae : AEMeasurable θtilde_train μ := aemeasurable_pi_iff.mpr fun k ↦ Fin.cases
      (aemeasurable_of_hasCenteredSubgaussianTail_inner htail_train0)
      (fun j ↦ aemeasurable_of_hasCenteredSubgaussianTail_inner (htail_src j)) k
    let β : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → Fin M → EuclideanSpace ℝ (Fin d) :=
      fun y j ↦ modelSelectionCandidate n_train (fam j) y
    let σ_val : ℝ := τ * Real.sqrt (2 / (n₀ : ℝ))
    have hσ_val_pos : 0 < σ_val := mul_pos hτ (Real.sqrt_pos.mpr (by positivity))
    have hσ_val_sq : σ_val ^ 2 = 2 * τ ^ 2 / (n₀ : ℝ) := by
      dsimp only [σ_val]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hper_j : ∀ j₀ : Fin M,
        Integrable (fun ω ↦ ‖modelSelectionPick hM (β (θtilde_train ω)) (θtilde_val ω) -
            θ₀‖ ^ 2) μ ∧
          ∫ ω, ‖modelSelectionPick hM (β (θtilde_train ω)) (θtilde_val ω) - θ₀‖ ^ 2 ∂μ ≤
            msTheoremConst Cτ * (((N j₀)⁻¹ ^ 2 * ‖∑ k ∈ fam j₀, (n_src k : ℝ) • (θ k - θ₀)‖ ^ 2 +
              (d : ℝ) * τ ^ 2 / N j₀) + τ ^ 2 * (min (Real.log M) (d : ℝ) / (n₀ : ℝ))) :=
      fun j₀ ↦ by
        obtain ⟨hint_j₀, hmse_j₀⟩ := hcand_all j₀; have hNS_pos : 0 < N j₀ := by
          have : 0 ≤ ∑ k ∈ fam j₀, (n_src k : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          dsimp only [N]; linarith
        obtain ⟨hint_tot, hmse_tot⟩ := modelSelectionPick_fubini_mse_le hd hM hval_ae htrain_ae
          hindep_split (measurable_pi_iff.mpr fun j ↦ measurable_modelSelectionCandidate n_train
            (fam j)) hCτ hσ_val_pos (fun a ha t ht ↦ (htail_val a ha).measureReal_gt_le ht)
          (by positivity) hint_j₀ hmse_j₀
        refine ⟨hint_tot, hmse_tot.trans ?_⟩
        have hmin_ge : 1 / 2 ≤ min (Real.log M) (d : ℝ) :=
          le_min (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hM2)))
            (by linarith [(by exact_mod_cast hd : (1 : ℝ) ≤ d)])
        have hpen_le : 32 * (msCalibConst Cτ) ^ 2 * σ_val ^ 2 * (min (Real.log M) (d : ℝ) + 1) ≤
            msTheoremConst Cτ * (τ ^ 2 * (min (Real.log M) (d : ℝ) / (n₀ : ℝ))) := by
          have hCpos := msCalibConst_pos Cτ
          refine (mul_le_mul_of_nonneg_left (by linarith : min (Real.log M) (d : ℝ) + 1 ≤
            3 * min (Real.log M) (d : ℝ)) (by positivity)).trans ?_
          rw [show 32 * (msCalibConst Cτ) ^ 2 * σ_val ^ 2 * (3 * min (Real.log M) (d : ℝ)) =
            192 * (msCalibConst Cτ) ^ 2 * (τ ^ 2 * (min (Real.log M) (d : ℝ) / (n₀ : ℝ))) by
              rw [hσ_val_sq]; ring]
          exact mul_le_mul_of_nonneg_right (by rw [msTheoremConst_def]; linarith) (by positivity)
        rw [mul_add (2 : ℝ), mul_add (msTheoremConst Cτ), mul_add (msTheoremConst Cτ)]
        refine add_le_add (add_le_add ?_ ?_) hpen_le
        · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [hC_ge4]) (by positivity)
        · rw [show 2 * (288 * (1 + 2 * Cτ) * (d : ℝ) * τ ^ 2 / N j₀) =
            576 * (1 + 2 * Cτ) * ((d : ℝ) * τ ^ 2 / N j₀) by ring]
          exact mul_le_mul_of_nonneg_right hC_ge576 (by positivity)
    obtain ⟨j_min, _, hj_min⟩ := Finset.exists_mem_eq_inf' hne fun j : Fin M ↦
      (N j)⁻¹ ^ 2 * ‖∑ k ∈ fam j, (n_src k : ℝ) • (θ k - θ₀)‖ ^ 2 + (d : ℝ) * τ ^ 2 / N j
    exact ⟨(hper_j ⟨0, hM⟩).1, (hper_j j_min).2.trans_eq (by rw [hj_min])⟩
/-- Adaptation-cost constant $C_{\mathrm{MS, cost}}(C_\tau) := 4 C_{\mathrm{thm}}(C_\tau)$. -/
def msAdaptationCostConst (Cτ : ℝ) : ℝ := 4 * msTheoremConst Cτ
lemma msAdaptationCostConst_def (Cτ : ℝ) : msAdaptationCostConst Cτ = 4 * msTheoremConst Cτ :=
  by rfl
/-- Strict positivity of `msAdaptationCostConst Cτ` for `0 < Cτ`. -/
theorem msAdaptationCostConst_pos {Cτ : ℝ} (hCτ : 0 < Cτ) : 0 < msAdaptationCostConst Cτ := by
  rw [msAdaptationCostConst_def]; exact mul_pos (by norm_num) (msTheoremConst_pos hCτ)
private lemma oracleRate_exists_source_subset {d m n₀ n_src : ℕ} (h : Fin m → ℝ) (τ : ℝ) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    ∃ (A : Finset (Fin m)) (B : ℝ), 0 ≤ B ∧ (∀ k ∈ A, h k ≤ B) ∧ oracleRate d m h n_vec τ =
      (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (A.card : ℝ) * (n_src : ℝ)) + B ^ 2 := by
  intro n_vec; obtain ⟨S_opt, hS_mem, hS_eq⟩ :=
    Finset.exists_mem_eq_inf' (sourceSubsets_nonempty m) (oracleRateTerm d m h n_vec τ)
  let A : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k.succ ∈ S_opt
  let B : ℝ := (insert 0 S_opt).sup' (Finset.insert_nonempty 0 S_opt) (padBias h)
  have hS_set : S_opt = insert 0 (A.image Fin.succ) := by
    ext x; cases x using Fin.cases with
    | zero => simp [A, (mem_sourceSubsets_iff m S_opt).mp hS_mem] | succ k => simp [A]
  have hsum : ∑ x ∈ S_opt, (n_vec x : ℝ) = (n₀ : ℝ) + (A.card : ℝ) * (n_src : ℝ) := by
    rw [hS_set, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ heq ↦ Fin.succ_injective _ heq)]
    simp only [n_vec, Fin.cases_zero, Fin.cases_succ, Finset.sum_const, nsmul_eq_mul]
  exact ⟨A, B,
    (by simpa only [padBias_zero] using
      Finset.le_sup' (padBias h) (Finset.mem_insert_self 0 S_opt)),
    fun k hk ↦ by simpa only [padBias_succ] using
      Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem (Finset.mem_filter.mp hk).2),
    by rw [oracleRate_def, hS_eq, oracleRateTerm_def, hsum]⟩
private lemma validation_penalty_ratio_le {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {h : Fin m → ℝ} {τ : ℝ} (hτ : 0 < τ) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    τ ^ 2 * (min (m : ℝ) (d : ℝ) / (n₀ : ℝ)) / oracleRate d m h n_vec τ ≤
      2 * max ((min 1 ((m : ℝ) / (d : ℝ))) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))) 1 := by
  intro n_vec; have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hsum_n : ∑ k : Fin (m + 1), (n_vec k : ℝ) = (n₀ : ℝ) + (m : ℝ) * (n_src : ℝ) := by
    rw [Fin.sum_univ_succ]; simp [n_vec, Finset.sum_const, nsmul_eq_mul]
  have hr_ge : (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) ≤ oracleRate d m h n_vec τ :=
    hsum_n ▸ oracleRate_ge_allPooled d m h (Fin.cases hn₀ (fun _ ↦ hn_src)) τ
  have hmin_eq : min (m : ℝ) (d : ℝ) / (d : ℝ) = min 1 ((m : ℝ) / (d : ℝ)) := by
    rcases le_total (m : ℝ) (d : ℝ) with hmd | hdm
    · rw [min_eq_left hmd, min_eq_right ((div_le_one hd_pos).mpr hmd)]
    · rw [min_eq_right hdm, div_self hd_pos.ne', min_eq_left ((one_le_div hd_pos).mpr hdm)]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hr_ge).trans ?_
  rw [show τ ^ 2 * (min (m : ℝ) (d : ℝ) / (n₀ : ℝ)) /
      ((d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) =
      min 1 ((m : ℝ) / (d : ℝ)) + min 1 ((m : ℝ) / (d : ℝ)) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))
    from by rw [← hmin_eq]; field_simp [hτ.ne', hd_pos.ne', hn₀_pos.ne']]
  linarith [min_le_left 1 ((m : ℝ) / (d : ℝ)),
    le_max_left (min 1 ((m : ℝ) / (d : ℝ)) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))) 1,
    le_max_right (min 1 ((m : ℝ) / (d : ℝ)) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))) 1]
/-- **Split-target adaptation cost upper bound**:
adaptation cost of `modelSelectionEstimator` over `unitCubeBiasClass m`. -/
theorem modelSelectionEstimator_adaptationCost_le {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ) {h : Fin m → ℝ}
    (_hh : h ∈ unitCubeBiasClass m) {θ₀ : EuclideanSpace ℝ (Fin d)}
    {θ : Fin m → EuclideanSpace ℝ (Fin d)} (hθ : Fin.cases θ₀ θ ∈ biasBall d m h)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θtilde_train : Ω → Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    {θtilde_val : Ω → EuclideanSpace ℝ (Fin d)} (hindep_split : IndepFun θtilde_val θtilde_train μ)
    (hindep_train : iIndepFun (fun k ω ↦ θtilde_train ω k) μ)
    (htail_val : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde_val ω - θ₀⟫_ℝ) Cτ
        (τ * Real.sqrt (2 / (n₀ : ℝ))) μ)
    (htail_train0 : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde_train ω 0 - θ₀⟫_ℝ) Cτ
        (τ * Real.sqrt (2 / (n₀ : ℝ))) μ)
    (htail_src : ∀ (k : Fin m) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θtilde_train ω k.succ - θ k⟫_ℝ) Cτ
        (τ / Real.sqrt (n_src : ℝ)) μ) :
    let fam : Fin (2 ^ m) → Finset (Fin m) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_finset, Fintype.card_fin])).symm
    let n_train : Fin (m + 1) → ℝ := Fin.cases ((n₀ : ℝ) / 2) (fun _ : Fin m ↦ (n_src : ℝ))
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    (∫ ω, ‖modelSelectionEstimator Nat.one_le_two_pow n_train fam (θtilde_train ω)
        (θtilde_val ω) - θ₀‖ ^ 2 ∂μ) / oracleRate d m h n_vec τ ≤
      msAdaptationCostConst Cτ *
        max ((min 1 ((m : ℝ) / (d : ℝ))) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))) 1 := by
  intro fam n_train n_vec
  let maxT : ℝ := max ((min 1 ((m : ℝ) / (d : ℝ))) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))) 1
  have hr_pos : 0 < oracleRate d m h n_vec τ :=
    oracleRate_pos hd h (Fin.cases hn₀ (fun _ ↦ hn_src)) hτ
  have hmse := (modelSelectionEstimator_mse_le hd Nat.one_le_two_pow hn₀ hτ hCτ θ₀ θ
    (fun _ ↦ hn_src) fam hindep_split hindep_train htail_val htail_train0 htail_src).2
  let e : Finset (Fin m) ≃ Fin (2 ^ m) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_finset, Fintype.card_fin])
  obtain ⟨A_opt, B_opt, hB_nn, hB_le, hR_eq⟩ :=
    oracleRate_exists_source_subset (d := d) (n₀ := n₀) (n_src := n_src) h τ
  let j_opt : Fin (2 ^ m) := e A_opt; have hfam_j : fam j_opt = A_opt := e.symm_apply_apply A_opt
  let N : Fin (2 ^ m) → ℝ := fun j ↦ ∑ _k ∈ fam j, (n_src : ℝ) + (n₀ : ℝ) / 2
  have hNj_eq : N j_opt = (A_opt.card : ℝ) * (n_src : ℝ) + (n₀ : ℝ) / 2 := by
    dsimp only [N]; rw [hfam_j, Finset.sum_const, nsmul_eq_mul]
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hNj_pos : 0 < N j_opt := by rw [hNj_eq]; positivity
  have hbias_term_le :
      (N j_opt)⁻¹ ^ 2 * ‖∑ k ∈ fam j_opt, (n_src : ℝ) • (θ k - θ₀)‖ ^ 2 ≤ B_opt ^ 2 := by
    have hbias_sum : ‖∑ k ∈ fam j_opt, (n_src : ℝ) • (θ k - θ₀)‖ ≤
        ((A_opt.card : ℝ) * (n_src : ℝ)) * B_opt := by
      rw [hfam_j]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ ↦ (n_src : ℝ) * B_opt)
        fun k hk ↦ ?_)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
      rw [norm_smul, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left ((by simpa using hθ k : ‖θ k - θ₀‖ ≤ h k).trans
        (hB_le k hk)) (Nat.cast_nonneg _)
    have hdiv : (N j_opt)⁻¹ * ‖∑ k ∈ fam j_opt, (n_src : ℝ) • (θ k - θ₀)‖ ≤ B_opt := by
      rw [← div_eq_inv_mul, div_le_iff₀ hNj_pos]; exact (hbias_sum.trans
        (mul_le_mul_of_nonneg_right (by rw [hNj_eq]; linarith) hB_nn)).trans_eq (mul_comm _ _)
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hdiv 2
  have hinf_le_2R : (Finset.univ.inf' ⟨⟨0, Nat.one_le_two_pow⟩, Finset.mem_univ _⟩ fun j ↦
      (N j)⁻¹ ^ 2 * ‖∑ k ∈ fam j, (n_src : ℝ) • (θ k - θ₀)‖ ^ 2 + (d : ℝ) * τ ^ 2 / N j) ≤
      2 * oracleRate d m h n_vec τ := by
    have hvar_term_le : (d : ℝ) * τ ^ 2 / N j_opt ≤
        2 * ((d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (A_opt.card : ℝ) * (n_src : ℝ))) := by
      rw [mul_div_assoc', div_le_div_iff₀ hNj_pos (by positivity), hNj_eq]
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) * τ ^ 2 by positivity,
        show (0 : ℝ) ≤ (A_opt.card : ℝ) * (n_src : ℝ) by positivity]
    exact (Finset.inf'_le _ (Finset.mem_univ j_opt)).trans
      (by rw [hR_eq]; linarith [hbias_term_le, hvar_term_le, sq_nonneg B_opt])
  have hpen_le : τ ^ 2 * (min (Real.log ((2 ^ m : ℕ) : ℝ)) (d : ℝ) / (n₀ : ℝ)) ≤
      τ ^ 2 * (min (m : ℝ) (d : ℝ) / (n₀ : ℝ)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_min_right (d : ℝ) <| by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg m) log_two_le_one) hn₀_pos.le) (sq_nonneg τ)
  have hratio := validation_penalty_ratio_le (h := h) hd hn₀ hn_src hτ
  have hthm_nn := (msTheoremConst_pos hCτ).le
  have hdiv_mse : (∫ ω, ‖modelSelectionEstimator Nat.one_le_two_pow n_train fam (θtilde_train ω)
      (θtilde_val ω) - θ₀‖ ^ 2 ∂μ) / oracleRate d m h n_vec τ ≤
      msTheoremConst Cτ * (2 + 2 * maxT) := by
    refine (div_le_div_of_nonneg_right (hmse.trans (mul_le_mul_of_nonneg_left
      (add_le_add hinf_le_2R hpen_le) hthm_nn)) hr_pos.le).trans ?_
    rw [show msTheoremConst Cτ * (2 * oracleRate d m h n_vec τ +
          τ ^ 2 * (min (m : ℝ) (d : ℝ) / (n₀ : ℝ))) / oracleRate d m h n_vec τ =
        msTheoremConst Cτ * (2 + τ ^ 2 * (min (m : ℝ) (d : ℝ) / (n₀ : ℝ)) /
          oracleRate d m h n_vec τ) by field_simp [hr_pos.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith) hthm_nn
  have hmax_ge1 : 1 ≤ maxT := le_max_right _ _
  exact hdiv_mse.trans (by rw [msAdaptationCostConst_def]; nlinarith)
end SplitModelSelection
/-! ### 4. Unsplit Gated Model Selection and `intrinsicCost` Upper Bound -/
section UnsplitModelSelection
/-- Unweighted source-average candidate estimator $|S|^{-1} \sum_{k \in S} \omega_{k+1}$. -/
def nonemptySourceCandidate {d m : ℕ} (S : Finset (Fin m))
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (S.card : ℝ)⁻¹ • ∑ k ∈ S, ω k.succ
lemma nonemptySourceCandidate_def {d m : ℕ} (S : Finset (Fin m))
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    nonemptySourceCandidate S ω = (S.card : ℝ)⁻¹ • ∑ k ∈ S, ω k.succ := by rfl
@[simp, grind =] theorem nonemptySourceCandidate_apply {d m : ℕ} (S : Finset (Fin m))
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    nonemptySourceCandidate S ω = (S.card : ℝ)⁻¹ • ∑ k ∈ S, ω k.succ := by rfl
/-- Continuity of `nonemptySourceCandidate S` in `ω`. -/
@[fun_prop] theorem continuous_nonemptySourceCandidate {d m : ℕ} (S : Finset (Fin m)) :
    Continuous (fun ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      nonemptySourceCandidate S ω) := by simp only [nonemptySourceCandidate_def]; fun_prop
/-- Borel measurability of `nonemptySourceCandidate S`. -/
@[fun_prop] theorem measurable_nonemptySourceCandidate {d m : ℕ} (S : Finset (Fin m)) :
    Measurable (fun ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      nonemptySourceCandidate S ω) := (continuous_nonemptySourceCandidate S).measurable
/-- Expectation linearity for `nonemptySourceCandidate S`. -/
theorem integral_nonemptySourceCandidate {d m : ℕ} (S : Finset (Fin m))
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hint : ∀ k : Fin (m + 1), Integrable (fun ω ↦ ω k) P) :
    ∫ ω, nonemptySourceCandidate S ω ∂P = nonemptySourceCandidate S (fun k ↦ ∫ ω, ω k ∂P) := by
  simp_rw [nonemptySourceCandidate_def]
  rw [integral_smul, integral_finsetSum S fun k _ ↦ hint k.succ]
/-- Gate radius prefactor $64 \sqrt{1 + 2 C_\tau} \sqrt{3 + \log \max(C_\tau, 1)}$. -/
def unsplitGateConst (Cτ : ℝ) : ℝ :=
  64 * Real.sqrt (1 + 2 * Cτ) * Real.sqrt (3 + Real.log (max Cτ 1))
lemma unsplitGateConst_def (Cτ : ℝ) : unsplitGateConst Cτ =
    64 * Real.sqrt (1 + 2 * Cτ) * Real.sqrt (3 + Real.log (max Cτ 1)) := by rfl
/-- `64 ≤ unsplitGateConst Cτ` whenever `0 ≤ Cτ`. -/
theorem sixtyFour_le_unsplitGateConst {Cτ : ℝ} (hCτ : 0 ≤ Cτ) : 64 ≤ unsplitGateConst Cτ := by
  have h1 : 1 ≤ Real.sqrt (1 + 2 * Cτ) := Real.one_le_sqrt.mpr (by linarith)
  have h2 : 1 ≤ Real.sqrt (3 + Real.log (max Cτ 1)) :=
    Real.one_le_sqrt.mpr (by linarith [Real.log_nonneg (le_max_right Cτ 1)])
  rw [unsplitGateConst_def]; nlinarith
/-- Strict positivity of `unsplitGateConst Cτ` whenever `0 ≤ Cτ`. -/
theorem unsplitGateConst_pos {Cτ : ℝ} (hCτ : 0 ≤ Cτ) : 0 < unsplitGateConst Cτ :=
  lt_of_lt_of_le (by norm_num) (sixtyFour_le_unsplitGateConst hCτ)
/-- Unsplit model-selection candidate pick over nonempty source subsets `S : Finset (Fin m)`. -/
def unsplitModelSelectionPick {d m : ℕ} (hm : 1 ≤ m)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let hM : 1 ≤ Fintype.card {S : Finset (Fin m) // S.Nonempty} :=
    @Fintype.card_pos _ _ ⟨⟨Finset.univ, ⟨⟨0, hm⟩, Finset.mem_univ _⟩⟩⟩
  let e := Fintype.equivFin {S : Finset (Fin m) // S.Nonempty}
  modelSelectionPick hM (fun j ↦ nonemptySourceCandidate (e.symm j).1 ω) (ω 0)
lemma unsplitModelSelectionPick_def {d m : ℕ} (hm : 1 ≤ m)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : unsplitModelSelectionPick hm ω =
      let hM : 1 ≤ Fintype.card {S : Finset (Fin m) // S.Nonempty} :=
        @Fintype.card_pos _ _ ⟨⟨Finset.univ, ⟨⟨0, hm⟩, Finset.mem_univ _⟩⟩⟩
      let e := Fintype.equivFin {S : Finset (Fin m) // S.Nonempty}
      modelSelectionPick hM (fun j ↦ nonemptySourceCandidate (e.symm j).1 ω) (ω 0) := by rfl
private lemma unsplitModelSelectionPick_norm_sub_le {d m : ℕ} (hm : 1 ≤ m)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) {S : Finset (Fin m)} (hS : S.Nonempty) :
    ‖unsplitModelSelectionPick hm ω - ω 0‖ ≤ ‖nonemptySourceCandidate S ω - ω 0‖ := by
  let hM : 1 ≤ Fintype.card {T : Finset (Fin m) // T.Nonempty} :=
    @Fintype.card_pos _ _ ⟨⟨Finset.univ, ⟨⟨0, hm⟩, Finset.mem_univ _⟩⟩⟩
  let e := Fintype.equivFin {T : Finset (Fin m) // T.Nonempty}
  rw [unsplitModelSelectionPick_def]; simpa only [Equiv.symm_apply_apply] using
    modelSelectionPick_norm_sub_le hM (fun j ↦ nonemptySourceCandidate (e.symm j).1 ω) (ω 0)
      (e ⟨S, hS⟩)
/-- Measurability of `unsplitModelSelectionPick hm`. -/
@[fun_prop] theorem measurable_unsplitModelSelectionPick {d m : ℕ} (hm : 1 ≤ m) :
    Measurable (unsplitModelSelectionPick hm (d := d)) := by
  let hM : 1 ≤ Fintype.card {S : Finset (Fin m) // S.Nonempty} :=
    @Fintype.card_pos _ _ ⟨⟨Finset.univ, ⟨⟨0, hm⟩, Finset.mem_univ _⟩⟩⟩
  let e := Fintype.equivFin {S : Finset (Fin m) // S.Nonempty}
  exact measurable_modelSelectionPick_comp hM (measurable_pi_iff.mpr fun j ↦
    measurable_nonemptySourceCandidate (e.symm j).1) (measurable_pi_apply 0)
/-- Gated unsplit model-selection estimator (`unsplitGateConst Cτ * τ * √(d / n₀)` gate). -/
def unsplitModelSelectionEstimator (d m n₀ : ℕ) (τ Cτ : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if hm : 1 ≤ m then
    if ‖unsplitModelSelectionPick hm ω - ω 0‖ ≤
        unsplitGateConst Cτ * τ * Real.sqrt ((d : ℝ) / (n₀ : ℝ)) then
      unsplitModelSelectionPick hm ω else ω 0
  else ω 0
lemma unsplitModelSelectionEstimator_def (d m n₀ : ℕ) (τ Cτ : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : unsplitModelSelectionEstimator d m n₀ τ Cτ ω =
      if hm : 1 ≤ m then
        if ‖unsplitModelSelectionPick hm ω - ω 0‖ ≤
            unsplitGateConst Cτ * τ * Real.sqrt ((d : ℝ) / (n₀ : ℝ)) then
          unsplitModelSelectionPick hm ω else ω 0
      else ω 0 := by rfl
@[simp, grind =] theorem unsplitModelSelectionEstimator_apply_of_one_le {d m n₀ : ℕ}
    (hm : 1 ≤ m) (τ Cτ : ℝ) (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    unsplitModelSelectionEstimator d m n₀ τ Cτ ω =
      if ‖unsplitModelSelectionPick hm ω - ω 0‖ ≤
          unsplitGateConst Cτ * τ * Real.sqrt ((d : ℝ) / (n₀ : ℝ)) then
        unsplitModelSelectionPick hm ω else ω 0 := by
  rw [unsplitModelSelectionEstimator_def]; simp only [hm, ↓reduceDIte]
/-- Borel measurability of `unsplitModelSelectionEstimator d m n₀ τ Cτ`. -/
@[fun_prop] theorem measurable_unsplitModelSelectionEstimator (d m n₀ : ℕ) (τ Cτ : ℝ) :
    Measurable (unsplitModelSelectionEstimator d m n₀ τ Cτ) := by
  by_cases hm : 1 ≤ m
  · rw [show unsplitModelSelectionEstimator d m n₀ τ Cτ = fun ω ↦
        if ‖unsplitModelSelectionPick hm ω - ω 0‖ ≤
            unsplitGateConst Cτ * τ * Real.sqrt ((d : ℝ) / (n₀ : ℝ)) then
          unsplitModelSelectionPick hm ω else ω 0 from funext fun ω ↦
        unsplitModelSelectionEstimator_apply_of_one_le hm τ Cτ ω]
    exact Measurable.ite (measurableSet_le (((measurable_unsplitModelSelectionPick hm).sub
      (measurable_pi_apply 0)).norm) measurable_const) (measurable_unsplitModelSelectionPick hm)
      (measurable_pi_apply 0)
  · rw [show unsplitModelSelectionEstimator d m n₀ τ Cτ = fun ω ↦ ω 0 from funext fun ω ↦ by
      rw [unsplitModelSelectionEstimator_def]; simp only [hm, ↓reduceDIte]]
    exact measurable_pi_apply 0
/-- Universal cost constant $C_{\mathrm{cost}}(C_\tau)$ in `intrinsicCost_unitCubeBiasClass_le`. -/
def unsplitCostConst (Cτ : ℝ) : ℝ :=
  (4 * unsplitGateConst Cτ ^ 2 + 16 * Cτ + 4 + 1152 * (1 + 2 * Cτ)) +
    2 * (64 * msCalibConst Cτ ^ 2 + Real.sqrt (32 * Cτ))
lemma unsplitCostConst_def (Cτ : ℝ) : unsplitCostConst Cτ =
    (4 * unsplitGateConst Cτ ^ 2 + 16 * Cτ + 4 + 1152 * (1 + 2 * Cτ)) +
      2 * (64 * msCalibConst Cτ ^ 2 + Real.sqrt (32 * Cτ)) := by rfl
/-- Strict positivity of `unsplitCostConst Cτ` for `0 < Cτ`. -/
theorem unsplitCostConst_pos {Cτ : ℝ} (hCτ : 0 < Cτ) : 0 < unsplitCostConst Cτ := by
  rw [unsplitCostConst_def]; have := unsplitGateConst_pos hCτ.le; have := msCalibConst_pos Cτ
  positivity
private lemma setIntegral_le_sqrt_measureReal_mul_sqrt_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω}
    (hE : MeasurableSet E) {g : Ω → ℝ} (hg_int : Integrable g P)
    (hg2_int : Integrable (fun ω ↦ g ω ^ 2) P) :
    ∫ ω in E, g ω ∂P ≤ Real.sqrt (P.real E) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  rw [← integral_indicator hE]; set p : ℝ := P.real E; set M : ℝ := ∫ ω, g ω ^ 2 ∂P
  have hp_nn : 0 ≤ p := measureReal_nonneg
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · have hP0 : P E = 0 :=
      ((ENNReal.toReal_eq_zero_iff (P E)).mp hp0.symm).resolve_right (measure_ne_top P E)
    rw [integral_congr_ae ((ae_iff.mpr (by simpa)).mono fun _ hω ↦ Set.indicator_of_notMem hω g)]
    simp [← hp0]
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have h_ae : (fun ω ↦ E.indicator g ω) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      ((integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (g ω)) hg2_int).mp hM0.symm).mono
        fun ω hω ↦ by by_cases hmem : ω ∈ E <;> simp [hmem, sq_eq_zero_iff.mp hω]
    rw [integral_congr_ae h_ae, integral_zero]; simp [← hM0]
  let A : ℝ := Real.sqrt (M / p); have hA_pos : 0 < A := Real.sqrt_pos.mpr (div_pos hM_pos hp_pos)
  have hpt : ∀ ω, E.indicator g ω ≤ E.indicator (fun _ ↦ A / 2) ω + (1 / (2 * A)) * g ω ^ 2 :=
    fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω]
        have hdiv := div_le_div_of_nonneg_right (by linarith [sq_nonneg (A - g ω)] :
          2 * A * g ω ≤ A ^ 2 + g ω ^ 2) (by positivity : 0 ≤ 2 * A)
        rwa [show 2 * A * g ω / (2 * A) = g ω by field_simp [hA_pos.ne'], show (A ^ 2 + g ω ^ 2) /
          (2 * A) = A / 2 + 1 / (2 * A) * g ω ^ 2 by field_simp [hA_pos.ne']] at hdiv
      · simp only [Set.indicator_of_notMem hω, zero_add]; positivity
  have hmono : ∫ ω, E.indicator g ω ∂P ≤ p * (A / 2) + (1 / (2 * A)) * M :=
    (integral_mono (hg_int.indicator hE) (((integrable_const (A / 2)).indicator hE).add
      (hg2_int.const_mul _)) hpt).trans_eq (by
      simp only [Pi.add_apply]
      rw [integral_add ((integrable_const (A / 2)).indicator hE) (hg2_int.const_mul _)
        (f := E.indicator fun _ ↦ A / 2) (g := fun ω ↦ 1 / (2 * A) * g ω ^ 2),
        integral_indicator hE, setIntegral_const, smul_eq_mul, integral_const_mul])
  have hA_eq : p * (A / 2) + (1 / (2 * A)) * M = Real.sqrt p * Real.sqrt M := by
    dsimp only [A]; rw [Real.sqrt_div hM_nn p]
    have := Real.sqrt_pos.mpr hM_pos; have := Real.sqrt_pos.mpr hp_pos
    field_simp; nlinarith [Real.sq_sqrt hM_nn, Real.sq_sqrt hp_nn]
  simpa only [integral_indicator hE] using hmono.trans_eq hA_eq
private lemma indepFun_zero_succ {d m : ℕ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hindep : iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) P) :
    IndepFun (fun ω ↦ ω 0) (fun ω (k : Fin m) ↦ ω k.succ) P := by
  have hfin := hindep.indepFun_finset {0} (Finset.univ.image Fin.succ) (by simp)
    fun k ↦ measurable_pi_apply k
  exact hfin.comp (measurable_pi_apply ⟨0, Finset.mem_singleton_self 0⟩) (measurable_pi_iff.mpr
    fun k ↦ measurable_pi_apply ⟨k.succ, Finset.mem_image_of_mem Fin.succ (Finset.mem_univ k)⟩)
private lemma nonemptySourceCandidate_bias_norm_le {d m n₀ n_src : ℕ} {τ Cτ : ℝ}
    {h : Fin m → ℝ} {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ)
    {A : Finset (Fin m)} (hA : A.Nonempty) {B : ℝ} (hB : ∀ k ∈ A, h k ≤ B) :
    ‖(∫ ω, nonemptySourceCandidate A ω ∂P) - targetMean P‖ ≤ B := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hA_pos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hθ_sum : (A.card : ℝ)⁻¹ • ∑ _k ∈ A, targetMean P = targetMean P := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hA_pos.ne',
      one_smul]
  have hdiff : (∫ ω, nonemptySourceCandidate A ω ∂P) - targetMean P =
      (A.card : ℝ)⁻¹ • ∑ k ∈ A, ((∫ ω, ω k.succ ∂P) - targetMean P) := by
    rw [integral_nonemptySourceCandidate A (integrable_coord_of_mem_transferClass hP),
      nonemptySourceCandidate_def, show (A.card : ℝ)⁻¹ • ∑ k ∈ A, (∫ ω, ω k.succ ∂P) -
        targetMean P = (A.card : ℝ)⁻¹ • ∑ k ∈ A, (∫ ω, ω k.succ ∂P) -
        (A.card : ℝ)⁻¹ • ∑ _k ∈ A, targetMean P from by rw [hθ_sum],
      ← smul_sub, ← Finset.sum_sub_distrib]
  have hball := integral_mem_biasBall_of_mem_transferClass hP
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le)]
  refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ B) fun k hk ↦
      (by simpa [targetMean_def] using hball k :
        ‖(∫ ω, ω k.succ ∂P) - targetMean P‖ ≤ h k).trans (hB k hk))
      (by positivity))).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul]
private lemma nonemptySourceCandidate_mse_and_tail {d m n₀ n_src : ℕ} (hd : 1 ≤ d)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ)
    {h : Fin m → ℝ} {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ)
    {A : Finset (Fin m)} (hA : A.Nonempty) (hn₀_lt : (n₀ : ℝ) < (A.card : ℝ) * (n_src : ℝ)) :
    let θ₀ : EuclideanSpace ℝ (Fin d) := targetMean P
    let μ_A : EuclideanSpace ℝ (Fin d) := ∫ ω, nonemptySourceCandidate A ω ∂P
    let σ_A : ℝ := 6 * Real.sqrt (1 + 2 * Cτ) * τ / Real.sqrt (n₀ : ℝ)
    Integrable (fun ω ↦ ‖nonemptySourceCandidate A ω - θ₀‖ ^ 2) P ∧
      ∫ ω, ‖nonemptySourceCandidate A ω - θ₀‖ ^ 2 ∂P ≤ 2 * ‖μ_A - θ₀‖ ^ 2 +
        288 * (1 + 2 * Cτ) * (d : ℝ) * τ ^ 2 / ((A.card : ℝ) * (n_src : ℝ)) ∧
      (∀ t > 0, P.real {ω | t < ‖nonemptySourceCandidate A ω - μ_A‖} ≤
        (5 : ℝ) ^ d * Real.exp (-t ^ 2 / (8 * σ_A ^ 2))) := by
  intro θ₀ μ_A σ_A; have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hnsrc_pos : (0 : ℝ) < n_src := by exact_mod_cast hn_src
  have hA_pos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
  let N_A : ℝ := (A.card : ℝ) * (n_src : ℝ); have hNA_pos : 0 < N_A := mul_pos hA_pos hnsrc_pos
  let s : Finset (Fin (m + 1)) := A.image Fin.succ
  let w : Fin (m + 1) → ℝ := fun _ ↦ (A.card : ℝ)⁻¹
  let V : ℝ := 36 * (1 + 2 * Cτ) * τ ^ 2 / N_A; have hV_pos : 0 < V := by positivity
  have hV_eq : ∑ k ∈ s, (w k) ^ 2 * (36 * (1 + 2 * Cτ) * (τ / Real.sqrt (n_vec k)) ^ 2) = V := by
    dsimp only [s, w]; rw [Finset.sum_image (fun _ _ _ _ heq ↦ Fin.succ_injective _ heq)]
    have hterm : ∀ k ∈ A, ((A.card : ℝ)⁻¹) ^ 2 *
        (36 * (1 + 2 * Cτ) * (τ / Real.sqrt (n_vec k.succ)) ^ 2) =
        36 * (1 + 2 * Cτ) * τ ^ 2 / ((A.card : ℝ) ^ 2 * (n_src : ℝ)) := fun k _ ↦ by
      change ((A.card : ℝ)⁻¹) ^ 2 * (36 * (1 + 2 * Cτ) * (τ / Real.sqrt n_src) ^ 2) = _
      rw [div_pow, Real.sq_sqrt hnsrc_pos.le]; field_simp [hA_pos.ne', hnsrc_pos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    dsimp only [V, N_A]; field_simp [hA_pos.ne', hnsrc_pos.ne']
  obtain ⟨hZ_meas, hZ_dir⟩ := weighted_sum_directional_tail hCτ (iIndepFun_of_mem_transferClass hP)
    (fun k a ha ↦ hasCenteredSubgaussianTail_inner_of_mem_transferClass hP k (a := a) ha)
    s hV_pos hV_eq
  rw [show (fun ω ↦ ∑ k ∈ s, w k • (ω k - ∫ ω', ω' k ∂P)) =
      fun ω ↦ nonemptySourceCandidate A ω - μ_A from by
    ext ω; dsimp only [s, w, μ_A]
    rw [integral_nonemptySourceCandidate A (integrable_coord_of_mem_transferClass hP),
      nonemptySourceCandidate_def, nonemptySourceCandidate_def,
      Finset.sum_image (fun _ _ _ _ heq ↦ Fin.succ_injective _ heq),
      ← Finset.smul_sum, ← smul_sub, ← Finset.sum_sub_distrib]] at hZ_meas hZ_dir
  obtain ⟨hint_tot, hmse_tot⟩ := sq_norm_sub_mse_le_of_centered_dir hV_pos hZ_meas hZ_dir
  refine ⟨hint_tot, hmse_tot.trans_eq (by dsimp only [V, N_A]; ring), fun t ht ↦ ?_⟩
  have hσA_sq : σ_A ^ 2 = 36 * (1 + 2 * Cτ) * τ ^ 2 / (n₀ : ℝ) := by
    dsimp only [σ_A]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt hn₀_pos.le]; ring
  have hdir_tail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ r > 0,
      P.real {ω | r < ⟪a, nonemptySourceCandidate A ω - μ_A⟫_ℝ} ≤
        (1 : ℝ) * Real.exp (-r ^ 2 / (2 * σ_A ^ 2)) := fun a ha r hr ↦ by
    refine ((hZ_dir a ha).2 r hr).trans ?_
    rw [one_mul, one_mul, Real.exp_le_exp, Real.sq_sqrt hV_pos.le, neg_div, neg_div,
      neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
      (by rw [hσA_sq]; dsimp only [V, N_A]; gcongr)
  have hnorm := measureReal_norm_gt_le_euclideanSpace hd zero_lt_one hdir_tail (ε := 1 / 2)
    (by norm_num) (by norm_num) ht
  rwa [show (1 : ℝ) * (1 + 2 / (1 / 2 : ℝ)) ^ d = (5 : ℝ) ^ d by norm_num,
    show -(1 - 1 / 2 : ℝ) ^ 2 * t ^ 2 / (2 * σ_A ^ 2) = -t ^ 2 / (8 * σ_A ^ 2) by ring] at hnorm
private lemma unsplit_bad_prob_le {d m n₀ : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hn₀ : 1 ≤ n₀)
    {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {θ₀ μ_A : EuclideanSpace ℝ (Fin d)} {A_opt : Finset (Fin m)} (hA_ne : A_opt.Nonempty)
    (hω₀_tail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
      P.real {ω | t < ⟪a, ω 0 - θ₀⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * (τ / Real.sqrt n₀) ^ 2)))
    (hA_tail : ∀ t > 0, P.real {ω | t < ‖nonemptySourceCandidate A_opt ω - μ_A‖} ≤
      (5 : ℝ) ^ d * Real.exp (-t ^ 2 / (8 * (6 * Real.sqrt (1 + 2 * Cτ) * τ / Real.sqrt n₀) ^ 2)))
    (hbias_A_R₀ : ‖μ_A - θ₀‖ ≤ unsplitGateConst Cτ * τ * Real.sqrt ((d : ℝ) / (n₀ : ℝ)) / 4) :
    P.real {ω | unsplitGateConst Cτ * τ * Real.sqrt ((d : ℝ) / (n₀ : ℝ)) <
      ‖unsplitModelSelectionPick hm ω - ω 0‖} ≤ Real.exp (-2 * (d : ℝ)) := by
  let R₀ : ℝ := unsplitGateConst Cτ * τ * Real.sqrt ((d : ℝ) / (n₀ : ℝ))
  let L : ℝ := Real.log (max Cτ 1); have hL_nn : 0 ≤ L := Real.log_nonneg (le_max_right Cτ 1)
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hR₀_pos : 0 < R₀ := by have := unsplitGateConst_pos hCτ.le; positivity
  have hR₀_sq : R₀ ^ 2 = unsplitGateConst Cτ ^ 2 * ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) := by
    dsimp only [R₀]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hbad_sub : {ω | R₀ < ‖unsplitModelSelectionPick hm ω - ω 0‖} ⊆
      {ω | (3 / 8 : ℝ) * R₀ < ‖ω 0 - θ₀‖} ∪
        {ω | (3 / 8 : ℝ) * R₀ < ‖nonemptySourceCandidate A_opt ω - μ_A‖} := fun ω hω ↦ by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have htri : ‖nonemptySourceCandidate A_opt ω - ω 0‖ ≤
        ‖nonemptySourceCandidate A_opt ω - μ_A‖ + ‖μ_A - θ₀‖ + ‖ω 0 - θ₀‖ := by
      rw [show nonemptySourceCandidate A_opt ω - ω 0 =
        (nonemptySourceCandidate A_opt ω - μ_A) + (μ_A - θ₀) - (ω 0 - θ₀) by abel]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    exact (Set.mem_ofPred_eq.mp hω).not_ge
      ((unsplitModelSelectionPick_norm_sub_le hm ω hA_ne).trans (htri.trans (by linarith)))
  have hC_un : unsplitGateConst Cτ ^ 2 = 64 ^ 2 * (1 + 2 * Cτ) * (3 + L) := by
    rw [unsplitGateConst_def, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith)]
  have htail_half : ∀ a b : ℝ, a + 2 * (d : ℝ) - b * (d : ℝ) ≤ -(d : ℝ) - 2 * (d : ℝ) →
      Real.exp a * (5 : ℝ) ^ d * Real.exp (-b * (d : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (-2 * (d : ℝ)) :=
    fun a b hab ↦ by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (five_pow_le_exp_two_mul d)
        (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
      rw [show Real.exp a * Real.exp (2 * (d : ℝ)) * Real.exp (-b * (d : ℝ)) =
          Real.exp (a + 2 * (d : ℝ) - b * (d : ℝ)) from by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; congr 2; ring]
      refine (Real.exp_le_exp.mpr hab).trans ?_
      rw [show Real.exp (-(d : ℝ) - 2 * (d : ℝ)) = Real.exp (-(d : ℝ)) * Real.exp (-2 * (d : ℝ))
        from by rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring]
      exact mul_le_mul_of_nonneg_right (exp_neg_nat_le_half hd) (Real.exp_pos _).le
  have ht_pos : 0 < (3 / 8 : ℝ) * R₀ := by positivity
  have hp1 : P.real {ω | (3 / 8 : ℝ) * R₀ < ‖ω 0 - θ₀‖} ≤
      (1 / 2 : ℝ) * Real.exp (-2 * (d : ℝ)) := by
    have hnorm1 := measureReal_norm_gt_le_euclideanSpace hd hCτ hω₀_tail (ε := 1 / 2)
      (by norm_num) (by norm_num) ht_pos
    have hexp1 : -(1 - 1 / 2 : ℝ) ^ 2 * ((3 / 8 : ℝ) * R₀) ^ 2 / (2 * (τ / Real.sqrt n₀) ^ 2) =
        -(72 * (1 + 2 * Cτ) * (3 + L)) * (d : ℝ) := by
      rw [mul_pow, hR₀_sq, hC_un, div_pow τ _, Real.sq_sqrt hn₀_pos.le]
      field_simp [hτ.ne', hn₀_pos.ne']; ring
    rw [show (1 + 2 / (1 / 2 : ℝ)) ^ d = (5 : ℝ) ^ d by norm_num, hexp1] at hnorm1
    have hC_exp : Cτ ≤ Real.exp L :=
      (le_max_left Cτ 1).trans_eq (Real.exp_log (by linarith [le_max_right Cτ 1])).symm
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    refine (hnorm1.trans (by gcongr)).trans (htail_half L (72 * (1 + 2 * Cτ) * (3 + L)) (by
      nlinarith [mul_nonneg hL_nn (by linarith : 0 ≤ (d : ℝ) - 1),
        mul_nonneg hCτ.le (by positivity : 0 ≤ (3 + L) * (d : ℝ))]))
  have hp2 : P.real {ω | (3 / 8 : ℝ) * R₀ < ‖nonemptySourceCandidate A_opt ω - μ_A‖} ≤
      (1 / 2 : ℝ) * Real.exp (-2 * (d : ℝ)) := by
    have hexp2 : -((3 / 8 : ℝ) * R₀) ^ 2 /
        (8 * (6 * Real.sqrt (1 + 2 * Cτ) * τ / Real.sqrt n₀) ^ 2) =
        -(2 * (3 + L)) * (d : ℝ) := by
      rw [mul_pow, hR₀_sq, hC_un, div_pow _ (Real.sqrt n₀), mul_pow, mul_pow,
        Real.sq_sqrt (by linarith), Real.sq_sqrt hn₀_pos.le]
      field_simp [hτ.ne', hn₀_pos.ne', (show (0 : ℝ) < 1 + 2 * Cτ by linarith).ne']; ring
    have h2 := hA_tail ((3 / 8 : ℝ) * R₀) ht_pos
    rw [hexp2] at h2
    refine (h2.trans_eq (by rw [Real.exp_zero, one_mul])).trans
      (htail_half 0 (2 * (3 + L)) (by nlinarith [mul_nonneg hL_nn (by positivity : 0 ≤ (d : ℝ))]))
  exact ((measureReal_mono hbad_sub (measure_ne_top P _)).trans
    (measureReal_union_le _ _)).trans (by linarith)
/-- MSE upper bound for `unsplitModelSelectionEstimator` against
`P ∈ transferClass d m h n_vec τ Cτ` with `h ∈ unitCubeBiasClass m`. -/
theorem unsplitModelSelectionEstimator_transferRiskReal_le {d m n₀ n_src : ℕ} (hd : 1 ≤ d)
    (hm : 1 ≤ m) (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ)
    {h : Fin m → ℝ} (_hh : h ∈ unitCubeBiasClass m)
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    Integrable (fun ω ↦
      ‖unsplitModelSelectionEstimator d m n₀ τ Cτ ω - targetMean P‖ ^ 2) P ∧
      transferRiskReal (unsplitModelSelectionEstimator d m n₀ τ Cτ) (targetMean P) P ≤
        (4 * unsplitGateConst Cτ ^ 2 + 16 * Cτ + 4 + 1152 * (1 + 2 * Cτ)) *
            oracleRate d m h n_vec τ +
          (64 * msCalibConst Cτ ^ 2 + Real.sqrt (32 * Cτ)) *
            (τ ^ 2 * min (m : ℝ) (d : ℝ) / (n₀ : ℝ)) := by
  intro n_vec; have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  let est := unsplitModelSelectionEstimator d m n₀ τ Cτ
  let θ₀ : EuclideanSpace ℝ (Fin d) := targetMean P
  let R₀ : ℝ := unsplitGateConst Cτ * τ * Real.sqrt ((d : ℝ) / (n₀ : ℝ))
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hnsrc_pos : (0 : ℝ) < n_src := by exact_mod_cast hn_src
  have hR₀_sq : R₀ ^ 2 = unsplitGateConst Cτ ^ 2 * ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) := by
    dsimp only [R₀]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hω₀_int2 : Integrable (fun ω ↦ ‖ω 0 - θ₀‖ ^ 2) P :=
    integrable_norm_sub_sq_of_mem_transferClass hP 0
  have hω₀_mse : ∫ ω, ‖ω 0 - θ₀‖ ^ 2 ∂P ≤ 4 * Cτ * (d : ℝ) * τ ^ 2 / (n₀ : ℝ) :=
    integral_norm_sub_sq_le_of_mem_transferClass hP 0
  have hpt_dom : ∀ ω, ‖est ω - θ₀‖ ^ 2 ≤ 2 * R₀ ^ 2 + 2 * ‖ω 0 - θ₀‖ ^ 2 := fun ω ↦ by
    dsimp only [est]; rw [unsplitModelSelectionEstimator_apply_of_one_le hm τ Cτ ω]
    split_ifs with hgate
    · have htri : ‖unsplitModelSelectionPick hm ω - θ₀‖ ≤ R₀ + ‖ω 0 - θ₀‖ := by
        simpa only [sub_add_sub_cancel] using
          (norm_add_le (unsplitModelSelectionPick hm ω - ω 0) (ω 0 - θ₀)).trans (by gcongr)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (R₀ - ‖ω 0 - θ₀‖)]
    · nlinarith [sq_nonneg R₀, sq_nonneg ‖ω 0 - θ₀‖]
  have hint_est : Integrable (fun ω ↦ ‖est ω - θ₀‖ ^ 2) P :=
    ((integrable_const (2 * R₀ ^ 2)).add (hω₀_int2.const_mul 2)).mono'
      ((((measurable_unsplitModelSelectionEstimator d m n₀ τ Cτ).sub
        measurable_const).norm.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_dom ω)
  refine ⟨hint_est, ?_⟩; rw [transferRiskReal_def]
  have hR_nn : 0 ≤ oracleRate d m h n_vec τ := oracleRate_nonneg d m h n_vec τ
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpen_nn : 0 ≤ (64 * msCalibConst Cτ ^ 2 + Real.sqrt (32 * Cτ)) *
      (τ ^ 2 * min (m : ℝ) (d : ℝ) / (n₀ : ℝ)) := by
    have := msCalibConst_pos Cτ; have := le_min hm_nn (Nat.cast_nonneg d); positivity
  by_cases hcase : (d : ℝ) * τ ^ 2 / (2 * (n₀ : ℝ)) ≤ oracleRate d m h n_vec τ
  · have hbound : ∫ ω, ‖est ω - θ₀‖ ^ 2 ∂P ≤
        (4 * unsplitGateConst Cτ ^ 2 + 16 * Cτ) * oracleRate d m h n_vec τ := by
      refine (integral_mono hint_est ((integrable_const _).add (hω₀_int2.const_mul 2))
        hpt_dom).trans ?_
      simp only [Pi.add_apply]; rw [integral_add (integrable_const _) (hω₀_int2.const_mul 2),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_left hR₀_sq.le zero_le_two)
        (mul_le_mul_of_nonneg_left hω₀_mse zero_le_two)).trans ?_
      rw [show 2 * (unsplitGateConst Cτ ^ 2 * ((d : ℝ) * τ ^ 2 / (n₀ : ℝ))) +
          2 * (4 * Cτ * (d : ℝ) * τ ^ 2 / (n₀ : ℝ)) =
        (4 * unsplitGateConst Cτ ^ 2 + 16 * Cτ) * ((d : ℝ) * τ ^ 2 / (2 * (n₀ : ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left hcase (by have := unsplitGateConst_pos hCτ.le; positivity)
    exact hbound.trans (by nlinarith [hR_nn, hpen_nn])
  · push Not at hcase; obtain ⟨A_opt, B_opt, hB_nn, hB_le, hR_eq⟩ :=
      oracleRate_exists_source_subset (d := d) (n₀ := n₀) (n_src := n_src) h τ
    have hdτ_pos : 0 < (d : ℝ) * τ ^ 2 := by
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    have hn₀_lt : (n₀ : ℝ) < (A_opt.card : ℝ) * (n_src : ℝ) := by
      have hden_lt : (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (A_opt.card : ℝ) * (n_src : ℝ)) <
          (d : ℝ) * τ ^ 2 / (2 * (n₀ : ℝ)) :=
        lt_of_le_of_lt (by rw [hR_eq]; linarith [sq_nonneg B_opt]) hcase
      linarith [(div_lt_div_iff_of_pos_left hdτ_pos (by positivity) (by positivity)).mp hden_lt]
    have hA_ne : A_opt.Nonempty := by
      by_contra hA_emp; rw [Finset.not_nonempty_iff_eq_empty] at hA_emp
      simp only [hA_emp, Finset.card_empty, Nat.cast_zero, zero_mul] at hn₀_lt; linarith
    have hvar_A : (d : ℝ) * τ ^ 2 / ((A_opt.card : ℝ) * (n_src : ℝ)) ≤
        2 * oracleRate d m h n_vec τ :=
      (show (d : ℝ) * τ ^ 2 / ((A_opt.card : ℝ) * (n_src : ℝ)) ≤ 2 * ((d : ℝ) * τ ^ 2 /
          ((n₀ : ℝ) + (A_opt.card : ℝ) * (n_src : ℝ))) by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hn₀_lt]).trans (by rw [hR_eq]; linarith [sq_nonneg B_opt])
    let μ_A : EuclideanSpace ℝ (Fin d) := ∫ ω, nonemptySourceCandidate A_opt ω ∂P
    have hbias_sq_le : ‖μ_A - θ₀‖ ^ 2 ≤ oracleRate d m h n_vec τ :=
      (pow_le_pow_left₀ (norm_nonneg _)
        (nonemptySourceCandidate_bias_norm_le hP hA_ne hB_le) 2).trans (by
          rw [hR_eq]; linarith [show (0 : ℝ) ≤ (d : ℝ) * τ ^ 2 /
            ((n₀ : ℝ) + (A_opt.card : ℝ) * (n_src : ℝ)) by positivity])
    have hbias_A_R₀ : ‖μ_A - θ₀‖ ≤ R₀ / 4 := by
      have hC64 := sixtyFour_le_unsplitGateConst hCτ.le
      refine le_of_sq_le_sq (hbias_sq_le.trans (hcase.le.trans ?_)) (by positivity)
      rw [div_pow, hR₀_sq, show (d : ℝ) * τ ^ 2 / (2 * (n₀ : ℝ)) =
          (1 / 2 : ℝ) * ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) by ring,
        show unsplitGateConst Cτ ^ 2 * ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) / 4 ^ 2 =
          (unsplitGateConst Cτ ^ 2 / 16) * ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    obtain ⟨hA_int, hA_mse, hA_tail⟩ :=
      nonemptySourceCandidate_mse_and_tail hd hn₀ hn_src hτ hCτ hP hA_ne hn₀_lt
    have hω₀_tail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t > 0,
        P.real {ω | t < ⟪a, ω 0 - θ₀⟫_ℝ} ≤ Cτ * Real.exp (-t ^ 2 / (2 * (τ / Real.sqrt n₀) ^ 2)) :=
      fun a ha t ht ↦
        (hasCenteredSubgaussianTail_inner_of_mem_transferClass hP 0 ha).measureReal_gt_le ht
    let bad : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
      {ω | R₀ < ‖unsplitModelSelectionPick hm ω - ω 0‖}
    have hbad_meas : MeasurableSet bad := measurableSet_lt measurable_const
      (((measurable_unsplitModelSelectionPick hm).sub (measurable_pi_apply 0)).norm)
    have hbad_prob := unsplit_bad_prob_le hd hm hn₀ hτ hCτ hA_ne hω₀_tail hA_tail hbias_A_R₀
    let M : ℕ := Fintype.card {S : Finset (Fin m) // S.Nonempty}
    have hM_pos : 1 ≤ M := @Fintype.card_pos _ _ ⟨⟨Finset.univ, ⟨⟨0, hm⟩, Finset.mem_univ _⟩⟩⟩
    let e := Fintype.equivFin {S : Finset (Fin m) // S.Nonempty}
    let β : (Fin m → EuclideanSpace ℝ (Fin d)) → Fin M → EuclideanSpace ℝ (Fin d) :=
      fun y j ↦ ((e.symm j).1.card : ℝ)⁻¹ • ∑ k ∈ (e.symm j).1, y k
    have hβ_meas : Measurable β := measurable_pi_iff.mpr fun j ↦
      Continuous.measurable (by dsimp only [β]; fun_prop)
    have hY_int : Integrable (fun ω ↦ ‖β (fun k ↦ ω k.succ) (e ⟨A_opt, hA_ne⟩) - θ₀‖ ^ 2) P := by
      simpa only [β, e.symm_apply_apply, ← nonemptySourceCandidate_def] using hA_int
    have hY_le : ∫ ω, ‖β (fun k ↦ ω k.succ) (e ⟨A_opt, hA_ne⟩) - θ₀‖ ^ 2 ∂P ≤
        2 * oracleRate d m h n_vec τ +
          288 * (1 + 2 * Cτ) * (d : ℝ) * τ ^ 2 / ((A_opt.card : ℝ) * (n_src : ℝ)) := by
      have hA_mse' : ∫ ω, ‖β (fun k ↦ ω k.succ) (e ⟨A_opt, hA_ne⟩) - θ₀‖ ^ 2 ∂P ≤
          2 * ‖μ_A - θ₀‖ ^ 2 +
            288 * (1 + 2 * Cτ) * (d : ℝ) * τ ^ 2 / ((A_opt.card : ℝ) * (n_src : ℝ)) := by
        simpa only [β, e.symm_apply_apply, ← nonemptySourceCandidate_def] using hA_mse
      linarith [hA_mse', hbias_sq_le]
    obtain ⟨hint_pick, hmse_pick⟩ := modelSelectionPick_fubini_mse_le hd hM_pos
      (measurable_pi_apply 0).aemeasurable
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.succ).aemeasurable
      (indepFun_zero_succ (iIndepFun_of_mem_transferClass hP)) hβ_meas
      hCτ (div_pos hτ (Real.sqrt_pos.mpr hn₀_pos)) hω₀_tail (by positivity) hY_int hY_le
    simp_rw [show ∀ ω, modelSelectionPick hM_pos (β (fun k ↦ ω k.succ)) (ω 0) =
      unsplitModelSelectionPick hm ω from fun _ ↦ rfl] at hint_pick hmse_pick
    have hlogM_le : Real.log M ≤ (m : ℝ) := (Real.log_le_log (by exact_mod_cast hM_pos)
      (show (M : ℝ) ≤ (2 ^ m : ℕ) by
        exact_mod_cast (Fintype.card_le_of_injective
          (fun S : {S : Finset (Fin m) // S.Nonempty} ↦ S.1) Subtype.coe_injective).trans_eq
          (by rw [Fintype.card_finset, Fintype.card_fin]))).trans
      (by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          exact mul_le_of_le_one_right hm_nn log_two_le_one)
    have hmin_ge1 : (1 : ℝ) ≤ min (m : ℝ) (d : ℝ) :=
      le_min (by exact_mod_cast hm) (by exact_mod_cast hd)
    have hcompl_bound : ∫ ω in badᶜ, ‖est ω - θ₀‖ ^ 2 ∂P ≤
        (4 + 1152 * (1 + 2 * Cτ)) * oracleRate d m h n_vec τ +
          (64 * msCalibConst Cτ ^ 2) * (τ ^ 2 * min (m : ℝ) (d : ℝ) / (n₀ : ℝ)) := by
      have hcongr_compl : ∀ ω ∈ badᶜ,
          ‖est ω - θ₀‖ ^ 2 = ‖unsplitModelSelectionPick hm ω - θ₀‖ ^ 2 := fun ω hω ↦ by
        have hle : ‖unsplitModelSelectionPick hm ω - ω 0‖ ≤ R₀ := by simpa [bad] using hω
        simp only [est, unsplitModelSelectionEstimator_apply_of_one_le hm τ Cτ ω]
        split_ifs with hif
        · rfl
        · exact absurd hle hif
      rw [setIntegral_congr_fun hbad_meas.compl hcongr_compl]
      refine (setIntegral_le_integral hint_pick (ae_of_all _ fun _ ↦ sq_nonneg _)).trans
        (hmse_pick.trans (add_le_add ?_ ?_))
      · rw [mul_add]
        have h1b : 2 * (288 * (1 + 2 * Cτ) * (d : ℝ) * τ ^ 2 / ((A_opt.card : ℝ) * (n_src : ℝ))) ≤
            1152 * (1 + 2 * Cτ) * oracleRate d m h n_vec τ := by
          rw [show 2 * (288 * (1 + 2 * Cτ) * (d : ℝ) * τ ^ 2 / ((A_opt.card : ℝ) * (n_src : ℝ))) =
            576 * (1 + 2 * Cτ) * ((d : ℝ) * τ ^ 2 / ((A_opt.card : ℝ) * (n_src : ℝ))) by ring]
          exact (mul_le_mul_of_nonneg_left hvar_A (by positivity)).trans_eq (by ring)
        linarith [hbias_sq_le]
      · rw [div_pow, Real.sq_sqrt hn₀_pos.le]
        exact (mul_le_mul_of_nonneg_left (by linarith [min_le_min_right (d : ℝ) hlogM_le] :
          min (Real.log M) (d : ℝ) + 1 ≤ 2 * min (m : ℝ) (d : ℝ)) (by positivity)).trans_eq
          (by ring)
    have hbad_bound : ∫ ω in bad, ‖est ω - θ₀‖ ^ 2 ∂P ≤
        Real.sqrt (32 * Cτ) * (τ ^ 2 * min (m : ℝ) (d : ℝ) / (n₀ : ℝ)) := by
      have hcongr_bad : ∀ ω ∈ bad, ‖est ω - θ₀‖ ^ 2 = ‖ω 0 - θ₀‖ ^ 2 := fun ω hω ↦ by
        have hlt : R₀ < ‖unsplitModelSelectionPick hm ω - ω 0‖ := hω
        simp only [est, unsplitModelSelectionEstimator_apply_of_one_le hm τ Cτ ω]
        split_ifs with hif
        · exact absurd hif hlt.not_ge
        · rfl
      rw [setIntegral_congr_fun hbad_meas hcongr_bad]
      have hsqrt_p : Real.sqrt (P.real bad) ≤ Real.exp (-(d : ℝ)) :=
        (Real.sqrt_le_sqrt hbad_prob).trans_eq (by
          rw [show -2 * (d : ℝ) = ((2 : ℕ) : ℝ) * (-(d : ℝ)) by ring, Real.exp_nat_mul,
            Real.sqrt_sq (Real.exp_pos _).le])
      have hsqrt_m4 : Real.sqrt (∫ ω, (‖ω 0 - θ₀‖ ^ 2) ^ 2 ∂P) ≤
          Real.sqrt (32 * Cτ) * ((d : ℝ) * (τ ^ 2 / (n₀ : ℝ))) :=
        (Real.sqrt_le_sqrt (by simpa only [← targetMean_def, Fin.cases_zero,
          show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] using
            integral_norm_sub_pow_four_le_of_mem_transferClass hP 0)).trans_eq (by
          rw [show 32 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n₀ : ℝ)) ^ 2 =
              32 * Cτ * ((d : ℝ) * (τ ^ 2 / (n₀ : ℝ))) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
      have hd_le_exp : Real.exp (-(d : ℝ)) * (d : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (d : ℝ)] :
          (d : ℝ) ≤ Real.exp (d : ℝ)) (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
      refine ((setIntegral_le_sqrt_measureReal_mul_sqrt_integral_sq hbad_meas hω₀_int2 (by
        simpa only [← targetMean_def, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring]
          using integrable_norm_sub_pow_four_of_mem_transferClass hP 0)).trans
        (mul_le_mul hsqrt_p hsqrt_m4 (Real.sqrt_nonneg _) (Real.exp_pos _).le)).trans ?_
      rw [show Real.exp (-(d : ℝ)) * (Real.sqrt (32 * Cτ) * ((d : ℝ) * (τ ^ 2 / (n₀ : ℝ)))) =
        Real.sqrt (32 * Cτ) * (τ ^ 2 / (n₀ : ℝ)) * (Real.exp (-(d : ℝ)) * (d : ℝ)) by ring]
      exact (mul_le_mul_of_nonneg_left hd_le_exp (by positivity)).trans (by
        rw [mul_one, show τ ^ 2 * min (m : ℝ) (d : ℝ) / (n₀ : ℝ) =
          (τ ^ 2 / (n₀ : ℝ)) * min (m : ℝ) (d : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hmin_ge1)
          (by positivity))
    rw [← integral_add_compl hbad_meas hint_est]
    have : 0 ≤ (4 * unsplitGateConst Cτ ^ 2 + 16 * Cτ) * oracleRate d m h n_vec τ := by
      have := unsplitGateConst_pos hCτ.le; positivity
    linarith [hcompl_bound, hbad_bound]
/-- **Unsplit adaptation cost upper bound**:
`unsplitModelSelectionEstimator d m n₀ τ Cτ` achieves the adaptation cost bound on `[0, 1]^m`. -/
theorem unsplitModelSelectionEstimator_adaptationCost_le {d m n₀ n_src : ℕ} (hd : 1 ≤ d)
    (hm : 1 ≤ m) (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    adaptationCost d m (unitCubeBiasClass m) n_vec τ Cτ
        (unsplitModelSelectionEstimator d m n₀ τ Cτ) ≤
      ENNReal.ofReal (unsplitCostConst Cτ *
        max ((min 1 ((m : ℝ) / (d : ℝ))) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))) 1) := by
  intro n_vec; refine adaptationCost_le fun h hh ↦ ?_
  let maxT : ℝ := max ((min 1 ((m : ℝ) / (d : ℝ))) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))) 1
  have hr_pos : 0 < oracleRate d m h n_vec τ :=
    oracleRate_pos hd h (Fin.cases hn₀ (fun _ ↦ hn_src)) hτ
  refine (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hr_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (unsplitCostConst_pos hCτ).le (by positivity))]
  refine iSup_le fun P ↦ ?_; obtain ⟨hint, hmse⟩ :=
    unsplitModelSelectionEstimator_transferRiskReal_le hd hm hn₀ hn_src hτ hCτ hh P.2
  rw [transferSqRisk_eq_ofReal_transferRiskReal hint]; refine ENNReal.ofReal_le_ofReal ?_
  have hpen : τ ^ 2 * min (m : ℝ) (d : ℝ) / (n₀ : ℝ) ≤ 2 * maxT * oracleRate d m h n_vec τ := by
    simpa only [maxT, mul_div_assoc] using
      (div_le_iff₀ hr_pos).mp (validation_penalty_ratio_le (h := h) hd hn₀ hn_src hτ)
  refine hmse.trans ((add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr_pos.le
    (show 1 ≤ maxT from le_max_right _ _)) (by have := unsplitGateConst_pos hCτ.le; positivity))
    (mul_le_mul_of_nonneg_left hpen (by have := msCalibConst_pos Cτ; positivity))).trans_eq ?_)
  rw [unsplitCostConst_def]; ring
/-- **Intrinsic cost upper bound on `[0, 1]^m`**:
`intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ ↦ n_src)) τ Cτ` bound. -/
theorem intrinsicCost_unitCubeBiasClass_le {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ ≤
      ENNReal.ofReal (unsplitCostConst Cτ *
        max ((min 1 ((m : ℝ) / (d : ℝ))) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))) 1) :=
  (intrinsicCost_le (measurable_unsplitModelSelectionEstimator d m n₀ τ Cτ)).trans
    (unsplitModelSelectionEstimator_adaptationCost_le hd hm hn₀ hn_src hτ hCτ)
end UnsplitModelSelection
end Papers.arxiv_2605_09471
end
