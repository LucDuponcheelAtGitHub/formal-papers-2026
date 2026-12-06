module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauri Kale, Rahul Vishwakarma, Holly
   Diamond, Ava Hedayatipour, Amin Rezaei, "Horizon-Constrained Rashomon Sets for Chaotic
   Forecasting", arXiv:2605.05218 (v1), https://arxiv.org/abs/2605.05218, DOI:
   https://doi.org/10.1063/5.0325059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Problem Formulation and Horizon-Constrained Rashomon Sets

Formalization of the problem formulation, horizon-constrained Rashomon sets, $L^2$ quadratic
excess decomposition, and decision-theoretic utility context for chaotic time-series forecasting.

## Main declarations

- `Papers.arxiv_2605_05218.windowForecast`, `Papers.arxiv_2605_05218.mseLoss`,
  `Papers.arxiv_2605_05218.horizonMseLoss`: windowed multistep forecast evaluation and
  mean-squared error losses across forecast horizons.
- `Papers.arxiv_2605_05218.optimalLoss`, `Papers.arxiv_2605_05218.rashomonSet`,
  `Papers.arxiv_2605_05218.rashomonFinset`, `Papers.arxiv_2605_05218.jointRashomonSet`,
  `Papers.arxiv_2605_05218.jointRashomonFinset`: optimal achievable loss, single-horizon
  and joint multi-horizon Rashomon sets (both set-valued and finite-hypothesis-class versions),
  together with membership, coercion, monotonicity, and nonemptiness API.
- `Papers.arxiv_2605_05218.mseLoss_sub_eq_of_ae_eq`,
  `Papers.arxiv_2605_05218.mseLoss_sub_eq_of_orthogonal`: $L^2$ quadratic excess identities
  for exact and orthogonal reference predictors.
- `Papers.arxiv_2605_05218.expectedUtility`,
  `Papers.arxiv_2605_05218.IsPredictedOptimalAction`,
  `Papers.arxiv_2605_05218.realizedUtility`,
  `Papers.arxiv_2605_05218.exists_equal_mse_distinct_optimal_action`: expected and realized
  decision utilities, optimal action characterization, and an explicit asymmetric-utility witness
  showing that equal-MSE predictors can induce distinct optimal actions with strictly different
  realized utilities.

## Source correspondence

From Section 3 ("Problem Formulation") of `main.tex`
(`arXiv:2605.05218v1`):

- Equations `(1)`–`(2)` (windowed forecasting and horizon MSE loss): `windowForecast`,
  `mseLoss`, `horizonMseLoss`.
- Definition 1, equation `(3)` (horizon-constrained Rashomon sets): `optimalLoss`,
  `rashomonSet`, `rashomonFinset`, `jointRashomonSet`, `jointRashomonFinset`.
- Subsection "Decision Context", equation `(4)`: `expectedUtility`,
  `IsPredictedOptimalAction`, `realizedUtility`, `exists_equal_mse_distinct_optimal_action`.
-/

public section

namespace Papers.arxiv_2605_05218

open MeasureTheory
open scoped InnerProductSpace

/-! ### Windowed Forecasting and Mean Squared Error Loss -/

/-- Windowed multistep forecast produced by a model taking a length-`w` observation window and a
lead-time horizon `k`. -/
@[nolint defsWithUnderscore]
def windowForecast {E Ω : Type*} {w : ℕ} (model : (Fin w → E) → ℕ → E)
    (hist : Ω → Fin w → E) (k : ℕ) (ω : Ω) : E :=
  model (hist ω) k

theorem windowForecast_def {E Ω : Type*} {w : ℕ} (model : (Fin w → E) → ℕ → E)
    (hist : Ω → Fin w → E) :
    windowForecast model hist = fun k ω ↦ model (hist ω) k := by
  rfl

@[simp, grind =]
theorem windowForecast_apply {E Ω : Type*} {w : ℕ} (model : (Fin w → E) → ℕ → E)
    (hist : Ω → Fin w → E) (k : ℕ) (ω : Ω) :
    windowForecast model hist k ω = model (hist ω) k := by
  rfl

/-- Mean squared error loss $\int_\Omega \|X(\omega) - \hat{X}(\omega)\|^2 \, d\mu(\omega)$
under a measure `μ`. -/
@[nolint defsWithUnderscore]
noncomputable def mseLoss {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X Xhat : Ω → E) : ℝ :=
  ∫ ω, ‖X ω - Xhat ω‖ ^ 2 ∂μ

theorem mseLoss_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X Xhat : Ω → E) :
    mseLoss μ X Xhat = ∫ ω, ‖X ω - Xhat ω‖ ^ 2 ∂μ := by
  rfl

theorem mseLoss_nonneg {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X Xhat : Ω → E) :
    0 ≤ mseLoss μ X Xhat :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp]
theorem mseLoss_self {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) :
    mseLoss μ X X = 0 := by
  simp [mseLoss]

theorem mseLoss_symm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X Xhat : Ω → E) :
    mseLoss μ X Xhat = mseLoss μ Xhat X := by
  simp only [mseLoss, norm_sub_rev]

theorem mseLoss_congr_ae {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {X₁ X₂ Y₁ Y₂ : Ω → E} (hX : X₁ =ᵐ[μ] X₂) (hY : Y₁ =ᵐ[μ] Y₂) :
    mseLoss μ X₁ Y₁ = mseLoss μ X₂ Y₂ := by
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hω₁ hω₂
  rw [hω₁, hω₂]

/-- Horizon-`k` mean squared error loss $L_k(h) = \mathbb{E}[\|X_k - \hat{X}_k^h\|^2]$ for a
model `h` in hypothesis space `H`. -/
@[nolint defsWithUnderscore]
noncomputable def horizonMseLoss {H Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : ℕ → Ω → E) (Xhat : H → ℕ → Ω → E) (k : ℕ) (h : H) : ℝ :=
  mseLoss μ (X k) (Xhat h k)

theorem horizonMseLoss_def {H Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : ℕ → Ω → E) (Xhat : H → ℕ → Ω → E) (k : ℕ) (h : H) :
    horizonMseLoss μ X Xhat k h = mseLoss μ (X k) (Xhat h k) := by
  rfl

theorem horizonMseLoss_nonneg {H Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : ℕ → Ω → E) (Xhat : H → ℕ → Ω → E) (k : ℕ) (h : H) :
    0 ≤ horizonMseLoss μ X Xhat k h :=
  mseLoss_nonneg μ (X k) (Xhat h k)

/-! ### Horizon-Constrained Rashomon Sets -/

/-- Optimal achievable loss $\inf_{h \in S} L(h)$ over a hypothesis set `S`. -/
@[nolint defsWithUnderscore]
noncomputable def optimalLoss {H : Type*} (L : H → ℝ) (S : Set H) : ℝ :=
  sInf (L '' S)

theorem optimalLoss_def {H : Type*} (L : H → ℝ) (S : Set H) :
    optimalLoss L S = sInf (L '' S) := by
  rfl

/-- Single-horizon Rashomon set $\{h \in S : L(h) \le L^* + \varepsilon\}$ with tolerance
`eps`. -/
@[nolint defsWithUnderscore]
def rashomonSet {H : Type*} (L : H → ℝ) (S : Set H) (eps : ℝ) : Set H :=
  {h ∈ S | L h ≤ optimalLoss L S + eps}

theorem rashomonSet_def {H : Type*} (L : H → ℝ) (S : Set H) (eps : ℝ) :
    rashomonSet L S eps = {h ∈ S | L h ≤ optimalLoss L S + eps} := by
  rfl

/-- Finset version of the single-horizon Rashomon set over a finite hypothesis pool `S`. -/
@[nolint defsWithUnderscore]
noncomputable def rashomonFinset {H : Type*} (L : H → ℝ) (S : Finset H) (eps : ℝ) : Finset H := by
  classical
  exact S.filter fun h ↦ L h ≤ optimalLoss L (S : Set H) + eps

theorem rashomonFinset_def {H : Type*} (L : H → ℝ) (S : Finset H) (eps : ℝ)
    [DecidablePred fun h ↦ L h ≤ optimalLoss L (S : Set H) + eps] :
    rashomonFinset L S eps = S.filter fun h ↦ L h ≤ optimalLoss L (S : Set H) + eps := by
  classical
  ext h
  simp [rashomonFinset]

/-- Joint multi-horizon Rashomon set $\bigcap_{k=1}^K \mathcal{R}_{\varepsilon_k}^{(k)}$ over
a hypothesis set `S`. -/
@[nolint defsWithUnderscore]
def jointRashomonSet {H : Type*} (L : ℕ → H → ℝ) (S : Set H) (eps : ℕ → ℝ) (K : ℕ) : Set H :=
  ⋂ k ∈ Finset.Icc 1 K, rashomonSet (L k) S (eps k)

theorem jointRashomonSet_def {H : Type*} (L : ℕ → H → ℝ) (S : Set H) (eps : ℕ → ℝ) (K : ℕ) :
    jointRashomonSet L S eps K = ⋂ k ∈ Finset.Icc 1 K, rashomonSet (L k) S (eps k) := by
  rfl

/-- Finset version of the joint multi-horizon Rashomon set over a finite hypothesis pool `S`. -/
@[nolint defsWithUnderscore]
noncomputable def jointRashomonFinset {H : Type*} (L : ℕ → H → ℝ) (S : Finset H)
    (eps : ℕ → ℝ) (K : ℕ) : Finset H := by
  classical
  exact S.filter fun h ↦ ∀ k ∈ Finset.Icc 1 K, h ∈ rashomonFinset (L k) S (eps k)

theorem jointRashomonFinset_def {H : Type*} (L : ℕ → H → ℝ) (S : Finset H)
    (eps : ℕ → ℝ) (K : ℕ)
    [DecidablePred fun h ↦ ∀ k ∈ Finset.Icc 1 K, h ∈ rashomonFinset (L k) S (eps k)] :
    jointRashomonFinset L S eps K =
      S.filter fun h ↦ ∀ k ∈ Finset.Icc 1 K, h ∈ rashomonFinset (L k) S (eps k) := by
  classical
  ext h
  simp [jointRashomonFinset]

@[simp, grind =]
theorem mem_rashomonSet {H : Type*} {L : H → ℝ} {S : Set H} {eps : ℝ} {h : H} :
    h ∈ rashomonSet L S eps ↔ h ∈ S ∧ L h ≤ optimalLoss L S + eps :=
  Iff.rfl

@[simp, grind =]
theorem mem_rashomonFinset {H : Type*} {L : H → ℝ} {S : Finset H} {eps : ℝ} {h : H} :
    h ∈ rashomonFinset L S eps ↔ h ∈ S ∧ L h ≤ optimalLoss L (S : Set H) + eps := by
  classical
  simp [rashomonFinset]

@[simp, grind =]
theorem coe_rashomonFinset {H : Type*} (L : H → ℝ) (S : Finset H) (eps : ℝ) :
    (rashomonFinset L S eps : Set H) = rashomonSet L (S : Set H) eps := by
  ext h
  simp

theorem mem_jointRashomonSet_iff {H : Type*} {L : ℕ → H → ℝ} {S : Set H} {eps : ℕ → ℝ}
    {K : ℕ} {h : H} :
    h ∈ jointRashomonSet L S eps K ↔ ∀ k ∈ Finset.Icc 1 K, h ∈ rashomonSet (L k) S (eps k) := by
  simp [jointRashomonSet]

@[simp, grind =]
theorem mem_jointRashomonSet {H : Type*} {L : ℕ → H → ℝ} {S : Set H} {eps : ℕ → ℝ}
    {K : ℕ} {h : H} :
    h ∈ jointRashomonSet L S eps K ↔
      ∀ k, 1 ≤ k → k ≤ K → h ∈ S ∧ L k h ≤ optimalLoss (L k) S + eps k := by
  simp [jointRashomonSet]

theorem mem_jointRashomonFinset_iff {H : Type*} {L : ℕ → H → ℝ} {S : Finset H}
    {eps : ℕ → ℝ} {K : ℕ} {h : H} :
    h ∈ jointRashomonFinset L S eps K ↔
      h ∈ S ∧ ∀ k ∈ Finset.Icc 1 K, h ∈ rashomonFinset (L k) S (eps k) := by
  classical
  simp [jointRashomonFinset]

@[simp, grind =]
theorem mem_jointRashomonFinset {H : Type*} {L : ℕ → H → ℝ} {S : Finset H}
    {eps : ℕ → ℝ} {K : ℕ} {h : H} :
    h ∈ jointRashomonFinset L S eps K ↔
      h ∈ S ∧ ∀ k, 1 ≤ k → k ≤ K → h ∈ S ∧ L k h ≤ optimalLoss (L k) (S : Set H) + eps k := by
  classical
  simp [jointRashomonFinset]

@[simp, grind =]
theorem coe_jointRashomonFinset {H : Type*} (L : ℕ → H → ℝ) (S : Finset H)
    (eps : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (jointRashomonFinset L S eps K : Set H) = jointRashomonSet L (S : Set H) eps K := by
  ext h
  simp only [Finset.mem_coe, mem_jointRashomonFinset, mem_jointRashomonSet]
  exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨(hk 1 le_rfl hK).1, hk⟩⟩

theorem jointRashomonSet_zero {H : Type*} (L : ℕ → H → ℝ) (S : Set H) (eps : ℕ → ℝ) :
    jointRashomonSet L S eps 0 = Set.univ := by
  simp [jointRashomonSet]

theorem jointRashomonFinset_zero {H : Type*} (L : ℕ → H → ℝ) (S : Finset H) (eps : ℕ → ℝ) :
    jointRashomonFinset L S eps 0 = S := by
  ext h
  simp only [mem_jointRashomonFinset]
  exact ⟨fun ⟨hh, _⟩ ↦ hh, fun hh ↦ ⟨hh, fun k hk₁ hk₂ ↦ False.elim (by omega)⟩⟩

theorem rashomonSet_subset {H : Type*} (L : H → ℝ) (S : Set H) (eps : ℝ) :
    rashomonSet L S eps ⊆ S :=
  fun _ hh ↦ hh.1

theorem rashomonFinset_subset {H : Type*} (L : H → ℝ) (S : Finset H) (eps : ℝ) :
    rashomonFinset L S eps ⊆ S :=
  fun _ hh ↦ (mem_rashomonFinset.mp hh).1

theorem jointRashomonFinset_subset {H : Type*} (L : ℕ → H → ℝ) (S : Finset H)
    (eps : ℕ → ℝ) (K : ℕ) :
    jointRashomonFinset L S eps K ⊆ S :=
  fun _ hh ↦ (mem_jointRashomonFinset.mp hh).1

theorem optimalLoss_le {H : Type*} {L : H → ℝ} {S : Set H} {h : H}
    (hbdd : BddBelow (L '' S)) (hh : h ∈ S) :
    optimalLoss L S ≤ L h :=
  csInf_le hbdd ⟨h, hh, rfl⟩

theorem optimalLoss_le_of_finset {H : Type*} {L : H → ℝ} {S : Finset H} {h : H} (hh : h ∈ S) :
    optimalLoss L (S : Set H) ≤ L h :=
  optimalLoss_le (S.finite_toSet.image L).bddBelow hh

theorem optimalLoss_nonneg_of_nonneg {H : Type*} {L : H → ℝ} {S : Set H}
    (hL : ∀ h ∈ S, 0 ≤ L h) :
    0 ≤ optimalLoss L S := by
  apply Real.sInf_nonneg
  rintro _ ⟨h, hh, rfl⟩
  exact hL h hh

theorem exists_isMinOn_of_finset_nonempty {H : Type*} (L : H → ℝ) {S : Finset H}
    (hS : S.Nonempty) :
    ∃ h ∈ S, IsMinOn L (S : Set H) h := by
  obtain ⟨h, hh, hmin⟩ := S.exists_min_image L hS
  exact ⟨h, hh, fun x hx ↦ hmin x hx⟩

theorem optimalLoss_eq_of_isMinOn {H : Type*} {L : H → ℝ} {S : Set H} {h : H}
    (hh : h ∈ S) (hmin : IsMinOn L S h) :
    optimalLoss L S = L h := by
  refine le_antisymm ?_ ?_
  · refine optimalLoss_le ⟨L h, ?_⟩ hh
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx
  · refine le_csInf ⟨L h, ⟨h, hh, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx

theorem optimalLoss_eq_min_of_finset {H : Type*} (L : H → ℝ) {S : Finset H}
    (hS : S.Nonempty) :
    optimalLoss L (S : Set H) = (S.image L).min' (hS.image L) := by
  have hmem : (S.image L).min' (hS.image L) ∈ S.image L := Finset.min'_mem _ _
  obtain ⟨h, hh, hLh⟩ := Finset.mem_image.mp hmem
  rw [← hLh]
  refine optimalLoss_eq_of_isMinOn hh fun x hx ↦ ?_
  rw [hLh]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem L hx)

theorem rashomonSet_mono {H : Type*} {L : H → ℝ} {S : Set H} {eps₁ eps₂ : ℝ}
    (h : eps₁ ≤ eps₂) :
    rashomonSet L S eps₁ ⊆ rashomonSet L S eps₂ :=
  fun _ hh ↦ ⟨hh.1, hh.2.trans (add_le_add_right h _)⟩

theorem rashomonFinset_mono {H : Type*} {L : H → ℝ} {S : Finset H} {eps₁ eps₂ : ℝ}
    (h : eps₁ ≤ eps₂) :
    rashomonFinset L S eps₁ ⊆ rashomonFinset L S eps₂ := by
  intro x hx
  rw [mem_rashomonFinset] at hx ⊢
  exact ⟨hx.1, hx.2.trans (add_le_add_right h _)⟩

theorem jointRashomonSet_mono {H : Type*} {L : ℕ → H → ℝ} {S : Set H}
    {eps₁ eps₂ : ℕ → ℝ} {K : ℕ} (h : ∀ k ∈ Finset.Icc 1 K, eps₁ k ≤ eps₂ k) :
    jointRashomonSet L S eps₁ K ⊆ jointRashomonSet L S eps₂ K := by
  intro x hx
  rw [mem_jointRashomonSet_iff] at hx ⊢
  intro k hk
  exact rashomonSet_mono (h k hk) (hx k hk)

theorem jointRashomonSet_anti_horizon {H : Type*} {L : ℕ → H → ℝ} {S : Set H}
    {eps : ℕ → ℝ} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    jointRashomonSet L S eps K₂ ⊆ jointRashomonSet L S eps K₁ := by
  intro x hx
  rw [mem_jointRashomonSet_iff] at hx ⊢
  intro k hk
  exact hx k (Finset.Icc_subset_Icc_right hK hk)

theorem jointRashomonFinset_anti_horizon {H : Type*} {L : ℕ → H → ℝ} {S : Finset H}
    {eps : ℕ → ℝ} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    jointRashomonFinset L S eps K₂ ⊆ jointRashomonFinset L S eps K₁ := by
  intro x hx
  rw [mem_jointRashomonFinset_iff] at hx ⊢
  exact ⟨hx.1, fun k hk ↦ hx.2 k (Finset.Icc_subset_Icc_right hK hk)⟩

theorem rashomonSet_nonempty_of_isMinOn {H : Type*} {L : H → ℝ} {S : Set H} {eps : ℝ}
    {h : H} (hh : h ∈ S) (hmin : IsMinOn L S h) (heps : 0 ≤ eps) :
    (rashomonSet L S eps).Nonempty := by
  refine ⟨h, hh, ?_⟩
  rw [optimalLoss_eq_of_isMinOn hh hmin]
  linarith

theorem rashomonFinset_nonempty {H : Type*} (L : H → ℝ) {S : Finset H} (hS : S.Nonempty)
    {eps : ℝ} (heps : 0 ≤ eps) :
    (rashomonFinset L S eps).Nonempty := by
  obtain ⟨h, hh, hmin⟩ := exists_isMinOn_of_finset_nonempty L hS
  refine ⟨h, mem_rashomonFinset.mpr ⟨hh, ?_⟩⟩
  rw [optimalLoss_eq_of_isMinOn hh hmin]
  linarith

theorem one_le_card_rashomonFinset {H : Type*} (L : H → ℝ) {S : Finset H} (hS : S.Nonempty)
    {eps : ℝ} (heps : 0 ≤ eps) :
    1 ≤ (rashomonFinset L S eps).card :=
  Finset.one_le_card.mpr (rashomonFinset_nonempty L hS heps)

/-! ### L² Quadratic Excess Decomposition -/

/-- When a reference predictor `Xhat_star` agrees `μ`-a.e. with the target `X`, the excess MSE
loss over `Xhat_star` equals the MSE between `Xhat_star` and `Xhat`. -/
theorem mseLoss_sub_eq_of_ae_eq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {X Xhat Xhat_star : Ω → E} (hstar : Xhat_star =ᵐ[μ] X) :
    mseLoss μ X Xhat - mseLoss μ X Xhat_star = mseLoss μ Xhat_star Xhat := by
  have hzero : mseLoss μ X Xhat_star = 0 := by
    calc
      mseLoss μ X Xhat_star = ∫ ω, (0 : ℝ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hstar] with ω hω
        simp [hω]
      _ = 0 := integral_zero _ _
  have heq : mseLoss μ X Xhat = mseLoss μ Xhat_star Xhat :=
    mseLoss_congr_ae hstar.symm Filter.EventuallyEq.rfl
  rw [hzero, heq, sub_zero]

/-- Orthogonal $L^2$ Pythagorean decomposition for excess MSE loss relative to an optimal
reference predictor `Xhat_star` whose residual `X - Xhat_star` is orthogonal to `Xhat_star - Xhat`.
-/
theorem mseLoss_sub_eq_of_orthogonal {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} {X Xhat Xhat_star : Ω → E}
    (h1 : Integrable (fun ω ↦ ‖X ω - Xhat_star ω‖ ^ 2) μ)
    (h2 : Integrable (fun ω ↦ ‖Xhat_star ω - Xhat ω‖ ^ 2) μ)
    (h3 : Integrable (fun ω ↦ ‖X ω - Xhat ω‖ ^ 2) μ)
    (h4 : Integrable (fun ω ↦ ⟪X ω - Xhat_star ω, Xhat_star ω - Xhat ω⟫_ℝ) μ)
    (horth : ∫ ω, ⟪X ω - Xhat_star ω, Xhat_star ω - Xhat ω⟫_ℝ ∂μ = 0) :
    mseLoss μ X Xhat - mseLoss μ X Xhat_star = ∫ ω, ‖Xhat ω - Xhat_star ω‖ ^ 2 ∂μ := by
  have h2' : Integrable (fun ω ↦ ‖Xhat ω - Xhat_star ω‖ ^ 2) μ := by
    simpa only [norm_sub_rev] using h2
  have hdiff :
      ∀ ω, ‖X ω - Xhat ω‖ ^ 2 - ‖X ω - Xhat_star ω‖ ^ 2 =
        2 * ⟪X ω - Xhat_star ω, Xhat_star ω - Xhat ω⟫_ℝ + ‖Xhat ω - Xhat_star ω‖ ^ 2 := by
    intro ω
    have hsplit : X ω - Xhat ω = (X ω - Xhat_star ω) + (Xhat_star ω - Xhat ω) := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_rev (Xhat_star ω) (Xhat ω)]
    ring
  calc
    mseLoss μ X Xhat - mseLoss μ X Xhat_star
        = ∫ ω, (‖X ω - Xhat ω‖ ^ 2 - ‖X ω - Xhat_star ω‖ ^ 2) ∂μ :=
      (integral_sub h3 h1).symm
    _ = ∫ ω, (2 * ⟪X ω - Xhat_star ω, Xhat_star ω - Xhat ω⟫_ℝ +
        ‖Xhat ω - Xhat_star ω‖ ^ 2) ∂μ := by
      simp_rw [hdiff]
    _ = (∫ ω, 2 * ⟪X ω - Xhat_star ω, Xhat_star ω - Xhat ω⟫_ℝ ∂μ) +
        ∫ ω, ‖Xhat ω - Xhat_star ω‖ ^ 2 ∂μ :=
      integral_add (h4.const_mul 2) h2'
    _ = 2 * (∫ ω, ⟪X ω - Xhat_star ω, Xhat_star ω - Xhat ω⟫_ℝ ∂μ) +
        ∫ ω, ‖Xhat ω - Xhat_star ω‖ ^ 2 ∂μ := by
      rw [integral_const_mul]
    _ = ∫ ω, ‖Xhat ω - Xhat_star ω‖ ^ 2 ∂μ := by
      rw [horth, mul_zero, zero_add]

theorem mseLoss_sub_eq_mseLoss_of_orthogonal {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} {X Xhat Xhat_star : Ω → E}
    (h1 : Integrable (fun ω ↦ ‖X ω - Xhat_star ω‖ ^ 2) μ)
    (h2 : Integrable (fun ω ↦ ‖Xhat_star ω - Xhat ω‖ ^ 2) μ)
    (h3 : Integrable (fun ω ↦ ‖X ω - Xhat ω‖ ^ 2) μ)
    (h4 : Integrable (fun ω ↦ ⟪X ω - Xhat_star ω, Xhat_star ω - Xhat ω⟫_ℝ) μ)
    (horth : ∫ ω, ⟪X ω - Xhat_star ω, Xhat_star ω - Xhat ω⟫_ℝ ∂μ = 0) :
    mseLoss μ X Xhat - mseLoss μ X Xhat_star = mseLoss μ Xhat_star Xhat := by
  rw [mseLoss_sub_eq_of_orthogonal h1 h2 h3 h4 horth, mseLoss_def]
  simp only [norm_sub_rev]

/-! ### Decision Context and Asymmetric Decision-Multiplicity Witness -/

/-- Expected decision utility $\mathbb{E}[u(Z, a)]$ for action `a` under state distribution
induced by `Z`. -/
@[nolint defsWithUnderscore]
noncomputable def expectedUtility {Ω E A : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : E → A → ℝ) (Z : Ω → E) (a : A) : ℝ :=
  ∫ ω, u (Z ω) a ∂μ

theorem expectedUtility_def {Ω E A : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : E → A → ℝ) (Z : Ω → E) (a : A) :
    expectedUtility μ u Z a = ∫ ω, u (Z ω) a ∂μ := by
  rfl

/-- Predicate stating that `a_star` belongs to `actions` and maximizes expected utility under the
predicted state distribution `Xhat`. -/
@[nolint defsWithUnderscore]
def IsPredictedOptimalAction {Ω E A : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : E → A → ℝ) (Xhat : Ω → E) (actions : Set A) (a_star : A) : Prop :=
  a_star ∈ actions ∧ IsMaxOn (expectedUtility μ u Xhat) actions a_star

theorem isPredictedOptimalAction_def {Ω E A : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : E → A → ℝ) (Xhat : Ω → E) (actions : Set A) (a_star : A) :
    IsPredictedOptimalAction μ u Xhat actions a_star ↔
      a_star ∈ actions ∧ IsMaxOn (expectedUtility μ u Xhat) actions a_star := by
  rfl

/-- Realized expected utility $\mathbb{E}[u(X, a^*)]$ of action `a_star` under the true state
`X`. -/
@[nolint defsWithUnderscore]
noncomputable def realizedUtility {Ω E A : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : E → A → ℝ) (X : Ω → E) (a_star : A) : ℝ :=
  expectedUtility μ u X a_star

theorem realizedUtility_def {Ω E A : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : E → A → ℝ) (X : Ω → E) (a_star : A) :
    realizedUtility μ u X a_star = expectedUtility μ u X a_star := by
  rfl

/-- Explicit continuous asymmetric newsvendor witness on `EuclideanSpace ℝ (Fin 1)` showing that
two predictors with identical positive MSE loss can induce distinct predicted-optimal actions with
strictly different realized utilities. -/
theorem exists_equal_mse_distinct_optimal_action :
    ∃ (μ : Measure Unit) (u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (actions : Set ℝ)
      (X Xhat₁ Xhat₂ : Unit → EuclideanSpace ℝ (Fin 1)) (a₁ a₂ : ℝ),
      IsProbabilityMeasure μ ∧
      Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ u p.1 p.2) ∧
      actions.Nonempty ∧
      mseLoss μ X Xhat₁ = mseLoss μ X Xhat₂ ∧
      0 < mseLoss μ X Xhat₁ ∧
      IsPredictedOptimalAction μ u Xhat₁ actions a₁ ∧
      IsPredictedOptimalAction μ u Xhat₂ actions a₂ ∧
      a₁ ≠ a₂ ∧
      realizedUtility μ u X a₁ < realizedUtility μ u X a₂ := by
  let μ : Measure Unit := Measure.dirac ()
  let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
    fun x a ↦ -max (3 * (x 0 - a)) (a - x 0)
  let actions : Set ℝ := Set.Icc (-1 : ℝ) 1
  let X : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Xhat₁ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[-1]
  let Xhat₂ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[1]
  refine ⟨μ, u, actions, X, Xhat₁, Xhat₂, -1, 1, inferInstance, ?_, ⟨0, by simp [actions]⟩,
    ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · have hcoord : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
    exact (((continuous_const.mul (hcoord.sub continuous_snd)).max
      (continuous_snd.sub hcoord)).neg)
  · have h₁ : mseLoss μ X Xhat₁ = 1 := by
      simp [mseLoss, μ, X, Xhat₁, EuclideanSpace.real_norm_sq_eq]
    have h₂ : mseLoss μ X Xhat₂ = 1 := by
      simp [mseLoss, μ, X, Xhat₂, EuclideanSpace.real_norm_sq_eq]
    rw [h₁, h₂]
  · simp [mseLoss, μ, X, Xhat₁, EuclideanSpace.real_norm_sq_eq]
  · refine ⟨by simp [actions], fun a _ ↦ ?_⟩
    simp only [expectedUtility, μ, integral_dirac, u, Xhat₁, Set.mem_ofPred_eq]
    have hx : (![(-1 : ℝ)] : Fin 1 → ℝ) 0 = -1 := rfl
    rw [hx]
    have hnonneg : 0 ≤ max (3 * (-1 - a)) (a - -1) := by
      rcases le_total a (-1) with ha | ha
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    have hat : max (3 * (-1 - (-1 : ℝ))) ((-1 : ℝ) - -1) = 0 := by norm_num
    linarith
  · refine ⟨by simp [actions], fun a _ ↦ ?_⟩
    simp only [expectedUtility, μ, integral_dirac, u, Xhat₂, Set.mem_ofPred_eq]
    have hx : (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 := rfl
    rw [hx]
    have hnonneg : 0 ≤ max (3 * (1 - a)) (a - 1) := by
      rcases le_total a 1 with ha | ha
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    have hat : max (3 * (1 - (1 : ℝ))) ((1 : ℝ) - 1) = 0 := by norm_num
    linarith
  · simp only [realizedUtility, expectedUtility, μ, integral_dirac, u, X]
    norm_num

end Papers.arxiv_2605_05218
