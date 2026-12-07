module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Lillo, Giulia Livieri, Gianluca
   Palmari, "Online Learning of Scale Parameters in Score-Driven Filters", arXiv:2608.09218
   (v4), https://arxiv.org/abs/2608.09218. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Density

/-!
# Conditional Gain Problem and Kullback--Leibler Representation

Formalization of Section 2 and Appendix A.1 of Fabrizio Lillo, Giulia Livieri, and Gianluca
Palmari, *"Online Learning of Scale Parameters in Score-Driven Filters"* (`arXiv:2608.09218v4`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `hatLambda`, `reachableSet`, `diagLoading`, `scalarLoading`, `IsObsEquiv`.
- `IsAdmissibleGainSet`, `IsGainPolicy`.
- `realizedLoss`, `condKernelLoss`, `condExpLoss`, `preScoreLoss`.
- `condEntropy`, `crossEntropyEReal`, `prop_kl_representation_ereal`,
  `prop_kl_representation_kernel`, `prop_kl_representation`.
- `hatLambda_scalarLoading_smul_inv`, `realizedLoss_scalarLoading_smul_inv`,
  `condKernelLoss_scalarLoading_smul_inv`, `hatLambda_diagLoading_coordScale`,
  `realizedLoss_diagLoading_coordScale`, `condKernelLoss_diagLoading_coordScale`.

## Source correspondence

- Section 2.1 (`eq::ScoreDrivenCrealandHarvey`, `eq::ScoreDrivenCrealandHarvey2`,
  `eq:new_score_signal`, `eq::postobservation`, `eq::attainableset`, `def::gain_policy`).
- Section 2.2 (`eq::scoringrule`, `eq::scoringruleexpected`, `eq::decision_time_gain_loss`,
  `prop::kl_representation`, positive-scaling invariance) and Appendix A.1
  (`app::proof_kl_representation`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

section ScoreDrivenAndReachable

variable {m k : ℕ}

/-- Coordinatewise Hadamard product of two vectors in `EuclideanSpace ℝ (Fin m)`. -/
def hadamard (a d : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ a i * d i)
@[simp] theorem hadamard_apply (a d : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    hadamard a d i = a i * d i := rfl
theorem hadamard_comm (a d : EuclideanSpace ℝ (Fin m)) : hadamard a d = hadamard d a := by
  ext i; simp [mul_comm]
theorem hadamard_eq_diagonal_toEuclideanLin (a d : EuclideanSpace ℝ (Fin m)) :
    hadamard a d = (Matrix.diagonal a.ofLp).toEuclideanLin d := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Predictable no-gain baseline state $b_t = c + B \lambda_t$. -/
def scoreBaseline (c : EuclideanSpace ℝ (Fin m)) (B : Matrix (Fin m) (Fin m) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) := c + B.toEuclideanLin lam

/-- Preconditioned scaled score signal $d_t = S(\lambda_t) s(y_t, \lambda_t)$. -/
def scaledScore (S : Matrix (Fin m) (Fin m) ℝ) (s : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := S.toEuclideanLin s
theorem scaledScore_def (S : Matrix (Fin m) (Fin m) ℝ) (s : EuclideanSpace ℝ (Fin m)) :
    scaledScore S s = S.toEuclideanLin s := rfl

/-- First-order score-driven state update $\lambda_{t+1} = c + B \lambda_t + A S s$. -/
def scoreUpdate (c : EuclideanSpace ℝ (Fin m)) (B A S : Matrix (Fin m) (Fin m) ℝ)
    (lam s : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  c + B.toEuclideanLin lam + A.toEuclideanLin (S.toEuclideanLin s)
theorem scoreUpdate_eq_baseline_add (c : EuclideanSpace ℝ (Fin m))
    (B A S : Matrix (Fin m) (Fin m) ℝ) (lam s : EuclideanSpace ℝ (Fin m)) :
    scoreUpdate c B A S lam s = scoreBaseline c B lam + A.toEuclideanLin (scaledScore S s) := rfl

/-- Adaptive componentwise score-driven update $b_t + \alpha_t \odot d_t$. -/
def diagScoreUpdate (c : EuclideanSpace ℝ (Fin m)) (B S : Matrix (Fin m) (Fin m) ℝ)
    (a lam s : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  scoreBaseline c B lam + hadamard a (scaledScore S s)
theorem diagScoreUpdate_eq_scoreUpdate (c : EuclideanSpace ℝ (Fin m))
    (B S : Matrix (Fin m) (Fin m) ℝ) (a lam s : EuclideanSpace ℝ (Fin m)) :
    diagScoreUpdate c B S a lam s = scoreUpdate c B (Matrix.diagonal a.ofLp) S lam s := by
  rw [diagScoreUpdate, scoreUpdate_eq_baseline_add, hadamard_eq_diagonal_toEuclideanLin]
@[simp] theorem diagScoreUpdate_apply (c : EuclideanSpace ℝ (Fin m))
    (B S : Matrix (Fin m) (Fin m) ℝ) (a lam s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    diagScoreUpdate c B S a lam s i = scoreBaseline c B lam i + a i * scaledScore S s i := rfl

/-- Post-observation candidate next state $\hat{\lambda}_t(a) = b_t + H_t a$. -/
def hatLambda (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (a : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin m) := b + H.toEuclideanLin a
theorem hatLambda_def (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (a : EuclideanSpace ℝ (Fin k)) : hatLambda b H a = b + H.toEuclideanLin a := rfl

/-- Observational equivalence of two gains $a, b$ under linear loading $H$. -/
def IsObsEquiv (H : Matrix (Fin m) (Fin k) ℝ) (a b : EuclideanSpace ℝ (Fin k)) : Prop :=
  H.toEuclideanLin (a - b) = 0
theorem isObsEquiv_def (H : Matrix (Fin m) (Fin k) ℝ) (a b : EuclideanSpace ℝ (Fin k)) :
    IsObsEquiv H a b = (H.toEuclideanLin (a - b) = 0) := rfl
theorem isObsEquiv_iff (H : Matrix (Fin m) (Fin k) ℝ) (a b : EuclideanSpace ℝ (Fin k)) :
    IsObsEquiv H a b ↔ H.toEuclideanLin (a - b) = 0 := Iff.rfl
theorem hatLambda_eq_hatLambda_iff (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (a₁ a₂ : EuclideanSpace ℝ (Fin k)) :
    hatLambda b H a₁ = hatLambda b H a₂ ↔ IsObsEquiv H a₁ a₂ := by
  rw [hatLambda_def, hatLambda_def, add_right_inj, ← sub_eq_zero, ← map_sub, isObsEquiv_iff]

/-- Reachable next-state set $\mathcal{R}_t = \{\hat{\lambda}_t(a) : a \in \mathcal{A}\}$. -/
def reachableSet (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) : Set (EuclideanSpace ℝ (Fin m)) := hatLambda b H '' 𝒜
theorem mem_reachableSet_iff {b x : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} : x ∈ reachableSet b H 𝒜 ↔ ∃ a ∈ 𝒜, hatLambda b H a = x :=
  Iff.rfl
theorem reachableSet_convex (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : Convex ℝ 𝒜) : Convex ℝ (reachableSet b H 𝒜) :=
  h𝒜.affine_image (AffineMap.const ℝ (EuclideanSpace ℝ (Fin k)) b + H.toEuclideanLin.toAffineMap)
theorem reachableSet_isCompact (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : IsCompact 𝒜) : IsCompact (reachableSet b H 𝒜) :=
  h𝒜.image (continuous_const.add H.toEuclideanLin.continuous_of_finiteDimensional)
theorem reachableSet_isBounded (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : Bornology.IsBounded 𝒜) :
    Bornology.IsBounded (reachableSet b H 𝒜) :=
  (reachableSet_isCompact b H h𝒜.isCompact_closure).isBounded.subset (Set.image_mono subset_closure)

/-- Diagonal loading matrix $\mathrm{diag}(d)$ for coordinatewise gains. -/
def diagLoading (d : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal d.ofLp
theorem diagLoading_def (d : EuclideanSpace ℝ (Fin m)) :
    diagLoading d = Matrix.diagonal d.ofLp := rfl
theorem hatLambda_diagLoading_eq (b d a : EuclideanSpace ℝ (Fin m)) :
    hatLambda b (diagLoading d) a = b + hadamard a d := by
  rw [hatLambda_def, diagLoading, hadamard_comm, hadamard_eq_diagonal_toEuclideanLin]
@[simp] theorem hatLambda_diagLoading_apply (b d a : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    hatLambda b (diagLoading d) a i = b i + a i * d i := by rw [hatLambda_diagLoading_eq]; rfl
theorem diagScoreUpdate_eq_hatLambda (c : EuclideanSpace ℝ (Fin m))
    (B S : Matrix (Fin m) (Fin m) ℝ) (a lam s : EuclideanSpace ℝ (Fin m)) :
    diagScoreUpdate c B S a lam s =
      hatLambda (scoreBaseline c B lam) (diagLoading (scaledScore S s)) a := by
  rw [diagScoreUpdate, hatLambda_diagLoading_eq]
theorem reachableSet_diagLoading_box (b d : EuclideanSpace ℝ (Fin m)) (S : Fin m → Set ℝ) :
    reachableSet b (diagLoading d) {a | ∀ i, a i ∈ S i} =
      {x | ∀ i, ∃ u ∈ S i, x i = b i + u * d i} := by
  ext x; refine ⟨fun ⟨a, ha, h⟩ i ↦ ⟨a i, ha i, h ▸ hatLambda_diagLoading_apply b d a i⟩, ?_⟩
  intro hx; choose u hu hxu using hx; refine ⟨WithLp.toLp 2 u, hu, ?_⟩
  ext i; exact (hatLambda_diagLoading_apply b d (WithLp.toLp 2 u) i).trans (hxu i).symm

/-- Column loading matrix $H = d \in \mathbb{R}^{m \times 1}$ for a common scalar gain. -/
def scalarLoading (d : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ d i
theorem scalarLoading_def (d : EuclideanSpace ℝ (Fin m)) :
    scalarLoading d = Matrix.of fun i _ ↦ d i := rfl
theorem hatLambda_scalarLoading_eq (b d : EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin 1)) : hatLambda b (scalarLoading d) a = b + a 0 • d := by
  ext i; simp [hatLambda, scalarLoading, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
@[simp] theorem hatLambda_scalarLoading_apply (b d : EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin 1)) (i : Fin m) :
    hatLambda b (scalarLoading d) a i = b i + a 0 * d i := by
  rw [hatLambda_scalarLoading_eq]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
theorem reachableSet_scalarLoading (b d : EuclideanSpace ℝ (Fin m))
    (𝒜 : Set (EuclideanSpace ℝ (Fin 1))) :
    reachableSet b (scalarLoading d) 𝒜 =
      (fun α : ℝ ↦ b + α • d) '' ((fun a : EuclideanSpace ℝ (Fin 1) ↦ a 0) '' 𝒜) := by
  ext x; simp only [mem_reachableSet_iff, Set.mem_image, exists_exists_and_eq_and]
  constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, by rw [hatLambda_scalarLoading_eq]⟩
theorem baseline_mem_reachableSet_of_zero_mem {b : EuclideanSpace ℝ (Fin m)}
    {H : Matrix (Fin m) (Fin k) ℝ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h0 : 0 ∈ 𝒜) :
    b ∈ reachableSet b H 𝒜 := ⟨0, h0, by simp [hatLambda]⟩
theorem baseline_mem_reachableSet_scalarLoading_iff {b d : EuclideanSpace ℝ (Fin m)} (hd : d ≠ 0)
    (𝒜 : Set (EuclideanSpace ℝ (Fin 1))) :
    b ∈ reachableSet b (scalarLoading d) 𝒜 ↔ (0 : EuclideanSpace ℝ (Fin 1)) ∈ 𝒜 := by
  refine ⟨fun ⟨a, ha, hba⟩ ↦ ?_, baseline_mem_reachableSet_of_zero_mem⟩
  rw [hatLambda_scalarLoading_eq, add_eq_left, smul_eq_zero] at hba
  exact hba.elim (fun h ↦ (show a = 0 by ext i; fin_cases i; exact h) ▸ ha) (fun h ↦ (hd h).elim)

end ScoreDrivenAndReachable

section GainPolicy

/-- Admissible gain domain: nonempty, compact, convex, and with nonempty interior. -/
def IsAdmissibleGainSet {k : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  𝒜.Nonempty ∧ IsCompact 𝒜 ∧ Convex ℝ 𝒜 ∧ (interior 𝒜).Nonempty
theorem isAdmissibleGainSet_def {k : ℕ} (𝒜 : Set (EuclideanSpace ℝ (Fin k))) :
    IsAdmissibleGainSet 𝒜 = (𝒜.Nonempty ∧ IsCompact 𝒜 ∧ Convex ℝ 𝒜 ∧ (interior 𝒜).Nonempty) :=
  rfl
theorem isAdmissibleGainSet_iff {k : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} :
    IsAdmissibleGainSet 𝒜 ↔ 𝒜.Nonempty ∧ IsCompact 𝒜 ∧ Convex ℝ 𝒜 ∧ (interior 𝒜).Nonempty :=
  Iff.rfl
theorem isAdmissibleGainSet_closedBall {k : ℕ} (c : EuclideanSpace ℝ (Fin k))
    {r : ℝ} (hr : 0 < r) : IsAdmissibleGainSet (Metric.closedBall c r) :=
  ⟨⟨c, Metric.mem_closedBall_self hr.le⟩, isCompact_closedBall c r, convex_closedBall c r,
    ⟨c, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)⟩⟩

/-- Adapted gain policy taking values in `𝒜` for all dates $t \ge 1$. -/
def IsGainPolicy {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℤ mΩ) {k : ℕ}
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (α : ℤ → Ω → EuclideanSpace ℝ (Fin k)) : Prop :=
  (∀ t : ℤ, 1 ≤ t → StronglyMeasurable[ℱ t] (α t)) ∧ (∀ t ω, 1 ≤ t → α t ω ∈ 𝒜)
theorem isGainPolicy_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℤ mΩ) {k : ℕ}
    (𝒜 : Set (EuclideanSpace ℝ (Fin k))) (α : ℤ → Ω → EuclideanSpace ℝ (Fin k)) :
    IsGainPolicy ℱ 𝒜 α = ((∀ t : ℤ, 1 ≤ t → StronglyMeasurable[ℱ t] (α t)) ∧
      (∀ t ω, 1 ≤ t → α t ω ∈ 𝒜)) := rfl
theorem isGainPolicy_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℤ mΩ} {k : ℕ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {α : ℤ → Ω → EuclideanSpace ℝ (Fin k)} :
    IsGainPolicy ℱ 𝒜 α ↔
      (∀ t : ℤ, 1 ≤ t → StronglyMeasurable[ℱ t] (α t)) ∧ (∀ t ω, 1 ≤ t → α t ω ∈ 𝒜) := Iff.rfl
/-- Every gain policy is `ℱ t`-measurable at each decision date $t \ge 1$. -/
theorem IsGainPolicy.measurable_at {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℤ mΩ}
    {k : ℕ} {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {α : ℤ → Ω → EuclideanSpace ℝ (Fin k)}
    (hα : IsGainPolicy ℱ 𝒜 α) {t : ℤ} (ht : 1 ≤ t) : Measurable[ℱ t] (α t) :=
  (hα.1 t ht).measurable

end GainPolicy

section PredictiveLossAndTower

/-- Realized one-step predictive log-loss
$L_{t+1}(u) = -\log p(y_{t+1} \mid \hat{\lambda}_t(u))$. -/
def realizedLoss {𝒴 : Type*} {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : ℝ := -Real.log (p yNext (hatLambda b H u))
theorem realizedLoss_def {𝒴 : Type*} {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ)
    (yNext : 𝒴) (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    realizedLoss p yNext b H u = -Real.log (p yNext (hatLambda b H u)) := rfl

/-- Conditional predictive loss given a regular conditional kernel $\kappa$. -/
def condKernelLoss {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] {m k : ℕ}
    (κ : Kernel Ω 𝒴) (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ y, realizedLoss p y (b ω) (H ω) u ∂(κ ω)
theorem condKernelLoss_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] {m k : ℕ}
    (κ : Kernel Ω 𝒴) (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) :
    condKernelLoss κ p b H ω u = ∫ y, realizedLoss p y (b ω) (H ω) u ∂(κ ω) := rfl

/-- Conditional-expectation predictive loss $J_{t+1\mid t}(u) = \mathsf{E}_t[L_{t+1}(u)]$. -/
def condExpLoss {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℤ mΩ) (P : Measure Ω)
    {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℤ)
    (u : EuclideanSpace ℝ (Fin k)) : Ω → ℝ :=
  P[fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) u | ℱ t]

/-- Pre-score conditional predictive loss
$\bar{J}_{t\mid t-1}(u) = \mathsf{E}_{t-1}[J_{t+1\mid t}(u)]$. -/
def preScoreLoss {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℤ mΩ) (P : Measure Ω)
    {k : ℕ} (t : ℤ) (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : Ω → ℝ := P[fun ω ↦ J ω u | ℱ (t - 1)]

private lemma measurable_hatLambda_comp {Ω : Type*} {m0 : MeasurableSpace Ω} {m k : ℕ}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hb : StronglyMeasurable[m0] b)
    (hH : Measurable[m0] H) (hα : StronglyMeasurable[m0] α) :
    Measurable[m0] (fun ω ↦ hatLambda (b ω) (H ω) (α ω)) := by
  refine hb.measurable.add ?_
  have hlin : (fun ω ↦ (H ω).toEuclideanLin (α ω)) =
      fun ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin k, H ω i j * α ω j) :=
    funext fun ω ↦ by ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact hlin ▸ (@WithLp.measurable_toLp 2 (Fin m → ℝ) _).comp (@Measurable.of_eval Ω (Fin m)
    _ m0 _ _ fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((@Matrix.measurable_apply (Fin m) (Fin k) ℝ _ i j).comp hH).mul
        ((measurable_pi_apply j).comp
          ((@WithLp.measurable_ofLp 2 (Fin k → ℝ) _).comp hα.measurable)))

private lemma stronglyMeasurable_realizedLoss_prod {Ω 𝒴 : Type*} [mT : MeasurableSpace Ω]
    [m𝒴 : MeasurableSpace 𝒴] {m k : ℕ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hp : Measurable (Function.uncurry p))
    (hb : StronglyMeasurable b) (hH : Measurable H) (hα : StronglyMeasurable α) :
    StronglyMeasurable (fun z : Ω × 𝒴 ↦ realizedLoss p z.2 (b z.1) (H z.1) (α z.1)) :=
  (Real.measurable_log.neg.comp (hp.comp (measurable_snd.prodMk
    ((measurable_hatLambda_comp hb hH hα).comp measurable_fst)))).stronglyMeasurable

private lemma condKernelLoss_trim_ae_eq_aux {Ω 𝒴 : Type*} {m0 : MeasurableSpace Ω}
    [mT : MeasurableSpace Ω] [m𝒴 : MeasurableSpace 𝒴] (hm : mT ≤ m0) (P : @Measure Ω m0)
    (hPfin : @IsFiniteMeasure Ω m0 P) (κ' : @Kernel Ω 𝒴 mT m𝒴)
    [@IsMarkovKernel Ω 𝒴 mT m𝒴 κ'] (yNext : Ω → 𝒴)
    (hmap_meas : @Measurable Ω (Ω × 𝒴) m0 (mT.prod m𝒴) (fun ω ↦ (ω, yNext ω)))
    (hprob : ∀ {A : Set Ω} {B : Set 𝒴}, MeasurableSet[mT] A → MeasurableSet B →
      ∫⁻ ω in A, κ' ω B ∂P = P (A ∩ yNext ⁻¹' B))
    (F : Ω × 𝒴 → ℝ) (hF_smeas : StronglyMeasurable[mT.prod m𝒴] F)
    (hint : Integrable (fun ω ↦ F (ω, yNext ω)) P) :
    (fun ω ↦ ∫ y, F (ω, y) ∂(κ' ω)) =ᵐ[P] P[fun ω ↦ F (ω, yNext ω) | mT] := by
  have : IsFiniteMeasure (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm .univ]; exact hPfin.measure_univ_lt_top⟩
  have hcp : (P.trim hm) ⊗ₘ κ' =
      @Measure.map Ω (Ω × 𝒴) m0 (mT.prod m𝒴) (fun ω ↦ (ω, yNext ω)) P := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.compProd_apply_prod hA hB, setLIntegral_trim hm (Kernel.measurable_coe κ' hB) hA,
      hprob hA hB, Measure.map_apply (mα := m0) (mβ := mT.prod m𝒴) hmap_meas (hA.prod hB)]
    congr 1
  have hF_int : Integrable F ((P.trim hm) ⊗ₘ κ') :=
    hcp ▸ (integrable_map_measure hF_smeas.aestronglyMeasurable ⟨_, hmap_meas, .rfl⟩).mpr hint
  have hJ_smeas := hF_smeas.integral_kernel_prod_right' (κ := κ')
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hint
    (fun s _ _ ↦ (integrable_of_integrable_trim hm hF_int.integral_compProd).integrableOn)
    (fun s hs _ ↦ ?_) hJ_smeas.aestronglyMeasurable
  have hset_cp := Measure.setIntegral_compProd hs MeasurableSet.univ hF_int.integrableOn
  simp only [setIntegral_univ] at hset_cp
  rw [setIntegral_trim hm hJ_smeas hs, ← hset_cp, hcp, setIntegral_map (mX := m0) (μ := P)
    (hs.prod MeasurableSet.univ) hF_smeas.aestronglyMeasurable ⟨_, hmap_meas, .rfl⟩,
    show (fun ω ↦ (ω, yNext ω)) ⁻¹' (s ×ˢ Set.univ) = s by ext ω; simp]

section CondKernelTower

variable {Ω 𝒴 : Type*} [mΩ : MeasurableSpace Ω] [m𝒴 : MeasurableSpace 𝒴]
  (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] (t : ℤ) (κ : Kernel Ω 𝒴)
  [hκM : IsMarkovKernel κ] (yNext : Ω → 𝒴) (hyNext : Measurable yNext)
  (hκ_meas : ∀ s, MeasurableSet s → Measurable[ℱ t] (fun ω ↦ κ ω s))
  (hκ_cond : ∀ s, MeasurableSet s →
    P[(yNext ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P] fun ω ↦ (κ ω).real s)
  {m k : ℕ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ}
  {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}

include hκM hyNext hκ_meas hκ_cond in
/-- Measurable substitution for `condKernelLoss` against an $\mathcal{F}_t$-conditional law
kernel $\kappa$ of $y_{t+1}$. -/
theorem condKernelLoss_ae_eq_condExp (α : Ω → EuclideanSpace ℝ (Fin k))
    (hp : Measurable (Function.uncurry p)) (hb : StronglyMeasurable[ℱ t] b)
    (hH : Measurable[ℱ t] H) (hα : StronglyMeasurable[ℱ t] α)
    (hint : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (α ω)) P) :
    (fun ω ↦ condKernelLoss κ p b H ω (α ω)) =ᵐ[P]
      P[fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') (α ω') | ℱ t] := by
  have hprob {A : Set Ω} {B : Set 𝒴} (hA : MeasurableSet[ℱ t] A) (hB : MeasurableSet B) :
      ∫⁻ ω in A, κ ω B ∂P = P (A ∩ yNext ⁻¹' B) := by
    have h1 := setIntegral_condExp (ℱ.le t)
      ((integrable_const (μ := P) (1 : ℝ)).indicator (hyNext hB)) hA
    rw [integral_congr_ae (ae_restrict_of_ae (hκ_cond B hB)), setIntegral_indicator (hyNext hB),
      setIntegral_const, smul_eq_mul, mul_one] at h1
    have hreal : IntegrableOn (fun ω ↦ (κ ω).real B) A P :=
      (Integrable.mono' (integrable_const (1 : ℝ))
        ((hκ_meas B hB).mono (ℱ.le t) le_rfl).ennreal_toReal.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_of_nonneg measureReal_nonneg] using
            ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := κ ω)))).integrableOn
    have hlint :=
      ofReal_integral_eq_lintegral_ofReal hreal (ae_of_all _ fun _ ↦ measureReal_nonneg)
    rw [h1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at hlint
    simp_rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (κ _) B)] at hlint
    rw [← hlint, inter_comm]
  exact @condKernelLoss_trim_ae_eq_aux Ω 𝒴 mΩ (ℱ t) m𝒴 (ℱ.le t) P ‹_›
    (@Kernel.mk Ω 𝒴 (ℱ t) m𝒴 (⇑κ)
      (@Measure.measurable_of_measurable_coe 𝒴 Ω m𝒴 (ℱ t) (⇑κ) hκ_meas))
    ⟨fun ω ↦ hκM.isProbabilityMeasure ω⟩ yNext ((measurable_id'' (ℱ.le t)).prodMk hyNext) hprob
    (fun z ↦ realizedLoss p z.2 (b z.1) (H z.1) (α z.1))
    (@stronglyMeasurable_realizedLoss_prod Ω 𝒴 (ℱ t) m𝒴 m k p b H α hp hb hH hα) hint

include hκM hyNext hκ_meas hκ_cond in
/-- Unconditional expectation tower identity for `condKernelLoss` at an $\mathcal{F}_t$-measurable
gain $\alpha$. -/
theorem integral_condKernelLoss_eq (α : Ω → EuclideanSpace ℝ (Fin k))
    (hp : Measurable (Function.uncurry p)) (hb : StronglyMeasurable[ℱ t] b)
    (hH : Measurable[ℱ t] H) (hα : StronglyMeasurable[ℱ t] α)
    (hint : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (α ω)) P) :
    ∫ ω, condKernelLoss κ p b H ω (α ω) ∂P =
      ∫ ω, realizedLoss p (yNext ω) (b ω) (H ω) (α ω) ∂P :=
  (integral_congr_ae (condKernelLoss_ae_eq_condExp ℱ P t κ yNext hyNext hκ_meas hκ_cond α hp hb
    hH hα hint)).trans (integral_condExp (ℱ.le t))

include hκM hyNext hκ_meas hκ_cond in
theorem condKernelLoss_const_ae_eq_condExpLoss (u : EuclideanSpace ℝ (Fin k))
    (hp : Measurable (Function.uncurry p)) (hb : StronglyMeasurable[ℱ t] b)
    (hH : Measurable[ℱ t] H)
    (hint : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) u) P) :
    (fun ω ↦ condKernelLoss κ p b H ω u) =ᵐ[P] condExpLoss ℱ P p yNext b H t u :=
  condKernelLoss_ae_eq_condExp ℱ P t κ yNext hyNext hκ_meas hκ_cond (fun _ ↦ u) hp hb hH
    stronglyMeasurable_const hint

end CondKernelTower

/-- Tower identity for the conditional expectation of realized predictive loss. -/
theorem integral_condExp_realizedLoss_eq {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] (t : ℤ) {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (α : Ω → EuclideanSpace ℝ (Fin k)) :
    ∫ ω, P[fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') (α ω') | ℱ t] ω ∂P =
      ∫ ω, realizedLoss p (yNext ω) (b ω) (H ω) (α ω) ∂P := integral_condExp (ℱ.le t)

/-- Tower identity for the pre-score conditional predictive loss. -/
theorem integral_preScoreLoss {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℤ mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (t : ℤ) {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    ∫ ω, preScoreLoss ℱ P t J u ω ∂P = ∫ ω, J ω u ∂P := integral_condExp (ℱ.le (t - 1))

/-- Tower identity for a pre-score conditional expectation at a random gain. -/
theorem integral_condExp_preScore {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℤ mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (t : ℤ) {k : ℕ} (J : Ω → EuclideanSpace ℝ (Fin k) → ℝ)
    (α : Ω → EuclideanSpace ℝ (Fin k)) :
    ∫ ω, P[fun ω' ↦ J ω' (α ω') | ℱ (t - 1)] ω ∂P = ∫ ω, J ω (α ω) ∂P :=
  integral_condExp (ℱ.le (t - 1))

end PredictiveLossAndTower

section KLRepresentation

section SingleMeasureKL

variable {𝒴 : Type*} [MeasurableSpace 𝒴]

/-- Conditional differential entropy $C_{t+1} = -\int \tilde{p}\log\tilde{p}\,\mathrm{d}\nu$. -/
def condEntropy (ν : Measure 𝒴) (pTilde : 𝒴 → ℝ) : ℝ :=
  -∫ y, pTilde y * Real.log (pTilde y) ∂ν
theorem condEntropy_def (ν : Measure 𝒴) (pTilde : 𝒴 → ℝ) :
    condEntropy ν pTilde = -∫ y, pTilde y * Real.log (pTilde y) ∂ν := rfl

/-- Extended-real cross-entropy $-\int_{\mathcal{Y}} \tilde{p}(y)\log p(y)\,\nu(\mathrm{d}y)$
in `EReal`, honoring $0\log(0/q) = 0$ and $q(-\log 0) = +\infty$ for $q > 0$. -/
def crossEntropyEReal (ν : Measure 𝒴) (pTilde p : 𝒴 → ℝ) : EReal :=
  ((∫⁻ y, (if 0 < pTilde y ∧ p y ≤ 0 then ⊤
      else ENNReal.ofReal (max 0 (-(pTilde y * Real.log (p y))))) ∂ν : ℝ≥0∞) : EReal) -
    ((∫⁻ y, ENNReal.ofReal (max 0 (pTilde y * Real.log (p y))) ∂ν : ℝ≥0∞) : EReal)
theorem crossEntropyEReal_def (ν : Measure 𝒴) (pTilde p : 𝒴 → ℝ) :
    crossEntropyEReal ν pTilde p =
      ((∫⁻ y, (if 0 < pTilde y ∧ p y ≤ 0 then ⊤
          else ENNReal.ofReal (max 0 (-(pTilde y * Real.log (p y))))) ∂ν : ℝ≥0∞) : EReal) -
        ((∫⁻ y, ENNReal.ofReal (max 0 (pTilde y * Real.log (p y))) ∂ν : ℝ≥0∞) : EReal) := rfl

private lemma max_zero_sub_max_zero_neg (x : ℝ) : max (0 : ℝ) x - max (0 : ℝ) (-x) = x := by
  rcases le_total x 0 with h | h <;> simp [h]

private lemma posPart_sub_negPart_integral {ν : Measure 𝒴} {g : 𝒴 → ℝ} (hg : Integrable g ν) :
    (∫⁻ y, ENNReal.ofReal (max (0 : ℝ) (g y)) ∂ν).toReal -
      (∫⁻ y, ENNReal.ofReal (max (0 : ℝ) (-g y)) ∂ν).toReal = ∫ y, g y ∂ν := by
  have hp : Integrable (fun y ↦ max (0 : ℝ) (g y)) ν := by simpa [max_comm] using hg.pos_part
  have hn : Integrable (fun y ↦ max (0 : ℝ) (-g y)) ν := by simpa [max_comm] using hg.neg.pos_part
  rw [← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ ↦ le_max_left (0 : ℝ) _),
    ← ofReal_integral_eq_lintegral_ofReal hn (ae_of_all _ fun _ ↦ le_max_left (0 : ℝ) _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _), ← integral_sub hp hn]
  simp [max_zero_sub_max_zero_neg]

private lemma integrable_ofReal_eq_one {ν : Measure 𝒴} {f : 𝒴 → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_prob : ∫⁻ y, ENNReal.ofReal (f y) ∂ν = 1) :
    Integrable f ν ∧ ∫ y, f y ∂ν = 1 := by
  have hint : Integrable f ν :=
    (lintegral_ofReal_ne_top_iff_integrable hf_meas.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ hf_nn)).mp (by rw [hf_prob]; exact ENNReal.one_ne_top)
  refine ⟨hint, ?_⟩
  have hof := congrArg ENNReal.toReal (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn))
  simpa [ENNReal.toReal_ofReal (integral_nonneg hf_nn), hf_prob] using hof

private lemma mul_klFun_div_eq {a b : ℝ} (ha : 0 ≤ a) (hnot : ¬(0 < a ∧ b ≤ 0)) :
    b * InformationTheory.klFun (a / b) = a * Real.log a - a * Real.log b + b - a := by
  by_cases hb0 : b = 0
  · simp [hb0, show a = 0 by by_contra h; exact hnot ⟨lt_of_le_of_ne ha (Ne.symm h), hb0.le⟩]
  · by_cases ha0 : a = 0
    · simp [ha0, InformationTheory.klFun_zero]
    · rw [InformationTheory.klFun_apply, Real.log_div ha0 hb0]; field_simp

private lemma integrable_max_zero_mul_log {ν : Measure 𝒴} {pTilde p : 𝒴 → ℝ}
    (hpT_meas : Measurable pTilde) (hp_meas : Measurable p) (hpT_nn : ∀ y, 0 ≤ pTilde y)
    (hp_nn : ∀ y, 0 ≤ p y) (hp_prob : ∫⁻ y, ENNReal.ofReal (p y) ∂ν = 1)
    (hC_int : Integrable (fun y ↦ pTilde y * Real.log (pTilde y)) ν) :
    Integrable (fun y ↦ max (0 : ℝ) (pTilde y * Real.log (p y))) ν := by
  have hpTp : Integrable (fun y ↦ max (0 : ℝ) (pTilde y * Real.log (pTilde y))) ν := by
    simpa [max_comm] using hC_int.pos_part
  refine (hpTp.add (integrable_ofReal_eq_one hp_meas hp_nn hp_prob).1).mono'
    (measurable_const.max (hpT_meas.mul hp_meas.log)).stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (le_max_left _ _)]
  refine max_le (add_nonneg (le_max_left _ _) (hp_nn y)) ?_
  by_cases hpy : p y = 0
  · simp [hpy, Real.log_zero]
  · have hkl := mul_nonneg (hp_nn y)
      (InformationTheory.klFun_nonneg (div_nonneg (hpT_nn y) (hp_nn y)))
    rw [mul_klFun_div_eq (hpT_nn y) fun h ↦ hpy (le_antisymm h.2 (hp_nn y))] at hkl
    linarith [le_max_right (0 : ℝ) (pTilde y * Real.log (pTilde y)), hpT_nn y]

private lemma ac_withDensity_iff {ν : Measure 𝒴} {pTilde p : 𝒴 → ℝ}
    (hpT_meas : Measurable pTilde) (hp_meas : Measurable p) :
    ν.withDensity (fun y ↦ ENNReal.ofReal (pTilde y)) ≪
      ν.withDensity (fun y ↦ ENNReal.ofReal (p y)) ↔ ∀ᵐ y ∂ν, ¬(0 < pTilde y ∧ p y ≤ 0) := by
  refine ⟨fun h_ac ↦ ?_, fun haeS s hPs ↦ ?_⟩
  · let S : Set 𝒴 := {y | 0 < pTilde y ∧ p y ≤ 0}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const hpT_meas).inter
      (measurableSet_le hp_meas measurable_const)
    have hQ_S : (ν.withDensity fun y ↦ ENNReal.ofReal (pTilde y)) S = 0 := h_ac (by
      rw [withDensity_apply _ hS, setLIntegral_eq_zero_iff' hS hp_meas.ennreal_ofReal.aemeasurable]
      exact ae_of_all _ fun y hy ↦ ENNReal.ofReal_eq_zero.mpr hy.2)
    rw [withDensity_apply _ hS,
      setLIntegral_eq_zero_iff' hS hpT_meas.ennreal_ofReal.aemeasurable] at hQ_S
    filter_upwards [hQ_S] with y hy hm; exact (ENNReal.ofReal_pos.mpr hm.1).ne' (hy hm)
  · obtain ⟨E, hsE, hEm, hPE⟩ := exists_measurable_superset_of_null hPs
    rw [withDensity_apply _ hEm,
      setLIntegral_eq_zero_iff' hEm hp_meas.ennreal_ofReal.aemeasurable] at hPE
    refine measure_mono_null hsE (by
      rw [withDensity_apply _ hEm,
        setLIntegral_eq_zero_iff' hEm hpT_meas.ennreal_ofReal.aemeasurable]
      filter_upwards [hPE, haeS] with y hyP hyS hyE
      exact ENNReal.ofReal_eq_zero.mpr
        (not_lt.mp fun hgt ↦ hyS ⟨hgt, ENNReal.ofReal_eq_zero.mp (hyP hyE)⟩))

private lemma ae_nonneg_klIntegrand {ν : Measure 𝒴} {pTilde p : 𝒴 → ℝ}
    (hpT_meas : Measurable pTilde) (hp_meas : Measurable p)
    (hpT_nn : ∀ y, 0 ≤ pTilde y) (hp_nn : ∀ y, 0 ≤ p y)
    (h_ac : ν.withDensity (fun y ↦ ENNReal.ofReal (pTilde y)) ≪
      ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) :
    ∀ᵐ y ∂ν, 0 ≤ pTilde y * Real.log (pTilde y) - pTilde y * Real.log (p y) + p y - pTilde y := by
  filter_upwards [(ac_withDensity_iff hpT_meas hp_meas).mp h_ac] with y hy
  rw [← mul_klFun_div_eq (hpT_nn y) hy]
  exact mul_nonneg (hp_nn y) (InformationTheory.klFun_nonneg (div_nonneg (hpT_nn y) (hp_nn y)))

section KLTheoremVars

variable {ν : Measure 𝒴} [SigmaFinite ν] {pTilde p : 𝒴 → ℝ}
  (hpT_meas : Measurable pTilde) (hp_meas : Measurable p)
  (hpT_nn : ∀ y, 0 ≤ pTilde y) (hp_nn : ∀ y, 0 ≤ p y)
  (hQ_prob : ∫⁻ y, ENNReal.ofReal (pTilde y) ∂ν = 1)
  (hP_prob : ∫⁻ y, ENNReal.ofReal (p y) ∂ν = 1)

include hpT_meas hp_meas hpT_nn hp_nn hQ_prob hP_prob in
private lemma klDiv_withDensity_eq_lintegral
    (h_ac : ν.withDensity (fun y ↦ ENNReal.ofReal (pTilde y)) ≪
      ν.withDensity (fun y ↦ ENNReal.ofReal (p y))) :
    InformationTheory.klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (pTilde y))
        (ν.withDensity fun y ↦ ENNReal.ofReal (p y)) = ∫⁻ y, ENNReal.ofReal
      (pTilde y * Real.log (pTilde y) - pTilde y * Real.log (p y) + p y - pTilde y) ∂ν := by
  let Qtilde := ν.withDensity fun y ↦ ENNReal.ofReal (pTilde y)
  let Pmod := ν.withDensity fun y ↦ ENNReal.ofReal (p y)
  have hQp : IsProbabilityMeasure Qtilde := ⟨by simp [Qtilde, withDensity_apply, hQ_prob]⟩
  have hPp : IsProbabilityMeasure Pmod := ⟨by simp [Pmod, withDensity_apply, hP_prob]⟩
  have hQa := withDensity_absolutelyContinuous ν (fun y ↦ ENNReal.ofReal (pTilde y))
  have hPa := withDensity_absolutelyContinuous ν (fun y ↦ ENNReal.ofReal (p y))
  have hrn : Qtilde.rnDeriv Pmod =ᵐ[Pmod]
      fun y ↦ ENNReal.ofReal (pTilde y) / ENNReal.ofReal (p y) := by
    filter_upwards [Measure.rnDeriv_eq_div hQa hPa,
      hPa.ae_eq (Measure.rnDeriv_withDensity ν hpT_meas.ennreal_ofReal),
      hPa.ae_eq (Measure.rnDeriv_withDensity ν hp_meas.ennreal_ofReal)] with y h1 h2 h3
    rw [h1, h2, h3]
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac h_ac, lintegral_congr_ae (by
    filter_upwards [hrn] with y hy
    rw [hy, ENNReal.toReal_div, ENNReal.toReal_ofReal (hpT_nn y), ENNReal.toReal_ofReal (hp_nn y)])]
  have hwd := lintegral_withDensity_eq_lintegral_mul₀ (μ := ν) hp_meas.ennreal_ofReal.aemeasurable
    (InformationTheory.measurable_klFun.comp (hpT_meas.div hp_meas)).ennreal_ofReal.aemeasurable
  change ∫⁻ a, ENNReal.ofReal (InformationTheory.klFun (pTilde a / p a)) ∂Pmod =
    ∫⁻ a, ENNReal.ofReal (p a) * ENNReal.ofReal (InformationTheory.klFun (pTilde a / p a)) ∂ν at hwd
  rw [hwd]; refine lintegral_congr_ae ?_
  filter_upwards [(ac_withDensity_iff hpT_meas hp_meas).mp h_ac] with y hy
  rw [← ENNReal.ofReal_mul (hp_nn y), mul_klFun_div_eq (hpT_nn y) hy]

variable (hC_int : Integrable (fun y ↦ pTilde y * Real.log (pTilde y)) ν)

include hpT_meas hp_meas hpT_nn hp_nn hQ_prob hP_prob hC_int in
private lemma crossEntropy_finite_aux
    (h_ac : ν.withDensity (fun y ↦ ENNReal.ofReal (pTilde y)) ≪
      ν.withDensity (fun y ↦ ENNReal.ofReal (p y)))
    (hK : InformationTheory.klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (pTilde y))
      (ν.withDensity fun y ↦ ENNReal.ofReal (p y)) ≠ ⊤) :
    Integrable (fun y ↦ -(pTilde y * Real.log (p y))) ν ∧
      -∫ y, pTilde y * Real.log (p y) ∂ν = condEntropy ν pTilde + (InformationTheory.klDiv
        (ν.withDensity fun y ↦ ENNReal.ofReal (pTilde y))
        (ν.withDensity fun y ↦ ENNReal.ofReal (p y))).toReal := by
  let h : 𝒴 → ℝ := fun y ↦
    pTilde y * Real.log (pTilde y) - pTilde y * Real.log (p y) + p y - pTilde y
  have hkl := klDiv_withDensity_eq_lintegral hpT_meas hp_meas hpT_nn hp_nn hQ_prob hP_prob h_ac
  have hh_nn := ae_nonneg_klIntegrand hpT_meas hp_meas hpT_nn hp_nn h_ac
  have hhm : Measurable h :=
    (((hpT_meas.mul hpT_meas.log).sub (hpT_meas.mul hp_meas.log)).add hp_meas).sub hpT_meas
  have hh_int : Integrable h ν := (lintegral_ofReal_ne_top_iff_integrable
    hhm.stronglyMeasurable.aestronglyMeasurable hh_nn).mp (by rwa [← hkl])
  obtain ⟨hp_int, hp_one⟩ := integrable_ofReal_eq_one hp_meas hp_nn hP_prob
  obtain ⟨hpT_int, hpT_one⟩ := integrable_ofReal_eq_one hpT_meas hpT_nn hQ_prob
  have hg1 : Integrable (fun y ↦ pTilde y * Real.log (pTilde y) + p y) ν := hC_int.add hp_int
  have hg_int : Integrable (fun y ↦ pTilde y * Real.log (pTilde y) + p y - pTilde y) ν :=
    hg1.sub hpT_int
  have hf_eq : (fun y ↦ -(pTilde y * Real.log (p y))) =
      fun y ↦ h y - (pTilde y * Real.log (pTilde y) + p y - pTilde y) :=
    funext fun y ↦ by dsimp only [h]; ring
  refine ⟨hf_eq ▸ hh_int.sub hg_int, ?_⟩
  rw [← integral_neg, hf_eq, integral_sub hh_int hg_int, hkl,
    ← ofReal_integral_eq_lintegral_ofReal hh_int hh_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hh_nn), integral_sub hg1 hpT_int,
    integral_add hC_int hp_int, hp_one, hpT_one, condEntropy_def]; ring

include hpT_meas hp_meas hpT_nn hp_nn hQ_prob hP_prob hC_int in
/-- Extended-real conditional KL representation of cross-entropy, avoiding `Real.log 0 = 0`
truncation and holding whenever $C_{t+1} \in \mathbb{R}$. -/
theorem crossEntropyEReal_eq_condEntropy_add_klDiv :
    crossEntropyEReal ν pTilde p = (condEntropy ν pTilde : EReal) + (InformationTheory.klDiv
      (ν.withDensity fun y ↦ ENNReal.ofReal (pTilde y))
      (ν.withDensity fun y ↦ ENNReal.ofReal (p y)) : EReal) := by
  let Qtilde := ν.withDensity fun y ↦ ENNReal.ofReal (pTilde y)
  let Pmod := ν.withDensity fun y ↦ ENNReal.ofReal (p y)
  have hfNeg_int := integrable_max_zero_mul_log hpT_meas hp_meas hpT_nn hp_nn hP_prob hC_int
  have hIneg_ne_top : ∫⁻ y, ENNReal.ofReal (max 0 (pTilde y * Real.log (p y))) ∂ν ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hfNeg_int.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ le_max_left _ _)).mpr hfNeg_int
  by_cases h_ac : Qtilde ≪ Pmod
  · have hpos_eq : (∫⁻ y, (if 0 < pTilde y ∧ p y ≤ 0 then ⊤
        else ENNReal.ofReal (max 0 (-(pTilde y * Real.log (p y))))) ∂ν) =
        ∫⁻ y, ENNReal.ofReal (max (0 : ℝ) (-(pTilde y * Real.log (p y)))) ∂ν :=
      lintegral_congr_ae <| ((ac_withDensity_iff hpT_meas hp_meas).mp h_ac).mono fun y hy ↦ by
        simp only [hy, ↓reduceIte]
    rw [crossEntropyEReal_def, hpos_eq]
    by_cases hK : InformationTheory.klDiv Qtilde Pmod = ⊤
    · suffices hIpos_top :
          ∫⁻ y, ENNReal.ofReal (max (0 : ℝ) (-(pTilde y * Real.log (p y)))) ∂ν = ⊤ by
        rw [hIpos_top, show InformationTheory.klDiv Qtilde Pmod = ⊤ from hK, EReal.coe_ennreal_top,
          ← EReal.coe_ennreal_toReal hIneg_ne_top, EReal.top_sub_coe, EReal.coe_add_top]
      by_contra hne
      have hfPos_int : Integrable (fun y ↦ max (0 : ℝ) (-(pTilde y * Real.log (p y)))) ν :=
        (lintegral_ofReal_ne_top_iff_integrable (measurable_const.max
          (hpT_meas.mul hp_meas.log).neg).stronglyMeasurable.aestronglyMeasurable
          (ae_of_all _ fun _ ↦ le_max_left _ _)).mp hne
      have hf_int : Integrable (fun y ↦ -(pTilde y * Real.log (p y))) ν :=
        (hfPos_int.sub hfNeg_int).congr (ae_of_all _ fun y ↦ by
          simpa using max_zero_sub_max_zero_neg (-(pTilde y * Real.log (p y))))
      have hh_int : Integrable (fun y ↦ pTilde y * Real.log (pTilde y) -
          pTilde y * Real.log (p y) + p y - pTilde y) ν := by
        convert (((hC_int.add hf_int).add (integrable_ofReal_eq_one hp_meas hp_nn hP_prob).1).sub
          (integrable_ofReal_eq_one hpT_meas hpT_nn hQ_prob).1) using 1
      exact ((lintegral_ofReal_ne_top_iff_integrable hh_int.aestronglyMeasurable
        (ae_nonneg_klIntegrand hpT_meas hp_meas hpT_nn hp_nn h_ac)).mpr hh_int)
        ((klDiv_withDensity_eq_lintegral
          hpT_meas hp_meas hpT_nn hp_nn hQ_prob hP_prob h_ac).symm.trans hK)
    · obtain ⟨hf_int, hreal⟩ := crossEntropy_finite_aux hpT_meas hp_meas hpT_nn hp_nn
        hQ_prob hP_prob hC_int h_ac hK
      have hfPos_int : Integrable (fun y ↦ max (0 : ℝ) (-(pTilde y * Real.log (p y)))) ν := by
        simpa [max_comm] using hf_int.pos_part
      have hIpos_ne_top :
          ∫⁻ y, ENNReal.ofReal (max (0 : ℝ) (-(pTilde y * Real.log (p y)))) ∂ν ≠ ⊤ :=
        (lintegral_ofReal_ne_top_iff_integrable hfPos_int.aestronglyMeasurable
          (ae_of_all _ fun _ ↦ le_max_left _ _)).mpr hfPos_int
      have hsub := posPart_sub_negPart_integral hf_int
      simp only [neg_neg, integral_neg] at hsub
      rw [← EReal.coe_ennreal_toReal hIpos_ne_top, ← EReal.coe_ennreal_toReal hIneg_ne_top,
        ← EReal.coe_sub, hsub, hreal, ← EReal.coe_ennreal_toReal hK, ← EReal.coe_add]
  · rw [InformationTheory.klDiv_of_not_ac h_ac, EReal.coe_ennreal_top, EReal.coe_add_top]
    let S : Set 𝒴 := {y | 0 < pTilde y ∧ p y ≤ 0}
    have hS : MeasurableSet S :=
      (measurableSet_lt measurable_const hpT_meas).inter (measurableSet_le hp_meas measurable_const)
    have hIpos_top : (∫⁻ y, (if 0 < pTilde y ∧ p y ≤ 0 then ⊤
        else ENNReal.ofReal (max 0 (-(pTilde y * Real.log (p y))))) ∂ν) = ⊤ := top_unique <| by
      calc ⊤ = ⊤ * ν S := (ENNReal.top_mul
            (by simpa [S, ae_iff] using (ac_withDensity_iff hpT_meas hp_meas).not.mp h_ac)).symm
        _ = ∫⁻ y, S.indicator (fun _ ↦ ⊤) y ∂ν := (lintegral_indicator_const hS ⊤).symm
        _ ≤ _ := lintegral_mono fun y ↦ by by_cases hy : y ∈ S <;> simp_all [S]
    rw [crossEntropyEReal_def, hIpos_top, EReal.coe_ennreal_top,
      ← EReal.coe_ennreal_toReal hIneg_ne_top, EReal.top_sub_coe]

include hpT_meas hp_meas hpT_nn hp_nn hQ_prob hP_prob hC_int in
/-- Finite real-valued conditional KL identity when $\widetilde{Q} \ll P$ and
$\log(\mathrm{d}\widetilde{Q}/\mathrm{d}P) \in L^1(\widetilde{Q})$. -/
theorem crossEntropy_eq_condEntropy_add_toReal_klDiv
    (h_ac : ν.withDensity (fun y ↦ ENNReal.ofReal (pTilde y)) ≪
      ν.withDensity (fun y ↦ ENNReal.ofReal (p y)))
    (h_int : Integrable (llr (ν.withDensity fun y ↦ ENNReal.ofReal (pTilde y))
        (ν.withDensity fun y ↦ ENNReal.ofReal (p y)))
      (ν.withDensity fun y ↦ ENNReal.ofReal (pTilde y))) :
    -∫ y, pTilde y * Real.log (p y) ∂ν = condEntropy ν pTilde + (InformationTheory.klDiv
      (ν.withDensity fun y ↦ ENNReal.ofReal (pTilde y))
      (ν.withDensity fun y ↦ ENNReal.ofReal (p y))).toReal :=
  (crossEntropy_finite_aux hpT_meas hp_meas hpT_nn hp_nn hQ_prob hP_prob hC_int h_ac
    (InformationTheory.klDiv_ne_top h_ac h_int)).2

end KLTheoremVars

end SingleMeasureKL

section PropKL

variable {Ω 𝒴 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒴]
  {P : Measure Ω} {ν : Measure 𝒴} [SigmaFinite ν] {m k : ℕ}
  {pTilde : Ω → 𝒴 → ℝ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ}
  {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
  (α : Ω → EuclideanSpace ℝ (Fin k))
  (hpT_meas : ∀ᵐ ω ∂P, Measurable (pTilde ω)) (hpT_nn : ∀ᵐ ω ∂P, ∀ y, 0 ≤ pTilde ω y)
  (hp_nn : ∀ y lam, 0 ≤ p y lam)
  (hP_prob : ∀ᵐ ω ∂P, ∫⁻ y, ENNReal.ofReal (p y (hatLambda (b ω) (H ω) (α ω))) ∂ν = 1)
  (hC_int : ∀ᵐ ω ∂P, Integrable (fun y ↦ pTilde ω y * Real.log (pTilde ω y)) ν)

include α hpT_meas hpT_nn hp_nn hP_prob hC_int in
/-- Extended-real conditional KL representation (`prop::kl_representation`) along random states. -/
theorem prop_kl_representation_ereal (hp_meas : ∀ lam, Measurable (fun y ↦ p y lam))
    (hQ_prob : ∀ᵐ ω ∂P, ∫⁻ y, ENNReal.ofReal (pTilde ω y) ∂ν = 1) :
    ∀ᵐ ω ∂P, crossEntropyEReal ν (pTilde ω) (fun y ↦ p y (hatLambda (b ω) (H ω) (α ω))) =
      (condEntropy ν (pTilde ω) : EReal) + (InformationTheory.klDiv
        (ν.withDensity fun y ↦ ENNReal.ofReal (pTilde ω y))
        (ν.withDensity fun y ↦ ENNReal.ofReal (p y (hatLambda (b ω) (H ω) (α ω)))) : EReal) := by
  filter_upwards [hpT_meas, hpT_nn, hQ_prob, hP_prob, hC_int] with ω hTm hTnn hQp hPp hCi
  exact crossEntropyEReal_eq_condEntropy_add_klDiv hTm
    (hp_meas (hatLambda (b ω) (H ω) (α ω))) hTnn (fun y ↦ hp_nn y _) hQp hPp hCi

section PropKLKernel

variable (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
  (hκ_dens : ∀ᵐ ω ∂P, κ ω = ν.withDensity fun y ↦ ENNReal.ofReal (pTilde ω y))
  (h_ac_int : ∀ᵐ ω ∂P,
    let Qtilde := ν.withDensity fun y ↦ ENNReal.ofReal (pTilde ω y)
    let Pmod := ν.withDensity fun y ↦ ENNReal.ofReal (p y (hatLambda (b ω) (H ω) (α ω)))
    Qtilde ≪ Pmod ∧ Integrable (llr Qtilde Pmod) Qtilde)

include α hpT_meas hpT_nn hp_nn hP_prob hC_int κ hκ_dens h_ac_int in
/-- Real-valued conditional KL representation for `condKernelLoss`. -/
theorem prop_kl_representation_kernel (hp_meas : ∀ lam, Measurable (fun y ↦ p y lam)) :
    ∀ᵐ ω ∂P, condKernelLoss κ p b H ω (α ω) = condEntropy ν (pTilde ω) +
      (InformationTheory.klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (pTilde ω y))
        (ν.withDensity fun y ↦ ENNReal.ofReal (p y (hatLambda (b ω) (H ω) (α ω))))).toReal := by
  filter_upwards [hκ_dens, hpT_meas, hpT_nn, hP_prob, hC_int, h_ac_int] with
    ω hκω hTm hTnn hPp hCi ⟨hac, hint⟩
  rw [condKernelLoss_def, hκω,
    TauCeti.Probability.integral_withDensity_ofReal hTm.aemeasurable (ae_of_all _ hTnn)]
  simp only [realizedLoss_def, smul_eq_mul, mul_neg, integral_neg]
  exact crossEntropy_eq_condEntropy_add_toReal_klDiv hTm
    (hp_meas (hatLambda (b ω) (H ω) (α ω))) hTnn (fun y ↦ hp_nn y _) (by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hκω, measure_univ])
    hPp hCi hac hint

include α hpT_meas hpT_nn hp_nn hP_prob hC_int κ hκ_dens h_ac_int in
/-- Conditional KL representation (`prop::kl_representation`) for
$\mathsf{E}_t[L_{t+1}(\alpha)]$. -/
theorem prop_kl_representation (ℱ : Filtration ℤ mΩ) (t : ℤ) [IsFiniteMeasure P]
    (yNext : Ω → 𝒴) (hyNext : Measurable yNext)
    (hκ_meas : ∀ s, MeasurableSet s → Measurable[ℱ t] (fun ω ↦ κ ω s))
    (hκ_cond : ∀ s, MeasurableSet s →
      P[(yNext ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P] fun ω ↦ (κ ω).real s)
    (hp : Measurable (Function.uncurry p)) (hb : StronglyMeasurable[ℱ t] b)
    (hH : Measurable[ℱ t] H) (hα : StronglyMeasurable[ℱ t] α)
    (hint : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (α ω)) P) :
    P[fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') (α ω') | ℱ t] =ᵐ[P]
      fun ω ↦ condEntropy ν (pTilde ω) + (InformationTheory.klDiv
        (ν.withDensity fun y ↦ ENNReal.ofReal (pTilde ω y))
        (ν.withDensity fun y ↦ ENNReal.ofReal (p y (hatLambda (b ω) (H ω) (α ω))))).toReal :=
  (condKernelLoss_ae_eq_condExp ℱ P t κ yNext hyNext hκ_meas hκ_cond α hp hb hH hα hint).symm.trans
    (prop_kl_representation_kernel α hpT_meas hpT_nn hp_nn hP_prob hC_int κ hκ_dens h_ac_int
      fun _ ↦ hp.comp (measurable_id.prodMk measurable_const))

end PropKLKernel

end PropKL

end KLRepresentation

section PositiveScalingInvariance

/-- Scaling the scalar loading vector by a nonzero scalar `c` and the gain by `c⁻¹` leaves the
post-observation state update `hatLambda` invariant. -/
theorem hatLambda_scalarLoading_smul_inv {m : ℕ} (b d : EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin 1)) {c : ℝ} (hc : c ≠ 0) :
    hatLambda b (scalarLoading (c • d)) (c⁻¹ • a) = hatLambda b (scalarLoading d) a := by
  ext i; simp [hatLambda_scalarLoading_apply, PiLp.smul_apply, smul_eq_mul]; field_simp

/-- Scaling the scalar loading vector by a nonzero scalar `c` and the gain by `c⁻¹` leaves the
realized predictive log-loss `realizedLoss` invariant. -/
theorem realizedLoss_scalarLoading_smul_inv {𝒴 : Type*} {m : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴) (b d : EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin 1)) {c : ℝ} (hc : c ≠ 0) :
    realizedLoss p yNext b (scalarLoading (c • d)) (c⁻¹ • a) =
      realizedLoss p yNext b (scalarLoading d) a := by
  simp [realizedLoss_def, hatLambda_scalarLoading_smul_inv b d a hc]

/-- Scaling the random scalar loading vector by a pathwise nonzero factor `c ω` and the gain by
`(c ω)⁻¹` leaves the conditional kernel loss `condKernelLoss` invariant. -/
theorem condKernelLoss_scalarLoading_smul_inv {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] {m : ℕ} (κ : Kernel Ω 𝒴) (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ)
    (b d : Ω → EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin 1)) (c : Ω → ℝ)
    (hc : ∀ ω, c ω ≠ 0) (ω : Ω) :
    condKernelLoss κ p b (fun ω' ↦ scalarLoading (c ω' • d ω')) ω ((c ω)⁻¹ • a) =
      condKernelLoss κ p b (fun ω' ↦ scalarLoading (d ω')) ω a :=
  integral_congr_ae (ae_of_all _ fun y ↦
    realizedLoss_scalarLoading_smul_inv p y (b ω) (d ω) a (hc ω))

/-- Coordinatewise rescaling of the diagonal loading vector by nonzero scalars `c j` and of the
gain coordinates by `(c j)⁻¹` leaves `hatLambda` invariant. -/
theorem hatLambda_diagLoading_coordScale {m : ℕ} (b d a : EuclideanSpace ℝ (Fin m))
    {c : Fin m → ℝ} (hc : ∀ j, c j ≠ 0) :
    hatLambda b (diagLoading (WithLp.toLp 2 fun j ↦ c j * d j))
      (WithLp.toLp 2 fun j ↦ (c j)⁻¹ * a j) = hatLambda b (diagLoading d) a := by
  ext i; simp [hatLambda_diagLoading_apply]; field_simp [hc i]

/-- Coordinatewise rescaling of the diagonal loading vector by nonzero scalars `c j` and of the
gain coordinates by `(c j)⁻¹` leaves `realizedLoss` invariant. -/
theorem realizedLoss_diagLoading_coordScale {𝒴 : Type*} {m : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴) (b d a : EuclideanSpace ℝ (Fin m))
    {c : Fin m → ℝ} (hc : ∀ j, c j ≠ 0) :
    realizedLoss p yNext b (diagLoading (WithLp.toLp 2 fun j ↦ c j * d j))
      (WithLp.toLp 2 fun j ↦ (c j)⁻¹ * a j) = realizedLoss p yNext b (diagLoading d) a := by
  simp [realizedLoss_def, hatLambda_diagLoading_coordScale b d a hc]

/-- Pathwise coordinatewise rescaling of the diagonal loading vector by nonzero scalars `c ω j`
and of the gain coordinates by `(c ω j)⁻¹` leaves `condKernelLoss` invariant. -/
theorem condKernelLoss_diagLoading_coordScale {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] {m : ℕ} (κ : Kernel Ω 𝒴) (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ)
    (b d : Ω → EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin m)) (c : Ω → Fin m → ℝ)
    (hc : ∀ ω j, c ω j ≠ 0) (ω : Ω) :
    condKernelLoss κ p b (fun ω' ↦ diagLoading (WithLp.toLp 2 fun j ↦ c ω' j * d ω' j)) ω
      (WithLp.toLp 2 fun j ↦ (c ω j)⁻¹ * a j) =
      condKernelLoss κ p b (fun ω' ↦ diagLoading (d ω')) ω a :=
  integral_congr_ae (ae_of_all _ fun y ↦
    realizedLoss_diagLoading_coordScale p y (b ω) (d ω) a (hc ω))

end PositiveScalingInvariance

end

end Papers.arxiv_2608_09218
