module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Liverani and Enrique Zuazua,
   "HYCO: A Formalism for Hybrid-Cooperative PDE Modelling", arXiv:2602.23859 (2026-05-12),
   https://arxiv.org/abs/2602.23859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   formalism, PDE models, and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23859.Formulation

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Hybrid-Cooperative Learning (HYCO): Alternating Optimization and Stopping Criterion

This module formalizes the HYCO alternating optimization algorithm and relative interaction-loss
stopping criterion from Sections 2.2 and 2.4 of Liverani and Zuazua (`arXiv:2602.23859`,
`2026-05-12`) on real Hilbert parameter spaces:

1. **HYCO alternating optimization**: physical and synthetic gradient updates (`hycoPhyUpdate`,
   `hycoSynUpdate`), the sequential Gauss–Seidel step (`hycoAltStep`), the unstopped trajectory
   (`hycoAltTrajectory`), and the bounded-budget early-stopping loop (`hycoAltStoppingTrajectory`).
2. **Exact-potential gradient alignment, smooth alternating descent, and linear convergence**:
   equality between each player's block gradient and the partial gradient of `totalLoss`
   (`gradient_playerOneLoss_eq_gradient_totalLoss`,
   `gradient_playerTwoLoss_eq_gradient_totalLoss`), quadratic sufficient decrease under
   `TauCeti.HasLipschitzGrad` (`totalLoss_hycoPhyUpdate_le`, `totalLoss_hycoSynUpdate_le`,
   `totalLoss_hycoAltStep_le`), trajectory monotonicity (`totalLoss_hycoAltTrajectory_antitone`,
   `totalLoss_hycoAltStoppingTrajectory_antitone`), finite-horizon gradient-norm telescoping bounds
   and asymptotic stationarity (`sum_norm_grad_hycoAltTrajectory_le`,
   `tendsto_norm_grad_hycoAltTrajectory_zero`), fixed-point stationarity, global optimality, and
   Nash-equilibrium characterizations (`hycoAltStep_eq_self_iff`,
   `isMinOn_totalLoss_of_hycoAltStep_eq_self`,
   `isCostNashEquilibrium_hyco_of_hycoAltStep_eq_self`), geometric contraction under strong
   convexity (`playerOneLoss_hycoPhyUpdate_sub_le`, `playerTwoLoss_hycoSynUpdate_sub_le`,
   `totalLoss_hycoAltStep_sub_le`, `totalLoss_hycoAltTrajectory_sub_le`,
   `tendsto_hycoAltTrajectory_of_strongConvexOn`), and a concrete spatial linear-model witness on
   `ℝ × ℝ` exhibiting exact geometric decay (`hyco_linear_model_geometric_decay_witness`).
3. **Relative interaction-loss stopping criterion**: the guarded relative discrepancy predicate
   `hycoRelStopping` (`0 < Lprev ∧ |Lnext - Lprev| / Lprev < ε`), its boolean counterpart
   `hycoRelStoppingBool` and iterate wrapper `hycoIntStopCond`, equivalence with
   `|Lnext - Lprev| < ε * Lprev` (`hycoRelStopping_iff_mul`), protection against totalized
   zero-division artifacts (`hycoRelStopping_zero_div_guard`), and eventual triggering and
   finite-step halting under convergence to a positive asymptotic interaction loss
   (`eventually_hycoRelStopping_of_tendsto`, `eventually_hycoIntStopCond_of_tendsto`,
   `exists_halt_hycoAltStoppingTrajectory_of_tendsto`).

## Main declarations

- **Alternating updates and trajectories**: `Papers.arxiv_2602_23859.hycoPhyUpdate`,
  `Papers.arxiv_2602_23859.hycoSynUpdate`, `Papers.arxiv_2602_23859.hycoAltStep`,
  `Papers.arxiv_2602_23859.hycoAltTrajectory`, `Papers.arxiv_2602_23859.hycoAltStoppingTrajectory`.
- **Potential alignment, smooth descent, and fixed points**:
  `Papers.arxiv_2602_23859.gradient_playerOneLoss_eq_gradient_totalLoss`,
  `Papers.arxiv_2602_23859.gradient_playerTwoLoss_eq_gradient_totalLoss`,
  `Papers.arxiv_2602_23859.totalLoss_hycoPhyUpdate_le`,
  `Papers.arxiv_2602_23859.totalLoss_hycoSynUpdate_le`,
  `Papers.arxiv_2602_23859.totalLoss_hycoAltStep_le`,
  `Papers.arxiv_2602_23859.totalLoss_hycoAltTrajectory_antitone`,
  `Papers.arxiv_2602_23859.totalLoss_hycoAltStoppingTrajectory_antitone`,
  `Papers.arxiv_2602_23859.sum_norm_grad_hycoAltTrajectory_le`,
  `Papers.arxiv_2602_23859.tendsto_norm_grad_hycoAltTrajectory_zero`,
  `Papers.arxiv_2602_23859.hycoAltStep_eq_self_iff`,
  `Papers.arxiv_2602_23859.isMinOn_totalLoss_of_hycoAltStep_eq_self`,
  `Papers.arxiv_2602_23859.isCostNashEquilibrium_hyco_of_hycoAltStep_eq_self`.
- **Linear convergence and witness**: `Papers.arxiv_2602_23859.playerOneLoss_hycoPhyUpdate_sub_le`,
  `Papers.arxiv_2602_23859.playerTwoLoss_hycoSynUpdate_sub_le`,
  `Papers.arxiv_2602_23859.hycoContractionRate`,
  `Papers.arxiv_2602_23859.totalLoss_hycoAltStep_sub_le`,
  `Papers.arxiv_2602_23859.totalLoss_hycoAltTrajectory_sub_le`,
  `Papers.arxiv_2602_23859.tendsto_hycoAltTrajectory_of_strongConvexOn`,
  `Papers.arxiv_2602_23859.hyco_linear_model_geometric_decay_witness`.
- **Stopping criterion**: `Papers.arxiv_2602_23859.hycoRelStopping`,
  `Papers.arxiv_2602_23859.hycoRelStoppingBool`, `Papers.arxiv_2602_23859.hycoIntStopCond`,
  `Papers.arxiv_2602_23859.hycoRelStopping_iff_mul`,
  `Papers.arxiv_2602_23859.hycoRelStopping_zero_div_guard`,
  `Papers.arxiv_2602_23859.eventually_hycoRelStopping_of_tendsto`,
  `Papers.arxiv_2602_23859.eventually_hycoIntStopCond_of_tendsto`,
  `Papers.arxiv_2602_23859.exists_halt_hycoAltStoppingTrajectory_of_tendsto`.

## Source correspondence

From `MAIN.tex` (`arXiv:2602.23859`):

- Algorithm 1: `hycoPhyUpdate`, `hycoSynUpdate`, `hycoAltStep`, `hycoAltTrajectory`,
  `hycoAltStoppingTrajectory`, `gradient_playerOneLoss_eq_gradient_totalLoss`,
  `gradient_playerTwoLoss_eq_gradient_totalLoss`, `totalLoss_hycoPhyUpdate_le`,
  `totalLoss_hycoSynUpdate_le`, `totalLoss_hycoAltStep_le`,
  `totalLoss_hycoAltTrajectory_antitone`, `totalLoss_hycoAltStoppingTrajectory_antitone`,
  `sum_norm_grad_hycoAltTrajectory_le`, `tendsto_norm_grad_hycoAltTrajectory_zero`,
  `hycoAltStep_eq_self_iff`, `isMinOn_totalLoss_of_hycoAltStep_eq_self`,
  `isCostNashEquilibrium_hyco_of_hycoAltStep_eq_self`, `playerOneLoss_hycoPhyUpdate_sub_le`,
  `playerTwoLoss_hycoSynUpdate_sub_le`, `hycoContractionRate`, `totalLoss_hycoAltStep_sub_le`,
  `totalLoss_hycoAltTrajectory_sub_le`, `tendsto_hycoAltTrajectory_of_strongConvexOn`,
  `hyco_linear_model_geometric_decay_witness`.
- Section 2.4, Eq. (2.5): `hycoRelStopping`, `hycoRelStoppingBool`, `hycoIntStopCond`,
  `hycoRelStopping_iff_mul`, `hycoRelStopping_zero_div_guard`,
  `eventually_hycoRelStopping_of_tendsto`, `eventually_hycoIntStopCond_of_tendsto`,
  `exists_halt_hycoAltStoppingTrajectory_of_tendsto`.
-/

public section

open Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2602_23859

/-! ### HYCO Alternating Optimization Updates and Trajectories -/

section Updates

section PhysicalUpdate

variable {X Y P S ι : Type*} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Physical-parameter gradient descent update for HYCO holding synthetic parameters `Θ` fixed:
`Λ - ηΛ • gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) Λ`. -/
noncomputable def hycoPhyUpdate (β ηΛ : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
    (regPhy : P → ℝ) (Λ : P) (Θ : S) : P :=
  Λ - ηΛ • gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) Λ

/-- Definitional expansion of `Papers.arxiv_2602_23859.hycoPhyUpdate`. -/
lemma hycoPhyUpdate_def (β ηΛ : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
    (regPhy : P → ℝ) (Λ : P) (Θ : S) :
    hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ =
      Λ - ηΛ • gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) Λ := by
  rfl

@[simp, grind =]
lemma hycoPhyUpdate_zero_step (β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
    (regPhy : P → ℝ) (Λ : P) (Θ : S) :
    hycoPhyUpdate β 0 μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ = Λ := by
  rw [hycoPhyUpdate_def, zero_smul, sub_zero]

end PhysicalUpdate

section SyntheticUpdate

variable {X Y P S ι : Type*} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

/-- Synthetic-parameter gradient descent update for HYCO holding physical parameters `Λ` fixed:
`Θ - ηΘ • gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ') Θ`. -/
noncomputable def hycoSynUpdate (α ηΘ : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
    (regSyn : S → ℝ) (Λ : P) (Θ : S) : S :=
  Θ - ηΘ • gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ') Θ

/-- Definitional expansion of `Papers.arxiv_2602_23859.hycoSynUpdate`. -/
lemma hycoSynUpdate_def (α ηΘ : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
    (regSyn : S → ℝ) (Λ : P) (Θ : S) :
    hycoSynUpdate α ηΘ μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ =
      Θ - ηΘ • gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ') Θ := by
  rfl

@[simp, grind =]
lemma hycoSynUpdate_zero_step (α : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
    (regSyn : S → ℝ) (Λ : P) (Θ : S) :
    hycoSynUpdate α 0 μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ = Θ := by
  rw [hycoSynUpdate_def, zero_smul, sub_zero]

end SyntheticUpdate

section AlternatingStepAndTrajectories

variable {X Y P S ι : Type*} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

/-- One Gauss–Seidel HYCO alternating optimization step: updates `Λ` to
`Λ' = hycoPhyUpdate ... p.1 p.2` and then updates `Θ` at the refreshed `Λ'`. -/
noncomputable def hycoAltStep (α β ηΛ ηΘ : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
    (regPhy : P → ℝ) (regSyn : S → ℝ) (p : P × S) : P × S :=
  let Λ' := hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy p.1 p.2
  (Λ', hycoSynUpdate α ηΘ μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ' p.2)

/-- Unstopped HYCO alternating optimization trajectory starting at `p₀ : P × S`. -/
noncomputable def hycoAltTrajectory (α β ηΛ ηΘ : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
    (regPhy : P → ℝ) (regSyn : S → ℝ) (p₀ : P × S) (k : ℕ) : P × S :=
  (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)^[k] p₀

/-- Bounded-budget HYCO alternating optimization trajectory with early stopping: runs at most `K`
iterations `k = 0, ..., K - 1`, computing `p_{k+1} = hycoAltStep ... p_k` and halting immediately
if `stopCond p_k p_{k+1} = true`. -/
noncomputable def hycoAltStoppingTrajectory (α β ηΛ ηΘ : ℝ)
    (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
    (regPhy : P → ℝ) (regSyn : S → ℝ) (stopCond : P × S → P × S → Bool) : P × S → ℕ → P × S
  | p₀, 0 => p₀
  | p₀, K + 1 =>
    let p₁ := hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀
    if stopCond p₀ p₁ then p₁
    else hycoAltStoppingTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn stopCond p₁ K

section TrajectoryLemmas

variable (α β ηΛ ηΘ : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
  (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
  (regPhy : P → ℝ) (regSyn : S → ℝ)

/-- Definitional expansion of `Papers.arxiv_2602_23859.hycoAltStep`. -/
lemma hycoAltStep_def (p : P × S) :
    hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p =
      (hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy p.1 p.2,
        hycoSynUpdate α ηΘ μ Ω uPhy uSyn obsX obsU ℓ regSyn
          (hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy p.1 p.2) p.2) := by rfl

@[simp, grind =]
lemma hycoAltStep_fst (p : P × S) :
    (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p).1 =
      hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy p.1 p.2 := by rfl

@[simp, grind =]
lemma hycoAltStep_snd (p : P × S) :
    (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p).2 =
      hycoSynUpdate α ηΘ μ Ω uPhy uSyn obsX obsU ℓ regSyn
        (hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy p.1 p.2) p.2 := by rfl

/-- Definitional expansion of `Papers.arxiv_2602_23859.hycoAltTrajectory`. -/
lemma hycoAltTrajectory_def (p₀ : P × S) (k : ℕ) :
    hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k =
      (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)^[k] p₀ := by rfl

@[simp, grind =]
lemma hycoAltTrajectory_zero (p₀ : P × S) :
    hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ 0 = p₀ := by rfl

@[simp, grind =]
lemma hycoAltTrajectory_succ (p₀ : P × S) (k : ℕ) :
    hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ (k + 1) =
      hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k) :=
  Function.iterate_succ_apply' _ k p₀

/-- Shift identity: `k + 1` steps from `p₀` equals `k` steps from `hycoAltStep ... p₀`. -/
lemma hycoAltTrajectory_succ_left (p₀ : P × S) (k : ℕ) :
    hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ (k + 1) =
      hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀) k :=
  Function.iterate_succ_apply _ k p₀

@[simp, grind =]
lemma hycoAltStoppingTrajectory_zero (stopCond : P × S → P × S → Bool) (p₀ : P × S) :
    hycoAltStoppingTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn stopCond p₀ 0 =
      p₀ := by rfl

/-- One-step recursion expansion of `Papers.arxiv_2602_23859.hycoAltStoppingTrajectory`. -/
@[simp, grind =]
lemma hycoAltStoppingTrajectory_succ (stopCond : P × S → P × S → Bool) (p₀ : P × S) (K : ℕ) :
    hycoAltStoppingTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        stopCond p₀ (K + 1) =
      let p₁ := hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀
      if stopCond p₀ p₁ then p₁
      else hycoAltStoppingTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        stopCond p₁ K := by rfl

/-- With budget `K = 1`, `hycoAltStoppingTrajectory` executes exactly one alternating step. -/
@[grind =]
theorem hycoAltStoppingTrajectory_one (stopCond : P × S → P × S → Bool) (p₀ : P × S) :
    hycoAltStoppingTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn stopCond p₀ 1 =
      hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ := by
  simp only [hycoAltStoppingTrajectory_succ, hycoAltStoppingTrajectory_zero, ite_self]

/-- With the constant-`false` stopping predicate, `hycoAltStoppingTrajectory` equals
`hycoAltTrajectory` for every budget `K`. -/
@[grind =]
theorem hycoAltStoppingTrajectory_false (p₀ : P × S) (K : ℕ) :
    hycoAltStoppingTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (fun _ _ ↦ false) p₀ K =
      hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ K := by
  induction K generalizing p₀ with
  | zero => rfl
  | succ K ih =>
    simp only [hycoAltStoppingTrajectory_succ, Bool.false_eq_true, ↓reduceIte, ih,
      hycoAltTrajectory_succ_left]

/-- If `stopCond` evaluates to `false` on all steps `0, ..., K - 1`, `hycoAltStoppingTrajectory`
at budget `K` equals `hycoAltTrajectory` at step `K`. -/
theorem hycoAltStoppingTrajectory_eq_of_forall_false
    {stopCond : P × S → P × S → Bool} {p₀ : P × S} {K : ℕ}
    (hfalse : ∀ k < K, stopCond
      (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k)
      (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ (k + 1)) = false) :
    hycoAltStoppingTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn stopCond p₀ K =
      hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ K := by
  induction K generalizing p₀ with
  | zero => rfl
  | succ K ih =>
    have h0 : stopCond p₀
        (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀) = false := by
      simpa using hfalse 0 (Nat.zero_lt_succ K)
    simp only [hycoAltStoppingTrajectory_succ, h0, Bool.false_eq_true, ↓reduceIte,
      hycoAltTrajectory_succ_left]
    refine ih fun k hk ↦ ?_
    have hk' := hfalse (k + 1) (Nat.add_lt_add_right hk 1)
    rwa [hycoAltTrajectory_succ_left, hycoAltTrajectory_succ_left] at hk'

/-- Early-halting characterization: if `k₀` is the first index where `stopCond` triggers, then for
every budget `K ≥ k₀ + 1`, `hycoAltStoppingTrajectory` returns `hycoAltTrajectory ... p₀ (k₀ + 1)`.
-/
theorem hycoAltStoppingTrajectory_eq_of_first_stop
    {stopCond : P × S → P × S → Bool} {p₀ : P × S} {k₀ K : ℕ}
    (hbefore : ∀ j < k₀, stopCond
      (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ j)
      (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ (j + 1)) = false)
    (htrig : stopCond
      (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k₀)
      (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ (k₀ + 1)) = true)
    (hK : k₀ + 1 ≤ K) :
    hycoAltStoppingTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn stopCond p₀ K =
      hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ (k₀ + 1) := by
  induction k₀ generalizing p₀ K with
  | zero =>
    cases K with
    | zero => omega
    | succ K =>
      have h0 : stopCond p₀
          (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀) = true := by
        simpa using htrig
      simp only [hycoAltStoppingTrajectory_succ, h0, ↓reduceIte, hycoAltTrajectory_succ,
        hycoAltTrajectory_zero]
  | succ k₀ ih =>
    cases K with
    | zero => omega
    | succ K =>
      have h0 : stopCond p₀
          (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀) = false := by
        simpa using hbefore 0 (Nat.zero_lt_succ k₀)
      simp only [hycoAltStoppingTrajectory_succ, h0, Bool.false_eq_true, ↓reduceIte]
      rw [hycoAltTrajectory_succ_left]
      refine ih (fun j hj ↦ ?_) ?_ (Nat.le_of_succ_le_succ hK)
      · have hj' := hbefore (j + 1) (Nat.add_lt_add_right hj 1)
        rwa [hycoAltTrajectory_succ_left, hycoAltTrajectory_succ_left] at hj'
      · rwa [hycoAltTrajectory_succ_left, hycoAltTrajectory_succ_left] at htrig

/-- Every stopped output at budget `K` is an unstopped iterate at some step `k ≤ K`. -/
theorem exists_le_hycoAltStoppingTrajectory_eq
    (stopCond : P × S → P × S → Bool) (p₀ : P × S) (K : ℕ) :
    ∃ k ≤ K,
      hycoAltStoppingTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn stopCond p₀ K =
        hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k := by
  induction K generalizing p₀ with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ K ih =>
    rw [hycoAltStoppingTrajectory_succ]
    dsimp only
    split_ifs
    · exact ⟨1, Nat.succ_le_succ (Nat.zero_le K),
        by rw [hycoAltTrajectory_succ, hycoAltTrajectory_zero]⟩
    · obtain ⟨k, hk, heq⟩ :=
        ih (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀)
      exact ⟨k + 1, Nat.succ_le_succ hk, by rw [heq, hycoAltTrajectory_succ_left]⟩

end TrajectoryLemmas

end AlternatingStepAndTrajectories

end Updates

/-! ### Gradient Potential Alignment and Smooth Alternating Descent -/

section PotentialAlignment

private lemma fderiv_const_add_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) :
    fderiv ℝ (fun y ↦ c + f y) x = fderiv ℝ f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (hf.hasFDerivAt.const_add c).fderiv
  · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c + f y) x :=
      fun h ↦ hf (by simpa using h.const_add (-c))
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf]

section PlayerOneAlignment

variable {X Y P S ι : Type*} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]
  (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
  (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
  (regPhy : P → ℝ) (regSyn : S → ℝ)

/-- Partial Fréchet-derivative alignment between `playerOneLoss` and `totalLoss`. -/
theorem hasFDerivAt_playerOneLoss_iff_hasFDerivAt_totalLoss
    [NormedAddCommGroup P] [NormedSpace ℝ P] (df : P →L[ℝ] ℝ) (Λ : P) (Θ : S) :
    HasFDerivAt (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) df Λ ↔
      HasFDerivAt
        (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) df Λ := by
  have heq : (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) =
      fun Λ' ↦ α * synLoss uSyn obsX obsU ℓ regSyn Θ +
        playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ :=
    funext fun Λ' ↦
      totalLoss_eq_add_playerOneLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn Λ' Θ
  rw [heq]
  exact ⟨fun h ↦ h.const_add _,
    fun h ↦ by simpa using h.const_add (-(α * synLoss uSyn obsX obsU ℓ regSyn Θ))⟩

/-- Exact potential gradient alignment for Player 1: on any real Hilbert space `P`, the gradient of
`playerOneLoss (·, Θ)` equals the physical block gradient of `totalLoss (·, Θ)` unconditionally. -/
theorem gradient_playerOneLoss_eq_gradient_totalLoss
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] (Λ : P) (Θ : S) :
    gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) Λ =
      gradient (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) Λ := by
  have heq : (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) =
      fun Λ' ↦ α * synLoss uSyn obsX obsU ℓ regSyn Θ +
        playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ :=
    funext fun Λ' ↦
      totalLoss_eq_add_playerOneLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn Λ' Θ
  apply (InnerProductSpace.toDual ℝ P).injective
  rw [toDual_gradient, toDual_gradient, heq, fderiv_const_add_real]

/-- Slice `HasLipschitzGrad` equivalence between `playerOneLoss` and `totalLoss`. -/
theorem hasLipschitzGrad_playerOneLoss_iff_totalLoss
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] (LΛ : ℝ) (Θ : S) (gΛ : P → P) :
    TauCeti.HasLipschitzGrad LΛ
        (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) gΛ ↔
      TauCeti.HasLipschitzGrad LΛ
        (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) gΛ := by
  simp only [TauCeti.hasLipschitzGrad_iff,
    hasFDerivAt_playerOneLoss_iff_hasFDerivAt_totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn]

end PlayerOneAlignment

section PlayerTwoAlignment

variable {X Y P S ι : Type*} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]
  (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
  (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
  (regPhy : P → ℝ) (regSyn : S → ℝ)

/-- Partial Fréchet-derivative alignment between `playerTwoLoss` and `totalLoss`. -/
theorem hasFDerivAt_playerTwoLoss_iff_hasFDerivAt_totalLoss
    [NormedAddCommGroup S] [NormedSpace ℝ S] (df : S →L[ℝ] ℝ) (Λ : P) (Θ : S) :
    HasFDerivAt (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ') df Θ ↔
      HasFDerivAt
        (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) df Θ := by
  have heq : (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) =
      fun Θ' ↦ β * phyLoss uPhy obsX obsU ℓ regPhy Λ +
        playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ' :=
    funext fun Θ' ↦
      totalLoss_eq_add_playerTwoLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn Λ Θ'
  rw [heq]
  exact ⟨fun h ↦ h.const_add _,
    fun h ↦ by simpa using h.const_add (-(β * phyLoss uPhy obsX obsU ℓ regPhy Λ))⟩

/-- Exact potential gradient alignment for Player 2: on any real Hilbert space `S`, the gradient of
`playerTwoLoss (Λ, ·)` equals the synthetic block gradient of `totalLoss (Λ, ·)` unconditionally.
-/
theorem gradient_playerTwoLoss_eq_gradient_totalLoss
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] (Λ : P) (Θ : S) :
    gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ') Θ =
      gradient (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) Θ := by
  have heq : (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) =
      fun Θ' ↦ β * phyLoss uPhy obsX obsU ℓ regPhy Λ +
        playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ' :=
    funext fun Θ' ↦
      totalLoss_eq_add_playerTwoLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn Λ Θ'
  apply (InnerProductSpace.toDual ℝ S).injective
  rw [toDual_gradient, toDual_gradient, heq, fderiv_const_add_real]

/-- Slice `HasLipschitzGrad` equivalence between `playerTwoLoss` and `totalLoss`. -/
theorem hasLipschitzGrad_playerTwoLoss_iff_totalLoss
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] (LΘ : ℝ) (Λ : P) (gΘ : S → S) :
    TauCeti.HasLipschitzGrad LΘ
        (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ') gΘ ↔
      TauCeti.HasLipschitzGrad LΘ
        (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) gΘ := by
  simp only [TauCeti.hasLipschitzGrad_iff,
    hasFDerivAt_playerTwoLoss_iff_hasFDerivAt_totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn]

end PlayerTwoAlignment

end PotentialAlignment

section SmoothDescentAndFixedPoints

private lemma tendsto_zero_of_add_sq_tendsto_zero {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (h : Tendsto (fun k ↦ a k ^ 2 + b k ^ 2) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  have ha2 := squeeze_zero (fun k ↦ sq_nonneg (a k))
    (fun k ↦ le_add_of_nonneg_right (sq_nonneg (b k))) h
  have hb2 := squeeze_zero (fun k ↦ sq_nonneg (b k))
    (fun k ↦ le_add_of_nonneg_left (sq_nonneg (a k))) h
  exact ⟨by simpa [Function.comp_def, Real.sqrt_sq (ha _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp ha2,
    by simpa [Function.comp_def, Real.sqrt_sq (hb _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hb2⟩

private lemma hasLipschitzGrad_gradient_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L f g) (x : E) : gradient f x = g x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, (h.hasFDerivAt x).fderiv]
  ext v
  simp

section SubstepDecrease

variable {X Y P S ι : Type*} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]
  {μ : MeasureTheory.Measure X} {Ω : Set X}
  {uPhy : P → X → Y} {uSyn : S → X → Y} {obsX : ι → X} {obsU : ι → Y}
  {ℓ : Y → Y → ℝ} {regPhy : P → ℝ} {regSyn : S → ℝ}

/-- One-step quadratic sufficient decrease of `totalLoss` under `hycoPhyUpdate` for an `LΛ`-smooth
physical slice (valid for all `ηΛ : ℝ`). -/
theorem totalLoss_hycoPhyUpdate_le
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {α β LΛ : ℝ} (ηΛ : ℝ) {gΛ : P → P} {Θ : S}
    (hSmoothΛ : TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) gΛ) (Λ : P) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ, Θ) ≤
      totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ) -
        ηΛ * (1 - LΛ * ηΛ / 2) *
          ‖gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) Λ‖ ^ 2 := by
  set d := gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) Λ
  have hd : gΛ Λ = d := by
    have hgrad := hasLipschitzGrad_gradient_eq hSmoothΛ Λ
    rw [← hgrad,
      ← gradient_playerOneLoss_eq_gradient_totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn]
  have hdesc := PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le hSmoothΛ Λ d ηΛ
  rw [hd, real_inner_self_eq_norm_sq] at hdesc
  rw [hycoPhyUpdate_def]; linarith

/-- One-step quadratic sufficient decrease of `totalLoss` under `hycoSynUpdate` for an `LΘ`-smooth
synthetic slice (valid for all `ηΘ : ℝ`). -/
theorem totalLoss_hycoSynUpdate_le
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    {α β LΘ : ℝ} (ηΘ : ℝ) {gΘ : S → S} {Λ : P}
    (hSmoothΘ : TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) gΘ) (Θ : S) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (Λ, hycoSynUpdate α ηΘ μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ) ≤
      totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ) -
        ηΘ * (1 - LΘ * ηΘ / 2) *
          ‖gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ') Θ‖ ^ 2 := by
  set d := gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ') Θ
  have hd : gΘ Θ = d := by
    have hgrad := hasLipschitzGrad_gradient_eq hSmoothΘ Θ
    rw [← hgrad,
      ← gradient_playerTwoLoss_eq_gradient_totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn]
  have hdesc := PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le hSmoothΘ Θ d ηΘ
  rw [hd, real_inner_self_eq_norm_sq] at hdesc
  rw [hycoSynUpdate_def]; linarith

end SubstepDecrease

section FixedPointChar

variable {X Y P S ι : Type*} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

/-- Fixed-point characterization of `hycoAltStep`: for `0 < ηΛ` and `0 < ηΘ`, `(Λ, Θ)` is fixed by
`hycoAltStep` if and only if both players' block gradients vanish at `(Λ, Θ)`. -/
theorem hycoAltStep_eq_self_iff {ηΛ ηΘ : ℝ} (hηΛ : 0 < ηΛ) (hηΘ : 0 < ηΘ)
    (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ)
    (regPhy : P → ℝ) (regSyn : S → ℝ) (Λ : P) (Θ : S) :
    hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ) = (Λ, Θ) ↔
      gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) Λ = 0 ∧
        gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ') Θ = 0 := by
  rw [hycoAltStep_def, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    rw [hycoPhyUpdate_def, sub_eq_self, smul_eq_zero, or_iff_right hηΛ.ne'] at h1
    rw [hycoSynUpdate_def, sub_eq_self, smul_eq_zero, or_iff_right hηΘ.ne'] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hp : hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ = Λ := by
      rw [hycoPhyUpdate_def, h1, smul_zero, sub_zero]
    exact ⟨hp, by rw [hp, hycoSynUpdate_def, h2, smul_zero, sub_zero]⟩

end FixedPointChar

section FullStepAndTrajectory

variable {X Y P S ι : Type*} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  {μ : MeasureTheory.Measure X} {Ω : Set X}
  {uPhy : P → X → Y} {uSyn : S → X → Y} {obsX : ι → X} {obsU : ι → Y}
  {ℓ : Y → Y → ℝ} {regPhy : P → ℝ} {regSyn : S → ℝ}

/-- Full Gauss–Seidel step sufficient decrease of `totalLoss` under `hycoAltStep`. -/
theorem totalLoss_hycoAltStep_le {α β LΛ LΘ : ℝ} (ηΛ ηΘ : ℝ)
    {gΛ : P → P} {gΘ : S → S} {p : P × S}
    (hSmoothΛ : TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', p.2)) gΛ)
    (hSmoothΘ : TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy p.1 p.2, Θ')) gΘ) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p) ≤
      totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p -
        ηΛ * (1 - LΛ * ηΛ / 2) *
          ‖gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' p.2) p.1‖ ^ 2 -
        ηΘ * (1 - LΘ * ηΘ / 2) *
          ‖gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn
            (hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy p.1 p.2) Θ') p.2‖ ^ 2 := by
  have h1 := totalLoss_hycoPhyUpdate_le ηΛ hSmoothΛ p.1
  have h2 := totalLoss_hycoSynUpdate_le ηΘ hSmoothΘ p.2
  rw [Prod.mk.eta] at h1
  rw [hycoAltStep_def]
  linarith

/-- Monotonic potential nonincrease for a single `hycoAltStep` when `0 ≤ ηΛ`, `LΛ * ηΛ ≤ 2`,
`0 ≤ ηΘ`, and `LΘ * ηΘ ≤ 2`. -/
theorem totalLoss_hycoAltStep_le_self {α β LΛ LΘ ηΛ ηΘ : ℝ} (hηΛ : 0 ≤ ηΛ) (hLηΛ : LΛ * ηΛ ≤ 2)
    (hηΘ : 0 ≤ ηΘ) (hLηΘ : LΘ * ηΘ ≤ 2) {gΛ : P → P} {gΘ : S → S} {p : P × S}
    (hSmoothΛ : TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', p.2)) gΛ)
    (hSmoothΘ : TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy p.1 p.2, Θ')) gΘ) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p) ≤
      totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p := by
  have hstep := totalLoss_hycoAltStep_le ηΛ ηΘ hSmoothΛ hSmoothΘ
  have h1 : 0 ≤ ηΛ * (1 - LΛ * ηΛ / 2) *
      ‖gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' p.2) p.1‖ ^ 2 :=
    mul_nonneg (mul_nonneg hηΛ (by linarith)) (sq_nonneg _)
  have h2 : 0 ≤ ηΘ * (1 - LΘ * ηΘ / 2) *
      ‖gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn
        (hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy p.1 p.2) Θ') p.2‖ ^ 2 :=
    mul_nonneg (mul_nonneg hηΘ (by linarith)) (sq_nonneg _)
  linarith

/-- Multi-step monotonicity: `totalLoss` is antitone along `hycoAltTrajectory` under `(LΛ, LΘ)`
block smoothness and `0 ≤ ηΛ`, `LΛ * ηΛ ≤ 2`, `0 ≤ ηΘ`, `LΘ * ηΘ ≤ 2`. -/
theorem totalLoss_hycoAltTrajectory_antitone {α β LΛ LΘ ηΛ ηΘ : ℝ} (hηΛ : 0 ≤ ηΛ)
    (hLηΛ : LΛ * ηΛ ≤ 2) (hηΘ : 0 ≤ ηΘ) (hLηΘ : LΘ * ηΘ ≤ 2) {gΛ : S → P → P} {gΘ : P → S → S}
    (hSmoothΛ : ∀ Θ : S, TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) (gΛ Θ))
    (hSmoothΘ : ∀ Λ : P, TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) (gΘ Λ))
    (p₀ : P × S) :
    Antitone (fun k ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
      (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [hycoAltTrajectory_succ]
    exact totalLoss_hycoAltStep_le_self hηΛ hLηΛ hηΘ hLηΘ (hSmoothΛ _) (hSmoothΘ _)

/-- Multi-step monotonicity of `totalLoss` in the iteration budget `K` along
`hycoAltStoppingTrajectory`. -/
theorem totalLoss_hycoAltStoppingTrajectory_antitone {α β LΛ LΘ ηΛ ηΘ : ℝ} (hηΛ : 0 ≤ ηΛ)
    (hLηΛ : LΛ * ηΛ ≤ 2) (hηΘ : 0 ≤ ηΘ) (hLηΘ : LΘ * ηΘ ≤ 2) {gΛ : S → P → P} {gΘ : P → S → S}
    (hSmoothΛ : ∀ Θ : S, TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) (gΛ Θ))
    (hSmoothΘ : ∀ Λ : P, TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) (gΘ Λ))
    (stopCond : P × S → P × S → Bool) (p₀ : P × S) :
    Antitone (fun K ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
      (hycoAltStoppingTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        stopCond p₀ K)) := by
  refine antitone_nat_of_succ_le fun K ↦ ?_
  induction K generalizing p₀ with
  | zero =>
    rw [hycoAltStoppingTrajectory_one, hycoAltStoppingTrajectory_zero]
    exact totalLoss_hycoAltStep_le_self hηΛ hLηΛ hηΘ hLηΘ (hSmoothΛ _) (hSmoothΘ _)
  | succ K ih =>
    rw [hycoAltStoppingTrajectory_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p₀ (K + 1),
      hycoAltStoppingTrajectory_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p₀ K]
    dsimp only
    split_ifs
    · exact le_rfl
    · exact ih _

/-- Exact telescoping bound on the weighted squared player-gradient norms over `K` iterations. -/
theorem sum_weighted_norm_grad_hycoAltTrajectory_le {α β LΛ LΘ : ℝ} (ηΛ ηΘ : ℝ)
    {gΛ : S → P → P} {gΘ : P → S → S}
    (hSmoothΛ : ∀ Θ : S, TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) (gΛ Θ))
    (hSmoothΘ : ∀ Λ : P, TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) (gΘ Λ))
    (p₀ : P × S) (K : ℕ) :
    ∑ k ∈ Finset.range K,
      (ηΛ * (1 - LΛ * ηΛ / 2) *
          ‖gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ'
            (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).2)
            (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).1‖ ^ 2 +
        ηΘ * (1 - LΘ * ηΘ / 2) *
          ‖gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn
            (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ (k + 1)).1 Θ')
            (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).2‖ ^ 2) ≤
      totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ -
        totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
          (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    set zK := hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ K
    have hstep := totalLoss_hycoAltStep_le ηΛ ηΘ (p := zK) (hSmoothΛ zK.2) (hSmoothΘ _)
    have hf : (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ (K + 1)).1 =
        hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy zK.1 zK.2 := by
      rw [hycoAltTrajectory_succ, hycoAltStep_fst]
    rw [hf, hycoAltTrajectory_succ]
    linarith

/-- Finite-horizon telescoping bound on the unweighted squared player-gradient norms along
`hycoAltTrajectory` when `0 < ηΛ`, `LΛ * ηΛ < 2`, `0 < ηΘ`, `LΘ * ηΘ < 2`. -/
theorem sum_norm_grad_hycoAltTrajectory_le {α β LΛ LΘ ηΛ ηΘ : ℝ} (hηΛ : 0 < ηΛ)
    (hLηΛ : LΛ * ηΛ < 2) (hηΘ : 0 < ηΘ) (hLηΘ : LΘ * ηΘ < 2) {gΛ : S → P → P} {gΘ : P → S → S}
    (hSmoothΛ : ∀ Θ : S, TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) (gΛ Θ))
    (hSmoothΘ : ∀ Λ : P, TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) (gΘ Λ))
    (p₀ : P × S) (K : ℕ) :
    ∑ k ∈ Finset.range K,
      (‖gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ'
          (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).2)
          (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).1‖ ^ 2 +
        ‖gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn
          (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ (k + 1)).1 Θ')
          (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).2‖ ^ 2) ≤
      (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ -
        totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
          (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ K)) /
        min (ηΛ * (1 - LΛ * ηΛ / 2)) (ηΘ * (1 - LΘ * ηΘ / 2)) := by
  set c₁ := ηΛ * (1 - LΛ * ηΛ / 2)
  set c₂ := ηΘ * (1 - LΘ * ηΘ / 2)
  have hcmin : 0 < min c₁ c₂ := lt_min (mul_pos hηΛ (by linarith)) (mul_pos hηΘ (by linarith))
  rw [le_div_iff₀ hcmin, Finset.sum_mul]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
    (sum_weighted_norm_grad_hycoAltTrajectory_le ηΛ ηΘ hSmoothΛ hSmoothΘ p₀ K)
  have hle1 : min c₁ c₂ ≤ ηΛ * (1 - LΛ * ηΛ / 2) := min_le_left c₁ c₂
  have hle2 : min c₁ c₂ ≤ ηΘ * (1 - LΘ * ηΘ / 2) := min_le_right c₁ c₂
  nlinarith [sq_nonneg ‖gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ'
      (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).2)
      (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).1‖,
    sq_nonneg ‖gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn
      (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ (k + 1)).1 Θ')
      (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).2‖]

/-- Asymptotic stationarity of `hycoAltTrajectory`: when `totalLoss` is bounded below and step
sizes satisfy `0 < ηΛ`, `LΛ * ηΛ < 2`, `0 < ηΘ`, `LΘ * ηΘ < 2`, both block player gradients
converge to `0` in norm as `k → ∞`. -/
theorem tendsto_norm_grad_hycoAltTrajectory_zero {α β LΛ LΘ ηΛ ηΘ L_low : ℝ} (hηΛ : 0 < ηΛ)
    (hLηΛ : LΛ * ηΛ < 2) (hηΘ : 0 < ηΘ) (hLηΘ : LΘ * ηΘ < 2) {gΛ : S → P → P} {gΘ : P → S → S}
    (hSmoothΛ : ∀ Θ : S, TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) (gΛ Θ))
    (hSmoothΘ : ∀ Λ : P, TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) (gΘ Λ))
    (hlow : ∀ p : P × S, L_low ≤ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p)
    (p₀ : P × S) :
    Tendsto (fun k ↦
      ‖gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ'
        (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).2)
        (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).1‖)
      atTop (𝓝 0) ∧
    Tendsto (fun k ↦
      ‖gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn
        (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ (k + 1)).1 Θ')
        (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).2‖)
      atTop (𝓝 0) := by
  set z := hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀
  set a : ℕ → ℝ := fun k ↦
    ‖gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' (z k).2) (z k).1‖
  set b : ℕ → ℝ := fun k ↦
    ‖gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn (z (k + 1)).1 Θ')
      (z k).2‖
  set c := min (ηΛ * (1 - LΛ * ηΛ / 2)) (ηΘ * (1 - LΘ * ηΘ / 2))
  have hc : 0 < c := lt_min (mul_pos hηΛ (by linarith)) (mul_pos hηΘ (by linarith))
  have hsum : Summable (fun k ↦ a k ^ 2 + b k ^ 2) := by
    refine summable_of_sum_range_le
      (c := (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ - L_low) / c)
      (fun _ ↦ by positivity) fun K ↦ ?_
    refine (sum_norm_grad_hycoAltTrajectory_le hηΛ hLηΛ hηΘ hLηΘ hSmoothΛ hSmoothΘ p₀ K).trans ?_
    exact div_le_div_of_nonneg_right (by linarith [hlow (z K)]) hc.le
  exact tendsto_zero_of_add_sq_tendsto_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hsum.tendsto_atTop_zero

/-- Global optimality of fixed points of `hycoAltStep` under joint convexity and differentiability
of `totalLoss`. -/
theorem isMinOn_totalLoss_of_hycoAltStep_eq_self {α β ηΛ ηΘ : ℝ} (hηΛ : 0 < ηΛ) (hηΘ : 0 < ηΘ)
    {ΛStar : P} {ΘStar : S}
    (hconv : ConvexOn ℝ Set.univ (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn))
    (hdiff : DifferentiableAt ℝ
      (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn) (ΛStar, ΘStar))
    (hfix : hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (ΛStar, ΘStar) =
      (ΛStar, ΘStar)) :
    IsMinOn (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn) Set.univ (ΛStar, ΘStar) := by
  obtain ⟨hg1, hg2⟩ := (hycoAltStep_eq_self_iff hηΛ hηΘ α β μ Ω uPhy uSyn obsX obsU ℓ
    regPhy regSyn ΛStar ΘStar).mp hfix
  rw [gradient_playerOneLoss_eq_gradient_totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ
    regPhy regSyn] at hg1
  rw [gradient_playerTwoLoss_eq_gradient_totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ
    regPhy regSyn] at hg2
  set df := fderiv ℝ (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn) (ΛStar, ΘStar)
  have hdf : HasFDerivAt (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
      df (ΛStar, ΘStar) := hdiff.hasFDerivAt
  have hd1 : fderiv ℝ (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', ΘStar))
      ΛStar = df.comp (ContinuousLinearMap.inl ℝ P S) :=
    (hdf.comp ΛStar (hasFDerivAt_prodMk_left ΛStar ΘStar)).fderiv
  have hd2 : fderiv ℝ (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (ΛStar, Θ'))
      ΘStar = df.comp (ContinuousLinearMap.inr ℝ P S) :=
    (hdf.comp ΘStar (hasFDerivAt_prodMk_right ΛStar ΘStar)).fderiv
  have hf1 : df.comp (ContinuousLinearMap.inl ℝ P S) = 0 := by
    rw [← hd1, ← toDual_gradient, hg1, map_zero]
  have hf2 : df.comp (ContinuousLinearMap.inr ℝ P S) = 0 := by
    rw [← hd2, ← toDual_gradient, hg2, map_zero]
  have hdf0 : df = 0 := by
    ext v
    · simpa using DFunLike.congr_fun hf1 v
    · simpa using DFunLike.congr_fun hf2 v
  intro p _
  have hsc := (strongConvexOn_zero.2 hconv).add_add_le_of_hasFDerivWithinAt
    (Set.mem_univ (ΛStar, ΘStar)) (Set.mem_univ p) hdf.hasFDerivWithinAt
  simp only [hdf0, zero_apply, add_zero, zero_div, zero_mul] at hsc
  exact hsc

end FullStepAndTrajectory

section NashFixedPoints

universe u

variable {X Y ι : Type*} {P S : Type u} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  {μ : MeasureTheory.Measure X} {Ω : Set X}
  {uPhy : P → X → Y} {uSyn : S → X → Y} {obsX : ι → X} {obsU : ι → Y}
  {ℓ : Y → Y → ℝ} {regPhy : P → ℝ} {regSyn : S → ℝ}

/-- Every fixed point of `hycoAltStep` (`0 < ηΛ`, `0 < ηΘ`) at a differentiable point of a jointly
convex `totalLoss` is a HYCO cost-minimization Nash equilibrium. -/
theorem isCostNashEquilibrium_hyco_of_hycoAltStep_eq_self {α β ηΛ ηΘ : ℝ} (hηΛ : 0 < ηΛ)
    (hηΘ : 0 < ηΘ) {ΛStar : P} {ΘStar : S}
    (hconv : ConvexOn ℝ Set.univ (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn))
    (hdiff : DifferentiableAt ℝ
      (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn) (ΛStar, ΘStar))
    (hfix : hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (ΛStar, ΘStar) =
      (ΛStar, ΘStar)) :
    GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
      (hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
      ((hycoEquivProd P S).symm (ΛStar, ΘStar)) :=
  isCostNashEquilibrium_hyco_of_isMinOn
    (isMinOn_totalLoss_of_hycoAltStep_eq_self hηΛ hηΘ hconv hdiff hfix)

/-- Converse stationarity: every HYCO cost-minimization Nash equilibrium is fixed by `hycoAltStep`
for any learning rates `ηΛ, ηΘ : ℝ`. -/
theorem hycoAltStep_eq_self_of_isCostNashEquilibrium (α β ηΛ ηΘ : ℝ) {ΛStar : P} {ΘStar : S}
    (hne : GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
      (hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
      ((hycoEquivProd P S).symm (ΛStar, ΘStar))) :
    hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (ΛStar, ΘStar) =
      (ΛStar, ΘStar) := by
  obtain ⟨hminPhy, hminSyn⟩ :=
    (isCostNashEquilibrium_hyco_iff α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn ΛStar ΘStar).mp hne
  have hlocPhy : IsLocalMin
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', ΘStar)) ΛStar :=
    Eventually.of_forall fun Λ' ↦ hminPhy (Set.mem_univ Λ')
  have hlocSyn : IsLocalMin
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (ΛStar, Θ')) ΘStar :=
    Eventually.of_forall fun Θ' ↦ hminSyn (Set.mem_univ Θ')
  have hg1 : gradient (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' ΘStar) ΛStar =
      0 := by
    rw [gradient_playerOneLoss_eq_gradient_totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn]
    apply (InnerProductSpace.toDual ℝ P).injective
    rw [toDual_gradient, map_zero, hlocPhy.fderiv_eq_zero]
  have hg2 : gradient (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn ΛStar Θ') ΘStar =
      0 := by
    rw [gradient_playerTwoLoss_eq_gradient_totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn]
    apply (InnerProductSpace.toDual ℝ S).injective
    rw [toDual_gradient, map_zero, hlocSyn.fderiv_eq_zero]
  have hp : hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy ΛStar ΘStar = ΛStar := by
    rw [hycoPhyUpdate_def, hg1, smul_zero, sub_zero]
  rw [hycoAltStep_def, hp, hycoSynUpdate_def, hg2, smul_zero, sub_zero]

end NashFixedPoints

end SmoothDescentAndFixedPoints

/-! ### Linear Convergence of Strongly Convex HYCO Alternating Optimization -/

section LinearConvergence

private lemma pl_ineq_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℝ} (hm : 0 < m) {f : E → ℝ} {gx x y : E}
    (hf : StrongConvexOn Set.univ m f) (hd : HasFDerivAt f (innerSL ℝ gx) x) :
    2 * m * (f x - f y) ≤ ‖gx‖ ^ 2 := by
  have hsc := hf.add_inner_add_half_le_of_hasFDerivAt (g := fun _ ↦ gx) hd y
  have hmul := mul_le_mul_of_nonneg_left hsc (by positivity : (0 : ℝ) ≤ 2 * m)
  have hsq : 0 ≤ ‖m • (y - x) + gx‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hm.le, real_inner_smul_left,
    real_inner_comm gx (y - x), mul_pow] at hsq
  linarith

section SliceLinearContraction

variable {X Y P S ι : Type*} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]
  {μ : MeasureTheory.Measure X} {Ω : Set X}
  {uPhy : P → X → Y} {uSyn : S → X → Y} {obsX : ι → X} {obsU : ι → Y} {ℓ : Y → Y → ℝ}

/-- Single-step best-response gap contraction for `hycoPhyUpdate` when `playerOneLoss (·, Θ)` is
`mΛ`-strongly convex (`0 < mΛ`) and `LΛ`-smooth (`0 ≤ ηΛ`, `LΛ * ηΛ ≤ 2`). -/
theorem playerOneLoss_hycoPhyUpdate_sub_le
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {β mΛ LΛ ηΛ : ℝ} (hmΛ : 0 < mΛ) (hηΛ : 0 ≤ ηΛ) (hLηΛ : LΛ * ηΛ ≤ 2)
    {regPhy : P → ℝ} {gΛ : P → P} {Λ ΛStar : P} {Θ : S}
    (hconv : StrongConvexOn Set.univ mΛ
      (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ))
    (hsmooth : TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) gΛ) :
    playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy
        (hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ) Θ -
      playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy ΛStar Θ ≤
      (1 - 2 * mΛ * ηΛ * (1 - LΛ * ηΛ / 2)) *
        (playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ -
          playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy ΛStar Θ) := by
  have hsmoothTot : TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss 0 β μ Ω uPhy uSyn obsX obsU ℓ regPhy (fun _ ↦ 0) (Λ', Θ)) gΛ :=
    (hasLipschitzGrad_playerOneLoss_iff_totalLoss 0 β μ Ω uPhy uSyn obsX obsU ℓ
      regPhy (fun _ ↦ 0) LΛ Θ gΛ).mp hsmooth
  have hdesc := totalLoss_hycoPhyUpdate_le ηΛ hsmoothTot Λ
  simp only [totalLoss_eq_add_playerOneLoss 0 β, zero_mul, zero_add] at hdesc
  have hpl := pl_ineq_of_strongConvexOn hmΛ hconv (hsmooth.hasFDerivAt Λ) (y := ΛStar)
  rw [← hasLipschitzGrad_gradient_eq hsmooth Λ] at hpl
  have hmul := mul_le_mul_of_nonneg_left hpl (mul_nonneg hηΛ (by linarith : 0 ≤ 1 - LΛ * ηΛ / 2))
  linarith

/-- Single-step best-response gap contraction for `hycoSynUpdate` when `playerTwoLoss (Λ, ·)` is
`mΘ`-strongly convex (`0 < mΘ`) and `LΘ`-smooth (`0 ≤ ηΘ`, `LΘ * ηΘ ≤ 2`). -/
theorem playerTwoLoss_hycoSynUpdate_sub_le
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    {α mΘ LΘ ηΘ : ℝ} (hmΘ : 0 < mΘ) (hηΘ : 0 ≤ ηΘ) (hLηΘ : LΘ * ηΘ ≤ 2)
    {regSyn : S → ℝ} {gΘ : S → S} {Λ : P} {Θ ΘStar : S}
    (hconv : StrongConvexOn Set.univ mΘ
      (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ'))
    (hsmooth : TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ') gΘ) :
    playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ
        (hycoSynUpdate α ηΘ μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ) -
      playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ ΘStar ≤
      (1 - 2 * mΘ * ηΘ * (1 - LΘ * ηΘ / 2)) *
        (playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ -
          playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ ΘStar) := by
  have hsmoothTot : TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α 0 μ Ω uPhy uSyn obsX obsU ℓ (fun _ ↦ 0) regSyn (Λ, Θ')) gΘ :=
    (hasLipschitzGrad_playerTwoLoss_iff_totalLoss α 0 μ Ω uPhy uSyn obsX obsU ℓ
      (fun _ ↦ 0) regSyn LΘ Λ gΘ).mp hsmooth
  have hdesc := totalLoss_hycoSynUpdate_le ηΘ hsmoothTot Θ
  simp only [totalLoss_eq_add_playerTwoLoss α 0, zero_mul, zero_add] at hdesc
  have hpl := pl_ineq_of_strongConvexOn hmΘ hconv (hsmooth.hasFDerivAt Θ) (y := ΘStar)
  rw [← hasLipschitzGrad_gradient_eq hsmooth Θ] at hpl
  have hmul := mul_le_mul_of_nonneg_left hpl (mul_nonneg hηΘ (by linarith : 0 ≤ 1 - LΘ * ηΘ / 2))
  linarith

end SliceLinearContraction

section JointLinearContraction

/-- Explicit potential-gap contraction factor `1 - 2 * m / (2 * m + M)` for one Gauss–Seidel step
`hycoAltStep` on a jointly `m`-strongly convex potential with `(LΛ, LΘ)`-smooth slices. -/
noncomputable def hycoContractionRate (m LΛ LΘ ηΛ ηΘ : ℝ) : ℝ :=
  let cΛ := ηΛ * (1 - LΛ * ηΛ / 2)
  let cΘ := ηΘ * (1 - LΘ * ηΘ / 2)
  let M := max ((1 + LΛ * ηΛ) ^ 2 / cΛ) (1 / cΘ)
  1 - 2 * m / (2 * m + M)

/-- Definitional expansion of `Papers.arxiv_2602_23859.hycoContractionRate`. -/
lemma hycoContractionRate_def (m LΛ LΘ ηΛ ηΘ : ℝ) :
    hycoContractionRate m LΛ LΘ ηΛ ηΘ =
      1 - 2 * m / (2 * m +
        max ((1 + LΛ * ηΛ) ^ 2 / (ηΛ * (1 - LΛ * ηΛ / 2)))
          (1 / (ηΘ * (1 - LΘ * ηΘ / 2)))) := by
  rfl

/-- Strict positivity `0 < hycoContractionRate m LΛ LΘ ηΛ ηΘ` for `0 < m`, `0 < ηΛ`, `LΛ * ηΛ < 2`,
`0 < ηΘ`, `LΘ * ηΘ < 2`. -/
theorem hycoContractionRate_pos {m : ℝ} (hm : 0 < m) {LΛ LΘ ηΛ ηΘ : ℝ}
    (hηΛ : 0 < ηΛ) (hLηΛ : LΛ * ηΛ < 2) (hηΘ : 0 < ηΘ) (hLηΘ : LΘ * ηΘ < 2) :
    0 < hycoContractionRate m LΛ LΘ ηΛ ηΘ := by
  rw [hycoContractionRate_def]
  have hcΛ : 0 < ηΛ * (1 - LΛ * ηΛ / 2) := mul_pos hηΛ (by linarith)
  have hcΘ : 0 < ηΘ * (1 - LΘ * ηΘ / 2) := mul_pos hηΘ (by linarith)
  have hM : 0 < max ((1 + LΛ * ηΛ) ^ 2 / (ηΛ * (1 - LΛ * ηΛ / 2)))
      (1 / (ηΘ * (1 - LΘ * ηΘ / 2))) := (one_div_pos.mpr hcΘ).trans_le (le_max_right _ _)
  have hden : 0 < 2 * m + max ((1 + LΛ * ηΛ) ^ 2 / (ηΛ * (1 - LΛ * ηΛ / 2)))
      (1 / (ηΘ * (1 - LΘ * ηΘ / 2))) := by linarith
  rw [sub_pos, div_lt_one hden]
  linarith

/-- Strict contraction `hycoContractionRate m LΛ LΘ ηΛ ηΘ < 1` for `0 < m`, `0 < ηΛ`, `LΛ * ηΛ < 2`,
`0 < ηΘ`, `LΘ * ηΘ < 2`. -/
theorem hycoContractionRate_lt_one {m : ℝ} (hm : 0 < m) {LΛ LΘ ηΛ ηΘ : ℝ}
    (hηΛ : 0 < ηΛ) (hLηΛ : LΛ * ηΛ < 2) (hηΘ : 0 < ηΘ) (hLηΘ : LΘ * ηΘ < 2) :
    hycoContractionRate m LΛ LΘ ηΛ ηΘ < 1 := by
  rw [hycoContractionRate_def]
  have hcΛ : 0 < ηΛ * (1 - LΛ * ηΛ / 2) := mul_pos hηΛ (by linarith)
  have hcΘ : 0 < ηΘ * (1 - LΘ * ηΘ / 2) := mul_pos hηΘ (by linarith)
  have hM : 0 < max ((1 + LΛ * ηΛ) ^ 2 / (ηΛ * (1 - LΛ * ηΛ / 2)))
      (1 / (ηΘ * (1 - LΘ * ηΘ / 2))) := (one_div_pos.mpr hcΘ).trans_le (le_max_right _ _)
  have hquot : 0 < 2 * m / (2 * m + max ((1 + LΛ * ηΛ) ^ 2 / (ηΛ * (1 - LΛ * ηΛ / 2)))
      (1 / (ηΘ * (1 - LΘ * ηΘ / 2)))) := div_pos (by positivity) (by linarith)
  linarith

private lemma hasFDerivAt_withLp_of_slices {P S : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {F : P × S → ℝ} {g₁ : P} {g₂ : S} {Λ : P} {Θ : S}
    (hdiff : DifferentiableAt ℝ F (Λ, Θ))
    (hd₁ : HasFDerivAt (fun Λ' ↦ F (Λ', Θ)) (innerSL ℝ g₁) Λ)
    (hd₂ : HasFDerivAt (fun Θ' ↦ F (Λ, Θ')) (innerSL ℝ g₂) Θ) :
    HasFDerivAt (fun z : WithLp 2 (P × S) ↦ F (WithLp.ofLp z))
      (innerSL ℝ (WithLp.toLp 2 (g₁, g₂))) (WithLp.toLp 2 (Λ, Θ)) := by
  set df := fderiv ℝ F (Λ, Θ)
  have hdf : HasFDerivAt F df (Λ, Θ) := hdiff.hasFDerivAt
  have hu₁ : df.comp (ContinuousLinearMap.inl ℝ P S) = innerSL ℝ g₁ :=
    (hdf.comp Λ (hasFDerivAt_prodMk_left Λ Θ)).unique hd₁
  have hu₂ : df.comp (ContinuousLinearMap.inr ℝ P S) = innerSL ℝ g₂ :=
    (hdf.comp Θ (hasFDerivAt_prodMk_right Λ Θ)).unique hd₂
  let e : WithLp 2 (P × S) →L[ℝ] P × S :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ P S).toContinuousLinearMap
  refine (hdf.comp (WithLp.toLp 2 (Λ, Θ)) e.hasFDerivAt).congr_fderiv ?_
  ext w
  have hw : e w = ContinuousLinearMap.inl ℝ P S (WithLp.ofLp w).1 +
      ContinuousLinearMap.inr ℝ P S (WithLp.ofLp w).2 := by ext <;> simp [e]
  have h1 := DFunLike.congr_fun hu₁ (WithLp.ofLp w).1
  have h2 := DFunLike.congr_fun hu₂ (WithLp.ofLp w).2
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h1 h2 ⊢
  rw [hw, map_add, h1, h2, WithLp.prod_inner_apply]

variable {X Y P S ι : Type*} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  {μ : MeasureTheory.Measure X} {Ω : Set X}
  {uPhy : P → X → Y} {uSyn : S → X → Y} {obsX : ι → X} {obsU : ι → Y}
  {ℓ : Y → Y → ℝ} {regPhy : P → ℝ} {regSyn : S → ℝ}

/-- One-step linear contraction of `totalLoss p - totalLoss pStar` under `hycoAltStep` when
`totalLoss` is jointly `m`-strongly convex on `WithLp 2 (P × S)` (`0 < m`), differentiable, and
slice `(LΛ, LΘ)`-smooth. -/
theorem totalLoss_hycoAltStep_sub_le {α β m LΛ LΘ ηΛ ηΘ : ℝ} (hm : 0 < m)
    (hηΛ : 0 < ηΛ) (hLηΛ : LΛ * ηΛ < 2) (hηΘ : 0 < ηΘ) (hLηΘ : LΘ * ηΘ < 2)
    {gΛ : S → P → P} {gΘ : P → S → S}
    (hconv : StrongConvexOn Set.univ m (fun z : WithLp 2 (P × S) ↦
      totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (WithLp.ofLp z)))
    (hdiff : Differentiable ℝ (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn))
    (hSmoothΛ : ∀ Θ : S, TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) (gΛ Θ))
    (hSmoothΘ : ∀ Λ : P, TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) (gΘ Λ))
    (p pStar : P × S) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p) -
      totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn pStar ≤
      hycoContractionRate m LΛ LΘ ηΛ ηΘ *
        (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p -
          totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn pStar) := by
  set F := totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
  set Λ' := hycoPhyUpdate β ηΛ μ Ω uPhy uSyn obsX obsU ℓ regPhy p.1 p.2
  set p' := hycoAltStep α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p
  set cΛ := ηΛ * (1 - LΛ * ηΛ / 2)
  set cΘ := ηΘ * (1 - LΘ * ηΘ / 2)
  set M := max ((1 + LΛ * ηΛ) ^ 2 / cΛ) (1 / cΘ)
  have hcΛ : 0 < cΛ := mul_pos hηΛ (by linarith)
  have hcΘ : 0 < cΘ := mul_pos hηΘ (by linarith)
  have hM : 0 < M := (one_div_pos.mpr hcΘ).trans_le (le_max_right _ _)
  have hden : 0 < 2 * m + M := by linarith
  have hg₁_eq : gradient (fun x ↦ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy x p.2) p.1 =
      gΛ p.2 p.1 := by
    rw [gradient_playerOneLoss_eq_gradient_totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn,
      hasLipschitzGrad_gradient_eq (hSmoothΛ p.2)]
  have hg₂_eq : gradient (fun y ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ' y) p.2 =
      gΘ Λ' p.2 := by
    rw [gradient_playerTwoLoss_eq_gradient_totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn,
      hasLipschitzGrad_gradient_eq (hSmoothΘ Λ')]
  have hshift : ‖gΛ p.2 Λ'‖ ≤ (1 + LΛ * ηΛ) * ‖gΛ p.2 p.1‖ := by
    have hlip := (hSmoothΛ p.2).lipschitz Λ' p.1
    have hsub : Λ' - p.1 = -(ηΛ • gΛ p.2 p.1) := by
      dsimp only [Λ']; rw [hycoPhyUpdate_def, hg₁_eq]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hηΛ.le] at hlip
    linarith [norm_le_norm_sub_add (gΛ p.2 Λ') (gΛ p.2 p.1)]
  have hshift_sq : ‖gΛ p.2 Λ'‖ ^ 2 ≤ (1 + LΛ * ηΛ) ^ 2 * ‖gΛ p.2 p.1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hshift 2 |>.trans_eq (mul_pow _ _ 2)
  have hd_mid := hasFDerivAt_withLp_of_slices (hdiff (Λ', p.2))
    ((hSmoothΛ p.2).hasFDerivAt Λ') ((hSmoothΘ Λ').hasFDerivAt p.2)
  have hpl := pl_ineq_of_strongConvexOn hm hconv hd_mid (y := WithLp.toLp 2 pStar)
  rw [WithLp.prod_norm_sq_eq_of_L2] at hpl
  have hsyn_le : F p' ≤ F (Λ', p.2) := by
    have hs := totalLoss_hycoSynUpdate_le ηΘ (hSmoothΘ Λ') p.2
    have hnn : 0 ≤ cΘ *
        ‖gradient (fun y ↦ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ' y) p.2‖ ^ 2 :=
      mul_nonneg hcΘ.le (sq_nonneg _)
    dsimp only [p', Λ', F, cΘ] at hs hnn ⊢
    rw [hycoAltStep_def]
    linarith
  have hfull := totalLoss_hycoAltStep_le ηΛ ηΘ (p := p) (hSmoothΛ p.2) (hSmoothΘ Λ')
  rw [hg₁_eq, hg₂_eq] at hfull
  have hM1 : (1 + LΛ * ηΛ) ^ 2 ≤ M * cΛ := (div_le_iff₀ hcΛ).mp (le_max_left _ _)
  have hM2 : 1 ≤ M * cΘ := (div_le_iff₀ hcΘ).mp (le_max_right _ _)
  have hgrad_bound : ‖gΛ p.2 Λ'‖ ^ 2 + ‖gΘ Λ' p.2‖ ^ 2 ≤ M * (F p - F p') := by
    have hb1 : ‖gΛ p.2 Λ'‖ ^ 2 ≤ M * (cΛ * ‖gΛ p.2 p.1‖ ^ 2) :=
      hshift_sq.trans (by nlinarith [sq_nonneg ‖gΛ p.2 p.1‖])
    have hb2 : ‖gΘ Λ' p.2‖ ^ 2 ≤ M * (cΘ * ‖gΘ Λ' p.2‖ ^ 2) := by
      nlinarith [sq_nonneg ‖gΘ Λ' p.2‖]
    have hsum : cΛ * ‖gΛ p.2 p.1‖ ^ 2 + cΘ * ‖gΘ Λ' p.2‖ ^ 2 ≤ F p - F p' := by
      dsimp only [F, p', cΛ, cΘ] at hfull ⊢; linarith
    linarith [mul_le_mul_of_nonneg_left hsum hM.le]
  have hcomb : (2 * m + M) * (F p' - F pStar) ≤ M * (F p - F pStar) := by
    have h2m : 2 * m * (F p' - F pStar) ≤ 2 * m * (F (Λ', p.2) - F pStar) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    change 2 * m * (F (Λ', p.2) - F pStar) ≤ ‖gΛ p.2 Λ'‖ ^ 2 + ‖gΘ Λ' p.2‖ ^ 2 at hpl
    linarith
  have hrate : hycoContractionRate m LΛ LΘ ηΛ ηΘ = M / (2 * m + M) := by
    rw [hycoContractionRate_def]; dsimp only [M, cΛ, cΘ]; field_simp [hden.ne']; ring
  rw [hrate, div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith

/-- Multi-step geometric potential-gap decay along `hycoAltTrajectory` at rate
`(hycoContractionRate m LΛ LΘ ηΛ ηΘ) ^ k` (`0 < rate < 1`). -/
theorem totalLoss_hycoAltTrajectory_sub_le {α β m LΛ LΘ ηΛ ηΘ : ℝ} (hm : 0 < m)
    (hηΛ : 0 < ηΛ) (hLηΛ : LΛ * ηΛ < 2) (hηΘ : 0 < ηΘ) (hLηΘ : LΘ * ηΘ < 2)
    {gΛ : S → P → P} {gΘ : P → S → S}
    (hconv : StrongConvexOn Set.univ m (fun z : WithLp 2 (P × S) ↦
      totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (WithLp.ofLp z)))
    (hdiff : Differentiable ℝ (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn))
    (hSmoothΛ : ∀ Θ : S, TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) (gΛ Θ))
    (hSmoothΘ : ∀ Λ : P, TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) (gΘ Λ))
    (p₀ pStar : P × S) (k : ℕ) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k) -
      totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn pStar ≤
      (hycoContractionRate m LΛ LΘ ηΛ ηΘ) ^ k *
        (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ -
          totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn pStar) := by
  have hpos : 0 ≤ hycoContractionRate m LΛ LΘ ηΛ ηΘ :=
    (hycoContractionRate_pos hm hηΛ hLηΛ hηΘ hLηΘ).le
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hycoAltTrajectory_succ, pow_succ', mul_assoc]
    exact (totalLoss_hycoAltStep_sub_le hm hηΛ hLηΛ hηΘ hLηΘ hconv hdiff hSmoothΛ hSmoothΘ _
      pStar).trans (mul_le_mul_of_nonneg_left ih hpos)

/-- Parameter-space geometric decay and convergence `hycoAltTrajectory ... p₀ → pStar` under joint
`m`-strong convexity and `(LΛ, LΘ)`-smooth slices. -/
theorem tendsto_hycoAltTrajectory_of_strongConvexOn {α β m LΛ LΘ ηΛ ηΘ : ℝ} (hm : 0 < m)
    (hηΛ : 0 < ηΛ) (hLηΛ : LΛ * ηΛ < 2) (hηΘ : 0 < ηΘ) (hLηΘ : LΘ * ηΘ < 2)
    {gΛ : S → P → P} {gΘ : P → S → S} {pStar : P × S}
    (hconv : StrongConvexOn Set.univ m (fun z : WithLp 2 (P × S) ↦
      totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (WithLp.ofLp z)))
    (hdiff : Differentiable ℝ (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn))
    (hSmoothΛ : ∀ Θ : S, TauCeti.HasLipschitzGrad LΛ
      (fun Λ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ', Θ)) (gΛ Θ))
    (hSmoothΘ : ∀ Λ : P, TauCeti.HasLipschitzGrad LΘ
      (fun Θ' ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ')) (gΘ Λ))
    (hmin : IsMinOn (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn) Set.univ pStar)
    (p₀ : P × S) :
    (∀ k : ℕ,
      m / 2 *
        (‖(hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).1 -
            pStar.1‖ ^ 2 +
          ‖(hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ k).2 -
            pStar.2‖ ^ 2) ≤
      (hycoContractionRate m LΛ LΘ ηΛ ηΘ) ^ k *
        (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ -
          totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn pStar)) ∧
    Tendsto (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀)
      atTop (𝓝 pStar) := by
  set z := hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀
  set F := totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
  have hminLp : IsMinOn (fun w : WithLp 2 (P × S) ↦ F (WithLp.ofLp w))
      Set.univ (WithLp.toLp 2 pStar) := fun w _ ↦ hmin (Set.mem_univ (WithLp.ofLp w))
  have hquad : ∀ k : ℕ,
      m / 2 * (‖(z k).1 - pStar.1‖ ^ 2 + ‖(z k).2 - pStar.2‖ ^ 2) ≤
        (hycoContractionRate m LΛ LΘ ηΛ ηΘ) ^ k * (F p₀ - F pStar) := by
    intro k
    have hlow := hconv.half_mul_norm_sub_sq_le_of_isMin hminLp (WithLp.toLp 2 (z k))
    rw [WithLp.prod_norm_sq_eq_of_L2] at hlow
    exact hlow.trans (totalLoss_hycoAltTrajectory_sub_le hm hηΛ hLηΛ hηΘ hLηΘ hconv hdiff
      hSmoothΛ hSmoothΘ p₀ pStar k)
  refine ⟨hquad, ?_⟩
  set ρ := hycoContractionRate m LΛ LΘ ηΛ ηΘ
  set C := (2 / m) * (F p₀ - F pStar)
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ k * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (hycoContractionRate_pos hm hηΛ hLηΛ hηΘ hLηΘ).le
      (hycoContractionRate_lt_one hm hηΛ hLηΛ hηΘ hLηΘ)).mul_const C
  have hsum_zero : Tendsto (fun k : ℕ ↦ ‖(z k).1 - pStar.1‖ ^ 2 + ‖(z k).2 - pStar.2‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hpow
    have hmul := mul_le_mul_of_nonneg_left (hquad k) (by positivity : (0 : ℝ) ≤ 2 / m)
    have hlhs : (2 / m) * (m / 2 * (‖(z k).1 - pStar.1‖ ^ 2 + ‖(z k).2 - pStar.2‖ ^ 2)) =
        ‖(z k).1 - pStar.1‖ ^ 2 + ‖(z k).2 - pStar.2‖ ^ 2 := by field_simp [hm.ne']
    have hrhs : (2 / m) * (ρ ^ k * (F p₀ - F pStar)) = ρ ^ k * C := by dsimp only [C]; ring
    rwa [hlhs, hrhs] at hmul
  obtain ⟨h1_norm, h2_norm⟩ := tendsto_zero_of_add_sq_tendsto_zero
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hsum_zero
  exact Prod.tendsto_iff _ _ |>.mpr
    ⟨tendsto_iff_norm_sub_tendsto_zero.mpr h1_norm,
      tendsto_iff_norm_sub_tendsto_zero.mpr h2_norm⟩

end JointLinearContraction

section LinearModelWitness

/-- Concrete 2D Euclidean linear-model HYCO witness on `P = ℝ`, `S = ℝ`, and open spatial domain
`Ω = (0, 1)` with linear predictors `uPhy Λ x = Λ * x` and `uSyn Θ x = Θ * x`, interior sensor
`obsX 0 = 1 / 2 ∈ Ω`, MSE data loss, weights `α = β = 8 / 3`, and learning rates `ηΛ = ηΘ = 1 / 2`:
proves global geometric contraction `totalLoss (z k) ≤ (1 / 9) ^ k * totalLoss z₀` for all
`z₀ : ℝ × ℝ` and exact closed-form geometric decay
`totalLoss (hycoAltTrajectory ... (3, 1) k) = (1 / 81) ^ k * totalLoss (3, 1)` with
`totalLoss (3, 1) = 8`. -/
theorem hyco_linear_model_geometric_decay_witness :
    let Ω : Set ℝ := Set.Ioo (0 : ℝ) 1
    let uPhy : ℝ → ℝ → ℝ := fun Λ x ↦ Λ * x
    let uSyn : ℝ → ℝ → ℝ := fun Θ x ↦ Θ * x
    let obsX : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let obsU : Fin 1 → ℝ := fun _ ↦ 0
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2
    let regPhy : ℝ → ℝ := fun _ ↦ 0
    let regSyn : ℝ → ℝ := fun _ ↦ 0
    IsOpen Ω ∧ obsX 0 ∈ Ω ∧
    (0 : ℝ) < 1 / 9 ∧ (1 / 9 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 81 ∧ (1 / 81 : ℝ) < 1 ∧
    totalLoss (8 / 3) (8 / 3) MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
      (3, 1) = 8 ∧
    (∀ z₀ : ℝ × ℝ, ∀ k : ℕ,
      totalLoss (8 / 3) (8 / 3) MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoAltTrajectory (8 / 3) (8 / 3) (1 / 2) (1 / 2) MeasureTheory.volume Ω
          uPhy uSyn obsX obsU ℓ regPhy regSyn z₀ k) ≤
      (1 / 9 : ℝ) ^ k *
        totalLoss (8 / 3) (8 / 3) MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn z₀) ∧
    (∀ k : ℕ,
      hycoAltTrajectory (8 / 3) (8 / 3) (1 / 2) (1 / 2) MeasureTheory.volume Ω
          uPhy uSyn obsX obsU ℓ regPhy regSyn (3, 1) k =
        (3 * (1 / 9 : ℝ) ^ k, (1 / 9 : ℝ) ^ k) ∧
      totalLoss (8 / 3) (8 / 3) MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
          (hycoAltTrajectory (8 / 3) (8 / 3) (1 / 2) (1 / 2) MeasureTheory.volume Ω
            uPhy uSyn obsX obsU ℓ regPhy regSyn (3, 1) k) =
        (1 / 81 : ℝ) ^ k *
          totalLoss (8 / 3) (8 / 3) MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
            (3, 1)) := by
  intro Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
  have hint_eq : ∀ Θ Λ : ℝ,
      intLoss MeasureTheory.volume Ω uPhy uSyn Θ Λ = (1 / 3 : ℝ) * (Θ - Λ) ^ 2 := fun Θ Λ ↦ by
    rw [intLoss_apply]
    have hfun : (fun x : ℝ ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) = fun x : ℝ ↦ (Θ - Λ) ^ 2 * x ^ 2 := by
      ext x; simp only [uSyn, uPhy, Real.norm_eq_abs, sq_abs]; ring
    rw [hfun, MeasureTheory.integral_const_mul, show Ω = Set.Ioo (0 : ℝ) 1 from rfl,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]; ring
  have htot_eq : ∀ p : ℝ × ℝ,
      totalLoss (8 / 3) (8 / 3) MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p =
        p.1 ^ 2 - (2 / 3 : ℝ) * p.1 * p.2 + p.2 ^ 2 := fun p ↦ by
    rw [totalLoss_def, hint_eq, phyLoss_apply, synLoss_apply]
    simp only [Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one, uPhy, uSyn, obsX, obsU,
      ℓ, regPhy, regSyn, sub_zero, Real.norm_eq_abs, sq_abs, add_zero]; ring
  have hp1_eq : ∀ Λ Θ : ℝ,
      playerOneLoss (8 / 3) MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ =
        Λ ^ 2 - (2 / 3 : ℝ) * Θ * Λ + (1 / 3 : ℝ) * Θ ^ 2 := fun Λ Θ ↦ by
    rw [playerOneLoss_def, hint_eq, phyLoss_apply]
    simp only [Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one, uPhy, obsX, obsU,
      ℓ, regPhy, sub_zero, Real.norm_eq_abs, sq_abs, add_zero]; ring
  have hp2_eq : ∀ Λ Θ : ℝ,
      playerTwoLoss (8 / 3) MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ =
        Θ ^ 2 - (2 / 3 : ℝ) * Λ * Θ + (1 / 3 : ℝ) * Λ ^ 2 := fun Λ Θ ↦ by
    rw [playerTwoLoss_def, hint_eq, synLoss_apply]
    simp only [Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one, uSyn, obsX, obsU,
      ℓ, regSyn, sub_zero, Real.norm_eq_abs, sq_abs, add_zero]; ring
  have hgrad1 : ∀ Λ Θ : ℝ,
      gradient (fun Λ' ↦ playerOneLoss (8 / 3) MeasureTheory.volume Ω
        uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) Λ = 2 * Λ - (2 / 3 : ℝ) * Θ := fun Λ Θ ↦ by
    rw [show (fun Λ' ↦ playerOneLoss (8 / 3) MeasureTheory.volume Ω
        uPhy uSyn obsX obsU ℓ regPhy Λ' Θ) =
        fun Λ' : ℝ ↦ Λ' ^ 2 - (2 / 3 : ℝ) * Θ * Λ' + (1 / 3 : ℝ) * Θ ^ 2 from
      funext fun Λ' ↦ hp1_eq Λ' Θ]
    have hsq : HasDerivAt (fun Λ' : ℝ ↦ Λ' ^ 2) (2 * Λ) Λ := by simpa using hasDerivAt_pow 2 Λ
    have hlin : HasDerivAt (fun Λ' : ℝ ↦ (2 / 3 : ℝ) * Θ * Λ') ((2 / 3 : ℝ) * Θ) Λ := by
      simpa using (hasDerivAt_id Λ).const_mul ((2 / 3 : ℝ) * Θ)
    exact ((hsq.sub hlin).add_const ((1 / 3 : ℝ) * Θ ^ 2)).hasGradientAt'.gradient
  have hgrad2 : ∀ Λ Θ : ℝ,
      gradient (fun Θ' ↦ playerTwoLoss (8 / 3) MeasureTheory.volume Ω
        uPhy uSyn obsX obsU ℓ regSyn Λ Θ') Θ = 2 * Θ - (2 / 3 : ℝ) * Λ := fun Λ Θ ↦ by
    rw [show (fun Θ' ↦ playerTwoLoss (8 / 3) MeasureTheory.volume Ω
        uPhy uSyn obsX obsU ℓ regSyn Λ Θ') =
        fun Θ' : ℝ ↦ Θ' ^ 2 - (2 / 3 : ℝ) * Λ * Θ' + (1 / 3 : ℝ) * Λ ^ 2 from
      funext fun Θ' ↦ hp2_eq Λ Θ']
    have hsq : HasDerivAt (fun Θ' : ℝ ↦ Θ' ^ 2) (2 * Θ) Θ := by simpa using hasDerivAt_pow 2 Θ
    have hlin : HasDerivAt (fun Θ' : ℝ ↦ (2 / 3 : ℝ) * Λ * Θ') ((2 / 3 : ℝ) * Λ) Θ := by
      simpa using (hasDerivAt_id Θ).const_mul ((2 / 3 : ℝ) * Λ)
    exact ((hsq.sub hlin).add_const ((1 / 3 : ℝ) * Λ ^ 2)).hasGradientAt'.gradient
  have hstep_eq : ∀ p : ℝ × ℝ,
      hycoAltStep (8 / 3) (8 / 3) (1 / 2) (1 / 2) MeasureTheory.volume Ω
        uPhy uSyn obsX obsU ℓ regPhy regSyn p = ((1 / 3 : ℝ) * p.2, (1 / 9 : ℝ) * p.2) := fun p ↦ by
    have hp : hycoPhyUpdate (8 / 3) (1 / 2) MeasureTheory.volume Ω
        uPhy uSyn obsX obsU ℓ regPhy p.1 p.2 = (1 / 3 : ℝ) * p.2 := by
      rw [hycoPhyUpdate_def, hgrad1, smul_eq_mul]; ring
    rw [hycoAltStep_def, hp, hycoSynUpdate_def, hgrad2, smul_eq_mul]; ext <;> ring
  have hstep_tot : ∀ p : ℝ × ℝ,
      totalLoss (8 / 3) (8 / 3) MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoAltStep (8 / 3) (8 / 3) (1 / 2) (1 / 2) MeasureTheory.volume Ω
          uPhy uSyn obsX obsU ℓ regPhy regSyn p) ≤
        (1 / 9 : ℝ) * totalLoss (8 / 3) (8 / 3) MeasureTheory.volume Ω
          uPhy uSyn obsX obsU ℓ regPhy regSyn p := fun p ↦ by
    rw [hstep_eq, htot_eq, htot_eq]; nlinarith [sq_nonneg (p.1 - (1 / 3 : ℝ) * p.2)]
  have htot_31 :
      totalLoss (8 / 3) (8 / 3) MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (3, 1) = 8 := by rw [htot_eq]; norm_num
  have htraj_le : ∀ z₀ : ℝ × ℝ, ∀ k : ℕ,
      totalLoss (8 / 3) (8 / 3) MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoAltTrajectory (8 / 3) (8 / 3) (1 / 2) (1 / 2) MeasureTheory.volume Ω
          uPhy uSyn obsX obsU ℓ regPhy regSyn z₀ k) ≤
      (1 / 9 : ℝ) ^ k * totalLoss (8 / 3) (8 / 3) MeasureTheory.volume Ω
        uPhy uSyn obsX obsU ℓ regPhy regSyn z₀ := fun z₀ k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hycoAltTrajectory_succ, pow_succ', mul_assoc]
      exact (hstep_tot _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have htraj_31 : ∀ k : ℕ,
      hycoAltTrajectory (8 / 3) (8 / 3) (1 / 2) (1 / 2) MeasureTheory.volume Ω
        uPhy uSyn obsX obsU ℓ regPhy regSyn (3, 1) k =
        (3 * (1 / 9 : ℝ) ^ k, (1 / 9 : ℝ) ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [hycoAltTrajectory_succ, ih, hstep_eq]; ext <;> ring
  refine ⟨isOpen_Ioo, by norm_num [Ω, obsX], by norm_num, by norm_num, by norm_num, by norm_num,
    htot_31, htraj_le, fun k ↦ ⟨htraj_31 k, ?_⟩⟩
  have hpow81 : ((1 / 9 : ℝ) ^ k) ^ 2 = (1 / 81 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [htraj_31 k, htot_eq, htot_31]; linear_combination 8 * hpow81

end LinearModelWitness

end LinearConvergence

/-! ### Relative Interaction-Loss Stopping Criterion -/

section StoppingCriterion

/-- Guarded relative interaction-loss stopping criterion: requires `0 < Lprev` together with
`|Lnext - Lprev| / Lprev < ε`. The guard `0 < Lprev` excludes totalized division `x / 0 = 0`. -/
def hycoRelStopping (Lprev Lnext ε : ℝ) : Prop :=
  0 < Lprev ∧ |Lnext - Lprev| / Lprev < ε

/-- Definitional expansion of `Papers.arxiv_2602_23859.hycoRelStopping`. -/
lemma hycoRelStopping_def (Lprev Lnext ε : ℝ) :
    hycoRelStopping Lprev Lnext ε = (0 < Lprev ∧ |Lnext - Lprev| / Lprev < ε) := by rfl

@[grind =]
theorem hycoRelStopping_iff {Lprev Lnext ε : ℝ} :
    hycoRelStopping Lprev Lnext ε ↔ 0 < Lprev ∧ |Lnext - Lprev| / Lprev < ε := by exact Iff.rfl

/-- Boolean counterpart of `hycoRelStopping` for use inside `hycoAltStoppingTrajectory`. -/
noncomputable def hycoRelStoppingBool (Lprev Lnext ε : ℝ) : Bool := by
  classical exact decide (hycoRelStopping Lprev Lnext ε)

/-- Definitional expansion of `Papers.arxiv_2602_23859.hycoRelStoppingBool`. -/
lemma hycoRelStoppingBool_def (Lprev Lnext ε : ℝ) :
    hycoRelStoppingBool Lprev Lnext ε =
      (by classical exact decide (hycoRelStopping Lprev Lnext ε)) := by rfl

@[simp, grind =]
theorem hycoRelStoppingBool_eq_true_iff {Lprev Lnext ε : ℝ} :
    hycoRelStoppingBool Lprev Lnext ε = true ↔ hycoRelStopping Lprev Lnext ε := by
  classical rw [hycoRelStoppingBool_def]; exact decide_eq_true_iff

@[grind =]
theorem hycoRelStoppingBool_eq_false_iff {Lprev Lnext ε : ℝ} :
    hycoRelStoppingBool Lprev Lnext ε = false ↔ ¬ hycoRelStopping Lprev Lnext ε := by
  classical rw [hycoRelStoppingBool_def]; exact decide_eq_false_iff_not

/-- Division-free characterization of `hycoRelStopping`: `0 < Lprev ∧ |Lnext - Lprev| < ε * Lprev`.
-/
theorem hycoRelStopping_iff_mul {Lprev Lnext ε : ℝ} :
    hycoRelStopping Lprev Lnext ε ↔ 0 < Lprev ∧ |Lnext - Lprev| < ε * Lprev := by
  rw [hycoRelStopping_def]
  exact ⟨fun ⟨hL, hdiv⟩ ↦ ⟨hL, (div_lt_iff₀ hL).mp hdiv⟩,
    fun ⟨hL, hmul⟩ ↦ ⟨hL, (div_lt_iff₀ hL).mpr hmul⟩⟩

/-- Any satisfied `hycoRelStopping Lprev Lnext ε` entails `0 < ε`. -/
theorem pos_of_hycoRelStopping {Lprev Lnext ε : ℝ} (h : hycoRelStopping Lprev Lnext ε) : 0 < ε :=
  (div_nonneg (abs_nonneg _) h.1.le).trans_lt h.2

/-- Nonpositive `Lprev ≤ 0` never satisfies `hycoRelStopping`. -/
theorem not_hycoRelStopping_of_nonpos {Lprev Lnext ε : ℝ} (hL : Lprev ≤ 0) :
    ¬ hycoRelStopping Lprev Lnext ε := fun h ↦ not_lt_of_ge hL h.1

/-- Zero-division guard: `hycoRelStopping 0 Lnext ε` is always false because `0 < Lprev` is
enforced explicitly, preventing division-by-zero artifacts at `Lprev = 0`. -/
theorem hycoRelStopping_zero_div_guard (Lnext ε : ℝ) : ¬ hycoRelStopping 0 Lnext ε :=
  not_hycoRelStopping_of_nonpos le_rfl

/-- Eventual triggering of `hycoRelStopping` along any sequence `L : ℕ → ℝ` converging to a
strictly positive limit `0 < Lstar` for every tolerance `0 < ε`. -/
theorem eventually_hycoRelStopping_of_tendsto {L : ℕ → ℝ} {Lstar ε : ℝ}
    (hlim : Tendsto L atTop (𝓝 Lstar)) (hLstar : 0 < Lstar) (hε : 0 < ε) :
    ∀ᶠ k in atTop, hycoRelStopping (L k) (L (k + 1)) ε := by
  have hdiff : Tendsto (fun k ↦ |L (k + 1) - L k|) atTop (𝓝 0) := by
    simpa [sub_self] using ((hlim.comp (tendsto_add_atTop_nat 1)).sub hlim).abs
  have hev_low : ∀ᶠ k in atTop, Lstar / 2 < L k :=
    hlim.eventually (Ioi_mem_nhds (half_lt_self hLstar))
  have hev_diff : ∀ᶠ k in atTop, |L (k + 1) - L k| < ε * (Lstar / 2) :=
    hdiff.eventually (Iio_mem_nhds (mul_pos hε (half_pos hLstar)))
  filter_upwards [hev_low, hev_diff] with k hk_low hk_diff
  rw [hycoRelStopping_iff_mul]
  exact ⟨(half_pos hLstar).trans hk_low, hk_diff.trans (mul_lt_mul_of_pos_left hk_low hε)⟩

section TrajectoryStopping

variable {X Y P S ι : Type*} [MeasurableSpace X] [SeminormedAddCommGroup Y]

/-- Boolean HYCO stopping condition on consecutive parameter pairs `pPrev, pNext : P × S`, testing
`hycoRelStoppingBool` on their interaction losses `intLoss`. -/
noncomputable def hycoIntStopCond (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (ε : ℝ) (pPrev pNext : P × S) : Bool :=
  hycoRelStoppingBool (intLoss μ Ω uPhy uSyn pPrev.2 pPrev.1)
    (intLoss μ Ω uPhy uSyn pNext.2 pNext.1) ε

/-- Definitional expansion of `Papers.arxiv_2602_23859.hycoIntStopCond`. -/
lemma hycoIntStopCond_def (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (ε : ℝ) (pPrev pNext : P × S) :
    hycoIntStopCond μ Ω uPhy uSyn ε pPrev pNext =
      hycoRelStoppingBool (intLoss μ Ω uPhy uSyn pPrev.2 pPrev.1)
        (intLoss μ Ω uPhy uSyn pNext.2 pNext.1) ε := by rfl

@[simp, grind =]
theorem hycoIntStopCond_eq_true_iff (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (ε : ℝ) (pPrev pNext : P × S) :
    hycoIntStopCond μ Ω uPhy uSyn ε pPrev pNext = true ↔
      hycoRelStopping (intLoss μ Ω uPhy uSyn pPrev.2 pPrev.1)
        (intLoss μ Ω uPhy uSyn pNext.2 pNext.1) ε := by
  rw [hycoIntStopCond_def, hycoRelStoppingBool_eq_true_iff]

@[grind =]
theorem hycoIntStopCond_eq_false_iff (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (ε : ℝ) (pPrev pNext : P × S) :
    hycoIntStopCond μ Ω uPhy uSyn ε pPrev pNext = false ↔
      ¬ hycoRelStopping (intLoss μ Ω uPhy uSyn pPrev.2 pPrev.1)
        (intLoss μ Ω uPhy uSyn pNext.2 pNext.1) ε := by
  rw [hycoIntStopCond_def, hycoRelStoppingBool_eq_false_iff]

/-- If a parameter sequence `z : ℕ → P × S` converges to `pStar` at which `intLoss` is continuous
and strictly positive, `hycoIntStopCond` eventually triggers for every `0 < ε`. -/
theorem eventually_hycoIntStopCond_of_tendsto [TopologicalSpace P] [TopologicalSpace S]
    {μ : MeasureTheory.Measure X} {Ω : Set X} {uPhy : P → X → Y} {uSyn : S → X → Y}
    {z : ℕ → P × S} {pStar : P × S} {ε : ℝ} (hz : Tendsto z atTop (𝓝 pStar))
    (hcont : ContinuousAt (fun p : P × S ↦ intLoss μ Ω uPhy uSyn p.2 p.1) pStar)
    (hpos : 0 < intLoss μ Ω uPhy uSyn pStar.2 pStar.1) (hε : 0 < ε) :
    ∀ᶠ k in atTop, hycoIntStopCond μ Ω uPhy uSyn ε (z k) (z (k + 1)) = true := by
  have hL : Tendsto (fun k ↦ intLoss μ Ω uPhy uSyn (z k).2 (z k).1) atTop
      (𝓝 (intLoss μ Ω uPhy uSyn pStar.2 pStar.1)) := hcont.tendsto.comp hz
  filter_upwards [eventually_hycoRelStopping_of_tendsto hL hpos hε] with k hk
  exact (hycoIntStopCond_eq_true_iff μ Ω uPhy uSyn ε (z k) (z (k + 1))).mpr hk

/-- Finite-step halting of `hycoAltStoppingTrajectory` under parameter convergence when `intLoss`
is continuous and strictly positive at `pStar`. -/
theorem exists_halt_hycoAltStoppingTrajectory_of_tendsto
    [Fintype ι] [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    {α β ηΛ ηΘ ε : ℝ} {μ : MeasureTheory.Measure X} {Ω : Set X}
    {uPhy : P → X → Y} {uSyn : S → X → Y} {obsX : ι → X} {obsU : ι → Y}
    {ℓ : Y → Y → ℝ} {regPhy : P → ℝ} {regSyn : S → ℝ} {p₀ pStar : P × S}
    (hz : Tendsto (hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀)
      atTop (𝓝 pStar))
    (hcont : ContinuousAt (fun p : P × S ↦ intLoss μ Ω uPhy uSyn p.2 p.1) pStar)
    (hpos : 0 < intLoss μ Ω uPhy uSyn pStar.2 pStar.1) (hε : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀,
      hycoAltStoppingTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoIntStopCond μ Ω uPhy uSyn ε) p₀ K =
      hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀ K₀ := by
  classical
  set z := hycoAltTrajectory α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_hycoIntStopCond_of_tendsto hz hcont hpos hε)
  have hex : ∃ k : ℕ, hycoIntStopCond μ Ω uPhy uSyn ε (z k) (z (k + 1)) = true :=
    ⟨N, hN N le_rfl⟩
  set k₀ := Nat.find hex
  exact ⟨k₀ + 1, Nat.succ_pos k₀, fun K hK ↦
    hycoAltStoppingTrajectory_eq_of_first_stop α β ηΛ ηΘ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
      (fun j hj ↦ Bool.eq_false_iff.mpr (Nat.find_min hex hj)) (Nat.find_spec hex) hK⟩

end TrajectoryStopping

end StoppingCriterion

end Papers.arxiv_2602_23859
