module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.EndpointExtraction
public import Papers.arxiv_2602_12534.ReductionSchedule

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# End-to-End Algorithm 1 (`alg:wStar`) and Core Parameter Schedules

Formalization of Algorithm 1 (`alg:wStar`, `main.tex` L392--509) and basic parameter bounds for
*Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), proved
under standard Lean axioms:

1. **Algorithm 1 schedules**: `mainSetError`, `mainClipRadius`, `mainSetNumRemoved`,
   `mainSetSampleSize`, `mainWarmStartSampleSize`, `mainBoosterReps`, `mainHorizon`, and
   `mainSampleSize`.
2. **Algorithm 1 & realized work**: `algMain` and `algMainWork` (combining OLS warm-start,
   Phase I greedy positive-only set learning with clipping, and Phase II boosted PSGD).
3. **Basic schedule inequalities**: `mainSetError_bounds` and `mainSetNumRemoved_le_sampleSize`.

## Main declarations

- `Papers.«arxiv-2602.12534».mainSetError`, `Papers.«arxiv-2602.12534».mainClipRadius`
- `Papers.«arxiv-2602.12534».mainSetNumRemoved`, `Papers.«arxiv-2602.12534».mainSetSampleSize`
- `Papers.«arxiv-2602.12534».mainWarmStartSampleSize`, `Papers.«arxiv-2602.12534».mainBoosterReps`
- `Papers.«arxiv-2602.12534».mainHorizon`, `Papers.«arxiv-2602.12534».mainSampleSize`
- `Papers.«arxiv-2602.12534».algMain`, `Papers.«arxiv-2602.12534».algMainWork`
- `Papers.«arxiv-2602.12534».mainSetError_bounds`
- `Papers.«arxiv-2602.12534».mainSetNumRemoved_le_sampleSize`

## Source correspondence

- `alg:wStar` (`main.tex` L392--509): all definitions in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

section AlgorithmOne

/-- Phase I target set-learning error $\varepsilon$ for `alg:wStar` (`main.tex` L449--466),
ensuring `ε < 1/2` and `ε ≤ reductionEpsReq` with `Λ = 2*(σ+β)`, `M = 3*(σ+β)`, and `C_R = 1`. -/
def mainSetError (d : ℕ) (α β R σ ρ ζ : ℝ) : ℝ :=
  min (reductionEpsReq d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R 1 ζ) (1 / 4)

theorem mainSetError_def (d : ℕ) (α β R σ ρ ζ : ℝ) :
    mainSetError d α β R σ ρ ζ =
      min (reductionEpsReq d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R 1 ζ) (1 / 4) := by rfl

/-- Phase I clipping radius $L$ in `alg:wStar` (`main.tex` L473--480, `C_R = 1`). -/
def mainClipRadius (α β R σ ε : ℝ) : ℝ :=
  8 * Real.sqrt (1 + Real.log (1 / α)) * (1 + R) * (β + σ + 2 * (σ + β) / α) *
    Real.sqrt (Real.log (1 / ε))

theorem mainClipRadius_def (α β R σ ε : ℝ) :
    mainClipRadius α β R σ ε =
      8 * Real.sqrt (1 + Real.log (1 / α)) * (1 + R) * (β + σ + 2 * (σ + β) / α) *
        Real.sqrt (Real.log (1 / ε)) := by rfl

/-- Number of gaps removed by Phase I `alg:unions` in `alg:wStar`. -/
def mainSetNumRemoved (d k : ℕ) (α β R σ ρ ζ : ℝ) : ℕ :=
  setLearningNumRemoved k responseSmoothnessScale
    (responseSmoothnessExponent (6 * (2 * (σ + β)) / ((min ρ 1) ^ 2 * α)) σ α β)
    (mainSetError d α β R σ ρ ζ / 2)

theorem mainSetNumRemoved_def (d k : ℕ) (α β R σ ρ ζ : ℝ) :
    mainSetNumRemoved d k α β R σ ρ ζ =
      setLearningNumRemoved k responseSmoothnessScale
        (responseSmoothnessExponent (6 * (2 * (σ + β)) / ((min ρ 1) ^ 2 * α)) σ α β)
        (mainSetError d α β R σ ρ ζ / 2) := by rfl

/-- Per-oracle Phase I sample size $n_{\mathrm{set}}$ in `alg:wStar` (draws `2 * n_set` model
samples total for `y_pos` and `x_unl`). -/
def mainSetSampleSize (d k : ℕ) (α β R σ ρ ζ δ : ℝ) : ℕ :=
  setLearningSampleSize k responseSmoothnessScale
    (responseSmoothnessExponent (6 * (2 * (σ + β)) / ((min ρ 1) ^ 2 * α)) σ α β)
    (mainSetError d α β R σ ρ ζ / 2) (δ / 3)

theorem mainSetSampleSize_def (d k : ℕ) (α β R σ ρ ζ δ : ℝ) :
    mainSetSampleSize d k α β R σ ρ ζ δ =
      setLearningSampleSize k responseSmoothnessScale
        (responseSmoothnessExponent (6 * (2 * (σ + β)) / ((min ρ 1) ^ 2 * α)) σ α β)
        (mainSetError d α β R σ ρ ζ / 2) (δ / 3) := by rfl

/-- OLS warm-start sample size $n_{\mathrm{ols}}$ in `alg:wStar` (`main.tex` L398--411). -/
def mainWarmStartSampleSize (d : ℕ) (α β R σ ρ δ : ℝ) : ℕ :=
  olsWarmStartSampleSize d α (2 * (σ + β)) ρ σ β R (δ / 3)

theorem mainWarmStartSampleSize_def (d : ℕ) (α β R σ ρ δ : ℝ) :
    mainWarmStartSampleSize d α β R σ ρ δ =
      olsWarmStartSampleSize d α (2 * (σ + β)) ρ σ β R (δ / 3) := by rfl

/-- Number of boosted PSGD trajectories $K$ in Phase II of `alg:wStar` (`main.tex` L484). -/
def mainBoosterReps (δ : ℝ) : ℕ := psgdBoosterReps (δ / 3)

theorem mainBoosterReps_def (δ : ℝ) : mainBoosterReps δ = psgdBoosterReps (δ / 3) := by rfl

/-- Horizon $T$ of each PSGD trajectory in Phase II of `alg:wStar` (`main.tex` L486--500). -/
def mainHorizon (d : ℕ) (α β R σ ρ ζ : ℝ) : ℕ :=
  psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ

theorem mainHorizon_def (d : ℕ) (α β R σ ρ ζ : ℝ) :
    mainHorizon d α β R σ ρ ζ = psgdHorizon d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ := by rfl

/-- Total number of i.i.d. model samples $N = n_{\mathrm{ols}} + 2 n_{\mathrm{set}} + 2 K T$
drawn by Algorithm 1 (`alg:wStar`, `thm:main`). -/
def mainSampleSize (d k : ℕ) (α β R σ ρ ζ δ : ℝ) : ℕ :=
  mainWarmStartSampleSize d α β R σ ρ δ + 2 * mainSetSampleSize d k α β R σ ρ ζ δ +
    2 * mainBoosterReps δ * mainHorizon d α β R σ ρ ζ

theorem mainSampleSize_def (d k : ℕ) (α β R σ ρ ζ δ : ℝ) :
    mainSampleSize d k α β R σ ρ ζ δ =
      mainWarmStartSampleSize d α β R σ ρ δ + 2 * mainSetSampleSize d k α β R σ ρ ζ δ +
        2 * mainBoosterReps δ * mainHorizon d α β R σ ρ ζ := by rfl

/-- **Algorithm 1 (`alg:wStar`, `main.tex` L392--509)**: Oblivious to `D`, `wStar`, and `SStar`,
given `(α, β, R, σ, ρ, ζ, δ)`, data samples `xy`, synthetic Gaussian noise `ξ`, and DGT19 uniform
seeds `u`, runs OLS warm-start, Phase I greedy positive-only set learning + clipping, and Phase II
boosted PSGD on `projectionBall`. -/
def algMain {d k : ℕ} (α β R σ ρ ζ δ : ℝ)
    (xy : Fin (mainSampleSize d k α β R σ ρ ζ δ) → EuclideanSpace ℝ (Fin d) × ℝ)
    (ξ : Fin (mainSetSampleSize d k α β R σ ρ ζ δ) → ℝ)
    (u : Fin (mainBoosterReps δ) → Fin (mainHorizon d α β R σ ρ ζ) → Set.Ioo (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin d) :=
  let n_ols := mainWarmStartSampleSize d α β R σ ρ δ
  let n_set := mainSetSampleSize d k α β R σ ρ ζ δ
  let K := mainBoosterReps δ
  let T := mainHorizon d α β R σ ρ ζ
  let hN := mainSampleSize_def d k α β R σ ρ ζ δ
  let wHat := olsEstimator
    (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2
      ((Nat.le_add_right n_ols _).trans (Nat.le_add_right _ _))⟩).1)
    (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2
      ((Nat.le_add_right n_ols _).trans (Nat.le_add_right _ _))⟩).2)
  let ε := mainSetError d α β R σ ρ ζ
  let R_S := mainClipRadius α β R σ ε
  let r := mainSetNumRemoved d k α β R σ ρ ζ
  let y_pos : Fin n_set → ℝ := fun i ↦
    (xy ⟨n_ols + i.1, hN ▸ Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ two_pos)) n_ols)
      (Nat.le_add_right _ _)⟩).2
  let x_unl : Fin n_set → EuclideanSpace ℝ (Fin d) := fun i ↦
    (xy ⟨n_ols + n_set + i.1, hN ▸ Nat.lt_of_lt_of_le
      (Nat.add_assoc n_ols n_set i.1 ▸ Nat.add_lt_add_left
        (two_mul n_set ▸ Nat.add_lt_add_left i.2 n_set) n_ols)
      (Nat.le_add_right _ _)⟩).1
  let l := clippedTruncationSetLeft r wHat y_pos x_unl ξ R_S
  let r_end := clippedTruncationSetRight r wHat y_pos x_unl ξ R_S
  let seeds : Fin K → Fin T → GradientSamplerSeed d := fun k_run t ↦
    let idx1 : ℕ := n_ols + 2 * n_set + 2 * (k_run.1 * T + t.1)
    have hkt : k_run.1 * T + t.1 < K * T :=
      (Nat.add_lt_add_left t.2 _).trans_le
        ((Nat.succ_mul k_run.1 T).symm ▸ Nat.mul_le_mul_right T k_run.2)
    have h1 : idx1 < mainSampleSize d k α β R σ ρ ζ δ := hN ▸ (by
      rw [Nat.mul_assoc]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hkt two_pos) _)
    have h2 : idx1 + 1 < mainSampleSize d k α β R σ ρ ζ δ := hN ▸ (by
      have hlt : 2 * (k_run.1 * T + t.1) + 1 < 2 * (K * T) := by omega
      rw [Nat.mul_assoc]; exact Nat.add_lt_add_left hlt _)
    (xy ⟨idx1, h1⟩, ((xy ⟨idx1 + 1, h2⟩).1, u k_run t))
  let Λ := 2 * (σ + β)
  let M := 3 * (σ + β)
  let ρ' := min ρ 1
  let P_set := projectionBall wHat Λ ρ' α
  let κ := psgdLocalSCModulus α Λ M ρ'
  majorityBallSelect (ζ / 2) fun k_run ↦
    psgdOraclePostAvg P_set κ wHat (gradientSamplerVec l r_end (Real.sqrt ε)) (seeds k_run)

theorem algMain_def {d k : ℕ} (α β R σ ρ ζ δ : ℝ)
    (xy : Fin (mainSampleSize d k α β R σ ρ ζ δ) → EuclideanSpace ℝ (Fin d) × ℝ)
    (ξ : Fin (mainSetSampleSize d k α β R σ ρ ζ δ) → ℝ)
    (u : Fin (mainBoosterReps δ) → Fin (mainHorizon d α β R σ ρ ζ) → Set.Ioo (0 : ℝ) 1) :
    algMain α β R σ ρ ζ δ xy ξ u =
      (let n_ols := mainWarmStartSampleSize d α β R σ ρ δ
       let n_set := mainSetSampleSize d k α β R σ ρ ζ δ
       let K := mainBoosterReps δ
       let T := mainHorizon d α β R σ ρ ζ
       let hN := mainSampleSize_def d k α β R σ ρ ζ δ
       let wHat := olsEstimator
         (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2
           ((Nat.le_add_right n_ols _).trans (Nat.le_add_right _ _))⟩).1)
         (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2
           ((Nat.le_add_right n_ols _).trans (Nat.le_add_right _ _))⟩).2)
       let ε := mainSetError d α β R σ ρ ζ
       let R_S := mainClipRadius α β R σ ε
       let r := mainSetNumRemoved d k α β R σ ρ ζ
       let y_pos : Fin n_set → ℝ := fun i ↦
         (xy ⟨n_ols + i.1, hN ▸ Nat.lt_of_lt_of_le
           (Nat.add_lt_add_left (Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ two_pos)) n_ols)
           (Nat.le_add_right _ _)⟩).2
       let x_unl : Fin n_set → EuclideanSpace ℝ (Fin d) := fun i ↦
         (xy ⟨n_ols + n_set + i.1, hN ▸ Nat.lt_of_lt_of_le
           (Nat.add_assoc n_ols n_set i.1 ▸ Nat.add_lt_add_left
             (two_mul n_set ▸ Nat.add_lt_add_left i.2 n_set) n_ols)
           (Nat.le_add_right _ _)⟩).1
       let l := clippedTruncationSetLeft r wHat y_pos x_unl ξ R_S
       let r_end := clippedTruncationSetRight r wHat y_pos x_unl ξ R_S
       let seeds : Fin K → Fin T → GradientSamplerSeed d := fun k_run t ↦
         let idx1 : ℕ := n_ols + 2 * n_set + 2 * (k_run.1 * T + t.1)
         have hkt : k_run.1 * T + t.1 < K * T :=
           (Nat.add_lt_add_left t.2 _).trans_le
             ((Nat.succ_mul k_run.1 T).symm ▸ Nat.mul_le_mul_right T k_run.2)
         have h1 : idx1 < mainSampleSize d k α β R σ ρ ζ δ := hN ▸ (by
           rw [Nat.mul_assoc]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hkt two_pos) _)
         have h2 : idx1 + 1 < mainSampleSize d k α β R σ ρ ζ δ := hN ▸ (by
           have hlt : 2 * (k_run.1 * T + t.1) + 1 < 2 * (K * T) := by omega
           rw [Nat.mul_assoc]; exact Nat.add_lt_add_left hlt _)
         (xy ⟨idx1, h1⟩, ((xy ⟨idx1 + 1, h2⟩).1, u k_run t))
       let Λ := 2 * (σ + β)
       let M := 3 * (σ + β)
       let ρ' := min ρ 1
       let P_set := projectionBall wHat Λ ρ' α
       let κ := psgdLocalSCModulus α Λ M ρ'
       majorityBallSelect (ζ / 2) fun k_run ↦
         psgdOraclePostAvg P_set κ wHat (gradientSamplerVec l r_end (Real.sqrt ε))
           (seeds k_run)) := by rfl

/-- Realized arithmetic, sorting/gap-counting, and DGT19 rejection-sampling work of `algMain`. -/
def algMainWork {d k : ℕ} (α β R σ ρ ζ δ : ℝ)
    (xy : Fin (mainSampleSize d k α β R σ ρ ζ δ) → EuclideanSpace ℝ (Fin d) × ℝ)
    (ξ : Fin (mainSetSampleSize d k α β R σ ρ ζ δ) → ℝ)
    (u : Fin (mainBoosterReps δ) → Fin (mainHorizon d α β R σ ρ ζ) → Set.Ioo (0 : ℝ) 1) : ℝ :=
  let n_ols := mainWarmStartSampleSize d α β R σ ρ δ
  let n_set := mainSetSampleSize d k α β R σ ρ ζ δ
  let K := mainBoosterReps δ
  let T := mainHorizon d α β R σ ρ ζ
  let hN := mainSampleSize_def d k α β R σ ρ ζ δ
  let wHat := olsEstimator
    (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2
      ((Nat.le_add_right n_ols _).trans (Nat.le_add_right _ _))⟩).1)
    (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2
      ((Nat.le_add_right n_ols _).trans (Nat.le_add_right _ _))⟩).2)
  let ε := mainSetError d α β R σ ρ ζ
  let R_S := mainClipRadius α β R σ ε
  let r := mainSetNumRemoved d k α β R σ ρ ζ
  let y_pos : Fin n_set → ℝ := fun i ↦
    (xy ⟨n_ols + i.1, hN ▸ Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ two_pos)) n_ols)
      (Nat.le_add_right _ _)⟩).2
  let x_unl : Fin n_set → EuclideanSpace ℝ (Fin d) := fun i ↦
    (xy ⟨n_ols + n_set + i.1, hN ▸ Nat.lt_of_lt_of_le
      (Nat.add_assoc n_ols n_set i.1 ▸ Nat.add_lt_add_left
        (two_mul n_set ▸ Nat.add_lt_add_left i.2 n_set) n_ols)
      (Nat.le_add_right _ _)⟩).1
  let l := clippedTruncationSetLeft r wHat y_pos x_unl ξ R_S
  let r_end := clippedTruncationSetRight r wHat y_pos x_unl ξ R_S
  let seeds : Fin K → Fin T → GradientSamplerSeed d := fun k_run t ↦
    let idx1 : ℕ := n_ols + 2 * n_set + 2 * (k_run.1 * T + t.1)
    have hkt : k_run.1 * T + t.1 < K * T :=
      (Nat.add_lt_add_left t.2 _).trans_le
        ((Nat.succ_mul k_run.1 T).symm ▸ Nat.mul_le_mul_right T k_run.2)
    have h1 : idx1 < mainSampleSize d k α β R σ ρ ζ δ := hN ▸ (by
      rw [Nat.mul_assoc]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hkt two_pos) _)
    have h2 : idx1 + 1 < mainSampleSize d k α β R σ ρ ζ δ := hN ▸ (by
      have hlt : 2 * (k_run.1 * T + t.1) + 1 < 2 * (K * T) := by omega
      rw [Nat.mul_assoc]; exact Nat.add_lt_add_left hlt _)
    (xy ⟨idx1, h1⟩, ((xy ⟨idx1 + 1, h2⟩).1, u k_run t))
  let Λ := 2 * (σ + β)
  let M := 3 * (σ + β)
  let ρ' := min ρ 1
  let P_set := projectionBall wHat Λ ρ' α
  let κ := psgdLocalSCModulus α Λ M ρ'
  (n_ols : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
    (n_set : ℝ) * ((d : ℝ) + 1 + Real.log ((n_set : ℝ) + 2)) + ((r : ℝ) + 1) +
    (∑ k_run : Fin K, ∑ t : Fin T,
      let w := psgdOracleIterates P_set κ wHat
        (gradientSamplerVec l r_end (Real.sqrt ε)) (seeds k_run) t.1
      ((d : ℝ) + (((r + 1 : ℕ) : ℝ) + 1) *
        (dgtSamplerSteps (r + 1) (survivalProb (seeds k_run t).2.1 w
          (⋃ i : Fin (r + 1), Set.Icc (l i) (r_end i))) (Real.sqrt ε) : ℝ))) +
    (K : ℝ) ^ 2 * ((d : ℝ) + 1)

theorem algMainWork_def {d k : ℕ} (α β R σ ρ ζ δ : ℝ)
    (xy : Fin (mainSampleSize d k α β R σ ρ ζ δ) → EuclideanSpace ℝ (Fin d) × ℝ)
    (ξ : Fin (mainSetSampleSize d k α β R σ ρ ζ δ) → ℝ)
    (u : Fin (mainBoosterReps δ) → Fin (mainHorizon d α β R σ ρ ζ) → Set.Ioo (0 : ℝ) 1) :
    algMainWork α β R σ ρ ζ δ xy ξ u =
      (let n_ols := mainWarmStartSampleSize d α β R σ ρ δ
       let n_set := mainSetSampleSize d k α β R σ ρ ζ δ
       let K := mainBoosterReps δ
       let T := mainHorizon d α β R σ ρ ζ
       let hN := mainSampleSize_def d k α β R σ ρ ζ δ
       let wHat := olsEstimator
         (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2
           ((Nat.le_add_right n_ols _).trans (Nat.le_add_right _ _))⟩).1)
         (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2
           ((Nat.le_add_right n_ols _).trans (Nat.le_add_right _ _))⟩).2)
       let ε := mainSetError d α β R σ ρ ζ
       let R_S := mainClipRadius α β R σ ε
       let r := mainSetNumRemoved d k α β R σ ρ ζ
       let y_pos : Fin n_set → ℝ := fun i ↦
         (xy ⟨n_ols + i.1, hN ▸ Nat.lt_of_lt_of_le
           (Nat.add_lt_add_left (Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ two_pos)) n_ols)
           (Nat.le_add_right _ _)⟩).2
       let x_unl : Fin n_set → EuclideanSpace ℝ (Fin d) := fun i ↦
         (xy ⟨n_ols + n_set + i.1, hN ▸ Nat.lt_of_lt_of_le
           (Nat.add_assoc n_ols n_set i.1 ▸ Nat.add_lt_add_left
             (two_mul n_set ▸ Nat.add_lt_add_left i.2 n_set) n_ols)
           (Nat.le_add_right _ _)⟩).1
       let l := clippedTruncationSetLeft r wHat y_pos x_unl ξ R_S
       let r_end := clippedTruncationSetRight r wHat y_pos x_unl ξ R_S
       let seeds : Fin K → Fin T → GradientSamplerSeed d := fun k_run t ↦
         let idx1 : ℕ := n_ols + 2 * n_set + 2 * (k_run.1 * T + t.1)
         have hkt : k_run.1 * T + t.1 < K * T :=
           (Nat.add_lt_add_left t.2 _).trans_le
             ((Nat.succ_mul k_run.1 T).symm ▸ Nat.mul_le_mul_right T k_run.2)
         have h1 : idx1 < mainSampleSize d k α β R σ ρ ζ δ := hN ▸ (by
           rw [Nat.mul_assoc]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hkt two_pos) _)
         have h2 : idx1 + 1 < mainSampleSize d k α β R σ ρ ζ δ := hN ▸ (by
           have hlt : 2 * (k_run.1 * T + t.1) + 1 < 2 * (K * T) := by omega
           rw [Nat.mul_assoc]; exact Nat.add_lt_add_left hlt _)
         (xy ⟨idx1, h1⟩, ((xy ⟨idx1 + 1, h2⟩).1, u k_run t))
       let Λ := 2 * (σ + β)
       let M := 3 * (σ + β)
       let ρ' := min ρ 1
       let P_set := projectionBall wHat Λ ρ' α
       let κ := psgdLocalSCModulus α Λ M ρ'
       (n_ols : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
         (n_set : ℝ) * ((d : ℝ) + 1 + Real.log ((n_set : ℝ) + 2)) + ((r : ℝ) + 1) +
         (∑ k_run : Fin K, ∑ t : Fin T,
           let w := psgdOracleIterates P_set κ wHat
             (gradientSamplerVec l r_end (Real.sqrt ε)) (seeds k_run) t.1
           ((d : ℝ) + (((r + 1 : ℕ) : ℝ) + 1) *
             (dgtSamplerSteps (r + 1) (survivalProb (seeds k_run t).2.1 w
               (⋃ i : Fin (r + 1), Set.Icc (l i) (r_end i))) (Real.sqrt ε) : ℝ))) +
         (K : ℝ) ^ 2 * ((d : ℝ) + 1)) := by rfl

/-- Basic positivity and upper bounds on `mainSetError`. -/
theorem mainSetError_bounds (d : ℕ) {α β R σ ρ ζ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R)
    (hζ : 0 < ζ) :
    let ε := mainSetError d α β R σ ρ ζ
    0 < ε ∧ ε ≤ 1 / 4 ∧ ε < 1 / 2 ∧
      ε ≤ reductionEpsReq d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R 1 ζ := by
  intro ε
  dsimp only [ε]; rw [mainSetError_def]
  have hpos := reductionEpsReq_pos d (α := α) (Λ := 2 * (σ + β)) (M := 3 * (σ + β))
    (ρ := ρ) (σ := σ) (μ_bd := β) (W_bd := R) (C_R := 1) (ζ := ζ) hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  have hlt : min (reductionEpsReq d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R 1 ζ) (1 / 4 : ℝ) ≤
      1 / 4 := min_le_right _ _
  exact ⟨lt_min hpos (by norm_num), hlt, hlt.trans_lt (by norm_num), min_le_left _ _⟩

private lemma mainSetNumRemoved_le_sampleSize_aux {k r_n n_set : ℕ} {ε q L δ : ℝ}
    (hk : 1 ≤ k) (hq1 : 1 ≤ q) (hε0 : 0 < ε) (hεq : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hr_eq : r_n = setLearningNumRemoved k responseSmoothnessScale q (ε / 2))
    (hn_eq : n_set = setLearningSampleSize k responseSmoothnessScale q (ε / 2) (δ / 3))
    (hL_eq : L = (2 / ((ε / 2) * responseSmoothnessScale)) ^ q) :
    r_n ≤ n_set := by
  have h16_ge : (64 : ℝ) ≤ 16 / ε := (le_div_iff₀ hε0).mpr (by linarith only [hεq])
  have hL_eq' : L = (16 / ε) ^ q := by
    rw [hL_eq, responseSmoothnessScale_def]; congr 1; ring
  have hL_ge : (64 : ℝ) ≤ L := by
    rw [hL_eq']
    calc (64 : ℝ) ≤ 16 / ε := h16_ge
      _ = (16 / ε) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (16 / ε) ^ q := Real.rpow_le_rpow_of_exponent_le (by linarith only [h16_ge]) hq1
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [hr_eq, setLearningNumRemoved_def]
  · have hlog4_nn : 0 ≤ Real.log (4 / (δ / 3)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith only [hδ1]))
    have hkm : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hlog_ge1 : 1 ≤ Real.log (1536 * (k : ℝ) * L ^ 2 + 1) := by
      have h100 : (3 : ℝ) ≤ 1536 * (k : ℝ) * L ^ 2 + 1 := by
        have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_ge]
        nlinarith only [hk2r, hL2]
      have hex3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) hex3
        _ ≤ Real.log (1536 * (k : ℝ) * L ^ 2 + 1) := Real.log_le_log (by norm_num) h100
    have hr_le_n : 2 * ((k - 1 : ℕ) : ℝ) * L ≤
        256 * L ^ 2 * (2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * L ^ 2 + 1) +
          Real.log (4 / (δ / 3)) + 1) := by
      have hL_sq : L ≤ 256 * L ^ 2 := by nlinarith only [hL_ge]
      calc 2 * ((k - 1 : ℕ) : ℝ) * L ≤ 2 * (k : ℝ) * L := by gcongr
        _ ≤ 2 * (k : ℝ) * (256 * L ^ 2) := by gcongr
        _ = 256 * L ^ 2 * (2 * (k : ℝ) * 1 + 0 + 0) := by ring
        _ ≤ 256 * L ^ 2 * (2 * (k : ℝ) * Real.log (1536 * (k : ℝ) * L ^ 2 + 1) +
            Real.log (4 / (δ / 3)) + 1) := by gcongr; linarith only [hlog4_nn]
    have hbase_nn : 0 ≤ 2 / ((ε / 2) * responseSmoothnessScale) := by
      rw [responseSmoothnessScale_def]; positivity
    have heq2 : (2 / ((ε / 2) * responseSmoothnessScale)) ^ (2 * q) = L ^ 2 := by
      rw [hL_eq, show 2 * q = q * 2 by ring, Real.rpow_mul hbase_nn, Real.rpow_two]
    rw [hr_eq, hn_eq, setLearningNumRemoved_def, setLearningSampleSize_def]
    refine Nat.ceil_mono ?_
    rw [← hL_eq, heq2]
    exact hr_le_n

/-- The number of removed gaps `r` in Phase I never exceeds `n_set`. -/
theorem mainSetNumRemoved_le_sampleSize (d k : ℕ) {α β R σ ρ ζ δ : ℝ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ)
    (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R) (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    mainSetNumRemoved d k α β R σ ρ ζ ≤ mainSetSampleSize d k α β R σ ρ ζ δ := by
  have ⟨hε0, hεq, _, _⟩ := mainSetError_bounds d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  exact mainSetNumRemoved_le_sampleSize_aux hk (one_le_responseSmoothnessExponent _ _ _ _)
    hε0 hεq hδ0 hδ1 (mainSetNumRemoved_def _ _ _ _ _ _ _ _)
    (mainSetSampleSize_def _ _ _ _ _ _ _ _ _) rfl

end AlgorithmOne

end Papers.arxiv_2602_12534

end
