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

public import Papers.arxiv_2602_12534.PhaseTwoPSGD
public import Papers.arxiv_2602_12534.WarmStartConcentration

/-!
# Parameter Estimation Reduction Given an Approximate Truncation Set

Formalization of the Phase II reduction (`thm:reduction`) from Section 4 (`sec:detailedProof`) and
Appendix E (`subsubsec:psgdAnalysis`) of *Linear Regression with Unknown Truncation Beyond Gaussian
Features* (`arXiv:2602.12534v2`), built on the shared Phase II driver `psgd_given_warmStart_and_set`
under standard Lean axioms:

1. **Sample-size bridge for OLS warm-start**: `olsWarmStartSampleSize_ge_vec_mat` showing
   `olsWarmStartSampleSize` satisfies both concentration requirements of `WarmStartConcentration`.
2. **Reduction algorithm & realized work (`thm:reduction`)**: `reductionSampleSize`,
   `algReduction`, `algReductionWork`.
3. **Theorem E.2 (`thm:reduction`, `main.tex` L1550--1615 & L2766--2802)**:
   `reduction_parameter_estimation` (with probability at least $1 - \delta$, accuracy
   $\|\bar{w} - w^\star\|_2 \le \zeta$ and bounded DGT19 / arithmetic work). Explicit
   $\exp(\mathrm{poly}) \cdot \widetilde{O}(\dots)$ schedule bounds appear in
   `ReductionSchedule.lean`.

## Main declarations

- `Papers.«arxiv-2602.12534».olsWarmStartSampleSize_ge_vec_mat`
- `Papers.«arxiv-2602.12534».reductionSampleSize`
- `Papers.«arxiv-2602.12534».algReduction`, `Papers.«arxiv-2602.12534».algReductionWork`
- `Papers.«arxiv-2602.12534».reduction_parameter_estimation`

## Source correspondence

- `thm:reduction` (`main.tex` L1550--1615, L2766--2802): `algReduction`, `algReductionWork`,
  `reduction_parameter_estimation`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section ReductionTheorem

/-- Sample count $N = n_{\mathrm{ols}} + 2 K T$ drawn by `algReduction` (`thm:reduction`). -/
@[expose] def reductionSampleSize (d : ℕ) (α Λ M ρ σ μ_bd W_bd ζ δ : ℝ) : ℕ :=
  olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd (δ / 2) +
    2 * psgdBoosterReps (δ / 2) * psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ

theorem reductionSampleSize_def (d : ℕ) (α Λ M ρ σ μ_bd W_bd ζ δ : ℝ) :
    reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ =
      olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd (δ / 2) +
        2 * psgdBoosterReps (δ / 2) * psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ := rfl

theorem reductionSampleSize_pos (d : ℕ) (α Λ M ρ σ μ_bd W_bd ζ δ : ℝ) :
    1 ≤ reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ :=
  (olsWarmStartSampleSize_pos d α Λ ρ σ μ_bd W_bd (δ / 2)).trans (Nat.le_add_right _ _)

/-- Bridge showing that `olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd δ_init ≤ n` implies both the
vector and matrix concentration sample-count conditions (`hsample_vec`, `hsample_mat`) of
`WarmStartConcentration` at $\rho' = \min(\rho, 1)$. -/
theorem olsWarmStartSampleSize_ge_vec_mat {d n : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} {wStar : EuclideanSpace ℝ (Fin d)}
    {α Λ ρ σ μ_bd W_bd δ_init : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ)
    (hμ_bd : ‖∫ x, x ∂D‖ ≤ μ_bd) (hW_bd : ‖wStar‖ ≤ W_bd)
    (hδ0 : 0 < δ_init) (hδ1 : δ_init ≤ 1)
    (hn : olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd δ_init ≤ n) :
    (let ρ' := min ρ 1
     let μ := ∫ x', x' ∂D
     let K := 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)
     ((48 * K) ^ 2 * (d : ℝ) / (ρ' ^ 2) ^ 2 + 48 * K * Real.sqrt d / ρ' ^ 2) *
       Real.log (2 * max (d : ℝ) 1 / (δ_init / 2)) ≤ (n : ℝ)) ∧
    (let ρ' := min ρ 1
     let μ := ∫ x', x' ∂D
     let Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2
     let ζm := ρ' ^ 2 / (2 * (1 + ‖wStar‖))
     ((96 * Kmat) ^ 2 / ζm ^ 2 + 96 * Kmat / ζm) *
       ((d : ℝ) * Real.log 81 + Real.log (2 / (δ_init / 2))) ≤ (n : ℝ)) := by
  dsimp only
  set ρ' := min ρ 1
  set μ := ∫ x', x' ∂D
  have hρ'0 : 0 < ρ' := lt_min hρ0 zero_lt_one
  have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
  have hμ_nn : 0 ≤ ‖μ‖ := norm_nonneg μ
  have hW_nn : 0 ≤ ‖wStar‖ := norm_nonneg wStar
  have hμ0 : 0 ≤ μ_bd := hμ_nn.trans hμ_bd
  have hW0 : 0 ≤ W_bd := hW_nn.trans hW_bd
  have hσ0 : 0 ≤ σ := zero_le_one.trans hσ1
  have hsqrt1α : 0 ≤ Real.sqrt (1 + Real.log (1 / α)) := Real.sqrt_nonneg _
  have hK_le : 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2) ≤
      48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2) := by
    have hμsq : ‖μ‖ ^ 2 ≤ μ_bd ^ 2 := pow_le_pow_left₀ hμ_nn hμ_bd 2
    gcongr
  have hK_nn : 0 ≤ 48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2) := by
    positivity
  have hKmat_le : 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2 ≤
      4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2 := by
    gcongr
  have hKmat_nn : 0 ≤ 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2 := by positivity
  have hζ_pos : 0 < ρ' ^ 2 / (2 * (1 + W_bd)) := by positivity
  have hζ_le : ρ' ^ 2 / (2 * (1 + W_bd)) ≤ ρ' ^ 2 / (2 * (1 + ‖wStar‖)) := by gcongr
  have hlog_vec : 0 ≤ Real.log (2 * max (d : ℝ) 1 / (δ_init / 2)) := by
    refine Real.log_nonneg ((one_le_div (by positivity)).mpr ?_)
    have : (1 : ℝ) ≤ max (d : ℝ) 1 := le_max_right _ 1
    linarith
  have hlog_mat : 0 ≤ (d : ℝ) * Real.log 81 + Real.log (2 / (δ_init / 2)) := by
    have h1 : 0 ≤ Real.log 81 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (2 / (δ_init / 2)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
    positivity
  have hn_cast : (olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd δ_init : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr hn
  have hceil_ge : ∀ x : ℝ, x ≤ (olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd δ_init : ℝ) →
      x ≤ (n : ℝ) := fun x hx ↦ hx.trans hn_cast
  have hvec_nVec :
      ((48 * (48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2))) ^ 2 *
          (d : ℝ) / (ρ' ^ 2) ^ 2 +
        48 * (48 * (1 + ‖wStar‖) * (σ ^ 2 * (1 + Real.log (1 / α)) + ‖μ‖ ^ 2)) * Real.sqrt d /
          ρ' ^ 2) * Real.log (2 * max (d : ℝ) 1 / (δ_init / 2)) ≤
      ((48 * (48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2))) ^ 2 *
          (d : ℝ) / (ρ' ^ 2) ^ 2 +
        48 * (48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2)) * Real.sqrt d /
          ρ' ^ 2) * Real.log (2 * max (d : ℝ) 1 / (δ_init / 2)) := by
    gcongr
  have hmat_nMat :
      ((96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2)) ^ 2 /
          (ρ' ^ 2 / (2 * (1 + ‖wStar‖))) ^ 2 +
        96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + ‖μ‖) ^ 2) /
          (ρ' ^ 2 / (2 * (1 + ‖wStar‖)))) *
          ((d : ℝ) * Real.log 81 + Real.log (2 / (δ_init / 2))) ≤
      ((96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2)) ^ 2 /
          (ρ' ^ 2 / (2 * (1 + W_bd))) ^ 2 +
        96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2) /
          (ρ' ^ 2 / (2 * (1 + W_bd)))) *
          ((d : ℝ) * Real.log 81 + Real.log (2 / (δ_init / 2))) := by
    gcongr
  rw [olsWarmStartSampleSize_def, Nat.cast_add, Nat.cast_one] at hn_cast
  have hmax_le :
      max (((48 * (48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2))) ^ 2 *
          (d : ℝ) / (ρ' ^ 2) ^ 2 +
        48 * (48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2)) * Real.sqrt d /
          ρ' ^ 2) * Real.log (2 * max (d : ℝ) 1 / (δ_init / 2)))
      (((96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2)) ^ 2 /
          (ρ' ^ 2 / (2 * (1 + W_bd))) ^ 2 +
        96 * (4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2) /
          (ρ' ^ 2 / (2 * (1 + W_bd)))) *
        ((d : ℝ) * Real.log 81 + Real.log (2 / (δ_init / 2)))) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by linarith)
  exact ⟨hvec_nVec.trans ((le_max_left _ _).trans hmax_le),
    hmat_nMat.trans ((le_max_right _ _).trans hmax_le)⟩

private lemma red_ols_lt (n_ols K T : ℕ) (i : Fin n_ols) : i.1 < n_ols + 2 * K * T :=
  Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)

private lemma red_pair_lt (K T : ℕ) (k : Fin K) (t : Fin T) : k.1 * T + t.1 < K * T := by
  calc k.1 * T + t.1 < k.1 * T + T := Nat.add_lt_add_left t.2 _
    _ = (k.1 + 1) * T := by ring
    _ ≤ K * T := Nat.mul_le_mul_right T k.2

private lemma red_idx1_lt (n_ols K T : ℕ) (k : Fin K) (t : Fin T) :
    n_ols + 2 * (k.1 * T + t.1) < n_ols + 2 * K * T := by
  have := red_pair_lt K T k t
  rw [Nat.mul_assoc]; omega

private lemma red_idx2_lt (n_ols K T : ℕ) (k : Fin K) (t : Fin T) :
    n_ols + 2 * (k.1 * T + t.1) + 1 < n_ols + 2 * K * T := by
  have := red_pair_lt K T k t
  rw [Nat.mul_assoc]; omega

private abbrev redF1 {N : ℕ} (n_ols K T : ℕ) (hN : N = n_ols + 2 * K * T) : Fin n_ols → Fin N :=
  fun i ↦ ⟨i.1, hN ▸ red_ols_lt n_ols K T i⟩

private abbrev redF2 {N : ℕ} (n_ols K T : ℕ) (hN : N = n_ols + 2 * K * T) :
    Fin K × Fin T → Fin N :=
  fun p ↦ ⟨n_ols + 2 * (p.1.1 * T + p.2.1), hN ▸ red_idx1_lt n_ols K T p.1 p.2⟩

private abbrev redF3 {N : ℕ} (n_ols K T : ℕ) (hN : N = n_ols + 2 * K * T) :
    Fin K × Fin T → Fin N :=
  fun p ↦ ⟨n_ols + 2 * (p.1.1 * T + p.2.1) + 1, hN ▸ red_idx2_lt n_ols K T p.1 p.2⟩

/-- Algorithm for `thm:reduction` (`main.tex` L1550--1615, L2788--2802): oblivious to `D`,
`wStar`, and `SStar`, consuming interval endpoints `(l, r)`, set error `ε`, target accuracy `ζ`,
confidence `δ`, known bounds `(α, Λ, M, ρ, σ, μ_bd, W_bd)`, i.i.d. model samples `xy`, and
uniform rejection-sampling seeds `u`. -/
@[expose] def algReduction {d kS : ℕ} (l r : Fin kS → ℝ) (α Λ M ρ σ μ_bd W_bd ε ζ δ : ℝ)
    (xy : Fin (reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ) →
      EuclideanSpace ℝ (Fin d) × ℝ)
    (u : Fin (psgdBoosterReps (δ / 2)) →
      Fin (psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ) → Set.Ioo (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin d) :=
  let n_ols := olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd (δ / 2)
  let K := psgdBoosterReps (δ / 2)
  let T := psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ
  let hN := reductionSampleSize_def d α Λ M ρ σ μ_bd W_bd ζ δ
  let wHat := olsEstimator
    (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩).1)
    (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩).2)
  let seeds : Fin K → Fin T → GradientSamplerSeed d := fun k t ↦
    let idx1 : ℕ := n_ols + 2 * (k.1 * T + t.1)
    let idx2 : ℕ := idx1 + 1
    have hkt : k.1 * T + t.1 < K * T :=
      (Nat.add_lt_add_left t.2 _).trans_le
        ((Nat.succ_mul k.1 T).symm ▸ Nat.mul_le_mul_right T k.2)
    have h1 : idx1 < reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ :=
      hN ▸ (by
        rw [Nat.mul_assoc]
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hkt two_pos) _)
    have h2 : idx2 < reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ :=
      hN ▸ (by
        have hlt : 2 * (k.1 * T + t.1) + 1 < 2 * (K * T) := by omega
        rw [Nat.mul_assoc]; exact Nat.add_lt_add_left hlt _)
    (xy ⟨idx1, h1⟩, ((xy ⟨idx2, h2⟩).1, u k t))
  let P_set := projectionBall wHat (max Λ 1) (min ρ 1) α
  let κ := psgdLocalSCModulus α (max Λ 1) (max M 1) (min ρ 1)
  majorityBallSelect (ζ / 2) fun k ↦
    psgdOraclePostAvg P_set κ wHat (gradientSamplerVec l r (Real.sqrt ε)) (seeds k)

theorem algReduction_def {d kS : ℕ} (l r : Fin kS → ℝ) (α Λ M ρ σ μ_bd W_bd ε ζ δ : ℝ)
    (xy : Fin (reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ) →
      EuclideanSpace ℝ (Fin d) × ℝ)
    (u : Fin (psgdBoosterReps (δ / 2)) →
      Fin (psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ) → Set.Ioo (0 : ℝ) 1) :
    algReduction l r α Λ M ρ σ μ_bd W_bd ε ζ δ xy u =
      (let n_ols := olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd (δ / 2)
       let K := psgdBoosterReps (δ / 2)
       let T := psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ
       let hN := reductionSampleSize_def d α Λ M ρ σ μ_bd W_bd ζ δ
       let wHat := olsEstimator
         (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩).1)
         (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩).2)
       let seeds : Fin K → Fin T → GradientSamplerSeed d := fun k t ↦
         let idx1 : ℕ := n_ols + 2 * (k.1 * T + t.1)
         let idx2 : ℕ := idx1 + 1
         have hkt : k.1 * T + t.1 < K * T :=
           (Nat.add_lt_add_left t.2 _).trans_le
             ((Nat.succ_mul k.1 T).symm ▸ Nat.mul_le_mul_right T k.2)
         have h1 : idx1 < reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ :=
           hN ▸ (by
             rw [Nat.mul_assoc]
             exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hkt two_pos) _)
         have h2 : idx2 < reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ :=
           hN ▸ (by
             have hlt : 2 * (k.1 * T + t.1) + 1 < 2 * (K * T) := by omega
             rw [Nat.mul_assoc]; exact Nat.add_lt_add_left hlt _)
         (xy ⟨idx1, h1⟩, ((xy ⟨idx2, h2⟩).1, u k t))
       let P_set := projectionBall wHat (max Λ 1) (min ρ 1) α
       let κ := psgdLocalSCModulus α (max Λ 1) (max M 1) (min ρ 1)
       majorityBallSelect (ζ / 2) fun k ↦
         psgdOraclePostAvg P_set κ wHat (gradientSamplerVec l r (Real.sqrt ε)) (seeds k)) := rfl

/-- Explicit realized arithmetic + DGT19 operation count of `algReduction`. -/
@[expose] def algReductionWork {d kS : ℕ} (l r : Fin kS → ℝ) (α Λ M ρ σ μ_bd W_bd ε ζ δ : ℝ)
    (xy : Fin (reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ) →
      EuclideanSpace ℝ (Fin d) × ℝ)
    (u : Fin (psgdBoosterReps (δ / 2)) →
      Fin (psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ) → Set.Ioo (0 : ℝ) 1) : ℝ :=
  let n_ols := olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd (δ / 2)
  let K := psgdBoosterReps (δ / 2)
  let T := psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ
  let hN := reductionSampleSize_def d α Λ M ρ σ μ_bd W_bd ζ δ
  let wHat := olsEstimator
    (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩).1)
    (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩).2)
  let seeds : Fin K → Fin T → GradientSamplerSeed d := fun k t ↦
    let idx1 : ℕ := n_ols + 2 * (k.1 * T + t.1)
    let idx2 : ℕ := idx1 + 1
    have hkt : k.1 * T + t.1 < K * T :=
      (Nat.add_lt_add_left t.2 _).trans_le
        ((Nat.succ_mul k.1 T).symm ▸ Nat.mul_le_mul_right T k.2)
    have h1 : idx1 < reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ :=
      hN ▸ (by
        rw [Nat.mul_assoc]
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hkt two_pos) _)
    have h2 : idx2 < reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ :=
      hN ▸ (by
        have hlt : 2 * (k.1 * T + t.1) + 1 < 2 * (K * T) := by omega
        rw [Nat.mul_assoc]; exact Nat.add_lt_add_left hlt _)
    (xy ⟨idx1, h1⟩, ((xy ⟨idx2, h2⟩).1, u k t))
  let P_set := projectionBall wHat (max Λ 1) (min ρ 1) α
  let κ := psgdLocalSCModulus α (max Λ 1) (max M 1) (min ρ 1)
  (n_ols : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
    (∑ k : Fin K, ∑ t : Fin T,
      let w := psgdOracleIterates P_set κ wHat (gradientSamplerVec l r (Real.sqrt ε))
        (seeds k) t.1
      ((d : ℝ) + ((kS : ℝ) + 1) *
        (dgtSamplerSteps kS (survivalProb (seeds k t).2.1 w (⋃ i : Fin kS, Set.Icc (l i) (r i)))
          (Real.sqrt ε) : ℝ))) +
    (K : ℝ) ^ 2 * ((d : ℝ) + 1)

theorem algReductionWork_def {d kS : ℕ} (l r : Fin kS → ℝ) (α Λ M ρ σ μ_bd W_bd ε ζ δ : ℝ)
    (xy : Fin (reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ) →
      EuclideanSpace ℝ (Fin d) × ℝ)
    (u : Fin (psgdBoosterReps (δ / 2)) →
      Fin (psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ) → Set.Ioo (0 : ℝ) 1) :
    algReductionWork l r α Λ M ρ σ μ_bd W_bd ε ζ δ xy u =
      (let n_ols := olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd (δ / 2)
       let K := psgdBoosterReps (δ / 2)
       let T := psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ
       let hN := reductionSampleSize_def d α Λ M ρ σ μ_bd W_bd ζ δ
       let wHat := olsEstimator
         (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩).1)
         (fun i : Fin n_ols ↦ (xy ⟨i.1, hN ▸ Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩).2)
       let seeds : Fin K → Fin T → GradientSamplerSeed d := fun k t ↦
         let idx1 : ℕ := n_ols + 2 * (k.1 * T + t.1)
         let idx2 : ℕ := idx1 + 1
         have hkt : k.1 * T + t.1 < K * T :=
           (Nat.add_lt_add_left t.2 _).trans_le
             ((Nat.succ_mul k.1 T).symm ▸ Nat.mul_le_mul_right T k.2)
         have h1 : idx1 < reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ :=
           hN ▸ (by
             rw [Nat.mul_assoc]
             exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hkt two_pos) _)
         have h2 : idx2 < reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ :=
           hN ▸ (by
             have hlt : 2 * (k.1 * T + t.1) + 1 < 2 * (K * T) := by omega
             rw [Nat.mul_assoc]; exact Nat.add_lt_add_left hlt _)
         (xy ⟨idx1, h1⟩, ((xy ⟨idx2, h2⟩).1, u k t))
       let P_set := projectionBall wHat (max Λ 1) (min ρ 1) α
       let κ := psgdLocalSCModulus α (max Λ 1) (max M 1) (min ρ 1)
       (n_ols : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
         (∑ k : Fin K, ∑ t : Fin T,
           let w := psgdOracleIterates P_set κ wHat (gradientSamplerVec l r (Real.sqrt ε))
             (seeds k) t.1
           ((d : ℝ) + ((kS : ℝ) + 1) *
             (dgtSamplerSteps kS
               (survivalProb (seeds k t).2.1 w (⋃ i : Fin kS, Set.Icc (l i) (r i)))
               (Real.sqrt ε) : ℝ))) +
         (K : ℝ) ^ 2 * ((d : ℝ) + 1)) := rfl

private lemma reduction_index_split_injective {N : ℕ} (n_ols K T : ℕ)
    (hN : N = n_ols + 2 * K * T) :
    let f1 := redF1 n_ols K T hN
    let f2 := redF2 n_ols K T hN
    let f3 := redF3 n_ols K T hN
    Function.Injective f1 ∧ Function.Injective f2 ∧ Function.Injective f3 ∧
      (∀ i p, f1 i ≠ f2 p) ∧ (∀ i p, f1 i ≠ f3 p) ∧
      (∀ p q, f2 p ≠ f3 q) ∧ (∀ p q, p ≠ q → f2 p ≠ f2 q) ∧ (∀ p q, p ≠ q → f3 p ≠ f3 q) := by
  intro f1 f2 f3
  have hinj_pair : ∀ (k₁ k₂ : Fin K) (t₁ t₂ : Fin T),
      k₁.1 * T + t₁.1 = k₂.1 * T + t₂.1 → (k₁, t₁) = (k₂, t₂) := fun k₁ k₂ t₁ t₂ h ↦ by
    have hk : k₁.1 = k₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁.1 + 1) * T ≤ k₂.1 * T := Nat.mul_le_mul_right T (by omega)
        nlinarith [t₁.2, t₂.2]
      · have hle : (k₂.1 + 1) * T ≤ k₁.1 * T := Nat.mul_le_mul_right T (by omega)
        nlinarith [t₁.2, t₂.2]
    have ht : t₁.1 = t₂.1 := by rw [hk] at h; omega
    exact Prod.ext (Fin.ext hk) (Fin.ext ht)
  refine ⟨fun a b h ↦ Fin.ext (Fin.mk.inj h),
    fun p q h ↦ hinj_pair p.1 q.1 p.2 q.2 (by have := Fin.mk.inj h; omega),
    fun p q h ↦ hinj_pair p.1 q.1 p.2 q.2 (by have := Fin.mk.inj h; omega),
    fun i p h ↦ by have := Fin.mk.inj h; omega,
    fun i p h ↦ by have := Fin.mk.inj h; omega,
    fun p q h ↦ by have := Fin.mk.inj h; omega,
    fun p q hpq h ↦ hpq (hinj_pair p.1 q.1 p.2 q.2 (by have := Fin.mk.inj h; omega)),
    fun p q hpq h ↦ hpq (hinj_pair p.1 q.1 p.2 q.2 (by have := Fin.mk.inj h; omega))⟩

private lemma reduction_seeds_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d N n_ols K T : ℕ} (hN : N = n_ols + 2 * K * T)
    {xy : Fin N → Ω → Euc d × ℝ} (hxy_m : ∀ i, Measurable (xy i)) (hxy_indep : iIndepFun xy P)
    {u : Fin K → Fin T → Ω → Set.Ioo (0 : ℝ) 1} (hu_m : ∀ k t, Measurable (u k t))
    (hu_indep : iIndepFun (fun (p : Fin K × Fin T) ω ↦ u p.1 p.2 ω) P)
    (h_indep_xy_u : IndepFun (fun ω i ↦ xy i ω) (fun ω (p : Fin K × Fin T) ↦ u p.1 p.2 ω) P) :
    let f2 := redF2 n_ols K T hN
    let f3 := redF3 n_ols K T hN
    let seeds : Fin K → Fin T → Ω → GradientSamplerSeed d := fun k t ω ↦
      (xy (f2 (k, t)) ω, ((xy (f3 (k, t)) ω).1, u k t ω))
    (∀ k t, Measurable (seeds k t)) ∧
      iIndepFun (fun (p : Fin K × Fin T) ω ↦ seeds p.1 p.2 ω) P := by
  intro f2 f3 seeds
  obtain ⟨_, _, _, _, _, h23, h22, h33⟩ := reduction_index_split_injective n_ols K T hN
  have hseeds_m : ∀ k t, Measurable (seeds k t) := fun k t ↦
    (hxy_m (f2 (k, t))).prodMk ((measurable_fst.comp (hxy_m (f3 (k, t)))).prodMk (hu_m k t))
  let W : Fin N ⊕ Fin K × Fin T → Ω → (Euc d × ℝ) ⊕ Set.Ioo (0 : ℝ) 1 :=
    Sum.elim (fun i ω ↦ Sum.inl (xy i ω)) (fun (p : Fin K × Fin T) ω ↦ Sum.inr (u p.1 p.2 ω))
  have hW_indep : iIndepFun W P := iIndepFun_sumElim hxy_indep hu_indep h_indep_xy_u
  have hW_m : ∀ q, Measurable (W q) := fun q ↦ by
    cases q with
    | inl i => exact measurable_inl.comp (hxy_m i)
    | inr p => exact measurable_inr.comp (hu_m p.1 p.2)
  let sl : Fin K × Fin T → Set (Fin N ⊕ Fin K × Fin T) :=
    fun p ↦ {Sum.inl (f2 p), Sum.inl (f3 p), Sum.inr p}
  have hsl_disj : Pairwise fun p q ↦ Disjoint (sl p) (sl q) := fun p q hpq ↦ by
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact h22 p q hpq (Sum.inl.inj h)
    · exact h23 p q (Sum.inl.inj h)
    · cases h
    · exact h23 q p (Sum.inl.inj h).symm
    · exact h33 p q hpq (Sum.inl.inj h)
    · cases h
    · cases h
    · cases h
    · exact hpq (Sum.inr.inj h)
  let φ_seed : ∀ p : Fin K × Fin T,
      (Π q : sl p, (Euc d × ℝ) ⊕ Set.Ioo (0 : ℝ) 1) → GradientSamplerSeed d := fun p v ↦
    let v1 := Sum.elim id (fun _ ↦ ((0 : Euc d), (0 : ℝ))) (v ⟨Sum.inl (f2 p), by simp [sl]⟩)
    let v2 := Sum.elim id (fun _ ↦ ((0 : Euc d), (0 : ℝ))) (v ⟨Sum.inl (f3 p), by simp [sl]⟩)
    let v3 := Sum.elim (fun _ ↦ (⟨1 / 2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)) id
      (v ⟨Sum.inr p, by simp [sl]⟩)
    (v1, (v2.1, v3))
  have hφ_m : ∀ p, Measurable (φ_seed p) := fun p ↦ by
    have hm1 : Measurable (fun v : Π q : sl p, (Euc d × ℝ) ⊕ Set.Ioo (0 : ℝ) 1 ↦
        Sum.elim id (fun _ ↦ ((0 : Euc d), (0 : ℝ)))
          (v ⟨Sum.inl (f2 p), by simp [sl]⟩)) :=
      (measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)
    have hm2 : Measurable (fun v : Π q : sl p, (Euc d × ℝ) ⊕ Set.Ioo (0 : ℝ) 1 ↦
        (Sum.elim id (fun _ ↦ ((0 : Euc d), (0 : ℝ)))
          (v ⟨Sum.inl (f3 p), by simp [sl]⟩)).1) :=
      measurable_fst.comp ((measurable_id.sumElim measurable_const).comp (measurable_pi_apply _))
    have hm3 : Measurable (fun v : Π q : sl p, (Euc d × ℝ) ⊕ Set.Ioo (0 : ℝ) 1 ↦
        Sum.elim (fun _ ↦ (⟨1 / 2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)) id
          (v ⟨Sum.inr p, by simp [sl]⟩)) :=
      (measurable_const.sumElim measurable_id).comp (measurable_pi_apply _)
    exact hm1.prodMk (hm2.prodMk hm3)
  exact ⟨hseeds_m, iIndepFun_of_disjoint_slices hW_indep hW_m hsl_disj hφ_m⟩

private lemma reduction_seeds_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d N n_ols K T : ℕ} (hN : N = n_ols + 2 * K * T)
    {D : Measure (Euc d)} [SFinite D] {wStar : Euc d} {SStar : Set ℝ}
    {xy : Fin N → Ω → Euc d × ℝ} (hxy_m : ∀ i, Measurable (xy i)) (hxy_indep : iIndepFun xy P)
    (hxy_law : ∀ i, HasLaw (xy i) (truncatedModelMeasure D wStar SStar) P)
    {u : Fin K → Fin T → Ω → Set.Ioo (0 : ℝ) 1} (hu_m : ∀ k t, Measurable (u k t))
    (hu_indep : iIndepFun (fun (p : Fin K × Fin T) ω ↦ u p.1 p.2 ω) P)
    (hu_law : ∀ k t, HasLaw (u k t) unifIooMeasure P)
    (h_indep_xy_u : IndepFun (fun ω i ↦ xy i ω) (fun ω (p : Fin K × Fin T) ↦ u p.1 p.2 ω) P) :
    let f2 := redF2 n_ols K T hN
    let f3 := redF3 n_ols K T hN
    ∀ k t, HasLaw (fun ω ↦ (xy (f2 (k, t)) ω, ((xy (f3 (k, t)) ω).1, u k t ω)))
      (gradientSamplerSeedMeasure D wStar SStar) P := by
  intro f2 f3 k t
  obtain ⟨_, _, _, _, _, h23, _, _⟩ := reduction_index_split_injective n_ols K T hN
  let W : Fin N ⊕ Fin K × Fin T → Ω → (Euc d × ℝ) ⊕ Set.Ioo (0 : ℝ) 1 :=
    Sum.elim (fun i ω ↦ Sum.inl (xy i ω)) (fun (p : Fin K × Fin T) ω ↦ Sum.inr (u p.1 p.2 ω))
  have hW_indep : iIndepFun W P := iIndepFun_sumElim hxy_indep hu_indep h_indep_xy_u
  have hW_m : ∀ q, Measurable (W q) := fun q ↦ by
    cases q with
    | inl i => exact measurable_inl.comp (hxy_m i)
    | inr p => exact measurable_inr.comp (hu_m p.1 p.2)
  let s0 : Set (Fin N ⊕ Fin K × Fin T) := {Sum.inl (f2 (k, t))}
  let s1 : Set (Fin N ⊕ Fin K × Fin T) := {Sum.inl (f3 (k, t))}
  let s2 : Set (Fin N ⊕ Fin K × Fin T) := {Sum.inr (k, t)}
  have h01 : Disjoint s0 s1 := Set.disjoint_singleton.mpr fun h ↦
    h23 (k, t) (k, t) (Sum.inl.inj h)
  have h02 : Disjoint s0 s2 := Set.disjoint_singleton.mpr fun h ↦ by cases h
  have h12 : Disjoint s1 s2 := Set.disjoint_singleton.mpr fun h ↦ by cases h
  have hind_xy : IndepFun (xy (f2 (k, t)))
      (fun ω ↦ (xy (f3 (k, t)) ω, u k t ω)) P := by
    have h1 := hW_indep.indepFun_set s0 (s1 ∪ s2) (Set.disjoint_union_right.mpr ⟨h01, h02⟩) hW_m
    let g1 : (Π q : s0, (Euc d × ℝ) ⊕ Set.Ioo (0 : ℝ) 1) → Euc d × ℝ := fun v ↦
      Sum.elim id (fun _ ↦ ((0 : Euc d), (0 : ℝ))) (v ⟨Sum.inl (f2 (k, t)), by simp [s0]⟩)
    let g2 : (Π q : (s1 ∪ s2 : Set _), (Euc d × ℝ) ⊕ Set.Ioo (0 : ℝ) 1) →
        (Euc d × ℝ) × Set.Ioo (0 : ℝ) 1 := fun v ↦
      (Sum.elim id (fun _ ↦ ((0 : Euc d), (0 : ℝ)))
          (v ⟨Sum.inl (f3 (k, t)), Or.inl (by simp [s1])⟩),
        Sum.elim (fun _ ↦ (⟨1 / 2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)) id
          (v ⟨Sum.inr (k, t), Or.inr (by simp [s2])⟩))
    have hg1 : Measurable g1 :=
      (measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)
    have hg2 : Measurable g2 :=
      ((measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)).prodMk
        ((measurable_const.sumElim measurable_id).comp (measurable_pi_apply _))
    exact h1.comp hg1 hg2
  have hind_x2u : IndepFun (xy (f3 (k, t))) (u k t) P := by
    have h1 := hW_indep.indepFun_set s1 s2 h12 hW_m
    let g1 : (Π q : s1, (Euc d × ℝ) ⊕ Set.Ioo (0 : ℝ) 1) → Euc d × ℝ := fun v ↦
      Sum.elim id (fun _ ↦ ((0 : Euc d), (0 : ℝ))) (v ⟨Sum.inl (f3 (k, t)), by simp [s1]⟩)
    let g2 : (Π q : s2, (Euc d × ℝ) ⊕ Set.Ioo (0 : ℝ) 1) → Set.Ioo (0 : ℝ) 1 := fun v ↦
      Sum.elim (fun _ ↦ (⟨1 / 2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)) id
        (v ⟨Sum.inr (k, t), by simp [s2]⟩)
    have hg1 : Measurable g1 :=
      (measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)
    have hg2 : Measurable g2 :=
      (measurable_const.sumElim measurable_id).comp (measurable_pi_apply _)
    exact h1.comp hg1 hg2
  exact hasLaw_gradientSamplerSeed_of_indep (hxy_law _) (hxy_law _) (hu_law k t)
    (hxy_m _) (hxy_m _) (hu_m k t) hind_xy hind_x2u

private lemma reduction_f1_indep_seeds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d N n_ols K T : ℕ} (hN : N = n_ols + 2 * K * T)
    {xy : Fin N → Ω → Euc d × ℝ} (hxy_m : ∀ i, Measurable (xy i)) (hxy_indep : iIndepFun xy P)
    {u : Fin K → Fin T → Ω → Set.Ioo (0 : ℝ) 1} (hu_m : ∀ k t, Measurable (u k t))
    (h_indep_xy_u : IndepFun (fun ω i ↦ xy i ω) (fun ω (p : Fin K × Fin T) ↦ u p.1 p.2 ω) P) :
    let f1 := redF1 n_ols K T hN
    let f2 := redF2 n_ols K T hN
    let f3 := redF3 n_ols K T hN
    IndepFun (fun ω (i : Fin n_ols) ↦ xy (f1 i) ω)
      (fun ω k t ↦ (xy (f2 (k, t)) ω, ((xy (f3 (k, t)) ω).1, u k t ω))) P := by
  intro f1 f2 f3
  obtain ⟨_, _, _, h12, h13, _, _, _⟩ := reduction_index_split_injective n_ols K T hN
  let A : Ω → Fin n_ols → Euc d × ℝ := fun ω i ↦ xy (f1 i) ω
  let B : Ω → Fin K × Fin T → (Euc d × ℝ) × (Euc d × ℝ) :=
    fun ω p ↦ (xy (f2 p) ω, xy (f3 p) ω)
  let C : Ω → Unit := fun _ ↦ ()
  let U : Ω → Fin K × Fin T → Set.Ioo (0 : ℝ) 1 := fun ω p ↦ u p.1 p.2 ω
  have hA_m : Measurable A := measurable_pi_iff.mpr fun i ↦ hxy_m (f1 i)
  have hB_m : Measurable B :=
    measurable_pi_iff.mpr fun p ↦ (hxy_m (f2 p)).prodMk (hxy_m (f3 p))
  have hC_m : Measurable C := measurable_const
  have hU_m : Measurable U := measurable_pi_iff.mpr fun p ↦ hu_m p.1 p.2
  have hAB : IndepFun A B P := by
    let ψ : Fin K × Fin T × Fin 2 → Fin N :=
      fun q ↦ if q.2.2 = 0 then f2 (q.1, q.2.1) else f3 (q.1, q.2.1)
    have hdisj : ∀ i q, f1 i ≠ ψ q := fun i q ↦ by
      dsimp [ψ]; split_ifs
      · exact h12 i (q.1, q.2.1)
      · exact h13 i (q.1, q.2.1)
    have hslice := indepFun_pi_disjoint_slices hxy_indep hxy_m hdisj
    let pack : (Fin K × Fin T × Fin 2 → Euc d × ℝ) →
        (Fin K × Fin T → (Euc d × ℝ) × (Euc d × ℝ)) :=
      fun v p ↦ (v (p.1, p.2, 0), v (p.1, p.2, 1))
    have hpack : Measurable pack :=
      measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact hslice.comp measurable_id hpack
  have hABC : IndepFun (fun ω ↦ (A ω, B ω)) C P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro _ t _ _
    by_cases h : () ∈ t <;> simp [C, h]
  have hABCD : IndepFun (fun ω ↦ ((A ω, B ω), C ω)) U P := by
    let g : (Fin N → Euc d × ℝ) →
        ((Fin n_ols → Euc d × ℝ) × (Fin K × Fin T → (Euc d × ℝ) × (Euc d × ℝ))) × Unit :=
      fun v ↦ ((fun i ↦ v (f1 i), fun p ↦ (v (f2 p), v (f3 p))), ())
    have hg : Measurable g :=
      (((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (f1 i)).prodMk
        (measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply (f2 p)).prodMk
          (measurable_pi_apply (f3 p))))).prodMk measurable_const
    exact h_indep_xy_u.comp hg measurable_id
  have hswap := indepFun_prod_swap_four hA_m hB_m hC_m hU_m hAB hABC hABCD
  let proj2 : ((Fin K × Fin T → (Euc d × ℝ) × (Euc d × ℝ)) ×
      (Fin K × Fin T → Set.Ioo (0 : ℝ) 1)) →
      (Fin K → Fin T → GradientSamplerSeed d) :=
    fun p k t ↦ ((p.1 (k, t)).1, ((p.1 (k, t)).2.1, p.2 (k, t)))
  have hproj2 : Measurable proj2 :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun t ↦
      (measurable_fst.comp ((measurable_pi_apply (k, t)).comp measurable_fst)).prodMk
        ((measurable_fst.comp (measurable_snd.comp
          ((measurable_pi_apply (k, t)).comp measurable_fst))).prodMk
          ((measurable_pi_apply (k, t)).comp measurable_snd))
  exact hswap.comp measurable_fst hproj2

private lemma measurable_ols_pi (d n_ols : ℕ) :
    Measurable (fun v : Fin n_ols → Euc d × ℝ ↦
      olsEstimator (fun i ↦ (v i).1) (fun i ↦ (v i).2)) := by
  have hm : Measurable (fun v : Fin n_ols → Euc d × ℝ ↦
      (fun i ↦ (v i).1, fun i ↦ (v i).2)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have h := (measurable_olsEstimator d n_ols).comp hm
  dsimp only [Function.comp_def] at h
  exact h

private lemma reduction_work_sum_le {d kS K T : ℕ} (stepCap : ℝ) (f : Fin K → Fin T → ℝ)
    (hf : ∀ k t, f k t ≤ stepCap) :
    (∑ k : Fin K, ∑ t : Fin T, ((d : ℝ) + ((kS : ℝ) + 1) * f k t)) ≤
      (K : ℝ) * (T : ℝ) * ((d : ℝ) + ((kS : ℝ) + 1) * stepCap) := by
  have hks0 : (0 : ℝ) ≤ (kS : ℝ) + 1 := by positivity
  calc (∑ k : Fin K, ∑ t : Fin T, ((d : ℝ) + ((kS : ℝ) + 1) * f k t))
      ≤ ∑ _k : Fin K, ∑ _t : Fin T, ((d : ℝ) + ((kS : ℝ) + 1) * stepCap) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
        have := hf k t; gcongr
    _ = (K : ℝ) * (T : ℝ) * ((d : ℝ) + ((kS : ℝ) + 1) * stepCap) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma reduction_psgd_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d kS N n_ols K T : ℕ} (hN : N = n_ols + 2 * K * T)
    {D : Measure (Euc d)} [IsProbabilityMeasure D] {wStar : Euc d} {SStar : Set ℝ}
    {α Λ M ρ σ μ_bd W_bd C_R ε R_S ζ δ : ℝ}
    (hK_eq : K = psgdBoosterReps (δ / 2))
    (hT_eq : T = psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ)
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hsg : IsSubGaussianFeature D σ) (hμ_bd : ‖∫ x, x ∂D‖ ≤ μ_bd) (hW_bd : ‖wStar‖ ≤ W_bd)
    (hζ_pos : 0 < ζ) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (l r : Fin kS → ℝ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ reductionEpsReq d α Λ M ρ σ μ_bd W_bd C_R ζ)
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε)
    (hR_S0 : 0 ≤ R_S) (hS_sub : (⋃ i : Fin kS, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S)
    (hR_S_bd : R_S ≤ 8 * C_R * Real.sqrt (1 + Real.log (1 / α)) * (1 + W_bd) *
      (μ_bd + σ + max Λ 1 / α) * Real.sqrt (Real.log (1 / ε)))
    {xy : Fin N → Ω → Euc d × ℝ} (hxy_m : ∀ i, Measurable (xy i)) (hxy_indep : iIndepFun xy P)
    (hxy_law : ∀ i, HasLaw (xy i) (truncatedModelMeasure D wStar SStar) P)
    {u : Fin K → Fin T → Ω → Set.Ioo (0 : ℝ) 1} (hu_m : ∀ k t, Measurable (u k t))
    (hu_indep : iIndepFun (fun (p : Fin K × Fin T) ω ↦ u p.1 p.2 ω) P)
    (hu_law : ∀ k t, HasLaw (u k t) unifIooMeasure P)
    (h_indep_xy_u : IndepFun (fun ω i ↦ xy i ω) (fun ω (p : Fin K × Fin T) ↦ u p.1 p.2 ω) P)
    (wHatFn : (Fin n_ols → Euc d × ℝ) → Euc d) (hwHatFn_m : Measurable wHatFn)
    (hE_init :
      let f1 := redF1 n_ols K T hN
      1 - δ / 2 ≤ P.real {ω |
        wStar ∈ projectionBall (wHatFn (fun i ↦ xy (f1 i) ω)) (max Λ 1) (min ρ 1) α}) :
    let f1 := redF1 n_ols K T hN
    let f2 := redF2 n_ols K T hN
    let f3 := redF3 n_ols K T hN
    let wHat : Ω → Euc d := fun ω ↦ wHatFn (fun i ↦ xy (f1 i) ω)
    let seeds : Fin K → Fin T → Ω → GradientSamplerSeed d := fun k t ω ↦
      (xy (f2 (k, t)) ω, ((xy (f3 (k, t)) ω).1, u k t ω))
    let Λ' := max Λ 1
    let M' := max M 1
    let ρ' := min ρ 1
    let κ := psgdLocalSCModulus α Λ' M' ρ'
    let η := (δ / 4) / ((K : ℝ) * (T : ℝ))
    let stepCap := psgdStepCap d kS α Λ ρ σ W_bd ε (Real.sqrt ε) η
    1 - δ ≤ P.real {ω |
      ‖majorityBallSelect (ζ / 2) (fun k ↦ psgdOraclePostAvg (projectionBall (wHat ω) Λ' ρ' α)
        κ (wHat ω) (gradientSamplerVec l r (Real.sqrt ε)) (fun t ↦ seeds k t ω)) - wStar‖ ≤ ζ ∧
      ∀ (k : Fin K) (t : Fin T),
        (dgtSamplerSteps kS (survivalProb (seeds k t ω).2.1
          (psgdOracleIterates (projectionBall (wHat ω) Λ' ρ' α) κ (wHat ω)
            (gradientSamplerVec l r (Real.sqrt ε)) (fun s ↦ seeds k s ω) t.1)
          (⋃ i : Fin kS, Set.Icc (l i) (r i))) (Real.sqrt ε) : ℝ) ≤ stepCap} := by
  intro f1 f2 f3 wHat seeds Λ' M' ρ' κ η stepCap
  have hα0 := hmass.1; have hα1 := hmass.2.1
  have hR_S_eps : R_S ^ 2 * ε ^ (1 / 4 : ℝ) ≤ 1 :=
    sq_mul_rpow_quarter_le_one_of_le_reductionEpsReq hα0 hα1 hR_S0 hR_S_bd hε_pos hε_le
  have hε_base : ε ≤ psgdBaseEpsReq d α Λ M ρ σ μ_bd W_bd ζ :=
    hε_le.trans (by rw [reductionEpsReq_def]; exact min_le_left _ _)
  obtain ⟨hseeds_m, hseeds_indep⟩ :=
    reduction_seeds_indep hN hxy_m hxy_indep hu_m hu_indep h_indep_xy_u
  have hseeds_law :=
    reduction_seeds_law hN hxy_m hxy_indep hxy_law hu_m hu_indep hu_law h_indep_xy_u
  have hf1_seeds := reduction_f1_indep_seeds hN hxy_m hxy_indep hu_m h_indep_xy_u
  have hwHat_m : Measurable wHat := by
    have h := hwHatFn_m.comp (measurable_pi_iff.mpr fun i ↦ hxy_m (f1 i))
    dsimp only [Function.comp_def] at h
    exact h
  have h_indep_init_seeds : IndepFun (fun ω ↦ (wHat ω, l, r)) (fun ω k t ↦ seeds k t ω) P := by
    have hconst : Measurable (fun _ : Fin n_ols → Euc d × ℝ ↦ (l, r)) := measurable_const
    have h := hf1_seeds.comp (hwHatFn_m.prodMk hconst) measurable_id
    dsimp only [Function.comp_def, id_eq] at h
    exact h
  let E_init : Set Ω := {ω | wStar ∈ projectionBall (wHat ω) Λ' ρ' α}
  have hE_init_good : ∀ ω ∈ E_init,
      wStar ∈ projectionBall (wHat ω) Λ' ρ' α ∧
        responseMarginalMass D wStar wStar SStar
          (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε ∧
        (⋃ i : Fin kS, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S := fun ω hω ↦
    ⟨hω, hS_close, hS_sub⟩
  have hpsgd := psgd_given_warmStart_and_set hSStar hmass hmom hcons hsg hμ_bd hW_bd hε_pos
    hε_base hR_S0 hR_S_eps hζ_pos (half_pos hδ_pos).le (half_pos hδ_pos) (by linarith only [hδ_lt1])
    hwHat_m measurable_const measurable_const hE_init hE_init_good hK_eq hT_eq
    hseeds_m hseeds_indep hseeds_law h_indep_init_seeds
  have hprob := hpsgd.2
  rw [show δ / 2 + δ / 2 = δ by ring, show δ / 2 / 2 = δ / 4 by ring] at hprob
  refine hprob.trans (measureReal_mono (fun ω ⟨hacc, hsteps⟩ ↦ ⟨hacc, fun k t ↦ ?_⟩)
    (measure_ne_top _ _))
  exact (hsteps k t).2

/-- **Theorem E.2 (`thm:reduction`, `main.tex` L1550--1615 & L2766--2802)**: Given interval
endpoints `(l, r)` for $S = \bigcup_i [l_i, r_i] \subseteq [-R_S, R_S]$ with
$\mathcal{D}_y(w^\star; S^\star \triangle S) \le \varepsilon \le \mathrm{reductionEpsReq}$ and
$R_S$ bounded as in `thm:setLearningGuarantee`, `algReduction` consumes
`N = reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ` i.i.d. model samples and `K * T` uniform
seeds, outputs $\bar{w}$ satisfying $\|\bar{w} - w^\star\|_2 \le \zeta$, and executes within the
explicit operation bound using `psgdStepCap`, all with probability at least $1 - \delta$. -/
theorem reduction_parameter_estimation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d kS : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    {α Λ M ρ σ μ_bd W_bd C_R ε R_S ζ δ : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hsg : IsSubGaussianFeature D σ) (hμ_bd : ‖∫ x, x ∂D‖ ≤ μ_bd) (hW_bd : ‖wStar‖ ≤ W_bd)
    (hζ_pos : 0 < ζ) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    {l r : Fin kS → ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ reductionEpsReq d α Λ M ρ σ μ_bd W_bd C_R ζ)
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε)
    (hR_S0 : 0 ≤ R_S) (hS_sub : (⋃ i : Fin kS, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S)
    (hR_S_bd : R_S ≤ 8 * C_R * Real.sqrt (1 + Real.log (1 / α)) * (1 + W_bd) *
      (μ_bd + σ + max Λ 1 / α) * Real.sqrt (Real.log (1 / ε)))
    {xy : Fin (reductionSampleSize d α Λ M ρ σ μ_bd W_bd ζ δ) → Ω →
      EuclideanSpace ℝ (Fin d) × ℝ}
    (hxy_m : ∀ i, Measurable (xy i))
    (hxy_indep : iIndepFun xy P)
    (hxy_law : ∀ i, HasLaw (xy i) (truncatedModelMeasure D wStar SStar) P)
    {u : Fin (psgdBoosterReps (δ / 2)) → Fin (psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ) →
      Ω → Set.Ioo (0 : ℝ) 1}
    (hu_m : ∀ k t, Measurable (u k t))
    (hu_indep : iIndepFun (fun (p : Fin (psgdBoosterReps (δ / 2)) ×
      Fin (psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ)) ω ↦ u p.1 p.2 ω) P)
    (hu_law : ∀ k t, HasLaw (u k t) unifIooMeasure P)
    (h_indep_xy_u : IndepFun (fun ω i ↦ xy i ω)
      (fun ω (p : Fin (psgdBoosterReps (δ / 2)) ×
        Fin (psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ)) ↦ u p.1 p.2 ω) P) :
    let n_ols := olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd (δ / 2)
    let K := psgdBoosterReps (δ / 2)
    let T := psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ
    let η := (δ / 4) / ((K : ℝ) * (T : ℝ))
    let stepCap := psgdStepCap d kS α Λ ρ σ W_bd ε (Real.sqrt ε) η
    let workCap := (n_ols : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
      (K : ℝ) * (T : ℝ) * ((d : ℝ) + ((kS : ℝ) + 1) * stepCap) + (K : ℝ) ^ 2 * ((d : ℝ) + 1)
    1 - δ ≤ P.real {ω |
      ‖algReduction l r α Λ M ρ σ μ_bd W_bd ε ζ δ (fun i ↦ xy i ω) (fun k t ↦ u k t ω) -
        wStar‖ ≤ ζ ∧
      algReductionWork l r α Λ M ρ σ μ_bd W_bd ε ζ δ (fun i ↦ xy i ω) (fun k t ↦ u k t ω) ≤
        workCap} := by
  intro n_ols K T η stepCap workCap
  have hα0 := hmass.1; have hα1 := hmass.2.1
  have hρ0 := hcons.1; have hσ1 := hsg.1
  let Λ' := max Λ 1; let M' := max M 1; let ρ' := min ρ 1
  have hρ'0 : 0 < ρ' := lt_min hρ0 zero_lt_one; have hρ'1 : ρ' ≤ 1 := min_le_right ρ 1
  have hmom' : HasFeatureMomentBounds D Λ' M' := hmom.mono (le_max_left Λ 1) (le_max_left M 1)
  have hcons' : HasIdentifiableObsSecondMoment D wStar SStar ρ' :=
    hcons.mono hρ'0 (min_le_left ρ 1)
  let hN := reductionSampleSize_def d α Λ M ρ σ μ_bd W_bd ζ δ
  let f1 := redF1 n_ols K T hN
  let f2 := redF2 n_ols K T hN
  let f3 := redF3 n_ols K T hN
  have hf1 : Function.Injective f1 := (reduction_index_split_injective n_ols K T hN).1
  let wHatFn : (Fin n_ols → Euc d × ℝ) → Euc d :=
    fun v ↦ olsEstimator (fun i ↦ (v i).1) (fun i ↦ (v i).2)
  have hE_init : 1 - δ / 2 ≤ P.real {ω |
      wStar ∈ projectionBall (wHatFn (fun i ↦ xy (f1 i) ω)) Λ' ρ' α} := by
    have ⟨hvec, hmat⟩ := olsWarmStartSampleSize_ge_vec_mat hα0 hα1 hρ0 hσ1 hμ_bd hW_bd
      (half_pos hδ_pos) (by linarith only [hδ_lt1]) (le_refl n_ols)
    have hols_indep : iIndepFun (fun i ω ↦ ((xy (f1 i) ω).1, (xy (f1 i) ω).2)) P :=
      hxy_indep.precomp hf1
    have hols_law : ∀ i : Fin n_ols, HasLaw (fun ω ↦ ((xy (f1 i) ω).1, (xy (f1 i) ω).2))
        (truncatedModelMeasure D wStar SStar) P := fun i ↦ hxy_law (f1 i)
    exact measureReal_wStar_mem_projectionBall_of_rho_le_one hSStar hmass hmom' hcons' hρ'1
      hsg (olsWarmStartSampleSize_pos d α Λ ρ σ μ_bd W_bd (δ / 2)) hols_indep hols_law
      (half_pos hδ_pos) (by linarith only [hδ_lt1]) hvec hmat
  have hcore := reduction_psgd_core hN rfl rfl hSStar hmass hmom hcons hsg hμ_bd hW_bd
    hζ_pos hδ_pos hδ_lt1 l r hε_pos hε_le hS_close hR_S0 hS_sub hR_S_bd
    hxy_m hxy_indep hxy_law hu_m hu_indep hu_law h_indep_xy_u wHatFn
    (measurable_ols_pi d n_ols) hE_init
  refine hcore.trans (measureReal_mono (fun ω ⟨hacc, hsteps⟩ ↦ ?_) (measure_ne_top _ _))
  refine ⟨?_, ?_⟩
  · have halg : algReduction l r α Λ M ρ σ μ_bd W_bd ε ζ δ (fun i ↦ xy i ω) (fun k t ↦ u k t ω) =
        majorityBallSelect (ζ / 2) fun k ↦
          psgdOraclePostAvg (projectionBall (wHatFn (fun i ↦ xy (f1 i) ω)) Λ' ρ' α)
            (psgdLocalSCModulus α Λ' M' ρ') (wHatFn (fun i ↦ xy (f1 i) ω))
            (gradientSamplerVec l r (Real.sqrt ε))
            (fun t ↦ (xy (f2 (k, t)) ω, ((xy (f3 (k, t)) ω).1, u k t ω))) := by
      rw [algReduction_def]
    rw [halg]; exact hacc
  · have hwork_eq : algReductionWork l r α Λ M ρ σ μ_bd W_bd ε ζ δ (fun i ↦ xy i ω)
          (fun k t ↦ u k t ω) =
        (n_ols : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) + 1) + ((d : ℝ) ^ 3 + 1) +
          (∑ k : Fin K, ∑ t : Fin T,
            ((d : ℝ) + ((kS : ℝ) + 1) * (dgtSamplerSteps kS
              (survivalProb (xy (f3 (k, t)) ω).1
                (psgdOracleIterates (projectionBall (wHatFn (fun i ↦ xy (f1 i) ω)) Λ' ρ' α)
                  (psgdLocalSCModulus α Λ' M' ρ') (wHatFn (fun i ↦ xy (f1 i) ω))
                  (gradientSamplerVec l r (Real.sqrt ε))
                  (fun s ↦ (xy (f2 (k, s)) ω, ((xy (f3 (k, s)) ω).1, u k s ω))) t.1)
                (⋃ i : Fin kS, Set.Icc (l i) (r i))) (Real.sqrt ε) : ℝ))) +
          (K : ℝ) ^ 2 * ((d : ℝ) + 1) := by
      rw [algReductionWork_def]
    rw [hwork_eq]
    dsimp only [workCap]
    have hsum_le := reduction_work_sum_le (d := d) (kS := kS) stepCap
      (fun k t ↦ (dgtSamplerSteps kS (survivalProb (xy (f3 (k, t)) ω).1
        (psgdOracleIterates (projectionBall (wHatFn (fun i ↦ xy (f1 i) ω)) Λ' ρ' α)
          (psgdLocalSCModulus α Λ' M' ρ') (wHatFn (fun i ↦ xy (f1 i) ω))
          (gradientSamplerVec l r (Real.sqrt ε))
          (fun s ↦ (xy (f2 (k, s)) ω, ((xy (f3 (k, s)) ω).1, u k s ω))) t.1)
        (⋃ i : Fin kS, Set.Icc (l i) (r i))) (Real.sqrt ε) : ℝ))
      (fun k t ↦ hsteps k t)
    linarith [hsum_le]

end ReductionTheorem

end Papers.arxiv_2602_12534

end
