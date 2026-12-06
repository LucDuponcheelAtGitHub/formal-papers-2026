module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vydhourie Thiyageswaran, Alex Kokot,
   Jennifer Brennan, Marina Meilă, Christina Lee Yu, Maryam Fazel, "Optimal Design under
   Interference, Homophily, and Robustness Trade-offs", arXiv:2601.17145 (v3),
   https://arxiv.org/abs/2601.17145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17145.MSEBounds

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Basic

/-!
# MSE Generalizations, Kernel Specializations, and MIP-to-SDP Lifting

Formalizes the overview factorization (Theorem 1, Section 1.1), multi-kernel specializations
(Appendix F.1, Examples 8--10), covariate balancing kernel `(C Cᵀ)⁻¹`, disaggregated
deterministic/stochastic residual bounds, and the Difference-in-Means MIP-to-SDP lifting
identity (Appendix I, Remark 9) of `arXiv:2601.17145v3`.

## Main declarations

* `mse_bound_general_HT_symmetric_short`, `mse_bound_general_HT_factored`,
  `mse_bound_general_HT_short`: `(C / n²) * (Δ Tr(1 1ᵀ X) + C₁ η Tr(L† X) + C₂ κ ‖X‖_q +
  C₃ γ Tr(L X))` overview factorizations for `p = 1 / 2` and general `p ∈ (0, 1)`.
* `covariancePseudoInverse_covariancePseudoInverse`, `mse_bound_general_HT_multi_kernel_chi`:
  involutive pseudoinverse `(L†)† = L` on PSD matrices and recovery of the `χ(η, γ, κ)` bound
  from `mse_bound_general_HT_network_kernels`.
* `covariancePseudoInverse_mul_transpose_inv`, `isKernelHomophilous_mul_transpose_inv_mulVec`,
  `mse_bound_covariate_balancing`: covariate balancing kernel `(C Cᵀ)⁻¹` specialization yielding
  `η Tr(C Cᵀ X)`.
* `mse_bound_disaggregated_residuals`: disaggregated `ι_εα = Fin 2` specialization separating
  deterministic `‖X‖_∞` (`q = ⊤, q* = 1`) and stochastic Frobenius `‖X‖₂` (`q = 2, q* = 2`)
  residual penalties.
* `mipObjective`, `sdpDiMObjective`, `trace_mul_vecMulVec`,
  `rademacher_lift_sdp_feasible_and_eq`, `sdpDiMObjective_le_mipObjective`: exact lifting of
  balanced Rademacher vectors `x` to rank-one SDP matrices `X = x xᵀ` at `κ = 0`.

## Source correspondence

* Section 1.1, Theorem 1: `mse_bound_general_HT_symmetric_short`, `mse_bound_general_HT_short`.
* Appendix F.1, Example 8: `mse_bound_general_HT_multi_kernel_chi`.
* Appendix F.1, Example 9: `mse_bound_covariate_balancing`.
* Appendix F.1, Example 10: `mse_bound_disaggregated_residuals`.
* Appendix I, Remark 9: `mipObjective`, `sdpDiMObjective`, `rademacher_lift_sdp_feasible_and_eq`.

## Formalization notes

* In Theorem 11 (Appendix F.1 of `arXiv:2601.17145v3`), the display omits parentheses around the
  inner sums over `i` (so `β_f²` fails to distribute onto `∑_{i=1}^{N_f'} κ_f^i ‖X‖_{q_f^i}`),
  and writes `β₁, β₂` in `(a β₁ + b β₂)²` while indexing the sum by `β_f` (`f ∈ {α, φ}`).
* In Appendix F.1, Example 8 (`arXiv:2601.17145v3`), the specialization example swaps `L` and
  `L†` by setting `𝒦_α¹ = 𝒦_φ¹ = L†` and `𝒦_α² = L`; since Theorem 11 introduces `(𝒦_f^i)†`,
  recovering `η Tr(L† X)` and `γ Tr(L X)` requires `𝒦_α¹ = 𝒦_φ¹ = L` and `𝒦_α² = L†`
  (using `(L†)† = L`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder

namespace Papers.arxiv_2601_17145

section OverviewFactorization

universe u v

/-- Informal overview **Theorem 1** (Section 1.1)
(Theorem 1, Section 1.1) in the symmetric `p = 1 / 2` regime, witnessed by universal constants
`C = 28`, `C₁ = 5 / 4`, `C₂ = 5 / 4`, and `C₃ = 1` via `mse_bound_general_HT_symmetric`. -/
theorem mse_bound_general_HT_symmetric_short :
    ∃ C C₁ C₂ C₃ : ℝ, 0 < C ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
        {P : Measure Ω} [IsProbabilityMeasure P] {L : Matrix ι ι ℝ} (_ : IsConnectedLaplacian L)
        {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (_ : q⁻¹ + qStar⁻¹ = 1)
        (a b : ℝ) {η γ κ δ : ℝ} {z : Ω → ι → ℝ} (_ : ∀ ω, IsBinaryVec (z ω))
        (_ : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
        (_ : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 0)
        {hα hφ : ι → ℝ} (_ : IsHomophilous L η hα) (_ : IsHomophilous L η hφ)
        (_ : dotProduct hα (onesVec ι) = 0) (_ : dotProduct hφ (onesVec ι) = 0)
        {εα εφ : Ω → ι → ℝ} (_ : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
        (_ : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (_ : IndepFun z εα P)
        (_ : IndepFun z εφ P) (_ : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
        (_ : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
        (_ : s 0 = 0) (_ : s (onesVec ι) = 0) (_ : IsInterferent L γ s)
        (_ : ∀ z', IsBinaryVec z' →
          (dotProduct (s z') ((1 / (Fintype.card ι : ℝ)) • onesVec ι)) ^ 2 ≤ δ)
        (_ : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P),
        let α := fun ω ↦ a • onesVec ι + hα + εα ω
        let φ := fun ω ↦ b • onesVec ι + hφ + εφ ω
        let X := secondMomentMatrix P (fun ω ↦ binaryToRademacher (z ω))
        let Δ := (a + b / 2) ^ 2 + δ
        let n := (Fintype.card ι : ℝ)
        ∫ ω, (horvitzThompsonEst (1 / 2) (z ω) (potentialOutcome (α ω) (φ ω) s (z ω)) -
            gate (α ω) (φ ω) s) ^ 2 ∂P ≤
          (C / n ^ 2) * (Δ * (onesMatrix ι * X).trace +
            C₁ * η * (L.covariancePseudoInverse * X).trace +
            C₂ * κ * matrixSchattenNorm q X + C₃ * γ * (L * X).trace) := by
  refine ⟨28, 5 / 4, 5 / 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro Ω ι _ _ _ _ P _ L hL q qStar _ _ hconj a b η γ κ δ z hz hx_lp hmean hα hφ hhα hhφ
    hhα0 hhφ0 εα εφ hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd s hs0 hs1 hs_int hs_mean hs_lp
    α φ X Δ n
  have hsym := mse_bound_general_HT_symmetric hL hconj a b hz hx_lp hmean hhα hhφ hhα0 hhφ0
    hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd hs0 hs1 hs_int hs_mean hs_lp
  refine hsym.trans_eq ?_
  dsimp only [X, Δ, n]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Explicit `p`-dependent factorization of `mse_bound_general_HT` (Theorem 1, Section 1.1)
with `C(p) = 7 / (4 p² (1 - p)²)`, `C₁(p) = C₂(p) = 1 + (1 - p)²`, `C₃(p) = 1`, and
`Δ(p) = (a + (1 - p) b)² + δ`. -/
theorem mse_bound_general_HT_factored {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1)
    (a b : ℝ) {η γ κ δ : ℝ} {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1)
    {hα hφ : ι → ℝ} (hhα : IsHomophilous L η hα) (hhφ : IsHomophilous L η hφ)
    (hhα0 : dotProduct hα (onesVec ι) = 0) (hhφ0 : dotProduct hφ (onesVec ι) = 0)
    {εα εφ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (hεα_ind : IndepFun z εα P)
    (hεφ_ind : IndepFun z εφ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s)
    (hs_mean : ∀ z', IsBinaryVec z' →
      (dotProduct (s z') ((1 / (Fintype.card ι : ℝ)) • onesVec ι)) ^ 2 ≤ δ)
    (hs_lp : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P) :
    let α := fun ω ↦ a • onesVec ι + hα + εα ω
    let φ := fun ω ↦ b • onesVec ι + hφ + εφ ω
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    let n := (Fintype.card ι : ℝ)
    let C := 7 / (4 * p ^ 2 * (1 - p) ^ 2)
    let C₁ := 1 + (1 - p) ^ 2
    let Δ := (a + (1 - p) * b) ^ 2 + δ
    ∫ ω, (horvitzThompsonEst p (z ω) (potentialOutcome (α ω) (φ ω) s (z ω)) -
        gate (α ω) (φ ω) s) ^ 2 ∂P ≤
      (C / n ^ 2) * (Δ * (onesMatrix ι * X).trace +
        C₁ * η * (L.covariancePseudoInverse * X).trace +
        C₁ * κ * matrixSchattenNorm q X + γ * (L * X).trace) := by
  intro α φ X n C C₁ Δ
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1p_ne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hgen := mse_bound_general_HT hL hp0 hp1 hconj a b hz hx_lp hmean hhα hhφ hhα0 hhφ0
    hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd hs0 hs1 hs_int hs_mean hs_lp
  refine hgen.trans_eq ?_
  dsimp only [X, C, C₁, Δ, n]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  field_simp [hn_ne, hp_ne, h1p_ne]
  ring

/-- `p`-dependent overview form of Theorem 1 (Section 1.1)
(Theorem 1, Section 1.1) for arbitrary `p ∈ (0, 1)`. -/
theorem mse_bound_general_HT_short :
    ∃ C C₁ C₂ C₃ : ℝ → ℝ,
      (∀ {p : ℝ}, 0 < p → p < 1 → 0 < C p ∧ 0 < C₁ p ∧ 0 < C₂ p ∧ 0 < C₃ p) ∧
      ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
        {P : Measure Ω} [IsProbabilityMeasure P] {L : Matrix ι ι ℝ} (_ : IsConnectedLaplacian L)
        {p : ℝ} (_ : 0 < p) (_ : p < 1)
        {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (_ : q⁻¹ + qStar⁻¹ = 1)
        (a b : ℝ) {η γ κ δ : ℝ} {z : Ω → ι → ℝ} (_ : ∀ ω, IsBinaryVec (z ω))
        (_ : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
        (_ : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1)
        {hα hφ : ι → ℝ} (_ : IsHomophilous L η hα) (_ : IsHomophilous L η hφ)
        (_ : dotProduct hα (onesVec ι) = 0) (_ : dotProduct hφ (onesVec ι) = 0)
        {εα εφ : Ω → ι → ℝ} (_ : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P)
        (_ : ∀ i, MemLp (fun ω ↦ εφ ω i) 2 P) (_ : IndepFun z εα P)
        (_ : IndepFun z εφ P) (_ : matrixSchattenNorm qStar (secondMomentMatrix P εα) ≤ κ)
        (_ : matrixSchattenNorm qStar (secondMomentMatrix P εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
        (_ : s 0 = 0) (_ : s (onesVec ι) = 0) (_ : IsInterferent L γ s)
        (_ : ∀ z', IsBinaryVec z' →
          (dotProduct (s z') ((1 / (Fintype.card ι : ℝ)) • onesVec ι)) ^ 2 ≤ δ)
        (_ : ∀ i, MemLp (fun ω ↦ s (z ω) i) 2 P),
        let α := fun ω ↦ a • onesVec ι + hα + εα ω
        let φ := fun ω ↦ b • onesVec ι + hφ + εφ ω
        let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
        let Δ := (a + (1 - p) * b) ^ 2 + δ
        let n := (Fintype.card ι : ℝ)
        ∫ ω, (horvitzThompsonEst p (z ω) (potentialOutcome (α ω) (φ ω) s (z ω)) -
            gate (α ω) (φ ω) s) ^ 2 ∂P ≤
          (C p / n ^ 2) * (Δ * (onesMatrix ι * X).trace +
            C₁ p * η * (L.covariancePseudoInverse * X).trace +
            C₂ p * κ * matrixSchattenNorm q X + C₃ p * γ * (L * X).trace) := by
  refine ⟨fun p ↦ 7 / (4 * p ^ 2 * (1 - p) ^ 2), fun p ↦ 1 + (1 - p) ^ 2,
    fun p ↦ 1 + (1 - p) ^ 2, fun _ ↦ 1, fun hp0 hp1 ↦ ?_, ?_⟩
  · refine ⟨div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hp0))
      (sq_pos_of_pos (sub_pos.mpr hp1))), by positivity, by positivity, one_pos⟩
  · intro Ω ι _ _ _ _ P _ L hL p hp0 hp1 q qStar _ _ hconj a b η γ κ δ z hz hx_lp hmean
      hα hφ hhα hhφ hhα0 hhφ0 εα εφ hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd s hs0 hs1
      hs_int hs_mean hs_lp α φ X Δ n
    have hfac := mse_bound_general_HT_factored hL hp0 hp1 hconj a b hz hx_lp hmean
      hhα hhφ hhα0 hhφ0 hεα_lp hεφ_lp hεα_ind hεφ_ind hεα_bd hεφ_bd hs0 hs1 hs_int hs_mean hs_lp
    refine hfac.trans_eq ?_
    dsimp only [X, Δ, n]
    ring

end OverviewFactorization

section KernelSpecializations

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Pseudoinverse involution `(L†)† = L` for any real positive-semidefinite matrix `L`. -/
theorem covariancePseudoInverse_covariancePseudoInverse [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) : L.covariancePseudoInverse.covariancePseudoInverse = L :=
  Matrix.covariancePseudoInverse_covariancePseudoInverse hL

/-- Multi-kernel specialization (Appendix F.1, Example 8): instantiating
`mse_bound_general_HT_network_kernels` with `ι_hα = Fin 2` (`Kα = ![L, L†]`, `ηα = ![η, γ]`),
`ι_hφ = Fin 1` (`Kφ = ![L]`, `ηφ = ![η]`), `ι_εα = Fin 1`, and `ι_εφ = Fin 1` recovers the
`χ(η, γ, κ)` bound with constant interference `s(z) = s₀` and factor `N + 1 = 6`. -/
theorem mse_bound_general_HT_multi_kernel_chi [DecidableEq ι] [Nonempty ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {q qStar : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ qStar)]
    (hconj : q⁻¹ + qStar⁻¹ = 1) (a b : ℝ) {η γ κ : ℝ} {z : Ω → ι → ℝ}
    (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1)
    {hα₀ hφ₀ s₀ : ι → ℝ} (hhα : IsHomophilous L η hα₀) (hhφ : IsHomophilous L η hφ₀)
    (hhα0 : dotProduct hα₀ (onesVec ι) = 0) (hhφ0 : dotProduct hφ₀ (onesVec ι) = 0)
    (hs₀_int : dotProduct s₀ (L.covariancePseudoInverse *ᵥ s₀) ≤ γ)
    (hs₀_mean0 : dotProduct s₀ (onesVec ι) = 0)
    {εα₀ εφ₀ : Ω → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα₀ ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ₀ ω i) 2 P) (hεα_ind : IndepFun z εα₀ P)
    (hεφ_ind : IndepFun z εφ₀ P) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P εα₀) ≤ κ)
    (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P εφ₀) ≤ κ) :
    let α := fun ω ↦ a • onesVec ι + hα₀ + εα₀ ω
    let φ := fun ω ↦ b • onesVec ι + hφ₀ + εφ₀ ω
    let β₁ := 1 / (2 * (Fintype.card ι : ℝ) * p * (1 - p))
    let β₂ := 1 / (2 * (Fintype.card ι : ℝ) * p)
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (horvitzThompsonEst p (z ω) (potentialOutcome (α ω) (φ ω) (fun _ ↦ s₀) (z ω)) -
        gate (α ω) (φ ω) (fun _ ↦ s₀)) ^ 2 ∂P ≤
      6 * ((a * β₁ + b * β₂) ^ 2 * (onesMatrix ι * X).trace +
        (((γ * β₁ ^ 2) • L + (η * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse) * X).trace +
        κ * (β₁ ^ 2 + β₂ ^ 2) * matrixSchattenNorm q X) := by
  intro α φ β₁ β₂ X
  have horth : ∀ {g : ι → ℝ}, dotProduct g (onesVec ι) = 0 →
      ∀ v : ι → ℝ, L *ᵥ v = 0 → dotProduct g v = 0 := by
    intro g hg v hv
    obtain ⟨c, rfl⟩ := (hL.2 v).mp hv
    rw [show (fun _ : ι ↦ c) = c • onesVec ι from by ext; simp, dotProduct_smul, hg, smul_zero]
  have hq : ∀ k : Fin 1, Fact (1 ≤ ![q] k) := fun k ↦ by
    fin_cases k
    simpa only [Fin.zero_eta, Matrix.cons_val_zero] using inferInstanceAs (Fact (1 ≤ q))
  have hqStar : ∀ k : Fin 1, Fact (1 ≤ ![qStar] k) := fun k ↦ by
    fin_cases k
    simpa only [Fin.zero_eta, Matrix.cons_val_zero] using inferInstanceAs (Fact (1 ≤ qStar))
  have hnk := mse_bound_general_HT_network_kernels (ι_hα := Fin 2) (ι_hφ := Fin 1)
    (ι_εα := Fin 1) (ι_εφ := Fin 1) hp0 hp1 a b hz hx_lp hmean
    (Kα := ![L, L.covariancePseudoInverse])
    (fun k ↦ by fin_cases k; exacts [hL.1, Matrix.posSemidef_covariancePseudoInverse L])
    (ηα := ![η, γ]) (hα := ![hα₀, s₀])
    (fun k ↦ by fin_cases k; exacts [hhα, hs₀_int])
    (fun k v hv ↦ by
      fin_cases k
      · exact horth hhα0 v hv
      · exact horth hs₀_mean0 v ((covariancePseudoInverse_mulVec_eq_zero_iff hL.1 v).mp hv))
    (Kφ := ![L]) (fun k ↦ by fin_cases k; exact hL.1) (ηφ := ![η]) (hφ := ![hφ₀])
    (fun k ↦ by fin_cases k; exact hhφ)
    (fun k v hv ↦ by fin_cases k; exact horth hhφ0 v hv)
    (qα := ![q]) (qStarα := ![qStar]) (fun k ↦ by fin_cases k; exact hconj) (κα := ![κ])
    (εα := ![εα₀])
    (fun k i ↦ by fin_cases k; exact hεα_lp i) (fun k ↦ by fin_cases k; exact hεα_ind)
    (fun k ↦ by fin_cases k; exact hεα_bd)
    (qφ := ![q]) (qStarφ := ![qStar]) (fun k ↦ by fin_cases k; exact hconj) (κφ := ![κ])
    (εφ := ![εφ₀])
    (fun k i ↦ by fin_cases k; exact hεφ_lp i) (fun k ↦ by fin_cases k; exact hεφ_ind)
    (fun k ↦ by fin_cases k; exact hεφ_bd)
  dsimp only at hnk
  have hpot_eq : ∀ (α₁ φ₁ : ι → ℝ) (s₁ : (ι → ℝ) → ι → ℝ) (z₁ : ι → ℝ),
      potentialOutcome α₁ φ₁ s₁ z₁ = fun i ↦ α₁ i + φ₁ i * z₁ i + s₁ z₁ i :=
    fun _ _ _ _ ↦ rfl
  have hpot : ∀ ω, potentialOutcome (a • onesVec ι + ∑ k : Fin 2, ![hα₀, s₀] k + ∑ k : Fin 1,
        ![εα₀] k ω) (b • onesVec ι + ∑ k : Fin 1, ![hφ₀] k + ∑ k : Fin 1, ![εφ₀] k ω)
        (fun _ ↦ 0) (z ω) =
      potentialOutcome (α ω) (φ ω) (fun _ ↦ s₀) (z ω) := by
    intro ω
    ext i
    simp only [hpot_eq, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, α, φ, Pi.add_apply, Pi.zero_apply]
    ring
  have hgate_eq : ∀ (α₁ φ₁ : ι → ℝ) (s₁ : (ι → ℝ) → ι → ℝ), gate α₁ φ₁ s₁ =
      (1 / (Fintype.card ι : ℝ)) * dotProduct (onesVec ι)
        (potentialOutcome α₁ φ₁ s₁ (onesVec ι) - potentialOutcome α₁ φ₁ s₁ 0) :=
    fun _ _ _ ↦ rfl
  have hgate : ∀ ω, gate (a • onesVec ι + ∑ k : Fin 2, ![hα₀, s₀] k + ∑ k : Fin 1,
        ![εα₀] k ω) (b • onesVec ι + ∑ k : Fin 1, ![hφ₀] k + ∑ k : Fin 1, ![εφ₀] k ω)
        (fun _ ↦ 0) =
      gate (α ω) (φ ω) (fun _ ↦ s₀) := by
    intro ω
    simp only [hgate_eq, hpot_eq, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, α, φ, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, onesVec_apply,
      dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hpot, hgate] at hnk
  refine hnk.trans_eq ?_
  simp only [Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, covariancePseudoInverse_covariancePseudoInverse hL.1]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  rw [show (((2 + 1 + 1 + 1 + 1 : ℕ) : ℝ)) = 6 by norm_num]
  dsimp only [β₁, β₂, X]
  ring

section CovariateBalancing

/-- For a covariate matrix `C : Matrix ι d ℝ` with positive-definite Gram matrix `C * Cᵀ`,
the pseudoinverse of `(C * Cᵀ)⁻¹` recovers `C * Cᵀ`. -/
theorem covariancePseudoInverse_mul_transpose_inv [DecidableEq ι] {d : Type*} [Fintype d]
    {C : Matrix ι d ℝ} (hCC : (C * Cᵀ).PosDef) :
    ((C * Cᵀ)⁻¹).covariancePseudoInverse = C * Cᵀ := by
  let _ : Invertible (C * Cᵀ) := hCC.isUnit.invertible
  rw [Matrix.covariancePseudoInverse_of_posDef hCC.inv, Matrix.inv_inv_of_invertible]

/-- Linear covariate model `h = C *ᵥ β` with `‖β‖₂² ≤ η` satisfies `(η, (C * Cᵀ)⁻¹)`-homophily
whenever `(C * Cᵀ).PosDef`. -/
theorem isKernelHomophilous_mul_transpose_inv_mulVec [DecidableEq ι] {d : Type*} [Fintype d]
    {C : Matrix ι d ℝ} (hCC : (C * Cᵀ).PosDef) {η : ℝ} {β : d → ℝ} (hβ : dotProduct β β ≤ η) :
    IsKernelHomophilous (C * Cᵀ)⁻¹ η (C *ᵥ β) := by
  let u : ι → ℝ := (C * Cᵀ)⁻¹ *ᵥ (C *ᵥ β)
  let w : d → ℝ := Cᵀ *ᵥ u
  have hmul : (C * Cᵀ) * (C * Cᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hCC.isUnit)
  have hCu : (C * Cᵀ) *ᵥ u = C *ᵥ β := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hbw : dotProduct β w = dotProduct (C *ᵥ β) u := by
    simp only [w, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hww : dotProduct w w = dotProduct β w := by
    have h1 : dotProduct w w = dotProduct u ((C * Cᵀ) *ᵥ u) := by
      simp only [w, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.mul_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h1, hCu, dotProduct_comm u, hbw]
  have hdiff_nn : 0 ≤ dotProduct (β - w) (β - w) := by
    simp only [dotProduct, Pi.sub_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hdiff_eq : dotProduct (β - w) (β - w) = dotProduct β β - dotProduct β w := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w β, hww]
    ring
  change dotProduct (C *ᵥ β) u ≤ η
  rw [← hbw]
  linarith

/-- Covariate balancing kernel `(C Cᵀ)⁻¹` specialization (Appendix F.1, Example 9):
instantiating `mse_bound_general_HT_network_kernels` with `Kα 0 = (C * Cᵀ)⁻¹` for a linear
covariate term `C *ᵥ β` (`‖β‖₂² ≤ η`) produces the covariate discrepancy penalty
`η Tr(C Cᵀ X)`. -/
theorem mse_bound_covariate_balancing [Nonempty ι] {d : Type*} [Fintype d] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Matrix ι d ℝ} (hCC : (C * Cᵀ).PosDef)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : ℝ) {η : ℝ} {β : d → ℝ}
    (hβ : dotProduct β β ≤ η) {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1) :
    let α := fun _ : Ω ↦ a • onesVec ι + C *ᵥ β
    let φ := fun _ : Ω ↦ b • onesVec ι
    let β₁ := 1 / (2 * (Fintype.card ι : ℝ) * p * (1 - p))
    let β₂ := 1 / (2 * (Fintype.card ι : ℝ) * p)
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (horvitzThompsonEst p (z ω) (potentialOutcome (α ω) (φ ω) (fun _ ↦ 0) (z ω)) -
        gate (α ω) (φ ω) (fun _ ↦ 0)) ^ 2 ∂P ≤
      2 * ((a * β₁ + b * β₂) ^ 2 * (onesMatrix ι * X).trace +
        β₁ ^ 2 * (η * ((C * Cᵀ) * X).trace)) := by
  classical
  intro α φ β₁ β₂ X
  have hinv_pd : ((C * Cᵀ)⁻¹).PosDef := hCC.inv
  have hempty_fact : ∀ k : Empty, Fact (1 ≤ (Empty.elim k : ℝ≥0∞)) := fun k ↦ k.elim
  have hnk := mse_bound_general_HT_network_kernels (ι_hα := Fin 1) (ι_hφ := Empty)
    (ι_εα := Empty) (ι_εφ := Empty) hp0 hp1 a b hz hx_lp hmean
    (Kα := ![(C * Cᵀ)⁻¹]) (fun k ↦ by fin_cases k; exact hinv_pd.posSemidef)
    (ηα := ![η]) (hα := ![C *ᵥ β])
    (fun k ↦ by fin_cases k; exact isKernelHomophilous_mul_transpose_inv_mulVec hCC hβ)
    (fun k v hv ↦ by
      fin_cases k
      have hv0 : v = 0 := hinv_pd.mulVec_injective (hv.trans (Matrix.mulVec_zero _).symm)
      rw [hv0, dotProduct_zero])
    (Kφ := Empty.elim) (fun k ↦ k.elim) (ηφ := Empty.elim) (hφ := Empty.elim)
    (fun k ↦ k.elim) (fun k ↦ k.elim)
    (qα := Empty.elim) (qStarα := Empty.elim) (fun k ↦ k.elim) (κα := Empty.elim)
    (εα := Empty.elim) (fun k ↦ k.elim) (fun k ↦ k.elim) (fun k ↦ k.elim)
    (qφ := Empty.elim) (qStarφ := Empty.elim) (fun k ↦ k.elim) (κφ := Empty.elim)
    (εφ := Empty.elim) (fun k ↦ k.elim) (fun k ↦ k.elim) (fun k ↦ k.elim)
  dsimp only at hnk
  simp only [Fintype.card_fin, Fintype.card_empty, Fin.sum_univ_one, Finset.univ_eq_empty,
    Finset.sum_empty, Matrix.cons_val_zero, add_zero,
    covariancePseudoInverse_mul_transpose_inv hCC] at hnk
  refine hnk.trans_eq ?_
  dsimp only [α, φ, β₁, β₂, X]
  rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]
  ring

end CovariateBalancing

section DisaggregatedResiduals

private lemma matrixSchattenNorm_one_vecMulVec [DecidableEq ι] (v : ι → ℝ) :
    matrixSchattenNorm 1 (Matrix.vecMulVec v v) = dotProduct v v := by
  have hpsd : (Matrix.vecMulVec v v).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
  rw [matrixSchattenNorm_one_of_posSemidef hpsd]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]

omit [Fintype ι] in
private lemma secondMomentMatrix_const {P : Measure Ω} [IsProbabilityMeasure P] (v : ι → ℝ) :
    secondMomentMatrix P (fun _ : Ω ↦ v) = Matrix.vecMulVec v v := by
  ext i j
  change (∫ _ : Ω, v i * v j ∂P) = Matrix.vecMulVec v v i j
  simp [Matrix.vecMulVec_apply]

/-- Disaggregated deterministic and stochastic residual specialization
(Appendix F.1, Example 10): instantiating `mse_bound_general_HT_network_kernels` with
`ι_εα = Fin 2` and `ι_εφ = Fin 2` separates deterministic residuals `(q = ⊤, q* = 1)` penalizing
only `‖X‖_∞` from stochastic residuals `(q = 2, q* = 2)` penalizing `‖X‖₂`. -/
theorem mse_bound_disaggregated_residuals [DecidableEq ι] [Nonempty ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (a b : ℝ) {η κα_det κα_stoch κφ_det κφ_stoch : ℝ}
    {z : Ω → ι → ℝ} (hz : ∀ ω, IsBinaryVec (z ω))
    (hx_lp : MemLp (fun ω ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P)
    (hmean : ∀ i, ∫ ω, binaryToRademacher (z ω) i ∂P = 2 * p - 1)
    {hα hφ : ι → ℝ} (hhα : IsHomophilous L η hα) (hhφ : IsHomophilous L η hφ)
    (hhα0 : dotProduct hα (onesVec ι) = 0) (hhφ0 : dotProduct hφ (onesVec ι) = 0)
    {εα_det εφ_det : ι → ℝ} (hεα_det : dotProduct εα_det εα_det ≤ κα_det)
    (hεφ_det : dotProduct εφ_det εφ_det ≤ κφ_det)
    {εα_stoch εφ_stoch : Ω → ι → ℝ}
    (hεα_lp : ∀ i, MemLp (fun ω ↦ εα_stoch ω i) 2 P)
    (hεφ_lp : ∀ i, MemLp (fun ω ↦ εφ_stoch ω i) 2 P)
    (hεα_ind : IndepFun z εα_stoch P) (hεφ_ind : IndepFun z εφ_stoch P)
    (hεα_bd : matrixSchattenNorm 2 (secondMomentMatrix P εα_stoch) ≤ κα_stoch)
    (hεφ_bd : matrixSchattenNorm 2 (secondMomentMatrix P εφ_stoch) ≤ κφ_stoch) :
    let α := fun ω ↦ a • onesVec ι + hα + εα_det + εα_stoch ω
    let φ := fun ω ↦ b • onesVec ι + hφ + εφ_det + εφ_stoch ω
    let β₁ := 1 / (2 * (Fintype.card ι : ℝ) * p * (1 - p))
    let β₂ := 1 / (2 * (Fintype.card ι : ℝ) * p)
    let X := designCovMatrix P (fun ω ↦ binaryToRademacher (z ω))
    ∫ ω, (horvitzThompsonEst p (z ω) (potentialOutcome (α ω) (φ ω) (fun _ ↦ 0) (z ω)) -
        gate (α ω) (φ ω) (fun _ ↦ 0)) ^ 2 ∂P ≤
      7 * ((a * β₁ + b * β₂) ^ 2 * (onesMatrix ι * X).trace +
        η * (β₁ ^ 2 + β₂ ^ 2) * (L.covariancePseudoInverse * X).trace +
        (β₁ ^ 2 * κα_det + β₂ ^ 2 * κφ_det) * matrixSchattenNorm ⊤ X +
        (β₁ ^ 2 * κα_stoch + β₂ ^ 2 * κφ_stoch) * matrixSchattenNorm 2 X) := by
  intro α φ β₁ β₂ X
  have horth : ∀ {g : ι → ℝ}, dotProduct g (onesVec ι) = 0 →
      ∀ v : ι → ℝ, L *ᵥ v = 0 → dotProduct g v = 0 := by
    intro g hg v hv
    obtain ⟨c, rfl⟩ := (hL.2 v).mp hv
    rw [show (fun _ : ι ↦ c) = c • onesVec ι from by ext; simp, dotProduct_smul, hg, smul_zero]
  have hconj2 : ∀ k : Fin 2,
      ((![(⊤ : ℝ≥0∞), 2] k)⁻¹ + (![(1 : ℝ≥0∞), 2] k)⁻¹ : ℝ≥0∞) = 1 := by
    intro k
    fin_cases k
    · simp
    · simpa using ENNReal.inv_two_add_inv_two
  have hfact_q : ∀ k : Fin 2, Fact (1 ≤ ![(⊤ : ℝ≥0∞), 2] k) := fun k ↦ by
    fin_cases k <;> exact ⟨by norm_num⟩
  have hfact_qStar : ∀ k : Fin 2, Fact (1 ≤ ![(1 : ℝ≥0∞), 2] k) := fun k ↦ by
    fin_cases k <;> exact ⟨by norm_num⟩
  have hnk := mse_bound_general_HT_network_kernels (ι_hα := Fin 1) (ι_hφ := Fin 1)
    (ι_εα := Fin 2) (ι_εφ := Fin 2) hp0 hp1 a b hz hx_lp hmean
    (Kα := ![L]) (fun k ↦ by fin_cases k; exact hL.1) (ηα := ![η]) (hα := ![hα])
    (fun k ↦ by fin_cases k; exact hhα)
    (fun k v hv ↦ by fin_cases k; exact horth hhα0 v hv)
    (Kφ := ![L]) (fun k ↦ by fin_cases k; exact hL.1) (ηφ := ![η]) (hφ := ![hφ])
    (fun k ↦ by fin_cases k; exact hhφ)
    (fun k v hv ↦ by fin_cases k; exact horth hhφ0 v hv)
    (qα := ![⊤, 2]) (qStarα := ![1, 2]) hconj2 (κα := ![κα_det, κα_stoch])
    (εα := ![fun _ ↦ εα_det, εα_stoch])
    (fun k i ↦ by fin_cases k; exacts [memLp_const _, hεα_lp i])
    (fun k ↦ by fin_cases k; exacts [ProbabilityTheory.indepFun_const_right z εα_det, hεα_ind])
    (fun k ↦ by
      fin_cases k
      · simpa [secondMomentMatrix_const, matrixSchattenNorm_one_vecMulVec] using hεα_det
      · exact hεα_bd)
    (qφ := ![⊤, 2]) (qStarφ := ![1, 2]) hconj2 (κφ := ![κφ_det, κφ_stoch])
    (εφ := ![fun _ ↦ εφ_det, εφ_stoch])
    (fun k i ↦ by fin_cases k; exacts [memLp_const _, hεφ_lp i])
    (fun k ↦ by fin_cases k; exacts [ProbabilityTheory.indepFun_const_right z εφ_det, hεφ_ind])
    (fun k ↦ by
      fin_cases k
      · simpa [secondMomentMatrix_const, matrixSchattenNorm_one_vecMulVec] using hεφ_det
      · exact hεφ_bd)
  dsimp only at hnk
  have hα_eq : ∀ ω, a • onesVec ι + ∑ k : Fin 1, ![hα] k +
      ∑ k : Fin 2, ![fun _ : Ω ↦ εα_det, εα_stoch] k ω = α ω := by
    intro ω
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, α]
    abel
  have hφ_eq : ∀ ω, b • onesVec ι + ∑ k : Fin 1, ![hφ] k +
      ∑ k : Fin 2, ![fun _ : Ω ↦ εφ_det, εφ_stoch] k ω = φ ω := by
    intro ω
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, φ]
    abel
  simp_rw [hα_eq, hφ_eq] at hnk
  refine hnk.trans_eq ?_
  simp only [Fintype.card_fin, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [show ((1 + 1 + 2 + 2 + 1 : ℕ) : ℝ) = 7 by norm_num]
  dsimp only [β₁, β₂, X]
  ring

end DisaggregatedResiduals

end KernelSpecializations

section MIPToSDP

variable {ι : Type*} [Fintype ι]

/-- Mixed-integer quadratic objective `ηtilde xᵀ L† x + γtilde xᵀ L x` at `κ = 0` from
Remark 9 (Appendix I). -/
def mipObjective [DecidableEq ι] (ηtilde γtilde : ℝ) (L : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ηtilde * dotProduct x (L.covariancePseudoInverse *ᵥ x) + γtilde * dotProduct x (L *ᵥ x)

/-- Definitional expansion of `mipObjective`. -/
theorem mipObjective_def [DecidableEq ι] (ηtilde γtilde : ℝ) (L : Matrix ι ι ℝ) (x : ι → ℝ) :
    mipObjective ηtilde γtilde L x =
      ηtilde * dotProduct x (L.covariancePseudoInverse *ᵥ x) +
        γtilde * dotProduct x (L *ᵥ x) := by
  rw [mipObjective]

/-- Semidefinite relaxation objective `ηtilde Tr(L† X) + γtilde Tr(L X)` at `κ = 0`
(Appendix I, Remark 9). -/
def sdpDiMObjective [DecidableEq ι] (ηtilde γtilde : ℝ) (L X : Matrix ι ι ℝ) : ℝ :=
  ηtilde * (L.covariancePseudoInverse * X).trace + γtilde * (L * X).trace

/-- Definitional expansion of `sdpDiMObjective`. -/
theorem sdpDiMObjective_def [DecidableEq ι] (ηtilde γtilde : ℝ) (L X : Matrix ι ι ℝ) :
    sdpDiMObjective ηtilde γtilde L X =
      ηtilde * (L.covariancePseudoInverse * X).trace + γtilde * (L * X).trace := by
  rw [sdpDiMObjective]

/-- Matrix lifting identity: `Tr(A (x xᵀ)) = xᵀ A x` for any square matrix `A` and vector `x`. -/
theorem trace_mul_vecMulVec (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (A * Matrix.vecMulVec x x).trace = dotProduct x (A *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Lifting a balanced Rademacher vector `x` (`x ∈ {-1, 1}ⁿ`, `⟨x, 1⟩ = n₁ - n₀`) to
`X := x xᵀ` produces an SDP-feasible matrix (`X ⪰ 0`, `diag(X) = 1`, `1ᵀ X 1 = (n₁ - n₀)²`)
with identical objective value (Appendix I, Remark 9). -/
theorem rademacher_lift_sdp_feasible_and_eq [DecidableEq ι] {ηtilde γtilde n₁ n₀ : ℝ}
    (L : Matrix ι ι ℝ) {x : ι → ℝ} (hx : IsRademacherVec x)
    (hbal : dotProduct x (onesVec ι) = n₁ - n₀) :
    let X := Matrix.vecMulVec x x
    X.PosSemidef ∧ (∀ i, X i i = 1) ∧
      dotProduct (onesVec ι) (X *ᵥ onesVec ι) = (n₁ - n₀) ^ 2 ∧
      sdpDiMObjective ηtilde γtilde L X = mipObjective ηtilde γtilde L x := by
  intro X
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  · intro i
    rcases hx i with h | h <;> simp [X, Matrix.vecMulVec_apply, h]
  · calc dotProduct (onesVec ι) (X *ᵥ onesVec ι)
        = dotProduct (onesVec ι) ((dotProduct x (onesVec ι)) • x) := by
            congr 1; ext i
            simp only [X, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
              smul_eq_mul, onesVec_apply, mul_one]
            rw [← Finset.mul_sum, mul_comm]
      _ = (dotProduct x (onesVec ι)) ^ 2 := by
            rw [dotProduct_smul, dotProduct_comm (onesVec ι) x, smul_eq_mul, sq]
      _ = (n₁ - n₀) ^ 2 := by rw [hbal]
  · rw [sdpDiMObjective_def, mipObjective_def, trace_mul_vecMulVec, trace_mul_vecMulVec]

/-- Consequently, any SDP minimizer over `{X ⪰ 0 | diag(X) = 1, 1ᵀ X 1 = (n₁ - n₀)²}` achieves
objective at most `mipObjective` at every balanced Rademacher vector `x`. -/
theorem sdpDiMObjective_le_mipObjective [DecidableEq ι] {ηtilde γtilde n₁ n₀ : ℝ}
    {L X_opt : Matrix ι ι ℝ}
    (hopt : ∀ X : Matrix ι ι ℝ, X.PosSemidef → (∀ i, X i i = 1) →
      dotProduct (onesVec ι) (X *ᵥ onesVec ι) = (n₁ - n₀) ^ 2 →
      sdpDiMObjective ηtilde γtilde L X_opt ≤ sdpDiMObjective ηtilde γtilde L X)
    {x : ι → ℝ} (hx : IsRademacherVec x) (hbal : dotProduct x (onesVec ι) = n₁ - n₀) :
    sdpDiMObjective ηtilde γtilde L X_opt ≤ mipObjective ηtilde γtilde L x := by
  obtain ⟨hpsd, hdiag, hquad, heq⟩ := rademacher_lift_sdp_feasible_and_eq L hx hbal
  exact (hopt _ hpsd hdiag hquad).trans_eq heq

end MIPToSDP

end Papers.arxiv_2601_17145
